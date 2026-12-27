import json
import pathlib
import unittest

from tickets import Shop, price

DATA = pathlib.Path(__file__).parent / "testdata" / "quint"


def load(name):
    data = json.loads((DATA / name).read_text(encoding="utf-8"))
    if data["version"] != 1:
        raise ValueError(f"{name} has another version of the format")
    return data


class TicketsTest(unittest.TestCase):
    def test_price(self):
        for case in load("prices.json")["cases"]:
            with self.subTest(case=case):
                self.assertEqual(case.keys(), {"age", "member", "want"})
                self.assertEqual(price(case["age"], case["member"]), case["want"])

    def test_shop(self):
        for history in load("histories.json")["histories"]:
            shop = Shop(seats=1)
            want = {}
            for n, changes in enumerate(history):
                # The first state has every variable, and each other one only those that changed.
                want.update(changes)
                self.assertEqual(want.keys(), {"did", "sold", "page"})
                self.assertEqual(want["did"].keys(), {"step", "buyer"})
                step, buyer = want["did"]["step"], want["did"]["buyer"]
                if step == "choose":
                    shop.choose(buyer)
                elif step == "pay":
                    shop.pay(buyer)
                elif step != "init":
                    self.fail(f"there is no step {step}")
                with self.subTest(history=history, state=n):
                    self.assertEqual(shop.sold, want["sold"])
                    self.assertEqual(shop.page, want["page"])


if __name__ == "__main__":
    unittest.main()
