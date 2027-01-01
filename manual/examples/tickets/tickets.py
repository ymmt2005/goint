"""The shop of the manual in Python."""


def price(age, member):
    if age < 6:
        return 0
    if age < 18 or member:
        return 800
    return 1200


class Shop:
    def __init__(self, seats):
        self.seats = seats
        self.sold = 0
        self.page = {"ann": "Choosing", "bob": "Choosing"}

    def choose(self, buyer):
        if self.page[buyer] != "Choosing":
            raise ValueError("not on this page")
        if self.sold >= self.seats:
            raise ValueError("sold out")
        self.page[buyer] = "Paying"

    def pay(self, buyer):
        if self.page[buyer] != "Paying":
            raise ValueError("not on this page")
        self.page[buyer] = "Done"
        if self.sold >= self.seats:
            return False
        self.sold += 1
        return True
