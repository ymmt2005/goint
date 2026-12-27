package tickets

// Price returns what a ticket costs, in cents.
func Price(age int, member bool) int {
	switch {
	case age < 6:
		return 0
	case age < 18, member:
		return 800
	}
	return 1200
}
