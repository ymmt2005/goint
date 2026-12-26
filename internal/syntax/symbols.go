package syntax

// operatorSymbols are how the source writes some operators.
var operatorSymbols = map[string]string{
	"iadd": "+", "isub": "-", "imul": "*", "idiv": "/", "imod": "%", "ipow": "^", "iuminus": "-",
	"ilt": "<", "igt": ">", "ilte": "<=", "igte": ">=", "eq": "==", "neq": "!=", "ite": "if",
	"actionAll": "all", "actionAny": "any",
}

// Symbol returns how the source writes a built-in operator.
func Symbol(op string) string {
	if s := operatorSymbols[op]; s != "" {
		return s
	}
	return op
}
