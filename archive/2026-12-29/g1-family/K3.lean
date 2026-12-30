import Family
open Family
namespace K3
set_option maxRecDepth 32000
set_option maxHeartbeats 0
def table : Tree := (.node (.node (.node (.node (.node (.node (.node .leaf
  ⟨⟨0,0,-1,0,1⟩,3,2,2,some ⟨1,1,-2,1,-1⟩⟩ .leaf)
  ⟨⟨0,0,0,0,0⟩,1,0,0,some ⟨1,2,0,0,0⟩⟩ .leaf)
  ⟨⟨0,0,1,0,-1⟩,3,2,2,some ⟨1,1,2,-1,1⟩⟩ (.node .leaf
  ⟨⟨0,1,-2,0,1⟩,1,4,4,some ⟨2,1,0,1,-1⟩⟩ .leaf))
  ⟨⟨0,1,-2,1,0⟩,1,3,3,some ⟨2,2,1,0,0⟩⟩ (.node (.node (.node .leaf
  ⟨⟨0,1,-2,1,1⟩,1,4,4,some ⟨2,1,0,1,-1⟩⟩ .leaf)
  ⟨⟨0,1,-1,0,1⟩,1,2,2,some ⟨2,1,0,1,-1⟩⟩ .leaf)
  ⟨⟨0,1,-1,1,0⟩,0,3,3,none⟩ (.node .leaf
  ⟨⟨0,1,0,0,0⟩,0,0,2,none⟩ .leaf)))
  ⟨⟨0,1,0,0,1⟩,2,2,2,some ⟨1,1,-2,1,0⟩⟩ (.node (.node (.node (.node .leaf
  ⟨⟨0,1,1,0,0⟩,1,2,2,some ⟨1,1,0,0,1⟩⟩ .leaf)
  ⟨⟨0,1,1,0,1⟩,2,2,2,some ⟨2,1,-2,1,0⟩⟩ .leaf)
  ⟨⟨0,2,-2,0,1⟩,4,4,4,some ⟨1,1,1,1,-1⟩⟩ (.node .leaf
  ⟨⟨0,2,-1,0,1⟩,0,1,1,none⟩ .leaf))
  ⟨⟨0,2,0,0,0⟩,0,0,2,none⟩ (.node (.node .leaf
  ⟨⟨0,2,1,0,0⟩,3,4,4,some ⟨1,1,2,0,1⟩⟩ .leaf)
  ⟨⟨1,0,-1,0,-1⟩,2,2,2,some ⟨1,2,2,-1,0⟩⟩ (.node .leaf
  ⟨⟨1,0,-1,0,0⟩,1,2,2,some ⟨0,2,0,0,0⟩⟩ .leaf))))
  ⟨⟨1,0,0,0,-1⟩,2,2,2,some ⟨1,1,1,-1,0⟩⟩ (.node (.node (.node (.node (.node .leaf
  ⟨⟨1,0,0,0,0⟩,0,0,2,none⟩ .leaf)
  ⟨⟨1,0,1,-1,0⟩,0,3,3,none⟩ .leaf)
  ⟨⟨1,0,1,0,-1⟩,1,2,2,some ⟨1,2,0,-1,1⟩⟩ (.node .leaf
  ⟨⟨1,0,2,-1,-1⟩,1,4,4,some ⟨1,2,0,-1,1⟩⟩ .leaf))
  ⟨⟨1,0,2,-1,0⟩,1,3,3,some ⟨2,2,-1,0,0⟩⟩ (.node (.node (.node .leaf
  ⟨⟨1,0,2,0,-1⟩,1,4,4,some ⟨1,2,0,-1,1⟩⟩ .leaf)
  ⟨⟨1,1,-2,0,-1⟩,2,5,5,some ⟨1,0,2,-1,-1⟩⟩ .leaf)
  ⟨⟨1,1,-2,0,0⟩,1,1,1,some ⟨0,2,0,0,0⟩⟩ (.node .leaf
  ⟨⟨1,1,-2,1,-1⟩,2,2,3,some ⟨1,2,2,-1,0⟩⟩ .leaf)))
  ⟨⟨1,1,-2,1,0⟩,1,3,3,some ⟨1,1,0,0,-1⟩⟩ (.node (.node (.node (.node .leaf
  ⟨⟨1,1,-1,-1,1⟩,3,2,3,some ⟨1,1,-2,1,-1⟩⟩ .leaf)
  ⟨⟨1,1,-1,0,-1⟩,2,2,2,some ⟨1,1,1,-1,0⟩⟩ .leaf)
  ⟨⟨1,1,-1,0,0⟩,0,1,1,none⟩ (.node .leaf
  ⟨⟨1,1,-1,0,1⟩,3,2,2,some ⟨1,1,-2,1,-1⟩⟩ .leaf))
  ⟨⟨1,1,-1,1,-1⟩,2,2,3,some ⟨1,1,2,-1,0⟩⟩ (.node (.node .leaf
  ⟨⟨1,1,-1,1,0⟩,1,3,3,some ⟨1,2,0,0,0⟩⟩ .leaf)
  ⟨⟨1,1,0,-1,1⟩,2,2,3,some ⟨0,1,-2,1,0⟩⟩ (.node .leaf
  ⟨⟨1,1,0,0,-1⟩,0,2,2,none⟩ .leaf)))))
  ⟨⟨1,1,0,0,0⟩,1,0,0,some ⟨0,2,-1,0,1⟩⟩ (.node (.node (.node (.node (.node (.node .leaf
  ⟨⟨1,1,0,0,1⟩,0,2,2,none⟩ .leaf)
  ⟨⟨1,1,0,1,-1⟩,2,2,3,some ⟨1,0,2,-1,0⟩⟩ .leaf)
  ⟨⟨1,1,1,-1,0⟩,1,3,3,some ⟨2,1,0,0,0⟩⟩ (.node .leaf
  ⟨⟨1,1,1,-1,1⟩,2,2,3,some ⟨1,1,-2,1,0⟩⟩ .leaf))
  ⟨⟨1,1,1,0,-1⟩,3,2,2,some ⟨1,1,0,-1,1⟩⟩ (.node (.node (.node .leaf
  ⟨⟨1,1,1,0,0⟩,0,1,1,none⟩ .leaf)
  ⟨⟨1,1,1,0,1⟩,2,2,2,some ⟨1,1,-2,1,0⟩⟩ .leaf)
  ⟨⟨1,1,1,1,-1⟩,3,2,3,some ⟨1,1,1,-1,1⟩⟩ (.node .leaf
  ⟨⟨1,1,2,-1,0⟩,1,3,3,some ⟨1,1,0,0,1⟩⟩ .leaf)))
  ⟨⟨1,1,2,-1,1⟩,2,2,3,some ⟨2,1,-2,1,0⟩⟩ (.node (.node (.node (.node .leaf
  ⟨⟨1,1,2,0,0⟩,1,1,1,some ⟨1,1,0,0,1⟩⟩ .leaf)
  ⟨⟨1,1,2,0,1⟩,2,5,5,some ⟨0,1,-2,1,1⟩⟩ .leaf)
  ⟨⟨1,2,-1,-1,1⟩,3,2,2,some ⟨1,1,-2,1,-1⟩⟩ (.node .leaf
  ⟨⟨1,2,-1,0,1⟩,3,1,2,some ⟨1,1,-1,1,-1⟩⟩ .leaf))
  ⟨⟨1,2,0,-1,1⟩,0,3,3,none⟩ (.node (.node .leaf
  ⟨⟨1,2,0,0,0⟩,0,0,1,none⟩ .leaf)
  ⟨⟨1,2,1,-1,0⟩,3,3,3,some ⟨0,1,1,0,1⟩⟩ (.node .leaf
  ⟨⟨1,2,1,-1,1⟩,2,3,3,some ⟨1,1,-2,1,0⟩⟩ .leaf))))
  ⟨⟨1,2,2,-1,0⟩,1,3,3,some ⟨1,1,0,0,1⟩⟩ (.node (.node (.node (.node (.node .leaf
  ⟨⟨1,2,2,-1,1⟩,2,3,3,some ⟨0,1,-2,1,1⟩⟩ .leaf)
  ⟨⟨2,0,-1,0,0⟩,3,4,4,some ⟨1,1,-2,0,-1⟩⟩ .leaf)
  ⟨⟨2,0,0,0,0⟩,0,0,2,none⟩ (.node .leaf
  ⟨⟨2,0,1,0,-1⟩,0,1,1,none⟩ .leaf))
  ⟨⟨2,0,2,0,-1⟩,4,4,4,some ⟨1,1,-1,-1,1⟩⟩ (.node (.node (.node .leaf
  ⟨⟨2,1,-2,1,-1⟩,2,3,3,some ⟨1,0,2,-1,-1⟩⟩ .leaf)
  ⟨⟨2,1,-2,1,0⟩,1,3,3,some ⟨1,1,0,0,-1⟩⟩ .leaf)
  ⟨⟨2,1,-1,1,-1⟩,2,3,3,some ⟨1,1,1,-1,0⟩⟩ (.node .leaf
  ⟨⟨2,1,-1,1,0⟩,3,3,3,some ⟨1,0,-1,0,-1⟩⟩ .leaf)))
  ⟨⟨2,1,0,0,0⟩,0,0,1,none⟩ (.node (.node (.node (.node .leaf
  ⟨⟨2,1,0,1,-1⟩,0,3,3,none⟩ .leaf)
  ⟨⟨2,1,1,0,-1⟩,3,1,2,some ⟨1,1,0,-1,1⟩⟩ .leaf)
  ⟨⟨2,1,1,1,-1⟩,3,2,2,some ⟨1,1,0,-1,1⟩⟩ (.node .leaf
  ⟨⟨2,2,-1,0,0⟩,0,4,4,none⟩ .leaf))
  ⟨⟨2,2,-1,0,1⟩,3,1,2,some ⟨1,1,-2,1,-1⟩⟩ (.node (.node .leaf
  ⟨⟨2,2,0,0,0⟩,2,0,0,some ⟨1,1,0,0,0⟩⟩ .leaf)
  ⟨⟨2,2,1,0,-1⟩,3,1,2,some ⟨1,1,2,-1,1⟩⟩ (.node .leaf
  ⟨⟨2,2,1,0,0⟩,0,4,4,none⟩ .leaf))))))

theorem accepted : check 3 table = true := by decide +kernel
theorem counts : totals 3 table.rows = (75, 5, 5, 222, 0, 495) := by decide +kernel
#print axioms accepted
#print axioms counts
end K3
