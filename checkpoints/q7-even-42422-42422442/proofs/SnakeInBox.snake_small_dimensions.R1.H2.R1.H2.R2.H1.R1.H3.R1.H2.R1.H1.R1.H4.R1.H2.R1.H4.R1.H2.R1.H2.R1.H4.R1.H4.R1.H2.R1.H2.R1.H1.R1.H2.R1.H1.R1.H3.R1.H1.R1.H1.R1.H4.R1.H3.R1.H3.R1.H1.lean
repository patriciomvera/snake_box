import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969474624847936) (lf 1153056757825585222) (lf 57349)) (node (lf 59926403915789) (lf 954863182198456374) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890732108) (lf 1130534363923857512) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2007157) (lf 8781623037976501747732) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 9297969740255699828752) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764670996) (lf 1130534357481406472) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810587) (lf 1107960283042938888) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 8781713111068560949270) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 79724123619464) (lf 116560447045686) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056371) (lf 1130531059751780372) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 828752500785184780) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 1099009158747635744) (lf 3375457) (lf 3375457))) (node (node (lf 999886538786652302) (lf 1080950779504410654) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 1130511269750145062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057873101) (lf 8781397854696597929998) (lf 132507057873101) (lf 132507057873101)) (node (lf 13690830915) (lf 8781623047872106397734) (lf 13690830915) (lf 13690830915)))) (node (node (node (lf 1335443) (lf 1008922877850550356) (lf 1153055660595642472) (lf 1335443)) (node (lf 7449468967) (lf 9298113881832055013440) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 1130538762775740532) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 972859988789952534) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112711552835723) (lf 9298113855443775946768) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 101165472776204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369933) (lf 8707610875103090622472) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 1107975676205760544) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 131955086458956) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 1044920335768289302) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 8707836057283482812428) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 882806693040783396) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 8855355984270085161004) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 138001864130628) (lf 15637979273) (lf 15637979273)) (node (lf 9298240007368016167084) (lf 8707908115977032499214) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 16107724912) (lf 140750643200068) (lf 16107724912) (lf 16107724912)))) (node (node (node (lf 13221601413) (lf 9664315408) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 138546787303502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 1152999579059339272) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 7305658333195195957270) (lf 7986913385) (lf 7986913385))) (node (node (lf 81605370651179753903570950) (lf 98967589650476) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135802102669463) (lf 698140415144149006) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 8707754990291166740488) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 130854232637472) (lf 3391803) (lf 3391803))) (node (node (lf 86871553228934) (lf 138554572243056) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292319) (lf 138003205521440) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 7305586271203111387150) (lf 15638257863) (lf 15638257863)) (node (lf 3408255) (lf 8781541981979301953572) (lf 3408255) (lf 3408255))) (node (node (lf 3691372583) (lf 864786791738638382) (lf 3691372583) (lf 3691372583)) (node (lf 5167947789) (lf 1130531062973005892) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317913796782) (lf 9002686729286012026900) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 864785697394393132) (lf 1108013064030961768) (lf 864785697394393132) (lf 864785697394393132)))) (node (node (node (lf 11208302727) (lf 7084324422609508073488) (lf 11208302727) (lf 11208302727)) (node (lf 925713) (lf 738675560167014408) (lf 925713) (lf 925713)) (node (lf 6510288981) (lf 7969669054559328321544) (lf 6510288981) (lf 6510288981)) (node (lf 14020088509751603462204) (lf 9076680872263355498518) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 783713206178758790) (lf 11677646894) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516157) (lf 1062934733740933134) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1152999579327774732) (lf 843877) (lf 843877)) (node (lf 3178833) (lf 1107994367903711264) (lf 3178833) (lf 3178833))) (node (node (lf 1261056276323024916) (lf 7822239229252087496734) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 680003) (lf 1130512369127571492) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1098956382188863502) (lf 15906726091) (lf 15906726091)) (node (lf 10940039198) (lf 9076861023945032040484) (lf 10940039198) (lf 10940039198))) (node (node (lf 303113) (lf 1080959575597432878) (lf 303113) (lf 303113)) (node (lf 7449731143) (lf 1130534361642156102) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363561) (lf 7305649324896429572116) (lf 141303419363561) (lf 141303419363561)) (node (lf 1008901984982138926) (lf 1153049061109858372) (lf 1008901984982138926) (lf 1008901984982138926))))) (node (node (node (node (lf 1106053) (lf 112163272966220) (lf 9076861052532334362712) (lf 1106053)) (node (lf 103915460010125) (lf 8855392018564662329398) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890732048) (lf 140754334580840) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8389566517) (lf 9003074038853966594068) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 864770298527350800) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 140747891343368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 7305649318299359805448) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 1153052356557783062) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 9731948680) (lf 138550679928886) (lf 9731948680) (lf 9731948680)) (node (lf 9224227824150015983770) (lf 1130534358286712852) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 882806691430170636) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 140753863868448) (lf 3514795) (lf 3514795))) (node (node (lf 2214846481) (lf 7527082324569524437036) (lf 2214846481) (lf 2214846481)) (node (lf 12027736546106338197510) (lf 1130522264866586662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307900154029) (lf 1062950676659535886) (lf 130307900154029) (lf 130307900154029)) (node (lf 1597518) (lf 1153049059096592422) (lf 1597518) (lf 1597518)))) (node (node (node (lf 872488965) (lf 131954482479190) (lf 9076897092324469669996) (lf 872488965)) (node (lf 96218744414351) (lf 1080976068271784012) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 630578716770140168) (lf 119311307530389) (lf 119311307530389)) (node (lf 974963) (lf 1107967979624333334) (lf 974963) (lf 974963))) (node (node (lf 112711552835717) (lf 95668115193886) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 891797947766325260) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 1153012773199069192) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 891803990382395424) (lf 3440927) (lf 3440927))) (node (node (lf 954862087049461892) (lf 15033172046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 1098963531296833558) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 1153049057351761932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424633) (lf 1062950678135930916) (lf 3424633) (lf 3424633))) (node (node (lf 1466531) (lf 1080958476085739564) (lf 1466531) (lf 1466531)) (node (lf 127556637982856) (lf 127555698122856) (lf 127556637982856) (lf 127556637982856)) (node (lf 9298240007367613317292) (lf 9003074035555431710734) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 774708756708950046) (lf 1071965575314260038) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (node (lf 532527) (lf 9298239993616737894484) (lf 532527) (lf 532527)) (node (lf 65426780905495) (lf 6124985639985762959368) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105818216) (lf 1153012774138593302) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 87420906365067) (lf 11543363628) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010591510958326464662) (lf 738675560569667598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 9076770936559321677832) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 891820483057057824) (lf 3522881) (lf 3522881))) (node (node (lf 819742003734659206) (lf 8855211861385427648542) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 138004682096672) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040911015) (lf 8781325797102559870990) (lf 16040911015) (lf 16040911015)) (node (lf 3539327) (lf 8560262117887677497380) (lf 3539327) (lf 3539327))) (node (node (lf 127005338427527) (lf 7822338317239982850094) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713566560397) (lf 1130534361507938372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 747678904554356756) (lf 1974385) (lf 1974385)) (node (lf 107213927071788) (lf 1108016362565845102) (lf 107213927071788) (lf 107213927071788)))) (node (node (node (lf 13355835527) (lf 9297933711458680799248) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 101165472743432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272277) (lf 9076473698983914684424) (lf 15101272277) (lf 15101272277)) (node (lf 141304224653501) (lf 8781541974282720559126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973577) (lf 100067638165556) (lf 1140973577) (lf 1140973577)) (node (lf 11584834534455200006170) (lf 1130538755930636302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 738667307118886924) (lf 1892581) (lf 1892581)) (node (lf 3375445) (lf 1071975465952673824) (lf 3375445) (lf 3375445))) (node (node (lf 1302683) (lf 864777995108745246) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 1062939682415673380) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 828752500919402510) (lf 15772246187) (lf 15772246187)) (node (lf 13087637548) (lf 891813892429758502) (lf 13087637548) (lf 13087637548))) (node (node (lf 1400875) (lf 9298023803242437673012) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 140754334302278) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507124990184) (lf 7231871355800711905300) (lf 132507124990184) (lf 132507124990184)) (node (lf 954862087988478004) (lf 1153051260133146692) (lf 954862087988478004) (lf 954862087988478004))))) (node (node (node (node (lf 1597573) (lf 116561319460942) (lf 8781713156148537688168) (lf 1597573)) (node (lf 846771849111306380) (lf 9298167919530025418806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 1130537662727225452) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 9076870022348193775636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 918813494055895056) (lf 1155085) (lf 1155085)) (node (lf 134702859493557) (lf 698139315498287116) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056395) (lf 8781388844198808289288) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 101166075904032) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 12885606464) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 738675561106538518) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1107986672799105036) (lf 7852564549) (lf 7852564549)) (node (lf 3260771) (lf 7305658340891777351716) (lf 3260771) (lf 3260771))) (node (node (lf 53328528793617) (lf 819749695953223724) (lf 53328528793617) (lf 53328528793617)) (node (lf 14564253893) (lf 1130533259983028262) (lf 14564253893) (lf 14564253893)) (node (lf 139104396091597) (lf 1153029266276384782) (lf 139104396091597) (lf 139104396091597)) (node (lf 1335382) (lf 9076870032243798425638) (lf 1335382) (lf 1335382)))) (node (node (node (lf 4630683653) (lf 1135039060579942512) (lf 4630683653) (lf 4630683653)) (node (lf 131404458746023) (lf 1008918473160179788) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771093) (lf 639585916024897544) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 112160789856286) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503480342) (lf 1130531059214909452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338135) (lf 1044936277747367944) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 1071947978161569824) (lf 3162407) (lf 3162407))) (node (node (lf 2080563219) (lf 123159530176596) (lf 2080563219) (lf 2080563219)) (node (lf 516151) (lf 140754333909014) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 1153051256375050252) (lf 7986864231) (lf 7986864231)) (node (lf 3219847) (lf 140749837729828) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 9298167914032467279916) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 130854233006190) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 1153052356020912142) (lf 62129856700463) (lf 62129856700463)) (node (lf 918841536971112478) (lf 1044953873154637912) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 4764803079) (lf 6715326490739862650896) (lf 4764803079) (lf 4764803079)) (node (lf 7583686673) (lf 698134917183275016) (lf 7583686673) (lf 7583686673)) (node (lf 103367511405016791359471638) (lf 8707529810309797806088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 1044936278686892054) (lf 2072827) (lf 2072827))) (node (node (lf 96217938927759) (lf 131952938975276) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651826838) (lf 101165472792590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490649) (lf 8781713103371979554824) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 1071964470836232224) (lf 3227973) (lf 3227973))) (node (node (lf 2214780937) (lf 8264925058224903012382) (lf 2214780937) (lf 2214780937)) (node (lf 1153027620231151800) (lf 138005219033120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 747675606019473422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 878288798419763216) (lf 9076770951952484466724) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 1035927981061849222) (lf 95663283617838) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1130538759554515012) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211049) (lf 1044916484389994516) (lf 7584211049) (lf 7584211049)) (node (lf 1135001675037114412) (lf 140753998643318) (lf 1135001675037114412) (lf 1135001675037114412)))) (node (node (node (lf 7305658333200028598407) (lf 783705505234534416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 891797947497889800) (lf 12282388627) (lf 12282388627)) (node (lf 761883) (lf 101164196823048) (lf 761883) (lf 761883)) (node (lf 9445872513899808129212) (lf 8707836062781040951318) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1140957193) (lf 116560312827956) (lf 1140957193) (lf 1140957193)) (node (lf 1548443) (lf 738675560972320788) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 891789696731185164) (lf 1876131) (lf 1876131)) (node (lf 3408215) (lf 1062977062656868384) (lf 3408215) (lf 3408215))) (node (node (lf 18144022421519) (lf 9298023791147809767454) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953940561512599404548) (lf 1130537657895387172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792478765) (lf 8560027918612425900046) (lf 68726792478765) (lf 68726792478765)) (node (lf 12080930868) (lf 1107986674543935526) (lf 12080930868) (lf 12080930868))) (node (node (lf 15772000427) (lf 954862082821095476) (lf 15772000427) (lf 15772000427)) (node (lf 5302231057) (lf 1130533263338471512) (lf 5302231057) (lf 5302231057)) (node (lf 7986913395) (lf 1044936278552674324) (lf 7986913395) (lf 7986913395)) (node (lf 1080962877555081268) (lf 8781623065464292442182) (lf 1080962877555081268) (lf 1080962877555081268))))) (node (node (node (node (lf 1597575) (lf 131954482479182) (lf 9003083092232709718120) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1080969471202017344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1130537662861443182) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 738672804677025814) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9887797121270329483274) (lf 79170609201168) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134702859460757) (lf 738675560435449868) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321749) (lf 828753600028393480) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 1044925280483049504) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 13690847308) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 882790749182656534) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 9076680866765797359628) (lf 15638241477) (lf 15638241477)) (node (lf 3162479) (lf 8781397866791225835556) (lf 3162479) (lf 3162479))) (node (node (lf 6510092321) (lf 918828887218683948) (lf 6510092321) (lf 6510092321)) (node (lf 14564253833) (lf 1130538757541249062) (lf 14564253833) (lf 14564253833)) (node (lf 139104127590573) (lf 8560262105793049591822) (lf 139104127590573) (lf 139104127590573)) (node (lf 15033172035) (lf 972885284000301124) (lf 15033172035) (lf 15033172035)))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 116554004594766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 7969633025762309292040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872054) (lf 8707601875600417259542) (lf 16577872054) (lf 16577872054))) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015777091735) (lf 1130534357749841932) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 1107986672530669576) (lf 6376054863) (lf 6376054863)) (node (lf 3277107) (lf 108863999754272) (lf 3277107) (lf 3277107))) (node (node (lf 47832447049751) (lf 16107044950) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575607) (lf 12349300768) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1153002877996924942) (lf 7986798631) (lf 7986798631)) (node (lf 3441021) (lf 1153029267752779812) (lf 3441021) (lf 3441021))) (node (node (lf 1026915284114751620) (lf 819750795464851502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 891820488761327684) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 7305586274501646270484) (lf 132507192090799) (lf 132507192090799)) (node (lf 1080971123556745246) (lf 1108004267937939544) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 4764917767) (lf 8264852992934283558928) (lf 4764917767) (lf 4764917767)) (node (lf 7583834157) (lf 698139315229851656) (lf 7583834157) (lf 7583834157)) (node (lf 5973401685) (lf 1153002877594271752) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585663037532) (lf 1107986673470193686) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 711647915559436422) (lf 105564793733166) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105565532897460) (lf 891797947900542990) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 9076870015751124008968) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 1044943972181000224) (lf 3227975) (lf 3227975))) (node (node (lf 5972959253) (lf 9297969747952281223198) (lf 5972959253) (lf 5972959253)) (node (lf 140750441906360) (lf 1130494776941264932) (lf 140750441906360) (lf 140750441906360)) (node (lf 16175145189) (lf 972855590743441422) (lf 16175145189) (lf 16175145189)) (node (lf 107212048023568) (lf 9003056033251550101540) (lf 107212048023568) (lf 107212048023568))) (node (node (lf 7046750245) (lf 954858784286212142) (lf 7046750245) (lf 7046750245)) (node (lf 1062970472097464460) (lf 1130531063107223622) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 925805) (lf 1107966880112705556) (lf 925805) (lf 925805)) (node (lf 864786796906020910) (lf 8707836088069808390212) (lf 864786796906020910) (lf 864786796906020910)))) (node (node (node (lf 9731907719) (lf 9297942718657935556624) (lf 9731907719) (lf 9731907719)) (node (lf 1482805) (lf 1130531058946473992) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1044909887320227848) (lf 1827037) (lf 1827037)) (node (lf 210014103650366) (lf 8707908120375079010326) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (node (lf 1564827) (lf 882790749048438804) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1071933684510359564) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 140753058463776) (lf 3359067) (lf 3359067))) (node (node (lf 86441664369572064459407374) (lf 1080950779504345118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13758931077) (lf 140754334023716) (lf 13758931077) (lf 13758931077)) (node (lf 68726792233005) (lf 9076536752677232869390) (lf 68726792233005) (lf 68726792233005)) (node (lf 12886237248) (lf 9076689888258703278118) (lf 12886237248) (lf 12886237248))) (node (node (lf 1417261) (lf 864791189785149494) (lf 1417261) (lf 1417261)) (node (lf 7584096333) (lf 140754334449752) (lf 7584096333) (lf 7584096333)) (node (lf 16577880275) (lf 9002893894868871446548) (lf 16577880275) (lf 16577880275)) (node (lf 107215269249088) (lf 1153049061244076102) (lf 107215269249088) (lf 107215269249088)))))) (node (node (node (node (node (lf 90117) (lf 112161125417036) (lf 8781695132953935151192) (lf 90117)) (node (lf 95119232770189) (lf 100061330128950) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256589733904) (lf 1130537662458789992) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 68727329415253) (lf 8707908119275567382548) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9597722763) (lf 7084369458605781860368) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 1130537656016338952) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827027) (lf 140746615422984) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 9076861016248450646038) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 79724123619464) (lf 12214517814) (lf 79724123619464) (lf 79724123619464)) (node (lf 1400987) (lf 1062934734143586324) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 7305649320498383061004) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 1108016358136594464) (lf 3408225) (lf 3408225))) (node (node (lf 999903581552459926) (lf 7084333445201925619756) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 891803996086911014) (lf 1630279) (lf 1630279)) (node (lf 132507057873069) (lf 1153012773601722382) (lf 132507057873069) (lf 132507057873069)) (node (lf 13691805772) (lf 8707908129171172032550) (lf 13691805772) (lf 13691805772)))) (node (node (node (lf 1597587) (lf 1135023665269669972) (lf 1153056760107286632) (lf 1597587)) (node (lf 7449468943) (lf 1008911876090413120) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632900) (lf 140754334679156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 1044917583901622294) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95117487743109) (lf 9298167898639304491024) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002839869819446395028) (lf 138001058463756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 8781397851398063046664) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 140748494503968) (lf 3424537) (lf 3424537))) (node (node (lf 98966046916740) (lf 138552156323916) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091053) (lf 1062934734277804054) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 8707908114877520871436) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 891813892295540772) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 954857684640317484) (lf 1351843) (lf 1351843)) (node (lf 15638143113) (lf 108864000450630) (lf 15638143113) (lf 15638143113)) (node (lf 8855504637150434525356) (lf 8781695092272004923406) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 16912769148) (lf 972886383511928902) (lf 16912769148) (lf 16912769148)))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (node (lf 385069) (lf 1080987063388209230) (lf 385069) (lf 385069)) (node (lf 48934106488855) (lf 5534689829625983565832) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 7969741119849947774998) (lf 7986913369) (lf 7986913369))) (node (node (lf 81605370723237347941498886) (lf 100067101294636) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 100617327796375) (lf 1130485979371716622) (lf 100617327796375) (lf 100617327796375)) (node (lf 778271) (lf 8560262102494514708488) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 134152767569952) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565266) (lf 6420241643651337650206) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819226783) (lf 127553751547936) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 7969669057857863204878) (lf 15638257831) (lf 15638257831)) (node (lf 3441023) (lf 9002902910864219226148) (lf 3441023) (lf 3441023))) (node (node (lf 88859811120685952352403462) (lf 8265006131814288850990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315496973) (lf 1062957274601717828) (lf 7315496973) (lf 7315496973)) (node (lf 131957436268718) (lf 9076473705580984451092) (lf 131957436268718) (lf 131957436268718)) (node (lf 918828892922937388) (lf 140753059119208) (lf 918828892922937388) (lf 918828892922937388)))) (node (node (node (lf 13355786375) (lf 7527046280379342618640) (lf 13355786375) (lf 13355786375)) (node (lf 7583834129) (lf 1130493675550572552) (lf 7583834129) (lf 7583834129)) (node (lf 6510288981) (lf 8707538817509052563464) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 1153029266813255702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1187857) (lf 123156980039726) (lf 1187857) (lf 1187857)) (node (lf 499763) (lf 1071941932995690510) (lf 499763) (lf 499763)) (node (lf 876645) (lf 1153002877862707212) (lf 876645) (lf 876645)) (node (lf 3211601) (lf 140750776483872) (lf 3211601) (lf 3211601))) (node (node (lf 1261056276323024904) (lf 8264961087021922041886) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1614019) (lf 972867689868099620) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1107963581577822222) (lf 15906726059) (lf 15906726059)) (node (lf 10603749406) (lf 9076870031144286797860) (lf 10603749406) (lf 10603749406))) (node (node (lf 860197) (lf 8855446057362144362542) (lf 860197) (lf 860197)) (node (lf 5302181903) (lf 1130537660177088582) (lf 5302181903) (lf 5302181903)) (node (lf 141303419347177) (lf 8707601874500905631764) (lf 141303419347177) (lf 141303419347177)) (node (lf 1080959579020197934) (lf 8781713136357328388164) (lf 1080959579020197934) (lf 1080959579020197934))))) (node (node (node (node (lf 1138821) (lf 1080976073842098252) (lf 9076870059731589120088) (lf 1138821)) (node (lf 130304812884133) (lf 1008906378532274230) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890715664) (lf 1071986464089030764) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 7852433461) (lf 9076861015148939018260) (lf 7852433461) (lf 7852433461))) (node (node (lf 13624270987) (lf 7822284257551779889168) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 140754333794312) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 7969732104954111623176) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 9076897045045469675542) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 9731932296) (lf 112163071557696) (lf 9731932296) (lf 9731932296)) (node (lf 1548349) (lf 1130537656821645332) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 972878683977744396) (lf 7047258181) (lf 7047258181)) (node (lf 3539297) (lf 140753998102560) (lf 3539297) (lf 3539297))) (node (node (lf 4362346527) (lf 8264952087519248678956) (lf 4362346527) (lf 4362346527)) (node (lf 12027736550504384708614) (lf 1044926383417786406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 1071957875914293262) (lf 139104396091621) (lf 139104396091621)) (node (lf 14228414548) (lf 8781713119864653971494) (lf 14228414548) (lf 14228414548)))) (node (node (node (lf 1409359877) (lf 138551552344150) (lf 1153055660864077932) (lf 1409359877)) (node (lf 131403384971431) (lf 954875276960628812) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237781) (lf 828739306377019400) (lf 121510599237781) (lf 121510599237781)) (node (lf 974935) (lf 140747554947094) (lf 974935) (lf 974935))) (node (node (lf 774698310208405636) (lf 98966650126366) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633159703) (lf 972862741059141644) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 882806691161735176) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 972868784883023904) (lf 3490079) (lf 3490079))) (node (node (lf 954862087049461892) (lf 16107044942) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 1130537656955863062) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8781713105571002810380) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 1071957877390688292) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 1044953874094915720) (lf 138004280049768) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1957999) (lf 9076861011850404134926) (lf 1957999) (lf 1957999)) (node (lf 783715955963707422) (lf 1098987173078532166) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 1006706695) (lf 138548129792016) (lf 1006706695) (lf 1006706695)) (node (lf 385041) (lf 1135039055815114838) (lf 385041) (lf 385041)) (node (lf 103367511432038939215151174) (lf 828743704423596040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716105818200) (lf 882806692101259286) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 96216999387275) (lf 116559775957036) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925158) (lf 1130493675953225742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321697) (lf 8707908112678497615880) (lf 6510321697) (lf 6510321697)) (node (lf 3547567) (lf 972885277557686304) (lf 3547567) (lf 3547567))) (node (node (lf 2214780949) (lf 7084333437505344225310) (lf 2214780949) (lf 2214780949)) (node (lf 141300197744825) (lf 134150821412896) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 9076473702282449567758) (lf 16577781959) (lf 16577781959)) (node (lf 10939924496) (lf 8707836070477622345764) (lf 10939924496) (lf 10939924496))) (node (node (lf 819750800901554310) (lf 918829987267182638) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 1098986071620747332) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 101165002129428) (lf 62129856946281) (lf 62129856946281)) (node (lf 107213927137324) (lf 140753461772398) (lf 107213927137324) (lf 107213927137324)))) (node (node (node (lf 11208417415) (lf 6641611572038928285712) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 138001058430984) (lf 12282405043) (lf 12282405043)) (node (lf 15034163412) (lf 1153003977105915912) (lf 15034163412) (lf 15034163412)) (node (lf 139104127525053) (lf 9076689879462610255894) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214731791) (lf 105565196386356) (lf 2214731791) (lf 2214731791)) (node (lf 1564861) (lf 140754333843470) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 747674506507845644) (lf 1925349) (lf 1925349)) (node (lf 3391829) (lf 1098997064119549984) (lf 3391829) (lf 3391829))) (node (node (lf 1269907) (lf 7822284265248361283614) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1130533259848810532) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 11678277678) (lf 1044936279760633894) (lf 11678277678) (lf 11678277678))) (node (node (lf 3154485291) (lf 8855355988668131672116) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 1044953871208480856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 8781397857995132813332) (lf 140753663541484) (lf 140753663541484)) (node (lf 954870335466537012) (lf 1153055658179723332) (lf 954870335466537012) (lf 954870335466537012))))) (node (node (node (node (lf 1138823) (lf 13086933070) (lf 9003074085033454960744) (lf 1138823)) (node (lf 1062952877763674276) (lf 954868679756595264) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 1108015261108060268) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 1153052356423565332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 42334217707533) (lf 7822338300747308433424) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973625493) (lf 1130484879725854732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1663131) (lf 9002749773083725561864) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 882795691481792544) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 747682760361295894) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 140749837533196) (lf 6778560549) (lf 6778560549)) (node (lf 3195245) (lf 7969741127546529169444) (lf 3195245) (lf 3195245))) (node (node (lf 53330676293663) (lf 7822284272944942678060) (lf 53330676293663) (lf 53330676293663)) (node (lf 15637995717) (lf 1071947981182058534) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091565) (lf 7969885230639977381902) (lf 139104396091565) (lf 139104396091565)) (node (lf 704579) (lf 1153052357631524902) (lf 704579) (lf 704579)))) (node (node (node (lf 4630814725) (lf 86871082516496) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 1080976068271849548) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 6051171642093026263048) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 7305649325995941199894) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401540) (lf 10603839518) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957927) (lf 1062934733606715404) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338127) (lf 1062950676256882696) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 1107976775717404704) (lf 3227943) (lf 3227943))) (node (node (lf 3691241495) (lf 131955623329876) (lf 3691241495) (lf 3691241495)) (node (lf 4228243487) (lf 90170355646496) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 1153052355886694412) (lf 7449927751) (lf 7449927751)) (node (lf 3375485) (lf 7305793448880598712356) (lf 3375485) (lf 3375485))) (node (node (lf 125906229502117) (lf 7822230230848925761582) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 138004682702958) (lf 5302231115) (lf 5302231115)) (node (lf 7449960527) (lf 1153056754067488782) (lf 7449960527) (lf 7449960527)) (node (lf 107212987547678) (lf 1062968271664152664) (lf 107212987547678) (lf 107212987547678)))) (node (node (node (lf 1543626759) (lf 7084261372214724771856) (lf 1543626759) (lf 1543626759)) (node (lf 532525) (lf 1130480481410842632) (lf 532525) (lf 532525)) (node (lf 103367511432038939215052822) (lf 8781316786604770230280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 1062950677196406806) (lf 2056435) (lf 2056435))) (node (node (lf 96217938911371) (lf 138550008840236) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 138001058480142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474265) (lf 9003074032256896827400) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293509) (lf 1107993268392067104) (lf 3293509) (lf 3293509))) (node (node (lf 5972959255) (lf 8855220868584682405918) (lf 5972959255) (lf 5972959255)) (node (lf 1153027620231151800) (lf 17181138976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 101164599476238) (lf 1908841) (lf 1908841)) (node (lf 810737552788455440) (lf 1153040262869221412) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 8486322024707295297670) (lf 1008901980485697582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 140754334285892) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 1062930883167911956) (lf 7584211049) (lf 7584211049)) (node (lf 1135014320024813612) (lf 7969885260326791331908) (lf 1135014320024813612) (lf 1135014320024813612)))) (node (node (node (lf 1122313) (lf 7822203192758487072784) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1130512367248523272) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 882780298318970888) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 8781623039076013375510) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214731789) (lf 12080300084) (lf 2214731789) (lf 2214731789)) (node (lf 2056381) (lf 747682760227078164) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 972854491231813644) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 1071984262045827104) (lf 3424599) (lf 3424599))) (node (node (lf 86441664234464075638292494) (lf 918821191174160414) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 11953940565910645915652) (lf 1107975678689460260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930637) (lf 8707601871202370748430) (lf 68727060930637) (lf 68727060930637)) (node (lf 13087703092) (lf 140749837746214) (lf 13087703092) (lf 13087703092))) (node (node (lf 11745452171) (lf 9298113875234985246772) (lf 11745452171) (lf 11745452171)) (node (lf 7584096335) (lf 1130534362850115672) (lf 7584096335) (lf 7584096335)) (node (lf 16577896691) (lf 1062950677062189076) (lf 16577896691) (lf 16577896691)) (node (lf 1135006073083625524) (lf 8707908146763358076998) (lf 1135006073083625524) (lf 1135006073083625524))))) (node (node (node (node (lf 1204363) (lf 138549404860494) (lf 9076870068527682142312) (lf 1204363)) (node (lf 1062952877763625100) (lf 954868679890862144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610181) (lf 1108016358136594459) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 101165136347158) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9887797121270329483268) (lf 1008885487811280912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702322458773) (lf 1130493675819008012) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 1062939679260966944) (lf 3162383) (lf 3162383))) (node (node (lf 5704425477) (lf 116561923440716) (lf 5704425477) (lf 5704425477)) (node (lf 12953559213) (lf 891797948437413910) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 1153029266142167052) (lf 15638241445) (lf 15638241445)) (node (lf 3244399) (lf 9002758795676143108132) (lf 3244399) (lf 3244399))) (node (node (lf 303139) (lf 7822338316140471222316) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 140748629696550) (lf 15637995657) (lf 15637995657)) (node (lf 130307497500845) (lf 8707836058382994440206) (lf 130307497500845) (lf 130307497500845)) (node (lf 15033983072) (lf 1044942878038360132) (lf 15033983072) (lf 15033983072)))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 1080980466318344270) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 8559928836122088685576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 8781388851895389683734) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 43433863553039) (lf 131951999451166) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505339063) (lf 1130537656284774412) (lf 135802505339063) (lf 135802505339063)) (node (lf 778327) (lf 140749837500424) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 118759604551712) (lf 3391797) (lf 3391797))) (node (node (lf 100615985488019) (lf 16912449622) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575599) (lf 107762541953056) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 6051207674188580175886) (lf 6912794663) (lf 6912794663)) (node (lf 3506557) (lf 7969885242734605287460) (lf 3506557) (lf 3506557))) (node (node (lf 1026919682161262724) (lf 8264961095818015064110) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 7969669061156398088212) (lf 132507192058031) (lf 132507192058031)) (node (lf 1135014319085289502) (lf 1062977067757174888) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 4765048839) (lf 8855148803294062952464) (lf 4765048839) (lf 4765048839)) (node (lf 7583670289) (lf 698140414741495816) (lf 7583670289) (lf 7583670289)) (node (lf 6510288983) (lf 675614713043927048) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585663037500) (lf 140749837615126) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 783705509597364358) (lf 112161863598126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416630964) (lf 1130512367651176462) (lf 12416630964) (lf 12416630964)) (node (lf 140752589668572) (lf 1153052355618258952) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293511) (lf 1062958370958917664) (lf 3293511) (lf 3293511))) (node (node (lf 5972860937) (lf 7084369466302363254814) (lf 5972860937) (lf 5972860937)) (node (lf 565315) (lf 101166076878884) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 1044913185855111182) (lf 131957033582820) (lf 131957033582820)) (node (lf 107212048089104) (lf 9076843009546522525732) (lf 107212048089104) (lf 107212048089104))) (node (node (lf 319497) (lf 8265096203806836424750) (lf 319497) (lf 319497)) (node (lf 8707854107422429315212) (lf 1062958374113345606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925801) (lf 140747420729364) (lf 925801) (lf 925801)) (node (lf 918841538044854318) (lf 9076770969544670511172) (lf 918841538044854318) (lf 918841538044854318)))) (node (node (node (lf 9731907717) (lf 810727102998806544) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412501) (lf 1062934733338279944) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 1062924286098145288) (lf 1810643) (lf 1810643)) (node (lf 1720439936224313406) (lf 8781695096670051434518) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 139273) (lf 105565330604086) (lf 139273) (lf 139273)) (node (lf 2056383) (lf 891797948303196180) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1098955282677235724) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 1071986461069115424) (lf 3391835) (lf 3391835))) (node (node (lf 105014031999119) (lf 1134993975838097438) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369674949) (lf 101166211096614) (lf 15369674949) (lf 15369674949)) (node (lf 110016824881924623630630988) (lf 1153011674090078222) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 12885450816) (lf 1153030367398641702) (lf 12885450816) (lf 12885450816))) (node (node (lf 3020201997) (lf 8265006136212335362102) (lf 3020201997) (lf 3020201997)) (node (lf 6510190609) (lf 1062977065811017832) (lf 6510190609) (lf 6510190609)) (node (lf 16577880243) (lf 1153029266679037972) (lf 16577880243) (lf 16577880243)) (node (lf 105564055715904) (lf 9003074066341757288518) (lf 105564055715904) (lf 105564055715904)))))) (node (node (node (node (node (lf 286725) (lf 112163272900684) (lf 9076843038133824847960) (lf 286725)) (node (lf 130303739125925) (lf 1008906378532208694) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271052682756112) (lf 1108013062084804712) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8389566565) (lf 8781695095570539806740) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476770955) (lf 819734302253563920) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 1107970729612066824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827019) (lf 6125057697579801018376) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 1153051257046138902) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 79724123619464) (lf 123157516910646) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056363) (lf 1130533258775068692) (lf 2056363) (lf 2056363)) (node (lf 1597603) (lf 8781388846397831544844) (lf 1597603) (lf 1597603)) (node (lf 3440993) (lf 140753461166112) (lf 3440993) (lf 3440993))) (node (node (lf 999903581552459918) (lf 7527055302971760164908) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504854511682) (lf 1130512369261789222) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127639757) (lf 891813890819145742) (lf 139104127639757) (lf 139104127639757)) (node (lf 1335374) (lf 8781695105466144456742) (lf 1335374) (lf 1335374)))) (node (node (node (lf 7158066364012550996100) (lf 123156241842262) (lf 9076870070726705397868) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1080969471202082880) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 140754334695542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1062931982679539734) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 112709673787525) (lf 9298239956233342550032) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 882790748511567884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 9002758780282980319240) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 101166210138144) (lf 3359007) (lf 3359007))) (node (node (lf 116558232961156) (lf 14227767374) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 1071941933532561430) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8781695091172493295628) (lf 16443547813) (lf 16443547813)) (node (lf 3375481) (lf 972878685588357156) (lf 3375481) (lf 3375481))) (node (node (lf 1368227) (lf 94563771990060) (lf 1368227) (lf 1368227)) (node (lf 127557845958852) (lf 138001998348358) (lf 127557845958852) (lf 127557845958852)) (node (lf 9298240007368015970476) (lf 9003056021156922195982) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 16912449603) (lf 1044943977549987910) (lf 16912449603) (lf 16912449603)))) (node (node (node (lf 13221666949) (lf 9664380944) (lf 13221666949) (lf 13221666949)) (node (lf 4362461229) (lf 1008922871206690900) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254295) (lf 666607513789169672) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 8781397859094644441110) (lf 7986815065) (lf 7986815065))) (node (node (lf 81605370723245044590043146) (lf 105564659515436) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015642742935) (lf 85221680873486) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 8707836055084459556872) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 135252279214112) (lf 3375425) (lf 3375425))) (node (node (lf 100065692762246) (lf 7084324430306089467934) (lf 100065692762246) (lf 100065692762246)) (node (lf 864796144030826654) (lf 138004279394336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 8559964868217642598414) (lf 16577847527) (lf 16577847527)) (node (lf 3473791) (lf 9076689887159191650340) (lf 3473791) (lf 3473791))) (node (node (lf 100617059360903) (lf 8855301942174068244526) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 1130533261996294212) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436235950) (lf 1153003977911222292) (lf 131957436235950) (lf 131957436235950)) (node (lf 918841537910636588) (lf 1099008063799459948) (lf 918841537910636588) (lf 918841537910636588)))) (node (node (node (lf 10134610055) (lf 774698305979777040) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 747682759421771784) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 8781325793804024987656) (lf 729173) (lf 729173)) (node (lf 141304224719037) (lf 8560181045397803286550) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1140973581) (lf 131953073193006) (lf 1140973581) (lf 1140973581)) (node (lf 516147) (lf 1130534357884059662) (lf 516147) (lf 516147)) (node (lf 876647) (lf 9076473701182937939980) (lf 876647) (lf 876647)) (node (lf 3244369) (lf 1044953867785797664) (lf 3244369) (lf 3244369))) (node (node (lf 1261056276323008520) (lf 8855256897381701435422) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1630403) (lf 1044925283906158628) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 140747018076174) (lf 16040943819) (lf 16040943819)) (node (lf 13087522846) (lf 1153055656032239652) (lf 13087522846) (lf 13087522846))) (node (node (lf 7046733833) (lf 8264961099116549947444) (lf 7046733833) (lf 7046733833)) (node (lf 7449862223) (lf 1130538759688732742) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837160) (lf 9002749779680795328532) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 918833290969448500) (lf 9003074065242245660740) (lf 918833290969448500) (lf 918833290969448500))))) (node (node (node (node (lf 1204357) (lf 1135019267223158860) (lf 1153052360986968152) (lf 1204357)) (node (lf 130303739076749) (lf 1080963973643943990) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1130534364192292972) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1153051256911921172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 8265006115321614434320) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 698136016963354636) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 1153056754604359702) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 12885540928) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 140754333892628) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 1062950676525318156) (lf 7852630117) (lf 7852630117)) (node (lf 3162467) (lf 828753601907441700) (lf 3162467) (lf 3162467))) (node (node (lf 6509830175) (lf 8855247897879028072492) (lf 6509830175) (lf 6509830175)) (node (lf 15503777927) (lf 1130531060959739942) (lf 15503777927) (lf 15503777927)) (node (lf 132507057823949) (lf 1098979473678565390) (lf 132507057823949) (lf 132507057823949)) (node (lf 14227767363) (lf 9076861025044543668262) (lf 14227767363) (lf 14227767363)))) (node (node (node (lf 4630585349) (lf 1135030262339436640) (lf 1153056760509939822) (lf 4630585349)) (node (lf 131403384971407) (lf 8265096220299510841420) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771141) (lf 1152998479547695112) (lf 134704738771141) (lf 134704738771141)) (node (lf 974903) (lf 6125057705276382412822) (lf 974903) (lf 974903))) (node (node (lf 918813498284261508) (lf 100066161770526) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512784544503578646) (lf 1130522263121756172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353229) (lf 891813890416492552) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 1044926379994693664) (lf 3522847) (lf 3522847))) (node (node (lf 116560313360516) (lf 16912449614) (lf 116560313360516) (lf 116560313360516)) (node (lf 532543) (lf 1107970730551590934) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 9003074034455920082956) (lf 7449944167) (lf 7449944167)) (node (lf 3506553) (lf 1098979475154960420) (lf 3506553) (lf 3506553))) (node (node (lf 3557138469) (lf 1080958476085805100) (lf 3557138469) (lf 3557138469)) (node (lf 127557845958792) (lf 129754721378412) (lf 127557845958792) (lf 127557845958792)) (node (lf 7584211023) (lf 1153051256509267982) (lf 7584211023) (lf 7584211023)) (node (lf 864780749256523806) (lf 1107994372333289542) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 1543577607) (lf 6346391609265000529936) (lf 1543577607) (lf 1543577607)) (node (lf 925743) (lf 9298240000213807661152) (lf 925743) (lf 925743)) (node (lf 103366625961301253300994070) (lf 7969660047360073564168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 206716105719896) (lf 891813891356016662) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 87420906365063) (lf 11543429164) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925142) (lf 747682759824424974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 9003056017858387312648) (lf 6510288929) (lf 6510288929)) (node (lf 3178821) (lf 1044942872669356064) (lf 3178821) (lf 3178821))) (node (node (lf 1543675913) (lf 783713201815928862) (lf 1543675913) (lf 1543675913)) (node (lf 141300197728441) (lf 138005084799008) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 1153003977508569102) (lf 16577781927) (lf 16577781927)) (node (lf 9664225296) (lf 8781623046772594769956) (lf 9664225296) (lf 9664225296))) (node (node (lf 1035927981531652258) (lf 8855355985369596788782) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306960629957) (lf 1130537660042870852) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211053) (lf 891794094777696276) (lf 7584211053) (lf 7584211053)) (node (lf 1008913530458210348) (lf 1108019661100728436) (lf 1008913530458210348) (lf 1008913530458210348)))) (node (node (node (lf 13355901063) (lf 6715398548333900709904) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 882790748243132424) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 738665108095631368) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 1153030366324899862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214731791) (lf 112162266251316) (lf 2214731791) (lf 2214731791)) (node (lf 1548467) (lf 698140415546802196) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 101164465258508) (lf 1990885) (lf 1990885)) (node (lf 3424597) (lf 1108004263508508704) (lf 3424597) (lf 3424597))) (node (node (lf 1269899) (lf 8265006123018195828766) (lf 1269899) (lf 1269899)) (node (lf 11953940565911115702338) (lf 1071946881670430756) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613)) (node (lf 11677491246) (lf 1062950678270148646) (lf 11677491246) (lf 11677491246))) (node (node (lf 11745468587) (lf 9298077846437966217268) (lf 11745468587) (lf 11745468587)) (node (lf 6510207053) (lf 1130531064315183192) (lf 6510207053) (lf 6510207053)) (node (lf 140753663541480) (lf 882806691967041556) (lf 140753663541480) (lf 140753663541480)) (node (lf 98966985949236) (lf 8560262136579375169606) (lf 98966985949236) (lf 98966985949236))))) (node (node (node (node (lf 1204359) (lf 123156241842254) (lf 9076861061328427384936) (lf 1204359)) (node (lf 1062944631225090188) (lf 105558888267840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1130538762238869612) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 9076897043945958047764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887797105876965343236) (lf 8855355968876922372112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025317) (lf 698140415009931276) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956932425629850) (lf 9076536749378697986056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 891802890870751264) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 1130494776001740822) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 7969876222341210996748) (lf 15906709733) (lf 15906709733)) (node (lf 3244397) (lf 8560036937906308562980) (lf 3244397) (lf 3244397))) (node (node (lf 4362346513) (lf 864785692227010604) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 1130534359494672422) (lf 13356277897) (lf 13356277897)) (node (lf 132507057627309) (lf 9076689875064563744782) (lf 132507057627309) (lf 132507057627309)) (node (lf 1597526) (lf 1153056755678101542) (lf 1597526) (lf 1597526)))) (node (node (node (lf 9463472261) (lf 94567664025616) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 8855446073854818779212) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 6124958618387998687240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577872102) (lf 7969732112650693017622) (lf 16577872102) (lf 16577872102))) (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1130533258238197772) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1071957875511640072) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 140748628738080) (lf 3326247) (lf 3326247))) (node (node (lf 5838725143) (lf 138552693194836) (lf 5838725143) (lf 5838725143)) (node (lf 516143) (lf 137999715434528) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 666610812324053006) (lf 7449927719) (lf 7449927719)) (node (lf 3391869) (lf 7969876235535350530084) (lf 3391869) (lf 3391869))) (node (node (lf 810742502000967812) (lf 8264952088618760306734) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 138005085356148) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 675621310113693716) (lf 7449731119) (lf 7449731119)) (node (lf 107212987613214) (lf 1071975470918910040) (lf 107212987613214) (lf 107212987613214)))) (node (node (node (lf 2617368583) (lf 711647911196475408) (lf 2617368583) (lf 2617368583)) (node (lf 368657) (lf 698136016694919176) (lf 368657) (lf 368657)) (node (lf 1777753) (lf 9002677715489687502856) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1071957876451164182) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911367) (lf 98967723868206) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 882790748645785614) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942040) (lf 9076861008551869251592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162439) (lf 140750642249760) (lf 3162439) (lf 3162439))) (node (node (lf 5972877321) (lf 9297942726354516951070) (lf 5972877321) (lf 5972877321)) (node (lf 140750441922748) (lf 17181925408) (lf 140750441922748) (lf 140750441922748)) (node (lf 925801) (lf 882783596853854222) (lf 925801) (lf 925801)) (node (lf 864780748316999696) (lf 8707908128071660404772) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 319525) (lf 1080959575597367342) (lf 319525) (lf 319525)) (node (lf 990904631520952460) (lf 1130522267014070342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 925807) (lf 1071938082556870676) (lf 925807) (lf 925807)) (node (lf 810743601377476654) (lf 9076689904751377694788) (lf 810743601377476654) (lf 810743601377476654)))) (node (node (node (lf 73735) (lf 8264925050528321617936) (lf 73735) (lf 73735)) (node (lf 16308920467) (lf 972862740790706184) (lf 16308920467) (lf 16308920467)) (node (lf 680011) (lf 891787497707929608) (lf 680011) (lf 680011)) (node (lf 210014640652382) (lf 9076770944255903072278) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 139277) (lf 123157382692916) (lf 139277) (lf 139277)) (node (lf 1564851) (lf 1130494775867523092) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1044912086343483404) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 1099005860212703264) (lf 3490135) (lf 3490135))) (node (node (lf 86441664369572614550798358) (lf 954849988058923038) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867589) (lf 1130538757407031332) (lf 14295867589) (lf 14295867589)) (node (lf 68727060930605) (lf 8781388847497343172622) (lf 68727060930605) (lf 68727060930605)) (node (lf 12215148598) (lf 8560172046994641551398) (lf 12215148598) (lf 12215148598))) (node (node (lf 15772016811) (lf 9298167918430513791028) (lf 15772016811) (lf 15772016811)) (node (lf 6510206993) (lf 1130537661385048152) (lf 6510206993) (lf 6510206993)) (node (lf 16443662547) (lf 1098979474081218580) (lf 16443662547) (lf 16443662547)) (node (lf 107214598225974) (lf 8781695123058330501190) (lf 107214598225974) (lf 107214598225974))))) (node (node (node (node (lf 1335435) (lf 138551552344142) (lf 1153052362060709992) (lf 1335435)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1130538762373087342) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 882787994900365334) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95117487743115) (lf 1080943082922950672) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 747682759690207244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389402717) (lf 7969741112153366380552) (lf 8389402717) (lf 8389402717)) (node (lf 3211535) (lf 1071946878649925664) (lf 3211535) (lf 3211535))) (node (node (lf 5704687637) (lf 13690912844) (lf 5704687637) (lf 5704687637)) (node (lf 16980123837) (lf 1130512368188047382) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 8707754992490189996044) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 9076545771971115532324) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 918828887755554860) (lf 319523) (lf 319523)) (node (lf 15638143173) (lf 140754334040102) (lf 15638143173) (lf 15638143173)) (node (lf 139104127393965) (lf 8781623034677966864398) (lf 139104127393965) (lf 139104127393965)) (node (lf 16107462768) (lf 1062957276547874884) (lf 16107462768) (lf 16107462768)))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 123151745466446) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 9002650693891923230728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577773750) (lf 9076536757075279380502) (lf 16577773750) (lf 16577773750))) (node (node (lf 43433863667727) (lf 138549069316126) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1130538755796418572) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 8707745983091911983112) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 127555697704992) (lf 3424567) (lf 3424567))) (node (node (lf 100615985488007) (lf 131956428636256) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 108862053597216) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 6124994650483552600078) (lf 16040927463) (lf 16040927463)) (node (lf 3359103) (lf 8560181053094384680996) (lf 3359103) (lf 3359103))) (node (node (lf 8412526040113556504708) (lf 864786791201767470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996997) (lf 972885282054144068) (lf 5167996997) (lf 5167996997)) (node (lf 131957436268774) (lf 8707538824106122330132) (lf 131957436268774) (lf 131957436268774)) (node (lf 810742501865848876) (lf 1071984267011932264) (lf 810742501865848876) (lf 810742501865848876)))) (node (node (node (lf 9597689991) (lf 9297870661063897497616) (lf 9597689991) (lf 9597689991)) (node (lf 532497) (lf 85221278220296) (lf 532497) (lf 532497)) (node (lf 6510288983) (lf 6051207670890045292552) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585662906428) (lf 7305793441184017317910) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 783713206245908618) (lf 11677581358) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12886417590) (lf 1044920335231418382) (lf 12886417590) (lf 12886417590)) (node (lf 140752589668568) (lf 1153056753664835592) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342663) (lf 1071965570347876384) (lf 3342663) (lf 3342663))) (node (node (lf 5972959241) (lf 7527091324072197799966) (lf 5972959241) (lf 5972959241)) (node (lf 581699) (lf 882795697320525860) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1062927584633028622) (lf 7449976939) (lf 7449976939)) (node (lf 1080971122617221136) (lf 1153049058962374692) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 860199) (lf 8855392014166615818286) (lf 860199) (lf 860199)) (node (lf 1062970472097415308) (lf 1130533262130511942) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 6125057704176870785044) (lf 132507192107241) (lf 132507192107241)) (node (lf 107214061289518) (lf 8707908145663846449220) (lf 107214061289518) (lf 107214061289518)))) (node (node (node (lf 79174032212100) (lf 7822230214356251344912) (lf 79174032212100) (lf 79174032212100)) (node (lf 64324987297813) (lf 1130533257969762312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1071931485487104008) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 9076843001849941131286) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 270353) (lf 112162400469046) (lf 270353) (lf 270353)) (node (lf 1466539) (lf 1130512368053829652) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1107962482066194444) (lf 1925315) (lf 1925315)) (node (lf 3440987) (lf 1108015258624950304) (lf 3440987) (lf 3440987))) (node (node (lf 122606218043535) (lf 8855392005370522796062) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295801989) (lf 138001058676774) (lf 14295801989) (lf 14295801989)) (node (lf 110016382146554406048989228) (lf 7305658328797149446158) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 13087801408) (lf 8560262118987189125158) (lf 13087801408) (lf 13087801408))) (node (node (lf 7315234853) (lf 918834385313693750) (lf 7315234853) (lf 7315234853)) (node (lf 7583932433) (lf 1130533264412213352) (lf 7583932433) (lf 7583932433)) (node (lf 16309182643) (lf 1153030366190682132) (lf 16309182643) (lf 16309182643)) (node (lf 107215269314624) (lf 9076861042636729712710) (lf 107215269314624) (lf 107215269314624)))))) (node (node (node (node (node (lf 90119) (lf 954875284275494988) (lf 8781713147352444665944) (lf 90119)) (node (lf 130303739125901) (lf 1080963973643878454) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473472877428752) (lf 1130538761970434152) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 8389566549) (lf 1153049057888632852) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624254603) (lf 8264961079325340647440) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 1130538755527983112) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056415) (lf 828752500516749320) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 9076870023447705403414) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 9731948684) (lf 131953610063926) (lf 9731948684) (lf 9731948684)) (node (lf 2056347) (lf 1071941933398343700) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1153011673955860492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490145) (lf 1108019656671526944) (lf 3490145) (lf 3490145))) (node (node (lf 8191210140077751713934) (lf 783720898397323308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027664488512300269574) (lf 972868789379727398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 972878684111962126) (lf 139104127639725) (lf 139104127639725)) (node (lf 639043) (lf 9003056034351061729318) (lf 639043) (lf 639043)))) (node (node (node (lf 1089541) (lf 123158389325910) (lf 1153052362329145452) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 8855446067257749012544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307530437) (lf 5239505895649074839560) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1071939182068498454) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 94568603549726) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 1130511268005314572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980386013) (lf 9076545756577952743432) (lf 16980386013) (lf 16980386013)) (node (lf 3408159) (lf 882796790993436704) (lf 3408159) (lf 3408159))) (node (node (lf 116560313360530) (lf 704590) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362592311) (lf 1130534358420930582) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 9076842996352382992396) (lf 15369543845) (lf 15369543845)) (node (lf 3408249) (lf 1044936279626416164) (lf 3408249) (lf 3408249))) (node (node (lf 1400995) (lf 1008900880974069804) (lf 1400995) (lf 1400995)) (node (lf 118760544960648) (lf 138003206307928) (lf 118760544960648) (lf 118760544960648)) (node (lf 9298226494919463764140) (lf 1153049057485979662) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 16913031292) (lf 1062958376059502662) (lf 16913031292) (lf 16913031292)))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (node (lf 7583686701) (lf 1080980466318360660) (lf 7583686701) (lf 7583686701)) (node (lf 47834326425623) (lf 6051198663690790535176) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852597337) (lf 9076545764274534137878) (lf 7852597337) (lf 7852597337))) (node (node (lf 81605370723245044590043142) (lf 112161729380396) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135801968320663) (lf 137998239006734) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034212510) (lf 8781623031379431981064) (lf 15034212510) (lf 15034212510)) (node (lf 3408193) (lf 17181376544) (lf 3408193) (lf 3408193))) (node (node (lf 100066162565254) (lf 774706002561171486) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581121) (lf 130852286480416) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 8707538820807587446798) (lf 16040911047) (lf 16040911047)) (node (lf 3506559) (lf 1153030367264423972) (lf 3506559) (lf 3506559))) (node (node (lf 127005875364007) (lf 918829986730311726) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 1071964473856475204) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 738671705165398036) (lf 131407344877742) (lf 131407344877742)) (node (lf 94568939372588) (lf 1108015263054217324) (lf 94568939372588) (lf 94568939372588)))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 794713) (lf 9002686722688942260232) (lf 794713) (lf 794713)) (node (lf 141304224653533) (lf 8707754997987748134934) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973581) (lf 138550143057966) (lf 1140973581) (lf 1140973581)) (node (lf 516123) (lf 1130537656418992142) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 1153003977374351372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342673) (lf 1062968266563715104) (lf 3342673) (lf 3342673))) (node (node (lf 253979) (lf 9297978755151535980574) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 1130531060825522212) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787)) (node (lf 11544059948) (lf 1153056755543883812) (lf 11544059948) (lf 11544059948))) (node (node (lf 860169) (lf 7822284277342989189172) (lf 860169) (lf 860169)) (node (lf 7449731087) (lf 140750777180230) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011731837160) (lf 1153011674492731412) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 107214463942708) (lf 9076861041537218084932) (lf 107214463942708) (lf 107214463942708))))) (node (node (node (node (lf 1335429) (lf 1135019269370642508) (lf 1153056759033544792) (lf 1335429)) (node (lf 130304812884109) (lf 8855446061760190873654) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 1099008061853302892) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 9003083046053221351444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7453250302387237781643) (lf 8855301925681393827856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 1130481581190922252) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728667) (lf 8707601867903835865096) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 747687700647411744) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 85222217744406) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1098979473544347660) (lf 7315693637) (lf 7315693637)) (node (lf 3195235) (lf 7231871364596804927524) (lf 3195235) (lf 3195235))) (node (node (lf 35736342749201) (lf 9297969755648862617644) (lf 35736342749201) (lf 35736342749201)) (node (lf 126457193447558) (lf 1062940781927301158) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823917) (lf 140749837549582) (lf 132507057823917) (lf 132507057823917)) (node (lf 14228676692) (lf 9003083055948826001446) (lf 14228676692) (lf 14228676692)))) (node (node (node (lf 4630618117) (lf 1135039058432458864) (lf 1153056760912593012) (lf 4630618117)) (node (lf 105015105872015) (lf 8855392030659290234956) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307415701) (lf 5534662808028219293704) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 918828891648401546) (lf 105563719991326) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512780695877238806) (lf 1044920335097200652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 972878683709308936) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1062940778772611104) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 14227783764) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 1130538756467507222) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 9076861010750892507148) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 1107986674409717796) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 8855446056262632734764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557845942408) (lf 138004548485228) (lf 127557845942408) (lf 127557845942408)) (node (lf 7584210991) (lf 9076870019049658892302) (lf 7584210991) (lf 7584210991)) (node (lf 878307491057238046) (lf 140750777417798) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 2617319431) (lf 6420178585559972954128) (lf 2617319431) (lf 2617319431)) (node (lf 7583834159) (lf 138005084799003) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151126) (lf 8559955857719852957704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206715971502168) (lf 972878684648833046) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 96216999387271) (lf 123156845821996) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076626847213796245654) (lf 1130494775464869902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517664) (lf 1153049057083326472) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195205) (lf 1062957271447273504) (lf 3195205) (lf 3195205))) (node (node (lf 5972877333) (lf 7822203200455068467230) (lf 5972877333) (lf 5972877333)) (node (lf 106115624304824) (lf 135250333057056) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 738668406630514702) (lf 15503777959) (lf 15503777959)) (node (lf 13087408144) (lf 9002983975657512042532) (lf 13087408144) (lf 13087408144))) (node (node (lf 1035923583015338118) (lf 954858784151945262) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1107993270875504708) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211053) (lf 972858889278324756) (lf 7584211053) (lf 7584211053)) (node (lf 1080971124496269356) (lf 140753864425588) (lf 1080971124496269356) (lf 1080971124496269356)))) (node (node (node (lf 13356032135) (lf 7084333429808762830864) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 1130511267736879112) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 747672307484590088) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 8560262110191096102934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 139279) (lf 12080234548) (lf 139279) (lf 139279)) (node (lf 1548459) (lf 85222083526676) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 882782497342226444) (lf 1876163) (lf 1876163)) (node (lf 3359063) (lf 140751984590880) (lf 3359063) (lf 3359063))) (node (node (lf 1302559) (lf 8855301933377975222302) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 1130534359360454692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68726792478797) (lf 7969732108252646506510) (lf 68726792478797) (lf 68726792478797)) (node (lf 13087653934) (lf 1071957877524906022) (lf 13087653934) (lf 13087653934))) (node (node (lf 11611234443) (lf 1008905279020580916) (lf 11611234443) (lf 11611234443)) (node (lf 7583948877) (lf 1062968269717995608) (lf 7583948877) (lf 7583948877)) (node (lf 140753663525096) (lf 972878684514615316) (lf 140753663525096) (lf 140753663525096)) (node (lf 1008905283517022260) (lf 8707836089169320017990) (lf 1008905283517022260) (lf 1008905283517022260))))) (node (node (node (node (lf 1335431) (lf 131948912164899) (lf 1153051262549065832) (lf 1335431)) (node (lf 1062952877763674252) (lf 1008911876090347584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089987672217763986) (lf 140754334613612) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104664461493) (lf 1153055654958497812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81000834017446539126980612) (lf 9298077826646756917264) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 85221546655756) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 972867685371379744) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 101165472858134) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 8560172032700990390284) (lf 16443580645) (lf 16443580645)) (node (lf 3309933) (lf 8707610890496253411364) (lf 3309933) (lf 3309933))) (node (node (lf 6509830161) (lf 8855301941074556616748) (lf 6509830161) (lf 6509830161)) (node (lf 15638143175) (lf 1130537658029604902) (lf 15638143175) (lf 15638143175)) (node (lf 139104127590605) (lf 1153030365788028942) (lf 139104127590605) (lf 139104127590605)) (node (lf 15033720928) (lf 891820490707484740) (lf 15033720928) (lf 15033720928)))) (node (node (node (lf 10000343173) (lf 95667175669776) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 9298167931624653324364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117540287063797563540) (lf 828740405888663560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 8560027923010472411158) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 25840603766799) (lf 10603905054) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091751) (lf 1071941932861472780) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338079) (lf 1098979473275912200) (lf 6510338079) (lf 6510338079)) (node (lf 3457327) (lf 107764488110112) (lf 3457327) (lf 3457327))) (node (node (lf 5838921751) (lf 15033172054) (lf 5838921751) (lf 5838921751)) (node (lf 516127) (lf 91269867290656) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 6051198666989325418510) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 8560172045895129923620) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049378) (lf 819750794927980590) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 138005219573878) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 828744804740546580) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1008895937332641822) (lf 1098997068683182168) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 4764852231) (lf 7822131135164449013776) (lf 4764852231) (lf 4764852231)) (node (lf 925741) (lf 1130481580922486792) (lf 925741) (lf 925741)) (node (lf 5973401685) (lf 9076464691784659927048) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1098979474215436310) (lf 2072701) (lf 2072701))) (node (node (lf 6420178585566483398790) (lf 100067235512366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105565532897460) (lf 1130511268139532302) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709958095064) (lf 1153051256106614792) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 972886377069330464) (lf 3211591) (lf 3211591))) (node (node (lf 2214764553) (lf 7822230222052832739358) (lf 2214764553) (lf 2214764553)) (node (lf 140750441922744) (lf 747687708499165220) (lf 140750441922744) (lf 140750441922744)) (node (lf 16175145191) (lf 891790796242812942) (lf 16175145191) (lf 16175145191)) (node (lf 918841536031588368) (lf 8781695104366632828964) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 2617548809) (lf 1135002771931119662) (lf 2617548809) (lf 2617548809)) (node (lf 1062962225558880396) (lf 1044943975603830854) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194665) (lf 1098959680723746836) (lf 7584194665) (lf 7584194665)) (node (lf 819750800632234030) (lf 1153030369411907652) (lf 819750800632234030) (lf 819750800632234030)))) (node (node (node (lf 139273) (lf 8855220860888101011472) (lf 139273) (lf 139273)) (node (lf 8929043885775664726162) (lf 1044920334828765192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765570287955020955674) (lf 972852292208558088) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640521278) (lf 1153040261929697302) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214731785) (lf 131953475846196) (lf 2214731785) (lf 2214731785)) (node (lf 1564843) (lf 101165472841748) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 1062926485121400844) (lf 1892547) (lf 1892547)) (node (lf 3539287) (lf 1108013059601661984) (lf 3539287) (lf 3539287))) (node (node (lf 86441664369572614550798350) (lf 86867190595614) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369609413) (lf 140748495478820) (lf 15369609413) (lf 15369609413)) (node (lf 62129722466349) (lf 9002749776382260445198) (lf 62129722466349) (lf 62129722466349)) (node (lf 13087719478) (lf 1153029267886997542) (lf 13087719478) (lf 13087719478))) (node (node (lf 8633859947400709554314) (lf 9298239976024551850036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583948817) (lf 1130538760896692312) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 1107986673335975956) (lf 16443662515) (lf 16443662515)) (node (lf 918841539252813888) (lf 9076843028238220197958) (lf 918841539252813888) (lf 918841539252813888))))) (node (node (node (node (lf 1597579) (lf 116561319477332) (lf 9076897090125446414440) (lf 1597579)) (node (lf 3154436111) (lf 8855392024062220468288) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 140754334629998) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 891795194289324054) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112709673787531) (lf 1134986279256702992) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 1130494775330652172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 1098968476816801824) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283283) (lf 123158993305676) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058221) (lf 972862741730230294) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 1153030365653811212) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 1153012775078117412) (lf 3309935) (lf 3309935))) (node (node (lf 352291) (lf 8265060173910305767468) (lf 352291) (lf 352291)) (node (lf 14564237449) (lf 107764488822852) (lf 14564237449) (lf 14564237449)) (node (lf 9298240007368016167116) (lf 9076770939857856561166) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 16107044931) (lf 1098986073566904388) (lf 16107044931) (lf 16107044931)))) (node (node (node (lf 11074117765) (lf 112159850332176) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 131948912230478) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834291348) (lf 9076437670186895654920) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 1153011674626949142) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 81604190059559036492267526) (lf 95669054717996) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669479) (lf 140754333827084) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1153029265873731592) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 129754720993312) (lf 3359035) (lf 3359035))) (node (node (lf 819742003734659206) (lf 138553498501216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 138001997414432) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 828744804337893390) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 8707755005684329529380) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 7822284274044454305838) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 1044942876092203076) (lf 7315497029) (lf 7315497029)) (node (lf 1080995317913796782) (lf 8781325800401094754324) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 819749701120606252) (lf 1099005864776204392) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 10134560903) (lf 6420241635954756255760) (lf 10134560903) (lf 10134560903)) (node (lf 925761) (lf 137997836353544) (lf 925761) (lf 925761)) (node (lf 729175) (lf 828744803935240200) (lf 729175) (lf 729175)) (node (lf 1711436585126035516) (lf 7969876227838769135638) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 783713206245908614) (lf 116559910174766) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12886417588) (lf 1130531059349127182) (lf 12886417588) (lf 12886417588)) (node (lf 140752589652184) (lf 639588115048153100) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457359) (lf 1098987168514752544) (lf 3457359) (lf 3457359))) (node (node (lf 10330573015638220111880) (lf 819741998834958366) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 614467) (lf 891802896575283236) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1071934784021987342) (lf 16040960235) (lf 16040960235)) (node (lf 1134996725959720976) (lf 8781713118765142343716) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 7046750217) (lf 1008901980485763118) (lf 7046750217) (lf 7046750217)) (node (lf 7449731147) (lf 1071965573368102982) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363565) (lf 828752501322055700) (lf 141303419363565) (lf 141303419363565)) (node (lf 107214061355054) (lf 9076843027138708570180) (lf 107214061355054) (lf 107214061355054)))) (node (node (node (lf 1138699) (lf 8264952072126085890064) (lf 1138699) (lf 1138699)) (node (lf 11363716799950764785684) (lf 1071941932593037320) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056413) (lf 1098953083653980168) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 1153049058022850582) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 79724190736521) (lf 12214452278) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466523) (lf 1044920335634071572) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 140746883858444) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 140753326932000) (lf 3318163) (lf 3318163))) (node (node (lf 855771350710796430) (lf 9298113863140357341214) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747289221) (lf 882796796832153638) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104396091627) (lf 8560036925811680657422) (lf 139104396091627) (lf 139104396091627)) (node (lf 13691543628) (lf 8707836071577133973542) (lf 13691543628) (lf 13691543628))) (node (node (lf 7315234829) (lf 8265060179407863906358) (lf 7315234829) (lf 7315234829)) (node (lf 7584096273) (lf 1071984265065775208) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 8707836061681529323540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1008913531800387648) (lf 1153051260267364422) (lf 1008913531800387648) (lf 1008913531800387648)))))))
set_option maxRecDepth 524288 in
private def p35413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e29983e9071146860d2908aa19f0694867443f806e01f221dc43b08f610fa8cfc5170bc21cd285bc53f216d46761c4919b81861a7c36c51998a7e156a8cbc2fd046d46562ad850703ea16e411e519385de08da147c28f05bd46461608142a31f0a5c2188622a31b0a5c16f4285851e0a14184518b8aba15f28c4c297024d461e28c83a6a30b13dc27c8024a3070ad418443cf879e0f2424a51818bee0c228bfc6630d0d1c3e398870f09cd45f60d281d0a2f71b6c2db86ff0e3d45e60428024a2ef006c0585175844216da8b9c2bf03a145c61ad802d06e545be2ee853d0b8145b62ee90aca2b345642cf516b8be618d28b4c5c90ab5459e2a190d0a2cb14f42e3516386ba14dc220838a885f10bc09251618d9e1b5a8afc48507a5457627d85c6a2b716848acc4fb0c39455e1ad851108360dca334c66906110b4629b844907150b3e16782f505a11a7e391869e854f00240a042a3854e0bb4151508b80de422a0a3cdcb02b63aea0a1c147002a050a8aacc711d7a07947485153834600fc0da51519d76372c0a78e1aa29f043409146258946188623484d68b53189427686208b4b16a427585a4a29b129c33e84da944318243058a20a2971a1c26e51498a4e06f28a3c083015545162e385e8830b0bc417584c50309450e253868683a70d041a181d2a2830cfc164513f8a06009289ec10d028144ee27484eb0b7d44e628f83d10b5144de28f90808c7b194434446398c7213d431e51358b3a1a1282cc16920b21252899c33b214544c617b8212a25f0d8c25184a50701137e0cb912e89bb137c23c84dc8e570ab43a186bd8e561af2897c189117144b60c48197032a25b2338c1970ce144ae26284d6a25306540c488aea24f020c056512582da02b2891c4110bfd448604180d8a23f0a14091511d834e07bc012511b8a7a16f288cc33b069d445e00b8506a22b14ec1c4c35d0711444e7e686471f7144461ae805b0715443e1358308a21b190c7d8510b808a0492884c1a50a92141a883c115082d22862a48061039d220610f887090fb2284440860710f92286304860b114133ee07a8cfaa20b1b54370473d8e7a1cfc3745103802a006c06c510183da08da87fc7390ddb1cac37645f98a0e194c2fc84948e6b14f42ad468f8e6a1a3c38184ce8e531ce432586918d221ca21b8c35b06e10e161ae83848dab1cbc36a50fda1fa3ab40ea8e98a1fb078c0ee8e8ea1f7120424983d4a1f3055c0a88db6a1ef2d0c57f8157029629dc02f8b20a1eb43d452d814b14b143d60ab815115d943be18a865aa09b41342ef851d0cc61a1483c90eea1e706942a48507003207422fac6530be943be234861ca09b177c28e86630b42167c34386850636129487784d7040e121c24485c320f24134836861f050e0c22878c35b0a160dc2877c6870636170c83c904d20da07b430f8295042117d62fa849499bf03d40778cdea1db186433740b3821a0492057c0af001602ca875c4a906ea0f52874c167065e04cc0ba50e782ce0ccc05e81768c1f18543078506a1cb18ac33a50e3862e15e432f418382d2060a870c4bd02ce062409a817321bf113c86ec6f30d51436e0c488ba8ce30654489412d895a19c2093c127001a04b286cc3c101290d660d180390a4a0a540dd435786b20bac1ab50d780da427a86ac67921a740ec38046a38e561a8a868c1a5057a0742867c54303a14336044822901ad432e28b855aa193152c2f982c10c75431e1398308a18b09ac16550c380360502860c321064606f285fc10d028942f61b181a3008e009285dc51f079a0e0285cc1ed04211c66397871895c72b9457184948da71bfc36950b78be618ea85ac10f0611023e0b6808ea167151c2a78238a14f06940e885430a9e0eaa352d0a70d4942c62d5823ca15f08a418450ad8abe16f2855c54d03a142a60d281d2a14f1cfc38050a589f6187a851c1ed047942862548436a13f152c1c7c365071d42761b2854f071d426e0d2854f03a542662ca83d6a12f1b4434cc7230d31425618e83548e2b1c8c38a50938be61872848c4a507a9423e2538321211b194433846cf8e621b3a845c54f03a11bbe38a87230da11b7e39f86ee8d271a4c36f5089a08e1c0a37ac7090de91bce34886f28d5f1b4c37f86aea10f0c6c834508582d205b406c50838c120c5432e50818abe168283fc5450b7941f60f68238a0f73af43238ebaa0f313d427d85bca0ef13a427585bca0eb12fc82750738a8a18da838d03b0e6541be25f85ad0ce941b618d834e84830bf4120506b834e06a41845067a0ce0d22834c1ed042d419e81a8678a0cb190c75d5063876e1252830c65106461674339505f8c861904772505d80ca0362364c6c90691416e06a8184a0b304540c146bb8e6e1aea82bc36706d2125282ac0a903620862829c2830e191c86135870d83da0c7c18446c9a08e1b1a358c31f042d171639786b08b6302f42d845c38b8613cc2e245b18b62357a06fc0b9207d037606e801301bd1a5634a86c88d1b1a3438684e68d6f1c8435b5051898619e2827c5ad0cf1413619d8686a0970434012504982d20612823c7370e69411602e80d8a0871b14820c73f0d4940fe26081670b5a0cdc33c8177207b1d1c355c7090d5540ee39f873ca0730c641a75037863e084a81ac73d0e7e1b12819c3b507a540c62b583030929) (ReplayFast.packedGroup 6 0x1b541c491a3070e138478c845722da0db41df8f168dbb17642ea8f1722da3c62060ce8f00ae0f8c29785db07121b5c36c86cf0d3e1b9420484c9099a3c4c1cf8f0f0a1611ac20c8373000600c40608ddd02de48f48fb46b581de015402b83e30a7647a436c86dd0d3e1ad451883a30742087c0638737147a3ccc74b81711c693cce02b91e90dba1ad429d821f03860aa41f186d90d3e1cdc06380c300061b9436b86cf22ae425c20484cd1e66386284bc5d90baa425c864916d02e23a6a799c2ab1e6543268b68e38a12f3a740b88e3a947b3a4c0b88e30946301548f486dd0d6a1b6434f853b01de015c1f1821f018e1cdc0ee91f88e6f1cdc0634827a40a447a412c50f010200bc0ff8097212e0dc202ac0ef00aa3a3c7889247099a0e641cd806324523c542ed84090dc21a6c78686450c8e432478e8f1b00a605c491080c704463c6202ac05507460e6c79d921d00aa0e8c1cd8f23043e3cec74a92030742017c22f81591bc200dc51890e5227a0434412882713be0d0c51e5179894618942418436947b45e411b46b3a0ee1cd202ac05523e20e6434ec1dd1e91015602a90fd03ba054c71b4055a41a47c402a80ef244e43f426681dd043e1a740a182dd067a4124262845f14791a7615482c11eb614e432181c31eb23d7435986e508121a7438891ac8e6f05bc39b81c2a2db14f48b6522d82e2031a85bd22d1af13cce75090b71d3d28c67998d03078244f487290bf05720b048248f4508f212141ea862b1461493e20c803106e5493620c84c908d5489e0319226a4970efc8785249a40a1012923cf1107323c4a917d247073248ba923cf3b072a3cd2913c3e7244e0e3c322854b0a8e3d8a86cc03101da020486c52458a2a156a921c9770266280a31fd0790c7d4906372840aa43b115474a921d1c6548fe28f8380a47b017c89e42b5856a051291dc3e7071e151c7a65239852e10d291bc33b06a548d62a3838ea46703f46a75231894610da917c39f1e6543267168f130c8a191c78e90c91e3548b69108d76a45712941e9522987ce0e3c2a38f18a44f0f9c1c785471ead48968828404a447047c08b511f805e447a910c5f32389487e28883728dcf0bac16944078bb2101a350c48509b5101e06384070d421b9a90ec1531e75486e0bf83410686072a90cc33d02fd485e2248f50a42b38d42208e3ca427274409c89b6a42314fc8b5520f84e2045a906cf2703ba3c32905c4a507aa482624284d6a40f110c2228f44a40b1b943684181898a0602901cf3b099a3a527a0c3e707c63d02900cf2f0c8a3c9a8ffc3e3108147f61db808ea3f72d7c5b08494a3f338dc0b88e98a3ef38b40b88e8ea3eb38bc0b88e90a3e70dc42708388a3e33cf40ee8f10a3bb17248ee51efa37644528f6c52f071147763728408a38314bc2ed83892377441420451ad8bb617547ab511f878243c27aac29908691a762ed85d91ea9025604a86970d39443683c91c4a1db1a0c1ab50e5821a44f40a2907b8682416e2629048a09b14f4856503187c60f846ba473f8a92073a39bc2a902851cc682b91ba8e5f01ac8ee472382d2470238ec5330e5d1c462af904c8e1319548184707a0f63b0a37fc5cf23590b461ae82d08dfb043c88f46fb8c82443237cc65121d906be25d90e482ef059c0bb419b833606ba1b6c35b06d90dbe1ad836e82f3059c0bc417582ce05d20b9c16702e5070e0ce81c287170d741c546cb8686416a1c3c35d070d1ab636586ac8d871c2438346a18d861a8236dc6ff0db51ae639b86b885d31cdc17446c18e7e1b02134c71d04d11b9639186e48d2f1cc434b44e78e22139a23bc6fd08ed1b0637c84768d731bec23b42e98d820ba2134c6b904d1456e331851d22b547ae27d85a0a3d314ec02d83e30711468e02b91a283a706940e9514983464522450c1a51141448e3299122a20f0da4883511580b64452096c6510259439e26090e6a3cf0cec83650c18346430285dc3632175433603390cc822f05ac08b45ff8ca617fa0fbc1a703ed073e0d281ce839b06940e643b986ce0ee20dec1a3037906ee0d181ba836f068c0db41b9834606e20e5c1a503950e061b183808ad719542b5466f8ca219ba336c6510cd909de0d48276882f0da420b41b5834606d20c0c1690301061e0b4818682ff05a40bf46738ca219ca855c06b2155459e0359166a13701bc84d5061895a41828f2c05700b6359a8f1c2fd05ee0b2a8f0c2db06320b728efc02509ee073a8eec1a5028603440e551db819200928ecc16f018d475e27185b684370a2c1844215842a0bbc10d51d580c60e3a8e9c20f0611474600d80aaa39f157c2cf4721867e1c820e8c061034a22842a4822b04620742147c34d051d473603091728d6b1b0c35a51cb876e0f620e8c1d123930acc18451c78a8a457483951c58a8a18d28e1c07d0016036a855c1a5058e42aa8e0c1a503a605fa8dfc2bf05b946f60d282bf0a9a07328b9c1a522e51bae38187370dd546ee2fa9107092946e6037909c86e70d6c1b951b786420c22845c1a5057a422a8dac069071d46ce1608638a2e715348b951b18a9a18d28d7c045016510a621484948e5f0fa42ae85cf0b6d1c4e39887128d371cbc34d471b8e461c6a8d6c1ff0a1e0f148c551ab83e608da8d4c1ff01351afe39f86bf05d1469e18f82a4a34b14542af85dd0b45)) (q (ReplayFast.packedGroup 6 0x18403e80ff1b56015c29783e307121b6434f80e31e6a3bf48128223031a03024bbc3dd073e34bc07a89771d063f9c01783c107ba0e641d18ffd202a01642ed81dd0c5e3c3c7c649779a5e3f1c1ee805f073e3f9c1cc83a31ffa405407a83c1223e176c36886e503ba10147c683e107c60af481289771b553c3e03083e107c640942158daa88ef1bb423b4d3b8a4a06ea69bc26b067e0b321eecc15182640247878f61007234dc0318f45202a34ec7c691a107ba153c0e787211e790f767a290151e1e3d8401c900907ba06ea69dcf451a7640527a7c5470bd13d1e18f90689e8b0e6c69b4f43814e0f5a7a0c51b03713cf60dc83dd8a4a0f7269bcd371e1e3d8401c83a50a3606ec7e38f0f1ec240241498e0b02b23bf269bc3a1202a3c3c7b08d3720113cd61f191c09e1f3c3c741900902a63bf2799c48309ad3c3e0f181d5202a3e348b38fc6841308240da4e3b806a01f271cc05d00f938ce0b888329c63150c28d8d7ba2fa073c0dd8721037135e629381ba9aef0c6c1a78d7585ee085a6b7c527037135b602f807c9ad700e40da4d4f81fe01f269dd00903b23d8469bcfc706b20f76323902887af0f5c23e83dc959716542f449778466152485446dd821a476c89e442b84661cfa214d2150886485a02ac42b0851014e02a8053246501560298d371a7601546b781531a9d015602a80530dba35b469b8d3b15962b2403083a31ae214bc6b491cd1af211246a7921b0c8235dc6bd8f3d03a240c4718818d12ed34de029805500c238cc02980550dba35b471c8d6f074635c41cf8d6b0a1601846ba90310ba235a415e90bf1a6e00c47874e399a9e38e46b891671ad138e68558d790882133429b80611c6238ce2a4917d057a35a2718cd75206217448dd83849c5f110c7174b61840e158c6ee472386720d4238ec02f078218be20286e30dc21b3c36a91f2880f015c8d1822323350a3e135829c818f15340e740c583ea141a060c0c7000e0312029c05500c21c8c1f18057080e47340298b33166a3a8429b83890db21c6c06083a30a86459c74b81cf1c32190c10e814f1d3e3a8c6e38517051e156c0e885e31d3a1c7474d40c187c6015c8e68ea10a6e0e2436b86cf1d3203043208e971d3e0e7c749850b01de4704264846b083210c41b980311b8d014e02a8407239a1c8c02b83e300a60e8c8b38b610db20e241c3862f242a110c7a84b6180c2150c0e7821d22ce03b434f86e51c66031c26690970811014e02a8407239a1c8c02b83e300c22d841cf8e390a9222848be821d057a014c1c483870a5e18bc7ad405381da015c1f186d70db21b3c34f8053018638dc71880032382142c92683729c7303b402b83e31c763d8c8d182230db21a7c71c80531c7938ee076805707c614dc1c486d90d3e38e490d8de11c76088c0638e37031a470271cc2bd0396050c10e91d896c303b4203872300ae0f8c02a8b611e9214bc1c486d90d3e38cc10e822311423d32719c053018e38d40b782bd02852d860768055080e4734391805707c613348e08b6716ca3d6c5b0864303a23d6479e8f5c9bc305c42248976880f3a4439183e300aa01840768de10746150c1d081cf043a3ccc8558e3322da101c79a8e351e96014c1df85d90d361b84202440781da015c1f184cd1e423ca48fa83bf080d38ce10e8f2501da0f8c2668e391c66145436c91dd0ab53cce3918de107460e84076805707c63ccc8b68f411e6a3d447a58537077e176491283889e8345b42668f2f1e423ca48b183bf0bb2490436c4f338e4637841d180ed00ae0f8c79284cd1e5e3cac8b185d5237538e607683e3099a38cc36c869f0dca014c2048e3b0b9a38e2719c05723460e1c2218e3a9bc33c9c02a80610e4637841cf80ed00ae0f8c29783890db21b9479985db080a3cbc7908f31077e19047948f2d0e2238ca799c3e300ae14bc1c486d90d3e03b42a690ab039e08748fa80c69c670f8c02b852f07121b6434f80ed23823cac111818d018d378679292012156054c7174d73a20a0e225b0c3e31eae46b48dd91a2947b10cc1c0473789e6167a391c05500c228f491787371ae62d7c5b08e951e4647347a286411e863d1c6f0917d057a38cc3918f3303a23cf6148834d05bd3cce0b88f410c5625da6f0ca3d245e1cdc6b980550a163c8c8e68f450c823d0c1b58553074a3a542ed80ef09ea13a42a4918f1e8237840188f0f029638ca787c061057a072c0a2814305ba0cec00d800d209244cc03e84c5020e11ac0588419077649241b94ddd810a07da6b9c5db01de015403083990a9e48ec74b8f252116473471a91a1039e3d4415b821d0c82014c7a78f530d361b8420283bb077e3d2c388851d0cc608f40fa81ed0b4d28f602a8d730dba3cf47918e9522ce28f26b9c0550dba3c8c32291cd1e8928f60a98e329463481c719405380a648b239bc7371e7a0e8c79d473787320e6c7a440c181823a6236ec0550d6b018484e40c19d2219148e68ea080ab015491980551ace1ad46b783a301811ad602a8d670d6a35b436e853b23ca353c26691ef20621cdc6b883a11ad645b46b983bf0a1e102c37186e10d9e1b541b6845707151cde3228647216d1b762ed85d90baa35c46b9916d1ae91ad61cd80c183ba35c202ac05500ae0f8c07786b51d1e030478a83a307423c4c78784cd0dba102437186e10d9e) (q (ReplayFast.packedGroup 6 0x4b940f081e725de4bc617f848f15322abc550851b0a8645cc97b52ef8902124c969830305f2261411c92e503c24bc41ed82f1042e4b5497752f98e2e1b4c1b852f78a0e4bd696685fea5e3011c022899915e14b9618182f9130a08e496982f1042e4bc497a8a5103fe4b941b592e903c629dc534916722e6296c542839314e211241f089a4a5cb4bd452881ff05e20c0c10b849309020f6c9728a6ca5eb0bc4181821725a6124c240803b00720f6c96892d5118d4bc62498481156e29fc0ff803b25e14ba6974804700762982974ca6d00722d724ccc16b02d205345ad8b11057a04fa4c2d2e9130a266497652b9896e4ae2979c04515e14bb653092d903ce073c2a18b649333261497492d903c2078c0e7854314ed261697489851532078c0ea8aaf25d62a724c2c48109264b4c01d83db05e20c0c10b92e925da4b4401d898513322d724c2c03b03c607544c283c5177e4bac5bf52ed96da078c0ea92eca5e30f6c9728bc6a5d30bc41818217092605ac240816d217a0f6c9748bc725ce2ada977c1ff118d4bb65c98bff25d7150c0e752e98902124c0b6816b217a0f6c969803905e20c0c10b92e914a2076c54e81cf0a86079c55752e983fe4ba44ccc3c5130b26142da8998a5d329b40ed8b7f039e150c0f38bbea5cf07fc972c3c5118d477e0d291dea5a34b949688ab2a5cb07ec0ff8b68a5c74b8c111821f17254b8e24984890902123c566822115c54b860b6816901c14b760b5816d25c14b4e96982f10606085c0b5816d25ba07f40ff8a9925c306e40d184ef00494b761788303042e4b7296fc32b06911f0e0b5816d0f861f1401252dd82d605b43b3876900494b6e96b83a125b34b640ea81e114c94b665ab81db14c14b5e96b81e303ba2d5a96bcb6503aa2e2a969c16b02da2acc969802503462da40fd82f10606085c3b352d385e20c0c10b92d3171e4b5c0ea8b68a5af13bc0dc52d382d605b40d2802509de4b4c55992d703722da296bc1fb0ed14b4e969848109260d8c1ed81fd0f8a4b561e183bf15494b4e27792d303fe1da2969c1b915314b460fe8a9882e704d40b946f989560c8437c52cf8a9e01bc78752cd852a06da965c5810b1a141a964c51f0a3a10d2963c6550aca1252962c1f30479162e1b1836707a515fe2c5857f0a0d4b0e30886170a0d4b0625a927921a6133a95fc4f509d2188a95ec3af074e15041c752bb868204f40bf52b982ee1a9635284cea56f20f40c888aea1ff13a427985a70bd1198624f860d0cc243fc94a52b58ac20ee294ac40f08b2109211fc337252908ee11f82f70475438e24d90e2a56716441e95277897a49da958c40f0d814abe8f18238a47719dc8f7923aa55b18ac947529f894e4a7a955c52503714aa624e9082a54f0c7484652a5863a1a041aa529789860cdc3199296a547019c0e5528d9cf205c46d04739a51a1ce2828c33720a14a8629081b8a53f1a04846529d8942197a94dc31923d14a6632591ef0ced4a5e09c867b252b40f40bc50b1816a42c2949c521036d4a4625090e2a51f103c22b844ea51b1bb4212528b8b1e4a262c18506a50f0cb4929c4bb24a54a163159283865a19da940c51d0b3d49fe392864ca4fb4344227527b8d861cb293cc4b5236d1cf620784570c56109439e8676a4ef0cdc92952578646495a93ac4a509ad49c60519270a09f130419b904ea4e716bc33c5271813a0092937c26b054149b6053859d246549ae24283d8a4d3130c8db5163893e192c8b1865ca4cf122c1ec5265814e042a931c5550c99495e2539256a4c315240e6525f80ce08f292ec70f0dad496e2098116a4b307140678236a4af19f491652558cfa1372929c62b0ced49463999082a49b130405e8178a49314840dd52478e721972920c31b23d148ee305864aa46748241ec46498aaa1922917c0670049425e2769096a45b164c84652298c5a47c48db52278b2a48960538216a43f127c8414b2b95060544595463f8a8a18fa90ec31d23d1466e1a1919aa4370cdc33b9217a07a05da90ac5b50cf1481e3a09203a08e420a8f9d1f31255480615291f985fa084a898d131069d47de24f86070cb947d6316902ca3e716d447251f18c9647be3488742a3d30cec1aa51dd867608f28edc6330ced476631681370559470625f91b7866218b433b51a3890610d28cdc0d120b5463e068823ca2ef150c0e651638d221ce2872c5791281434637a8746a1931ce4348864ea16f0ee424a509789f6167a825c33905aa40e2818c12f0c4e0b32814c51b036d3906026804f00a23902812c51b202b00e40dc500980ca412a7fec6230c3a09ac8db4fe78526049a7e3c51b0ab53e36210921e8857019c2154cd5808633527b0d17702553d162fb82769e7b146c39a4f0f8a4e011c6bd4efd80d64342741c0430a4a0a6c0dd4e0b8a4e011c1c04dab89f613ac3114d2f808e38c266ac51b182b0a4c0dd4c138a260dc234fc3b50ad50f7613582cc81831a7c6099015018233540ed81e11f1a3f1c7b0916700860f747414c138182079c66a49778a9e073a34fc0c119aa1a7c0f08f608d3f030466a8fc70d3e076c7c6469f818233540f390150a36459c0dd8e8305260f760a68e0a8183305460983dd1f8e25dc01a83a3202a078c0ee8f611f1a08240e880c084130a3410440c187ba0e647fe8977006a0e8c80a81dd1f1a) (ReplayFast.packedGroup 6 0x6ae0d582f1060601341088709092612041b183d505f24b843e382388d2f07ec5ae41ab85e20c0c02682110e12124c240836307aa0be411b81ab0d2e4b8c3e3d1a525ad1a5e3ed87dd07820f8c56a41ab953a2a3404bc3e3043e1f72026c16d02d642f4249848107aa068c0148039004a1c240268a9d012e0e8c0ee8aae812f2a5c24484811556135c266879a809b05b40b581a30072009485e852125ca2dfc01c8481091e2e7c1ac8bcb03760a4c57c843d0f1e077420f8bbf07462ef2014c09700524bf444993030e1206ac34b87c707822aa402684e08f8f2ee41f083e3178e2b542af85dd0a7a170411981db16fd1a5e014809703560eec97e889326061c24249830302d60bc42448481091e05b485e8211234a1a5c0f091fa8d2f0f8434b44e189c22aa20d5c097112606ac97e930303b6078454e8a99154233548b38a91029a2a520d5c09700524bf44499303078206ac0ed81e116fe2d745cf8cd522ce2bda0d5c09700520eec97e889326061c24181816b05e205b485e8211234a06ac49585d50d2f07845b641ab8bc605b40b590bd035607ec5bb41ab82da05ac85e8363091212043e38025073a0df426a89a303c2269c2308b62812f00a41dd92fd11264c0c384830302d60bc40b68a5114e20f0453690bd042229848d281fb14fe17541f08a59135100a638492fd11264c0c0b5816d005229440d58a61217a29b48b687ca800f00bc202871d0dc6001c34b80968f9729c401780f502da05a453f85d507c214cc2038b1714aa1b8c37080e10d9e1c6410e91d706e106ae0148a51112629c497e93030e120c0c17881ab03f6084496c8a6922ce45cc52d8a85089245b44d283e114fd00a607d870925fa224c981851502d605b40148aa900a2076c0f08a9d153242f49829307154a17242ee862f09c30f8455b404d87c64bdc546402983c2013497e88932606124c181816b05e21224240848f02da00a410891fb25b22d6c0d2916722e62c445b984490f9626744cc802525e643ea014d2fd11264c0c01481db15f62e0a014c04d005203ec27093110dad266e5e3899b15a9138602680fb25fa224c98184e10e11266e2158b7e89c300a44cd84e095ef2be40a68b1893373354028816d02d642f40ed8af722ce45cc4cd8b1905a22f3a57bc16b02d22bcc0a681411625266e02885150a86459c4cd83e1260a17749868b06933745a431744e180a205b40b590bd00522e7c0ed8b7b09c21b8c57b86d10d32266c568842b17622c5e2ea83e108092bde0b6816b217a2e7c0b4836f08324bc457b8141029a2c5a270c6cf0d2e0dc44cd84e115a20e2421583e11761013697e889326064bb4028804f009a2e0c58d916717454bb60fd92fd11264c0c0ed92ed17062d7c57dcba322ce335458d814d15f54bb612b8253048607ec07d92fd11264c0c384816b02da4bb420286e10daa0e24299930f217a45b45b652ed84ae094c12181db03f605ac0b683e107c64c3c85e8b5716da4bb41198ac8a61f07ec0fc92fd11264c0c384849309020f548d2930f160f2db45d88cd5160d4c3e18182f105f2053446d890b1242178c2ee83510472459c592530394ee05ac0b681e126062d92845c1e116c9224e97e930f14ee05b40b583651126069401281e116ca010c57f908b029a2c82845d08b17514c4634b809aa61f0e4c1cb92bca61729642ad4a758422169252cc5e31511224e4498a6514a24c2c3848493060605ac17c8481091e05b496c8a69217a33541cb83d514da296421b8a75078210748b6823914fe08844e44893a616124c0b58481091e05b407d81db25b22a745bd90bd19aa0e5c1ea8b7f086e2bcc5c383c1083a042c449530d829a2c92985d2fd14ee076c5c5530984724b82983c029005a2a92982c5430ab5429685285a096b707845ad52fd83ce4bf2981d0bd07514c0627d85a6a5fb4c0453f85d325fa29b4528911f078203d436886e5080a0f9c52a810b2109101e04080e507d2101a980c7090abe2a242ef81dd14ca15242de52ff80ae467297ec16b02da42f497dc1e314c14bd6028838aa5e305ac0218124a5df157c884523982d6120424781252472048a974c2bf0c6d4b9e0d88210a27f05ac0b68501227d4b961e08782a30b05ac0b69184a5ab15041d352d389e6169a968c41d1235261603d80f525cd1c2638482f10606085c96992d51786261453d803925a2120424983db15664b9457080e500f64b9e1e08862a5cb05b40b4807b01b1261638482f10606085c969800f002226148cac1e717f526160f08b690a36124c18182f903b62e3c5d68543039e2614283856b0856465296ac03b14f6011c0f08b689337020407280968e130bc4181821725a61c244cd81ff0926120496a83d9078603d497752d5933600ec01b92d525d22be459d81d503c6052c5bf8b9f177e459c58c52d58902124c01d83db25cd266e249848114a200ec01c803707b64b4454c81e3155e4b541d18a91154a12042478aab086e10744cd4709a5ea1c2497b81e7155e14f455792d3001e00441788303042e0be40ed81e1153a2a6497881cf0a364b9297bc16d02d2038411981db15394bd61e1849309020f6407881ff00e60bc4181821725df042c43152e589f64652412c3c51049261617f848f22e64bd2384d2d3001e00441788303042e124c24482f90902123c38489850472)))) (q (q (ReplayFast.packedGroup 6 0x2bc01f82128e1300f405540978e1229ec04b8b690742078c5fd4709951a025c3848ab306060bc4109810911012a5e0b5816d034a01bc0124a7b812e2da43848ab3092612041e98a7b06060bc40b68035042602c2546c09716d21c24559830305e2084c44080ff14f7078453d4881892612040b680af015601041e940978e122acc249816b090205b401f8a8d171e220485e83d3224a025c07f8a9c812f1c24559816d007e05ac44081a3004a0d945ed8a8d171e0c0c17c8ae1046e025a440c88115522c8a440caa117b62a345c7830305f204bc54b8ae107c608dc0778aa511012a5e02e8a9695532a345c7805f15392a9605a807900e12a860318a9794f62a5c546c709156600fc546806700c201bc0358ae117b60f8c550851b03762a945d68b2317b612042478cd5052a0e745818c0f08722fbc221841f14712a963848ab3092600fc24083d302124492550d19514f52a36546816d02d6068c3848ab3007e00941b28bdb15c20f8c3c44a8d8e122acc0b6803f02d6068c012836517b610ac6058a7f87c21e22384c0910e122b845468a7f153b076c53d4a8d971e019c0144a7f8e122b840488a7e8e1305ac0b68a9d14f61c245c78aa107c62f6c1b2806307362fec552802503462a32552c03915192a8654e8a7b01ce2a8403c884095432a7453d8493090202441ec8aa117860f0448c4aa18f0a06aa384ca9d14f602440308708953b039c05a809100e62a5c014810500de47fc5ed4a9980d60af40e54a9783b62e3a54ac169152324340c588b2951b07645b44a85898605da53fc05d0e11294600480e0930f48141b8489180ce0382270c169130e05a427046978d2e22445284a7183b62e6a536c1390c662cb252dc1db172529668738a55a0860d22528c30305f200a4033823900ba05a44d3c10b01b9224e44989a587ce0f8c5ef499d82d605b403d802513331de40cc879692ef01bc4bb489389261224240848f15c60f8456c469791220c0c17c802901e208f434b8061020a224c41b84930912120424781690492214c05e85b515c5224e438824911111a5e181889105f208f4078889301e604140ed92e3159a1a5c5c94893820e00a402f848900c6267444882f901e2124c2e482f109020bfc26b8999107a14542f183a10aae0f5416e82d3242218d433784fb0b4e07e44498199108d2676181889105f208f40788169020e0e8c4c292e310de062c42748919122041c4ce49a395ba0774566499d9122177c2ee80f10052122424084db133203cc413806f03ce2b748ff8bd69337079c5a1499982d2018441e8985130f20cc0c9c193108d26165a181dd166d22462ee802900ce017441380f2885f05ac217482783b6079c5c547c3898649a481e90e881e700a400480f314aa019c41382f106061f0c10b8f4125b11f0e413802901e62954034806700ca1454532830305f245b453f823904421f0c29f930a904f00a40798a5500ce1f3653281dd14ed1f0e52d8a6514e20be417f8a8505a6112415589b88d2f0f9c43840f3805203cc0358a5b016a03c40b481011c662972079c0b506060be45328237043e03c4080883681e303c401480f701e603ac528805d151903c60148a9701ca03c4562805d14b9138695b888c809b412c8be4029904e1f0c02684e10a92073c10e869701ea16ac01481a5035606fc3e68bb9133614bc02b808107c646723e6c16d02d601340d287cd004a1384215869701ea124c240802903560f541e081070ead1f3641387c30bb61c240268029034a06ac270916d08561a5c07a80390f9a0f0488f86d10dca10140f18ac907c62d7a413c7c30e12013401481a5035613848b6842b0d2e05ac0b68365004a00e401b87cd223e1b4434c81e315922bc486c8b328f9b00e441347c38e1201342498481005206940d583d509c245b4215869701ea0c0c0b582f102da2efc1e087c306ca009401c821116ca07ec46347c395ba05ac0b68bd707c62014448807b00491a5e27087090d2e45b45574697809a13842158a8d01de00a40d2816b02da1a5c01c802506ca2aa41f181070eb11a5e0f18a9889c300a402681a5035605ac0b68697007200941b287c30f9a0f0427087888f9b0d943e687888f87124c24083d50f051a5e014804d130e1a5c2498481034a06ac1ea870906060bc410887c313322614413cbbf03c62d723e6cbb907c22f1a3e1c16b02da00943e184ef09fa169c2d187c90bda0fb433e87cc8d2f07e434b87cb80724b7234bc1a50d2e42743e5469783561a5c41389999532078c557482781ea07ec1e08b6516da209c58b46978d2e2a924c3c30305f201342a18029039e08f42498481034a06ac1ea816b091205b40b480d900f60e8c01284d70fb5224e54b8b3d168e2cec1f080078782001a401c5e30ab51f6e3c1879b07da1e22330c11d0cc11f2e24984890902123c55481fb23f51f1e2af916e835705ac0b6836300760092026c1ab009a00a424984890902123c96b839b170607548fd41ab809a1f1c17c83030f9608dc24981ab05e20134108802909024b6c1ea87db0782200c44981fb1309224e07a8b5723ca2b2429d83e30102087c8ce480382d605b401287c3100607ec1f18ac88fb72d7456a8b7f03f60f8c10f89868f9701343e592d70e120bc4181804d042200a48d283a121f51f2e18182f926111f1e54e81d51531) (ReplayFast.packedGroup 6 0xc4432e51598c7a2d528a4c1ed0642164c339913f852a084a10cc31f04320a72892c595042904b62c8812ca22f16541095113897e485287dc32b16ed43de5b18748a1bf40f40ba5031962240c40ba50d983522faa858d05121622a12869c47924d542f632a81f1061105de2618176a13b05ac136870c981f035460750958c0e11948b1508b8b1a14a250bc0b9142d42166a992a31d49414e0d89126a0870b347c6c06b039d3d8630e82a08ddf1bbc2be4f4589522dea52ac32b14aa2bca79ac37507ad38ce2af82129adf0ddc5c34d4385fa0bbc18180c498270bf4177829e981f034c0124c0b83ea2f3a602c26f0bfd2fee14f82a1008606e24cfc575133d2fbe250891e97d709b40124bdf863e1c34835826f0a0d2f6e254837516ba10d257dc06115f52f5e5c3800900760e3c1d64bcf84722ec411e4bcb876a0edc0fb4bc78902124c44083d8978701041d740c5a0d603141844bbf86560c9c4b14bbd807e3d025dcc06722e52ec6033917c975b09bc1844ba986c60d941d24177816e05da5d1cd5b1ac619146ac4b6d863e2db25cfca5521d12e6e0c1904900ca036a5c9c04107012e3e00d8144971718747844b87875e47541d24b8380c2072a5bfc1ed063e2674829821096f70dd41e94b77817213040bb4b73836208525b6c21316d30a0c1844b6583e21a7a5b1c69506912d7e1a0830896bb122c1e94b5b8ae64a72387cb19037200e41d7452986ee14a210cc2fd0431180e301870e96af0c7c0d98b3d83da084a59dc5b90b76141a59cc0ef1e692cce253926c95670cd49394aa983122aca412c0671551198618a866082e712f40b940e581ca2092594c4c324350ad608982b484d306841344b1189862c42583c331160d2c960198c12964714949664b2180623e3258fc51b0375082601f820885a301641684b1b867a416a2e7c3e90b9e14cc111855d0b6d2b4688986410c8a3eda365c1690d950a2e1458ad0947b148c51e4a9786ca2a5a58cc0471add2c5e18e929e9627011c8a44b11866e19da583c4bb23b52c0e25284d495ff12d42674afb80ba08ea57cd0df02e92bde175821295e712f409a817495e319fc84a4aed898a1a0c26d4ae3899e434c33b4ae188de11b4196862b24fa19da56ec239047a020c9174ad9862247da1e6c4411a850b962ce812c85630f1c1e68494855f0ac417282ae83a7074c0c14ad5807a3d82568c10f1e892b36290820b037128f60228a3c9593017c85f4ac5958a079c0ed8d7e958b30d40ee8c3a958330d40ea8c3294b705ac0b68a5a956f14748ac4ab3831a211a557c6cf21e12aae03280e0954b01745524aa1814e167a544c515260929de2ca80ac94e3006488b4a658bc6456a530c11d1071296e0d1803f0049269e10680b0934b176c424499d812e200e038899d104e2694270802900de1f2e038899d134a13840148697104e019c035830305f2079c5eb8b2115ba269c40187cb047a2ffc60282231541269e1f18bd6934b079c845499d80e206ac0798a7709c24bea401c071104e152434b8efd03ce07845908b650a421384014800903760a4c0a68afe8d2f079c5d44071a2da01c45d881ab100613840798071005226940378ba300ce2b441f4880309c200a40d580f300e2269403380f1020a2102038c0710a2a200c2708029001206ec8cc869705aa18e2038c0710356200c27080f3005201ac036806522da296c4d3899d03b62e0a4d3c1db15992676014806505f201ac181823701e20fa4971810110e101c640184e1005206ac18182f902d226742a085430a7a01c411c89a6934b076c5bd499d9006138401480091e8214540dd8019035603cc17c82ff133a0b344d2855b0bc629c24d2c30305f2019c0e6916d047926760d1851505fe123c14a85ff2512156a270c03f09c1200e0d592d90a86200c3ff8a88900706ac96c81e10a862ddc3ffc51510051f2e18182f9237a497c8b9442f808a10ba388c7cb0e2229da081c03d02051f2e3e58b8b03ae2d923e5c1df03ca2d5a388ca6503b22982270c521041a06e20d5caab05f206ac178834f09121f2c031805d152a05a48948061001205ac24082ff00f2138426d84d708d20e8c09292d7134614840dd89a50e220a823e5caaf15560be40d582f1069e122424082ff005200d43e59185227e01f43ff84d707464b5c8be863505991ffe3ff899c955f017c0b5816902811ffe557818d03161ffa557c1690ec92aae0d58b38951b2a345b14aa9a10a2a9607f8028953b0fa46f04225844a0fa4909894c83570c0c17c8481091e06ac54e805d00c2018c02f823716262b0458d81dd03aa087c5908b1122da33541ac8b2507422bb4594843d07d22c6421089ce953b06ac0b58169005200d48c287cb153a0e841d1923902822c3c58f815915d92a7696b8efd1622078c59047cb841a1f2a0d5c1ab001200d40144a8d97d607645c341ab953a06ac552805d00c22a32552c1ab153a01f401480ff154a2a3696b83a324722a340ea8052954b4614181816b05f205b40d29173039e009411e836500a6078c8b6816917ae2b745a18c0507c637820d5ca9d154a06ac0d292da954b018496d4aa18892274254ec521037606e4106802900ba0be41818061046e03c41498a9d22da4b8c03c8836953b00a4030898521ee052c0ee8af2951b2e1c0a78af294f70c0c178816d015a)) (q (ReplayFast.packedGroup 6 0x15548f7d1ef0c994f36144807ca65b0cc49964177866a05da9c3c33f270d45762ba915ca7970c4432f45f98a9617e297dc11d2529467697d919ca7931aa435e8a36a5f71aa435e92fa83d707ac18982e8a5f718b451b51bd8942420a8aec6090cb528de13391bc946b13d48ae49b1866e26be97d9252933f267c51b89b10aee29324cfc9af0ae6267a4d7ca35135d0b9619182e4a78f0c8c18453c58a46188a9e1c5210b3d4f062548495079210f29dfc5f70c3d4ef619f907ca0cf0cb483353bb882a17fa9dcc0f519d930b607a80fb18594ede1a184f909fe16f499a53b589f213fc2de53b38036003405653b1a08240ec15653af8d0a49029d6c30d27454cb625d932ca75704744984b5b862a2d6a521ca4313c616b44e94a438b5e290a9d4c03501591cae09b872aa74f0cf49d2c31b06a94e8e1968348a7431b149cfd03b24a54e762a08506a73717cc95f8636a7330cf4578539785de0d3a395c3310c661cac58350a58a3a42929cac52127114e4e0e28236a72309c4184538f83da41a49c6c213271700fc58f5389807206ea9c3d041207640c417e82aca70b145c2ad84f50c3d42c628d82149763150c5d842ad866e42c213fc2670e821d0c35d86bd0d2209fc156814f0c954e0e01b8122a70313a430f537f83ca3f0a9bec0471af14dee28b861ea6f3003400a807ca6ef085c1099375807e34ea9b9c01d001e02b29b8d2fd0d154dbe01f803d05394db649e83f712514dae1a1834e941718b4505536986762bc29b3d12126cb01a402e83a8a6c70024092536186422fec339535f81664cca9aec23d0472019c890535b8c723f429acc01f002202aa9abc4c3066e05d29aac3210c324d4e2558672950b0cdc54241c984aa07229a8c03b07ad4d3e9998039053943262aa90c923ed4d3628b861d269713d42ad534986324462864c4650c0e432251ac57914694d1e237844ea68b146c28b82a2a6870184867534196320f5a99fc51d0b4d18ee27d84f30c754cf61ba843ca6770dd485053398a3a168299bc06b04754cd60d381a50471485e82883370986485a999c29d261e06e2998c05d22414cbe29085a0a65b18cc33d532b8a2a156c994c4f30b4104f609e813b00494c9e991806b046d2eb63298baca64b00f401f82a2a64708f411b93218a9245f298fcc7918de0764636531d8012036a0e4c1c9119d4c6e005807ca63338ec01a8013015529162328a44a62f434422541618d521a8c0b0531589d61872989d04723ed40c6261833720614c4639991f6a063410481d9030a61f0a7429282a096bf09ac5af4ccf897a11646674bfb853e14845fd530d862e47da985c7470cf54c265e58308a60f02dc5944b77866e2dda981c03702494bf625685910ce54bee3a386ab15e54bce032813ea5e301dc0b252e58082451a971c3bf164949ce19e9048a4c312a41e95039867a40e2917c631081e115c09c844ea3ff123423f843695f312f457c513f8d164232879ce3b006a47fa4a8cd6d1c76018416945e78aae17a2144c05d00c208da0e4c1c925c9073617e8289042507260e481cd12a20cec0f689bb0b0e16642b692410cfe0b54328899d0e1a437c13785e70e6a43cc87e45e7839207344a8833b03da26ec2b6899d0ca22dfc920867f05aa038c11c91330bce019c71d92fa9377194418f8b6d0426120414a867292a326ec4a850df863e0a0c97149bb93762bc40e449bb839a072417b834b1376164c4a84a178702382c020821093770c7c89f866c839b479c0e6496389ee13f42de45e783da150c5e7831f0e6a45b40d9821286a300440118124839b0c7c91781cd06a2412c4b1435183920c7c33f83510672092c4dd41cd8552437c0e481cd24c2150c4a8867f0b26179a4b6c53f24e618da4a8c24b04c2278a0e4c25d0392254419d834312da0cfc4fd862d142e2ca296bc1e703b63daa966c1630d514ade3168fd0a4db18ac5944951a5ca072419c833d049626ec3e18950a1bf03bc95b926c999f103c57c41c984ba07244894985866e130c86f90508b73333c0f18c9683934bc44c292d703da038c2dc81c90a864b3403b8a5d25e516e618f92d725e20d5416a8985034a07b48be8bcf0032018434285b90bc2266c52e52fb80ee4bce52f8c790e1a078c1418c6ca59b0c7c71d92f294d33bf45d8817e941718ac50546978d2e29a24c2c31f06aa4b3496b81ed046e41f418f80e30d0a177c2f08f47042644840d18019130a16e28edc33723b54bde65481dd199d4bce973807ca59b4bc496b81ed046e03540b4907d063e0d5434281ed01c6177c7a38b6d1c764b32978d1e725ad4bb613582c882c71a8c0b152e584ba244a971c20506114b8663781d518d929de53b8210a5bb060c0329048a5af092c47152cd81f6297a95bc62d16514a7e17e8210a32b4654654526da4da25424b1c96313754a7620b849492c7283c8f28962a5130cd4929527389da156a521c5b5148549b60e08ea4a38701748e151e58666479292fc05f028948e635e82aea3b707b411b907d016a16ac8ed8a84a45f0cf41a7521b80c2031a90ac23d046e1524909c06122f916e65ab85b90b762cec3298bdea3ff004c05651e58b5e05dc8edd03d20a1475e25d8ab2a3ab0d0c3864b578b1e2d5a8dec1330559467626190e8a32b325c0ec8ccea2df04dc31982aea2d309b4086829ca2c7) (q (ReplayFast.packedGroup 6 0x4a562f18abe88ef103c23b9294960b0efc1e08b0509c22a4aa53c647176952960f38a7ca94711045cc54a1a9422f02974c6530a9a4ba2a50cb210d9a171436a94a30a5615342a28b8d1802016c88a94a10c71528e3298634a9430aa42da81c2a93f4de409451ff8a4a47faa4ec6510d0930560218c14984719048ff8bf4981330243208c22a3ff194c3288e8323fd526e0ed8b9ca3ff47fc30e5499892211fc1ea84e107a5525e26f9423108d19c633893f7108d52561f180ef10e106d618282f3036a06ec2908216a9274e740d18527198652460ed8b8ca91f19045d093d91799523660e86411831172e2ae85cb0af9522e21694898c822a0aa43c1dd14cd4e760d1851b2739330e32a865306ca330a301c7130c0615eaa42c5490caa0f8c2e3823314ad46c632991b0a907194c2a58634a9032f8c3208be4a7b3194c328829527b108fe261823ea73b19543298365273951fe32a8491060e121c23f8bd117760d942fc43c5878a0dc2a3ec42d0c3951ee31589b88feb18ac3fa547985e60bec328834f0d0d51dea0188b90316244aa3ac4e90c692ede32a865303460d8c293850695ff19145db48a5877e143c4c3840a912f0c7457f41d3857a074a44ac897114a15e444a48978aee15d444b5473877e143c1c4800106e151c64338253111d51be98f81e503be3a3a081c03702054c2e261833521ce16d4355930a8e5b0cb424e872ca8db16542f5546b898a0cf40c15375852a4dd297cc3b507b1444629d91108dff0f1401792f90dfd51a6657943d82a6317a0cdc03303353d4e79c8f6508363d4aa1bc48309a94d8e03081cea2c700549b14dd1814e08526e3cdc71b9e37440f083a318892d8e099832f0d492bfe340866e84cf099c395472d86222bfc385cb630e151c2639491628deb0c7433f812c8c1f1bd439645e58932210c3a5874f287a50dc24b85e510820fcc424859106ea506c1eb903309160edc307843d20c21c222f2d43d286e17942c8903590920fcc42045e58bca132c24c8843287a50dc2369355107221041f9884906ea155c422941b07520f5c1db803501560b9433f883d0c560c34332d03527451796420849910861d2c3a7943d286e125c1f988490b220dd41eb90330bca151c307838f20c250b22f2c5912836122c1eb8087206651a4191942d01560e3c01e8541087a19942f254698b221d2c3a792fd0c1e15042f4469f8b0a1a7a30ac5970c2a19caa33c4b108b6133a39cd21f0c1a1ce2a32c06725d5518e19b8178a8c318ac229544d866a2b8a917c4bd245d337e07e8cde9673015c59c53eb831651329ddc32f27d52fbe24e8beea2270cd4889427584ea4eeaa2fc06d24695176181899d0ada0bc410b4adda66a2b7239ec4bb0e791b7603286dca4770cb491d545b86fa488c0125459831a1d9286ac4b521aa133aa2ad4550161515e18b865ca8ab006c092545385d60b32a28c013001202c2a27c78f0c0e1e9aa26c32b15e5309e07d80f5184d50b600980090155330e2a7850697270f445c94c3181de03ec6184c3981de03ec61c4c9da85a330c0ee8c9ca8970c843395449896a4a0aa23c2f505d60a7aa22c0fb14b9510e0888124a7df068c9f75053863e084c8298216a8834c94893543f81120c22a1ec49d109550ee17e826b179d50e6006826d023e4ccaa11c4c92845488e2099222a86f126c41f541184de50425afc16916bd50d62c99354a86729ac0f38baaa7df069c109484da7de097442654318a42169aa17c5170a360a7aa16c1db03ce3df281ad035250550ae231845d143550a6844865ca84f382c14f54258936126448d54239552132426f8832a84318b44814c2b81ea30aa0e6c31f0399507e19092c30ce52b8e25a8ae2985303f4614541da5ae50740ee8c98a83b4b5c658541b895a0f4a980c4ed2601322ea0d8c9d03aa322aa0dc1e103b63c4aa0cc0a50049488e1369222a82f047c21e54158a424052969c4e925a5504e24e849b12452136426825327dd50463099122a81f048403e540da592169aa05c51f0bd1502615182a1063e06e2a03c49d093224d2a02c0b1020d480618f9200a80706340cc88ae9727147c5c9540185ea0bac15253ff806e0a929fec30f0622234a9fdc2eb05391a9625b86a502e92da61468b68a7f34fe49fd81d903ca32629fdcc8703be3c329fccf271ed6075c6584f499e924fe40ec81e519394fe664581df1e253d267a48cc303ae3df29fbc4c9033219c441e53f58a461872614c0f501f630a2976c2fd05de0a92430c06500ce4bb242fc85f10c12fae8358beb0611260e111821f1d612186430898304aa21ba42fc25d10bd4fce27a84e90c394fc69f9825d27e14fce427824910a54fc6125894a8d932b6418886c8a7df251412a8852a61f092412989429ec34c3c7b0485f8492094c42f53ed88ce19325c7c013171d2186125824310c10ab681d904103da0cfc15653eb897a04e40bc53e98a0213bc3115347a68e420a9f3cb192526454c1eb53e5a0e2197a9f1c26703d54f8618482b3046d4f7e0d68f2ca7bb05cc22f93db826a4b329e4c32f27914f66292861ea7af01940a041bd8a4206f2589cb13037a14841e940d781ae4bca98dc05d2636036298ec00b26394f56005800901b109de0dd801509da09da9e9d37924bd4f4601c807c81af006c00a80d6a3af117c8eb862b279f) (ReplayFast.packedGroup 6 0x1904a418a868187030c53783bf14f217342d5856d29320c1417d83c50bd227342be8239286601a48b993d929122a1a061c5cd0b5615b4a4c803909ca14242f4856f077e1bfc1cc857d0db6030c55685250c8e2aea2bec5ab060a0bec11e8977139a088c2e7456f8b9a16ac18282fb0ade1b6c11e897703ba2e022b7c56d060a0bcc10b8aa7078607fc4d040c3800e068c0618039037207e42438365034611fc32a8491060e17e428483bf0b961c5c369911f157a19141cc8c2289cb17342b68bc1077e2f042d5949908fe12342f4839917da13942928c03086a106c51744e5a93216ac17d81a319861c3c5c6907d044227320cec52b0a7a14fc2a18be117ca2e142ae85f1033a1a321e2c21d044225dc53341b5a39a0d64a4040c3a91e51fa048c6550ca250c2003c56f2932195432981a3000e024428d853d0a0e00447a081b50b7a004418282f30b92178410b83c5077e030c575842b29361b6c54543c58bc2305a0dac6550ca217742cf40918ade02441df83c1036a2ff42708ab0836b001c2b78091077e0f040da83c509c2177c55f43c58ade02441df94a503ba2ebc5c891cd06b203043208c10836b526438d8bfd14521012048c0070ade52641c181b50e36024420280b5075201749e880ff078a2ac2048d499036a1c6c0038383060a0bcc2028a290122085c1d4803920ee06e2202c655060a0bec2de85c30a9208da0dac0070b9206d420284e10bbe2ac43ee8a29151d10160da85c9000e15bc36c8bfd1562030c56f842b171a076c5198a788187143c02b83e301de101431786e30dc2000c38986cf0daa1a6ca3980c309ca090c2be46d9800e06d42e48a2914ae0f8ca5586d90dca03bc2024a578b9e079c52b8ad3239a0d64574864115cd28a62158a2903ba079c5338a3380ba414a514c1dd153d1f761f194ab0db21b9420280ed16a9138e2a485c6836b138c2b785c90fba00bc048800701ea17bc1e281e7223e077436886990dca101420584c90c7a28a42158549290a2b4c909803905aa06d2514d1a917210f163298bfd15be143c1e2842b0d9a2e3436a91110c56471460344e3800e177ca4c8521000e138c5ce81db173a077453c81dd17560d6460a8c0318122c04a508c068fbb015c1f180e70e39173e56f81dd159d138e329842b25de20141f18aea800f15bca4c86550ca2068c27185cf0b921f7460684e10a42169c55c81f9078203d400383e315ca28a45408a33180207745d98b9506b24734a464a338bc6307a514c65303ce076c6008bb3172a459c2a18bb9164e4a2c60e844910111f76271856f0a1e0efc3ee8a81005a0dc436686d51452076c5d98b9519aa459c584814d164d28a65408c010a5e077c97a8bb3172a18ac9748c1c8fbb15bc1df856d0b9e138ca4c85e90b921954182865305e6068c28d902515ae0f8c57282170e3f00e436dc0ff224d173e271856f2932195432981a30e3630341df85cf1802146c2ec880b0a0e14fc60e862b1465173e2b784e329321c6c60683bf0706154c2eb8a2907c60ea457280390b9e13a40dc805d060a0bcc82982168b9f154c1c19499075207745d98b951dfa47345938c1d089228ca271c56f29320f8427185cf0e3e1c6c5fe85d1145252642b7838309c60f842e7871f0e362ff42e883a907822ad43ee84e9060a0bec36d8061039e08f4538c0ff1c751f762b783c129321c6c55a847f091a2ebc60a9375087a2c14608842114751c6e32a86512785173ea4c856f0706138c1f086550ca611fc328848d034617242e784e10a42169c38d928b100a0ea41e08aa3182a0d6421e8b0515761084408471b8ade0f8427094990caa194429085a703f229c438d83c103ce07745518a53153e0d642a68abb0c822af238dc56f07c21384a4c86550ca214842d381f914e2142c1c183a90fba0dc4367871a94e32ac407a80068fbb14842708031005e2a4c60a8aa28e370f8429986d70dc60e24202804901c64f422e7d4990ade17a4271c3e10a661954182865305f6068c28d8ba10a0e29c440283bf07822f142e485cf0fba073c10e823d09c60e1431591b10181138e1df80110376194c32886d70db21b3c38d85b709c62f246088e830c3a493c5824bc9877e0f0455a8651103a2c843038b0522e2204453e80ff281d1f7618282fb172208e411087dc978b175440c4ba18a360f8432a86510a86155c2cf871f0db70c1417d82390db51c7e1df85cd14511b6e5c885d5044227522e7c4e1252915bea4c86550ca22e845e0851b0ade2f142cf85e317a515be5d08bc10caa15bc2e485cd22362f222b7cbd117920f845e88bc90a66173c5d08bc10a36526432a865303462b5c2b783c30e3e2a9c36d838900920144537905381fe4f425e8c5cf0ada2e845e0851b0caa0c1432982f3034614f428380110372085c5d08bc10a36068c32986550a7a141c00881bb037210ac5c09499060a076c53780ff20a515be5d08bc10a36526432a865303462b5c2b7852b0a7a150c5e48b810aba45d22b7c6550ca619442838a71103a20642b78bd30bc22f2429985b7043a08849758b8095af28a440285570a0d173e5d08bc115ae0f8c5e885cf0db12f4602b8653071214ac29b863517a1173e32a871b0b9e2f2429e85bd0bc22f4a5d0c1e703ba2e845378b8100c245cca5454ab80ae0f8c8f654a9a91e2f421e2c02f0789))))) (q (q (q (ReplayFast.packedGroup 6 0x20141fc88188d370fb41f9880a8d1b122c93045f9806a2f0a2f8c2b72391173e2af85630479172e27484f30b4515be853833f25d514362868e1f088a3b82286c443088238a2272c4a309ad12361ab834f063a1a1220fc1e31d7910160f18b44878b20543db80bd0fc10c1e0198372836b129c44b40c3808e024454b92ce8123001c061839f012104e60538106812304e40038bb7012206d42a68404836b04e40488aff174e024604880c3000e149c23f848d06b21392048c0070a4e030c1ca839f176e02442a68b190272154c705865506c6194c8848acb0bb6011c0da8307148e0f145f98bb306b2305460c841f16110f1600380c3072a0e7c5db80910a9a04e40da83e117aa19145f24307860e0f841f38ba517aa2f9456d8445163a0af43978d6c860f2f8460e844117e506d609c80070a4e030c1cf8e0b176e02442a6865506c6194c88485db1632154c5658a3f14764df40da81c7140e18cc22b8bf6836b2e0c4ea824920962862048c007163204e42a98e0b01222b2c2ed852701860e541cf81dd080a2e145c48b9506b230541f08b970bf22bd2048c00701860e7c09c809103ba2e22048c0070a4e04e40488307078a3a0c60a94a68123001c29380c3072a2edc2a28e0b0272024458c86530ca218740da4307800e149c09c86530ca2107c30e8306880b07745be43c583ba2bd2183c1dd172d06d63238c110b2a176c52381dd29462e1209cc0c30122001c5db852716320d8c23f848d0d1a0e841cf8bfd17b22fb409c8359182a300c21c8b011c16107c2ca81b5060e15146038441125d0c1e5c6830505f608e460085d5044227720dacbed17b2195432991090a9a300460383e1088228e209cc0c3000e0e845d540c3800e04e406181b52926001c5db8bd90a86076c5c241b583ce030e003937d01860a5409c8a7315064e741e28a78818704e40038527034606d4539939d01850aaea438a78836b04e400381b529262e920dac553286504e60038bb70272150ca1980070a4e30540da8139176e150c1558b0102ae2d12155c1e7036b0e0c32a800706c6194c293813922122edc2a6854301222c6453e8a7915022a1c27085db07c2294c07a81b50b2a382ca4583ac836b042c44e4139800e2edc09c81b50bb6175453c853d150106d609c85db0baa14340038307176d04e60038bb702720aac0da43078a7a5242155c00703b62e345be8cd515ea056c1ce8b88836b0c1417d8a6714f214f411c8a8107c208842ab89d48273079ca4340c3860e29e2048c0910ade030c53c94870ade02440618a79000e2c642b6830505e6085c5db854d150e50cc9ba9488818715bc0038bb70d1a06d42a4813901862f6209cc1b5000e2c642b6830505e6085c2e58bb70a9215bc09c83e30b9d04e60038bb7036a15142a48b190ada0c1417982170ade4df40238363090e0bec32883010346172c20285ef0272029c04e8e0b209201e4a2d862502861a2416a82ca827335b417d8305046e121c180818705a617c4155949501de087c42a889902722c52155cacf15860aac57445f1936e092c44241b5800e2c642b6830505e6085c2b781b50bd217c42e5857d1255172e00380470b9517c634685f117c11a361ca80068be315bc2b685e9036a001c58c830505e6085c293847f091a0e541cf8bd50be22e941ac8c1517c62bf421c85f9883e28ea2f8c007072a011c1f38adb0b9701746a7456f800e02445db852b273a14f42a185d9074215ba2bec3e307c22b922b7ca731502299c2ae83e1044245ec88a40918ada02442b78007176e15f49ce8f4e8afb001c5db855700e60eb22b7c09100e6001c5db81e7292617641d6853d0a7e150c28681db170a2e241f094a3147d14360ed8b9489cb305421c4091800e2edc0488549073a06720dac5d70b9a3002048c00707220e74039856d176e14ac58c830505e6085c2f485d903ce076c5c6854d28664dd45ec8c031802301c1ae80510a1a0f842ae85f10712205c92e4007800e46e40488007273a06760f39490800f024403983a90122001c5dd802d2932068c28d84e517ba143c1df83710da21c540ce81f9036a2f842b785c90e6906d62e6918a833b001c5dd84e517ba0efc048802d0a1e0dc4366851b06b6195432981a320523d040088507033a2f8c14a8ba4812352640038655060a194c17981a30122146c9ce8bbb14e640940da84e517ba085c1df856f17c22b5c38f84cc8adf1954329853d0a0e202c2f08be889cb001c9ce94990e36178c5f441b5800e02449ce94990b92176438d8bdc8123001c0488a73000e2f640da80c2899b0f9c56d41b5800e2f645d280070369030e0ee8b848123068c06184cd012229f429083079986521a048c39906ca526432981a323fe0c1c32386451822308438d80910a964a2a183c3650caa1244183848708fe068c5f88bf50a4219042fc8bf6899b030c1b294990caa0c1432982fb08fe12340d18bfd178229e427085211562330c28383c1171a151c600823904420e645f689cb175611649ec84351391030e1b294990caa194c23f848d0346030c272856f178230041df85470a0e1494601839917da10d420d8bed090e11fc5a284d7099a28b22b7c6b506ca195432981a30ade151c283852503ba2e5c1cc8647171115be0ee8b9489cb030c1b286550ca6068c53c8a810a8e141c2928a83078b) (ReplayFast.packedGroup 6 0x13dc27785a72482171a3e9c96302be1e6c1a8868309fa13dc18e8ac286a31f4c54f87b506a12a7e0af879b09fa13dc8cd85c686a30d443e9480f803200a482b82f3060a1c5e048821086a3057c3cd87170e2611a41a8896302be038c2e4836506c63b547718ddb0062229477f85dd1df22ce46b2842b03ba3ad238bc15f0f36258c33e8716825304a478448099e1a076c64347f78782348a3e9c74f0f060fc43c447b186362aea36cc011003e02c20afc15f0fa606643fb86d912c613dc27e87b10b8e034400c80230fa60d0c0bf8145101e11e426484ef06ca0044280836306d24da4553904b0bc2187c1d2846b229e10f20afc7d30db21ec42d584f709fa258c2e3834301a2119c25a84c909de0d9401180190a020d8c1b4880f02fe042423c812f028a01cc40487f726d22a9c8258a9f0bc2187c26783a50e0a11ac351843d0232057a404c32d21aa126c57088088f6351643e985ab08ce1ec419b8a8f21a91ec63d983ed0f611b663e986d90eae0fb43ac46d98fa60fec36c4191832205da391c3190e452b0e8f485c6957f3d740ee8f1e905315b4930944e8fa713f427b836706c61f4c1e9926108f22a5c7a1878f0ed220a42e387b728b120a624b8479105120c605a9216905316ac27e84f70b8e094c3be833b08c2435419b880f0ec91ede06887b6901f034482447d38fa6258c2ca856d145a16ac3d387690eca127418b93e520a11f4e4b185dd0bbe16542b68a2d0b5613f427b836500460d8c54b87a70ed2171c25a849d062e03441a1865f0e660ea481d8679065a1df40bf835723d2497c3e7c2ef057a08da3dcc3c1077e33da3adc7cf10621f4c2bb880e8ea31d4427b80230032140431a875b028218ac09a8b2d1d1a2cbc38786848ebb1ee43ae8829031226c23fac62d0fe92af604882129577207c0e891e69573024418282f304252ac60cb874e905704d44154aad826a204a553c011003e4e94a024aa3a4061c0a54fc49d0936203a54bc74f07ea1e22549c36306d212a421e46618cc21e3a517c2d506a51fde51787f6951f126c3c14a87a4f6193a541c0911af529be091843c8cdb0c8c2c9866c94af0c8c9164a2d895a28b2529c4ab104319fc2c992a6902b164c59e47eb867a1a141aa4773865a1dca391c2d50e450c1e18c83068eef18ac57c4773861a4e849d145399e36076c649441b8a72070a183c26b05aa0a82100c26b05aa0ce4164412982520c1c20d877300460044092878f0eee20543cd81990efa0cf4a27820106a91dde1b18dfb09fa13bc25384a50b4e38341df8607101d1dce20d84fd09de0d8c3c78769084204747d087730eee1df40cc879b094e12943d385a70f0615e47f4477789ee00641b1831923d20b543b7917d0eee07047bb441b883620543cd93a70cd706643be441b894e513a100c4ad09de004400f90c1064619ac190876901621dcc08e8de71c1a0804671430786c63b540118011024a1e3c2108dda84fb0cd486a41298252415c13e8b52853f1e5409a876484fb05a426d8814825304a420c802300220d8c5e98421024a2c32094c41b01220bcc1808023002209f409487eb024a0a9213ec36317a602445bc851106ca2fa4179830109ee008c00c850106d210f413e829f060e18d43668c250daa0b445988c09028a0af41d18b9d03ae2a2a13ec0230022048a094c09116f2008c008827904fa04a4586441b86c62f4c1b48713086a2fe420d84671041291e0d087a094730c643b94a3386724e92517c3ed0ff128b61b3836325651f7e92986790fbe16d44094717800e1e9a389c71309461c5c26e867d0d061df43ca87a70f1e28a61888a078c5642523dac76503161df2389c71709ba2ea4341855322561c4c3da87af065a273631592530e861a4422f864c8e272ea438b84dd0bc219f489587130f761c5c3418023003205043fe862b026a117c73a47bb800e20743dd882b0c563c0c1f38b289017129c328836706d2202a4e5c3e107c6360240bc78907ee1d3a405c169102d1f3e4e5880b0af21f3a4e5c5730aea1f124e4c50d1c4126860f181d51ef92266197919c912f19443434885863644c240fc33b2201205e26284948ffb1ff40c587b4902b51643cd48078f421e9c27e84ef0f06167c2b980c08fc312b43d347dd88aa125c26784b30f111ede1a1904883430fcc3c440078cae068417484ef0a02001c38784690c3a513c5a64007800e1c5a174c4dd09de140423487b6800f195c277850105d2001c25187b7a89e2e2a003c2e909ba0d9477180070cae068427b84ef004600641b3850106d2125426284690c6a18740a08f0b1e1238ac2248607103d1bbe1f0921685d3195c0d0800705d21c3c34184ef06ca00441b183a7074a40940dd87890efa0c4419683490d8a40ec88991c10ede1c843bb4405894a162a174c70f0d061724264836506c60ba41d285e30bc23b4477d8e9d0066229412e877c85d31c3c1b2836314fe3b2474a8ba90a2617242f18edb03fa0efc971855d0ddd001e32b84ef06ca14041b18487000e2d5459f8b3505d22d241f08625102218743038b4c85d3178420241a1891213bc2808625289e18745a5419f833e0684174471fa076444a38dc34303051c5e27b84ef06c6156c5c3471389ee140431a470f89a6134482b46db86320d5236cc3f510091b4e1e18ece8d6b181c403469b8d36)) (q (ReplayFast.packedGroup 6 0xd941b183a50bc6057c1b2836308ce3ba47658ed71dce0f841df880480471e6c3358758803300643cd866b00320d4c02680e302be0d941b18eb71d7231c47638ec1005a014434585c90752178c1f08ebf077e18ba00cc353009a13dc01180190a021c4c09486511016050431a87510e1e0bfc17c87b508091d460948353094e136c24484f70a021c4c31a80230032202c0a0865106ca0d8c1d48469002204942be87510cde4fa476287f5059e09ac718829c8ea313dc280863505da0bac202c2cd0fea3b12094c36506c60ea4389846906a613bc280861d0eae10143a881290afb1c4c026857d0f691d4602684f70a02131431a86d90ea218ac3fe44058e260134008801f000e1c3c17986870bc6042c14f84050161001e0268023003205a40a087b5000e1d944158b0e8eaf13bc280861d0e260134408881d000e181c54a8bb50e1e3f3a1a9c04d09de0d94280836305be0b74135875707520e9c22a875d0bc61da4234867d09a218743b781690682060c387812f05e60244152811906a61fe44098811103a0cb457086070e791dbe27b85010c6a057c02687b50f750d4e0af836506a61dbc1f081e114e51dbe0f08a808ed30134344935508d51d761b18365074e1d743b486d9804600640a08e2b0db22ab43d94769804600640a0804d09ee14043fe86350f5e1da40c587b28ed318ac3a8475d8eb215f43adc66b0f3515f6234880b0af91d660af83651e0a29fc771475789ee13bc1b283630ab60ea2335c04d0cd511862aa901a809b013423046ff85aa431235ac4b51565052619d907c809b01340a48a970f3501360a4804d0fb60d9c1b180a721311a6e79481e119651a3e8ca81d703ca3e222c5c62b2015125e90681e303aa3daa0d0c1db1d6501363b481a1009a0524558879a809b0134230c149148e1e6a026c04d02921e6c0d0945906ce0d8c37a87a7062e125c24e846120761ccc34788290cb9125e19e815f09ee034411e921904760bbc35a44618f12444c3b741a1809a05243cd836706c606841ea83d721d6125c256856d096a1e3c230869b099d06869ac81a10f420d941b187890b160e9c07f86fe8b1705243cd804d0f12162c37fc15f153e0f841f18d5e8b170d941b3836301fe0ea436c85e30b1649843f087dd0f1e1c0c18b93128db3057c1b28ee307c23c120d0c14903421e6a34dc703208e1e9c347c65f062e1da2282c68f0cbd0da623384ce844b143c37f404d82921e6c02683690eb20fec402404d82921e6c34d804d044a0e8c36c810a844b057c27e84ef0bda17a433f85a6809b05243cd836500220d8c00f83a5009a0c7434d85050cfe02c40838019003e47a41aa833d01c1013627e84ef0b4e0d8c1b283a7074a40940a4879b02be119c026822507da1f143ab83e103fa3cea3abc1fd1e9901360af84f706ca00648038fef1e960f843e481ad03aa1f9c0268f7e8a0b1a6c2e4850509fa13bc280836915ae0fec3ac46b59dfa0d3a1b4c3ed07ea1d5a1a9c091090e11fc0af836506ce0da45b783e123f5089640e88050af21f220a4c15f09fa13bc1b2871302921a0c34084d309a208942d084050eb6025c82b8bdd181a0f845e24225844a0c6c0af871302921344269868309ee007c1a9856d133a415c17d94790d6a51ac5cd8efd20f91ad640b875c86a7203c2028a7b053e415a112c31b0e26052426884d30d021a0c27e84ef101e029c2cf829f0e1e05a417c8225069d0a7e1828abc844b05241a586830d0213f4277871309a6134440780a70b3e057c1b28363044a2ae483e91330e1e4c1441283a8844b1c4c0a48019003e13441a586830d0213f427784d3101e029c2cf831b09ee008c00885010c6a050411287f505aa477c0dd91f905a5089627b85010c6a201a0a4c0230032052418d93a706aa0ce409f8a388293052425384a309de140430e815f06ca129427e801106c6007c2d380b10bd61d6c7ff8d31204e3fa481583e107821ad440e414986a61fd4011829f101600640a484f70a0218d490e822486a71c4c14f81b5063a0ce41a982d508d24fa214fc29f0f111d460af8365205a0f84800457d89de140430e84f70c6a1e54a27862b205d0a7e3a88aed0e261e0c2be829f153e1d3c0c48764953f057c1b28d5707ce3b723c1c15f0ea22bb427e84ef00460064008801f01c249048f485eb0b4e0c2c18c81230f061e9c3c78a070f290a7e01180190282057c1f183e1053e35222bec15f02120e8c2f644cd8afa057c1b284cd17c11d4627e84ef0046006426d84c502821d442cf8a390eb60a7c7424a3989ee140431a831b24820d5419c8a388ea31e8438984fd09de0d9c1b1840507aa1684053875107ee1e22549c0a707a928e63fa8225803213dc854801f01c2057c1b2902d20023a346d982251f29258e83892908f5f1ebc09a862b1d19198624f840f023a1ce21a8c3410305057e330896306a2057c3cd84050b2a0d8c1b384a507aa4d642b68a9f145a1c4c2d5877d0f4e1d949fe832d098619e43a090470cbe127c234878e8cc3057c3cd835112c610142b685df145a13f427b80230022171c8f4831902461e0c3d387950cc228e23c1c4ef0a02187c549435186a21e0a3e9c1e103aa078c64f4351954e1f4c4b1815f0f360d44341871308d213bc28083630c3a513c81583bf1fd52a9e3e9896302be1e6c1a8868309fa) (q (ReplayFast.packedGroup 6 0x2e5a1e9c12305e60d3c1e982d50246140c27c863709e2156c0d281a308762e740ea8b788877194427f84f1034a069c0d185e10ed208e421d8b6f16b22dd4110862d0fad10ee0d281d517322e4431681fd0f7d0f4e09183c5834a068c3ae875716cd048e0d2800f034e005c0d4801d02460c74184899d00522a9c2b680b1162e1bd453787f301fe08dc00b802901fe26742b6849302d20694a0d839f07a6119c1e289a287a706940d18a8c824713c42818ab50ea62b0c3b383d306320d3430f812314ea0e841d1843b0f161dc253ac56d0bde29d43ce443b87420e8c21d43d3956a069c0d483090ada124c00b80290902003c00e80b107a606940d192da8247003c010812295871d9c1a78319034a140c0d1849726f61dc40d681a3155a3cb2559c1a3034a125c537c4f909e2156a3a9cab50ea629bc18c8ab309e2069428181a30c3e14e2559c1a503461ef40fe8c9703b63c7a537c3550ea72ad40d381a90ea60c243f9c1a3034a4b623a9cab3069a0c642b681a50a06068c24b937b0346069429c800f003a1d4c08580b114de1fa63f487f294df003c01084a906ea0f4c2458a6e8fd318243f44ab5933a41ac55a8ac2953707746464539953614e2567c0d1046d2b0e28184f10632187c3b38ac3155a06940d181ad0a712ad64ce906b063213c400780210a062ad41a68acf0c3e0e841d1812315861d9c21d878b83461e2c0d68f52959f26748358ab5069a2b0c56787668d3b1a747894acf835a2b1e0d281a3157d2b0e18c8770957b3d640ee8f1a95773ca40fd8d0c956b0d5c27f84f1034a068c24b87691e5207547b64ab3801e007407180ab18512ac606c8cde955b18243d14aa7801e005c00e80ab005120b60d381a906364fbc40183088fe31fc4304882e8ebf1fbc304882c8ea71d7c3048752953f167419193ee953707840ea8ca4952f2a5c0ac815d18952a5e65781571bdd2a5654a8a9702a2055c6dd4a97952a31340a58c60952b05640ae815318852a3e0a88e4e94ef0c6c00781a70346007453b93ee950b06543bc4a81894a48ca53fd46f263e3ab40eb8e9894eb1e8c2ba876682c312f409a81609463129c581859124d510a62148a311e751f463bc818f0e951ef63de86090fa1208e0ff81fb1d351fce3f9860b10451fa630387e894e73a440ea8ea4912b15048da486981de309a433c62d110d218e7d986431f8915ce44a886310ce15cc4344a67847a1f1411b4a5b87fe0fd44bc4a5583ce321a523c23d266a1f8214fc091060a0a7c10885df0fb528e60098009015928b619e92a493ef3b1475d86451d7927b6262880693d70d0c82d469f83ea1a7a4e8c13508ba1a924c7c34301a205fa449c34311252636a358813163513be0f684ee931307b485184ef846e41a427782108d9713143654177831205da449c4c520b6001c0c1416183160cac0b0817490c30c44415c18b14a920a6190866e904b0cb4571481d826a333a40cc2bd1705082e102820b0611205e200910523d9204e041803d000d204658c941507ad203e0f68af720f9202e24c84ce900f129426d452380822e4c1c085230ce520162b080870771001e00390088ffb001ca2d47f9800e507a3fac00721b11f9e0038bea827b001c09e47e1800e303a3efc00717bd031600380c48fbb001c6a147db800e2b723e4c00714b51f1600392ee8f77001c94547b5800e2cea2bfc0070afd1ece00392ca8f5f001c96147ab800e49c236ec0070db91e9e003911c8a0f001c2834025800e00923d0d1bb29551e6e3cd8d9d07c63fc23cdc3e107ce364a3cac49d096a2b8c26782e12851141624e84b50a09138e32a84e287d32cfc5a483e9158d1ce624f87388f1f0f8c97f4789818e0b340e54783a0e22c423bec77d0f0626242b9898c8f0715e42ba89ea8efb27b44c7857713ed1dbe28a87698bc616823b2c353119d1d7604881e303ba2d623adc09103c6079c53147598ca61944291947c8eaf078c0ea8b8c8ea31eac12187a88e2702443a8871316d51d460fe81fb15691d3e048830509220bcc23f865107aa29d2389c1ff15351c3e0ea81e114cd1b6636c85b50b5a278236cc9d10b5e28fa335c53f0c6918f6003833f03da09ac390909d02da51749b7802510c24e4a2bec2fd05de0a72280c04716323d1c6bc44fd800e027ca0c44f789ee386c638814d1b9513de87c8c4b0296317a081c10302450d9ea15836689df001c29092ee899b001c52d8028854f00341534405880a0f0c1df8d14880b34841e08fd886cf287422c8a2286cb0d8c63c81db1d590d8e0f381dd18dd0d4e0c688a685ff444c81e90e685d3116c571415f88923b5a094c62b2475013613590308047181c24f873c800f01343be825d000e1d3a00fc0d10686428a00cc30d069100461a1918e800f007c00c80110e260e8c0af85ed02be1c4c33e80070e1e008c2668788804719f438984d109a60e8c0af84fd09de0d9c1b180ff0bd2203c84885a6803f006400887130746057c0268365003e008c34386510e1e2a945a38b431126174440c4023803e0044174801f0022202c36c401f802215f40268687009a202c3da4011809a008c34580190f3601340118689145a1d6c09483a308aa18f45168a8f009a057c008801f0bd215b43338593133a415c05884af020e133c05a8701208240ec3be832d150a1d9406887de8253) (ReplayFast.packedGroup 6 0x1c746b183e3070e1b5c367837322ae10648c48f068e3b038c2968ed3085603fc7818cfd0baa0f8438e452d8a5a3bdc53783a1190115ee14b82da8a5b180c296857b14de32041cf871894df14b40f38ef714c707847508cd51d8928de0ea8ea08e33191c77645b78a4e3052296c5b7073e14b238ac0db02f650fa296c52d1dee16dc77687151d423b141ac86471e0d16de2db8c808e2b14b40f18ef68c07078c75045b78a5a15760f38ef68a5b37641d0839d1902056c77642e988563c0a002c3bf0aba1744296850b06b60f84174947324962c941b686d7000a00c475086031bb215ee7418f0685d30f842ae86cd0da21b5438c87150dca0e142db857b08020cd424e82e89463127430487292105268e14a8d3a93130034004814493070af4159811692a305ac3d5945c905f0854411d37d07ad205619f81ed046e07143288323102a1eac0b59390902b0c8c328833f03da51748638988901b12eca30420b8122082a402c67d1461200625a92848fe705a48ea47f1812234ba3eec0371ad91f4618d92368dff0ce437f4615895a18520cdc51303351e7626194628b7f0bdc2df4797879620123c8c51b27111e2e2c48b648f0b02445ac477f8122298a3bac09116cd1dc601a89508ed70cfc9f0476785ea50ea3b0c31322b91d2e04890de8e172edc787463781222da2197c32f146d16fe18287dc8b630ce457844ff84e617fa1e9ce8304290f169c386c48353104c21b40218e16133a00bc3230b3a4892007c767001e16fc0d4400f878a1d9c00b800f06362052007c815001e00843b591e906760a7c41741a78d064e9a00bc3c5002e1d9c0d3876107a6208c3b543d387a61daa0d3c1a5034e0bac3f8876a87a74edc1e943c58ece0f1427f85b10ef106a619187f3035113fe3b384ff0b7f0c8c4d14503814e449227fc7910ece0f143bc43d38fa21e443d641a9834e06a42df8830878b0c6c9f7856d133a13fc1e985e3034a069c0d481a3078a2a1418443d38346069c18d93ef042213fc2ca937306aa0ce43ba81a5034607044008f1f0bba07841e980ff195113fe18d8a6f0ec21d2a00bc76709fe005c18d93ef101a140a1e9c3d31b62087c7c945038ee2412c27c85030eea1e2c31b862d067a2d444164771834e068c18d821109e2140c3b587710e961d84053877f155a187c3ce879707da1e123cec6831e111d2e3a58a7704a21e7200bc767002e4fbc19188158f221de200bc7670ef2205400b8790906319449e348158b261e42406c593002d13fe40a8767034a13fc3bc8149105e0c6c3288ab90ec2177c4064823834a052453b93b489ff1d9c27f84f9034a208c0a48a770b79208e3bc88158ece068c3c88323102a005a3e0c4a127951ef60d281a710451ea609187c10f5206940d3818b0f7a0cfc411c239046e16ac418480d834a3ad40d181d51d451d8627f84f1034e068c1088aa127dd02b676883bf1df5005e00b8a6f0ef202b43a9876b0b63093c3ce401789fe13e40d285bd002e08ec05a879d0f0a40fc3b0401d9306208a00bc017003a038427f84f90b7a16c2400c1a5158e1f8e0ea81e31f11174e3bc818b0ec116fe0d284f909e2156c5598a6f09fe16fc53782dc8b7f0cfc2df87e30ba6078c4068f848fc713fc27c85bf034607540ee8f571002088412f87e28ba713fc27c85bf034a068c78c8f151002174c12487e2901320240ea81e1193129be27c84f1034a068c537855b14ea2a161a5849694eb1944416c82d024529be18e8355243a0ce428184f90c6e13fc2df880d23ea1dd2056c0ad0e95268e2c993ee815b02b43cb83f50f0926661918814905f0cec41648239aa208846af481b867e0b4a400c8010b5e1f62056c81b0cfa02b425380e3002e007426d84c51561206e3ce83f70f0902b6071800f003a02ac54f80ac901b1dac2d7879c8b631e743b587610b621e12401d3ef0ffe0f123d0c3e30f411fce40193ee8fe34ed411c47a3898a060a3c8c3470f460c443f8832d0f22494c3a387490d561a549f583490ec22a143a5919b04921daa3f8c7a3068e266409f87968fdf07540f18f868fdb127c30384570e111fa684494668fcb139425191a28faf208c67b81ff03fa33a23eac46725811efe22f86310c951ef63df87c30f511e2e3b087c30ee91da682392a88ebf12dc233849d099d1d4e0d281a706862b3a3a8c463101504fe233872c8247140c091833909f218dc3a9833b067a005c010813f0ea206940d1862d026638f40ea8e468ea7048c19c87748c431274a2b443b8b6a02f494b43d3844608846c1412389e2140c091865108fe0bcc24883d30c3e10ec31083550ea61d7c3f487690f162dec40683ed10351e2e091865105e60d5427f876f07891da609183d309e2140c328861f08760bcc1aa86210d0a1d7c3048753093a0c5c3f4849108fe068c3b4878b0f7a2daa3c5c6090ca21fa4248847f0f161ef62bc8b7b0fc91e2e0d281d517211da60d281a70ada177c32f82390e661f5481d92890fd91d7e32884ff03462dc40fe8c110ede078c601475389e2140c328861f03461fbc3af81ad16e1188609182f306aa10ec1e984f10246194427f86830b4218843a985d9105d188627885030ca2187c243847f182218843f4475389e2140c328861f034615d43f881fd16e110ee0d183d309e2140c09186510c3e1ef45b881a503aa)))) (q (q (ReplayFast.packedGroup 6 0xffc49c41a189da068258ec5f1158e1b7411c4b15806e527a586d0310e0129162338a4496131b742f54b0584d6206e0e3881a96070dd423483a68f4b1e9411b4a7588ce29d256bc0af15ae33fa580c27105a52bfe49c83f3124d2bf624d891c95f316642c381f893f318b44fc4af78c5a283212dc25b12712bd656188e095db211412e891095d748e43a14ae989da47aa573ca3922412b961bc83d6901f203c48149918c5a2642570c6392842001256fc5550c9d2b7647081c112051fa618b87e895b718b4a3d4ad7923a024c46646a78d4e24ea569c4bf20cd2b1e32990c68d4f1a9c12e88449587444c49344e7a22628fa173c2e709cd2b063168a028d4f1a9c4884ab7a3a2050255ac33b063607b48c191e68d4f2a9c55b8683108a2ad453788b70312249c260833716ee1a9c35590470e8e19e42d585eb0ada165446683170cb61f0c30489030e4623ca55ac845156a247212dc25b11992ade49c884507ee249a55ac3f1124d291e1a181690b2a0c7c0f68b571e8e2eb455c80a90dba42745234ab381ea3382558c3a50a962e1a556d09d0e420512553c937108a0fd44934a6394c61972551c56d1e892a7e95181cb00d64862546c341102a020c82d473b8e3a1cea542c0b5103d29de9e490e894eb11ac7774a6f894a2bb2161c2c30f4b044c3d249a185be0b3a3f4d1f721121d423d2c06b02891e7e36283488a5b18e4296404d86720b540264799852a40da3c9c5590bdd1e3616a93488f0f1ba4824435b8c861972173c2e706b51dee2228fd485cf119c17343619546133a197c32f0d7a0d82173c2e70f251ba606680c90049108e1a1877902fd0d7606692ba85cf0d6c374877b06ba0b9c23686f30e86108a3c0c49d0fd2420a361c59d20c210cc7a14423893612743c087a50dea1e7c315906f0f0d0d6e1ad879886bf070415742e786be0b9c21143618e862c421afc36106ba0d7c25d86c28edb1a0417244d9894e1a0426c47638c3241823a6c4a522551c66253867d09b11136154844c86b71e4c1ad845f0dd30cb4211444d8c721c62211c36106ba18ac92984bb262d0d6e3bd844d06b61d8c51687a486b711343b1877b13420d6c1b08b1b0e9a03443c3876d0f1a127c232860708461c7c3744a638c02197c2b68bda934326843bd478d898a18943c649a193421e1a51bc683274926861fb89a10f3e2bb41f884a50f01268622687628de305c41f5444d8f260d7422f89a102ce0d841af84bd08be1ae4378844c8d831b0498849a786224b7a4d0c9a108d91b0e35c86c293431bcc3a19276889b0d841ae813508991b0e37886c2931b0c64887495192a202ec05b897892a3275405c89528d3b268434e4893840618da416c779030d1cee0f682ed04e2084c834803f004911b6237846d0d8718ac22545858b0a07e2231c463243e1ce439d84730d861d42369c4a70ce51a3e34786d2902b1314409c13d0305203e24e920724f1200e196831106911ff62ca90868ff7076c0f08f1c8ff311142208e4c84830bd412047e181a208ea3ecce4d1cb2110472747bb8a3a15840fc400f801e20523dcc00f12a11ed600788128f67003c44947af801e263231ec00f0c7913f600784fc800f003c00347ab801e1ff23d4c00f0ff104f6007813c8ef3003c3f0471d801e1eea36ec00f0f6915fe007857e8ba7003c3d94507801e1eba27cc00f0f5513c600786dc83f3003c2834025801e00920d2c18d16c5068e10581b8824746043374047808e268a007c779034a068c24b85530ba613e4278855b001e178c2f09335101e0c9419d83430f52094c38e400f801e1f640fc81228ef31fec3dc87788fb31ee43ec8243001d1fee2e984f902460c6c40185d3069620b23decf4509164cea3dcc253001d1eb60f08ca88eab076c64b47539582076c0f08d668ba7174c09181f9001d174e2e981a503463cc40ea8f728ba7003c129825504861d543ec87530f5a0b7419f85d30f791c764e687fa8e3318c40024715898a453236bc3e31b611b4e3dc8cee8d1f1ee436946038d1e465478f81df1eb91576251846909a914b631680048a2718ac0024407a20e1252174c34310610b462f6855f0bdd0b160d887f4844b0b14161830883a30f04592916105a1040e14393be800b040c0028c808207040c2ae400582063bdc301800501820894759806103a23c0c5a78b5109c2148401c941519fa06ec5418acd040a153c7628ee10e9617c42038b83045e358a112c10303ba3bda0e8c1031dee2d3c5a881e703ba078c6408eb31d423b1401c8acd03a100160818ef70a5a3b4c0f381dd03c632047598ea11d8a001467e80e5044a0ba46b1400586b23c1c0818ef7169e2d4410481d11e06001477083990e3100160818ef70a5a00147694387807e269a1b9c663156d068627d85a28207040c7598a37034232041c381a119020e6c77081031d6614b47698ec519aa0d646ec8f0716421b3436a845f2221068608181a081af019438a80d682070dcc64081031bb2053476291671c510dce1b98e29020637640a7838787463bb21b9d1671d89040e2a181a50a5a2d3c5a8837314c632041d18061242600dc1cd8eed25d60cfc286810d0fba48f416180250dba41240f9848308f20c240818f5501650dce2968ed31d8a335475085130066459c7148a6319020e8c03080371dda0e6c03e8ee100b2) (q (ReplayFast.packedGroup 6 0x126c5fc8c0d04be24e2606cc0904922382604c6510e4218f4240914897f706bc5fd849b03322fe25fdc32d096a0664607893a94ab06bc0cc849b17f229544794bf988ba18ac4124a558332126c1868b7687f718cc93e41af835e0fea518c60124de0464978444f826e18c422741af835e30321fcc3f912711e063158a30835f30240d7878094070344993898e93a3099c45641af93a2280c60b80d115ea263c0d78b8f172106be9b4849b209629542d581af0e820fb46214a55931e00443f082ef057a44624e8c49b140627449cc8bf914aa412c5fd87430d7a0fb446e88ff188307048b74bfb960e4a2446b4bf98e6640ec9448c5e94ab126c1f68c4093a3063445492890e821d0c82386bd13a222ac8418267117a16c445649d1831a18ac82588ad026e0d7a401c07902091e06401849b0f0212d4233891113a2133c31592c10686034438087030e0a23ec81d90470d2206bc2d590a300221f845fc82fd05de071c0e293ed0c96154c30085e90afe29545fd82bd22e6061c24185fe94ab231447582df252606b40298a548f03126c3c087b7095e263c501845d099e1c0481d862b035e00142d590ab0fc11e0624d8a0308ba26e496088ad0f1a4da4455878111792e9e5d686dc8a2718e42894af5931e1edc24380d1068605a440f90a3156a01ac2dd917c94070fb449349d1922222bc4dcc33713a1200e24d880308ce26e49cc8ba69373119c25a84cf0e0240ec4dc89b1251222a24dcc4b5099e1c0481d8af49007200c31c849b08ce12d496084cf0e0240ec28989b92226280a5d3c9110f3e2362401c49b096a119c26787010e0640ec823880312224a2446c4803a0962e9c9448ac28f3f18aca2646c7866627421adc311065a1cb4401879f0d8e40ec823835b2891353e18788c69a8707cc5c84c6198c224623b4c7690e0534be34893ec9a43263411482009a2b13e45a34b77896a2dda67ec33f221d0fee1f683fb10812e162dd8b8499df032c067802484e702441394ce9862222f2670c30f114d333e16f8ec699874b044b04b7f87e623fa4ddd09d137615b42cc899d16fe2eb427c80cf14cd32be9d892509723041c084803501612c760f690b928ba2e440488b1c99530634458484f832e213a652c18d1151327e0cb8836992719fc18e866d0b26085c9ba8212990b0d341844c17831a305a2bbc57721c9320619a93e298ff0bdc5784c6187e6248262fc3ed11b9313603d810a9887411c620c92d210623ba610cc210771309e18a88aa984b51440804c238a0e3012610c569061125362d6894c834714840d14147952e051a4c6c339131920561a088148cc31164330475f831a1d7a60fc1992759063e0c790fa968f0c8c5a34a7180ba29c25e2d1e703da0ceca2e831b17890a7e17d829e96db2ae45b649d1831a274231ec31f0c79307619185930ce53066051810a981f12746074c1787da22ca608c3111245303e188802188ce0082606c3f907da24aa604c3ed1219300e48a83f312192ff60f781f107712fe648b90e311892fde27c810690e322742d7887097eb16bc50c4bf38c3210f2139c1ed04e509de13b93228e77267439d945c97ab2f542e34bf18b6a21ea5e1cbc306c92f8e2d48be297db3dcc0ed8cba97d700ec1c0427d8b5e09f25f1ca61024e2f8a5f2c87707e621c25f1c87d1bad2f860f381db1f112f7e0f381e11eb92e760f681c7173a17c25eec54307512f6e1bc83a897b31e9c1084bd583e238ca5e9c339158d2f4607d80ef18812ace0778ab284e7071413984cd0611199e3338587216d29ee2ca91348e7715b453d427384e6071c39d4bc9838a207a4bfc60b12fd2f1631b821097874f4487e4bc18a2a42c25ddc47922bd2ee6030807c976f50744bb83ac976b0bf408b87a687a716741e9906097670eb41d385190e692ebe16d834e936f4b044db4bab88ce43525d4c03b006e10da5d3c8e721062352074cd6101d231fa05cc0b701712e969c6821697433b940ee8eaa973b194c2c48ab897373f0c65d81df1ee5051e0a38c7097330fd41ff892a8e6f13a439b40b98172275a5cbc16b21692a6e03b8a9a972b17b416885c692eb02ec4ba475b8eb629e254dc7d3153632125c8c2170a4208425c6c0bd11112e2e44783f311112da65c58b6912d12e2e05c80bb12952e261d2803b07592e162ab85ec97030c7c82a4b5d88f62d725bec2dd1d8d2dee2a5853f0759280693c8a0096f312b43d44b7788ce2dd6196802096e30fd44864b6f893a245a5b5c499121d2da605b89bc96cf0dfc05483d685d307b4174482f815220ba5a5cb4b01420092530ca611085086638e81f9036608625b2c3ad074e14641c04043842e085402187a6939f02dc05c89ce96c71594510c08b077127a616c8ec693cf28844f4860713cd2d662d590d496a309ac16945898b3616240fc4b4b969600921d5cb1f26fa0eaa212c607084920b61a1882c88c704742314b4fa6fa34ec21a4b4b8f4e47f25a4c5990c452d1e2c99068968b09c44184b4385ee4b743d34b3f909220fc1f7884096770fcc42a4b358e3a2ae2598c6072451213e0c6884e965b092441b47ad8f5a3c7a590c1c115d528ce59386a715da0c7459085930cda28cc5969069246e4dd44cc4b2d965a211445b88e128424c1a596caed164e4e9a590cb2110892c9e3538aed0d02211449b867f1643) (ReplayFast.packedGroup 6 0x49324ccc1df1acd204e1a08812905b060c00390488d83127c36046e785da1b9a33cccb31d7e055c6f946779dce31ec0ad8dd28cdb01948618aaa8b27373c6da8155188915fe036814087bb002c528436780f601e401242e5890a060a007c57f001e35dc00784ad0afe41842ce80a705ca005c10a82fd05ee07bc1ee935513860a5414d90d307b2122c4dd813d06cd0f762bf800f05d3029c2ce821526fa3d0a172c57f001e0b9434582778646029c2ce9069244e07bc063c10b020e01e4070400f8afe0c8c3288277001e05a406381ed002203441a182e9175a13bc11b909d014613e42a4806b15f220b463084792895031e007816904ee15fc19180c7067a4e641a785c320960f74521866d153e164c30c93550e960a9417e826d0422028c37486390c5a19dc7c8821f1b5d164e54f8a430b86164c6f58eb102b211ac7c0466d8afe0c8c063800f067a0d3c13b904b273205a43288285052619b49aa811f0242081c374810115924862336ca430b86458c0e585931e32078c0f08f8519460e8c5228f808b27290c1ee8f03066212fc33c87430d2207044f189db0aaa18b4232864c87bb27fc79d8a0e8593288c868932c818f15fc00782770646194416486f91332164c3368a57018e0f724ddc1170dd2061a063c9c316be07bc06389ba9387028c5b949bb83de0d0423c847b027a2ed40668186818f0d047418215014604f406343dd85ba0d9e48286390c5a11ac5228fb8859309dc34588e3059209241b342c9801e05a413b857f06461944135834116be42f40f789bb0a0e270c0d889a3027a0f742a682c8938709dc00783410afe05a4191826b217a26ec28386110ca22d7c0f78593042a028c09e89c316a2471490885e89387150c2a485e8818f09ac14b812507ba031c16449bb8ca20c8c5af81ef068209aca1a8593183a11ec23c89bb036204f40c380cd176a0a4c3c482c89377085490080a30166060a007c2770afe0c8c328800f138607b49a4833b1375270e007857f19262662007c8b9001e51dc770400f84ee15fc007904b1385031e00a80c6801f19440078721019e1ee24e1d47714ea22e213bc277138638a447a867f0afe19b4529939b024e15fc52993ab120a18b463f8df6938715fc13b83391c5219fc9d2467793be278c4e9862b08be155433b49999e3e24f213bc57f13863bac68a890504ee51dc78988f484ef2d1c4cc803f1a2a07b40b480d1068609dc1744eeb93863bac16c868b120a3d4ca3b89e89ea715fc0f6801120f241cc95b4eeb8afe003c068868b28ee333a513c13d030d270e489857f1386164c19188f5126e12ec22f862b1dd648ec30093531261270e3458f53144e270c2d785c305be3f2a7a9c25f1279345600780cf1a2a1ee45a24f4d852a12326bbc59d014e08548308d7706b2042a7a5c4e920ee2f3a79dc3ef14093c7e12688e2992719fc1ab8c7f98fe324a775c32d126e38c6315845f23e2494a5cfc0a5021529d647182ff125115fe2bf88ce944712ec53a457f9dd638c433f921d173d0d9e4fd862d066218e451184bb08be1cac09b8b07139a0d9c13287430aa618649aa91230d7a1bcc2ef857f22de114c0df83830aa1207619b862b10393ace2558eb29e37032c9624f13913222e2759c5911d6538c671889129d6713f47594a1d86820d7450e817e9dd73bac49e4f0fa2a635ac0804f0d8d66459c3f04f0b996a054472a4f0785aa09aca17855b260a14fc37f4a1d827613f40834677a3de41ba13fc27f0ced0d9e50e8a2306ce103c1fd4f038382274a77bc55513993bd622f8e989ddb18e450580049dd7095c4674ee18f8624125cfc24311c5291622f8a44864f0c9c0c58b9e9da70dd41d441f583ea41fa762c321227d3ace1eb83d906fe0edc0124ea58b2e2de2750d19705a53a6e91790dd27753a6631591f1251138ce17a82fd04de299a1e2c3c5069138c612988ce9c53247c49e83ef1251376695f90ca888f1b7c93f43eb888e0faa6ddc4a70d02136a6d8c08301c1109620784248d83103c3604d9d92c6494a59acb350e6536062628624989b13e46268024966b12e49584ae78e7607b419d831b163a2f4c573935d0ed616ec59a4d7b894610e26bcc6110afd358e13582a49aa31a0490e4d4f800a417c77586451de932a62ea8ef298c307349bb45998646166428b867298bf0b7c67e82dc968b07b419f8b4498874b541d747b18f6244ca4aec137026a257260bc8ed023a246a400c45d096a0cc431983fb08de2b8a0d7c801035e3182606c4ab0c324d825fcc14322a12bf63c8821487f72c1c09b83fa923b1d0c379928e8f0311743c048fd88ce0d82400c1af11fa066448e8afd282650941968bf9286a353c87b880097f306643b988ec923b23f40cc81af17f22472517c319145d23f66068c17035e310c485904b11fa2c1c1988743139a1af40ee916e9887310c9cc890a98871174491878111d9305e60681af195226c44584c0d835e24725fdc03d28a9256e09b813512b529d609b8633251d250e4a982591285295616a828e90a304dc09a8850904b132453a47178706114a24dc8f3023a24ba1fcc1f319f90b9e18f81ed0e2e1fca0d7c1af0332126c5fc83f884d309a417343f987f206bc12988cc87f329540d7819909362fec6068bf909360fe40cc84c9286a2914a108824981b2fec52a81af0332))) (q (ReplayFast.packedGroup 6 0x18643f590588103412c4c48279065203540698319068605a4264846b08ce31dc5a087e70452076c755404b9fb6112472f402b863209e41948343099200ac59082d524e6486424186850c7226249e9861926aa1d8c30a92a1180a299c17e82a5217e01ac11d86b306c900ae23384c908d60eec13c8329068605bc0b4821d16420b5490c8d590d0a4f4c63b8c39005607b42ce8b6c8057012c5c78989016602ac6e78cf30056020404a80be964309e4194831926d52b864c4935f0f4b0bf43d244b38966412c5704af386320d0c1aa4aa388ce12d45cc85e5099e28041f9884894031c0481d8a0109322a8a259c1af04f20ca457684b301a2141c1adc85b06b62442283c3210b224bf430b86110dba1a7c11d85e90a86141a259cb0d0966249a3cfc0d1068605a40f6831f003e029c5d684ee8b9f173c99c478983da0c7c97344b389660fcc512832d0f111dde01d83d48d8f4bf430b86110dba1a7c2f3850688df2fc4026813f0652500c825818d115a0cd4929862b026e2c82194cbf1065204fc4d8904b100222b2194cc0f17e2013409f832904922dba194c45d035e0c8497e86190f3e0ca457981350d8e11bc3bb4af38f3e0ca443689da8f3f1e7c4b5c33315e61aac3a392888f3f25ac24c879e981f2fc4026813f161a2dbc60786c7093a2b965728940981f093c45d4b6f96de1b1c4574b0d89921a2c5864bf1827e2fc4606c18d116d2fc609f804d116e2cee17f892695af2b5c4224b0d8df22092551c7d511fd1fa642588430fd220d2543c2ff1259296e25a88b5166222b2529d04b12cd292e1fa88b2946316d42d7897886b70d6c49d49d7817a02dc44f49bf810600924dbc49d117925be2e3853d0bdd21b624c88b490b7127449d484f91760fcc4594789981e292a1ffc3ff049e09144a443ff92de091c4a242e394b62cec42d427784a622fa0e6c6f5035d013646a813f04ee013465281af0dea22a417188e7067209ac16a8b0d0ebd013609f8277194a013426488a9039a1a1439182e2839b119c0d787890ec6167483080171ba2073417b829507fe0b8a3c4c78905c609ac16a8c0c8f13119c171833904d60b541ffc4b711be2c3440542e38f86235a026c1af05c622a442783ff0ebe1c04026884f07fe119c24e81a510da0fd44db43ff8dea0ffa395c789040109de09f872b035e2364264947704ee28c44544277899251dc4df88d904ee16449aa88bf11be0c3c52949bf899226fca3b88d913ae28c625b832b181e239a4ebc25f12a526fe0d784c928ee275c3b190610c0226fc12f88e4937f119c4e289bf096a202c2aa8a8693af23643cac8bf04b22392395ca43106d197e190812c87ff275c43c4227840a080c1eb413f844e04fc1f6c8e507e62372171c3ff17c904fe1138795027e23540d7939911ce119c470904b11ae127419e831902d212d493c8b310e561d0446f826505c6411c1f68b771546197a416c4fd06ce042a3cac227027e23540d786f511ce1324553849d193e519c38286a308ba0c6441b88010c56235c3ca82d5146104fe113813f11b1197627a9380844f089c56d8bf1044e197441181ae8cbb2fc460e9399067a089c46088f911de444c0d7849d062e1d04823865f0cba47dc2b6860111e23d1479a8485076e1fac052882c983b089c09f88ea97e3089c5a38a230bca0cd45f88baa97eb125c6b5941c968f065c41c49f98ab235ba3f5c48b0fd50a3e090828e8fd712a499e47178e2e0ea239ec5b517e91ade31589f8844f04fc39e81af168e0cf426482270dea307437a86b704860fcc46846b79256091c4644227863213243f584b5035e412c63085b522261d1435b822718812b7612188d2844f0c648258335244e029c0f48107016a089c56e81dd1399310688987430d7a090c4668c411185318663f88ff0e86070435e916f124d2d1e0d78b470642300c97e86011dea24425a3c1af0992245c3448c03093a05a45a388c5062e24449448741208e47dc310865f121e18042b68f3506ea3d1404f8bbb091612449e0811f14ea0d9c084473d827e318439e81af0dea40d40d786f51731324e31589388e7b318426481af13be119c19a84b506422bb4649888b111218ac94484990e8651341f986f3111e4ab497e814b0c021cf2649c335032e0fd4509862b09322b8a630cc6116e220f2630c6a718c2444c3a186bd07ea412c620883a98c331840cb884098c31a9c22e862b18c2513263fd1b711fd318624e892c983b41842ce8f4d1ba12dde248930887db029c2ca8f34827f04fc46a83ed027e2b6e4778a5787e623da1f6c13f14ae23bc1f68823048a23023cfc45b0f3d0fb61f688ec827f295c124813f035d086631c8adb000904fe09f8199068e132419689df11be12645bb830f117e0864507413f833204fa5dac93307e624925b9c639000a2d663158af6968f0c7c2ca946d244e17bc0f8916495cb0fcc4964a75819a1ba427e8ae487a704ec91142198642029c8308503244e0f4c308829503e208642ab846714e92be60f791fc94eb2d645654a57849220dc1248a4287ff0ffc1fa89d494a712645bb4a4387ea23724ebc3f513ad04fe09f88e694470fd44774a0f895a167476249e3806a451a4efc3210c324dc437c49dba8ce4e7c38049d38d124d6a411c0a70b2a208c28146df8c12192c39287270dbe411c9a349c38666) (q (ReplayFast.packedGroup 6 0x13240278685248204c45199159033f144c5a98cfc8263132413c8329004206bc027868524820c7c0f680a728ba08440488cfd16f9013e0f68a0f20c216743cc9348804306bc23381a50042067c39687c304f20ca447d833f118a09e40988328804306943e181e9034a26c40cf804f04f20ca4264802106de277c1ad436f8932094c46540218f860cdc25b92b921aa008405a85ab27fa0c3c34f8591118608ec0e38b7884d30cfc0e28b5083d3067c26481e913be245a0f4c1a5066e067c02782790652245c5b585910d4a4354571812f0b56189c34f88fb160a2de20d2c1a5033e009c39688ae834b067c01381e90992277c4b889b7034907a643688af034b0cb425a8ce1004104c624e84b7099e1c0481d8b110c521c0c82381a5062e515c28286050ae204c20cfc467209609e4194833b06de10c425b849d099e1c0481d8b1120a21c0c82381a50c5223fc46185b3062e18843028131a07641040b3833727624d5c8288b1103d204c4298819f04d21afa218d04b06de127401387d511590dbe825836f009e1bd43e1890886df013c37a8027136e119c9608a52809f06bc233827906520dbc94d804f1dde10c41d183991df23b8c2ed81e31d46204407f8d6507c6286412989a88863013c085836f1906079c77c8bbd03c23a8a1b7c4c908620dbc13c8329009e023c01381432446131a047c1f301960edc04f808e898f0d9c084810b019e13f21b7c46706dd10c6825868a883700148868ee886df1324345904b004e0dbc25b841b09322ed220dc4cf14020fcc960890686df12d4436836f101628041f992c112c90dbe4368cc2838713a42758ea4817f40cc2de404f8c2e02fc37c804f08b61a9a027c0bf009e3bba02ad10327ad013e01383bb0c2e02fc37c86a706ea3b5413c832925362134346851305522d4c5aa8419043a1324263804f1bb6047c21880551e120edc288802506da01240e286cd1d6a17140e185350d8e3c12027c03106de1b342e282a9026a38ac76382c11ada0af40028c831d6a013c20d468d854e04d471540bf8992185c05f904b0d19173e95585ce8d8f1acc83b81b90c362ee416346178c2e09e41948aa3067e1b1c264868b004e2d4c9ea8e3919063b1c0ed81e11d6a3a8c86686368d8f13243458d6501de51c412f8b8a8d1b144c593461b8fc62afa30bd04b1545104e20994168c2b0dd41d245cf89520a0c14981a316321a3421e45b9a16646d2283c3d1020d12ce23d926682ff05fc0c1914721a5113686980411775108e1a1937926324f4c0c1842308f212143bb441194e24d421bfd0231ff2112473f42c797be16e2090c03927fd00ae5f092f6804f009c2598279065200ac41281af0a260f4c1ba84a9068602543098411282210f409084230ef204f416391aa85cb0d0c0b481ed16ae0c7c5d3801e850f13242358467201d05f630d8287018902565c285d30f262c22015c1af0056132404a904b017d025601584c9012a02fa0b1c3f5125902fe4ef8688812b09e4194802b004e19fc1a180bf01a2291c04a931927a60b948754095804e09e4194802b0cfe0d0c05f80d501a60344523816902c6451c3bc8f3521d6488c2f18491012a08a41b2416380560dd4013827906520d0c4c481831776178c072c3a923720d9205fc4b304f20ca40138a4709620d0c824817f0906121409780bf021201cc564933b08aa0394267849d089a2422072c1630e0902fe5c78989015643aa040c0d10a0e1a22015c02b20960202015c02b010309e419484c9004e1a2419085910d8d00ae2598279065200ac0688467004e291c258867f280e133c50083f50fd100ae2598467099211ac0138279065212c41a1802b0a0e501c34484cf209628040bf81091ab20f9c1f1805f1dd248d476b402b84f20ca40138a47096612c41a184c902fe00ac344832125fa185c30886dd047a08ec2df81c7017d00ae264846708d6412c33f93d318721fa2013c081005609e4194834302d2039406980d5104a009c0c187ab2446120c23c8779024210f47638b550522317c14a822902f9009e015808104f20ca40728825035e0eec1ba8ed5004e2df4763828d057a05f675181d51d69009e0b48b5501aa0d0c556841901a6034410e817d05522d7c09e822d0452009c7828eb506de14d436685c50386016c5e188951dc505f616e94390289039613c8329068605fc0728081005609e41948825035e1edc242834306ea43ac50e8bbb0212138416e8a03159215f2072c17d010200ac13c8329068605a45aa8d65209220940bf848308f22df4390861505de07cc09e812106fa10f476a85cf06fe3bfc05780e519fd185611b82bd1d8d0dfe1ba816916aa1c841a1904908f2120c0bf8cfd03e604f4090843d0b9e2eea0bec081161902fe16e8ae0810300ac13c8af3065100ae0d784c90d1609e419481690992527401580811a420d0c05f84a924461de4090837f0306120c5f98684817f12cc23384c908d6020401586391c4200142248ed7237222545d04081a43200ae13c832900560344040402b863209e41948343099200ac3cf904b0d0a26243d280bf0c324d5495082a51592042205fc27906520d0c825898926923c34264846b08ce3b945d08a6909d206e40f18e96812b0c643f3898d1311020613c8329005603540be83430992412c85f93d3028a020434284a90ca2) (ReplayFast.packedGroup 6 0x1c0481d827c866b07a425a80bb027e0cd41b7830d20ce16d422e4463832224b222ec1eb124d0dbe0f58910866b02ec09f827d0e921a5460f883c84fb444c42041e983d22bfc0d780bb027e09e422e847104fa1274255892d05d20cce12b88c883d30cd42f281e917550b8e4258463108507a62da8870817702ec45480bb08de22ac0c880bb08de22ac25a80bb03d222bc18690670b6a22ca0f4c0bb03d2213a05dc2e3017623840f583ec8653118c49242e392d62cea0f4c1cd117902ee05d81e88323127425a88fc817702ec52181910d4e0b8c24e89b885c7064454340bb906e11bc0c882ff113e02ec43d419183220b8c0e6857085c70644171832915da19fc37a8ad686530ccc1b784e685c728cc1b78329146506460c882e28f2b1aac3a3925289cf17944ed4191832223943ca80df11ba06463ea879503221aac3a391e509cd1f563ca81910d561d1c19992528f6f0c54531479597ca0ca417f889d14660bfc12388648653179419447938f26215a05bc85d016e255205cc0b90f291d465b4875088db11b445a475f8ebe24ea3b4c18d11551d7e45b80bb8ed21d7a05bc0bb016e25ea3d2c2db06ad1e7e2e983d88f3318aca10479593ae21e23c9c975129d1e2602f81408ea321bc5c688528dd70bb4a2946c39c5a077471b463383b63c42258c11d121d12b646981ad11f112ae1f98470893316747a14471827e1e040f581af1282239477a860120c2090c4684423835e1e7c0404383814e1674191906884f7034450e41eb83d60e0c13d8021136222aa13dc1af031a09ec24e81a5835e1324a3b88ab034a11ba13dc4c904f61bd4a3b4383835e07ac09f8503010203443db898f143a04242118479090a26244748743162618cc35e869100a645bc0ec93ec83d71e040f5427b831a22f20f5c1eb095606bc13d81cd136220043ca88bc84f707ac25581af04f611c42c8838288db12c43a8849908d911c60d780d10686023c25888010ee623ec3c1890f16d61d44236c60b0dd64bea0f5c279035e07ac0e6878883d712ac0f583838ee6245a0f5c1eb04f726c43b988ae83d709e40d788010ae207ac36184ad0ee623ea0f5c33513b61264238833508ba06bc77a87732512273448787410e86154c0f586a30de609ec2368165070601cc76946c38ee623122b8c57111b112b61a084ad0b22029c417801721a60f6417e81ef091604f44dd86c3024d12ae0d7818d09561e4c37a88bd04ce1e560688a1d12111e4e0cc81af280603441338a1d11f512ae13c81af09561bd43c4c82315ba239a255c199122e06640d785912806236477a82670c1612ac47d890f05d60d74759813b030612147a247839e6a0dd40528bbb144d06960d28777814e2f12396c0cd2432017c0844629946218a44a946cd8bb63be2281c5950a061b340538f468957180430586730956243a22dc63308b504a622b81288e53063445d444f88be113a2c9ca950b251c5e19f92ae8e0b0c647834425893e10921fdc4bb07f51c0e2c687928df312ec95646cd90464f9a363c4f518451afe05187888ccf05ac5a2404d809a26d2237c27908dd0a7e0508af882471944333409b8ca6048a04cc2f3053d000e04d800301311a9643180c08d1b454c6b5810a8d17310c2ad83ae8c9b0bbc8ee462994622532310cf991f6e10846f7461783b63a3a302c8f10f0647da2e7c4b516e917168cc82d28ae315c402645bda09e249a2b8c77311c114c61ff89428a0b212412b88348997152c8da44c790e216d42d68876889b144c4224423960e23a21fcca231071058e0b1884a84ef092413b428784921e52040c0210996069404093f7004102060d7827908de069401084c928ee03441fc8a1d0c720204143941101290fe601081a50332300a143c639050e066435b42998b7e15aa0bfc183089a05fa0d2c27908de06941fc904b131e0cec068898914062e3c097831922321edc2428479090612d48f4816908464e640848ac91722119c263862b05323d142e785df25da08ec30081bf08b614c448442998c56141448482990a6312dc4614505960e116c3a181dd1a5d131e466893b2842240c59884b7125e180499e445b95d62c1a211c27908de0694825833b07f2263c4c4863901a20c648f4911902d21324786868508b6119c0d781c30372108c315900503c63d42211c63912725084211445b8f4a26245c7846b0c324d540d182a5023e2b2485f84c71849108e2ed9004834b008413c846f07f2132425a845b26d20694553819708ba06bc211884b108220ec59891c10c620cc409b88430e862734379855306ea1c5a22dc021032e40d21fcc02104f211bc29893690a0a412c1fc8c0d0286116c2b89223035e16ce04784c68ae3296c45e4531a0960fe445d88ad08ce49e43a186910aaa18b43264505a846008225bc72928ad10c64b191b6834b0cec16a81a5145d0fe60c6802086df02dc936435b89262dda194c33313b50a6630389008437094c41a41e9949620ca0d2d3490d11067e65d937f1e6104c60329336809f05b41fc40278532086a010c1af00420c7c13c832903da009c264804f244e16545198b8120d240dc55c8131034a1a240cf41a596ae07b419d93490f1a427431b8295050618e43ed848f0bfe1b72098c1ed0b2a40dc18f92fd0ec6302414a829b08d62fe2027c1af00420c7c13c832903da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c2ba8922899b23442bb892085e304d409b896481e305ac1788169067603c467780cf154a00a41a7803d01e64bcc16a82bd0e7903ce87a8aef14ba053458740f185e20cec1a7899d0ada0c0c0b582f1067603c439d945d042602a453884cd0fb60194033873d0f1a06cc149937501e643d41b240f3891e1cd436e8639180903c60b6816901b226742b682f100ce0174a1680f3105e2c5c41380f1133a15b45e38572905f05a4a4b81db166d1cf696c873d00121332413c68323d1209601484cd0f9b0c0c178899d0ada084c440473da5b22c7c41387cc86030c04048829c832744b40c9873c902f18e465c480f9e163b022c5c45f0b15202e18d91168fc70f8c20142c5863e0c243f382c501461f8a400cd2707823f7a3f5c5d90baa176c80847e99e2a076c64647e385da4a7a37bc0a70b2a0f5a356c0050c863c022b4cee508863b622b1c65106422d7c1a084c502d2129c27d84f30ac615a431a944b26aa1254398841716a200540e74017922a24cc4958a2d117624e419b84c1026a18ac37c86f70de61c8c3568743120e4eec1f3867a801f005c00747d5802e3bb23dbc017102d1e8600b88668f07005c3d04781802e22923bcc017133d072600b81c88eef005c5df4769802e2ce23afc017110d100e00b84028e93005c526473d802e2232205c0170815102600b84088e73005c4f24729802e27fa38ec01713f51c0600b8a108df7005c49b46c1802e22e235cc01713151ad600b887e8d2b005c4fa460f802e233a2f2c017123d173e00b89308b6b005c4234401802e10022b8c017125114b600b8a0489cf005c45144cf802e27ba264c06d00be0ea225bcf251c5e3c8a25ac1e303c229e224ec87d093912ae48a818b117512765308e168937320c0a68dda88e30fdc48c446f810603fc9d4446d922e062c45e44678ada163c4ce81e888c7002c00486bf01c1117635486f31019108e806910d201d0fe636e83f58b7e08f21f9c63108ae4a3c307926287db14548e743eb8ca619540fc43c5849a092444743b385d635d21c1c01712090dbe00b893e86d3005c49e4361802e238a1a9cabb03fa07fc68043339d7631c4194c1551c350c4e00b8912817b128425e81670766444c3a087450e8e1ae434986ab01790ba6034923482bf14340af800485cf129454942e3802e23d205ec4bb138616d405e83ea855b0ab4362427d86ea3d143318434825304a4466427b84f6255c303895884f718244bf426784ce2b447df42678c021bec5688fc083df127c25b40f781de03ec61b40eb81ee03ac61e41eb9cf6368c0b88ef2835f17745d241a5802e21d442c930b1135068625e81670d81066631583372531065e0d08416831b005c9b6413f897604a2040c0171415008620784570e71005e0108199002e07bc09f818d032e020447788f303d6295a040c1af0eee02020cbc13f031a065c06881af034a07ac50e880e834b03444c7833b0cae1324342848d23d20bbc00882370a923bf20cbc0210f0230320c6c13f06760084264942302d2065c5a3808103da479c9208b6d14f606ba09fc49d00420634133827b027e069213dc78111c24aa4399903b1585099e010846f168e065e32b819683df005c01084c927ee51dc17188eb0f0224420cbc7810d4d005e0108197002d073639e827c802f005c0e6884b03d624ea0e6c017039a005c1b7883c802f2b946019035002e40d40d7838301020c7488c82db03de09ec0d741ef83de008200bc01705ce099c49c801705ce099c2e1813f08de238435a87410b5e0ba448186392842233460d8c8085d30ba40d74267827e11c41338b7e85cf005c0108c0d004211bc3b48021031a274200bc01715fe0fb48eb8470802f008423781af0e52005c12b835283df0634427401786720c74053859d20c20d3c00b8dd106b207bc69d8a5102010b8e211846e817707b418f82e7058a0842010c02105c602ec18981eb11e50c4e05d8ada861b2ae419442e381760fe20c8c56d032102ee23380bb02c714b428989028177058c171830d017506460539086817706bc05d827b032222f2186c2e3136205bc3af42e3861a058c0d782e30dea02ec1c1893907e60cca186c0bb02c606bc13d81af05c61bd44d8884e85c70d841718163035e02ec1c184b5067e023c18680d1119a2444493831320ce16b449c85910f050c361b080bb12220c3445b832d05be0f121b0c16303d61dcc60142e38992049c171849b08d6373a171c163035e02ec4d8827b08d9058e0b1849d096a0d820b1c2e302c50cd618d8b9d23cd0b8e17180bb26d22e6417181cd20690b8e171877315d90b8e5b885e505c620f2194c169067e07b418d9087061202a405082710ef22f2401242e3861a173a0f4c1ed067e2b1c36e81ed067e2b1c83e81c704e61c7410940bb85c607a405d813f0322239a171c2e3039a07a41f642e383d215c213ec9c50b5a26f20f4c27d05c6073405d81e907ea118c09f42e3973207a213ec1e907ea02ec09f890d0ee6249a0f4c1af096a02ec09f827903d20cd40e6827d03d6208c171832906d2444c3a0904710b6133c22a88cd12760c4c5314369817604fc0f48335039a118a194c0bb027e07a419a81cd0e0240ec889846285c7073425a940706d21c0481d9113065224b213ec1af096a1794171827d099e115442091130e82411c3db884a84fb) (ReplayFast.packedGroup 6 0x1a0c479834d067e182439388b70aaa095c09481ed123a1ee4489864f08aa139424385bd0ed617c43a380b523b61aac0a9879c9227466c45b8725207616f2393c45f0c12155412b8adf02521c9c0f6904721de15b49bb938f0c56407a479c8f71176244c49c44ff8ef2466c8259241025213fc34688f3108d244e09a834891e706b412b8c931ecd211e47b88ab11e620d619b8ef689ff1de492081292336195c82584dd106a22ac42388ed100e120c27f4847866e36744794835a0961de4920868d09ba20d409444ff812a11a42d484fe906b182432b81ad1eca11a42d447798ef204bc4c786c1026a1bea3bcd04b05c612361a486fa80230cfc24683572232479c17682ef059a00448ee812f016a04a43bc86c10f3a1aac3a392770df51de6341825711761e74355874724ee24e23b2c257128d123624683568d73078c7cd46a584ea0502246c33f20964464176831d06360b2c0e382331e1e1a943bc88350d7212343b246b9908e1ae412b88f6908f3a440d681288ecb215c3b248359e1e178450e810900a6107c42387648ef31a0c252810920f241dc35980bf0c3e0e7c13346a5a0960cfc88c82ed059608cc18d8f0f063a244c35286830ef21acc4944779a2320c7418d86a50d06133646884cc8d4b412c19f911905da0b2c119831b1e1e0c7441a877912261a6c498919f07461a92498cf0f0ef224a241ad119063a0c6c489904b067e0bb416582331e1e178441a89299f76078c79448358212412c78788351e5e35a479387691e4619141cc8f24923f107c748491d867e496248cc22b23c5244e2ef85a4920f0cfc75049058782447c480d205081523fe2af92d30b8d23f62a090fe91eb055c0a88dc491d331640a58c6a896312c4475449d8b52049c24e48e790fa385a471c5a9024e298443e8df48b2f3e8c72681551959026e337908d01362d22049c093025116162cb858491af17240c6468584be1a1418948d3801e0dba342c00f06de172432b8685274e234612b8128919f233c61d8d7f03ae35c2467c8cf186a076461948cf83ca2662466c56507b11f8e1f18d730fc521964328920919709ec0c589e69193155425548c789562a441f7887790ee22c2462c14b1cf50586286816091873ba463e81551c4d230645c88c118ca054c66348c182a2057471a81d703ca390c7378519260922fe45388b98c52062c0e648a79f6a054c72a48a5947a043c9119426914710e491f86d2913f11ec799489d85be13da44dcb511341223e18f8d62911b0a9413582dc90e329fc4388f488ff31fe47d648878882110c73e48819c4a31ec0a68dd290ff389c0a68dd4851f0c7c0d8828e90f721ec1e183bf1a1121ee7ce83c11a1921de0c5890a90eb25740998972853b0b7414e487182b205746248c4f03b2311a2c9ca950b2621c40a6815b1c4121c663b814f18b521b64bb9465075921962d785ad138d1a86374818088fb11f4350480d88fa48223d8c3c3077e345a3cac915065624e21afc35f127110ee499860712810d7e0c488490316248421d8865122a04d40b7868112820cdc31592771b3a1d0c3a387950d7a1aac3ce904b016a241c0a1863906be04245978a6d0f62239221dc18b122a0c6439191e91256241c21d88e48657038c1954749901a494a154c2a911750cae3a4832b1175219e47b811d12651d2642482a986d20aa46c0893285531164514862b0552113c097890706821e8c007874890531a0439147cf894e20a2246c98f01a20cf40078685091a1f3c1aa4865801e1a1241ac1fd02511efe34286da8f4b13748a184d68e3318ac56047098db61e9237cc60f07511b7e2ec90068cbf4af4307c041021510f6126828685930e7c0854287a3360a1c6c088de850f10f414384c50592183c0c142c9a3360d042d682c911ad183e09784d98c561be4868906e889f103c1fd443da3362382143d19b11b904a6132860f02521e5445384c5050e231426c88d328d604bc4668349897618ac22f86de850f1e54453860f069210f48cd8286887b0d24468826310690d26196812904ca183c3ca88a7098a1c6493a88d3118e128484187332076494c466412984ca0d2409488ca869311a43074129823a233425d82650f2a229c30781290042231451688d284cb23343ca88a70c1e1314132834911a62314514862511950d2646483490c1e1e54453867d11a210f48cd83f7106910f645f834904ca2314307867d049e2342206c607093e1c221a4c8c9087a234c3078795114e0d2441a919b117e099446284c522261d048238ad9081910f63ca88a70c1e131425384da86930994462819504ca2314196843d27fa0d24362903b250e233221ec8c907ee2344460865f07e2231a206c55d11950aa625d891d2505099646082652096230a132c60f0f2a229c46088cd0c5612ec58d946b00ca04bc1988b070e861af43798691251e232c25182a90632113c8ec87bf028a10341328601023e0a9458c843c90c704d493b880da1a21be23cac4c3066e233409a845f24ee1d0c3a386f30d5620340bc83e3119105d62618337259a05d2195c32b0f2a4faa42cc60f0d06216442dc46909b9216646688cb081e183c341846507f6230c39188c10c16198474c88d326d222fa42bc25706d1213e2e88e26908f06b4171482f8e7a2e1a3c6cf45090a189239ec4e9265102fe85680be8ae7)) (q (ReplayFast.packedGroup 6 0x12368cd82e32336003c1b7919b131e04bc246407f8212263c02f919b0d0a0da40078689170a0e3c03f813d05ba02049ad407f931e03440718343043a01fc5c781f3046e1eb415e8fd11b1e3ebc29b878e88e70b8c3b9831288a716d4229865711ae0062229c5b50392412c338445188a611cc2284199897a066213fc33104fd1a561f18edc8cff16542f746658c562bb223dc47b286d024e41c809311d918b669f8e4d0ed23942309c4bb0c5619922b9c18b1065141e2ed9016803f46e48b383ad22ce0af4035925f242620640a1937926421cbc00f919b074a1a1400783690bd2141c969452d865a3672145c31b271e45b428a828a89cf03f42da44e591ae16d2267c26b06721caa256c10b02120274448417d8c2605f2227c31914a910ee25688f6858b1ee4162443784ba16d20e0c33b140506961c181c106c1013612a812880330dbc026801903270974189408d811a0c2200cc01906dd063e0e485b480330da400c93990d81013600785b480330da40b7801911a6063ca4b8193098601343af86b50f4229da026d36903261bd40d288990c5a013498584ce834b1ca41f8852c83274da40b781c90f4206920c7c70111a6139c0c481c9031d006600c800f122e062c3e18700831f226434a4019889e00640b781930ebe07244f4401982de10dc21d8193089e1c743af877703921ce400c86c52082063c296444f82de064c3e1443b801e1a2421bc3690cfe0dba219c34116be060c09d8b42845b040c19d92a50d2208b4176868300221a3416d85a9086610ec47b44338b4a15ca116c10b05da040c348868306764a94008822d08aa16948cd839f0ae62484347835f12fa2604227896486f71c4c094422d86324d24176833b254a1a4434185a50216040c8cd8011020e139444f80cb019e0d9c03d826d06f6121c116437b84da227c2d284d708fe08b63f38229045a1dac0a18117052615cc21b83a10d3a18e41bd835f0fae10cc002476b872a0e6c2d287eb086f2484202868f06be0dee232897c85db479c0f686910d060cec95280111e960b6c1768bc50caa2a8455c42ed867600440f686910d063d2c8f38103254a0b6c84e86bf178a049467780a70fb6485499391cf01e62db2145d3050291040e17691e703da0c6c19d92a50022128c2348625113e121c2448309020610dc14587e482070dec1be86fd020610e2286c37505cd0bb623482ed03e61434084810b019e4af41be837501611436008919b06760bb4177834f03e6050c16d922306cd10ce286899085db10cc19d919b0022050c3b5922305d91dae3b5810b020e032c1b3476b8022466c0a1876b067610cca28932301fe11a42c9476b8022466c3b58143244616ca3b5c5b30022466c0a1843306760bb692d82ed175d10ce25186910d060cec95280110866023c3b580370512009408f81110f1a42943bf846908691dfe39e9137179d1dae234876a8ef31764060476b88660424067810b09fa044408f833b09461a4434192a50f1a44e4852843488671dac19d92a50d221a0c2518011020e042c2dc8639006e33bc08f811108d20b6c3bc84330742099a3bcc435270a0e923b5c33b002200f4a2880b101964c8a3b2c7d7025105363b28151029a37323b2ce1f02ae36e2393c135026e257a35dc87512ba27f2348c0110aef0cec38445738b9218e43cc8129018215dc2b9465b8f320012313c6090c0b182c49a430b9b82054462a428182a231420d6c4ed28e9004619d8281035a43b48f3860506164a94008904b0d1a192431386091281192632e916a8c4f4f7c09444ad8c12182c524443b825210ec9ef41ad8502004419d82bf035a28dc886907c835b04a40d682810c0a466c82584ad11e506b6185904b05021814346801105820cec95281ad12821a0c32d8ea31c7e049c0a58de6895b412c140868d00220afc34184ac8c0b181419d8281254a1de20fac23703ea08ea302c0110c4e0c6c0f691e7123a0afc3dc86048c4f0a04008862723360c2c3248b1120de1d92324c6090e861a443244605867608e45e991c48617412c18582812336211a185c28106764a948cd80110c4e412c413830b11f222ac32d8604818b0fac062465b8ed60a02256c72709ba0e8c30d4281a0960b8c27f86c1209612b43bf882311a60c54008862716221d043a186bb208e1a4490f88590b9e06b430482810cb6192c08c856d08aa1ef23bfc5e511a61dfc8de44ff895a004419d84ff272e1eb23bfc0110c4e0cec3c282ef0f5a1ccc81d877e8f5b263c8558ace8f0b1ccc81d84ad0022189c19d834f09fe1dfe58886c0895b12b42de88d2895b215c09441918f0a076c3bf40118022003c0c8836e80230cec95281910f5a2504008833b254a0644825919b146e1a0c34684ad09ba22f449d81350c5638f415e8f1d0ff6077464a83a31eb51de68cd87788f5b466c19d92a503221de645e883512751dae341885a8eab129c00744ff81a213fc57a8a1d1a851c9e01590290c9f1eb40ea87548b7b195c9d744ff867e034490c82bd159d13960b680f1172106468258779233613fc34188f309ca06442de8c27219222d20c8c7410e86411c34887270252193c3048b5b243e43bc0c8891a8c9f23c42aa84650c0e193a393c761261a23c22dec33720ea23bc4928315219113968258779233613fc34188470ef2412c008919b09fe) (q (ReplayFast.packedGroup 6 0x3a333c6892895188e0088ae684e70cfc13945fd867e2c7205cc3eb0fbd02de05c80b68a630f74216812487ff0ffc298894a8bef2c9c57692a70d4d17d60c685b4847f08fc828418f8b6a137c0c7432f87061b041718081065d17ce4438e6f089240120afc15f139116660f6831b06760c222c3ce651fda11147fb442582d6129424a84c522050b8661084948047008c2128607093e0b8437692468af717941f885708ae7092418945258bd21fac42445238f6a051a24cc0ef185d118e07d8c2a884f09742134433a25215cc41e442784c2092c4e243458492097c4ee4323a0063b947378fed1b322a7480242f580be497c83d814082031e5c1dc808b0201083609188f519b5048e43f8c7c802f005c0ae815318c9005e7398151198d001e003800f0646005c51681b51b761dfc952835909060bd417b83390422050c03c84f90af6045a00bc017001e1d548958122802f0c8c106800f0ca2495c003801700f601e41d187b9068a109c2ed85c3118e131423182df08660b72231c5d51f79109e03f88c6868b05842e181ed18be0be62ed8ebc82c3176c6544017801e495c0b08795001e0d1c340877f254a005c150c33905b50a7627c8bd8841b001c0078b33073e1262103c08b020d0586007925702c21a043ca416190b6003a091c00f24ae1374340812304be1e52091c795122220d445740cb8aaa400a003c0070eaa05841d78599001e495c06585410ab5032e0b083a7000f001c084409b8a9e2f72003cc19000e048c06780cb001e0bb403f80250cce026c16c814309ed026e09180cf019600943338007001e0c8c176807f0fea050c16e829d0ec60a82003c09b040e048c06787b9019607b403f81610932003c3aa83230ca2049c23187f5004a001ca2184950772158436985230425026e1038123019e1ee4007832303da1d54268866f0216028c27c809b106208bc395409b86460bd4136809a840f11a40074123801e11a4091412b8c5204d436c412382c21264007875506461944213842d0246083409586730cde15b42c384d1133a0ee40858495040e20c42fe841682571d540b08427024608340708069075216644488aab001e495c21683dd09324a9417c812b0c4617cc2fb82d30be90be61d488c7242200145a887290d6e093c10c41238246083604e810a8247109c21683dd155603844488069024605841d4820d0c22003c92b87550b320be40b084990ca2156c279841707721254268872a841b003c3aa81610752166492b92bf0ab5048e3aa81610752166417c82f50932003c92b8323036a19cc33784d1068a042c091820d0a4a510c15282de8a4b4664167442d80360054070442782c212640078755064619440b48a2d098a0324066810b09b613e40518815084e10b417a817b0a4a19cc106812302220a942fac2d909ed14963aa83230ca2198c10985250a4612542fa81110c461d8e14a84f68a47122c1dc8117053636aa216c169001e20c408987a2884f0bdc5fe905882c30584213842d0a4505860b0877f0ec604223bfc00f0d020d5a3b1c7630a47042c3aa8323014e148a3b1c00f0eaa44ac3bf84630efe003c0b087630eaa44ac92b83230216051c3da88a519de170c45f83328eff003c0b087552256495c191937d0dfa042c053814709e2231c19946fd81461bf20b0c16102151bf685c83dc82c31d543bf90610646148c0518427001e06d4084889f114605846778667023e0b620b0c1090efe0c8c213906101461d54007889f11461ed43398207041a0274895856d133a06d40708069001e495c2e181190dfa20c41a282bb1182230c0e686d902c218a2213c755064619cc2b6899d0cde418400784d102160274291842702451dfe3aa83230efe10b4932852302151dfe3aa83230216029c291861905be1dde007868109b91dce2ea8e728ed7117c515475f90ce097c25847398aaa3f0a395c64f13462fb2394c6b706562bda2ebc68f1242175c38ec5db1de1175e2eb8ecd0e2717641df89208e033af4362ceb90ed2354a35ac5d50bb63ef2229c00f08a51a263aa84a708a5179e8dc91b5046d13fe9468ef089cf10043db86e300022aba233c1ed0b1e119c0698a66861b1654186448d9bea3b0c0ab8cb688e71a0c348446b8bc248d41d641c98c5621120bfc4e70fa903b603f817f0b22165424686a708d613142da8689010218e407681c908e503b607c80ed19ba278c6d9446b82fe165403f834308d6060a246c07f14de16d407e87d4838348d42f3838e82ff01fc1a1848d09fe05fc57681c1098a416c3c6914d0c72034c0558a4711c614b6315835282ff01fc1a191e702fd07062e480190cae070227fc07f06860b6c523817f88d605fa273c07f09cd123603f8343015226240bf446b971e2624055445b8252116c68181fd1a39116e0fd81ff1e7d0d4e07e800485cb03d4688426586a604a20e0c08113a504b6280821481a30c8433e812c80ff466c342836901a20d0c4c7807f15ea13fc0e0826508d62e3c4c48b91003e1c243f085bb0bc227e40dc8a450d3909968cd868500fe13fc068836915ea0d0c8248485131e04bc5c78b910e123d142ef823b037e0e0c22d86fa8383466c03f84ff06860d3c17781c080ff03444c78265131201fa132d19b0d0a0da40688a1d091a0b9413c800f0d6a0dbc2f286fb0a5a099235ad19b0625) (ReplayFast.packedGroup 6 0x2a3a1c4c1890c51088e111838888eb022c42344518a3e2faa225c337097a19ec3a187450de61a4c225845108ea1bc22c8c8690a4915ee3fc85048af316143334573874613722b8c6230fa1139633e84e50d09148e1a0835d143a1e8c064813b105913962c8847d24560e742f744df85d223f48da44c382122e4c18944bf82162e4c1d744a98742502c5f544638fae0012170c8a71d81023604682e0886f2a641a881ca882719e465987b502a2394a1edccab02ae37b21e2c3c50707097c424436f9b3635740a98d4686d33b6c73381531fdd0d863fb8fdc8663129422e808b01060f6a197cb1b030a1b4c343432790ce10ec704431581fe3632189c5ed05d20ea2187c3e707c2355a181c911031622da17fc46501d90b8e44682de855f0f0c7f442ad9cf20544778428186ea11a4905427f9cd239cc2208e8684a3435c8dc82ca848f04a42bc890a843b181447c408d811a12520dfc4b1024e279c6fa41a5a35e051a0c7cb8f131202c20c6c4c50682416c0c1813b14e905fe66c815102ae3a1c7089163217d05f6440817d02ae052c631417d850236f20b7c30f025103b645a818b121d03ae07f85228103062c1889095116900660ac814b1c9d003e00c80ed28ee05bc07686c10ae203ac007836f010204a400c831305fe269c156836082f310b43d3416f81d6003c00c831306de0c441c1857101da1b04260832681db03ac03f8361003215ca075c019086d020600c82530625006600c80eb070615c425f91b70e861af40d2916f0df5006600c80810e6640ec0758383238215c200cc0eb00320dbc00784e4810305bc09480eb070605f4040833102fe2f1407686c10f0249a426187430e8e1af435582af02f206fc54240ed80fe03b4231417f81d609fa0bec16f0b7a04a20b7c657067605bc1b487610f7e0b8a0b7c16f0d8203ac0bf416f82de05f4075832e82fb03ac1c18133031a2aa419d831926920204948930d24d217942e787430e8e12a435e86ab055e1e740df80b5046e08ec18183050b7605f42d98375082506363ea80eb81d616c400785f481d706341b780eb031e0d8400885f4831f063c0c6836f01d609441b4418f831e04a40c6836f01d6091a0c7c18d06de03ac1b4818f0bca0fbc2b8418f831e06341b780eb06d20c5486485cf0b6a029c10e870e861b0edc0634247848e0da20c6c18d001e00441b7904b06c21bec19a82e2831b15c42da818d061a0fdc1b4430d8b6a1bd42bd418d86de16d40c684630b6a1bec82582e3066a0d84186804c866b182477a418fa0960b8a075c0eb00220d840c78243848604a20c7c0eb00220d8482582e310462fbc841871f0e6503ae36085b5031e0b8c07584df00ee0cd41b082ff0ae10cd618d8339069e476c0f68caf0bfa0afc1598bef0ee2297419a40eb809a16d2074c0eb01d11e061c181330d811c3e08380c7011643aa338c66d0211064638781908a0f17642834637867607b418d913326ba03c49ea9069042218dc924460d85d6464a233c3e107c6362a231c57b0b6909fe040857107060b8c30484bf062a09fa20cc0fb0bb21d521e9c53307c217542ba437d89f637745d6428f867e07b4144419384aa04a412e8193051e1064413867110b605a43c0925707a6245c390812711d612c4306925708321f3a147c25d06260974487885b104e01340f6825d0682179c3c0846903da13141a080e30aba119c147886f08c60df45b38b89074e43cc57e446381c64f340718b0308c6449c07b486f8bc6177c1d68b89177241f21e9c34105e6194c437428f82d20f4c390828f0131119e0f6834102d20b7c5b6831f175a119a096c12d07ad21be2338ab88ce319c4413c25d104d19c6071867113d6034c42d8341098a060c0718aed02d206543c082550252495c43781e9863e2d5c0f4486f832a245c0978445869223aa1e6c0ef10ea0f3422284491b250f361e68d4090b70b7442d886e90eb36546cf84431a9521be07d80fd18e1216e07780fd10b603f49dc485b94e2354a3f0c7e10f0121668328ec290af4e9418d82f71749211e0419090906b35e437640ab83e607b405545fb8bf618d2418c0fd19f5209e12588d88ff309741308255132d1fbe62d844918e91f8613188ba8aeb0e24882840888bb037406d806528d5100e2ba812884474414201422187ce0f8422e879c843f0884111821f1c89088669e82211a911f663ec87e11f4611247dc47e188861fe235fc26b063e51740f686bf1e8e0cfc0d1821086530ca475d47d78fae39d40a88cc88fbf0d94645815d02a61f4c62e47d7800a05740a98c688f9f16a46eb47c393621a9a3dec2a7285a2ada3dbcbcb1bba0f623d6cb192456138484847a9831222c2164c2c91e8512b65c184ac8f4325dc8bb8b8307510c5e18b81288e3f1c7c2b8478f8766428a3c2c39522f11e0613089148437086c41e404b80963f4a1e2c427078a21ba2b4c5691c4517ce3f78abc8b0f3dd40ea8f36886f10dc18944578be6161a011c45700451bf637e93d48bcf42cc2f344cf85aa133a2b1c8f511d1114e2b184528ec7005c4614755805a1e023a4c32d0e910f1612583c48e5703fc4f143ed8bba0fb2394c5431f8d1b1e27d86c68e2b453400746898d121ea2342d255001d0346068845286030bcc180443d887a1a12376c7cf08a50a1e14386848ce73544007466f8e2a)))) (q (q (ReplayFast.packedGroup 6 0x3bfa156c28700060ab2143c003050e1a0423e85ef02120e7442b808311da02c2143c003064d093e001803f049e0a1c193c2df0cf10a1e07186810bd617bc08482e90cee1c3a127c0a3000611a412783270a21093e23484130b52000c2588e090876279c12782870a230a9c0be44ff88d2049a258c4b104b2219a209c88100060b7c04bc10b0212104c75f400381c60e641d1839f0006220400382df1ad63e9c7ce8fbb1e52176c3b489131b1203fc43d400388d20e8c1cf8003073216a4352807900f613fc7f98da100ae0f8c04b85c90e62141a04bc09701c610ec2ba85ef0a5614dc29d868101823e0c16f81ad150624a227fc5a90d4a13fc21d85ef0d020b7c7d387691b1113fe2e484ff0a0d000e07f85a912e6038c4bd8fdd06c2348c017851106e21b4434c86e50816095c001497b83ba25ec2ed843a92f717a42f7842b0d020b7c7b6497381c6404c7f28d2d12df176c482473181c613fc35285a90b960b7c7dd8fa71b12176c3c146a59ff6404c3b48da889ff13fc2e5800705be35ac49444ff8c020cbc21d827b0d4a050c2ed84fe8d4b10ec3f5825f13ce0044450913b0376014c0f181d51f050ab6234810b02121a9409386790e62079c1564327910216a43d7843d064d1e0602883d2855b0ab477887b502ae380a398c10902164e2c16d801128ca183a352c8810b52334c21d85db0baa332c3598cd08cef25cc4b7897b0cee046466b846914fa025c26884d3021205f433c806522ce328402d83d319a214f42f08b6323661254398910709f61e04352497b92e619dc1dd8c8f073a32f448985c90baa33443b881090466183a4bacbbd268125ce0ab811902fa19e48b3897183b63aba33bc1190ced25be66081571db525ae4b58dd31b7a054c2348dfe92d711a44b58159029639c24b5ce25029e3b9a4b3ce1502963a2a4a3c14324460b62481c9471205259619f81f492c70b7c5a882dc92c3176c22b495f8d0213724aec9e104be27024acca25049227824abc4a521422ea4086802492ab057c36c49539de605647024951822a0bd24a7c46d0c0e03b24a6c5612159252e006801b000e02c24a3c137026622da4a1c137026a22b249fc46909b9212e24a811510730bd43748788806f48f456480370f0d1116236844503160d244554787868204ec3c3433590720cd4425493d82ae052c633493783f604a2103c797040e4ad237ec6fd05391dee45a818b143d012e025877b0882110c730477b8ef63972498c62b09ab1fec3e98c9487ab12941eb83d50bc6121426a46599c8e110c7bc449f893e196248ec9511091245607e8d5a853307e436e829883af31cc75381d71d25244e20592051649183e30781e103aa32823b2c2150ec923f6252816d20c51936326911888eb001c190933288b7085422d400f88ea003a2b9c573001d0cc6198800e831b0634007432f865e003a47ad08f001d0a06140800e8a47148c00744e589ca003a3c2c785001d1eb63d6800e91e748c4007445d88ba003a3b6c76d001d11ce239800e85eb0bd40074425884a003a476d22b001d23ae6bd800e88f711ec00742ed85da003a116c22d001d040e081800e91d328b4007450d8a1a003a3c6c78d001d1a86350800e91b3482c007447d88fa003a44fc89f001d2036406800e91af360400747a58f4a003a414c829001d1e8e3d1800e8e9b1d3400742e785ce003a469cdbb001d069e0d3800e919b29bc00748c3946e003a460ca8d001d205640a800e917f49d4007455d8aba003a453ca81001d1f963f2800e900b201400747b38f66003a3d7c7af001d1b2e365800e914b27b40074807900e003a451c9eb001d2266a35800e836b06d4007488da54a003a443cb1b001d220658b800e90ff495c0074875a0b6003a437d14b001d06060c0800e908f43b4007482da25e003a0c2c185001d208e895800e9007453400746258c4a003a341d091001d1346268800e88d311a400744a38946003a33ec67d001d1316262800e8d031a0c00745cb8d02003a26ec4dd001d136e26d800e89af135c00744d589aa003a269c4d3001d129e253800e894b129400745618b96001c39b41018ac204023fcc56d133a186c0158039249209ac0d147f787321f5e17481088fab0b7c35a47cf801e152425287c5119a07e23dfc23b014e428c401833f22f91e9e8da91b904751e762ea8cda84470f8429982228f0301fc2e0425984b204a23b8c00f094a14f43e390330b811d86544823a8ebb003c252853d017d1d5e007810b07460e849054747801e128c5a747459cd61da46a54743809a086a399c2d514c11c7e00787b5021a0bd22ebc3d70bad19de33b815902ae3312387cde303c231421c4c389098d195632a8651267d098e1318aec82bb39bc0ae8e228df7018c91a43cd879a2692131c6f10c72050c3158e5912b6098c17846f395da050c31c87d88de318ac4288e588da72c0c00746c186660ca4a3446bd96562d32355d1b907511a4e18c82a48cf7042c0538bbc8caf125c9ca941c8c4713845de85ee8c1f323c0ed8f168c0b25bc2f54235846a041a2fec5ef06ca505487e45f597062e1490945e5992a075465345cf8eba1d5c3ba45bd877e0f0c68c45b5a2ee16d22ddc03b0c1d16d684d8b830759008e09b813512ce008c4b045b188be3882074cc3101d2062413d44bd88be2c9a194c32902ba) (ReplayFast.packedGroup 6 0x82e1798759054906fe34085ef0986042a0dec003054e082c0de40e787320e7c1d1846908aa04742e481bf15da2c549bc87890f0e33b475c8dcb1c36039c224873104f704d445a41bf873e0e8c2e480e30f0d047616f81bf0216041c08e867d10fe1a141d185ed08562fd208ec1bf023a0c0c083810b05be172413d8469096e192432e91b50fb204bc22244b788d2042c03d862509061d1c18188eb0fca48f41d08395096e201c0f18fb0900f0c0c0a98444862b3edc0a98e5684f716a413d839f0732232c1d1831484f716a413d845f13ce3eda13dc5a9031622d413d84591f6d06fe219811d85be13143128803023a06562d481bf032a238a08ec4c5100618942d482df021601ec03f8107024e03240df88130c721e646fb824911be047446a47b787ce36123c9c82b11791e1e6768ebd120a3ada3a8c45121762e4c1ee81048e63103c08e90e1115502de05b875110c2103445a470f97ae42ec5c346e5a3720e3c03682d2850b0a1409346d18ba60a6235dc2151e8e2c7a357c6810bd918a60858109172601a40e044718d0224321a4c47107de22cc42084c50692200c49643498326226419e812f0db623bc1a489268c4f20d447a447190820cdc0c489af124d0fbe1f7883f07e311c449043ef87de24ac1fe884087df0fbc1f888488b7b250c48142f185e2283409989808b0712ac2eb44038b7a03021a8c4c506a10d7e1a087870305087e4338403043d09fe19e8142843f23e408e89348353128c08f81a8842f273c3c94213a48a1cdc95f81b483331a9c5e8868c8113022418d82ed0212041c01a80a7013a0664048851b2716080c2b9904b07361a048cc86b30ab60e8c03c91850fce050c1a5835f05c106660448109020e029c1d0809d05da001c18d82170ae61a042c183a300f20d9c10992eb05fa066408c871f043e4e143f28126843f04241cd83a12096488c4b6835f04fe189c10f88e08c4f1aec05681530f36249a13fc02304fd0d7e36c862902be17541af41998746227c1d088f303324d34349419987460e8444f88f3270a014c15086270db218a422f81988c4f07547c745838a2a1a0435242a18c4e23c430388f8841b31940ab8dbe81130224041808b01c201a406e80ff11222aac1ee82a12096160c106924512be1a0423485310c721aba30fc14b18a508362c1808b01ba02241ee80831556224407f80e100d20a8482580a7085a2ae4106895f0d02187c23491c70a621abe2b1865a841b412c359855b12da083427684eb0a320ee432c83a68b07022c06e808907ba020c555889101fe038403482a12096029c21684f509e614fc29e83b90b062ae410686590f32118a32cc46909a2134c8b180f32539083630f904b09ba24fc1ce916302fa0834432812b0b9a0efc5ac8e608c3f1a042f54583814e155c2b042a1814e0c6c58f85830c3e2e942b088470d020a841aa461f8b0614fc27484f50636085c00382fd05ee2d8416988c30c3e000c35786d10dca1b642148c8b03aa1962372cf6303aa3e42368c5d916b11abe06086999916190c29c4583814e160c17b8b611186156c00191868b07160c003831b174a15b428a899d0b3e07e44238bd305b5160e18d81f1174a160c92242178a7a2f52045c08906360bb419d80f103da4d74045916d271d022e0f6833b269245b45b640898636022417681ed27aa08445e28b1e81130c6c06e80c71782042c0458089042e1a6435283a312bd1a962b0855a8d330e84173468d828621440e484c71d0d066e59286af0335036603380d88cef30a4292460b8dea20840574537898a22640c1834105ba205a288c189116d13fe16f8c70848f091c48b4413898a136a12cc2590f290ba63158302849f07fc094421d88920c0a001c0030bb2093c1cf83a30732000c23482e90bde19f434085a905be104c18a89e7043a27cc4f88861049222d403f89b2843b181c10e431581c63e7c7df8fab120a1da418a8d0e88270b7c2d48413023a182c0938df4882716a420986090439104e0718f9f0a1e0efc205920506d90ba6234824f0f2a220421d85a9073e01e400182e905b60f6c490812710ce0efc6fc43db80220ce425283d71e8623b48198bbb09fa201c3db8493092209c464242e981c63e7c14383bf1e5a24847a1868c85530aa44c0424f88d2049c174824f000611a427f886703c20f6c440800705be1a346ef43db8b520f6c21d937d082513fe2ec800285d3093c001846909fe176443382e909ef16a421d8c5487b7219c2d4843b083237e2174c8810f29093e127810905d20e742f785e90d020f6a209cde502ae3a7a1edc42b05be4b5a174c1090216093c2e4800308d2038c3aa82e91d6e05441ed8e4b007a13c2174c10902160b7c16d8681067217ac2f7847d118610ac9c588ed15aa0ba40ab81d685d3076c6f4424f8216042412784730d0217bc9c594650c9d0ab60eb8c6d050f0efc489424f88d2049c16f810b000611a41278041014a31c462583db077e305a127c2df09ee0b7c0858109010611a4032802502d6045414385a9091a279c638824f031617a413d938b00fe5194404424f85be093a143c4e51295093e08482e90b56042c04180b508d216a42468a6b049e32ec26284d30bc24b1c24a83a907920ee2127c9e704f6062c90b400389fe000c085824f055a0a1c20980030d0e0c9e66b8e0d02ae)) (q (ReplayFast.packedGroup 6 0x46e43d4427d87320e54252874d09ba22fc406889f23722eec5c390fd0d3a1cf4181827d0907116407643db853e02a421283db00c60e541cc8e3b0eee22fc4178bba87b70a7c21280a900720f1c1c891b927f2120c2e5877503e2042403491b509961cf426a83db16b1120e8dc8602884b1abc3408547012a2e521e3c29f00720ebc1ba85f9237221c405987de85571294155429f87261504252829f055707e481985810ab50a7e1cb83930333145414f40a9833202a42a08589072e0a7a054c0a70152018c71d429f977622fa054c199014e00e425283af08d246e414f903303e221fc054854703f2171c2948b570b5102a69fc80a701521abc0d888c105b90a7e053859503e31dd43ad4199872a0e4c8dc8199033b06741554199872a00e41c9837723721c441ba819900d20e340fc881703e21e2c14f881f1016170a14fc4c52372029c0d84199872a00e41e88393015202841e491b9014e009491a81990906109429288ce836310cc53f4199872222fa01cc039163206c410183d110b22074023937d051a16dc1bc837707220e54061809103321fa4a2f85928333028405390610a8e152c1c691850bd21f9c4378149060e0cf41a580e1033106c601c8b1906ee089c1c681b0844f12940fc858925f106c601c8859103a0de41c8839501860e3c91a9185036100ae343802a8363229c58c80470b6e4df4141837906ea02441e3874b0b2a06c400d829f082e23f4262810b01ba05240d9c43306c906c6830802503620ce443741b1894a06c408a8143098a12520d8c89f022d00e642c881d036613a41c68c15044e15b4270899d0d06122c1db81b1075e00e403e901506ce4e543a6826d022e1d2c230c2b9028506c6274838d044e138460a854f0a96151c423839903622c8c10d81b50d5e4cba10dc10b1852086a13fc10b0af506c62708683076e122c2b6899d1596167413f82df05ba06c43a582b9241e009213fd26502921a9c06d8ac5110e21a448e84c70c561182113cc1507ae23b45ae803f0f920edc0dd81b9004a0a0c449811704130ae413f82dc8367211c42c881d012212940fc852107ae2eec47682090926135c1cc838f236a06cc8dc85c1044e207c62f45c18a4217041eb41b3894a216440e884703f214841eb8bbb09ae46d41c7839912ee06cc2e0c109285906ce29083d7108e029c0d982df0fa6221c56285c10fd62472423c4a5108d216625285410726146c0fc8847876a40cc2708682903b211c42c8861014e20745db839511b1218640687ac903b216442380a7025a16242a7941d101a207242cc85900c64f4242cc847075e030ca0e48578c5632e2423c3992372507240ec7ad00c60e5417393d08fd307e43c581b88fa71a0433f452581de14923d4c04d0eea21221e2c42707891dd63e985db0fd11d6e54d88488eab05ac01484fd10491aa634382c6896b12d43ad81e70ee91a8e3518c8703ce3c9a351c1e103c632c229cc4df0759130e0da82a10a71084e109924524ca1cf2185c2a1127a0c2a0abc4c302ad0ab63aa82ac87e30bc440e4177815e02c434880410136073a0b2c7a907e2490446d8165274e22c20b2c07702ee1aa435184dd08aa11a460b816487e31a041f847a98f52069c1f84841927e06fa41ac7451cf916ce2d98e7c90434434002481d8c722d646344817894a0fac1c781f9002a0ed494e4727882e23f238cc43b10611c1e276934a8cdf16a443e8f5903c233322d7d1f30b5a16bc46e44bd8c561b62257c42706931c842bd43338e4e490a192c325095e131419984db094a0d22257c32508e222cc4d8892688e322cc0c48840864b12f449284af064a11c422a8333121a24b4348860711ba3a6449344af864a12bc4968a29124d12be25e8924864b129c19984db095e11c422a866f15e206d419283390c021c6494c466f897a21fc3378a91102e05bc383481792d2284c40e8a14897b0ccc49f447189ba0cce25e8681124e0ccc514890c86672494340833311ae2a42199c67d08e2205c1998a40902f11c418887078c26249a25ec67d12590cce3098311125909ee0c488428033006422f880680330ca4199827b01c601e426e801922a2386c25e8817213e3ae402c83d31d8217849108706902f172400289f710b20e842f18e831d6e3afc1438e90897b0ca419984a304f6006470d80791046038c25e88171d720e6c37d91b90d6a0b3c178481780b20f4c76090770e6a27da25ed09f1d7201641e9910d1d81006613d84a31046006425e88c70206170c170850d88be1b6225ec84708be0c0a13dc4bd09b9006626e8329066622fc2428019094a120c13e8f45259212f48758f4506ea0eec071850d01fe1384029827b02a6392c48985c90baa420472a427b9d6e244c2e485d521023b0200cc8bf098a006470d880708b209ea403c465125d006645f84c50032054c6db845f0606049c82586390fcb1e6472c4333a87a0cca3acc3a3117d1cc67b481db195914f600391a50d66178429e862700061a1232ec8c702bd16ce0f38c69073e39842d98ce50c9303d448245b383ce29c463444c382a2052c62b415798d2055c6e144b788d22e4a1c0c0b128a2430a105c3a9096e05a4262810b02121be404180650f6a1ba43fa820b022a0f3c2348380896f0ea4085814304d60a9c23483810166082c16384d10ce216cc0b58115079d) (q (ReplayFast.packedGroup 6 0xcfc068839f06ee01e43aa837500fe02940ce80f10a9210ac1f5805303c601f491e82bd083e3ec40ac8df081e31a7417f90fc81cf003c02f808f073e0d9c03c807f264218fc052819d01ce2c6406880a70469039e0a1803921fa0c0c4b084aa81a302449be909d163101f6990822b04e20b3444f82851305017e052800f007600e40ce8bb900fa38e41cf83770476017c36e823b15da03444b2907281a30f3422b40a5801e00ec01c819d067602945dc807d1c720e7c1bb80d1103e017c0dc81f500a6078c22b825b1089029619d800f00720674252807f0ce6040c008847305da2c641cf837700f2203401381430c720f64538805303c6115c0528457100e0c8a052c80726421a72013d1370b421cf4605400f807206741d28469004e003c06880e714e203c405283d70d061d3c44c88e927a611f455a904b22b6234438c884881cf003c0688027033a048407381e300a64f4480a907715f5048619d81ed22660c6c1448e3b09dd039e9bc88870f122344424825501de096c4a481351a8903463408094801f009c01c819d001e0f5c01a8a711c76228c5dc823b099203448e2890681a30b74040caed10b62144316400f804e067404080e7024229c402e800f014a0d0c05d80d105de08e42bd85df0129034601c819d074a0204013812100ba4f4424b8a71001e039c05280bb087e11a4171851d0c3a03442bd4121807206741d2808101ce009c234860d030e0b7419f826b033601f4090851d0c3a198c3fc419b833a02040c382dd0476039c26491c504d1061e040823b0c1a009c0ce8497282a13849e8828f0b2a13bc26486390686098a073c2df0cad02060d58039033a0e9401380611c761a0c248819b03a6039c04082ef14ce16342cd857a810300e40ce83a5004e018407382df27a2014c71d86830922121413e818701024f4c8558919044909f6219841e81cf0b7c71d937906860cfc3c480e70c72098a0e9c061087e4f440e982a30afa14745338e3327f5074e16e81c70e42174c2bd419b804e018471d8683090a2ee4005843f27a206ac01c819d074a11a406c842b045208bc040819b05ba071c0e9419b89220a8c28e87bb1ffa18742a680d10d6a21245ac82e481030b7c3ea8081023a247a040c1931091009e01c819d074a01fc013814300f21d54047836700f6038c23483bb01020cec2398639078e0b6c13c87f503362d741eb88ed022e29c42488293050a014c13e822b0fd60bc45ac8834833700e40ce83a5004e0f1c16d827905da11cc339807f028601ec07183bb25421cf490990ad033609f4361419b85e2066c8d643c785da11cc339934900062fd439e9212810301fc013814305ba020431c86b7000a39644ad83028763176c72840bf89560bc470d4081804e00e40ce83a505ba01fc0a18081017e0c5e12f84aa817f386c12f82f0810301fc2348503012a19f40b78081116a20ac49740818c720e344a187e4804f01e43aa808f06ce01fc03d8039033a0e94234833f002209c401381a311da3d0c00183b1202a070c05f83250bd216ac0d08257062e0e34569846d0c5602021c6c303065a1b2449d431781da2b4a12bc22701da22d44d88a1a844f244443188ae83430c5c9fe8916817f1e5412f8257128a264c4ca8917062e0682013c01100f21d540ce8027092e0b7c05f822684fb02a40cdc1e303aa095c0cd8f74844f004403f85cf21fa1c8446884aa817f00e40ce83a5092e0b7c03f80e308d20eec2e480d121fa03b423680a900a629c41eb85d327e6181c2f94027867e01e43aa808f06ce038c01c819d074a11a41dd81c704fa29c402980bf0b920fe484585d309ca16a45ae88ed0bd2124411580271306244c35c40bf84fa29c402981c7094a02fc113423d84ae066a113c011067e00e40ce83a5077608f42df82270386161400142278d0e089c3ca427d838e004425283d70d06174c2c284850d0e136a113c7d504f2095c0f1819b1fc106761d08227033a09f411d93430a860cfc1fa427d94e21a0c2428758844f14545dd8758833b1b743ae40a5801e4112031c23b067e08e417e81f320ba206a01cc27d06ee0e5403180a5033a00e41c682270216131a1c6c27d07220e5403180a5033a00e42a78f49021630a422f8844853f042c3d4427d80c602940ce80390d0609f4406854f0732042c0f8427d80c602940ce8039237223641cc91b5020a07c20cec541072649141eb40a580c602941c9839707a9029603180a506ee086c2a7819c843712940fc83b50f3d0676052839500721c441ba837700c606748698f4f102d067621280a5072a00e49fc82df033a1c441ba837700c60e44402861d06f2174c2a5838d0436006c20b82b1098a15fc4b1910b2801086e9fc819d0e22009410d82b1098a042c0d8421b85ba045408886e705c50296212806307ae165410d868307322032031c03907760a7c13e85c9014a018c1ca8e3b14e2038c02991b90153244c0f18586814b029413e83db053e02a401c86a305be03441e3845508d22bb4026812904a607be44589170c0e18ac0f740a584fa0a7c05283af06ea18a2052c27d07b60a7c01c86a305ba0b7c1358469072212d48dc8711014a027c25281090fee205403491b509960c4c07085e9103613441e5840684fb0f6c14f80a9007209f435182dd237207c43ba809f014a0d9440a84aa898f) (ReplayFast.packedGroup 6 0x71c0e2875503a64c14394924506ee08020d5c037007206ac2a481c50eaa074c0d58bb322da1ca41ce82018d36078420c8f2083a70ea438586a283370cfca0e88090e2e08e428d853f0b7d061601980fb006e074c2e180390e62066c0c241d3806e00e436981d3260a145497580150012080428c83c500060e9a100c1252689074e01b803907521a8c07b810b078903de58c80a7078900ce01b8039077632b40198cb50a660f842ea840114321b8412e86d510920cac1c24033995a2ecc0d5842b01ee30dc1f180570ed232c48b6839d0e5232cc6558c870bb200cc31741aba83a3cf4404404b80ee2122024c0370072012c0d58049195a1cc40f381e11f4a1ca479141ab806e00e43698bb301e245b439a80030a2e146c89d9447268a304c404916304664c8a078c03700720ea4351941d06ee2c6405387ce8093038c07881850336012435a8a3f065628620cdc3d300ea016c64c4049a19e01241e94185996a079c0f081db1f7a3cac3948f6e81e30f8465a81e703b6119c7de8bb11edd012e42d884904be220c444803700721b4c445884915da12e409b83f2806f012c01b9379001e470c17a8180806f012c262800f0072129441180f100f60e8c1cf81870036204c5c1819b022600dc16e91e1110e0cf431c85c314e215441eb86830b120d6a01bc4a5104601ec0c38113098a00dc1cf83a3092e06ac53880a7030a4d3c5fa41ab82d2041c1eb817b0345066e452889903021a1c16e8a71000e204424b418790721a82078c04b001e02a646684a51046148c1d1839f17060b7437b8497108e4054a0a84e92289023e1c6822680c311a430a404b830e01e40258061001e00e425284e5015229c433680e1011e0a048e5839f06ee1654a0a895f0c3a03c418190fd2436353a078c0f10906057c90d90fc81e31a7490d819a8153012c0c384e500c20c940078039020e02a40538199074a185443083d10bd222840784199834211a412b832d033222d4076882b14b227620ccc1a1071a20ac98741878096003c03091c3015204e49f88433136102de31580b6815317241dd86af0d02228426e87d30e060e7c2fe901500a603f4054413995da1bd435340618742017a025c00f0072012c0308139030e4de43c491c3074a0dd42e184dd164e06640ce879b08e1067677285d11dd1066622c88b5026a09ec4278568830f04e401c804b00c20e941ba800f0b8605843f583d1020e19b4298818702a603120c3c773029604ac7004139833201e401c804b00c20e941bb8b89001e24e409c866d0b86117c0c3921b0396115c0af81e3095610a4267937c830f00e434e8ba126fa1fa42558551099e18e209cc00f00c200e402583a506ea066449c80e3033a050c0d5818708b204e440c8d871f621e0c7d141ab80720e941bb8375001e1ddc825861d08be04e421d88191f6d067603c8755074a0ddc5c4819d2436072c22b81e300a61f6458c8c15056e0acc0538b4b022e068c259419d82720e920c3c345143d04e622f869d02722c62030c187094a018426d804b073e2eec23e868309c200d45dc861a80c311a40c3804b001e067403091c502c2074c8e2921b26f21e242e58639035a0e2484982010542155480c4061833a061c593846926f21e24007804b035605840e985cb044a01849b181cb087e4fcc267862b0542259a112c7eb007215442c488d083a710cc0b041ab801e170a0cec1870333003c8e1804b0072212448e8cdf006a2ee42e18915049607744ea89cb1af9061e007839f011e003c05388d10243090c47240a580061fac8258b5905e2050c41a408f861a1a0a025c3a10746236404783a3001e0e843b88039094a135c44f84dd090e12245dd919909c22d840528079014e027c27e92eb0096050c91e8957022629940c382cb02420ce436c83031d81061e3ff82b90cd21cf2090c2cb067229cc07684590c41012e00783a10ee20e8c02585af05c1012e01c800f07421dc41d18a7109ba129426b808f2332029405380e31776138402983bb0ffe1cf42e5866305be09e402586d906061ab4774404b809608f448940a5a6f22c9c3c4815f0712162a047c3a30742066202fc5570ab20aaa007c00f073e0484007805f011e140c58c807f014a00e40ce861506ee1b7416e85e90ba6071c0784121801e017c04785031632067424b839f06ea0ddc04a86dd0cfa17a430e85d30a9a099a062c5d50bb639ea047c12100be023c007803b007206741cf837706ce01f40c38161018a089408381ab03a643f2112c00f073e061c0628039033a01f40b08a710476074e00f815f1271048602f807f014a003c1ba82ff0241061e0628121001e0e7c406807d00be023c1b3837706ea01fc052803b007206740c383d1020e06ac48f830308b21ad43bd41ab8fd203441178550830f12941ec87eb14e2029c58c84ab083e014a090c00f073e01f402f807f014a0674090805f001e0e7c03e808f06ce0ddc052819d030d066e21481e308ad061e16e886f067e1a7c06881f9038e1a72090cebb01cf1ad425540c580be003c1ba839f00fe02940ce80c501e22c64003886e818b01f40078377073e02942a681f90d3e21ba03ec05f00f21d540478367001e0ddc1cf819d094a039c19f827101a201f42a281f9215a03141da83d914e2183402990ab239a078c00c8fb080fb003c02f808f06ce))))) (q (q (q (ReplayFast.packedGroup 6 0xe41d383ad0a32009c0108bb3260a00cc16e83c5277a15ea013c037002a00e41d68557074e146410d83c90da207e42e983790da6008426e86350bc219f42b587e927ea0bf417b82ef004e0b8c02580b312c5012e1d6916325d5009e40490430b69008600a84a51046257c01b801500720e9c1bc80210da613741d385cb17664fd401383a70a32156c27993052332164c231804b19aa1a62025c4630ec6172c167859706522d6425e85cd07c20524199876f18c5009e1d38519260a050c38283ab0985008601b801500720eb200ac037007200841d4801500e20ddc0108037004e04e435786810fa647142f78b190f8a24c2013c037004212d400a807106ee00e45ed846901ae03a402580d92216458c88193210396477419d913301562234013859081b3412c093404b806e11a40108071002a035c25a80e901e20ddc07e86a301b2113c15993c5036a012c3e7842b0b861f342cc8505061630c2025c01508d203f406c844f278a06d401b80210d4601c40258131030a1fac43384f6830b00dc1e88c28826306d4399887d18a9012e0258077235a079433740d9806e008407e801501b2172c16340d9806e01c400a863908d2008406b84b501d203c405b80fd0d460b6c1bb84a50d4e1874098940125da061431b91dd26ba009c8e580d8830b1f143e79321206e50b207ec015006e11a4010807101ae12d407480f106ee2c649be876d0d4e18741838639016e03f41418131067603cc386413181ba170c618868c81fb18e43b686a7006e066c9a480770b861a32078c14300d60b0c15e913d0d462c649be882906363d82074c46902d2131444c8887220e10ac15883cf0ced035e01b8021096a0054038837703e2507458c937d182a0a3414182d50c7203a40b48899110e1fcc06b40e982860d9405bc79902ad00560388021006e03a40d980370042005425a803305be0b7403880b706920f1205bc755038a0f1200ac0e900e2008401b80b7036202dc0388021006e005456585e90d46174c16e81c710bd005605b807106ee008423486dd0f8a1f3c39f84e3002a105c2f787cd09a20f3a05bc0e900e20ddc0108469006e024458c80b701e21b743e7873f002a01ac8b1867f082e134407983ce81e3165401085e8816f165401085e910fe2bb4010846908aa00dc36e80dd016e2b12074c4c5006e008401c8bdb08d2129426d80e90066225c16e8341102a060c88388fc81d313140b48377006e008401c8bdb08d203a42ca8b190d4612d416e82b10682441c0c140e9804200dc25285e90dba03a4a0e82dd1182472c40a40e9885615247c6818080e30084234803700e206fc08580e907a2148c2f482dd01e103a601b802108d201c40df832506ee139408583d1014e17a436e8198813f13141af4071813e008401b810b02120f440538b1900e21e5204fc377004200dc01c926502122c6408586a307a2000c10582d5113218e403882f116b216ca038c77508561faa010c2030041012664481d5193500860108469006e0e74074803305be0b7403880fd026206440c2818d0a2a46640d08b5106820124252810b0212136c04f83cb01c210b432c41a1a20e068426286708343129424a8797021504c6074803305be03f416e839d006e026c9829167056e49140e187a31e860684234825704be24e441582a881fb0e74074807100660b7401b813101fa012c11a82bf013649143bc413181d2199207ec6b301d200cc16f839d00e20b740108037077603f40e19305046903f63438cbf192e2a2c3ce84af122503a61ce802108d200dc25280e90e0a18e435980fd03ae026c3d090cf1762491486585790ece04c444385f70d2604640118201039201dc24c42018ef2012c63441d78402075c5ac40fd81d21c1431c8021006e49940848bb104022d6407e932b0b96193a100c7fb0bc903f601b81aa81d311a401b8dd9036a03a4109800281d311a46ec81b501d203f4353866b004200dc01c8127098614148b3807706a60c2c3f740e9851603f42348dd9036a00842a98455006e049c261916728ca226418580e914c2371a07ec39d004200dc404809b248a22141ce80370042202404d92450d3611a46ec81b50aa611a422a8127043e371c46880fd1091066e42b86a6804308040cd851b0406156c29f87350e520e74100803709c20894102859d02161a0c1db899d012200dc0108235830a0f12010c6a708d2052422e888710d21a34424898d049a29844358879004221ca112c4e10a36080c2ad8037036e06e439e82250af6234438288e9009626241f84225806e042a100c56d040617641004203873a017a100c51b006e0e742ad87290e6a0f5c29f818d27162ef43828149014e2d64198804b109203bc61f419b8a3602444ce839d00be0f5c394919927162ef40608203014e066c0ebc2610391066e5ac898d031b00e401b83a900e2061401982dd078a109c0c68f4312ea075a038c49300e223b20c2c03305ba00dc01c82df030a0f5c0cd807f01c60cfc0c8826b0e1a0ea45de81d78402075c30781ab0559080625581ab8bb2183a0cdc03700660b7c16e833f032209ac386857a830b00cc16f82dd067e00dc0c8826b0e1a09fc01b80390da60e9c01982dd05be09ac19f83a90a2a4664169910703221c342528bbd07961254024c4d10c9d00ce0198049006e00e40c281ab0336) (ReplayFast.packedGroup 6 0xdcc07482ed0c6a4d8c07882a10be503c644382ed021200a41b3816b09a2134c1cc8469074601e408380350fea469c825871f288612540788b5905e21d1460340f18bb603140958c00814b04241b3839907461fac052811503021e54035c06b000502960838109006a02c455c83a3000e0d9c0b5802909a2134c1cc8469092a0ee427d84eb09e6187431a832f014a03a600381090d0e00a206dc2830526045a06cc681127d01c619284670f6e3ea2035c0a5209618e202bc2df05b60ce41aa888d06361692018c7b106c100a626e807100d60e7c1d1802901fe015c01887691b2100c603583a300e200a407f871f00ae14bc07180d900a234e42ed803101d103661d1806b00e200a407f8057077e1da46d6808189c2018e0f1805280af038c6d3805707c60f4c1928fc3203a018c02885750776253428340638a5614ec77e8f88805301e40148071073e11a41d1807b08fa041c41c868309e2018c0408fe11a52381c1e0891b1f86108406d902106b2186a040c10709e2044c04080d91f42036c0ee8f7681b704544c1872e81b3038c4b74081820e344c0f18d07034605ec230407180d60e7c1d180e3005a016403880ff08fa1a0c03180db19fe0f4c0a58d330102036468940db81b611f4341806301863b540a580811f4201d40f18f3881b711f4341806300b2038c77c83d3029640747038fc301b310ac03a861a80c7038c2f78507124203641e080631fc1036668d83bf1a6102066fd8e070186338a03ac521182901c6016806b07460604038807501b60f8c04083251bc205c44bc85db204501d603a80d901b7369c0ee8d8281b30f8c1928333057602040b889790ff2141a040c7691df101c61d1806b005a06041cc807500f2473403840759b1e0f8c1928075026a05c43668a3e80eb0c9439c897880e30604016807106fe11243b48db280e301c449c86cd0606249c348812b0b861b5a038c0e30b9217b439f847306063be43c18d6480d70e641cf8469074601e45f38be91fae3fe406185db1a3e03fc7718d9703ba3dec035802d0302052c0b88dfd1f5e4734800806d0bda17d439f82b704560a12036c62b130101ae1cc83a31ff20e7c7eb80c31a3e03fc0ee8f7b0bb601ec38f8951107242ac8008faf130617d45ac406387ae248448282ae80bb00b42b1849a805b00b4731806b09b9014602b87e2805b00b42b98c6b08323a1406c802d0ae631ac02881db00c639b2028c05100ba0eec036822280bb01d4016808100e201741d1847b1cee0dac21f8e3b1b8a23cc673841d07821daa038cd4d073639b41f1832507dd00b606d80710059036e73f80c319cd01c62ed8e7e805b39fc038802d01b611bc07840db80e200b473f850b06d60eec20586e30d9e0dc40188dc51cfe036c078cd4d0f0639b41cc84dc81b700d407f805d01064d9c3d980da805b39fc6358075005a0eec074c90121e101c673f836b01d201c463540e99cfe0dac0748e771562191474640e981d20eec73f83991cda139c1f18a711a9903a6071807509ba0e641f783251cda0f8c2378d4c8187176c324408189ba01d40718399074639b473f87690bb6353448280ff19cd01d6635808101c6106474284dd01860e5c736807507a603668b68e88818731ac1b580c281af14f41f6408198d601b4635836b107e0efc74284dd07de0c9404080c39cfe01c61d491b900e102061cb85dd1cda0f84744407183be3922036c0f91c5501ae1cf8e2b073a39fc2348c6b0ac6396c0f28fe71c7d018e8dc8e48809f4f6c0b9404b8b5a11c2021c233112100e61888a07116d00ce01988b7140e0cb4718813f0f26180437688aa806f1a144af88af117a257c01b88b514520c0c19686c8806f00dc188895f0072184c45b403989460cb444f8303250e38c44e687410c02154c8238439086a047c1ba88b11b3a1f04094856d063e00e40858079008500e604e84f906ce042403483ac806f22ac304832d1c6222da019c16f10fe33a2015c4ff00ee238a009c0131e460784656401387c23cac0f08cb48013005438384f50012004c35580c306f22c649be802b039e03dc0338105078900ae00a826f063e194c27d84f509da00ac34b81d30c7a02e4035806704621efc040402b85ba268c8df8b9d004f123c2ff40138012005438386a305be0b7415f80130d5207143298611064209d48dc804f17b60092009c027002a1c1c351865309f613d44bb81cf00261aa40fb868906421f2c2f84027802a1c1c354861120c1002600a870709f613d4276941d05be00ac308868920c2009c1d491b5071e042400481b90f51009e1e88b19053d008600a8707283a0b7427683ad0d16009c58c8021193a1dd415d845f099607d44ac4027802a1c1ca0e82df09f613d4015859d0d11008600a84ed0d161c1c1d6941d05ba13d458c8c9d0eea117c8da838f12b201b44834015807200dc00a8021004e1b4c1d383ad0a320de402580e31766156c982803316f6064416e80711632322c06b806301ba1d4c232821681af0b74262834112c604f409d872680e30b7425293bd1046038c06e91291861012e0258015006e00e41d6867b009600dc00a8039075a0e9c28c8027260a156c2958bb30776322c02480d700e206aa06bc45f08161b8436a838b01ae01d402d8ca2809301240f0863281af0f841c2407187a2042a025c037002a)) (q (ReplayFast.packedGroup 6 0x257c4368c8b1242119451d8a09149226ac1f28430820b006408080f90216221c064833d008a01fc04f80b1153e1c2446184d30a1a322a080c01900fe00a434085ae81fb006421e8899008a235c07e802900f6134c340809f01662d6431c80051c22056480540fd8e5a226403f80f9020a2a6497586a281f3042c44380c90e5a0cf446b8169007e382c27080b1257a000c449906c80330114253807f0032134c0148109021603e407e809f007e028c08085a525a60c9404688ff1f1a043602483e1020b04140ed81e11e31041664881d519450406022801909a600a408580fd013e00fc07c800302024c9415e864e8203006400180fd008a11fc0b488d700fe129c26980290216042406480f902f61ed404f803f014604045af85bb27e60a448da867907524d1430e84fb0c0a1332080c2ef03ee4bb41be931481fb011400c84d30052042408580f90f6a05ec06680c908fe01fc0b4818f028a044c0808003058a041407e8326820b17ac2b3860482032d848e940f98f460d0416e80450032134c01487a30682042405a807f01d603dc0ed908481ef18e43cc81511cb103ae3cc8536811b00a41c8839706250066074808d00320b743604019898a02343d285c903021e8c07484dd008a235c071807b01fe0b7400c8d0b01d642ec2f18f99120a3ec2075cd0b0766093c7d9408d811a03a61ae809f00f6197a04bc10901d6042a046c07f11ae262431c80b305ba0234002821904921ada046c7990c7202340ac8fb8811b18e407c40459046104c46b84c502d202340018127040e025c02280f701d2001c44c843d06e6425c883886708762c2c24a4097811a235c209800d013e18e404b86810cfa0b642d4879905423f3204bc823001a027c04680030c72235c093841306e6025c00385cb05b212c407cc7991bed025e31c88d7024e10f4433843b16b23852046c413098a05a407c801b001a09b4082810b0162001c18f808d012e1a1c19e90390f5e416485e8893234e4a0455c4097811a03e4006801b020a042c058831f013e104c3408097070e0b748b4810c812f13140b48ab9092a0454086408d81f2003400d8105021602c418f8007021209b420988d7098a05a4245849102020ee45b18bfd011a40dc27584f3142e0cf40bd80db236a1a1c4078097064a0f8465684191f2d041607c800d013e006c41183a3073e041410383b90aca18ec03585e90fd603fc5ac84031241041600684c502d20434425810505f603fc43a410d801a027c13688d7098a05a43d1889905d60bec16e84952886105423a8f60820b003413684c502d2043442582f3060a024415282110caa0dea07cc0f900f6061a07cc41301f219f407880f700fe042408580cd0dd213e401f81c10df24bac08282470c1d041603f827681f303c4209868701e203dc07c882300fe235c00385c300d603243748a2106ce114c085898917f605f407ec5d90f2903e6078841311ae13140b486870ca2199c24a8611082d03de2098045000e03a434340f19132412c396814481d3208c20985df00d603240668c4c808b081c411841311ae13140b480450cfa178c2ef92d300d603248da86e906ce1be2022c5a50ca2065c24a40218212008402283a70da60692010c0e9028619b40088045064a007c010404582120e9c0228147074e0eb428c80e9054e20b40328141022a01145b28439075a007c07880e9028603dc3bb895f0dfe4e1207bc2df0c320c9443740f1875a0e9c28c8325233103a61d388d70e9a16ec5b24045808a13c2063d02516320e9a05ec01b018d029609a83fe813b4e2c4498bbc80e312dc1d64035810e17a408384e1014a125c084807900d6021c2f4810716c2121c038838f09ea427c1ca895f064a13842b6899d041e00dc2c7809d17ee00a433e803505be0b740d487f50fce187415c91a7023202f4043806b006e042408385e909c2014c0f181ea817b13040b383e707be02f4236894f01da21dc18184a108ed02f60028d5b0c823582038c1070bd2083c04e810900f22fdc2b6899d12be00d41d284a900e2251c16f87ab05721f9a052c487020e17a41078b610ada26748dc84ad0be201c2043c06b020e042403c8029010e001c3dc84f9017a13842b09097041e2e1c228851f11ae07e443782ed26c602940b0869d02a6031435a8113069642f2052c0a5124102f60438007021200a43f589210d0e1fac00382ed110e029649589391282239405e88ba810f01ac0848029020e01e401a8b91003602140c38839010e1fac052886f23ba0482052c7770f29021e2d285610cc61ddc5c3838f0a3e168c27d86350cba0c0c6a7406b820e042401a802907460e6426880a5003602740c380870d02234c2d2806a810f11a408480a50036041c04e808702da00a426884d3074603a424a841709da13d427d80f10b46000c344868681e317a438a930081d30424052801b020e00d40c3809d010a00a432882fb0d0e1f6c0cc8324814b042401484d109a60e6423483a3020e00d41b380b102d602942f486af0b1e1384103820f01e2125417d887501d103c6003841502221874171807081d304241d180a50bd215b408380350162163c19286af000e0e6423486530c3a0fa41cf846908da253c07688770606128424f8bcd149e0ef459a40a5820e042401a80b1000e11a41d18029014a1cdc2709097040e) (q (ReplayFast.packedGroup 6 0x400684b726ca0ea4070909f011a0cfc16982fd0b71023603981090216000425b93650752427c32d4067867e2c02021c073021600040218067096e1aaa033d1b90759010e0218a890001010e2a180010a2a0fac039810b09c20424041800d112208bc114804300ce00bc2b6899d01c6172419285e309ba24fc25b8397013e019401e8025172e083c05882850776203c48983e11d290196039812307c20532017c07302160004006801f096e050c017809b057a46e41d492450bc63b1a017c073021201940068001003e050408a810b01062aac0a1833f00221e5c2b6899d005e129402b8239060a1254268808d02c217b43ca408d800201cc00f802f02161e5c0068057096e0b9c1dd82a701c60e5c28a809f011a172448981b90c2d0236000801f005e12940858797021201940068141022a15b44ce80831556050c19f805704720c1424a84d100221e542ea8f0480af042c25b87f7075217743ae402f8216007c25b81090106003455580210fee035c1d44021801a050c19f82a720fa0e0200fc89f09ba04240858083001a2aac03287b5257a050c1e88b9300220cfc0a388eb003e198c343846b20fa178c29c4001804200040178c771dce1064765810b0212020c00681e11d2e015c0328aab0286050419f80d080af00bc0008593004200040178c771dce10647658527182a0ca2010c02f000200842c9805702aa0ca404683ad19aa078470c408d8042015c0aa8e2508323874000839303ce057202bc02f021600040108593007a0424041800d18f6316c2ec805700d20384012810f00d200340e091b5213e206c1784057805e00040108c5b18e231ec2ec810b0b26042404184dd001a038c1d68c7519aa01642218c6d07a607f43b185e1221a010c2e182f1135a1b9c59e4021805e042400084dd012e019402b815b011a023c01083ad18ea0f8463e846b0d6502360178001012e042c08487b500ae056c406889f011a23b463988f325a1023e0178001012e015c0ad800d232200141c9864518f1015e01781090216000400f87b5188a076c6e4402f80f200bc0e0802f073602a4495808f005e0e54000880d11da015c1cd80a912420f9c37d80ac80af35743898d54805f00bc051805707ce0f8c76e8edb0bb2023c00084dd0d66170c5b983a51db200440f1868700a6001c58c40578146003402b8979136228fa02bc0570151028e017832507ce0f8c00084dd1dba178476c8ed7001a00dc04789850d02053c6e686c5231a191c76f402f811e00040068d5d1aae17640178d5709ba356405183e11abe44340028ba30c86467c6b040a388be28fa047c0ff016a01cc00680e3011e02a406680bf0d1e0e5405180e501d214bc07883e108121b8436a838527ba25e2078cefb078633e2074cedb078633c2072c42b03ba0392051c001016a003405140e599d60f0c75740bf81fe023c0548001114e02d400680be819b02a400088a7016a003467a8ef1078602fe49080a38bd200dc2d5921680af1acc02b408f873603fc03d8079000200343b28791018e3d1c0bc86b0805f0c9437780368003023c00080a901c602fc0518c79073e0e647668ed9077e143c20586e30d9e0dc40178cf501fe356c1f180c9864a24aa051c0a3017e142400080a90006038c1cf8399019a3b241438905077e3a54678840b01fe1b8c367837106da046c0648dcc819b000c0148399073e02fc00080a9019a03fc1eb85d70d1e0c9433e868107c2242c6088ad2819b1da428480e31aaa0a1c1df805308161b8c367837106da046c69a80c985261b1205fc0010152023c0718c7b1de20e7c1cc8ecf1db624143b48cf701fe3572054c5d90e39023e0008073011d028e000808f8212042c041800d011e010c1b2408f82160004006808f0b76042404180030fd617a41b28891045e08a46778b732096034400490370161023e072800181c60e8c1cb839d011e000404f84191df61e0476d409f81c63b243c08ed08003038c63d8c7518e6023463e85cd07a6143c1f084010002261a047c3a30212042c041839d001a038c021809f011e31ec639850f0bb2102c48986e318da1b3c1b8836d0236311466a8c70811f0e8c084810b01060034021839d12e21064047409f87460e740468971077e023e0ed8ea6811b31ec1df8c7280ff023c4974039868e062c45a803908d9015e2ea85d91df5012616e800d017e0ec417c8303062e256a022c00d0fd6160a00ccc831daa106477f400d801a2294022834700321a1c003825880330114006874d0032027c452845500fe235c33e804900ae023409480a30fda103c1fd89088147091446f408d8c56012202bc00d0e9a029c2ca82c880930034452867d008a1d3400c809f08aa235c3cc893b081a24ba022c00d00fe011451a8014808b003403f8045009223342d74049808a003400c809f0c7201fc0e686b70092042406681cb05ba32e40ed8f70809301fc0544045801a006404f8639008a1adc16e8fc8808b00343a68019013e18e403f88d7119a10f45ac800502fe2e0c1d18f9103ba406a00cc07b173d003602284a700fe006419e800d0b86257c34093a511fe1b6c001400d8032221c064872d008a03f4080810b01f2041400680a301d2134c078835702ee000c02b8325011a0f8402440e98202042c08280a3003203e421e8887008a129c03f88d701d2) (ReplayFast.packedGroup 6 0xc0c022800f00522a441f083e3009219f40178469006e013e09a823e805f0004006802e8093000400688c8808b003c000800d119200040068303005219f4022801d801a117c19280371fe204d4110400f801e3fd42ea801d0f2a00a433e800d00020c0c22f8fed008b11a4017c0ed0072089a00ec00f1fea175400686af003a00442d7401d82860bc4732400f80f600040178049001e00740228f851cf6054c0a58fbd2006381423493032886049c06d81d51ead01161f0800d124e16bc0088639066618ac73e401d8052003c2e5802f0092003407181430022412c33680870776018415085a91b4a3e1c80c853500a1003e017804900f20004006801d247a050c0a0811500b20f841f18953009e368c80180ff0cda3ef41cf9191118e4ef400780450d8e2ba202cc001001a2a42027c2df1f7900760178049003a000400687d5095500760248001001a12ac54880c507c200740a58f851c0a07541498f56809301ec0148001064a17a4340804f07c20f8c7c28bff1b4603fc08e826b03aa3d5c7de81a300ea0ae44628e04805f00a4000800d005e486c02483250d020f841f1901b1b4619b410e8e7a809300bc9b184e900f2072c90d802900f601242e5904b0376016402d834d00ca1fac00184571271019627984e900f601e400685a10ac2029c05e829c80b70ce4375834e80b34d8c03c81cb067213d4006866d02820af400d906d002a2e42024c0790396486c000800d060622e480d84491cf60af47de402f801a00bc909854d009e012416e81430ce60bb439e87eb05e22d6473e404980921dfc176864d26921cf407f8003114e08b2024c00d02860122027c029064a1a0416e83e11f7900be03d800100220cfc78d836702d609c401783250bd20f841f181a31eae368c07f811d1a4a1afc49b402f80220004006802f00871fac255402f8022007419f8f1b06ce071c0088029000200348e6868722fe09d42c288c6803b000400680e68003003407180010ada267400e804f00ca00bc03c807b00fe3bcc0218ed907c20f4c02d832500b23ab402b8e2324260af448f814102260cfc0d14043805e0194021407f805e00a4032801d000214542f1807f01fe1d5c352407f8052178c3b0407180ae4912017c065009e00bc071810918fa31e444a8c7507a6016c02c8c6f18b6459c6384065809e00bc000916d00e231e2027c0010aa60194035804f00e300a42ef8057215901ae08580710751013e032801d00f601ac05a8cef009e01fc04081e31d2a034411781dd1d5102062ed802f001a038c1f083d3064a25e402c8a3f165211040ba407f80d6013c03d801d19de078c74e80d1045e0774758406b80020204083404f80ca154c1d284550bb600bc00680b501fe026c03583e1064a28fc027897880d73b440618cf880cb01ac0324043872a010a035c6fb0fad01968dc8065072a0d8a032d1b906c6010e00e91b90476132c00287a7000200a41cc80ff11b2158433e84df277a1e6200ec00100ca00a403f85e30a2a466400283a3113e01e4975839b074201ac021800d011e48f4336814302823ae44798107003a09c427082cb05d60ce48b4895d0ebe11046e7408f80020194014807f0bc60e6c28a9199074601ac021895505c101fe0328043001a038c03f809f072a023c3368eb91c3601641e9409f8002019403581610086038c04780ff0f0d026e6788ed901863b22047c0010086041c270891e80ff019402180011d8201ae0358028808700042b6899d008601fc340834b00ca01ec02b87ff26c643f4a0a874b249101fe0178029190501ae2ef85c280cf0f8471384431dd1011e00681091b62042a021c02f00020034021845508d20b7416f8065008e019c2708107016a01fc02788b511520924113406780ca011c1d184690002003487e88a126c613d427484f327e600542d3888f0a6201aa032c02f00020034084810b0106138444892e0808f001c00080290746505433e90fd00ae4d8a021c00109ba019403d8047000e19f495080570ffe010a023c04700cb00bc0008109021621b427092e0808f011c437405789ea00542b0404780f2015c26b889f09ba000400685e30bbe0b7c032804709ea13cc00a940d063e00d421686fd06b20a4c4754047913e4d8c5c390fd0b6e011c4754065800213742f1807b00ca4d8c5c390fd08a250545668205244d019627a84e927e600545f58ab11a9d015e26e8001001a11e425184a50ea21e942f1870f15624fcc6a74043a6c643f2017c067005e01cc0848001001a225402b80cf0f8e010c19285e3127e14c4032404380ce01cc0848057019e010c01788951c82023c03380730212000402b80cf0f8e026c234802f001a14c4091408f801a038c047409b8002019c039810900ae033c3e38043005e2254720800d01c61d8c047c12b07a6387a02bc06700e6042444a80010a2a010c017810b02c6023c02b92bd07a21a9202bc109001a042c04180e10136042c25b85150f2e157c02b853d0119026e19f851504720bf42e2408f80e60424006810b0106038419f80010086019c01780e30b920c942f185dd20fa138426e84b700ca027c01e80b10776244c30b408d8b3e0b9c2d04067808600bc039810b0212020c000800d011a0eb41d785f900d22e4c01280e102061eac84f806705ae0ca2046c043005e01cc08581090106)))) (q (q (ReplayFast.packedGroup 6 0x5c3de93190615005e000868106ae037466f87331c2d004e00080110d020d5c00780dd094e21fc57886f5036a0ce41048b2305b618e431382970aae182c3cc80b70d5e337c1cf88a100a620fc42288511c8e07644004011800210cc000885f10fe0042007c4dd0cfa1a04007801180021f0c9f8400f800213743408432801b0004015400980020b7431c814310ae01dc3784007800222d442e8a2910a5000e02089be8003000c006800700120004239868112be28d40148841008e02241ce805f28a100060068001001e03b40038011031600cc33e803880230034000800f044e03b2007c00d0002001c19285c9000616ac0718469006e0c0c22f81350c560cdc11f844b0f062732004c007000616ac000800d0216041c01480b50d0200242348037009e0c0a004c007021600a43408050800f000c003810b0012170c83c807d0459001e0038009800641e400a8001001a231a003c0030b8641e419d801105da001c07f921503e601f45c84007800641dc2e1867305da42040089079020600340a180150061000e006800f0212042c041800301c201a4003806b0bd216bc00781090216020c006800301c201a400383ad08d20f74555842d000204940044007801e0424006800307ba042c0418aab085a00040038763001211a40924007800e000c2d74007801e042c006800701121a0431183250212020c00180e100d222440864009841a054430f4007801e04240858083001a000c07080690012001ca2886d30085001e192800f0212042c041800d000603840348aab0002001c01784690606005c1f0801c8013003c085800d0002002405388c68013000400688c7001e04240858083001a000c070806907ba2aac21680010da60c0c09288b9014a0832001c025067e007c004800f0212033c006814104e20944022810b0f6a00d4000800306022a4484e803e8007009419f8009007a003c08480cf001a05040b58271037a000c00f83970a2a202400983252609002600f8025006a003c08480cf000200844078009064a0f847268151195900fe5de8012801300040068008807b007c007803e803f00d416f805709ba007c01a800f0212033c085808300b200f402d85bb07261eac0248b6480b7003c08480cf00ae4af202cc059075e310c3ff40598f562e4a02bc01f004a00d40078109019e11a4010804500ae0b7c000800d0012155c2f18627005d015e00780350002003402b80098012231a02bc4690bd6014633e802e809300340218008808b00d4007806b0079008619f838f213e179c17e881a803f0004006800f0216009415e8035003e2a44181846901da0084097804309b212aa021c4e5005d007e01a800f0216009415e801f007a2034006800105824ef402185570ab20a6416f8bbd28220bfc6454043806a003400084ab0606117c2ea86de807b000400685e9008500960128035001a01144568001001a009401a803d15220c0c25c845f028612ac2a981370c621dcc23480ed088e4a3a022c001001a12ac000818b11f604cc0078109016a0034181814308be3a6c3b9846901d900fe04b86c0804b00f401a800f0212033c5d882dd0ab2042c404803f03722c7c003802508d200ba012c1090216020c01f80250002003454b80970536047c4a78314807b00d40078109019e00f42f485ed0cfa04240858083000200340228469075e00dc00f83030f5604d422240458ada2674035810b0f2e0424000800d097e253c26884d302860c0c8da84f527e61af449e84950046105c0888dc0807b00340a18001006a0c0c2558943018900d60078001001a040c00882ed028618e43cc803502ae4d240934035801e042c000800d028618e43cc8157024e0a5c01e944317f6301400a4031899a2fec0be400f801e0e841d1880d006a003404480310052172c99588ed00f63d041cd84cd008a14fc0608049020e08b433685af06d234ac7af8fe303a23a02024c035001e003404480310052172c995800107420e8c40688ed099a011429f80c10736150c03d80ff070208ec1b4836f0b5e0f8c6f08e80808b003c1d183a1006200d40068089101a00a42e5932b11da133403d8f410092041c11694650b5e0112024c00f07460e840188035001a022440680290b964cac47684cd00f63d0407f80b1010a47742d79363008b3e2c0ea8f5e806b00c400780710062003c1d1880d0742000400688ed118d00c600783a30aa600a4000800d0d0200dc19b89cd0605003e03c8029001a003c1cc803103821a0401b8079213e46e41cc8001001a0c0c0c5845f044e0ba4487869d1f7201d43c24031801e01e41c780570062000400680428063003c03c838f09e613a484f8399101a0e540148001001a172c04687eb11da248404380ff045a00c420285af0cda054c3228e86801f011401a904b0c7200340a183190d5e003c03d807900920cec78d83670fea05ac2ed82f116b207743a28b2f215e391a024c5af1706176c17881dd1c8900d602280290b961abc007804900a20bb42d780350b520a842ed88671c1d00d6022805105da0c6c03d8079001a11a43128061113e00d43a3842d0df9014602480450052172c357800f001a35ac02880590206018433685a5099a25aa02cc5a90542176c43381e31bc90146031800e80930114357800d2706049c0818061085a021a022c001001a) (q (ReplayFast.packedGroup 6 0x4600080051092131400884d1005a04d442a85ad0c56208478240119362002600080051092131442a85ad0c56117c20d4005898a002409a801109a2004c00b800507ee01b200bc001098a44341fb801701ba04ac48e8d5e802f003c1fb9241098a09544a44013898a25e43158005221a06b48cc8f050ba23be2008c009026a13143158005221a06b4008897908be46640ce40118c5600148868009025e117c774806707ce3b5c2658d58801b13140064009800213140088055186213140044011802216c2007c00100262bb400789b08027000c00984c50fc1004e00084c510650046268802c801f00042628432801b18ac003c5bd000218e40a1800701f603d40778c6919ca4cc46a540078c72050c00180011092176c2ea85d91cfa3a1c82680c08007003c001868106760034466800706361f4c3fe81ed0fa251b404580a1046e202c0d7809504e60a54141809d0c72009a003c0030d02001c2bb800e800f000c3408723009a00040038003001a1bd4340849c801b0004009800d00061a0400380170e46049c53080110b52239a00bc00f00061a042bb40138002003c001833b0d0202bc51c81ed0fa2069c2b886372642448411b4011801e4da4001400d80061a046168001001a000c340931b15650036001800f0d020cec44c81a706ae4a6c26e870918520af400f400781b2000e008800d05be0b74007833f000e000c26d848100260082008c00d05be0b74135800f067e121c244870d0041003600b8073001e000c003800d02d20d0c0088013033e2e6c58c86aa802f001c65d800f0006001c00681690686004400985ef282a3f0c0f18f3080272d5c5c282d1017100460008007001a13142ae8803032a333a006c001000e10cc763400980024de43c440078002004c0038009086619f4001800f001a004401183ad075211a400b81c5038e006469b81ad2126006c217870b22a9006e079870b054500660008011001e005c0e2801300060024003802307520cfc219814101a2455200bc01300060024003801100460eb4234800d04d6003c19f867d22820b2c15380b3035a424ca04400d8002004c00380090866000c00683ad075e008c8d0937d14fd00360008013000e0024219867d08d20032009c001000e00242198003263600440118700802300040048aed0866144a003c001001210cc192800f00264c6c00380170475001e0008325001210cc008801326f21e2400c8aed0cfa16ac2ef86fb0f1a001c00d83e3242d006e0008433026a387a009c00100260024008800f05ba0cfc16f84330006006c0f6859513362db200dc0010026002457682dd0866000c426836503ce04d415e8e228027000400c800915da0b7c16e84330cfa003c52f8a5d0e42004c094825308aa11a40f740198002004400782dd067e0b7c0048433009a07b42ca8b6d104a0a24a224017a372005a009c00100220024576801509ea0b7c16e826b001e0cfc2198003101a2f5c3d680130dca057c6b683ac80270004004800305ba10cc15f90fc8023008400082df05ba003c39d80130e42002c00d80988013000433e800f098a1b2c38d88a30c4a04bc0048193003204a4576845f00210066000800f01a60d0c0b481ed0026238c5ab831f01762eb430e94408027003c16e81e905bd00260c980010cfa002457684c5117e1154007871b025e18940948011802607ba004c001098a189400786cb0b2a04b45238e3b05be065401540038006225400788a30002000c1cd8393072e003c21984dd101a17842f188ed047630c441f806f0ade1a3c85180ae800700041928003086600441d1839d0012005c2ee85e100310026000800300220e8c0048469086615642ab83eb001e4f548818055024a227407987210372451c02e85e30ec90046000800308660c9400784dd0bc2004400b93d5220602ac3ed833f0039005e18786951abd0046000800309ba178c2f0800f00221e3c3a14011800213742f185e1064a003c98d93d5074e1aec280802e80070c9400b85e10bc6000c16f800f02d215642ab83eb05ba1c8400880c7004a00a4017c12908b60f840178d2b03fa3412017c1ff03f63d7a014c00114e24b941d340118002000c16e84c5001e0e8c576871b00220b04296400380060e8c0c980108007000400b85e3001e009406a874d000600bc9e88028805f009400780d50e9a000c01780170bc605a41d387f1005308540144003800229c49d98003074d00be00b85e1001e0d0c262907d018e22fc014c0010bc602bc132401780022bb4262855d001e1c6c0978193002d0096451800e80470004007833f2372008c02a945f04820942011d1b9001e0cfc44d91410a9617ea00ec001003900860008742801300040048aec803b0b74379400f8002003c262801d034e2334474868106ae0cf405792dd086e137436d86a7003e30a419a8836803f0e8c6b5861a803b209c00e8001107900760008b2c802300045768469002204bc00bc83d002700043a4884280230004262818306820b7422680f701d5003e00080dd0022004c00784a715e20ce4226860b19bd003e0008011001e004c06e80010d0211a400b8c3119be0e8c879867f2631005e000844d0e462f8a009c00100260044340800f08d21a9c00b8723028600b40a58022802f00040088681001e0d5c234812705b60a842d48339274a) (ReplayFast.packedGroup 4 0xc5744005800a2d0a018c001263900be00086a6805b00043ee402b80061df2014cc29001d009e00093d0804b00049e94023800a4b72010c0df001d007e0c4800e803b0ff4007401b8006169200cc0031271005e00188f68027000c45d401184c2003e0018001167e000c000838300060004424800f0022211400984691116218c4298351025e13644444013800a22fa008c005117e00140008469108a117c31584bb11a6004416a887d0c961c9481d8675000600042ea884880230014469800108d2412c471400f800220ec00280030002212445f8455108a07249e78b06801b0014312400980061f82003c00712460ff44a04007800e246c1fe8932800f000433086a6800b00040038011001a000c4248013000a003c262804b002e1c8c004846914c2049c7094017800213140018011109200140258007002613442c581ad0002131400280070006212402580130b16117c8cc80ca802300040028003098a0042009c00120f200541f7401188e20fdc86d400780020014262851110890016000800f000a1a9c18e800706722c9c1aa4007898a1e64003400580060012004c62b08be108a002c011025e001400b8013130a0022009c4d10025005e0008005109213142d689b110a9004e00084c500aa35940978f05130a517c42a83e31dc5))) (q (ReplayFast.packedGroup 3 0xdc01d8a71000209e444c81690d0600942488ab5001500060048899110e23a40b48001006e29c41bc84110d06009401a8491156a00cc00a400b801a002447485a9110e1cac150804080030034004888708de23a401b80010036002c2d4802b00720a84696400b8012221c44c802d006e0cf40118027089e2622000c00b0012221c00b8bc50001005e0048017003a010a007c62b00790026003803f0011001e00f8007001e008400c400f803e26c2003c0110191000e0018007001d010e0b2800e808320c400740098012003a01fc193001d0006000845c807b0d4c00740398002024a01bc0011c7100d600091c28067) (q (ReplayFast.packedGroup 2 0xe3c1d440058016002400388e90672008c44c813b110e05a418d834f057a0ad4008809106122ad40188004802316a400480010985000e2d4800300020a84246400ba0960022003c0070015000e003800300170044009400380121ebc01480018022001c0098009000223a4005800d0005002e0048887006a) (ReplayFast.packedGroup 1 0x8009000e18e4474800f005d00060068009000e23a40058003000a002400388e9001616a419c80231132000415e84c300024df40db902909d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35413 : (runProg 6 (evenMask 217) (s35413,get4 s35413 0) p35413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4538,(R Z7796 u64 64),(R u1 Z3 1)⟩,⟨Z1114,(R Z5680 u103 103),Z1114,Z1114⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6660,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2946,Z7274,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),Z4836,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u28 28),Z6016,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6791 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z7388,Z3306,Z3306⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5131 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1495 93),Z6212,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z6948 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,(R Z7483 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R Z772 u80 80),(R Z5299 u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1763,Z6412,Z1763,Z1763⟩,⟨Z2763,Z7103,Z2763,Z2763⟩,⟨(R (R Z4155 u14 14) u78 78),Z7614,(R (R Z4155 u14 14) u78 78),(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4656,(R Z7841 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),Z5736,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2156,Z6704,Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R Z7300 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z283,Z4887,Z283,Z283⟩,⟨Z1356,(R Z6058 u28 28),Z1356,Z1356⟩,⟨(R u45 Z2337 45),Z6813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3390,(R Z7409 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z505,(R (R Z5161 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1533 93),Z6270,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z7017,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3830,(R Z7512 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5477,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1860 100),(R Z6496 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2782,Z7158,Z2782,Z2782⟩,⟨(R (R Z4176 u14 14) u78 78),(R (R Z7696 u28 28) u64 64),(R (R Z4176 u14 14) u78 78),(R (R Z4176 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R (R Z5826 u103 103) u107 107),Z1200,Z1200⟩,⟨Z2197,(R Z6747 u64 64),Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7323,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z322,(R (R Z5089 u14 14) u78 78),Z322,Z322⟩,⟨Z1396,Z6106,Z1396,Z1396⟩,⟨(R u45 Z2397 45),Z6851,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3591,(R (R Z7440 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z5188 u14 14) u78 78),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1591 93),(R Z6324 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),Z7059,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3882,Z7535,Z3882,Z3882⟩⟩,⟨⟨(R u20 Z941 20),(R Z5536 u107 107),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u40 Z1937 40),Z6548,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2836 u103 103),Z7185,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4326,(R Z7721 u28 28),Z4326,Z4326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5974,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u60 Z2254 60),Z6772,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3183 u61 61),Z7360,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5109 u14 14) u78 78) u107 107),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1468 29),Z6150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z6900 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3689,(R Z7459 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z5251,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7079 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R Z4122 u14 14) u78 78),Z7559,(R (R Z4122 u14 14) u78 78),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z5573 u107 107),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u40 Z1983 40),Z6588,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2871,Z7206,Z2871,Z2871⟩,⟨Z4402,(R Z7758 u64 64),Z4402,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4600 u107 107),Z7825,(R u65 Z19 65)⟩,⟨Z1138,Z5689,Z1138,Z1138⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z6672 u64 64),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u60 Z2959 60),Z7284,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4851 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R Z6026 u64 64),Z1342,Z1342⟩,⟨(R u109 Z2321 109),Z6797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7394 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5136 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z6220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),(R Z6982 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3763,(R (R Z7487 u64 64) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u12 Z782 12),Z5434,(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R Z1788 u36 36),Z6424,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2770,(R Z7123 u28 28),Z2770,Z2770⟩,⟨(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7622 u64 64),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4680 u107 107),Z7846,(R u1 Z36 1)⟩,⟨Z1186,(R Z5792 u103 103),Z1186,Z1186⟩,⟨Z2166,(R Z6716 u80 80),Z2166,Z2166⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7305 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z292,(R (R Z5059 u14 14) u78 78),Z292,Z292⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨(R u109 Z2360 109),(R Z6817 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7414 u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),Z6282,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,(R Z7026 u64 64),Z2574,Z2574⟩,⟨Z3860,(R Z7517 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6510 u28 28),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2786,Z7164,Z2786,Z2786⟩,⟨Z4194,(R Z7701 u28 28),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4764 u14 14) u78 78),Z88,Z88⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5848,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2209,Z6751,Z2209,Z2209⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7331 u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z328,(R (R (R Z5094 u14 14) u78 78) u103 103),Z328,Z328⟩,⟨Z1407,Z6114,Z1407,Z1407⟩,⟨Z2435,Z6867,Z2435,Z2435⟩,⟨Z3619,(R Z7444 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z564 u107 107),Z5218,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6336 u80 80),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z7064,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3886,Z7546,Z3886,Z3886⟩⟩,⟨⟨Z981,Z5552,Z981,Z981⟩,⟨Z1957,Z6556,Z1957,Z1957⟩,⟨Z2840,(R Z7189 u80 80),Z2840,Z2840⟩,⟨(R Z4340 u103 103),(R Z7728 u28 28),(R Z4340 u103 103),(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,(R Z5986 u28 28),Z1278,Z1278⟩,⟨(R u100 Z2279 100),Z6777,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3199,Z7366,Z3199,Z3199⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z5115 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6164,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),(R Z6932 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3707,(R Z7470 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5260 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6382,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7084 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R (R Z4132 u14 14) u78 78),(R Z7579 u28 28),(R (R Z4132 u14 14) u78 78),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨Z1042,Z5606,Z1042,Z1042⟩,⟨Z1996,(R Z6600 u64 64),Z1996,Z1996⟩,⟨(R (R Z2889 u88 88) u104 104),Z7217,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z4442,(R Z7762 u64 64),Z4442,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4624 u103 103),Z7833,(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),Z5700,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),Z6680,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z7288,Z2979,Z2979⟩⟩,⟨⟨Z247,(R Z4868 u103 103),Z247,Z247⟩,⟨Z1346,Z6034,Z1346,Z1346⟩,⟨(R u109 Z2325 109),Z6802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R Z7400 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5142 u14 14) u78 78) u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z6238,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R Z6990 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3771,Z7492,Z3771,Z3771⟩⟩,⟨⟨Z786,(R Z5448 u107 107),Z786,Z786⟩,⟨(R u100 Z1846 100),Z6432,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2774,(R Z7136 u64 64),Z2774,Z2774⟩,⟨(R (R (R Z4166 u14 14) u78 78) u107 107),Z7628,(R (R (R Z4166 u14 14) u78 78) u107 107),(R (R (R Z4166 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R Z5802 u107 107),Z1192,Z1192⟩,⟨Z2178,(R Z6733 u80 80),Z2178,Z2178⟩,⟨(R u60 Z3009 60),Z7310,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5064 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1385 u28 28),Z6080,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2383 45),(R Z6833 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R Z7419 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5173 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6292 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2586 49),(R Z7030 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3868,(R (R Z7521 u28 28) u64 64),Z3868,Z3868⟩⟩,⟨⟨Z926,Z5501,Z926,Z926⟩,⟨Z1871,(R Z6518 u28 28),Z1871,Z1871⟩,⟨Z2797,(R Z7169 u64 64),Z2797,Z2797⟩,⟨Z4220,(R Z7712 u28 28),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4772,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1211 24),Z5954,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2213,Z6759,Z2213,Z2213⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7347 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z334,(R (R Z5098 u14 14) u78 78),Z334,Z334⟩,⟨Z1411,(R Z6126 u28 28),Z1411,Z1411⟩,⟨Z2467,Z6874,Z2467,Z2467⟩,⟨Z3635,(R Z7449 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z570 12),Z5230,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1654 u88 88),(R Z6344 u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,(R Z7069 u80 80),Z2626,Z2626⟩,⟨Z3984,Z7550,Z3984,Z3984⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5560 u103 103) u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1969,Z6564,Z1969,Z1969⟩,⟨(R u40 Z2846 40),(R Z7196 u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩,⟨Z4362,(R (R Z7732 u28 28) u64 64),Z4362,Z4362⟩⟩⟩,⟨⟨⟨Z139,(R Z4818 u103 103),Z139,Z139⟩,⟨(R u93 Z1292 93),Z5994,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2301 45),(R (R Z6782 u28 28) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3208,Z7378,Z3208,Z3208⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5120 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1487 93),Z6178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R Z6937 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3718,(R Z7474 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z729,Z5266,Z729,Z729⟩,⟨(R Z1735 u36 36),Z6392,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2743,Z7089,Z2743,Z2743⟩,⟨(R (R Z4138 u14 14) u78 78),(R Z7586 u28 28),(R (R Z4138 u14 14) u78 78),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5632 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2034 40),Z6636,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2895 49),(R Z7242 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4454,Z7778,Z4454,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4636 u103 103),Z7837,(R u65 Z27 65)⟩,⟨Z1146,(R Z5728 u103 103),Z1146,Z1146⟩,⟨Z2136,Z6692,Z2136,Z2136⟩,⟨Z2991,(R Z7293 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4877 u103 103) u107 107),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1352,Z6046,Z1352,Z1352⟩,⟨(R u45 Z2330 45),(R Z6807 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R Z7405 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R (R Z5157 u14 14) u78 78) u103 103),Z459,Z459⟩,⟨(R u93 Z1527 93),Z6254,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),Z6999,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3818,Z7497,Z3818,Z3818⟩⟩,⟨⟨(R u12 Z796 12),(R Z5473 u103 103),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u100 Z1853 100),Z6444,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2778,Z7152,Z2778,Z2778⟩,⟨(R (R Z4171 u14 14) u78 78),(R Z7690 u28 28),(R (R Z4171 u14 14) u78 78),(R (R Z4171 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4755 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R (R Z5817 u103 103) u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,Z6741,Z2185,Z2185⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7315,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z309,(R (R Z5068 u14 14) u78 78),Z309,Z309⟩,⟨Z1392,Z6088,Z1392,Z1392⟩,⟨(R u45 Z2393 45),(R Z6837 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3559,(R (R Z7435 u28 28) u80 80),Z3559,Z3559⟩⟩,⟨⟨Z531,(R (R (R Z5179 u14 14) u78 78) u107 107),Z531,Z531⟩,⟨(R u93 Z1580 93),(R (R Z6306 u28 28) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R Z7052 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3876,(R Z7530 u64 64),Z3876,Z3876⟩⟩,⟨⟨(R Z932 u84 84),(R Z5526 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1920 u103 103),Z6534,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,Z7179,Z2817,Z2817⟩,⟨Z4240,(R Z7716 u28 28),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4779,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1216 24),Z5962,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u12 Z2246 12),(R Z6763 u64 64),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7351 u28 28),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5104 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6134,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2484 u80 80),Z6879,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3645,(R Z7455 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z578 12),Z5245,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6352,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u100 Z2666 100),(R Z7075 u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨(R Z4020 u103 103),Z7554,(R Z4020 u103 103),(R Z4020 u103 103)⟩⟩,⟨⟨(R u20 Z993 20),(R Z5566 u107 107),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1974 u104 104),Z6580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 (R u24 Z2856 24) 40),(R Z7200 u80 80),(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩,⟨Z4378,Z7749,Z4378,Z4378⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4824,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1307,Z6008,Z1307,Z1307⟩,⟨(R u109 Z2313 109),(R Z6787 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7383,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z5125 u14 14) u78 78),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u93 Z1491 93),Z6194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z6942 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,(R (R Z7478 u64 64) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z750,(R Z5288 u103 103),Z750,Z750⟩,⟨(R u100 Z1751 100),(R Z6400 u64 64),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2754,Z7093,Z2754,Z2754⟩,⟨(R (R Z4146 u14 14) u78 78),Z7603,(R (R Z4146 u14 14) u78 78),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨Z1095,(R Z5657 u107 107),Z1095,Z1095⟩,⟨(R u40 Z2044 40),(R Z6652 u64 64),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2933 113),Z7254,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4524 u103 103),(R Z7786 u64 64),(R Z4524 u103 103),(R Z4524 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4590 u103 103),Z7819,(R u1 Z4 1)⟩,⟨Z1127,(R (R Z5681 u103 103) u107 107),Z1127,Z1127⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6664,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2952,Z7278,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z221 65),Z4838,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,Z6020,Z1335,Z1335⟩,⟨(R u109 Z2318 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,Z7390,Z3310,Z3310⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z5132 u14 14) u78 78) u107 107),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1496 93),Z6214,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z6950,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,(R Z7484 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R Z773 u80 80),Z5420,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,⟨Z2764,(R Z7106 u64 64),Z2764,Z2764⟩,⟨(R (R Z4156 u14 14) u78 78),Z7618,(R (R Z4156 u14 14) u78 78),(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4666,(R Z7842 u64 64),(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),(R Z5738 u107 107),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2157,(R Z6708 u64 64),Z2157,Z2157⟩,⟨(R Z2996 u124 124),(R Z7301 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z285,Z4896,Z285,Z285⟩,⟨Z1357,(R Z6060 u28 28),Z1357,Z1357⟩,⟨(R u109 Z2356 109),Z6814,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R (R Z7410 u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5163 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),Z6274,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z7022,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3854,(R Z7513 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1864 100),(R Z6498 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2783,Z7159,Z2783,Z2783⟩,⟨(R (R Z4182 u14 14) u78 78),(R Z7698 u28 28),(R (R Z4182 u14 14) u78 78),(R (R Z4182 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4761 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5828 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2198,Z6748,Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z7325,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z323,(R (R Z5090 u14 14) u78 78),Z323,Z323⟩,⟨Z1400,Z6108,Z1400,Z1400⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6863,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3613,(R (R Z7441 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z5208,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1593 93),(R Z6326 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z7061,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3883,Z7536,Z3883,Z3883⟩⟩,⟨⟨Z962,Z5537,Z962,Z962⟩,⟨(R u40 Z1940 40),Z6550,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7186,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z4334,(R (R Z7722 u28 28) u64 64),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4804,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1221 24),Z5976,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u12 Z2255 12),Z6774,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3195,(R Z7361 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z353,(R (R Z5110 u14 14) u78 78),Z353,Z353⟩,⟨(R u29 Z1469 29),Z6154,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R Z6916 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3690,(R (R Z7460 u64 64) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z5253,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6374,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7080 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z4123 u14 14) u78 78),Z7562,(R (R Z4123 u14 14) u78 78),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5577,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u40 Z1984 40),Z6592,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2877,Z7210,Z2877,Z2877⟩,⟨Z4406,Z7759,Z4406,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4608,Z7828,(R u65 Z20 65)⟩,⟨Z1139,(R Z5693 u107 107),Z1139,Z1139⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6674,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u60 Z2962 60),Z7285,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z6028 u64 64),Z1343,Z1343⟩,⟨(R u109 Z2322 109),Z6799,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7395,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5139 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1500,Z6224,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z6985 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3764,(R (R Z7488 u64 64) u80 80),Z3764,Z3764⟩⟩,⟨⟨(R u12 Z783 12),Z5438,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R Z1789 u36 36),Z6426,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2771,(R Z7124 u28 28),Z2771,Z2771⟩,⟨(R (R Z4162 u14 14) u78 78),Z7623,(R (R Z4162 u14 14) u78 78),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4688 u107 107),(R Z7847 u64 64),(R u1 Z37 1)⟩,⟨Z1187,(R Z5796 u107 107),Z1187,Z1187⟩,⟨Z2175,(R Z6720 u28 28),Z2175,Z2175⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7306 u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z5060 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1380,Z6074,Z1380,Z1380⟩,⟨(R u109 Z2361 109),(R Z6829 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,(R Z7416 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1556 29),Z6284,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z7027,Z2575,Z2575⟩,⟨Z3861,(R Z7518 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z883,Z5490,Z883,Z883⟩,⟨(R u100 Z1868 100),(R Z6512 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2787,Z7165,Z2787,Z2787⟩,⟨Z4198,(R Z7702 u28 28),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4766 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z5858 u107 107),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2210,(R Z6753 u28 28),Z2210,Z2210⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7343 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z329,(R (R Z5095 u14 14) u78 78),Z329,Z329⟩,⟨Z1408,Z6116,Z1408,Z1408⟩,⟨(R u40 Z2450 40),Z6869,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3620,(R Z7446 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z566 12),Z5224,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1639,(R Z6338 u80 80),Z1639,Z1639⟩,⟨(R u113 Z2615 113),Z7066,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3978 u14 14) u78 78),Z7547,(R (R Z3978 u14 14) u78 78),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨(R Z983 u84 84),(R Z5553 u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1960,Z6558,Z1960,Z1960⟩,⟨Z2841,(R (R Z7191 u28 28) u80 80),Z2841,Z2841⟩,⟨(R Z4348 u107 107),(R (R Z7729 u28 28) u64 64),(R Z4348 u107 107),(R Z4348 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5988 u28 28),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z6778 u64 64),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3204,Z7368,Z3204,Z3204⟩⟩,⟨⟨(R u24 Z361 24),(R (R Z5116 u14 14) u78 78),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 Z1484 93),(R Z6168 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R Z6933 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3708,(R Z7471 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5261,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z6384,Z1712,Z1712⟩,⟨Z2731,Z7085,Z2731,Z2731⟩,⟨(R (R Z4134 u14 14) u78 78),(R Z7582 u28 28),(R (R Z4134 u14 14) u78 78),(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨(R u29 Z1044 29),Z5621,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2003,Z6630,Z2003,Z2003⟩,⟨(R (R Z2890 u88 88) u104 104),Z7223,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z4444,(R Z7767 u64 64),Z4444,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4628 u103 103) u107 107),Z7834,(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R Z5725 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),Z6682,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7289 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z263,Z4869,Z263,Z263⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨(R u109 Z2326 109),Z6803,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R Z7401 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5143 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z6242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R Z6991 u28 28) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3811,Z7494,Z3811,Z3811⟩⟩,⟨⟨Z787,Z5457,Z787,Z787⟩,⟨(R u100 Z1847 100),Z6434,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2775,Z7138,Z2775,Z2775⟩,⟨(R (R (R Z4167 u14 14) u78 78) u107 107),(R Z7629 u64 64),(R (R (R Z4167 u14 14) u78 78) u107 107),(R (R (R Z4167 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4751 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R Z5803 u107 107),Z1193,Z1193⟩,⟨Z2182,Z6734,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z7311,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1388,Z6082,Z1388,Z1388⟩,⟨(R u45 Z2384 45),(R Z6834 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R Z7421 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5174 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1567 29),(R Z6294 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z7033 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3873,Z7522,Z3873,Z3873⟩⟩,⟨⟨Z927,Z5514,Z927,Z927⟩,⟨(R u45 Z1873 45),(R Z6520 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2801 63),(R Z7172 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨(R Z4224 u103 103),(R Z7713 u28 28),(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5956,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2214,Z6760,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7348 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z340,(R (R Z5100 u14 14) u78 78),Z340,Z340⟩,⟨Z1412,(R Z6128 u28 28),Z1412,Z1412⟩,⟨Z2473,Z6875,Z2473,Z2473⟩,⟨Z3639,(R Z7451 u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u12 Z572 12),Z5231,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1655 u80 80),(R (R Z6346 u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R (R Z7071 u28 28) u80 80),Z2628,Z2628⟩,⟨Z3998,(R Z7551 u64 64),Z3998,Z3998⟩⟩,⟨⟨Z988,(R Z5561 u103 103),Z988,Z988⟩,⟨(R Z1971 u104 104),(R Z6568 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u24 Z2847 24),(R Z7197 u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩,⟨Z4364,Z7734,Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z141,Z4819,Z141,Z141⟩,⟨(R u93 Z1293 93),Z5996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),(R Z6783 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,Z7379,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z367 24),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u93 Z1488 93),Z6182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z6939 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,(R Z7475 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z746,(R Z5279 u107 107),Z746,Z746⟩,⟨(R Z1736 u36 36),Z6394,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2748,Z7090,Z2748,Z2748⟩,⟨(R (R Z4140 u14 14) u78 78),(R (R Z7587 u28 28) u64 64),(R (R Z4140 u14 14) u78 78),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨(R u93 Z1082 93),Z5636,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2038 40),Z6640,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2921 113),(R Z7243 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4462,Z7782,Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4642 u103 103),Z7838,(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),(R Z5732 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2150,Z6693,Z2150,Z2150⟩,⟨Z2992,(R (R Z7296 u28 28) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z273 u14 14),(R Z4878 u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,(R Z7406 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z5158 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1528 93),Z6258,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R Z7000 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3821,Z7498,Z3821,Z3821⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5474,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1854 100),(R Z6446 u64 64),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2779,Z7153,Z2779,Z2779⟩,⟨(R (R Z4172 u14 14) u78 78),(R Z7691 u28 28),(R (R Z4172 u14 14) u78 78),(R (R Z4172 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4756 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5819 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2186,Z6742,Z2186,Z2186⟩,⟨(R (R Z3049 u107 107) u124 124),Z7316,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z310,(R (R Z5069 u14 14) u78 78),Z310,Z310⟩,⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6838 u28 28) u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3564,(R (R Z7437 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z550,(R (R (R Z5181 u14 14) u78 78) u107 107),Z550,Z550⟩,⟨(R u93 Z1581 93),(R Z6310 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),Z7054,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3878,Z7532,Z3878,Z3878⟩⟩,⟨⟨(R Z933 u84 84),Z5527,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨Z2820,Z7181,Z2820,Z2820⟩,⟨Z4248,(R Z7718 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4780,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1217 24),Z5966,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u60 Z2248 60),(R Z6764 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7352 u28 28) u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5106 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6136,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6880 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3649,(R Z7456 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z580 12),Z5247,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6358 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7076 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨(R Z4028 u107 107),Z7555,(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5567,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1975,Z6582,Z1975,Z1975⟩,⟨(R u40 (R u24 Z2859 24) 40),(R (R Z7201 u64 64) u80 80),(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩,⟨Z4388,Z7752,Z4388,Z4388⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4830 u103 103),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1317,Z6010,Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R Z6788 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7384,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R (R Z5127 u14 14) u78 78),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u93 Z1492 93),Z6198,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6943 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,(R Z7479 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z767,(R Z5290 u103 103),Z767,Z767⟩,⟨(R u100 Z1752 100),(R Z6406 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2755,(R Z7094 u64 64),Z2755,Z2755⟩,⟨(R (R Z4147 u14 14) u78 78),(R Z7604 u64 64),(R (R Z4147 u14 14) u78 78),(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨(R u24 Z1107 24),Z5658,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z2045 40),Z6654,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2934 113),(R Z7256 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4530 u107 107),Z7788,(R Z4530 u107 107),(R Z4530 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4592 u103 103),Z7821,(R u1 Z6 1)⟩,⟨Z1128,(R Z5682 u103 103),Z1128,Z1128⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6666,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u60 Z2957 60),Z7279,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4841 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,Z6022,Z1336,Z1336⟩,⟨(R u109 Z2319 109),Z6793,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7391 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5133 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1497 93),Z6216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2520 113),Z6955,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3760,(R (R Z7485 u64 64) u80 80),Z3760,Z3760⟩⟩,⟨⟨(R Z774 u80 80),Z5422,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1786 u36 36),Z6416,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,(R Z7119 u28 28),Z2768,Z2768⟩,⟨(R (R (R Z4158 u14 14) u78 78) u103 103),Z7619,(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4674 u107 107),Z7844,(R u65 Z34 65)⟩,⟨Z1167,(R Z5739 u107 107),Z1167,Z1167⟩,⟨Z2159,(R Z6712 u64 64),Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R Z7302 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z286,Z4899,Z286,Z286⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨(R u109 Z2357 109),Z6815,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R (R Z7412 u28 28) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1553,Z6278,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z7023,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3858,(R Z7515 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5482 u103 103) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z6500 u28 28),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2784,Z7160,Z2784,Z2784⟩,⟨(R (R Z4183 u14 14) u78 78),(R Z7699 u28 28),(R (R Z4183 u14 14) u78 78),(R (R Z4183 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1203 24),(R Z5838 u107 107),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2199,(R Z6749 u80 80),Z2199,Z2199⟩,⟨(R u60 Z3060 60),Z7328,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z324,(R (R Z5091 u14 14) u78 78),Z324,Z324⟩,⟨Z1403,(R Z6110 u80 80),Z1403,Z1403⟩,⟨(R u109 Z2412 109),Z6864,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3614,(R (R Z7442 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5211,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R Z6328 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2612 113),Z7062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3884,Z7537,Z3884,Z3884⟩⟩,⟨⟨Z979,Z5538,Z979,Z979⟩,⟨Z1943,Z6552,Z1943,Z1943⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7187 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z4336,(R Z7724 u28 28),Z4336,Z4336⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4805 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5978,Z1254,Z1254⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6775,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3197,Z7364,Z3197,Z3197⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z5111 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1473 29),Z6156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z6930,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3691,(R Z7468 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z5254,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6378,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R Z4124 u14 14) u78 78),(R Z7565 u64 64),(R (R Z4124 u14 14) u78 78),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨(R u20 Z1005 20),Z5593,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1985 40),Z6596,(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨(R Z2887 u104 104),Z7212,(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨Z4434,Z7760,Z4434,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R Z7829 u64 64),(R u65 Z21 65)⟩,⟨Z1140,(R Z5694 u107 107),Z1140,Z1140⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,⟨Z2965,(R Z7286 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z4854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1344,Z6030,Z1344,Z1344⟩,⟨(R u109 Z2323 109),Z6800,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R Z7397 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R Z6232 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z6987 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3765,(R Z7490 u28 28),Z3765,Z3765⟩⟩,⟨⟨(R u12 Z784 12),Z5439,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u100 Z1801 100),Z6428,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2772,(R Z7125 u28 28),Z2772,Z2772⟩,⟨(R (R Z4163 u14 14) u78 78),Z7625,(R (R Z4163 u14 14) u78 78),(R (R Z4163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4702,(R Z7851 u64 64),(R u1 Z39 1)⟩,⟨Z1190,Z5797,Z1190,Z1190⟩,⟨Z2176,(R Z6730 u64 64),Z2176,Z2176⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7307,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z5061 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1383 u28 28),Z6076,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2363 109),(R Z6830 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,(R Z7417 u80 80),Z3467,Z3467⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6286,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2576 49),Z7028,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3863,(R Z7519 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u20 Z894 20),(R Z5495 u107 107),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6514 u28 28),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u63 Z2795 63),(R Z7166 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z4210,(R Z7703 u28 28),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5864,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2211,Z6757,Z2211,Z2211⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7344 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z331,(R (R (R Z5096 u14 14) u78 78) u107 107),Z331,Z331⟩,⟨Z1409,Z6118,Z1409,Z1409⟩,⟨(R u40 Z2453 40),Z6871,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3632,(R Z7447 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u12 Z567 12),(R Z5227 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1645,(R Z6340 u80 80),Z1645,Z1645⟩,⟨(R u113 Z2616 113),(R Z7067 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R (R Z3979 u14 14) u78 78),Z7548,(R (R Z3979 u14 14) u78 78),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨(R Z984 u84 84),Z5555,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1967,Z6560,Z1967,Z1967⟩,⟨(R u40 Z2843 40),(R Z7193 u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩,⟨Z4352,(R Z7730 u28 28),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5990,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),(R Z6779 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z7369 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z5118 u14 14) u78 78),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u93 Z1485 93),Z6170,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z6935 u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3710,(R Z7472 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5263,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1733 u36 36),Z6386,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2734,Z7086,Z2734,Z2734⟩,⟨(R (R Z4135 u14 14) u78 78),(R Z7583 u28 28),(R (R Z4135 u14 14) u78 78),(R (R Z4135 u14 14) u78 78)⟩⟩,⟨⟨(R u93 Z1070 93),Z5623,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2032 40),Z6632,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7238 u28 28),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,⟨(R Z4446 u107 107),Z7776,(R Z4446 u107 107),(R Z4446 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4630 u103 103),Z7835,(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R (R Z5726 u103 103) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z6684,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z7290,Z2989,Z2989⟩⟩,⟨⟨(R Z269 u14 14),Z4872,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1348,Z6038,Z1348,Z1348⟩,⟨(R u109 Z2328 109),Z6804,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7402 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5144 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),Z6244,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6994,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3813,Z7495,Z3813,Z3813⟩⟩,⟨⟨(R u12 Z794 12),(R Z5458 u107 107),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u100 Z1848 100),Z6436,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2776,Z7143,Z2776,Z2776⟩,⟨(R (R (R Z4168 u14 14) u78 78) u107 107),(R Z7632 u64 64),(R (R (R Z4168 u14 14) u78 78) u107 107),(R (R (R Z4168 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,Z5807,Z1194,Z1194⟩,⟨Z2183,Z6735,Z2183,Z2183⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7313,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z300,(R (R Z5066 u14 14) u78 78),Z300,Z300⟩,⟨Z1389,Z6084,Z1389,Z1389⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6835 u28 28),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R (R Z7422 u64 64) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5176 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R Z7038 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3874,Z7524,Z3874,Z3874⟩⟩,⟨⟨(R Z930 u84 84),Z5516,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1905 109),(R Z6524 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2807 63),(R Z7173 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨(R Z4232 u107 107),(R Z7714 u28 28),(R Z4232 u107 107),(R Z4232 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4776 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5958,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7349 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z343,(R (R Z5102 u14 14) u78 78),Z343,Z343⟩,⟨Z1440,Z6130,Z1440,Z1440⟩,⟨(R Z2482 u104 104),Z6876,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3642,(R (R Z7452 u64 64) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z574 12),Z5233,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6348 u64 64) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7072 u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z4006,Z7552,Z4006,Z4006⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5562 u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1972 u104 104),Z6576,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 (R u24 Z2850 24) 40),(R Z7198 u80 80),(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩,⟨Z4370,Z7739,Z4370,Z4370⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4821,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u93 Z1299 93),Z6002,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2306 45),(R Z6784 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7381,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R (R Z5122 u14 14) u78 78),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u93 Z1489 93),Z6184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6940 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3722,(R Z7476 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z747,(R Z5285 u103 103),Z747,Z747⟩,⟨(R u100 Z1749 100),Z6396,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2749,Z7091,Z2749,Z2749⟩,⟨(R (R Z4142 u14 14) u78 78),Z7591,(R (R Z4142 u14 14) u78 78),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨(R u93 Z1083 93),Z5645,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2039 40),Z6644,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2927 113),(R Z7245 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4492 u107 107),Z7783,(R Z4492 u107 107),(R Z4492 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4644 u103 103),(R Z7839 u64 64),(R u65 Z29 65)⟩,⟨Z1148,Z5733,Z1148,Z1148⟩,⟨Z2151,Z6696,Z2151,Z2151⟩,⟨(R Z2993 u124 124),(R Z7297 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z276,(R Z4879 u103 103),Z276,Z276⟩,⟨Z1354,Z6050,Z1354,Z1354⟩,⟨(R u45 Z2332 45),Z6811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3384,(R Z7407 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1530 93),Z6260,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),Z7004,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3823,Z7499,Z3823,Z3823⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5475 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1858 100),(R Z6448 u64 64),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2780,Z7154,Z2780,Z2780⟩,⟨(R (R Z4174 u14 14) u78 78),(R Z7692 u28 28),(R (R Z4174 u14 14) u78 78),(R (R Z4174 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4757 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R (R Z5823 u103 103) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,Z6745,Z2187,Z2187⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7318,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z320,(R (R Z5071 u14 14) u78 78),Z320,Z320⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R u45 Z2395 45),Z6843,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,(R (R Z7438 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z555,(R (R Z5183 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1582 93),(R Z6314 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),Z7055,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3880,Z7533,Z3880,Z3880⟩⟩,⟨⟨Z934,(R Z5534 u103 103),Z934,Z934⟩,⟨(R u40 Z1925 40),Z6542,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7183,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z4318,(R Z7719 u28 28),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4782,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5970 u80 80),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u12 Z2249 12),Z6765,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7353,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6146,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6883 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3651,(R Z7457 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z583 12),Z5249,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6362,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7077 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4036,(R Z7556 u64 64),Z4036,Z4036⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5568,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1976 u104 104),Z6584,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,Z7202,Z2867,Z2867⟩,⟨(R Z4392 u103 103),Z7754,(R Z4392 u103 103),(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4831,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1327,Z6012,Z1327,Z1327⟩,⟨(R u109 Z2315 109),(R Z6789 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,Z7386,Z3304,Z3304⟩⟩,⟨⟨(R u40 (R u24 Z373 24) 40),(R (R Z5129 u14 14) u78 78),(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6944 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3737,(R Z7481 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z768,Z5294,Z768,Z768⟩,⟨(R u100 Z1753 100),(R Z6408 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2757,Z7098,Z2757,Z2757⟩,⟨(R (R Z4148 u14 14) u78 78),Z7612,(R (R Z4148 u14 14) u78 78),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5674 u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z2046 40),Z6656,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2939 113),(R Z7264 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R Z4532 u107 107),Z7789,(R Z4532 u107 107),(R Z4532 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4596,Z7823,(R u1 Z8 1)⟩,⟨Z1131,(R Z5683 u103 103),Z1131,Z1131⟩,⟨(R u40 Z2054 40),Z6668,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u60 Z2958 60),(R Z7282 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4844,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,Z6024,Z1337,Z1337⟩,⟨(R u109 Z2320 109),(R Z6795 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7393,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5134 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1498 93),Z6218,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),(R Z6958 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3762,(R Z7486 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z776,(R Z5423 u103 103),Z776,Z776⟩,⟨(R Z1787 u36 36),Z6422,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2769,(R Z7121 u28 28),Z2769,Z2769⟩,⟨(R (R (R Z4159 u14 14) u78 78) u103 103),Z7620,(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨Z35,(R Z4676 u107 107),(R Z7845 u64 64),Z35⟩,⟨Z1174,Z5743,Z1174,Z1174⟩,⟨Z2164,Z6713,Z2164,Z2164⟩,⟨Z2999,(R Z7303 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z289,(R (R Z5058 u14 14) u78 78),Z289,Z289⟩,⟨Z1359,Z6064,Z1359,Z1359⟩,⟨(R u109 Z2358 109),Z6816,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3462,(R Z7413 u80 80),Z3462,Z3462⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1554 29),Z6280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z7025,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3859,(R Z7516 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6508 u28 28),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2785,(R Z7162 u64 64),Z2785,Z2785⟩,⟨(R (R Z4184 u14 14) u78 78),(R Z7700 u28 28),(R (R Z4184 u14 14) u78 78),(R (R Z4184 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4763 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1205 24),(R Z5839 u107 107),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2204,Z6750,Z2204,Z2204⟩,⟨(R u60 Z3066 60),Z7330,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z325,(R (R Z5093 u14 14) u78 78),Z325,Z325⟩,⟨Z1406,(R Z6112 u80 80),Z1406,Z1406⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6865,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3615,(R (R (R Z7443 u28 28) u64 64) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z5214 u103 103),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1606,(R Z6334 u80 80),Z1606,Z1606⟩,⟨(R u113 Z2613 113),Z7063,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3885,(R Z7538 u64 64),Z3885,Z3885⟩⟩,⟨⟨Z980,(R Z5551 u103 103),Z980,Z980⟩,⟨Z1956,Z6554,Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7188 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨(R Z4338 u103 103),(R Z7725 u28 28),(R Z4338 u103 103),(R Z4338 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4809,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6776,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3198,Z7365,Z3198,Z3198⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z5113 u14 14) u78 78),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1475 29),Z6160,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R Z6931 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3696,(R Z7469 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5256,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6380,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),Z7082,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R (R Z4130 u14 14) u78 78),(R Z7566 u64 64),(R (R Z4130 u14 14) u78 78),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5601,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u40 Z1987 40),(R Z6598 u64 64),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2888 u88 88),(R Z7214 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨(R Z4440 u103 103),Z7761,(R Z4440 u103 103),(R Z4440 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R Z7832 u64 64),(R u65 Z22 65)⟩,⟨Z1141,Z5698,Z1141,Z1141⟩,⟨(R u45 Z2084 45),Z6678,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z7287,Z2978,Z2978⟩⟩,⟨⟨Z244,Z4855,Z244,Z244⟩,⟨Z1345,Z6032,Z1345,Z1345⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3331,(R Z7398 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5141 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z6234 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z6989 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3767,Z7491,Z3767,Z3767⟩⟩,⟨⟨Z785,Z5441,Z785,Z785⟩,⟨(R (R Z1817 u103 103) u107 107),Z6430,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2773,(R (R Z7127 u28 28) u64 64),Z2773,Z2773⟩,⟨(R (R Z4164 u14 14) u78 78),Z7627,(R (R Z4164 u14 14) u78 78),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4714,(R Z7852 u64 64),(R u1 Z42 1)⟩,⟨Z1191,Z5798,Z1191,Z1191⟩,⟨Z2177,Z6732,Z2177,Z2177⟩,⟨(R u60 Z3007 60),(R Z7309 u28 28),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z5062 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1384 u28 28),Z6078,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2382,(R Z6832 u28 28),Z2382,Z2382⟩,⟨Z3495,(R Z7418 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z512,(R (R (R Z5172 u14 14) u78 78) u107 107),Z512,Z512⟩,⟨(R u29 Z1565 29),Z6288,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),Z7029,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3866,(R Z7520 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z908,Z5499,Z908,Z908⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6516 u28 28),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u63 Z2796 63),Z7168,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z4212,(R (R Z7704 u28 28) u64 64),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4770,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1210 24),Z5942,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7346 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z332,(R (R Z5097 u14 14) u78 78),Z332,Z332⟩,⟨Z1410,Z6120,Z1410,Z1410⟩,⟨(R Z2458 u64 64),(R Z6873 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3633,(R Z7448 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z569 12),Z5228,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6342 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z7068 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z3980 u14 14) u78 78),Z7549,(R (R Z3980 u14 14) u78 78),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨(R Z985 u84 84),(R Z5559 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1968,Z6562,Z1968,Z1968⟩,⟨(R u24 Z2844 24),(R Z7195 u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩,⟨Z4356,(R (R Z7731 u28 28) u64 64),Z4356,Z4356⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4815,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),(R Z6780 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,Z7377,Z3207,Z3207⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u93 Z1486 93),(R Z6174 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R Z6936 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3716,(R (R Z7473 u64 64) u80 80),Z3716,Z3716⟩⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R Z1734 u36 36),Z6388,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2742,Z7088,Z2742,Z2742⟩,⟨(R (R Z4136 u14 14) u78 78),(R Z7584 u28 28),(R (R Z4136 u14 14) u78 78),(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5627 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2033 40),Z6634,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7241 u28 28),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨Z4450,Z7777,Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4633 u103 103),(R Z7836 u64 64),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),(R Z5727 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u107 107),(R Z6688 u64 64),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2990,(R Z7291 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z270,Z4874,Z270,Z270⟩,⟨Z1349,(R Z6042 u80 80),Z1349,Z1349⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩,⟨Z3373,(R Z7404 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z455,(R (R Z5146 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1509 29),(R Z6250 u28 28),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6995,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3816,Z7496,Z3816,Z3816⟩⟩,⟨⟨(R u12 Z795 12),Z5460,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u100 Z1852 100),Z6440,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2777,(R Z7144 u64 64),Z2777,Z2777⟩,⟨(R (R Z4170 u14 14) u78 78),(R Z7688 u28 28),(R (R Z4170 u14 14) u78 78),(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4754 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5809,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2184,(R Z6737 u28 28),Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),Z7314,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z308,(R (R (R Z5067 u14 14) u78 78) u107 107),Z308,Z308⟩,⟨Z1391,Z6086,Z1391,Z1391⟩,⟨(R u45 Z2386 45),(R Z6836 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3540,(R (R Z7434 u28 28) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6298 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),Z7039,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3875,Z7525,Z3875,Z3875⟩⟩,⟨⟨(R Z931 u84 84),(R Z5524 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1906 109),(R Z6528 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2810,(R Z7177 u28 28),Z2810,Z2810⟩,⟨Z4234,(R Z7715 u28 28),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4777,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5960,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u60 Z2245 60),Z6762,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,(R Z7350 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z347,(R (R Z5103 u14 14) u78 78),Z347,Z347⟩,⟨(R (R Z1460 u76 76) u84 84),Z6132,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6877 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3644,(R Z7454 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z576 12),Z5240,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6350,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u100 Z2660 100),(R Z7073 u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z4016,Z7553,Z4016,Z4016⟩⟩,⟨⟨(R u20 Z992 20),(R Z5564 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1973 u104 104),Z6578,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u40 Z2852 40),(R Z7199 u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩,⟨Z4374,(R Z7740 u64 64),Z4374,Z4374⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4822,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1304,Z6006,Z1304,Z1304⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6786 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7382 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z5123 u14 14) u78 78),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1490 93),(R Z6190 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6941 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3724,(R Z7477 u80 80),Z3724,Z3724⟩⟩,⟨⟨Z748,(R (R Z5286 u103 103) u107 107),Z748,Z748⟩,⟨(R u100 Z1750 100),(R Z6398 u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2750,Z7092,Z2750,Z2750⟩,⟨(R (R Z4144 u14 14) u78 78),(R Z7596 u64 64),(R (R Z4144 u14 14) u78 78),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨Z1091,Z5648,Z1091,Z1091⟩,⟨(R u40 Z2040 40),Z6648,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2928 113),(R Z7246 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4520,Z7785,Z4520,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4652 u107 107),Z7840,(R u65 Z30 65)⟩,⟨(R u24 Z1154 24),Z5734,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2152,(R Z6700 u64 64),Z2152,Z2152⟩,⟨(R Z2994 u124 124),(R Z7298 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z277,(R Z4881 u103 103),Z277,Z277⟩,⟨Z1355,Z6052,Z1355,Z1355⟩,⟨(R u45 Z2335 45),Z6812,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,(R Z7408 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z495,(R (R Z5160 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1531 93),Z6266,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),(R Z7008 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3824,(R Z7500 u64 64),Z3824,Z3824⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1859 100),(R Z6494 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2781,Z7156,Z2781,Z2781⟩,⟨(R (R Z4175 u14 14) u78 78),(R Z7694 u28 28),(R (R Z4175 u14 14) u78 78),(R (R Z4175 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4759 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R (R Z5824 u103 103) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2188,Z6746,Z2188,Z2188⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7319 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z321,(R (R Z5088 u14 14) u78 78),Z321,Z321⟩,⟨Z1395,(R Z6100 u64 64),Z1395,Z1395⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6847 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3589,(R (R Z7439 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5185 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),(R Z6316 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R Z7057 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3881,Z7534,Z3881,Z3881⟩⟩,⟨⟨Z936,Z5535,Z936,Z936⟩,⟨(R u40 Z1936 40),Z6546,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2835 u127 127),Z7184,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z4322,(R Z7720 u28 28),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R Z5972 u80 80),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6768 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7355,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5108 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6148,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6886 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3684,(R Z7458 u80 80),Z3684,Z3684⟩⟩,⟨⟨(R u12 Z587 12),(R Z5250 u103 103),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6366,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7078 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4042,Z7557,Z4042,Z4042⟩⟩,⟨⟨(R u20 Z999 20),(R Z5572 u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1980 40),Z6586,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2868,(R Z7204 u28 28),Z2868,Z2868⟩,⟨(R Z4400 u107 107),Z7757,(R Z4400 u107 107),(R Z4400 u107 107)⟩⟩⟩,⟨⟨⟨Z194,Z4833,Z194,Z194⟩,⟨(R Z1330 u28 28),Z6014,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6790 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,(R Z7387 u64 64),Z3305,Z3305⟩⟩,⟨⟨Z380,(R (R (R Z5130 u14 14) u78 78) u103 103),Z380,Z380⟩,⟨(R u93 Z1494 93),Z6210,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,(R (R Z7482 u64 64) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R Z771 u80 80),Z5296,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1756,Z6410,Z1756,Z1756⟩,⟨Z2762,Z7101,Z2762,Z2762⟩,⟨(R (R Z4154 u14 14) u78 78),Z7613,(R (R Z4154 u14 14) u78 78),(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨(R u24 Z1111 24),Z5675,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z2050 40),Z6658,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2942,Z7273,Z2942,Z2942⟩,⟨Z4536,(R Z7790 u64 64),Z4536,Z4536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35413 ok35413)
