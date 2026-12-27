import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2462270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 12482723857) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399648923) (lf 990909030104334484)) (node (node (lf 1695889) (lf 3522863) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 12483166266) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 811075)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 581699) (lf 13429734148749316948012)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 135802505339063) (lf 1695823) (lf 136905775456441))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 17046683665) (lf 2751782947) (lf 2751782947)) (lf 68723570860061) (lf 1794139)) (node (node (lf 1712273) (lf 3211577) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970829459616) (lf 15637979301)) (node (node (lf 31337759301653) (lf 3178861) (lf 31337759301653) (lf 31337759301653)) (lf 3959873587) (lf 119310502109321) (lf 7584210991)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 16040714439) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3473689) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 16980091061) (lf 120410684874907)) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (lf 4094009381) (lf 15235326147) (lf 15638012073)) (node (node (lf 119309428007063) (lf 3539315) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579221) (lf 12175328519691929477186) (lf 62129856946257)) (node (node (lf 12819095703) (lf 11274616839) (lf 12819095703) (lf 12819095703)) (lf 16711622839) (lf 696403) (lf 210015244632126))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 12819325111) (lf 1135028616763637916)) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 117111478853827) (lf 131407411962027)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 5167996997) (lf 1859763)) (node (node (lf 6644080675) (lf 917511) (lf 6644080675) (lf 6644080675)) (lf 34638710399027) (lf 186922681647172) (lf 141304359002361)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 14227767313) (lf 99517145063587) (lf 99517145063587)) (lf 105015911211163) (lf 22951903254)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 12819308721) (lf 1925347)) (node (node (lf 3691241495) (lf 3490145) (lf 3691241495) (lf 3691241495)) (lf 62125695672361) (lf 113263121064070) (lf 15906726061)) (node (node (lf 4093911069) (lf 12080021509) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 5302214727) (lf 141303956054201))) (node (node (node (lf 565253) (lf 3522835) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 100065759117336) (lf 3154436131) (lf 3154436131)) (lf 11658900734477227884572) (lf 190221619118106)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 127558517031076)) (node (node (lf 18143619751945) (lf 3342703) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 8560262142083443769540) (lf 7449960527)) (node (node (lf 4228128799) (lf 16643981317) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 5436465225) (lf 141304224522429))) (node (node (node (lf 79790579942186610048679940) (lf 3195163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 128654135607336) (lf 26940786663433) (lf 26940786663433)) (lf 139100905971869) (lf 990912328639266970)) (node (node (lf 1220629) (lf 3424585) (lf 1220629) (lf 1220629)) (lf 12684992683) (lf 14161633475) (lf 61030211084363)) (node (node (lf 119307817394313) (lf 3424633) (lf 119307817394313) (lf 119307817394313)) (lf 11363464596172608782372) (lf 120410282221763) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (lf 12416622761) (lf 745555) (lf 141304358887647))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (lf 12819292335) (lf 139652943790286)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 14295802051) (lf 1071986469458690218)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 7315497029) (lf 16712130743)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 33539064487963) (lf 186922681532436) (lf 141304291885304)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 15704342545) (lf 12148056227) (lf 12148056227)) (lf 855787295844155546) (lf 136903762026697)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 17248542897) (lf 15772442787)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (lf 11879702697) (lf 1477224663142154308) (lf 16980484269)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 9076653869361651925158) (lf 14027448523) (lf 1153058410315055288))) (node (node (node (lf 1613957) (lf 3326229) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 16980091067) (lf 122610379350219)) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 6644359207)) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12148170899) (lf 8560262142083443769480) (lf 8523735087)) (node (node (lf 10551816850933027127318) (lf 17046683653) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 11511308765289750364184) (lf 7583965261) (lf 140754468700348))) (node (node (node (lf 6198790635083801870468) (lf 3211553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89462576903014139050622984) (lf 139649252048936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 42336097181763) (lf 13355938164705535475786)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 129206509461699) (lf 811091)) (node (node (lf 10625473221738958618640) (lf 13422362631) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614280873) (lf 6107586579) (lf 140204310388927))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 12214730806) (lf 128105521225897) (lf 128105521225897)) (lf 17114325151) (lf 2883664)) (node (node (lf 117110136348821) (lf 3473751) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 14295867589) (lf 1941613)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 15906480331) (lf 3080313)) (node (node (lf 12013854883) (lf 10200743953) (lf 12013854883) (lf 12013854883)) (lf 11584834534455804051498) (lf 121510330785941) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 16643981329) (lf 12148121765) (lf 12148121765)) (lf 33539064504365) (lf 136354006204616)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 17248526497) (lf 15906660549)) (node (node (lf 819742003734659206) (lf 3359083) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691421747) (lf 128106595147973) (lf 69826572574827)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 9076653868811560468630) (lf 13893198023) (lf 2072701))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 138548666662936) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021037) (lf 121510733373595)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 17046683760) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 196819158614054)) (node (node (lf 119307280507029) (lf 3391859) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 58829979639883) (lf 139654017663182)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 114912791199888) (lf 25636626542))) (node (node (node (lf 368645) (lf 3457315) (lf 368645) (lf 368645)) (node (lf 10920724719606218145800) (lf 116560312827956) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216672815) (lf 139103053717661)) (node (node (lf 46732801187861) (lf 3359055) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 97926090784102505085681668) (lf 131407546245323)) (node (node (lf 32437539397651) (lf 3416479) (lf 32437539397651) (lf 32437539397651)) (lf 103915996995733) (lf 1053955576194228418) (lf 2023651)) (node (node (lf 725166411895472272) (lf 14630469639) (lf 725166411895472272) (lf 725166411895472272)) (lf 16711622809) (lf 14698569923) (lf 1153061708850118846))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 109963645616186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 23622975520)) (node (node (lf 7822230220957885309060) (lf 3391835) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 4899528771) (lf 68726792478797)) (node (node (lf 981871590655615122) (lf 139269) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 14832738501) (lf 25233924152)) (node (node (lf 8338730055520019054755) (lf 12080021521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559987) (lf 121510330671253) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 12483436602) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 103916399583387) (lf 990910679573102740)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 136351925076026) (lf 32438747504683) (lf 32438747504683)) (lf 12819341497) (lf 811043)) (node (node (lf 2080579607) (lf 3408225) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 647239) (lf 13429788193594314162220)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 105015642841255) (lf 5436465227) (lf 136905775325369))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 17046839422) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 50033349713947)) (node (node (lf 1204243) (lf 3277113) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 128657491050586) (lf 129204361715875) (lf 129204361715875)) (lf 1153025970829394080) (lf 15906414757)) (node (node (lf 18143619768329) (lf 3309933) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 128106595131529) (lf 69826572574799)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 16040845519) (lf 208915598770236))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 16980091053) (lf 999920078253867210)) (node (node (lf 12013756563) (lf 3342661) (lf 12013756563) (lf 12013756563)) (lf 7315365933) (lf 13624729795) (lf 136904835670185)) (node (node (lf 119307817394325) (lf 3252619) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 113813212455107) (lf 62129856716849)) (node (node (lf 14966579351) (lf 11275395112) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 6107603027) (lf 141304358953199))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 138550545711156) (lf 128104984289447) (lf 128104984289447)) (lf 12819325103) (lf 1135028616360984732)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 13490495683) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 7315497035) (lf 1728691)) (node (node (lf 2886000675) (lf 1106032) (lf 2886000675) (lf 2886000675)) (lf 34638710399019) (lf 186922681647124) (lf 17249067261)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342749859) (lf 14228267092) (lf 11342749859) (lf 11342749859)) (lf 102816351084699) (lf 188021991850006)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 32438747488291) (lf 119860189937736) (lf 32438747488291) (lf 32438747488291)) (lf 12819308705) (lf 1859779)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 113263053914246) (lf 139104127639757)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 135802505322663) (lf 7449731147) (lf 136904835801273))) (node (node (node (lf 1122437) (lf 3178773) (lf 1122437) (lf 1122437)) (node (lf 3691307043) (lf 102264782405656) (lf 3691307043) (lf 3691307043)) (lf 12685107381) (lf 1558295504352788506)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 129757540286628)) (node (node (lf 31338296188949) (lf 3375473) (lf 31338296188949) (lf 31338296188949)) (lf 12282405043) (lf 7969930299079227113608) (lf 7449960495)) (node (node (lf 2080595991) (lf 16644087928) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 7583965263) (lf 139104127525053))) (node (node (node (lf 79791760533807327459983364) (lf 3277083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 11275206696) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 999919527894007962)) (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (lf 15906218155) (lf 15235375299) (lf 59930565173323)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 129206375243971) (lf 13577312605488510795824)) (node (node (lf 2214846493) (lf 12214919222) (lf 2214846493) (lf 2214846493)) (lf 12416622745) (lf 680003) (lf 141304358887615))) (node (node (node (lf 1417349) (lf 3375401) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 116560447045686) (lf 128104984289445) (lf 128104984289445)) (lf 12819292319) (lf 122610177917086)) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 117111747322053) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 14027432139) (lf 17114783927)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 33539064422427) (lf 121510599237843) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 846779546229620890) (lf 119311307448473)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 138551887888456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17248542881) (lf 15906709731)) (node (node (lf 711652314142883974) (lf 3457383) (lf 711652314142883974) (lf 711652314142883974)) (lf 11879686313) (lf 1477220814650114056) (lf 1135037413930401964)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 9076653869361651925142) (lf 14027448519) (lf 1121531562716496056))) (node (node (node (lf 1105927) (lf 3162391) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 128653061865496) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 122610379350171)) (node (node (lf 3422773267) (lf 3211583) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 7449665575)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550856883) (lf 8560262142083443753096) (lf 110621361578709332567638062)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 11511308765289750265880) (lf 7583965257) (lf 139104060407996))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 100067638165556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705591) (lf 139103053766861)) (node (node (lf 29139004497941) (lf 3244363) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 46734143692867) (lf 13355938164705535475754)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447603) (lf 129207314800843) (lf 811059)) (node (node (lf 10805829789) (lf 13422878792) (lf 10805829789) (lf 10805829789)) (lf 136901614280857) (lf 14698586323) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 3506473) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 136351656640566) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309487) (lf 23622975520)) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 7822338331541218279556) (lf 68727060930667)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 14027432133) (lf 25233924152)) (node (node (lf 15235080355) (lf 10201735192) (lf 15235080355) (lf 15235080355)) (lf 11584834534455804051482) (lf 121510599237829) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 119311240331416)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 14227996756) (lf 102815948431523) (lf 102815948431523)) (lf 17248428193) (lf 15235326117)) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 128107668906183) (lf 62129856929839)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 14966972619) (lf 25502392428))) (node (node (node (lf 581639) (lf 3375385) (lf 581639) (lf 581639)) (node (lf 819747502366670982) (lf 139648178307096) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021021) (lf 122610245066955)) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 196819963920422)) (node (node (lf 119307817394327) (lf 3424627) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 58829979607107) (lf 139654017663150)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 114912791167120) (lf 210015244632126))) (node (node (node (lf 630789) (lf 3522851) (lf 630789) (lf 630789)) (node (lf 10920724719606218129416) (lf 119858847760436) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216672799) (lf 1135028616763703500)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 11953832472922519257092) (lf 131407546245291)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 1053962173398221003) (lf 2023635)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 136901614182553) (lf 14698569875) (lf 1153061708849987774))) (node (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 116560715481146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 23622975520)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 5302198343) (lf 68726792478765)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579666835849238) (lf 15906480325) (lf 141303956300009)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 990910679573217476) (lf 3293443))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 10773132750418941878276) (lf 13422362641) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 105015911276715) (lf 5570617367)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 138550948364346) (lf 32438613270563) (lf 32438613270563)) (lf 12819341473) (lf 7181459523)) (node (node (lf 3691192343) (lf 3440993) (lf 3691192343) (lf 3691192343)) (lf 1450033) (lf 113812943986883) (lf 16980484331)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 105015642841239) (lf 5436465223) (lf 141303956185305))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 92369177608216) (lf 3154452519) (lf 3154452519)) (lf 68723570810909) (lf 190221619183690)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 14630649946) (lf 129205167055019) (lf 129205167055019)) (lf 1153025970560958624) (lf 129757943185604)) (node (node (lf 31338296188951) (lf 3342701) (lf 31338296188951) (lf 31338296188951)) (lf 3691405331) (lf 128107668971721) (lf 69826572574767)) (node (node (lf 2214846491) (lf 917509) (lf 2214846491) (lf 2214846491)) (lf 66524279136297) (lf 8781650092566125297862) (lf 141304224653533))) (node (node (node (lf 1122313) (lf 3522841) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (lf 16980091037) (lf 999920078253867162)) (node (node (lf 14161240211) (lf 3375433) (lf 14161240211) (lf 14161240211)) (lf 11879686315) (lf 14161600707) (lf 136355079848104)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 33538930286613) (lf 120410416455883) (lf 62129722499121)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 5704933443) (lf 141304358953183))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 12819325087) (lf 140202699612367)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 117111747289283) (lf 129207851638955)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 5436448837) (lf 135255098540210)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 34638710399003) (lf 1531270608053633044) (lf 17249067257)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 14630469649) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844221098) (lf 22951804950)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 58827026554915) (lf 128656283091016) (lf 58827026554915) (lf 58827026554915)) (lf 17248542905) (lf 1859747)) (node (node (lf 100615582834835) (lf 3359079) (lf 100615582834835) (lf 100615582834835)) (lf 11216124826914795126800) (lf 1646665) (lf 139104127639725)) (node (node (lf 10805813403) (lf 12214255621) (lf 10805813403) (lf 10805813403)) (lf 135802505322647) (lf 7449731143) (lf 1153058410315186392))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 3691372583) (lf 109961363914776) (lf 3691372583) (lf 3691372583)) (lf 12685107373) (lf 1558295504352788506)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 15704391786) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 129757942939812)) (node (node (lf 10330428900450345598996) (lf 3408241) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550840499) (lf 8560226109437932765320) (lf 69826438324303)) (node (node (lf 4228112411) (lf 16912449541) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 5436448841) (lf 140754468831452))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 136350717116456) (lf 31338833158153) (lf 31338833158153)) (lf 1564735) (lf 121510733455565)) (node (node (lf 46730922074131) (lf 3490121) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 8338874188302428700867) (lf 59930564976683)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 129207314784459) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 12482723847) (lf 2214846489) (lf 2214846489)) (lf 16711622837) (lf 679955) (lf 141304358756543))) (node (node (node (lf 1679493) (lf 3408169) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 119858981978166) (lf 128105521160357) (lf 128105521160357)) (lf 17114325175) (lf 139652943790238)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (lf 91277957943850287122169894) (lf 13758963909) (lf 1062978719843958954)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 31339772796951) (lf 13758980293) (lf 139654621749430)) (node (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 34638576115739) (lf 119311307530437) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 11611218085) (lf 917521) (lf 11611218085) (lf 11611218085)) (lf 855786745484361882) (lf 136903762026649)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248526521) (lf 15638225093)) (node (node (lf 819738705199775878) (lf 3506535) (lf 819738705199775878) (lf 819738705199775878)) (lf 797232803100295312) (lf 1477224663142154248) (lf 1957999)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 9076626847213796245654) (lf 14966989007) (lf 9445854497302006923448))) (node (node (node (lf 73735) (lf 3211543) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 10201464856) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 121510733439179)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 16643981424) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 196819964149830)) (node (node (lf 88520954929301) (lf 3506545) (lf 88520954929301) (lf 88520954929301)) (lf 12282388643) (lf 1663051) (lf 140203773485263)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 12416639157) (lf 101553901283135817486237712) (lf 1153060608667254972))) (node (node (node (lf 7379454313395251101828) (lf 3326241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920688686960707141640) (lf 102266661453876) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705583) (lf 139103053766813)) (node (node (lf 46731190542357) (lf 3260747) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 46734412128323) (lf 13355929156955920744490)) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740197) (lf 129207314768067) (lf 679987)) (node (node (lf 10805829785) (lf 14227767303) (lf 10805829785) (lf 10805829785)) (lf 12416524441) (lf 14295916739) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 138550679928886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 2883616)) (node (node (lf 7822122132367603810436) (lf 3539287) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 1630279) (lf 62129722712141)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 14832771277) (lf 25233924152)) (node (node (lf 12013887651) (lf 11274616849) (lf 12013887651) (lf 12013887651)) (lf 11584825526706189451290) (lf 121510599237781) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 16912449553) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 136354006204568)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 855787295642878112) (lf 15906709701)) (node (node (lf 18143619768341) (lf 3441003) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 128107132035269) (lf 8523751535)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 16040714443) (lf 208915598770236))) (node (node (node (lf 1122439) (lf 3408153) (lf 1122439) (lf 1122439)) (node (lf 819750800968704134) (lf 98967321215016) (lf 819750800968704134) (lf 819750800968704134)) (lf 12685058221) (lf 122610245066907)) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 16712016073)) (node (node (lf 101715094462601) (lf 3473779) (lf 101715094462601) (lf 101715094462601)) (lf 6863008549520194945170) (lf 12175256455500821782594) (lf 131407344681134)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 12416639145) (lf 114912656949392) (lf 25636626494))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 128654940913716) (lf 97318121824421) (lf 97318121824421)) (lf 11732412989545260630046) (lf 995415378645057692)) (node (node (lf 83418980732527781374738436) (lf 3342673) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 11953868503918561476612) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 1679437) (lf 2023603)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 9150418326558640242840) (lf 981901281160872082) (lf 1153061708313116862))) (node (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 119859250413626) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 1859683)) (node (node (lf 30238247673875) (lf 3490139) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 5302198343) (lf 68727060930637)) (node (node (lf 981886983818403986) (lf 1089553) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437260579116744491030) (lf 15906611405) (lf 141303956299993)) (node (node (lf 29139809902627) (lf 12214255633) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 990910679573217428) (lf 3326211))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 13422960712) (lf 95119098552483) (lf 95119098552483)) (lf 105015911276699) (lf 22951903302)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 58826892337187) (lf 139650460008506) (lf 58826892337187) (lf 58826892337187)) (lf 17248542909) (lf 7181459491)) (node (node (lf 3691175955) (lf 3473761) (lf 3691175955) (lf 3691175955)) (lf 62125695688745) (lf 109964519030918) (lf 15906726093)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 100617327796375) (lf 7449747535) (lf 141303956185273))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 3691323431) (lf 98966247473176) (lf 3691323431) (lf 3691323431)) (lf 11658617006051033448476) (lf 190221619183642)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 1153024871049330848) (lf 129757943185572)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 3959840803) (lf 128107668906121) (lf 8523735147)) (node (node (lf 2214846487) (lf 1089648) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 1712209) (lf 141304224653501))) (node (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 119858042454056) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 999920078253801626)) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611234469) (lf 15235342531) (lf 1925227)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 93089501971846011145191444) (lf 129206509478091) (lf 1657386792662171728)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 5704933395) (lf 141304358953151))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 102266795671606) (lf 128104447402121) (lf 128104447402121)) (lf 17114325179) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 13758931139) (lf 1071986469458690250)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 7315529805) (lf 17114800375)) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064487979) (lf 1531270608053633044) (lf 17249050873)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 14630920282) (lf 11611185315) (lf 11611185315)) (lf 855787295844221082) (lf 188021991850006)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 13422690376) (lf 58827831894059) (lf 58827831894059)) (lf 12819243169) (lf 15772442819)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 44535120453701) (lf 16980484301)) (node (node (lf 10537361557) (lf 12214902838) (lf 10537361557) (lf 10537361557)) (lf 7010591510958326464662) (lf 12322920481182758551622) (lf 1153058410315186360))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685107357) (lf 122610379350227)) (node (node (lf 3422740499) (lf 3244349) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570601027) (lf 7449894983)) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170915) (lf 8560262138234951729288) (lf 8523735119)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 62127843418185) (lf 140754468831420))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 138549740404776) (lf 31339370061833) (lf 31339370061833)) (lf 34638576148527) (lf 139103053766869)) (node (node (lf 46731190509587) (lf 3162443) (lf 46731190509587) (lf 46731190509587)) (lf 12685025453) (lf 1613893) (lf 61030076801099)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 120410416439491) (lf 1657386792527724592)) (node (node (lf 2214830105) (lf 12483354682) (lf 2214830105) (lf 2214830105)) (lf 101716973658265) (lf 6107586627) (lf 140204310388959))) (node (node (node (lf 1417373) (lf 3424553) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 128655075131446) (lf 128104447385737) (lf 128104447385737)) (lf 17114325167) (lf 139652943691934)) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 14295834821) (lf 1071985919098699946)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 14832738507) (lf 2039929)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 32439015923739) (lf 121510330785989) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 1187952) (lf 12148088997) (lf 12148088997)) (lf 1548349) (lf 136903761928345)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 17248526513) (lf 15638225061)) (node (node (lf 819742003801809030) (lf 3539303) (lf 819742003801809030) (lf 819742003801809030)) (lf 1466419) (lf 1477224663142137864) (lf 7584211051)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 9076653869361651826838) (lf 16040730831) (lf 1153058409375531192))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 136349643374616) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 121510733439131)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 16912449648) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 196819964149798)) (node (node (lf 101715094462613) (lf 3359091) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 58829979623499) (lf 140203773485231)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 114912858317001) (lf 2089087))) (node (node (node (lf 237573) (lf 3359011) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 109963242962996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705567) (lf 139103053717709)) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 46734412161093) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 981897982156300482) (lf 203416228479026)) (node (node (lf 10805813401) (lf 14228185172) (lf 10805813401) (lf 10805813401)) (lf 16711622825) (lf 14295916691) (lf 1153061708850118878))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 139650191573046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866551) (lf 23622975520)) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 4899528771) (lf 62129722712109)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 15906513101) (lf 25233924152)) (node (node (lf 15235113123) (lf 11275477032) (lf 15235113123) (lf 15235113123)) (lf 11584834533905444192282) (lf 119311307415701) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 16912621692) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 136354006106264)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970829459632) (lf 15906709669)) (node (node (lf 13745439023113) (lf 3457387) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 128107668906181) (lf 7584211023)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 14966972615) (lf 25502392380))) (node (node (node (lf 1237127) (lf 3424537) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 100066832859176) (lf 819750800901554310) (lf 819750800901554310)) (lf 12685058205) (lf 122610245001371)) (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 139654889193596) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 16712016041)) (node (node (lf 119307280507017) (lf 3506547) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 12175328513094859710530) (lf 139654017433774)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 12416639129) (lf 1728595) (lf 210015244632126))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 12080513076) (lf 92919941079177) (lf 92919941079177)) (lf 11732696719070832476190) (lf 1135028616763703452)) (node (node (lf 86321931657363) (lf 3375445) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 112713432342723) (lf 131407411962059)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 5436448843) (lf 1859795)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 1744981) (lf 1148553160883421374))) (node (node (node (lf 1433745) (lf 3326251) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 876643)) (node (node (lf 1677910035) (lf 3318163) (lf 1677910035) (lf 1677910035)) (lf 16040452263) (lf 598087) (lf 68727060930605)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 105015777091763) (lf 8707854109071898132676) (lf 136905775456473)) (node (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648939) (lf 972894631594852500) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2462270 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b43ba89471002222c3b7802716b626244b8876b0fd12ea60ab8bf317c226245d48317063626445fac431081d2fce3f1877513622fc64d28bef928a2fb6405896317d71c743dc4be98eea2f9e5c287bc97cb181c2c687b897c7202c4b187bc97c311041da84a084a309444c24bdf886e103a5eec33307252f6e1af86aa97b3095c4c24bd792c6202c495874897ab00a40128bca97a7085c36086a697a31dd433f8bcf929a2cb435b4bcd89e201d25e5c5c10bc92f263b4832b07760e4a5e3c80510e12f162a9864a97871c4403a4bc1869a22245dfc80b12c61ee25dec77717771e7c5dcc947176f25644ab4bb59002255c3cf4b6f805200945b74bb38e3a26925d1c3cd0f1d2e06577888896db119c57049799002243a4b8c32b076a0e4a433c027004600165c08256800704940d580fb000a041400147f596d60d22001c98d130a08740e4811b16da26a41e2876916ce0e541cb8989062e0ccc22689910fea000a432c5550c951fd64bd8021082e10744d687e70f221e3c3d787b1094e1b0c2be831300ea196430d400380ae25e40138025000600044b883511112202c45288eb07e20b8c117886510ce1fc43fa88491042058c5b8807a96db2e8c4c68985043a015c001800112e21134173822f10ca1fc4424816107da0f945b6898906560edc1c74ba3931a261410e8bb50eaa1ddc4a2880b12c623ac5b48bb3062e015c4bc800112e22e8c1cc8989063626440b08477109226c43f887bb103e1cc403d48099012224a5dacba913122e8c5d9c76b13622e244d24bb191c220045d7c9470ee92eb6221807497572e143ba4ba9804e00945d3c777128e2e964ac888b06992e8e19583b707292e8640388e6973f1f9c3c84b9d869a2e6e4738b99921622425cbc8c7172b25644704b938b661c7428b87bb16be23125c4c71d0ef22e1e3dd8b85928a2d7e4b2896291b325244a5892e8ff313f435a4541919624cc4a643eb866e0cd400f43479286219a02dc7e700b30f043c7400587d6087409281ab01f6015c4bc8027004600044b88105131a00144d4876900b6096c435886d101620044b1888b068e26440b0833300b221241cc85810fe2113423b881f136201ec17487ba868f2d9c5c7898880b708744c6854105be2d9c4c4805712f200044b8805b00f6207c3f8884902c20c6c5c3834707e2163e40588a48a831da45c44059866601641cc405b8b021da44bd897307820e5c2358469011d00160928027004600145c2405992f625cc23a8473011d001616f8105131a04940d580fb00ae25e40008971000a01ec40f87f110921de40b18945101623ac49b89630b92087430386b30d621ee44d8876b08da0e6418b8756800b001440589450eed001616f81ab00b6016402b8979000a000446c88eb121a2dc40b1884710961fb43fc888311aa0c345af871f0a82163a5c8c7e30f592e3e18d8b8d804e00941a64b8b87821e425c4c44d07820e5a5c3c3050392105c20e89ad07821f9c2534b8584b62e06438880517012e0e2778532970325343bb4b7f8a262df640388cc96f71c143d74b798c221e325bbc46d13612d763e0887b91de0fbe4a5896887d706ac1718b5d07d60fbc10e812501f6016402b8979000600044b8887b02c6089c4c685c9068e202c475893716e201ec40f87f110ee0a545bac67f0ead2dce4ca84ff0a252dc62e48b698a06181a1a3c027004a22244a2834716d226225b7c5c30bc92db60138025068e2dae3bb8b35966a222a5b0c441094d21ee171821d024a03ec02c8979000625c4424884b0fe21fe440f887b00f60a545b08989044e26345af890d101625145b4cb670ef226a25b3c32b0ed20eec1ca4b658fc62d8e22087ae96c304940138025068e2224405890d16bf140c33f87290d692d7602c8057000600040b082931096249c43d4b5b863610741a44b598d02172c3ab4b5786320e74113834d0d7222245aac96512192d4e3ae875b0bfa17fc1b1819f16a315e403a4b4f833e19842b7857d0dd92d3637e86ff00c12d2e21e8074967f15bc59f4b4985ba0a4a5a3c8cf12a222f25a2c6a90d4e15ec2794b418b422d025a1c2a70ddd24664aa896512312d06180808e967f15c43d64b3d8ec610043224b3b852e104259cc5e109ea133c2664b378d1a1d9259ac959128d2cce084810715b52cc61ba86b7165f226c596c93312252cae06485e2965307ec3554b27881e07143224b2582ea1912591c465081d2c860828376963f089c1ba4b1d8c12178c58dcb1511d52c663d787c30ec92c5e36d87c90f5d2c5640588de96271aac35286bf04352b9e4058ae69623194c03a4b0f88762b92586c3390676007a585c6e90dde0b5c2b8807496131cdc39a808e960f207c582c06116071fc44094b018e2e1ada57fc7eb00152bf634785550dd92bee3478691003d2be606c8af7801601843f5895110212bd64a887ea95e71ddc1ba8af1928a2bbe4b2889495db23ac575c80b15d325143b84ae7921a1ad2572c70d0e1601d2571c5530cca190a570c32d0856103a56fc4530f752b76282854f09992b6e115822d15b3002c03d87ef12a6207a56bc81f00f52b563cd8ad39006256a568c757159f1dcc49b896512892b3626084bd0dcd2b2e1e1815295930844198835b003e2b1e27485fe958b08241b24ac381de17fa2c7c5030b56163a560c2170d51) (ReplayFast.packedGroup 6 0x1ef4632c87b0c0d318e4a588ee9897000c4c083d3004e008c6258c6118c630543b48b53131a26645ea88e1100221b435f8b731309318e0018c5f130131863cb8c5f8c2a185c4cc899509fe17045ea8c5d9636181a62dc96511d5312e001898107a603ec4bd897300421f944d889a516ee310c3c98c258d7e1af44ca805502a605440e480ef184a2662621c3d316a6266438e8bd517e32c543dc4b778c2a185c4cc899517aa16cc4718c230ce12dce113825696a71d744bd802101de2d4c1b182d306c9219e0e48152800703ec00189a9020a263443383af075a26144c48bf112e22dcc5bb4bf186560e6c3ac8c4b082e085c1b04b7392e211345b9445d80f611745ecc823124e22d2433c003020a219c4c6876b136226a45f8877490e3087435d4867820a263400189a901f6219c4d8877508da25c44c48027004a008c4a3894d100220144458871069a0c5c1c98399077a08745ec4867804e00943ba89471002222c62188671311310e3ba89451016258c5fd8970988319fc61bc4ff0d693086344876490cf2e3c1a68991062e2f7423083bd0732261410e88669767009c0128319174d2dce3b889451016258c5d987ba906720cc4a8884e914b0cb42158360904f01ec3ff8826800704144c6876901f6000c1cd8125114a310407d8105131a000c09288a516e6202c4b18bc908da26c45fdc44d0f792fce20e83f2914b0e6c3b48027004a22945f989890fce2f744d689a513220c6c20e8c21069e26644458611100226544818bf98b6619e25f9cbc9089a1f9461b89b0914b0e6c3b48793114a310c4c448a58ed20e6c3c9897317922d9c19582fd0d7e121c1b081e9047121ce48689651189000e07d8105131a000c452887313120f043b48bdd13220c6c0138025069a222c4488801100e231c4738bfa90e704144c680fb000622945f983c10ed2008c08d802712e22d9c1958469043a30e44c2825710e6201c4668bf898af17243134bf397162632452c98d0ed2315c3c487e70fca2f744d689b1134a2644452898912e22d9c226821d0f7a258c405886b11122fca62bc98d0ed21f9c3f283c1135a26c44d28bdd132222944c48c570f252296013831b083a2d6c444888d1016200c452896312b60fcc1fa87b90f3a113414087150e321bc41c989a118b31d843744c578fca26c41e08769004e008c4b88b6706561134243821d0f7a0d844b18261101620f44c24c258052009461289a4972700a40118b9298ab231c6074c5386320d32628c995189f16cc28b4c4d82ea1052622c4410f6121be4a5886e98131cbc3dc483d90d6095a001c00302ae03ec082898d107a26a4622844d18120ebc1d6898513120cac4b8875915c226441f28c4b87361dc44a3880111c2255c4bd802117aa266410b8361087a10fc03a844109e226b43558c498de21e72623c4ef0d49311660483ad1312311c3b58c44988f25c42368c45936230ee5f3877098531dac2368970907b000c082898d01f61da441e844d179226241e08bdd0726264418b8c3b07ca1e3c6148c43875230fa61dc027004a1f9c4d6841d0fe20d3a569cad3111920f6082898d0ed2000c07d883d073630ec4d887e508da2f24620c98907521e3c61fc6bf13092dfe5bf8914984330845ea4c3d95a6238a61dc003186d30e635f878e96e70e6c3b4811b118a30e44c483a9130a2dcc3c74c39918a1da41958b671792307c234878f16e62fe64b980290046008411c801903d20d841b2843f17f203d25b9c02900461b0c5b94c378f7a258c61ac80b120219d2619c611185f1af43c94c1797aa266241ec023004a04cc420880510e2232c41d880b12c630bc60b8989185220f4400888b0ed2009c1e08bdd13220fa41a64bdd88c22f7260bc7690052008c5b383bb043a1e3c60b8b7298630ccc23b840e985f1f943de89b097171da45c54c2d8f762bae5758962981300940118c0898571ee45af89009853009c012802302660d44609883c984f0bf40474c258bd216cc471867b1847200c4824c2191ce1e7c403895e962b2c544b14c1f87761e4260ec807129e1dd260dc6791833161c3dc4c17804e008c3618bd8982b0f343c84c1392b2222a608cbab0f71303e0148023181b145c2d989a498170f5c3c94c098eea04cc603c94f180b242c4214c0389d617ea600c8031291211e4a8884697ff1c743dd4bfd90062fd64a4877290930cb4207405792a62122001c1ab01f60494001810500ad2ea61998bf480af26340e48057089a11b42348461136226445f489a90ed20f045d489ad0f7a258c405886b1112231446f8bf317f700a40118bd50f2226645fcc61116e52fce1e084611322121c013802316b626241958361042e2f625d4c027004a2ea44c4831b069a2f8c4444ba98ed20f043f3878f12f611041958b6706c2129c13082cd0629094634585d509d2150c2664057931a009c012805713521da41e08bc907260e5c4c4831706660cd44c88251135a10741a687f1911a200c4ad879e84a325cc3f384a50f1e0bc4131823880af2634013802500461dd44a3894d10022014445887100ae1fc44c48351082e128425183bd060a09423f8c775128a202c4b189710ed626c45d987b880af26345d48775128a202c4b1815700ae00045f9899102c221243f888b317ee26c43de87b905d611725fbc3330ed60e4c24a840e97e7)) (q (ReplayFast.packedGroup 6 0x89c1ce831b19a60dd449c8959112d34fe40589370ead32764768959127131b611389f6963b31b447048079a82282c4038a1b163a1704040807d0cde34fc4f98c9d0eea25144a3880b100223ac4708d2d1a2627fc06b8c2913f5327604f809d07360e9c64e4d3f813a026c69f4d41810201f403380630cde1f8c3314d3f82a605341cd8d31819234c269ec6751847308c4a44807810201f40338063100e19bc3f08662900f201c3c8808100fa1d9c3374d3b882e1e7a69cc4ff18bb31746894807963a34d4040807d00ce018c33786630ece1f844038c35879a27ea448cc3511d5201e3c68a0b0736027404d806312fe0cfc69c89f3029a0f1c06480f7017627fc68987650632239c40388910696105c34987ae9a73170406b8d131a6f237c40588eb0c12041468c4b1d9416020403e89bb00ce018c3378663163a286c3f087671a6e1e4469e83c1022d2c7607d85c1013a026c58e8609019223ac69c880b13f6251406b8d3b13e534f64fd809d0136018c4bf8d3d021a0f1c07b81549a7b03ec50585c1013a026c03e89bb13fe046418c80b702aa0e6c1ed89f719ae227440388f30c1134de04e809b00fa26ec69b8d391436307c08b83d302a934e607d85c1013a026c03e89bb0c1223ac40589451a72045c69dccb902a934e669c8331021a27cc65c8365042e27dc1d787769a73027404d807d1376044c08c83b902a934de07d80c91639307e3b48c1e963b170458e4d3580ce018c317865c9a67316c4a24d319762344a697c07d00c603140bc4d2d820a1822695c07d137603040894d298c12307660e88f29a4f041440588eb0c11347668e834a9a4b17042f04d238c2234865038d1f8b6619c268ecc5b1111346e67c8a16900b244c40288f10c0d34661e089fe9a2f256c40188e31a2534561e8878e9a2717042f14d118fca288a687c5c115a1343603380630bea1972685c7751a132514683c80b12c6331a682c5590c95340e5b583509a032d9c4ff4cff8ab2192267ec7270d6933ee1908b1e99f31c643dc4cf7813e027403f807d0f1e12943b48767090133d608289f299e70eec195836099e316cc3a34cef8b661d3a676c44d08a6128c2188a0299d71c9c35b4ce98e2a1ada673c5cb15fd339604e809b00fa26ec077836502960cc4195811899c71bc43d94ce188820d9a66fc2270d7133762e285c715ed2bc63bb8af106ed336e1978331003d336627f860a99af089c1bc4cd58ece1d92669c3210ead334627a852d0c351fbe4a987ee960f2c1c03d487f820a182a3ffc87f0a7a1ffc46b4ccf820a0de2666c64f0cd5332e439851095cf13fc2d9874715ce24aa664c31906ed331e39387b8998b1b5c36985630a79330e1e8827e9983027c04e83a1193932fe069834a997b035c5e54cbb843a1ada408c81100c132e61cd8776996f027c04e839b0742127423089fe996b105c659cc610f3d32c63ba86f315ab2b544a44caf88ce128a656c61713e632ae2e08ca981ae178a653c3ad0ee932963dd844d08192bfe3f68afe99471dc4650cb931289327e27f8606993b32544ff4c9b95aa238a64cc77101ae325e4a78ba10bc5325623684a49927035c1a54c918de6323e3cd8c6198c2255a646c2890522189c312815b02be14ec29b8af6919f25444674c8b8ba61912644c79f12aa202c4b18ade975b11145d64c878aee15cc3524c85877a0e42641cb3f0aad2d063eb87db08e22d02640c57909e531fe63d870f0e222c4403a8c7d888a1ec263dc7ad0f5e110c5884c798752011c0994c77836a07042514b118caa2c4263ac46d0fb531ce220836298e31d7c2ff4c6f89c61aa25d9c3a1176531b640089030ce931ae2f28c6991c231864008c5f928e1dc2628cc010ee1232e49988ca9897144c4658805129a1dc2621c6f10d4930fe2778602984b114c3de4c0d972a251a5b9c2d300e92d4e38e8c3690db0f4c3c8436d935221b45b9839b184a30fc3b4898d06e20db45a98c0d13112d4e3b389b10006260462f8b531332170401480250bca237c40588eb126e258c30387570d5e1f0261fc0031302317c1cd8790984b0e6c0018c6113012e4e27f8b77901623ac3034b7390da0e6c4d48003130203ec4b98027004a2ddc5b9875d0ed21d9c3bd877d131a26c418c8371073a26143f389ad134a1ef44b1880b11120d3c20b841d13222e4c4ca804f02a6124c24d840d04fe09f40f582f7047d2dce1cd80fb0052009c012802316e61f9c4d689a5181a26345ee8991063610741a7888b1002231c35e8c50981b0e7461f4b7387362dca5e0c79b174b2d7c4aa4b779352000c4c0898916ee1d9c3be89b1188626925bbc98910da0e6c4d48b730f0a0e6c001898101f625ec4b9802118492dce001898118be1e4a436c9a916ee312c4c480031302009c0128ba5181a1da44c68319069a222c4488801100e21b44738bc10f2e1afc5b98984981b000c4c08c4b13122e9401480230f22185c5e0899511c220044638c0c9783185460b4ba5804e00941e383db131a261418c834d111620044368b7296ef26a46348c4b1312000c4c080fb0fce1f944d689b1134a2ddc5e08029004e008c3c986bd132a2e942d9898d0a2e2f7446389911002222c5ad4c5592b61e6a5e0c027004a1da44c683190e3a2f025d2c027004a0c645d28c5498d3000c1ec898096e7009c0118b7298cf) (ReplayFast.packedGroup 6 0x25644b2890b11f224044b686270cea19c43de87b90302069460c82eb1b8b01ec411892710a607426cccd2f144603ec03e89bb13e6045c2e4860911d623cc4b2890b128a25b46e18a1b013e02743de844d0fce36626e1c09f013a1ef4653844d13f611041da849c9b830cac3b24dbf8e4e359a6dec9490ee136c622983210f7a354c1bb4d2f81f234bc6d3c76b0fc631d2697c5c901f601f44dd81170c26182450388eb12ca2404691cd1f142d242648589089003119c4004ccd8de61e6a470c01b02ea3412400c7e5143636c403f8065142e33343ac875d0f86103420782811a4634bc50982ab0e2e19fc0f58da7143e1e943278a0b0b821dc44a3880111c217846dac4cf0d55369e379879b123324643694d2f999a36c43ae840f14361d643e1840d1a4618e404f809d0dce34bc3b9839b093934be3d28da7143d348e040807f00fa019c032806302f2006400d82ab0aae1b9c3d28660999b36c407c807f00fa019403187df1b6a10342078d2302f234bc00c8ccd0ec9348e31b81751a461d926ddcbb90f4536d650d80f90fbe1f8c6da4db981f60dda6dbc7630aaa2bf4205864a9b6b0cb44fd833313fe0e844dd897f161a1d8c07c806700c6287c3308db50aaa192c3b9840b128e2bf46cec8010de236726dac08100fe1cf26d8c0f9010201fc4dd806700c625fc3d48db10eba1d8c58684010fbe198432585550e7936c63d480f90102019c031842b13f61f9450d86630cc2174c6d887a9143e105c3b589ff07422ef26d8c7df0eca348c00d81750c96105437185589a47020403f89bb12fe2bec39e4cf599760e42666c6e10555202e2e48d2c900716fc3b240f99b36200c50d8dad13fe1f943b38a17199a287c07c8db1089a119c5018321101636bc3cf89fb082e0f346da480b92aa255c4058801112a240c67a8d230f2133d61cd83d919ea0dda6d8cd9b1006286c6d689ff0fca027c04e84a509460e6c1e683d707b227ec4fb89f3063204146d889551016225466b4db38de21a9a6d8c417199a1e7c50f4dad8fca027c04e846d1b330f042524803999a287c6cd8db30ee22524401895b1b3236b44ff4d99942e333450f8d9913e61dc44a2880b11d622544a4880312b6366c04f809d1a5a0e9c08287550b921e7c3cd8377141e105c37886f3089a18c46d84dad813e027423683b51b5936d604f809d093a1f342534d999b66285c07c809d013603bc1e581550c2636626d9cd9b199a287c4fd8771128e20044ab8daf1406119c50b809f013a020403e866b0c621e6c3cf86f10de6105c6d8ca1309461a243e486e69b5f10743cf4dad9a7612726d5c7cf0dcd36a63b88da78de22b526d2cc5b1201368e0828cd69b431bc46c04d9f900236764ab879a999b03e4040807d19992bd60058af5109d366e040807d0cdd36666b88a069b2f2d544aa4d958b661c746c9c7b91b231d1c6c7c9631b1b25944954d8b9afe1e6a6c4c0ef02a9361e5d2879e9b0b1e6c6c1cba50f71360656a87729aff2fb44aa4d7d8e3a359a6bdc633081d35e633a8d778f3e35d65db8902992b027c04e87e3192935ce38b867f0d6935c66ae8d1e96871a445a14d6f866610326b6c0e906cd35ae267852a9ad31b8420a4d6795d61ee26b2caeb19f1358e38a87b89ac3244440189690f71357e68f8bed1201357661187709ab7035c1a64d59844e1ada6abc2270eae1adc4bcc979127135561ba8d5392d234d64a58898997325a464bc94b122130d638286e69673035c403cc970eed1fb604f809d07362d8207cc08100fa19bc03380630cc634d450585c1010201f44dd897f0cd6201c318863301f21d643ae87670f8a1dac3e98a1b0c3a30d465c8945128e2ce4405880111d623843048d1301f603243f680c703b6007a65cc09f013a32e425247ed867e046c2e089b712f625144a389491016200440188eb11c2241430486070bc2344c05284ab00161fac3f6882b01b635460c38674986b046c50d89ff0b8226ec4bf89fb07421dd44a289471672202c40088eb11c2182468980fb0192031c00f81db1aa103e603e80810cd618c450588071a6a26ec4bf80f90ec230d450d861d1aa635541958331003e046459c8775013e027404d839b02960d643f184a69aab286c3b089bb12fe27ec6aa89ff066e007c59c877507361f8c6604d5593f6046c50d8761137625fc1d0877516722c346aa4b398b8225144a3880b100223ac4708b390c0d355650d89fb07420dac2e0807f00ca280c1548775128a354440589371aaa284c38286ec9aab1a1c6694d53900e187408d8a0b1436076c197833513f627fc1d087751aa327fc4fd85c1136e25ec0488945128e25244058801100623ac47089050c12181c2f08d13014a042425580d900161fac3f6884f03a219d261aca0b186a1f843c785c10d7a353e5038d4d942e352e27f8d498b66181c6a3c8eb1a8b202c4808670986b0f6461a4d3780ca25fc0f6821a986b282c4f9861b186a170469b8cac9a8723cc567c90b113903e669a87650cfa01f4040866b0c66282c40385c1013e02744dd897f0fc61a2c346801f01f2286c30e8d41094a129c2368467088227fc50189fb19a633045674d41828e050406340f99416170403e89bb00c625fc6a083d9079a0f0408b80f9018d35063f1809f013a1294253878f089a11b423384410d7e27fc50189fb13ee))) (q (q (ReplayFast.packedGroup 6 0x195c03a4e2f892a121c1c84e2d8b661c5c37987469c570d941b0819b01e938a6235810f07252d165a28e2780621aa2712c9390ead388e287867099a7082c353493792ca24dc6694cad844e32b435a4c278082309a710c02d006217fa70fc31b0632299a70ec4310f61386e4f3808e993b334c64e8d2c92f313fc3ab89790d6920764a8881c9c2b12f42ac4e11954e18445454e0f8eae32743034e0b805a00c43004dd788ce1f7a6a7cb77128920e603d810b1046249c41c4d2f86360d223f6c7e30fd9238e23b83988f13238c26487890c9e282c2e080a1013626ec0408e0b1a9d34860a98155016e0462471ca1709921e243278a0b01f2238c3f087670fb6383c2268b611b5a119c4fd89ff14060c6c69789f30c2e0f645038cf709fe1afc4fb8227073a1aec656cb2f06e9238e3c484c90c9e282c5118a170e3a34844fd87b912d2258c4a5896511c624046568d239a46281a690c7890992193c5058a23142e1c743dc85c1013a026c4b489631296259447188ef1202178c3048675079a032408e80fb029627ca688c11d1a25307e3f08e0c9633256c3d047898f12285a564c6f10f351e2607c87890e3a344470747899a42281c70a8d21140e13fc50f8e1109921e242e9897f13761ad433e8b1912b2255c60f879b1bae38743bd86f10d7e1d943558ac91a6d34867038e109633240c58c8d20983f287c70884c90f1203e47078c1f1baf2c646eb8a071c2f23244a58df3920a347a60fcdf30ba633343cd8a130de21af434486bf140e1aac4fb84ff1c2a1aec11389ff0ed2307c69b87649c2b24344b28acf9202347a3c4ca1f1c2203e404f809d0be6185430889f3140e16cc27f8e150ea21e2470786b5121e25644ab879f1be6105c70c4789813e026c3c487851be6256c4a588c91222145435c8047043a2b3a6f9c79b199a1bc46f98a129c2b38443088a0709fe16cc30a89f30be6287c07c8e1712b2255c70a8e1b0f0a387435a871d1a21387633e8c430f35386e27f8e0f1c361ad270ac90d122625944998901118a23c470a4e1b813e027433e879b0f3e1bc420b86a51c331e2c2534e17918e23b44818e158a2a182c709c1230cf5384603180670cc5345e06b8d169c1f1c5438e8a231c1b1d9c3eb4e0b8d7a14cc29884e30a153826199839899b725fc4dd8cda9c0f184458c4e058f3630f42f04e039296238a567c27d13ed20fe4a5883e91b7236c4b548cd959e2332700c7e50fb537fe3f287909bfb256c6fdc94b119136e62268db89bf3062433a4df78cfe1c9c6ac4df59176227a6f9c6890d4937c600d80bd1a0937be37284149bdb1f8c3ed4deb842e09d26f4c0c302ed379e38b86b49bcb1d941f5c97f13760faa6f1c3330ec9378638a86e89bbf11343dd4ddd817a103a6ecc7171425353659688f09a332e143dc4ced813e02742268ced1a321292676c09f013a33b21f7c7570f720fbc49d4ca1829a27ca61ac32d1841132603180670992198258cc6bd170513262648a16903f133c5cc44c98992288c58c881f141e018c0338c350cb913263f184c898db07b435544c98992286c58c881f141e018c033865d18da285a5c1c0a101362e0a636cc6d144630d638e8c3498db028404d85c90fda1de44a28ca112ca281c47584ef0a5613d43034c358142026c3dc896912ce258c4a5895912ca244447c89011a3e281c277852b09ea1ad433e87510cfe189450985351869132658c881f01f2285c2648a131bb2353433f87170fce1e443eb8a230f7225a44a5891118da34626edc74d1bab24cc4984d4d9bb22c642648a13142e207c507806300ce1e343f08a230cba35346ea8cf89a9b028404d85331a99376658c84c91426285c40f80a10136018c03387670ed2288c4ff87190cfe197467c8969129623244888dd718da14cc61b8a0698db1afc63686b69baf133c2778dc9140d37564b484cf09de252c50388c91b9313fc2d98510899301fc032897f0102019c38286890dd21b9c2ab801d097a132415486a516260cb421b87650ef61eba58cc81f01f201fc0408b191436372439f87e10ece1ebc3c884830fb5372603f80811b912c666e7807f0102372458c4dcf80fe02046e74b998ee230342f04b1980c6019c32e808100fe1cfc39e881f16322e626e9c5c91a952e665038d71142d2c66050809b00ca25fc4dd84ef0d4a1aac29586c11732086c6e984c50bfe2b241af8b189ba726ec040850a9ba30cc43b24b998102019c00e81eb0aae1bb2473c8e717320d2a6e7c6890e79373638e84ff18ca1ee26e5cd4306ed34be1cf8d2e96c3027c04e83cd16c13726382873c9b8f006400e85dc9a5f041406b83191a260ddc686caef11bd0dce1b986ba99830ddc59983749043208403d47ed873633043f689fa903f283c04e809b00c6019c32e86611a1a34bc40f814b0c2618541cd8a07143617246508776903f207c50d86111a9b35345034dc38f1612926a6c5c91a9936f627f8d998c0e23c446dc93312261ad240fc81f144627cc07c8771128a259447585c91a5a369c4ff481f8ede27cc30f850d1b7a252c48289690f7a1ee417585c9136e024433a8671039a306403d881f103a254c4a888d111b636644a3894512b2259447c88eb0c4a181c2af84b30b6a33e429f4d999b8627fc1d387789a5f03ec6978a231b3226dc048811b0b92182447688eb11e6) (ReplayFast.packedGroup 6 0x1d404784ed0b6e14b42d087d91c81392625088b3082e03241a54db3893e39ec13f4b4d8eaa34b245fc953117d2bee74284a0908710c43d747958d8609a630b879684bb013412e89d71416398457d425d8d86185c3ca404d922229ac4cd8e8f009a1d7412e8a9d0ee225344a2893312ca24c4489889511d6210c24d8497081e39dc52c831907422c344598a2f020a0de43608a9b060a1d6430e8ea30d6609a46d98748961b02e40c780f69167013c0a54843922229ac12e8a9d1d1e1dc44a7890b108625144b28895128e2564445804d0eba1d64505899b0d8239dc52c8319074222cc517810506f2087413e8e751d2622de0e4849c91671b04027827f04fa07ec1058215069a0d240648417029610340eb82f7055601d43838e54902710c43f4425d809a1d743ac8e8f122229ac504899913aa1d9c3bd877d15422a6c38e87b912d2259c4a58959111a255c73b8a5904ba0c1424d8e4d11261bc45178e7d0d4d097673b8a59122229ac18c8a0b04ba28bc73f839f1d15097673b89d71336013c0a8889304fe065424c820b01ee006c586404d9d1e2444535804d06220c4c24b8a9b1c92097457d891114d63a3c02683110626125c724825d153a1dc44a7890b108625144b288eb112a253449989131262251c4ac888b1cee29641d083191536126c18283df141226644ea87b70fc62a7c74f8a2f0c3a04141bc837705ce3a9474981cf039a117c45988b712a623fc4098825169a01ec3a485870e9d3a963608ea38d661d3473185a71d4313d429846b38d66183274fca6b14b20c6436089d7009e052c064834d03f609ec11f8e9983e207bc206425d9cee29643608a9b09361f943f388930f262a8454f8a2f04ba3a6413485210d5139263b086890d1a0aac206425d9536097472486f10de61a9c3448a989d331b04504899913aa09ec73ec1fb11df0e7c08283190e3a1ee44b4894b111a2264477893b069a0de41bb860d16b2032c22d850315b52c365868e7d003d39365eb87b89c93041410e825d114a296418c839f06f2367c44b4893809e185c0a9404d922229ac505899b0d8239dc52c8319009a105c218842f093210b454f807509da393418c86c10fca1e4c5508617145e04141cf8b811126087412f83790d5a225c3788e9891270c6413b81fb0692224c44588bb12b223d44b788970c1a1ee4359837897030c6413f827d03f608741a48b8106f101364888a6b1cee296424e81c9009a2a7469ecd3d0ee1227e4828674809b0c64360850d048228244cc89d50fca1e4c5508a9b0c2e28bc082839f009a0de410e827d008a04c4421890b12da2faa026c105112a227c4b288bb120220ec4b7867902621ee471b85ab009a1c947244e4d953a39343b88947128a25644b2888b112a0d2473a81fb043a09fc1bc804f1d2f04145174e9590f634b2749c045009e28bc08283a702613a3e48889d71d261d7474a84971bba3a3a74ac759122229ac73b8a5906321b044eb8a0b13363a5c54f8e95082e10bc216807509da321c35286a90de207ec3ce895b129622341a483a1073e2a74517877d009e14ca749c91114d639dc52c83190d8203ec4eb899b1d3e0c4418984971536377408c81150376070c0278e93153a0e843b9894512ca22541bc821d04f6082c00f868b09c62bec3ef841105561b6c3524e9f922229ac73b8a5906321b0407d89d71d3e2a741d08773128e25144ac8965111622541bc821d04fa39d4027849d036a045a74fc9d71d2e2a7c3f2879315422a6c30b8115022e0cec06081b51842127454c84170de633e474ecba50f392bee57d8aa09d37105c74cc95912ae1e7274bc4311d2b12746ee81b502313a4e30b87929d230b1c2064e8f823206ec2074afb8e3a2bea746c22b0d061ada745ca0b1336105c218842f085a0d2454f807503f613b43ce8e898de21ab25ecc71f0e4201ec5ec845e9d0f15c43894e859ce6103a741c29f08213a06153840c9cff103c739849c9cfb02e42074e7b882e39e60fd83489ceb105c24b8e749cef085c4524e75869207ec13b4ddd86763772739c1b3031a0762736c7510c0d24464888a9a9cc7398c35a491192221dac550871d0ed22bee6b38a9c92230ccc1de8bdd15f62a7450589d7072208d47368aa1043a03ec4888c389c8b105c3ce49119c8a2a6c4b4871d129623bc48886090ea21ada738c67f1c5a243435b4d8d8e8e24366c6890c9cdf098c2524e6d8fca3982735c6c30f2539863ec87db0b46070c0474afb877a2f7407d8afb1c762a22584c9330e2a244c35d4afb9cc22a841de8333072208cc11a821d17ba03ec4eb8a0b13361dc44a3894d128a2564499896512ae244c4758b090376044461884151752007c20b842f085a2a7c3ce807505561bc426f8afb1ccf1b043524b0993ae282c0478e670fbe1c5458486b71cd319fc54c4e678cca1824732c5c9152d398e3a8860a9cc3359c72fc71d153539762d385309cb71d2472cc79d1caf2edc4964e5589da1a92729c21d1ca303ec1c74e4f882a10340c88b0a9c9b0e6c1d08a591c9710ac24e4e4980f620744064e478e0a1ba2722c7e51c872a6c720cbeb154138fe2e9864f0f62322c1cbc64305ae064459f8074871f0e5c3ae838e9c7713fc71d87709c7b1dd471dcd330c1938e64ad89051bf21e7a71bc45b0f7938d66c88ade9c670bec1554e318cb2)) (q (ReplayFast.packedGroup 6 0x217e4a1885e906f250c41b482d928620b2468c95311a121de4a9887690eb254443a486392a2218a414c94b105122ee4ac8e249157256447c48a792b2229a40dc965103522064b288f685db22ec17648239176208a05ac8bb0169216e45d88aa908b22ec4224859921623f242bc90b11e5079e49981e68eaf25043ab484d927e1d5a414c93b0ead209649e875685db220417641e790b2079a411c85b03cd206e42b81e6836321340d840b5905202d203dc82500f5205e411807a80c3206c0304815902a01823fec81700c1002e3fe800a8ff71fec00547f78fee002a3f9c7f300152f6638e8bd8966700dc5994adb80722b6a6f8c5db1be123862ed88e09683010c5a047eb804e1faa73bc6891d0939ce38b8c4097ef11dc5fb479587b61e52449c3db112538a61df8e2897bf0cb45ef430d812e0c320e8c09503a1037601280dc8617025c1854203804e080a102c027040908060138200821700dc085422f807208ba26dc02909b5136601484d889bb00a426e404b8046012a024c023009116d604c85b481b7009406d4e158fce210a6a2c3cd114932061e48e7696c31f9c5b04b49806232022ddc0a10b75142e021850a8a0f010c28345098086142202ac03d00a916f605085bc8b7302842dc40f3805a03ca07ac02d01e903de01680f6862b027c18a4051807a0142029c03d00a50ad615a8b4883b302740ec4113807e044a08bc03f022d045601f8114847b010411e4119807e0462279c03109e508ee020823a847f010411f4239808208e210dc02f0435348604e8e72961b00b45864b758ada38525acc6bf0f251fae3408683001608043f5895110b9252634487070d4d22660278152809b01342338aa1113225245fd4b038aa6190a498c5530dd923265e087bc91332a6c464804d08c229ac2338aa1089a2c0c38e87bf12d2252c44c83d70eb21afc73b879714b23a9c54484ff1a892326026846114d6119c550844d16061c743df896b126624c44b4894b1276232444c83d70eb2275c505846308ca023c2c08a0913322754248877d09261dec73b8a5906322d64660839f145e34840278a890b663aa249cc95912722dd2755c5530dcd25264b4894b12921dc454e4b039d562a74026846715421184535844d16063ac2755ceab1d670f5c61c4eb197122a6a755c04d1d562a742338aa11d5f113461d4ead8aa61692755c04d091a12442308a6b08ce2a84231844d13ae1f9c54d8a9f0e3a1eec4b4896b129624cc44c88c912621afc73b879314b23a9c54485b31c5a2a643448ea98e8e1bc435286a7099e082c28b823f008a09f2753c3190c2e28bc752c39f1641247e499891e9b7736ec3ba4ea3809e055274fc21504fd3a4e5af8cf896070e6c1d08b02911b252c446491b92b2246a747c18d09413a2e3b387d89d13138c2664e858e0e1b9c2b686a49cff06fc2074e7d95ca1eba73dc29f0819207640e807a9ceb0b2c1554e6d89fe398a026c04d1535398628a85170956137272ec4250f3d0ba617582e906e9034e06984250695396622c8b069033018447f88189c9317243034bf592960e845fa4e418de21aaa6d9c4ff0fdf39b435a404d8fde2a740268d711511364e379879c8fdf1fbc54d4b039cee29623f7cb0315421fbc38e86bf009a2a2427f87591a8b16cc3dc8c5912d21bc44a588c90d4a133c28847ef87ae1fbc61c4c598b66364a5c0c9311266241a581c6bf0fde0f5c3b3878e92c724ac67847ef809a2a243f28aa1153616cc3f787b91a8a258a57dc319020a0e7c1bc8d430c19255e5db88ec922739643a3491199f223ae5d28ccc912b03ec1bc47ef8fca397c55046b38fde002a026c04d0736244453583d7153a0f2452c83190ee625144b2889507aa28bc082837911d6187435983190ee625144b28895020a0ddc1bc86c111d625244a58905129a24cc4898a091332275473184f50a02140c69685cd15b606a46d98e5d0cf123be185806116062212460cc590819222e4a188c084bb0b8416f8374809b24445358a0b133601343608e7714b20c6412e8a2f073e2e0418283131536255c3ac88ef153a1ddc4a3895911162bec20b842f069201d40fd84ed0d512bee4888a6b04ba28bc0828e7714b20e7c18c804d0d822e0418283131536255c4778a9d0eee25144b2889506f208743ae87590622282c4cd84a1081e10340e4818d1b6601d413d84ed04161a9438382aa91df1d745178a0913322754505899b0ece2a8438e8afb085e01d44778e4d09da07ec7444957922229ac73b8a5904ba28bc1cf83190d82013461c8a9d0eee251c4ac8957111639046d981c91d161282720c25d145e013461c8a9d122229ac73b8a59073e1ddc0828319128a259444a837911d62534499891312622e0454d8305187218747524b81922229ac73b8a5904ba28bc1cf81050d820134505899b093e129420b842f085a072403a84ed170236cc54e8c390eb21d7435286a91ce60764383820b082a02241554db38eee301c749425d922229ac73b8a5906321b040268a0b1336013c12e87590eba1e5454e83a10eee251c4ac888b1b660c441898e4100ea13b435286a90e0e07ec10582ab0692105c2064e41885e075c250425d93360134027891114d639dc52c83190d82275c5058c39153a0e843bb8947129225644a5888b12d236cc18883131536097472481d703aa) (ReplayFast.packedGroup 6 0x3d8e54b8a991ec317241f74f5d9eb63d7418d8a9715463d7e2e083ee9ebb0c6c7ad85c907de29246a9805914dd3d6e34487050f5a1ebc35285791ea3067c32e4d498d7a3d6c52c8f5114be295c2e08d489eb71af479d8a9715162a947acc5c11b993d5e43d87b89e77172418d86bd0ede3cec303860906da3d5a79dc8ed10ae2e544b687b90e3a3cec6548a9a9eaf172401d84ff15122a3c38e87b912d225b4701882912123c7a79dc85718b625b448087bd0f723cb422b84550e3a2a6c4f08efe933f3cec4cf8aa914c6293c55f85c91eab3cbc7a9c05914ea354e6128453073a089c6a94f2f8d7a283e55b8dcd1525267e4cf8aab0b923cfc2e480591e5e29dc33f8c9d147618545074f3f8d7a2ae46a58a94959f316c567499f933e3cfc52d4d539aa63bca79fc5c91e7d3d4635e84ff14ad3cfe4fd898b1e56297479f805914a60c841f74f3f8d7a297c52b87191c2319fc6de4a0f87b21e5a02cc76900b1267e18d8f3f141e267c7958aa3198e25a464b83ef0ea238427a6c45306ed38463938f510d6a283c3b784f509fe2a2c7088f4c9ea31af435a84ff15150fbe33f872707dd3d164b387b89e7f3d1479f4f4f9a5a29c27a2c67f1e893d362778f4c9e7f3cfc2e48beb12d2318c30384f509fe3d243088e0709de1af47a6c7970a5e0f640284f49951a265c5038f2a9e8b172418d88bb12ce1ee4393871d1e7f2ab450b89a71e553cee79d8aa914c62aec5278abf0b920c6c1d58775128e251445d8b5f1e913cee79d8a6514c2262c4fd8f2b1b7e297279dcf3b157a2aac2e4831b14a20eac3ba8947117619fc7974f3b9e8a3cec4c389f71e5619fc5244f3b9e8a3cfc4b48c011e7a19fc79d4f4b8baa13a42664f3f9e7e3d261d587b90ea21dd44a28c5b0d5e181a7a2c31b1e8a293452385c91e8f22ec62f4f4586363d1445d85c9133e283c55383ab0eea25145af87b91e561c9c5514f45928e259c79e8f3f9e7e1ee27a1c45708aa2c1a7a0c76107253cfe3938f3a9e7b0eac3b94f3b9356286c7958aae9e73047433a4f338ed23cca79bc3211e113cd63b486151e670f1c3c84f3182be2bda78ac6151e293cbe4d98a231e562aca796c099012a19e2795cf110cb2195c794cae51e4f2eb43d74f25941e005c009801511f13c8e1d5831b0b821dd44a38945129e2e5445d8c5b1e4324243038f1f9e1e19c278ec4db0016230a787c4b70bc61784068850f0aca3c3a78dc39d163d3c666fa83749e2f0c6c45d4f1587b21e42789c7670fb506060d380ad03020582788c7ad0f6211145724f0f89b622f43418afe9e1b0cd411c4f0b984a3c2645d89669067069c0ad815f03a220cc0854f0783a23c163fe885291ab074429f88d510a53c0e3f988d29e03213c0e84eff8b8619c433a8c19102e214c0e88181030e189c2f18e0311f53bf62e486089df725a46008ef98ee63bde77b83a50756294a77bca3d074228fa77ac3e50c4d3bce19083749de30a643754eef8b2a167c2984eed854e393a775c9a913ca286455a8a370cea19c40e781cd1dd316c42d58b069dcf03c4772c43f06c53b8e082860c9dc33b8451f83af14513b861d383a514493b7e0df81789dbb0ebc023825a9db706e40ec4ed989e21aaa76bc2fb05fe07e276ac08d0b363b4e377897305513b462cf859b09993b3e03680690cc2382a766c083010e19aa765ca351c5a28b2764c1c3022d3b1e2ca85ba9d8b167c2854ceb8cfe33aa761cc2514e233e45374ec18e2e1b4275fc1bf02ed389e0178e269d7b16cc02385149d77022439f4eb98b461cfc75bc0890cdd3ad6017802d06c93ac6348866d865e1d92334c66d011619a2754c087010619ba753c5d50d1e1d92742c1c3022538966a183789753070c08c4055813601525c0c00d001e0cf24f7c01905ee0aa4032801293d728c40828a6c93cf1a3c348801e93c7277c33085fa93bf17fc0ce85fa93b70cc42eb8764938703e432689c293af0c5416882c50dd1274e569879c939f0cf401f8041071d272e017802d06d1271e45d86b90c0b18141bc496583d625924e1c6310ca225cc03a49bf992e318c27f86070c1a1d4407d86b9043a089c1c78a709377069c40e49b98d12174c27489778aaa13324b9c6e705961bba4b2c2c704352566566868909e2155c37349538cee2e043a7401f934e007a4a5c99b1295250e4c78942928326bc4a0493f935624fa49ec9b3127924ee4d1893a9267265c49949279316249a485c983121523fe4c388fe91fb264c47e48f9933e23e24a8c4611751023e4bf808e91ef25fc47b48f392fa23ca01ec02b007900ce4ba80329173008445c405580560152028c02b00a1014e01580528097024c025404981260122025c0350095012601a8048811f25dc0474017802e023a00ac015011d004e009808e803f278c00f494b93ae007a4a1c9cb003d25064f5801e927f279c00f493d93de007a49dc9df003d24ce4e9801e924f271c00f490b937e007a47fc9c3003d23f64e7801e91f3276c00f48f79376007a479c9b9003d0216042801e8107020c00f40438086007a020c041003d00f601e801e806700cc00f48b992e6007a043c087003d00fe01f801e80c322e4030400b9172002a42ac8b910a920c645c883080f723fc03d47fb91fe1fea40bc927102d1ff649387fc8fef249c3fb48d5924e23523f9c9430fe5)))) (q (q (q (ReplayFast.packedGroup 6 0x174c6764bfd97fa298a7edcee90ce13f6652e871914bd3d5638e8a5e9a371ec43d7871116212ff64fd898b18fd26be40e8ad7135e31e440349af81aa033426ac81109aa1aca420c9af17fa293c55f8d1b14723d5455d80d707520c6c420834b11122d7c7ce4fd3995231e62e285c70d65210606b8417108231e453a85c11d2a1ef26edc6890d4d31e61e080590d7a2a4c55b85b30e3a1eec4b4896b107e375463c8fd30e992106226845314ea0f0402c849f09421af418281c915262adc63c85b30e3a376c4204fd383920c142534f5581ae0ea44d68a1d13d20c6c6538947128a304c5af8b531ece0d340fe8fd29e5f07bc1544d1b949e346c1d58abb073a29d402c85c11e5d346e5278d1b157617047aa4fd5820e2bfa68dca1d0eea251c60989e902362d4c4a78909128a2d7c7f24bfd935e143c5fe8d1a9f73185c7dc4fbd91ce344a7cfc335066e24f25fecfbd1f3e29345fe8d669f3f3f547de83ab1f3d3f567de831b1faa3f747cf8775128e25144a78c1316be24245a9834d01ae3f647ed8fe597d23f8e22b84551f8b3f147f0c1d10ce93f7e38e8ab49fbb009c0fe81ff1f3e1dd44a3894518262d7c5a98fd91fb63f4e5f4845708aa30243ba8947172a3f4a7edc975136e31fa7ecc97d012231fa7ebc4b111753e7e4d58f9e9fab29345fe8c109fa72074410881109aa1fcc7e8c5c701a2201a26ac5c509aa17827e7cc01115136d62f0867d1b693f16427881d1f8330643384fbd86363ef47e287891f821eb27e2c31b1f7a3f043d787ad08863f127e6cfc702953ef63dc896918c6380c2e08bd51f793f2e4c78983132e185c5c54fc99a921ee27e3c0fb1f5d3f165888fc38e3a269a7e0cfbf18fe1c1450b871914253efe38289a30e32269a7dec607007635227ddc3d9078228a27dcc6bd0f1931f632a8c7c9f6f3cb47dacf070ce93ece3a48747060e3ba27d8c691053a1ba25fec98713ee292c38c8bfc9f5f17043044fad8b8220a25fecf2914912d4e18d841b01b20d2a4d7c50f16a62ff44d78abe9f5706e42514fa9802e004c0204fa78696060c1f94fa5963e29d27d0c683117526be55d8a9f149e0eac3b9894516be1ef422a84570f72251c6098f8d129e24244a688cb1baa229c3108a1d13d20c6c4d78fa106920d2c0fe8fa50e4e21dc6048ad690ef015c43b829507ea029c0b14fa58f7a115422b87b9143a27a40c181870e4e0fd433b8295183221dc56b4fa18f7a115422b841708363e824d7c7150ba6287c4d781fb069a03243938ab10d12259437786e90a9a1c2435180750ca218027d0c7bd089a1ee460489ad143a27a456b881d160a213c3938ab10d123e8435586f10cea2adc0e485b109460c143a74fa19f422a7a7d1c6890e121aaa7d0c4cf09de19d454981d11f3716b47ccc0470a2d2ff65fe8d1b9366288c63f4bfd9f36174c3278e0b1f322ff41d58f9e97fb2ff432787ad0ba6382c63f87051a36284a5fec64f0ba6382c4b48bfd1f3f286c63f4f998c9e1ec43d685d31c160f7c4fb8ced872e11145d68b3f0af619247cc860096a7143c6768abf149e2d4c7cec7b91ea71c7455b4b5392d2325c7aa87511ea61af455b8b53152533b66768a231c7e2a82676cced1f350e5e3d887ad072e19127cdc99b141631fa794cf110ca619547944ced863633b471fc64f0f621eb416b85d31c1638fc382870f00ea06440cd86490c023e3e2cd8b7499db193c3d884171b36322c67681570f7a3e3c1f94f9981723afa7cbc6bd1f2b295c68f8a5e9f2719fc69f4f918e322b7a7c7c85b12dd3e361d58f6786363d9a7c5c5ad0a2d3e2638e8ade9f0f12c426d4cdd83fa07fc66e4f85973617a27c1c5c306360ea406b8ca911be23a444088090c4e0f941a54b9d8752035c5ce8ca89f0317142e38afe9eff347c51a4af595ea07427bec7270f753dee2e887f29ef3114c67d4f778ee62e165c28c249eeb1a147b9c5cf11753dc60e8867a9edf08941108ad89edb1c443d74f6b8b5a19c27b4c6a90d4a0b5410d4f67883207fc1a44c838e0a320c71887ac9e7f17442e7815d15b13cee01c831b171a088412187f31a5e106c40a4f23878229a2790caad0b662a32641c7110d121ebc16982c90d561ba437684e90b3a320a4cfc8290c4a189c1f786810abe160c0ad853f119e2042287c99f0a1e2a7c5548a6313d228744d68a4f157e170418d8d490f7a309422b845514ea3c8455d83ab0eea251c4a78b951212178c06b8efe9e433cec02c4d498b8225a44b68e0318c63c84414450f8a1e352455e89b113da29445508f2314c935262878f3f14c236fc6b38a5d0e2a352279fc31b1e7e2a5c55385c10ee2251c4a288bb18b62d7c7b2c6071ec71abc3dc4f3f863617247b287bd0f72115c22a871507de35247b189dd14223cfc5574f658b9225a44b68e0318c6300441489090c0e18243b8803b06da3c7c54e4f5d99f22a6a79fc771129e32644848efe9a931a2438286e70f5a1ebc59f8f508a1f143c5508a650b820c6c79f8f5b156619fc70788bb1a7e13d427f88ed1206237c54a86090ce219d42f185e10b4e047426785290c2e28ea418c8a911f632341f8450f9a923d6c7ae8a5d14b2296c2e08f6512d2259c4b68e0318c622ac48485e30bc2181c30486250c4e19c433a80a5095614dc0ad850f023a136c06d883111853d96612805914a5) (ReplayFast.packedGroup 6 0x402633a8125824a3bf27eec9c113ea0e6c1d68840937b0e6c2e18ca9108120ae2878ff109aa0ea41ce839b056e143c41585df1fba26f46d7895f121225545af845508ae11343cc83df1e5a21027eec4d507360eac1d4850f08aa115c22683df0f32279450c90189057115422b844d07be1e646d7895b12aa257c4408b5f121220ac3dc8fdd141227544204fdd9c06115c18d85c310521894313858b0d9e12e40ad88d58bc219d4338856511a920ae4ec8a0d1081135615b831b0a1e107426a89f5130a27045238ff11b5e115c229845512b625544af8a3f111a318c600888116be2424697834b0f721dd4526882b148a3cd45128675023a3bf2415c5c301a220a431281e11055135615b850f1fe23e9c26a8fdd08aa114c22b831b083a2e346978f67069607f48048daf12b625544af8c6311022d7c48490172056032c79686752062047401d860ca02f36bc4af890912aa2d7c2ef89bd1e033cb47e08675103a061c780500988a627645068a6d201e3cd48048a309fbb11542298457089a0c6c20e879907be3f746d7895b12aa257c4468c0111022d7c4848b8d1a5e3d9c1a581fd0ee6279450c90172056032c818cfc10ce22b5c58286b30abe173c312501794e628644f28a37077e21027eed023154d13567f884d51b5e25545af89b59cbe1ee226ac31b083a36bc4ad895512be22344408b5f12122e346978b531ece0d2c0fe80d109aa170c3dc86251052162c36784b91fba002e29f88d700c226d40054fdd8abe19c226ac0d11b5e257c484895516be256c701845508ae276450684d49057162c25c8ad8856f3f7415b8a51154220ac800c39d07560ea453b8abd1e6a28ea415cfdd056e2a842e98a510c42143c818882b1f4f20244b08dae9f3706ac05681629057408c55e8fa7144227b44d8831b083a34bc7b3834b03fa36bc4ad89551a6a37ec2c783f307e2029c4158f9b10323fe4800887d00ee405a415c0a7154228ec06e86151e6620ac53b884706ee06ac0b150319fba0adc55085d314a2188418d850f083a408c55e8daf12b625544468d351bf6163c1a580c9207228ec7cd902b063622341a58a3b0196294469781fd1ece28844f689b12062206480083f510fa0b9480bc2950d0a405a7cdc0c915423e6c3088a95008e16b481dc4ff0a293e6e2ff84cf09de3e6c54a503994a218542ff8f3309de29dc02a83d902a203ec66b503785ce0b8412c50358b5213ec28a5033835e06a40985031835a3fe25b5cb6b06950ade28782b71fe140be00a88fea05b005449f4fa7863610747d35027976626327d3ce5d12b62554446858f1f4d394e80d896697d30eac5f442b79fba1884287845708a611547298a45147e2ff4526876907821e4478a8611144a290c15b90271cba073c814c95f121219d2813c9c113ea40a456b8985063610746d7895b12ba257c4468c631baa24247b58b05204e40b41a782bb19de292a816c12109fe1832814c4fb0b521cbc3dc89691bf6318c093c515024e183215bc9c113ea0c6c20e9029102e01ec4258861056e40ae069888d1c710ade18d841d1b5e256c4aa888d0b1e34bc1a580cb02c60fd40ef82b7040140a627d85a90e5e1ee44b4888d1bf6318c1a58515023e1832813c6ff1495409630686070162042a811c775128e406e5db8dae9ca73f742878e532036408c22983a9137a0e6c22a8457089a1e641ef902513fa4062812c453137a115422b844d0f320f7c5c5861513e24062811ce5307520e6c5048453137a115422b844d0f320f7c80c5021960a3f0456b501f8d121aaa80ec727155d406e28783df1fba394c1d583a9143227941cd845508ae11343cc90199b5e25544af8b5f12122102805c1d10b5219e2729ce53201540563b48c329ca7114c2269015012a024c04b8a0913fa0f043b48f1513e23cb4482883f10de04c47298258a02b114c2268621201e20fc4379015201200dc01a8039139204c41e081c9094a0c1412c5009883a0c6c446834b01a634bc0fe8f671b5e25544af858f16be242480450178b9620a280ac88d083a0c6c1a584530c4236bc4af8909137a35446d7895f121225545af858f08aa115c7e0841d111a34bc0fe831b06963d9c40b8ad7105e21dc06e80ab202719fc4145011807600dc3064023804a008c001812e937b27544e48f351379403e4ad8daea01736bc4ad8c0120161dcc50c500b9b5e256c446895f121225545af858f1802402a806c4ef0d59402e20e831b069635443ba841d1a5e07f418d834b1ece18844f2900988aa115c18d841d1f822b5c6638876a00f02ac0528608a00b145c5024e3d807600dc71e89e4a00713bc2fd50019a5e3d9c7ffc1fd15ed3ff62e680ad0c113fee27485fa9ff30c6c7b3834b0ffa029c42581629fef2dac7c64ff5835219d27f9cdaf12b630044468e03144227b44d8831b083a1dd46978b531ece0d2c55e81fb03fa03442e08d251052133c258867d0d522bfc35e881109ae2a527f8cdaf1fdf2f8c4aa4fed8b8e03442f14fdd9fba143a7f5cb2d10493fa63c88fe78d7a186a7f2c58d0c0d31966328c089fbb36bc4ad8e0317aa25544af890912b6318c701831b0b82182433886071a7e00dc7874bfd98c236ba420c6750f7219c40e485870942129440e82cf109e112c0bf81d089ab3f0440e84d515ad143e287884117f933b632787ad0f62)) (q (ReplayFast.packedGroup 6 0x25b44848969111a0c6c20d8d51069501de01a8aeb0c4229341d48969111a3d9c65f811b0ba6193c705896d121225ac6ea8967114e01dc55a8f671432279450d89a906361c747b88fb30de21ecc20b8bad07e615747fc4077823601dc7754f7188aa3baa79fc5af0dea1d1a77fc3351c7b1a443b24b37866a2cda60dc15b0c4d00d63dc80351fbd214e29f862c806b00d43f482b68e5b011c28940358f7200d47b8458d837e192201ac0350b1a214c01a858d0f7a27841d5845508ae3cf44a3894f1826242477f85ad9e5a3f122c6c3ab0f7a1154653850f128e253c60988ab12122e3c65f8f2d17d627842c68aa518123f7458286710abe189431483e51e7e07f4697458d8c9e329c4a78909128a316c4a38c1307561ef43dc831b0b5a16343968c1b0c1a04741a584171fa62ab22d6c64f0ba6329c4a789091e5a0eac4a38c13197e2e3c4a688cb0a1e046c7ee8b051c7a2a3c30f85ad0bf6133c7cc4e3d9fba193c2e983ab194e251c6098b8f128a316c48d811b063613bc30080c91f060d2c1a68649082e0f8c0fe85350f663f4c71e86f10c122ab43a886d49c7b03fc35985cb117612dc3034853875638f43b98947129e304c4848f8d1e5a2e3c4294ff7846e0e427c1c18f017203ca77fc7bd08aa115c18d8ff69847063c30049c18b6621c63a3874d057e0c2a142c71d0e8d0176438838e806b0c6c02e87bd0f72115c22a803513ea27045238a4d148a170c5258cf90e463f744688c991dfd00d63de845508ae308c1d482850f7a3e0c01a8aa690a71ef422a84570f721c8c40b885306363e547fbcf0108360d2a77fc5c31dfe24144818e03105222ac2f086250962158429f4fd38e0a1eca01ac7bd08aa115c01a4f9583a23ba433c4b9d8e3a27822c7c773128a2bbc67d405d8c420c6c7ca87bd08ae115402e89f5130a27045268a45075a329c06b8947129e292c609890916a60d2c33884191dd101763de845508ae0ea402e8285933228244ea8a9d194e143c4a3894f1536304c4848163997e3f6a02ec3a90f7a115422b87b90636035c7fb80351352279455a87231fba015c7e9841903fe3d9c5ce88890b8e31e42c7828507ea01740b14fd393ca26a41d480d702363bac4828e03111a3f4c80cc1fd069900d61d480d71fee329c01a894f12123f02800c7050d5532fe18d841b197d3fde04c8095012619ec099883f120926be12486ba806b035c1d4831b194e143c4a3894f172a304c6028b8f069a07f44d78037006a04ba7cacc230f723dc638e8a4a98471ee472f8f711432308c7964f718f723f7c3de845508ae0eac287882b1e7a251c4a78c1312122e3c7e286750ce2074442889e10b622c12611cc231e7920ae1d58775166a2d4a287c3ab1fed0ec659686ba856f0adc2878a650762296451e882b1ee225a44b3896d1a6a24247ca4fdd88ae115456b4f95976e1e7c3cd8417083e10847ee8675039240047ca8a530642405e1d18b209f2b1da41e087910c223e52800c44d08a612841e08a529fbb27e44c48a271e6a294c1908453044e0df40848f978cea19c40e885671e093dc615b8f4d9e9a299260ccc190b1a14527a6cf550f713c1e1908f4c90570adc4158af392d230043b88a6090570adc530850f14ca27e44e28989147a20ac1d78775128e253c6008bb7121238e4450c7bd08aa115c3cf879b0ce23f0420f8567160d20ae5308c61105521063099002905729844fc89c513121e7c3cd841f08421ef422b84551aba20aa26ac22715e50ec651e84d5202e29841d883a314a62104800896c9083405c5308a3d09aa0ec4420895f12120e8c7cb8a529083405c5308fdd0f790ec680b84d513f226241d88a53108225a44b3896d1c06318c5db89090f3e1e6c20f84210b82349430486750ad20424783484189aa405c1d88c2514a50ec653089f913120dac42087bd12ce2edc3cf879b083e10841d88f71160a2282420c79907be113422b84551fba25544af8b5f1212210280bc4d5147a0ebc61d8c6108aa115c4fc89c513121e7c3cd841f0842314448289691055135626a8a61202e3fbc51e84d514c2405c4fc89c513121e7c3cd841f084240643de896912da380c69a89090cea19c42b388111f2e294c19083771de6047410f8f810bc527ee4fd8013002e005449350198f3e108420f879b202e27e44c485c10f7a25a44b68e0318c6242469286090cea15a43fe8853034e074280bc45314a63f744af900192123e5e7cb805890830f044fc89c510813f762298a530782115422b844d13f227144c4879f0f36105c20f8421094207247b88b0515ae19d44808b5f18113dc637e8a5e89ab1dd44a38945129e2edc5af89090f3e1e6c7e0841f084213543de482b9f822074810884f0ace3dc226ac9f9138a262422b845515ae2c1425cc5670ce10ade28782b709aa294425c8aa12002294425c8aa11b5e257c484895b1802318c69a888d15560c6c20e834b01921dd455e882b14763f747f9c80b14ed3f7602c86bd137b2a5446acd1f157120ae81c875b1e2912e66d7895f12122554440895b1c062aac4f689b106363fcc2e183a910521894313815b02be057425c86750ce207442c1884f11aa1a1c57f44d5856e0f7c287879909aa20ac4fa89c1148e3fc46d7844d08ae114c22a895b12aa257c51f8e0318c62d7c48489bd148a3f745268f35144a) (ReplayFast.packedGroup 6 0x297c38e8a64a093114c5c450478a1e2984822ca65208735f452f50418d06088435b503f97de1dd27c9c6451dd73e0c300450f804e143c5288f3d157a3bac55c839d14ee1da41cd83a9147630647c950399f3e1d92775cfa720722a845288daf12b62d4c7b3841d0636257c4848c63136a28844d88eeb157140e681c8a50a07b40a46d7503995723cf455e8b5b03f6107418d834b019231c47c9c867152931c630886bd09de31c43544f3d8756408a287c027056e2afc3f3850e9aa313fc2884c938b82327a3d3c31b1f25143e3d3850e985f16c42b487468a1f009c287482b8b861782287cab914a22af45508f3d128a251c609894f121230bc62d882b0a1e28844d88eea985f20ac1d58a2113da26c418d80d7069a2ae46a88c98933f13dc81547a7804e2af455f87a7004e294455c8a3b133e0eac3b9894718263e344a78909115625140138aab18b62ae451089b10b92306c7828608933f0eac3b9894d165a251c6098a2313660c6c4cf864f0ba6105c5d6834b09e20324300499f8c9e288c4d98fd30f662acc387871100ea03b461786131ce62a523d3c027157a29441d58ab90ee62534465894718262afc18d82b7133e324c20b87a90f4e0d241a581fb01921aac3af86009927009c5288ab9157a0eac3b9894d128e304c65f8f8d129e24246ea8c93136228844a78909128e304c65f831b0ce216ac2d8806111ae251462d8947115617243038d3f0c4a12dc33f853e99272afc555864f1fa61ecc55986f119263f8e0e686749927294451089ed1362324a4cfc4cf09de267c54a4c938e2e3eca617c5d30c9e17f260cc617185d01de5db8896804f009c03b8a4b173b35fc6d7403586161d32013c077006a009c7f84ad38d4e1aac35e84f2936b0ea4649424d95a60d2a013d039207a36bc4aa8b5f0f722e746d7895f12123cb44aa8b5f0f720c6c20e895b111a009c6fd8e03136a3f8c02f80d9069e09340fe8c19207e3f047ee503f9c0622fc63c88291f0e179a60ccc190bc631e47ee503d9b5e257c484895516be1ee44ad8b9d083a0c6c446834b08aa115c7805039883a0c6c1d48daf12b625544468b5f06961ee406b8e5e91b71cbc27e88db181140ae2e58606a01f0c2437f8748804f0094013834e9ff31bf43a34f9d812e1d327c5cc630c1d3c6e2298ff090cf347c6ba8dae89a336bc6ba8670806b00d403b84d11ca6219a6a9c0991dd126fe62d88c490cf30947dd87b90e3a28d43de844d10ce2a3c4df900e90cf309453887690c2a30ba268c0771ca61ee45ce803500ee1ee438e87b9184a1ef418d83a9083a269450a8a710ed20f046198a8f008e403c4468dfb16b60d2c60c81fd01963f743598f1b09a23e2a03bc035056e01dc3f38a4e80ef00d415b80770fce2a7c55b8f9d12da24244338a391ff20f6430b8d5314ea1da461748778b82181a433c96d121225ac6ea8969111a380c4d68a1d13d20c6c1d480d7197e0d340fd85e9099e3544414867d0d561aa437886bd15260a162d9828482c716cc3a6407782c621dc5548035056e2adc8158a390c2a0f6481c896912da318c484807700aa2a4c2d985c90c1219e407d886680ef00d443b8077056d40e643b8f9ca0632204480502b956e3e744b48dfb00ee2a4c80ac0471f4b16cc81d40779aa629d403b90149e370ea465f8f671609338e2c985b882c700d418d816310ee338c4b4896d1a6a24247d28a3907b240ac78d8a74a0572adc3b4902a9f4b0c6c1d48fa5156e1da41e0902b98663fe668f8a929f2b13d42664ce39ea61eea43bc0350fce0ada125c41719c61d220b1c035056e113422b845308aa3fe44b4896b12da22346ea890902c61f9c53a8769156e1c74125839b063621dc20d902b069d092e1cd824b1f2921de1cd9031063621da818c3091f2b3e543a64877875228e430a89ad143a27a41cd8ee90e9a19dc182824b0392127420b834f1866032402a815482c70adc01a8ff912da24244b58dd512ce229c4b4888d08a61f9c03b8ab708a629d43b48a1d13d20c6c22a8457089a18840b1871d10ee106c1a5902b830e19dc7cac5b3205521de7b3831b171a3ba47ca8fb30e9a19dc428830503922c1424e86f5082e0d2c69781fd10ed058e50e89e91ece0c6c5c6845508ae058a815cc331525408630890029ff31ee43f38f528b1b1634321407787821f9c53a403580ee394c01a4077806a01dc5758a9d063627944d48d489f8b1aac4b286ec9ee3138c3624eeb9e0a3eba6a8ccdd187f16c43384af58bb60cdc3b2499f8b663e6203bc03512d637544b4888d063601dc6a88a4d157626ac50d8aa71dd628dc55a899f0e3a0acc20c81ff061238c41a7874d019216cc5488613187d267e50c89e5135217244b6890912ce22ac4b488bb1836189c4cf86830d02057c0ae8af50ced3c1633a8671034e07442d88f049dd72a9c526831b12d222341d48cbf1ece2ad438e8ab5143227944d4896b1baa25a463189670b92182445d80ff0d061a047758aff060e20442d8874c9dd7046c4b689091dd53546575803480ef00d44b48c0100ee293c79e8aba80ef00d45758a4d156a01dc51b864f0ba625ac6ea8969192e1c746a88841152216cc27f874d048e1aea6a8ca37143227944d485d310822a442d984ff12d222347b3896d121225ac6ea8c631aa23dc433c81a70c193dc67cb8fb29aa3))) (q (q (ReplayFast.packedGroup 6 0x3c00890e7128243b419689270fc21d743c883530c2218544cb890b09fe2bec1138c39130d0d4e3ae806900da197433286670c66023c23c87d908620bec208405d801a003c00890e712821f843ae90db0fb21c5467f90ed062e1d8c034806d06a6199c0e188f90cba172471086110c2a265c4858c9f11ea37d402e898f1702431c082839b07a20de4878c22711fd01764cb8c9f11e22cb427f805d0ec243be3c58e2686a70044006800f19fe439c4a090ed1d8a1f843ae90db0fb2168c18b8031005601b4047866b0e6e0bfc32785b91346266c33f85c106a622ec70788ed09fe3ebc49980fb0a5a14ac3c5838ea1b70034007801121ce436c4a050ed8eba1f843ed90db88ce11b41a9cb8106a6436a875c7e50fad43a63ae8e0188ce3802873ccff00d201b43cc87630cc6388486cc611002200340078615121643644cb50e59aea347a871c6b902063dba86cc76100620044007800d005e1aa435f88ff003e13fc0238fcb8b66385c28a4cff8ec200c4008800f001a00bc7e5894119fe0cac199892713261aa435e801f10ce265a67fc98f0ec6382c4cd800d001e00447e589410ec225d4018802f19fe1f944d9801f21b24386720879aa1b317044ad895512be380c6318b5f1212344c6968e370f721c947804cff8ec6382c4cd800d001e00447e589410eba436420b8cff13160f343c786bd132e1e7c86fc95b21bb17046318c9e9cb334fc4aa4cff8ec6382c4cd800d001e00447e5894121b2105c4c7833f067a10041fc8e59136633fc1ec90cb121539663cf90cb12b6260c6318fc71cb133fe4c787631c16266c3ae802d00560044036800d0fb61f645d485a32196260c0a581d5011e19ac39b8cfea1b3263c3ae802d00560044007800d21b6249c19e90d91366119c3ed87d91752168c865898307b2052c24f81d505ea023a86dc3cd139543664c7800f001a0cfc19e90cb13060f6472c8119036a119425050cb8b8234b458d8ca89cb317043ae897d12ea00b4015802107b21e440a586170392265c33a8905120624047018c63176e2d7c2f086070f3e1e6c72e87bd1c6e135c27d82c31cb13f2e7e587e7219543360e486749f971d8c705800f001a004419589270666264c86689b30fce01645c58fcb0c361b0c0134fcb8fce1eb486689b30ec6382c4cd836b0b82046c7e590d79f7e1c1470889a2a1ab19fc6cc50cf8b361922866c7631c161d743f090cd1b4e0f04236805917161f642d190cf21a2043c09d808f21a70bd425250d1805a00ac1c7814b05fe075404750cf878201ac034800d1d0a3b6c30d838f094a1b0c17f8314a19b1f84865d0c90f610d4e5c08353218d4326007800d088210c419e50c7970211044e550c592fe0044007800d020a0ddc44e88571a5a3ebc2e4894b1c7e23e2861c7090e0e01d2860c2270d020de408387f2a17f03bc1b150bd882e0d9a85dc60b2173353435c50b789fe011c35c90b590e614524dfc4ff008e21fc4df8514a16713142c9850aa16314042818ad8a15f111c224807496a31ebc3d6844708922d425b9c7af0f5a1a9c0cf8b72a15b22ec47650a38b8632a2686c16d0c9123366868a9509fe428c267876914ee0c641cd83d907ae28ec5288105044e011c1bc88cd0a25343685184cf0ed229dc18c839b09de2a842e083d907ae28ec528810501ae089c1bc8d0d0bc92c664148b18a157170406b88e70bc942a625d850aa1470f6485150a7921e1ada851c75b0f0628ec851876914ee041418c839b214e22245778379044e0f5c52850a78ed229dc18c87810eb20e6c1a681fb0d51429620782c90829428e06480d70bfe2a82850c375035e2f6284fc74711b21dca171c2e303c60a4a84ec84908260be473a509b842e1a9a84cc7530691425e23b840c89b3158426c5095842e1c24383836106ca066c03a509387760e425cdc41d06962e6c2f1509187962292173c37705ce0de227bc5cb09ee182a847c0cb063e0d2a5e6c5fd0bfe067c5e64b4b9dce2d2a846c6c1009e14ba580c67f16013b4e3b08ed2a117005400b803ea113172464f5087805a00c430150058132024c802508592722eba841c5c30c4d420605b80f2a0ff1c54608507d81922daa59ac0d7194e2cd41a5507ba0d62572694c5c11a5141e64aa88810c49353e3b985c11a9d41de42d8960a0eb1a044144ba197422132839c5c1148941c664b8c631b6541be34387f2a0db0f8c3dd506b9baa1d1a7cec0991f3941a622a90678e4a1eea5e1c70f178541963448705005e00c43555063807600dc3055061903a417e406804aa0bb0eac81f505b860a127282ccfdb20af3fdc408904b8dfa1e6a7fbc4210f3d143e19a8ff6856f415c3de42558a1e299451e82b7208e297c12a904b0f72415e4b690559212347a825c50f2095414e4828e391ed620427edc41f096f1bfc3ce425593f227144c48a571fb61ef44b4896b10de34d464b8dd50e3a403c8298a530642410411386bb0d6e3bcc1be84b70746042408385030ff61acc430880f15ae080c025830704a9414e7ed87bd12d225b44848769078230cc60c8a59144e414633a8d1198c6380c6888fae9fb727e44e2898908ae115438e87b912ce25ac4b68bb71baa2424807879f08423f6a827c96912da41367018c631212344c79c8fae9aeb35d43cd4af395e61ef215bc50f056e298c3f39046a097) (ReplayFast.packedGroup 6 0x251462d894d165a349c4c186131b66265a693cd2712893e5e07d82e72162182a45ac97d00421dd44a3894f18022edc4848e390f3e1e6c1618f9688bf25f44ba802105ce0ddc40b881d116a416422f50f788e20044007800d0ece1f943ed81c3037243c44858d2d11ea37d408287e50ece0044007800d216e249c18c839f06f2089c7598986a1e300b401590ef87b2052a5cdc0d7173542de02e802d005e43fa7e1c98f0e2a2cc40d18fc30b7e0224045805d18421cf27e1c75112fa00440078021001a1d9c49f91070b9a172c3ba894d165a1ad435b850315b53efe008800f001a199c7df4b318e2a263c7e182fb0e6e0bd417f8b3100220034007801f131e268c33f90b7127e441c0158011001e00340178777129a35c459690f512661adc4c390f104f142de0168011001e003401787670fca3acc47f85c1044e252c6388f15132e242c2d990b6970334fc4a24b318022003400790f7134643bc00f8b310f9e0044007800d224a2e044d551258cfe449287ac227074a2f3c3b94fc38e2a263c035800f011e168c2ce873505563f0c598c9a321ee43bc008800d001e19fc00f8715006200bc59887db0eb21aa487a86c1132e22ec4878e7296631c54008800f001a11343e88b31130e3acc49f9125a20e2b42598c227220a2cc2890c4310819338602e802d005e3382883c05d07360e8475a50f58022003400788ff044e1adc48b8b2d1bea25348828375089a1f6c3b390f4a20b01741cd839d1d6b3ad44c54b819d662e0287fc3cd06c943be008800f001a0c84877846711f943de4d1867f0022003c006801f00d600c4036802f0fc61f2c4a0871321de1ab41bf8829130e24bc3608e2d132d3f0e4c789a30cfe0044007800d003e01ac018806d005e3f0c3f189410e261ab4666895b12ba325c6ea86b71c5a43c44994fc380ba01ac034803100da00340178fc302ee119c3ed840d0eb210c438986aaa1df0174008800f001a0c8418c88fd13164326215840c9f8716fc008800f001a192c7dfc5c911f1382e1cd8274970323fc1bfc7170cfe355a02ec05d21de253c4848011001e00341bf8943065644143b0806b006200bc70587e317023f0c33a81c9219243447df84a2a1a30bd418a50c9a1de253c484805d001a0044007837f12864414705867503920cac5c087e30ec200c401783bd09423efe3d586aa9c17382c877894516be1ee44d94e0b8e2a0044007800d06fe250c195801f1f86441a02ec05d13061d8c705899b21de251462d800d0022003c1bf8943065644147df89b31f8e43241df8da71702168c86850c9801a0044007837f12860cac7e1d1050eba1f8c5c087d89f7f43bc59ac94516be3f0c3dc405d8ec6382c4cd90ef128a2d7c4a38c130022003c006805d127e0dfc4a1832b124e0ccc4c99105062e0eb406b8cbf069a0d2c20b82c10f661ec43f189b3166a37b622b87bc966b0034008800f06fe250c1998993003e43bc4a28b5f20d21bc402e893f220a25d40108d531f7e427a4e5c3ad1669097612e874c86ff0dfc882836b21920c5c4e590f7128a2bbc6f68377020a260c87f912117c626ca890d1050eba1f8c5c087daa23f159469251198316344a6f6d119136644141bf875d089a37b288cd1050ec200c4017911f1f7e1aaa88bc7230f710dfe008800f001a272c87b894516be441400f876106fe26cc67c893b222e44843d2911922471b9c37685a305f61cfa890d10506d6003c008800d2192007c4e590f7128a2d7c1bf89b319f23f4c49d51178022003c0069105003e272c87b894516be0dfc4d98cf912761c1488b511f9396346487b511786d6441486487ae86ff272c1bf86f1222d44761ff82a8a23300440369118a22f0dac88b511b8296260a88cc59b0c62155a88bd10521921f8c3d749cb86d64414008800f001a017449f839b0742262c86489ca86ff0dac88b91190faa44145c090c906fe272a88cd1170022003c00690f7129e24244a68dd506d6007c3ae87d90e2a1d2418290cd220a432425151178fc64416008800f001a44144a05115820a04b2889c311060544168828011001e003402e8c8f127d44463bc894516be2fac4d9510f9272268a886c41d1b75442e11a8469071d4426630879ca20f1c744d950f18022003c00686c121e144163b09103806200bc7205101820e182287fc3cb139543f622c82e90f7543ce4be897500420bac71c90f30ce943ee2e485c115e323e44a5864f0c010dfe3ae8011001e00343ec844d06fe2e044c783cb15e2242a87cc79b128143de008800f001a017487ac775127d43ce0d48b069703119c2368b80a1df0044007800d00ba1dc449f50ed838a06fc20850e78392052a578c011001e003402e893f062e04141d38af0a1b7239c2f450d9844e094a713c71d1cb534761ec879293a7274c1a54cff8b82035c68e8d2c86a72e84655405d8eba0044007800d21ce250467f8b9f00ba26cc006800f0022439c4a090d90ec20d4c71350c78b82352a67fc05d13660034007801121ce250467f87630ec2431c3b08031005e436c3d286aa99c714bc6718532a1b71d8487790da9c4f1d8471350db8eba1d843c6835393361704008806d005e2b4c35e90d7132d0176006800f002201741968333124e263c1a990db1336432c1ec8982a1b70d4c3b18761218f43bc710435380ba0ccc4c78cff001a)) (q (ReplayFast.packedGroup 6 0x349e2e9860099c31ef460fc627089a25fe0ab840e89172ccc7d7445f931e023c4c9845f09160044007800d127e2504007800d0022338449383a11eee26ca245c00d001e004422f8941011e26cc4c787e719c2249c245839f183d122e04789b3001a003c008845f1282122c31087e700d201b44c18c1d0c2e18544cb899b0cba34e43d6448b931e0034007801108be250467089270fce122c1cf839d1306261c60e8e0d1d65122e006800f0022117c4a087e7131e023c4bf88f91c7e266c67089271326349c24580d713060f64706878f0d7e0952706c031005e1d643bf86a89af71ebc69cc5c121ad349e007800d0022117c4a087e7131e023c4d98c1d1216307e4c984530642431260ec02d00560034458c3d902aa05440ea8118891726cc24589830c2e265c418c5c11a71122e007800d0022338449384530642170465488df15de2c8222fc08f1366264c4c784530022003c006845f1fe2249a22fc05d005a0044007800d005e42dc1b28367127e0e6c0bec4171779023e4c7805d00d600b4008800f001a00bc0be845f09162504458844d08ce11bc23882a9011e20c44c58b1986ca120c1b34831801a0044007866511f217242cd899306421074418893b1daa1bac33e86f1163120c6190897d12ea0084809883096630e848114af1895a14f2458c00d001e0044245894108be05f44c7805d00d2177449f91071162349c4938773128e2edc6d788fd15e23b7c69d840e95e3117c006800f0022122c4a0898f02fa177449f910711621f1400f8d27124e1dcc4a38bb71b5e23f457885bf128a316c02e802d005618f45d4840f1a5a126424a911a95e31dcc4a38bb700ba0044007800d199a308449d48b1801a003c008848b1282263c0be845f0bba24fc883805d006200b43ec875b0eee251c4a2894f176e316c48488b10ce2249c18c8daf11fa2bc43338665011e0b6c59885c10f3e252c20b8d7b0c012cc6007800d0022441c3bb89451162249c60f894695e300340078011172a25d401088f91d9e17244cd88bb1e1e181a45acdf506f117763b385958fca1f62245c17d131e1f8c245910713563a2c22f800d1752263c24591071356003c0088ce1124e0e7c4c190f1220a261c1cd802b005e11bc11f848f04e9122e4c7817d08be00345d487e30022003c6708927063222d449f85950b7e1d6c3ec844d08de11c404786650bba122c48581051b9634b2245c02d00562bc43d885eb02a2122c0a64af1805a00ac2428483029522d6007800d0022338449383190fc601a403687670fb211342378471011e199486289831e2a43c432e84850f611656007800d0022263c2ca890b183a0414018802d0022003c0068d2d1f5e2bc22cac00f001a00446708927131e0c643f1845f02fa00c401688b5089a1f643ac8ec517521ddc4a389451826316c2ca8b31011e0b6c87d8c1e95e317245784c1f98b60c644be8975004218243038109020e3e848584b31801e00340088ce1124e0c643f1897d12ea01a4016802b004201b40d181d50cce3efc0a6814b0c12181c64f83d5020e24cc47f86130cba1ec420b84310692264c0fe91288b2b1f8c034803100560044007806d001a165433288f90b92327c499852b0c2619743d884311daa443a45ac00f001a00446708927063225f44ba802b004200bc3bb894515de316c1ba8377043a08b4113822b0212041c85889870c0e0f5413a8fbf0b960c44047858115b5117e0be898f005a00ac008800f001a00bc59889270632117c3ee844d08de11c445a8941183e24fc08c9107047e1ddc4a28aef06ea0ddc1138105130e260c1ea8275091e052a5cdc5c3173522d622f800f001a004459889271c1a22d2710c75b0fad38361d0839d1356261c3b38eb2916b117c3ee84671326003c00680111662249c8118e0d1355117e007800d00222cc449383190f6e1f8c3f28941127e007c8838773128e25344a2894f172a2edc5968aef18b624247cb8daf0fbe1d6c45a8e2108be04144c186131ae2265a22fc97d12ea0ddc7fa845f17b2140c73148b5801a003c00889411336170465488b51f8704243044c49882e31227cbc011001e00343f1894108ce36bc4c94b3180ba00b4017836506ce349c24187dc82fb263c5988fc302fa262c008800f001a43dc49f88b180ba00b4008800f001a00bc883836506ce0f241e5842b11fe242c4c98775044e0414190894515de0de2213c7fd1162109a693c05d005a00bc1b2849506cd05f64c78b311f86003c008800d21ee24fc1d0831908e2068c38a897d12ea01a4010806d0eee251c4a68945172a2edc5968aef18b6349c4cd90ff224e05f432e8c991fda199c4c181d51d1a44ac7cb81c6a2573a340ea81a312fa25d4016802b0022003c010800d037605cc0a5899307aa23fc11386bb1de644a622790b082fb003c008800d0eee251462d8947182611c4045805d00d244a44a087ad0f62105c218834b01ae260c0ea912b225a05f43048d3f01f619f40e387cf0ec944b63338642a257004403686d90ab144a60d18c991169449e02e87c30eca449633e88baa1ff11c402e80690022003c036800d0eb6177433387db0fc62504331801f2046333447e893b02e6191c37184149a4f0044007800d21ee24fc1d08777128a316c38a802d005634b4304898301f607540a68011001e003449f83a10eee) (ReplayFast.packedGroup 6 0x31143d782d10afa0c5403a819d042e0da21f6c00d088223dc1f68bc30f5d0fb600690f1089a110447b806f18fa23e487984a707360f341e583b5127e242c4a18c450f5e38c41f6894b127a170c3b88467100e25144a788fd15de24241908f3906ed43ce22090f2a1e3110424f84a3079643c4879c1990f6143c6006808303b1435e0ca84a2a16f06640ec47f587420c643fa4deb879237aa1f6c70512760fb418b90b70cb219544a588f9218b170c1f750b7801a23dc5e143ed801a1eac2be8705127623dc1f68075003e0b541b0839b213b1dcc367ce9312890fb63d587051276196432a8193033a252c47c909d06c6170c47e839b0eea251c4a288ab16be420c31287bd0f721b3c1f68d3ea0cb12345ef4ca5801a021473a8ca4a003040c3044fa7801a010401f831706320c6c4a188fd0ed6238a79dc46d1d6b0ef41c7402d805a0e4a74dcfa716b535ee0dd81129a5f1edc12a4c7585fe1f624c5c23905fe262a4d9c5c3173126ae3f484a0934f0e441ca846b0225268e3d787e304a9266e2d3852c932f08e41c849938eaa32a24bec0fb089a0e4a4bac4770fb102ae3b58c7480db1f943c7406b8b82182a034c6810d061fca02ec6430063168c373402f8e6a19943ef402183521ef2008c399001f0efc089400d934e00844d5801100d21da4006800f00571f9c3c7400f804226ac1e08068801b00844d580690782003c01089ab00561afc01686bd132e004483289a300d21da402e83950fce01a407d867f001a3cd44cd84ff0b82379c6a6860a801b07040068112805b0bf411c402b802201a401089ab0ed20174007800d07821f9c1c8839318721e4411c808905e2129409d81128023003c0068011004226ac85b80690ed20174035803100da00bc4a0802b1366007c0558d7b0d7e1c7412a88fd078211841c8821d0472023417f82f7005a1aac3898c210dde10543208556805b19f435b840d1d36243a015c02b001e00844d5802d00d21da402e83c10fca0e443ec82e385fe08e2055c06b006201b401786ad0d521a24389402d80d21da41e287e5187100ae23680688043269c008800f001a00ac47f8eb50ee6251c5db8031005e008438b9000804301a486b846d0022003c006802b11fe3ad401689270ee6253c602894d165a37544a3891b1826431402e897d13260b8c7c6831b004219f434486b50d6e22ec4d1821d096a0e441cc83bf01f6242c0558d7b12823a146d340ab8e921b44124855f025e02ac79d402185c6435c008800f001a00ac47f8eb5005a249c3b9894d165a4104034846d1baa251c862805d006200bc35586f10e920c1c886894120ca268c3b2867f00410b8e86b8011001e003401588ff1d6a00b44938773129a2cb4820806908da253c6028dd5128e246c5db90c500ba23f4697874906120c1c1718765004219fc49d906521f100862df806900ba25f44ba8021001a1ad435b88bb043a0c7c1c88399077e044c0d190b085c74104034805d12ea00440078021001a19f434486b50d6e268c10e82490da61b441c8839905c612cc1df80fb10f21fcc48580cb025d34be008800f001a1bc46bd894110871f8c42149938022003c006802b11fe3ad401689270ee625345968dd5128e304c018802f213e1d343788d7b0d56250433e87e30d6e1ebc1218417086234bc4c950d78022003c006802b11fe3ad48884e418cfa3902862c00f001a004401588ff1d6a01a43b59110805b01a402e802d005e0ed41b24eb580ba0e6c1d58eb4a14f1d24843cc51125d00ae03480310022003c006802f077a007c3b88947129a2edc6ea8b2d00561b044cb8e73200324ec34490650d562b244a0402b806200ac01786ad0d5209fc3788689060a268c38b87489fff1a248004fbf864a171c45d4d7b8022003c0068d7a9c1b04147d74d7b8de6440c344893a983f170c2f14c1da162181a5c9c31919ad2cd620b840e931f0a9420a498b85ee1ba24c3c2a508f210524c1c119175207043ed48e783fe3ffa27dc4fb0c0d117e17d8414811f035c4738caa80d3117c006800f002201a44a08431131626ac0178d45124e023c4d9898f130630744c3890a930710c43f3800f001a00440178d45124e261c4c186150c2e266c6bd8996930f0c6402e8011001e00341cf81052196252c70688f90b92182447688f51bea0ddc4558c1e80d3003c006801108be262c4d5898f011e26cc5c98069129513de3cf841719c101a6007800d002200bc6a289270f3201a430a890b073e041430889970632261c59a88ff09ee24144ad89691ed63f043cf87bd0f72108c87944f7808e04144be8975004220fc69a8dfb18c604bc7df837905ce40d430484f70156087c56c4b3580560044007800d005e0f5c13d801f043a2cd468f49879e021afc4c3406980d200c4016806d0bfe421c2e98660a027089c8534f01844e13fc57d4b93801e0034008802f08be262c4d58d45124e2e4c48590cb131d2e4e007800d002200bc22f898b13563514493808f1366263c18c89750042046c8098617132e17046a48e370f7a11645c988df12023c042f15013931630744d54b3586f22bbc480498b88be0174016802f166a262c2158366966b263c04789b307422cd43b94ff197d6007a25bc423096d3efe22d810106ed3e863ba8f979a66182a76fcaef199d3b3e6cb8cea9c1b00c40168d398c9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c05b80f69e1b0e4c786838ea36717045cc51b18d4a1aac13686c4a35f03240a551ad83de10528d5c5d90ec946a66e691a78d7a281a5f2cc5b16be2f92592c5db1649469626786a4a34725a44b38e03176e17848d0c79b1887133c621519f987a307a8cec33911ed466e2aa8642a33312fc3b251978e7e1ba28cac281232719fc36951918e3a30b28c7c365016e38aa8c6c0fb0c11131e263850aa317325451151898f5a121c3d95185873209941c951838c9e13228bec0a1013613bc2965173a306285a6e7c68b0102142c3449173142e373c50d8a130142026c3b88947129a2e545968e73140e14b426784ef1a4a282a8b9ca171b9e286c8b98771129a2cb44a38b95125e1a3434588f701461a24509917d143e19f44db897b0e2e1ad48c284c91ce614043278a07141634943608c2f09b627dc45e904115fd461633e8dcf14361dc44a68b2d0d12284c38b86b7043a1a5c349917d143e027c04d87ad0f6646144fb9187892a09d28c2d17d143e1a4c3d987ad0cfa373c50d8771129a2cb43448a130e2e1adc10e87610eb243d471789fea3072fac511517d8d12284c6e78a1b22fa1dc28c0c175082545fe6348c1ea2fb251c5db8ccd142d45ee3b08759077a0e4a651c5c9194545e63b89177929a25145968c5b1b6545d6071861ea2e7373c6288a1a9b9f1a245098dcf140e1af4050809b0d160204285852d0d32285c26787890ebe408450585c11c0a45c68b78a1e9c0b1bcc7024dcfa2e2288c50b86891426373c3c4875922c6287c3f087ad0fb21ec434984830f1d45c650b85b30d12284c38b87890f7225ac6ea8e2d0e8e287c378916f8fce1eb28b6c5c11b7945ae20b8350a2d32cb44b58beaa2cf05d432451658fce287a8b1ce2d125a45865db8ccc995f027c04e8cae9e13172478487bca2bf030405f8764a0cf027404d807d22b9406618e90188e4b116483342ed88b21c94183822305d9328604e809b0b82179406480d7194145760aa8153016e04628adc771128a2d7c5f58a16a2b313fc3f7871d142d455e07785fc90d301ec434822e9c97027c04e8e4aa2ab1c1c27386e70b4213328a9c46122a2063c5705151876a0d8a8a7c44515c945361e2878e8c0b1d5430243418bc60d043ba514b94ce2a1c6fb8a7e805b00b41ca5149803603d28a3c2a70dd944fe1b28361033644fa8a2c32d06c2450e219843500e94506197868d06ca0d8435386a9033615ec89fc2d700e924a64138928a27b0ce419d8942a2770a9420683010dd144e63ae840f082a067c1648074a1c72d5462d87ef0c0e183439787510b96173487147ef96aa316c3f7513790b225b289ac68d0d5544ce2ed85d9128544c62be819f00e93dee2e78f7aa25f10e43d7512b95ca11243d851298c021a8c1b345a99ed619c433a85a903122c1a893c9ff002a004c00b8942a23b1a2c34689429f7f3efc19187f2a23701844928700a19f174c8678c8aa22327cc00a80170026242a4d3c7630eb6269a859c533216614ba887c19b01e5441e38b8a5ca187147c5a4502b895640aa5a8c5bf0c0d00360068b50969700345a550af801a42ba845c00d21152f0e0068bc2a12b00348614e7d801a39f2795c00d1e553ea6006909496e700345b94bcd801a2f321cbc00d072d346e0068d1a9e5300347944c7b801a31ea788c00d1f5133b60068cec9ddb00347884c83801a320a774c00d1dd9021600680849d53003475449c3801a270a041c00d010500fe006803e939f00344e74087801a021a020c00d0081010e00680429c6300347184e4f801a393a715c00d1c5531fe0068c7e975b00345d64b11801a2c42589c00d162501d60068074961700345854ae5801a2b92587c00d161d3b360cf819308213abe38b8e1091f30034774876311f224fc81089331d5e1c1449d801f11ee2f0c2d98ecd0c02133c6f3c67f09fe332c6f34ecd83361f9c3d848f9801a021c75787050e1e156447b8bc31dd21d8c47c910709de18040c786491d99441e4998eaf003e1c14882c93b22071dc44a68b2d1ce523e60068ee91d5e1c3c04387050ab224ec3b1864311f2172418b877121ff24e44a34f3981da187a793c61301e53ba60068eaf11ee1c447184eaf801a3c9c49f801f1d5e1dc44a78909128a316c5af80870cae16e432788f911ee38c4159803f008600f401988f3117217247668efd1a3e19d433889330392069c79c90fb1216073c6968ee912860ccc6d388fd20d224f287dc61302993c9e75788f70cae00343f38f269d5f1eb475787b2a1f3029457f50f78ada155a878c2c922393abe0068441090e125421889ce98fb06440bb4bff85620b621f6c00d008200fc1f687e70fc624fc49e8c7d17fe3abc1c74f39833a19742fc85f50a55329616382a897ff0fb43f187e7127e250c49e8bff11fa2e165c2877097ff31f41f687e3127a1f9c49f801f08820cb4452836315d6003404188f7194a1ecc0ce8f39089a2ffa79cc00d065a2f7c2068179058e2c42652c32d0e0a329438c893a98fb00341f687e3127a1f9c49f801f088202141cd83cb076a12344a18779128a2d7c82488fd065a31f420687b30e0a39d263ec00d065a2f7c04188f718fa064c0bc840d16220b1c1b34c7d801a020c0ce80f50c9e05e45ef8c2511f90fb60068441010a0fb463e83c9062a0b443d74c7d801a0fb4220808511ee) (ReplayFast.packedGroup 6 0x285c27f8d5f14461d9c40189af0d562b3c30385bf0b82282c300835b0ec926be032806719aa2d8438948038992286c50b86bf13ee357c511876709fe16cc6e7807f00ca020403388030d561bc466a8a130e261cf438b867f1ce61f8448a8917192e1f645be8df5125e11342368d990a2a1d2c4ff87550492093c1ba4803942e1afc6af8a230ece13fc69b880316ee13fc50b86bf13ee357c51187671a6e200c34f8965100a13fc2d988c50a2a24ac6e78e7314261ba438a89af0e99200e6e788028993373c50b84c915d22d547398a130d563356378870519a913263b7850d0d8a085c130826d0ee225142648dd922b2288a6ecc08100fe01f44fd83a113fe027c04e806500c61fb4691c46d11ee3792264c4ff142e16cc040807f00fa1dbc28686c5042e27ec3b8894d119614544a38c132206284c13682610d3e07ec6918a23099227fc47b8a0316b6325450f48f78ed60ccc23b83908993020403f807d13f61dc44a78909128e304c3b7809f013a1fd418c8417069a132450f8b5b1406119c24e44c99fa61324327867b11ee04a44f94d238ef245644a24cdd865638ac8c780190059335607e8a1e93a7006c0bb49b58e2a373c35589650dd2376247bcdcf0d4a1aac360826d0c3246d213cc7e3086232ba07ed219142e09e450585c11b9e03f43b38a230e3a46a41c3d1a30f7103f61c380fd140d0e1e1c383cd04f2282c60c89f30f3621164ad904d12bd03f662a8387079a09e450585c101fa380c2f180c906c6105c3d187fba0aa257a1c3c3870f36257c484895b1c061fec1cd808100fe01f44fd8279141621144ff839f13e646d430b8a071a4a388c8ec48e59f8e2f72422cdad144635fc50b47fb810201fc03e89fb143631846d7919d0f450e1e64d8c551b02286c040807f00fa27ec13c8a0b18c632ac68989f30192282c04e809b07b23f3207ec0fd24310c3620e89d281fb0c5c13c8a0b00fe01f404080fd0032006c05d833b017e0cc419b8a0313f627fc20e87a112b6223418689f3070b035c1cf834a861b373c04e809b00ca052c0a683db0f16185c10d8b4481fb1e6c4af890901fa1af469140fd81fa0cb4501879b12aa2d7c19589ff0eba285c1e6878f0fca3e2451140fd870e27dc13c8a0b1b9e01fc03e808113f634dc1c289f301ae3f2c7f786a9099e3e146e783871a6e27dc1c289f304f2282c040807f00fa27ec7e58fef0d520c5c1d480d7136e25ec4da8cd501a6107421181fd14060ce419988f713fe12a466e88df11ca23a45778bc7108a138c5038047025e089c07e8df306ea09643fd82e1110e0c327f7c6bd142e37cc5034cdd81ae373c4db809112f632a466e85e89f970ea406b83171b9e26dc048897b1c06223465485e919aa034c66eccdd099e135c8d386a8870b09e43cc806301ee027c04e809b00ca0f640a58b35070a0ccc6f2c44b09392cd603180f724010e1e13c8a0b00c6027c04e809b00fe01f404086bf198627ec07b83d704fe09f40fd879b12b6223466a89f3070e2cd266ac31701ae356c1a7839f083a27fc1998a02870f0e1c0a54b3580c6330c07b809d013601f41ed91fe87d713a43004279991e286c7038a071f96020403f807d198627ec35f8789013e026c59a84ff19aa1804274827914460f5c1f5827d239a23dc11f87691fde03ec8dd860c84f3323c50d8789166a3f2c66a86010bfa01fc35f8dcf013e026c3b387651bca09e411f83d704f909e604f809b041607c413c4cd58d7e17542eb88f707ae473259acc8f14363f2c90d8cc31b9e018c0798b350bae02ec66a521b8d7e486a59aca23010201fc03e8fcb191e286c66189fb00c603cc00d83eb16693fbe00c8a2300fe3f2c6478a1b0d7e027c04d827d047e0e4c22688c899871afc04f809b19852cd64f980c9191e286c7038a071b9e018c19f80f31f06175c3b2876913fe0c641cf8fef09fe471c4e98a03089a2cd2913c0ef244b0f3c1b252238b9218928cec417196e280a1f5c3eb13fe3fbc501833b23393fbe91084531fdd330e10b8cc2a44310743ce521f842e48761e48360a43718541ed91b69f973f2c90ccc8f1435485e8608814a42b0b0415e8252a42713d4050809b0c0a13fc50384ef0a56184c908cd2d13e5483e1998c209f973f2c4fb52078c0a34b27e5ce07140e481c4f9804709fe3f2c50b520d916a245a905c76724131f943c65207a40e285a8dbd1b70f25481e7038a07240a365451152058ece1f9478a520388da0e42900c09d013601f48ffc119029547f607d8efca3f710dc3d951f988ce392a8fbc6130bf920064008600a3eb0a9c37451f384660e428f8c94518b63eba699c7711a663bf28f7c81d0a063b8a8f6c4670fb147ae285852aa3d311043f187b0a3cf0c641bc51e5915618928e5d1cb1915478e2368c84a3c310c43d951df813e02741de84610939477618c8ea4a3b7006c0794d759aea19d28ecc5c12376181a8ebc5670cf547561959092a3a725a46318faea3a31dfc2fd51cf84fa08fc8e6c09f013609fc0f4827ca39701f403191cb00320a9c0bb51cb80fe019447b81750551472611f8274a38f2c846a18ee2a38b1bc45944de59b9e17b42748de4a3870c641a551c18102019c2e985d70baa155c5a188f6a37f0aa48cb51bd8f7a06bc30451bb9b3e23b28dcc4d70bc146de3b49066a36b027404d806302aa)) (q (ReplayFast.packedGroup 6 0x9f43bc8a23043a251c4a6894f0e3a2e5459689090d6e1aec3a88f1e81a7132450386c1010201fc03e835d13f6373c04f809b0eea251c4a28b9515de034c0fd827f0d520f542678cbd13e5034e609808100fe01f41ae89fb06321324503809f013a034c1a6834913e6032420b83d5116636e424e40f98992281c360808100fe01f41ae89fb013e027404d80fd0de21dc44a38945172a2edc6098aef01f207f44ff8319132627cc1ea827f04fa07ec10e834d019222544594993810201fc03e835d13f6035c6ad85e903f6133c35642798992281c360809f013601fc8e741fd810201fc03e835d13f636bc5018d3b23bd03e6040807f00fa0d744fd8771128e2edc6d78a031a7632da069cc13172a020403f807d06ba27ec4c98d5a812313245038dcf188d018e8ad80630992281c040807f00fa0d744fd83ab0ee6251462d8aef128e304c120876f136e027c04e809b012225ec07c89ff07ba089c18c837906ea03ec22681af01a6287c3f182790946280c20b844f0fea0d2c0fe80c9014a43ec50585c11839034e50b808100fe01f41ae89fb07561dcc4a28aef00c603e44ff8319044e0de41ba81af129a2cb44a38bb7136e02444bd80fd0dfe034c37e8bd9208243d472e921681f3285c040807f00fa0d744fd83ab0ee6251c5db8241012225ec236876b077e27cc07c8a1f01fa256437f8e5d01a61bf45098a03102a0ccc4da8495081a0a9c11c83991bba044a4dac08100fe01f41ae89fb07561dcc4a68b2d128e304c4db897b195e1f6420b8715211e41043f988138d02140435a40f98ed611b403f80811b4e1f8c07c87ad0fb2335439e40d3810201fc03e835d1b5e27ea050c4ef0c01018e120835d013e027403f806500c6028411c881301a627fc64a8d2281a7204c50b808100fe01f41ae89fb07561dcc4a28aef128e304c4db809f013a026c048806500c625ec113831906f20dd407d844d035e127425284170fc60d2c1a48a1f0896032405281ff03fa03f41ef814b0dfa2f644f990f501a61a0457b4813942e020403f807d06ba27ec1d58773128a2d7c120876f1446411c38e8a031bbe027c04e849d10261292050c4c9140e285c040807f00fa0d744fd83ab0ee6251462d8aef16be25345968241003200745b080a1141613bc08989b5234e27fc6508a1312b233e48c58a1e99430cd46e7807f0102335435581eb03d20e543b59196936b132450384ef142e0d7438b8a1319aa26d2050c08100fe01f41ae89fb07561dcc4a38b950bbe020403f807d06ba27ec3b784c9140e028404d850b0c3a044c6b58ca096c3007400c835d013a026c0318b61141603dc7e64b618992281c050809b010213bc30991ea86bb2d8450d835d198627dc1d789f307363fbc1088ce51416392c2e080fb15da18227f7cb6114360d7466189f7074a27fc195839b00fe08e47f78a2308da1dac1c84fef96c24692725ca1716c2286c1ae8cc313ee0e944ff8c291a0335f45114cc386ba0e6c2648a07013e026c10b86c104fd2d862648b61140d0d762648a0706ba2d865b08a1f0d7a45c446f8c5b1c0e282c7d780fb1b9e03f437886a704221a942e08cc30142026c03f8081215208e4298861713e634b4680480186420de21aeca1b0992281c50b8779128a2d7c8b98dcf00fe01948e587150e2e284c66a86e91fde13bc35582110552119c2158e4b195e47041ae88009fdf472c38a8fef1436285c3bc8947128a2d7c8b987171426373c66a86e918b62edc50585c1236a27fc83383cb2421419e2648a071b9e01fc03291f9055207d4108904d0d56147c83351cb9fde286c2648a070ef2251c4a68b2d128a2d7c8b98aef176e1b044fb89b7012225ec82091b513fe089c87a86bb0ea64304281837906ea06bc082882113e6113c1e591f9140546d604f809d076a11b464a849d1a76287a8d4c3b52405469e11392130d753fbe50d8fef22b7456c5114fef943613245038dcf0142027c04e809b00ca019c7f785330d4a335438991e90882460c3f1861d0796129a7f7cfef23d2287c5d891709fdf132450384ef099e018c0338fef0cc546968ad8a1aa33b03241b1517181fa1bc42648a071b9e1a948b884ef141545c66e780fd0de245668d28d24a09b00641088e2a9f3317048d14edf819217a26cdc4170fe9336e2888b778fde23124d7c3390ec9132666d8b7722b21e2450b84c9142645c44acc6f301f91326264915919b626bc033850d09e6020403f873f0f12373c04086e912b2366c8e549af935e3b7a5bbc6f119aa285c50985b316ed3b7e66d84c900fe020476f873f15993b7e50b85b30992133c6a88cdb1446285c4628b5f2099336e8ac84c91b9e1d9c66d801b003a12fc25e87650fca36b43c4806500ce3b7c7cc8cd50e2647a413c833c9f331e246e78b910dda287c50980fd0de6285a76fc07f00ca0aa48788cae99b745646d689ff010201fc03e84c900ce14342798cdb13f60c643b387e51d6627dc90289f30746133c50b85b3044e3e6476f88c499b71f943b383cd182a336c3c785f70d420d928acc4c9099e286c6ec8a16a09b33e45094fefa3061dd450589471f972e546924de58b66427a6ecc5b30ee225346c8c8cb1aa134de843874696ef285c51187191b2233e2264c4c91b9e1a944d7c6f119aa285c50988038b661c5c6c68e728993373c2648a1b0f12) (ReplayFast.packedGroup 6 0x1912916c5d3191648ae321816d2453153403a4cc19a6a20a43408cc0a4371d7c377897301f139ee21c8e7aa4331b0c30883c50f25484e4d38233008148463d787ad0cae42ba901c2c90559480610586a8a3ff1c9c6b08ceaa3f31f9c79551eb84120d828efc2110d550f9e4b48967123620a41f386d2a22f251c4a28bb716be41a45f3911708ae473e7ed881d20ad4736028852aa39731846c951c1854600528dbc66b0fbd46d611986c49db346d422384491db146d63b18367236a17c45e187b2a36b1d8c0788366a34f1cf43ef51a5885e462e2168074a3070c6449c517d8f6645ce21d9171887201d2723c75f1c8d45ae29b8b069db31d7c03a8bc31db13aee0458ebaa2cb11841c8515b853610328a7c7d90fb60bec2d1801280c7018c8a7513180c644c289cc063227144fe031913ea28b018c8a2514180c64502006c06300192d2e0318b4aa15f018c8574bc380c62f0a84ac063212939f60318e7c9e57018c7954fa980c63ea25b9c06316e52f360318bcc872f018c1cb4d1b80c6346a71fc0631c7d3ca60318f2898f7018c63d4ced80c633b2776c0631dd9320e0318c829dd3018c774401580c60052009c0630025005e03180169c63018c7184e4f80c6393a63fc06318fd2d060318b40975b018c5d64b1180c62c42028c06300a1014e031805280eb018c03a4b0b80c62c2a572c06315c92c3e0318b0ea2ab0b0c21345c78b8a171c56d514780c619443268074a28703bc0cb8199217e1d8c2fe512b8772411a885c68b0d1a24fa883c2d506cd40b603180172059386e03186650cce386a878c7d913e60e62858c0631c621c4a854c063042e426c354857b227d425e5aa8aef19be1d4c1bc508f8eb21d6c782508b9ae62cbc1bb506780c6450a823c063169642fa817c2d705aa0da27f7c06315ca1ba27f5c063002e40ba7ecc19317353f363b88a729f7f11e420682fb0fbd39fe0e28e7e9f3319343244f858dda1b9c17d82a89edf018c00a8013002e23f2797c6e71e5e1baa7a5c7590fa21b9a797c6911e3f0be41544f1180c6194c32a90af1cf93c3e031912b0f59392e1eb8dff14be299438e8ed50eb21d6c7258a570d861e5c3f387b914c63c147cc8a589e0b018c27790030d4a1aa44ef857d05aa01d276ac3d716b1392e1eb8dff14ca297c27f871d1c961ad41eb8dff14ca45a452f4e4b87ae37fc5328a5f0ea237326ffc7671bfd381e27f8e7302b3353430640cf803a154415540b5960a1acc0678159016937761058ed69b9f0cec19c89269b8b006c0894b9b83762e6a6dcc6f314b936b60b684129af70e9c5294d6b8b561d1a697c7210e9134ae23f847d13f5348e238846f13f52e062e08321170134060e080c699ff0f6c7514cfd88a60c841be4cf785021b4a672c45319ab22ec4b387c099873f645324cb787820e42657ca550642294a652c56f0ab132862e08c959cb21e6a613c64b0c86064c0bb4c1d80de198a5cdc0bd02ed2e0e031801321152d868838a5e96a30a8420645918ad6192c32181930aea198a2b5c5910ad616e259ac1930af2198a511cfeb1ae5287e11a83909437070c4f94a1788fa282a509c7350fad282e39b87d8940f0c0439e4a0380c6005400b8013128127fe267852e93ef013c13f49f385fe02060318080936f1d44787473b848234ba013c33f004d150e34785428e73018c0c780748cbf1ce4046873a8cb7196c038865e936b3cb478249938ea63efa4bdc03b2161256619f8254804f1edc01348e580723dba2a1c54322a9233618d8b9a912b02546e247ed8b463b523c4c67f19f91366348914689930ef4885435d895a136213cc333212d07f63b388cc81fb1a2c7a540f985ee3cba069c1f521e1027e0f58ca4813b14bc2c98532813702f46bd409180c6309a040c0151e2101fe7d78a9e80fb14b400e850a80cf1da4032c3c71831018e040807f00fa0d744fd84c9140e018c50d86bd00ca019c4f9839f13fe01648b280631436020403f807d06ba27ec032806713e60e7c4ff87690992281c1cd8e0714161af48b888df1c06316c4ad8daf11ca280a033c06507361324503806314361af430b91b680cb020403f807d06ba27ec2648a0700c6286c7038a0b0d7a373c03283c107b227fc4f9831901ae019c50f80fd0de21a9c35281fb099e3e146ad4067810201fc03e835d13f6018c50d8065078227fc18c83d913e613245038e071416019c20b8cfe80cf018c50d87e70f121ec2032c0670992281c0318a1b0d7a027c04e809100ca287c3f38cf70862129a032c08100fe01f41ae89fb13fe0c642648a071c0e282c35e8dcf00ca03f48b886f111d21a9c40481fb0436356c00c8b3513e502460318a1b0992281c1ae86bd00b236b43b48a170fce095460c8a1f140625641998bdd142634ac61040678992281c0318a1b1c0e282c35e8dcf0b82019c511809100b2285c3f38a1f0e3a0e1a048c06314360f5c13c406780c6286c1eb8dad04f1018e040807f00fa0d744fd84c9140e373c032806700c627dc360809b141613bc5c1917d0c26024435484f513e633540fd83ad142e284c38987712306251c4a28c1316be316c67c8b51144618043f180c922d61ec204dc06313ee03e450f8a1701361fb4680409b80c627dc2648a070d8203e450f8a17010201fc03e835d13f626dc04f809b12f6034c4ff83bd192a))) (q (q (ReplayFast.packedGroup 6 0x13cc28f85230d822e44240833525e14b8e3798e5a97232e4497152fd8cfe1ada971c01908da046411e92f725c61d8c18b875d065e19143eb8b0d091a054497c875125f6170454c8a9d148a29ac38b90f4a5f7170454d52f9a58e1dc44a38b9511764b2495e8e68a5c700640fc8281055a01bc16481770c8a16fc710848d092645741b092e2a5ef2aec55b8ab1149e29d497ac71725e719fc87a52e3a58e1dc44a38b9512364b2495e8a990cfe1bcc36a52c99536297c65e8a349d5f1a8434687bf011a022c00e8019099e4b8c240833525922b4c1e0807100e605dc32385a30dce0ab40fc821d22de1af435f92db25e60d8412a8a7914fe4b9c75752f3889a4a6c92380c925b64b7c3de89691c062f2c972d1ff15314b263df808b011a4b8c24083350d421a3422684cf2592168c37392e50d8213b4978d2eb25da4bbe5d687b2a5db4b3c12a92e6a5d748c4974c3b506c14b9e2e08a7aa5cb0cd400e84f3236a4b92964c3350d420234045801d0032133c323864302ee16fc038806f031e06440c684f306ce146428e86c10b4a0c5438a87b30fd24b4c253839b077e4b243dd8b8912d22a745308a371c0632f2972c1f900e60ab2971c6a10d1a1efc046808b003a006433292d90c8605dc3b1807100de13cc28c851d0d82169439a82ad03f211b411e52d98cca191a96ac3cb217d4b4e55e8b9915414b463b281f907161db295dc367212203d23dfc339011a4aec3df90cf0ba6102434686a10d7e4b443b252af844e47fa8f5c3d123d5401654992e3156d1efe95d84670672023400e844d099e1a3435e86a10d7e13cc95780710ada136496985bf0eb640143d983fb03f2087486a92d50e3a1efc4b48c9719d64b1635d84ff1519401635e86bf00aa006496c92c50f1643548028a9325c72afc55892e1a2d239ca802c6bd0ede0ce42c0844d25c2435496f87bd12d225ac6fd8c63192e375480286090c0e03ec1b68395256a042408384ff0a022b6c6758a8ca1ab2ae455692d70e4e4352970c6bd089a087496d92df0f7a25a4631860709fe47fc54652df952a4b768638aa0a5b72ae48ff8aaca5b34b645498ab71d5e2ac296cc44d25aa1ef44b4896b18c637543048461256a0414765cecb14654b5e27f8a8ea5ab2a5455c8eaf15654b4e19c86490eca1024968c769259708f40fc52c588c22ea46a283d901ee054295dc6a12576433c27784f108120ff40b6807505b20c4c36252bb8d421a342338339089a133c95d859b09b2478496785bf0eca4b1432452c7a5962ad295dc6a10d1a119c22684cf25764abc28c851d2586154c96385bf259f4b3c55b8abf1576359455852cfa5924b2c3b88947128a2e545af87bd259b349455052cb955e381454e52c995362e6455a52c786721d9432292c58eda10241c581f8a587136432f85a4a55f119c00e84f3255e15b426c865ea5830c4c16c52bf8eda1d9295ecb991c0a2aba95dd2bb0a8a45f295dc64707fa1eca95ccab715762a4c95bd10315614ad65348a711c5a29ba959c31909a94ac618c837ea55f0074279856d0ae6141c2d252ad912e251c3b88a7323ba28da955c43b00e94a9e1cd83a1072a449a952c071002e004c01e8199032606740cf92a5128e2edc95692a7227223f2952cb830eba1dd41cd836302964a92953d2a70026005c0408b83255a36bc1c783b5124d4a9e0ce819f0026005c3ae912725564a9c47e87750642251c4a28bb715de36bc493836307960f248888da311fd4ab60cf819d0026005c3ae92ad07020d8c4fd8daf08c223f2956c19d033e4aac00b8013224e4a9c226875d11fa0c846d7892706c613541e48feaa557005c0099127033a067c9538775032601c489c92ab08ce4962955c19300e244e45f3c44d17cd4aa656d8374a54f1d741cd83a106c6249a952d111194e27ea951c57d0dcd4a868338daca53f07040dd8414a53b06ec05e8118a53701c4039844aa53305545ac8054a33717648cd5297889e114456b5295842e0f241b45293883a2a1a948c2250e561ada92cc01524b1288e33f8a22a51f0c4423484a4a40f23b444b9206a51b174c8678b750c9141f683e8600a51701d49189232a5130224045873ca50f15e49185285865234fa941c76106c92d161058b44a5033754465874718861442798c1871129056e0ad8f30a4ff251c4a68bb71baa397425b8fb2a4fb06fc19984151cfe0b241554ebd94723af455b527b80820e6283bc41d244241dc1f95279866a020a93bc84702c149d60ab8c30a4e72e44938c7b1088a2f0a937c41d1b2549b60ec84a4a4d7014c13a526988fa11fc00b52678bfe277c0795265846a0e3a931c601027217ea930c31104e9044623f81110731497e23f810f071d39860238e60a4bb1184207525b8a6a189292cc013002e24f292bc31305594956235809106560ed42348b830729494e2aa8f84a4a310fc0ec524f8d1642a2926c57d00e9492e39a87de980f0ebc0238779180e04ba924c2cd0629491e1088364a48b086489f86aaa48711dc3ef4c2b985619da920c331065e24f291fc2f1062948f62be87e7247a128c24f819907b201d41658d21082148f62be82d100ea48ee76682ef062948e61eb849f09420c4c0cc8074a46f0efc5ee523588e21f62708c7271c213e5e2e08f970ee148ce0758362a46310fc21e8074a45f170c403522ba456) (ReplayFast.packedGroup 6 0x251c63580c906ce460c4fd4bcba3124c4435087bf25722f2c27484ef09e24dd49bc8481010a3ccc986537996964c32937ca83155e2aec55a926f14c14dde55e93350ee54dd65e592b909de4cee226935118764c3e5598a9522062ae2799d2311adb0cc46b64b4b86560ed45a5836097974ae435087bf1e664cec35f86bd17964dbc9874bcba62212040468b7525a2113426783cd26d648c4273808506622c6406480e126924d5c3de89691c062f2a9b9cab114ea37dc527537195662afc54a9163157132b61ce8caca61f2a1c5598aa1157229445328a7706364c3a9b7d3131c3e009c9b6ca7f25ce299c520837f15014c4e52f8a5514a6297452c9313147941de18d9076a6774ae4799876d26754d6e4a38945176e2d7c3de8a8726b62afa9a9caaf26a62aea9b4d369157d4cfe77d87bca6771efc95c8f33267e4c4499d4e118b8238429b5c36925e219229b4cab3157a4d9e6488ab8a67f4c4424092d10d2a4cfa9aec13f04e9452e8a58a40a5db2a1c53b8321262d3cce95c93110d4211342678f330eb61d743b4838126ba1b0427692eb25d94d769b2864902ae4bc499b93510ee2251c4a288a716be1ef45438abf260a2992799c46925721a843df935d0d7e1af411c930d07822d9c195836119ba4cdc24381391e654d7695c86a1089a133c9b392ed0d824d569a88e938ee24a4c4a28ab1157e3a4c55b52938ee24d544a2935d16be2d843de9292a5db1134976473b95062af439d8a4ca6cf113419583b506c24cdc20b80c9258e4d5454f85c118d54d569aa8770a6cb15b425e84f2a6c72afc55d8ab714c628e41d68b88a6c32a0c5578ab514c20c6c3799076a6bb251c4a28bb716be1eec543935b95662ae49378a64a5734c4435087bf089a133c236846f05624d6c2e984ef09e24a340ab92f126ba1d743b387d326be08fc321933d02d601d4362831305b2120c13a92b9008a387c97f8a6114ae440c52e535da6224bc423686a10d2a1efc3b280c3067a48c41b49295079a1b129adc46f08da4c443508695089a133c9ae935b0eba1d9c3e986430c8a15b425e815725e213cc36092c725ee1dc44a38b95114e4d7c6928a7b14b2387c5f9535fa4620d9a9aec5bf0bb2176c98f9133127623f44a5832126ba1afc00f837f1fd54d762678b9920594d6e98884cf267e1d943328317002e004c49d894b0b8219fc5d0cba11a494d6616c8074a6af2acc54a8ab909fe170433f87171b314d564a38945176e2d7c3ce87bd26954d4e548916315694d4655e8aaf15223df427f8cb90f114d3e0118980a69b29fc3798a80a6972acc3798ab8a6932a645358a89145e381c54d5347a5ce34b4515534592964d0e5cc893ea623022c5ba9310a68309545434b8f971e264299fc7650c8a190c061933d96ea12f4043533b89024ce6046866ea66f0cac1b2533594ee0e845325333a5e24a32998c013003d378e3b48de2a65f089c580532d8ef61d92993c32b18e54c863328643263f17642ed8086a5e302e4978531386424c3e2e0837ea58f2a7455d85c1258d4b462ec85db0109386634686a1263d1efe70c87bf264138663df93132646005417982f906021a3435084ef0dd24c3c5ba928d25a2055c0c8818d0f664c9c3c28e18a6572a4c5588ab71472381c53a532994962a3c5388f0114694c9e048801505f21a340fc8301065e0c5c37493269c0f04147035327889a4ae698192b8a64b2a4c5589103156d4c0e9818a81156a297c3b88fcf17e54c8e0e281bd19154c3e2e98019261e4a32989c7bf26264c8634686a1262a4c7c00a8173038a191c5ba82a7232d4c7e19c82fd263b0a840fc531588f211ec00a53138d2a1efc98984cf0d421b0427686bd262a2dd498c8015038a4c6400a81bd036e113432285bf0ec64c7439f86e9053a01d423592d30f7a25a47018c01263e095477c8a82a63f48c41b081a1073603243bc85e515394c7698c847100294c6e5418a7b139628aa98cc30105f21ba298ac44d25a24c540e2801501220be40fc8317065e0cd423793170f7a25a46008ef9149a1cec541531794a22af453283ab14a22af426a8a76a62b191c0b3801501220be40fc87630c854c4e00e84f30d1a1a84038856d25a34b44988c1c5037a191a968c019002a02440bb82f90c921d8c0fc4b9188fe11f400a47bf8f7e2e44968851f0116174c00c90cf261f17f4978c18f02ed4b4604587bf011a4bc424083351722174c00c868d0d4213c4975930f0b36168c373930d219e4b440bb806f05594c3635f930ca61f174c58185d301160234240868d066a0064867876502ee1da403782ad25a14c3612a8a79150e29fc9708a80a617299452f91692601495e12a8a84a36b0cd436291b5077a07e492b8274a6132d7c7be52f19722174c3df808d011600643328ae30c86433c2ce815702ee01bc0c78191031a0ab43d992f1260f147c2fe530586362fca978c5d3099e1a3435085fd25e21d9c3c287d6a5e3113436292f1062e1d7419781f10fae12442468275008a4bfc9818a931562379e2d98de6a6074c0c3b88a9122c62aba486c90d1c594c0e4a3894d114e2cb49808bf314f239cc53f530194ba39cc52b52ff956a2a3c625c4ff18954bc63b281f90f8e099413184a69d5f1d940fc876b04792e463df808d0116007422684cf0d1a1a8475785350a8a154c2ce859b15a6)) (q (ReplayFast.packedGroup 6 0x4a9e5c1902d254e4d6e5d8894a96634c642bc846d08e24e9433181930c96154c00989fb205a3dbc8938b3114053c462268f1126b61d8c31a92930dce1bb433180750f960b245bd535b96061d947588317066224fc47f894321d70e9426a4f118eba1f1c9498f110cc53a4e3b28eb10662020a581c76b1b811efe00d85550f7d122634a83fd21d618bc24484e316063a4c0e2866f271a1da46e0930c98ff1f9c63f533b9512347c54d4e9396061224271933a856f2af454882b715692c0e2448b0321d5122687581c507fa1a849ad84ef0bf21224749866f261a4e341dd93369d2712241fe935b0c9e13bc87581c50d4215e4226866f26a24e345a58e9289130ff49ad91470c9e17cc2fc84ef21d6071435085790f9a1f4c33293b70f2211bc2418489002a2ffa9dbc6c5273e395c9dac771128e25345db8b2d27524d369d8934d0f354d6e87581c507fa1a8434a8579099e2d2456986c1276a4d6c588936f215e0034975849109020be416c535b889a4edc9ad87710e754ede317844d276e0cac197833126214ede3b292eb0ed94ed60e2862f099e1f4c3b293a527174b1c9768771128e2e545db938b2762349454f538b8cca0cbc198937f810a4dfa875c3fd21d6006c2ec938aa7672a647be8aa0a76336bc9d7ca5f199a297286dca8314c2107486d53ad86ce0d841dc80f4a1b72a745418a4d146e298406b83a90636436a9cdc95b12aa30045af87710f762af29aad1b3153d4a4e0ce819f06cd43ae35083fd0af24a4c27785f90c9e43ac9aa86bf275a4e6c98653ad89de1a845a586bf04aa29fc5428a8122c629e29aac64f0bf213bc2bc844d0d8a4e7c9aa538d81164e329cec3b7266d43ae1fe92930ca2174c34a9381273a4eb43b387651bd2192c5ba859d21d54eb61fe91470c9e17e427786a10af2113426786c508de4e7c72b8771128e25349d68bb7165a01149d4930125fe36bc6668a7e9caf2abc55d8a91156a49bc72b8e2ca75b0c4c4a3894d128a2edc6ea8b2d15de4ea43cf92b5082e0b6415881ef04ea0e6c1ea93011c3e36bc1bb93ab820a28aa980d30114bd4ea65588a931ce62ada9cfd23125290c0618087d699f733ec2c7539d88fa1dac9cf52938d421a541fe8579099e2d248618ad30a46146428e86c1273a4a4c5888c7f175a124424682d926de0d8417c832f05614dbe39d825525db29ec9738b98a52715e494993a9089a4e6c9b792eca737113458c939b065e4c42949c57925264ea60ce8662a5d70cac975538383f20212949c65f08d211ac94987630c6a4ea2949c469089a4e0c9cf938507020e3458c815125261cea9b1ca7b1542009c52c5293a5264d8a9d4cb190b4a3dbc4fd802724b14e769d2939ca74f2cb499753a58fc631fa5d8cbb11a494e762bc8ad327394e8e190837e99f71e7c67d895aa7430ee499b539fa7064e143b2539d8af2133c33192c7033a064c0cf846d25ee1dc44a38b95176e1e7c9ce83670ec60cbc198933d0c954e766929313083a29ea9cdc33116314e662d18016a72f29d46128abea72b022c04493950e7e3ec2498c29d002a1a444985395838206f40418337018d4e4e26a8a408b1f2a1453a8abb0b1e293a67dcd3518021dcc5418a4d19f629ca9c8d23106d14e3e9189150a71b0234240538b897a1efa9c2c335066e021a9c1d38116ea004c3dfc7bf0c954e0604581bd16ea192a991c7e717152c0e0e2866508de005a3dfc193037a05da1fec7bf07fa2c0c34a9319270213a49919383270a4dd4043866ea70b4e0c98c8b25245a021c14f9196a707174c9c187d50fa61ba42028764a707174c9168c8b053e101c37487d118414e061fe869526322c0c3df844d270a4e040e2937527061af4271937aa7074e0458183fd0d2a4c649c2936527064e262d1873ea7034e141fe869526321a8458187bf089a466c592938126b2021c49e854d15a640b48c8801ea70f419c1b3538588ce2c0a9c1c6e70dd61d7c2048648a703190c323875f08121bb29bec01326f52c0e9be932307fa1a5498c87bf099e13a42778b030fda004c49984ff003e16cc70b851096074c646458b0302ee01bc78f86e90e2a2c0c499801f19b713fc2d98cdaa6fb0ff434a93190f7e133c9be81c50fda005c5e586bd038a4dfe009902d002e46229bec3fd0d2a4c643df84cf23362f2c35e935926922c0e2ed8b0300254d660de80830bb619129a4c94b236624fa5e5d365179613ca9a1d19b129617043508695099e190c2a68ad326852f2e0398f8487fb2f2c8f087bf17961a5422683fd09d2174c946937902ea101c3b287d326f61afc3b4931087fb1efc3508bcb0d2a113426783fd0d7e1af402a936522ce119c2308d45262217649bc86491752101c586937117c61d9446f87810efe054499fcd2526914c464a1893d1276007c47f9309a65e460e65c8f7c87fb1efc3508bcb26b24c4422684cf230611849849375267a4dec2ec84e70c9210241fe816d080e4aec03a82d906264b1c99f9368a6f724fc61d893ca6132c949bc85d9127e24f449d8771261225129bccb25267a190a9acc08d05f20bcc9688b7522ce192404283fd02da139c9ac53758026166c8b3c5db22cd460e98884cf08f2460c33292b99c36005c0099189a366252a8c1c47708f24c442678b25267a4c843218647224e005c81685bf0ec60ff44a5893b0ee2) (ReplayFast.packedGroup 6 0x4fdc03a817700320ac416c849b029a4be497385c127f3107452c53f796ea0234037816b055a07e499e53f5882e1dac321864927721f1494e935f219a12840a683dca7e74d9427986c50c8619249dc80710cca1f149f283fd25360c4424f84a307aa34829f8cb75278e19943ee531ba63629529f7c32114e54fb619088baa7d7153497753e9820e25ea9a3d34714cd4f9e05b803ea7cb0f241b253e382ee47042d18646a77b4f842a693c30dd20a649de53e18dce0bec37653df87420eb451453dd8e3a4f6e5388c25150146fe00a91be9de31cdc7784cbd953e298c65e8a38a7b335f455f53d787aa05429eac0890e7e4eda9e9ca811b5e297a9e8c73705321ba28c3c31303ea081c0f8918705b149e619b9278a79f099473753cd8fbe4f1c32153cb84260d829e4c311093d4f1e2ce8b74a78b10741fa53c38d22470437453c18d220a7437653b782ce05c49db8074a77f06ec0b8839903de020a9dec0750552039c04253b98c864e0432453b79f62020a9d9d2f106cd4e5664f8a929c3f2bfc8294caf9c3e32ba9c4c393072200fc11b8b82a70f114c5355381837e4bc2877c45314e53866542845314e932b65428ab114ea1c9c56f43fd802605da1c5c7711f9e0fd21c0c4cf07fa15e41c0838b195a176425e84c1272a4c5c27184e90d7e378c70c90ef00de3854331533f8e3a1c9c55650ef80aa006c2268b1100ea06740cc93710f7a25a4701811921de4cfa988c3cd06c538662ec93890ece4e1a656c38b07020ff42bc8cad0d2a1a84569914708ce4ab2656c3fd0af20e2c1c0844d0d2a1a8435f86bd15a6174c2fc864f228e4c5c95f84671bc638642169381276618e4802930b082632b414d87bd262225a44b5896d018e34d46ea890901f64ad418c8377073a290c68f8a4aa767174c22686bf0c9e378c9c087650f024cb48a3842d0d7a16f4283900526164ecc319841305360b1498884a7018e072407d8cad0f7a2f8c4b48955120224ac69a92b5063219dc1be8f21044e33345254cad952a2ae453b8ab314a219fc27f8717063232b29d9c65f0b4a238400a9310a7030cec19c93109c330e041fe857908ce38621fcc7690ec90e2e1c083fd0af20fe42ec84bd097613049ca93170d42138c9c08b110872346c9d980170b7a4edc230838aa76f4e243e585a4a7030fe427484e3070217649ca9317097a0ff42bc9380a7670be417982d8a7031764226866302da192c9c49380a733192c9cbc1930cc54e5626084bd0bb21bb498c8acd0812192c0e29398a71311e43328016a70f192c20387648f7f0a7c37643f987020ff422687bf0c9e451c1fc869509de4ab49c0d35318764da298bc1c52701386604680891c3219bc4708084a61329dc5328319262d4b3e8b18aba9d5b199439a8eaca57f0cb49c347bf87fa0e341c08b490d2a1a8429185190a3a1b041fc87bea55b4c6414f8b318dd21bb42a9873e8f7f15e426787bf166216fc3b185db0c6e18d431792ad2632136437380870e7d4ab6226865f259e1694588843908260be414d8465231240b2598cb312632121423092ad0aa61bb4204864aa55b4c6439f86e9080a1db46104b3188c22cc458884391a360e2e248838b257d2cc622690c31dee198c3f492f700de06740cc819f1662118c07d8315029a0f7425350c3957a2abc5268ab5261229ca598cef9128e25145db8b5f15de1e6c9d98b990eaa0ddc4e1ca6f0de629c23dfc579065a4a4c8a28663091a0032244cb110872346a1fcc46707010e2e20283f905b10e061fe85790d2a1a84244931916621efc1c683810d7e1af456980550ba617e48a389c3090207040db838b029a2fa612a8a671482295453c8af39e0228aa4e1c5d30d7e4c643b493951b821d944988f9f270a0cdc47e802713f51efe00e87bf0fda071400b43819662122434a93190d420ff42bc84cf0702174c31a8b490dce1b0439f8f4b27190e061fe8b3109121a545798381038a270c2d1866e95e70ff459884890d2a4c6435093b6890b18c49c486e6871b17cc86143819662122434a93190d420ff42bc844d099e4ee427785f90be6193c8a38381271a12040e081b707160e34189873f0fd21ba457982c9094e0f549568bb7090a25a46008771163334ac55d4485890a1ef454344859b5e4e5a1c6c05504aa05345338a831482295477092b287173a4c3ae8b1887034c64226838117d216f49ca8931077a0c4c28393bd0eca0e341c5827500a600f40a78013018e1214756815705b21c541408af3277e1dc466dca9119b62ad29dfc947128a2d7c9df87b9150d4efe453831b07ed2bce5798a64a77b0cdc1c193bb807a09d25f4c44d04aa2a0c5208a8717d229521c0cdc107024cda9dcc6a10d2a4ede2bc84cf16921b047a5848126de1db47494f4ba5d64dba598c4890d2a4c6435083fd0af23d2c3df8b3115a61d9c2e986510be6451c3b2846d254e11c44988f10a54f1d9c3f28c149e9718c43ea86e69a572a0c6d78a6096630ff424487bf0d2a4c6459885d30ca2193c8a38d2b08da11c44988f110eca3d2c2a98d231ede004c501841d196624fa788c33d1bd22f140094d2b87fa12243df8b310bf213bc2bc939f0d891efe2ec87be9663122434a93190d420ff42bc84cf16921b047888b310eb61d8c2ed86350dce1cd4695823d08e2348c00a92a69a5711fc6958b9113e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4f84038801927c6022c39f4e5781ee44b2627c0f70d421a541c0912d0d8a0ef472b929b09e6174c8c390db189e154c7cfc6e71d72190a627cf9f189d461e045808927aa1cfc64586e903860b2407c838ea25b105c36084ed2462095439d9257148229541d58bbca1b71d7419a93f89f3f0ef4009823509920c44086926a9caf48c421e832b273a15b49dc86ed1f0a1d6c0f78c849a833e7c665c335066e23f40138926997b46340634c4f8c32470416493428c331ba44f993830e7d003e3b1875b2712003c30c4c4b93e60e3a07bd3a501ed2e6e5468f211aa12e5e32286490cca2dd25bbcdc914f127be6e48a5690bf34b451947cf86fe289230cc7630eb60e64040934700810afe3ef93c70c8d098e3a682bf0e8d03de1c082630cce1f3c07b85bf0eb61d8c2e985db0fbe020c04486a10d2a133c30c86c109da27bc0fc823d25d638a442f90db157527be371829d0c8e059c03a485f8ee2251c5ca92eb1c5232f43b88947176e2e545da8d251b5e29ea30cc6a10d2a0e0426784f30d8a4d9403886ed0c8e2e6c14093bf02ae06cc30c8abb156e376454946198c32217c5488a9d156a16cc27f8d25172e144242fc771128e25345ca88a71196217c6578bb5278a350242fc3c927ca4134064815318d601145448c4f153503de1c082630cce1f3c04486a10d2a44b4322856d036605c49db80830dc603dc3ae87c303f24f3c75742e599961aea07bc2630cce19140b8808303b6059c896856d00ea0e043e793b70dc61c540dd81b302ae1b1c3508695099e1d943ed8e93062e49e407b84ef0d8a090418b81db0566461c189804505b2105c62592ff05ca2a442d984ff16ee145a172d2ff0ee2251c4a68bb7114e37544658f9d280236ac1fa83f305ca0a5443c887510be08043fa898920b103de2b68075056619140ab84cf26ca03dc28f85230d8205349fd90db1df23bdc4a3894d172a2edc60988a71baa4ffc4f78bb5083a35066928a7a976b349452c49efa6360fd41f982e5052a21d49648f9d20b11f3e333808901162dd4321875b234d0ab6009816b27a201d2139ca6914e2440c5374263855a13bc27885d30d421a541318ae3176a1d74362827300261cdc9e893bd06221ba403a85fd13de05ac6a0427387020ab42778263176a1dac2e986c515c6133c08c827319161f3c9e18deb803e24fc6ec893284e74bc40bb85fd03220634139861e9a83187c6a0935d018d2ed615685d304c62b8c27784f10d421a541c084cf0eca395c9fb87c927861b9c374863f0d8a4fe46f580bb002627bc2fe93d105de187c03a83d503ae09d40d08045082e4bfc5da8c4b9576312c5494bb599662a442d98517176a231aa00cc4f14f14ffe5c689889b5729a42d98daa9bd70104042803d067a0aa41898deaa7f3370419b83bd139d4fde2e98ae319161f7c97880c313e61cdc362801517064e7c75a833c9caf1f6c3ec87150e6e004c70d801522f224ca131c2ad09de13c42e986a107024a3497885fd27f21d74362861f244a395c3b88947129a2edc59693a907aa098c32187c51d1e01d41898d3b093d3a3e0c88e8e84c71dc44a68b2d2752251c5db86c50d420e045ba808d04c601d40bb831300320ac469d82d884c71a8434a8191031a4fdc131849ca7f34bc434a87651bd2030c0c8818d0c3e4fe494e86c504e70f540a5827309394ff63e484a2a7f3370419a83bf139d4fce0c684a2a79b327c5344dab9aa229a2156c381099e36ac2df875b0bb60ab401792f90e6e4f0c96852f9a05a00545cc894a855b176c3b1875b0b7e133c1568665258e4dfc3b88015128e25344a28b95165a316c97c86c10b7e182407d93471a4a2a6c54c8a6b265e29129a3c7630eb608dc1cc52f9a58e1dc44a789091e5a251462d894d165a37544a38b9505b6076c36293a923e208c463591e317aa18243039007256a04244bd52bd8642383a8f8cc9f15110ab62ed87630eb616fc3508695099e1f7c38a93c7258e191c3b892f102ee251c4a6807100de06440c68b95176e2cb4279935f0d82434424e8ec90e7a0ab499081f9043a08f41df91f125734bf455851f1a5921e7c95e93f914f53b263b18ed725a136ae35086950702133c97c8ae32716147c29186c109da4ae43ae876b1b564d1c3e287cf0c7e4f0c374937f00264f441778075279a32bc86b80c71d92075c8ae839b01f647c454e8d2516363eba86bc19b21ad47c63b8894515de03ec8f88a6b19ae29128f8d1f10ee14f36072935ea68f1a54571938b09da19149e687c327861ba49a3807527a20ff29a3c06f02d64d0e04282a8a5731a5497c8ae3271613b436085230a3e133c3b292b927e64d0c3e493c30dce4dfc31f80bb00260cc405f93d100ea4fd49a393fb95762a7c5318a390b82035c6355347a7ea4d1c86d53f583ae05329a3cef91dee251c4a28bb718b634ec0d081d7268e1e7c20e8bb114b14d0e34a876515c60e0432287df01861cdc9a153f39b820cd419b8927128223f449f8f3d11fd4ae65718381099e1f649e68737002a4ae29e6cae307021f7439b8013268700549a14dab9b56190a9c5d36517964f8400a52f98702133c97c875d27164f329bfc66526fd4be61c084cf258e1dc44a78909128e2edc35086950eca1dac9f9851f0a461b0427692f70f3e105c9fa8b7527e20234332823d0c8a4bc494e935f195e) (ReplayFast.packedGroup 6 0x2d248b749ef92d221b66fd8c9717361e2496b8c971bf636ac27f9382871b4d5c550415381ee1af435f86a10d2a0e3443684f102a617e44f78bcb238d4c6e6578a85156e293c5318a751c32089c38e8adf073a3552972c02714be28f45138a53044e1c741d184531aaa2b7a8e3d34104aa29e45208a8114ce2fa627f9169044e1c7435d4bcb8ba61afc5e549ef879a4e420a9c86d09e203dc35e86bf0d2a0e344f78ec90ba62f2c0a9861517d1054e2e98bcb02a617f272bca3d1ab2294a0a9c5d300ba395c64580550cde06e40e18be907b2054a656ccad157d35062e993b9251a2dd404592f097971da46a0876493df21b427880f70d7a1afc350838d079a3ccc975923106d20d84077831724820cbc47e893311fe250c48584ff08a60e8c8e3486d81ee1af43508695071a0e045698b49179601cc03886bd16923b2435e936504e21afc02a86a10d2a0f344f78365277216fc3ad85db01ea4b9443687850286129418a82ef05e207e4968486d879a21b424c915d21b6054a972cbc9212603ec10e937121aa4b948e98bea9d931af498649ef84e227bc1b385db27710e361c680f70fc238fc3d687af0af22c44169869515a50e3607b8ec90ba60e043b386950d421af427887650fca48143ed87d90cce19949a1838d17164d748a3863127164cac9b792ed94f24c6c540438d8fca0e343c592ed04e23a3c324536f8ece1a8427887e526860e043ec87db0cca199c90285d30d2a1d9435e86bf17164d748a3863127164dbc994d32914bd4e2e9f093c100260cf29b7d36f1b5e256c4ae895f192e375448492b51a3e4e0e546932f14854dbe52b8a2714a6381c52e535d8ba617f49dc80bb27e20cf439b8014a68730541e692310bee0da2999c335066e007a98dca2b14ce381c53f52ed8ece1e143c587db0fb24fc433386650e6e21d4009801506793b2607b876707021a5435086bd15a62d249b2807104e21d943f287db0fb2199c3328ec927161cf24f7c36706c20f4c07a42718ec619242c68de881ef1a8407b89ef0c9e2d24360931b04e21cec55a8abd0e3a193c54e8a830af2133c97642718c9e133c9b7864f0af2133c138531ba74a27ba97fc72110394bb69758a7315be25a47018d24976b0eac6084271a5da4bac13880c90ee2251c4a28b9516be17a45508a9b1f1229aa138d23104e24d7a4f7c0f7176a13bc2fc8579099e27bc54884ff15761b1455a85b30a22231c5db939f1a552dde0ea83dc93df03dc5da84ef0bf215e426786c5273e1dc44a3894d176e232c94793d30f3e27bc20e8b76a51f2adc6e48a92976b15e435084cf0cc62ed455d8a9d1a4a380c4ad8d2b25260cbc66dc331127d2ed60cf819d25da1dc49aa8947172a2edc6d78bb5252609c61b4832f06620e6c9ad40f781ee4bfc13887b3251e4c6c55e8aaf099e1c9c66d531b81ee4bfc13887b3251e3ec498752ff81ee09c43d9928f0d2a2f2c2788baca51f13b45d64cada6e632e4656526b811a08e2708d26b251e1dc45578a911c222a72964c67f22d94a3e4a38945172a2d7c3dc8727236b349454c487581022e0c1c7427184e203dc43a91b4a43b2bac14a51bf8de61d22761d23124390a56761829514fd46d68df86c11d9e46d4877ca8321de430a8dac6c11d9e3ec699f8d669d9f2ae455e8ab314a24bd453b4eb5a67e304243ac0f71f6209c43508695070221d496492ff0ba60ef475a93330bfa1fa430f813b021a04fc94791b51e953ad61c086a101ee09c443a92c925fe13c45a59187099e3ad410e8ecf0ee225344658b2d19d62e6a767caaf1d9e49ba97fd187267e133c3dc896918021dc496352d39502009c52f52c990ea1b1294dc0bd007d36e66dc8a5ea4d741249694fb184e2022c5ba80f71f62174c2c651bfa30e469c99f82730ee225344a28b2d16be2b7c53f8a791ce62a0286dc1c321b5469e54190ef26a1461e9878abca1b706ec32350498b822a827d8c08b16ea133c30c858c977f4f743dc46198b7e4b1c3b892d30a3f251499f8bbe852b33e4540427181ee436c14a86950702147c3628bcb0ba613c402e86190fd209c43b687651d6219bc6454eb1831a37a2138c9ab04e2128a30cc5d300ba02249ea873f0fd21db464586e90eca06e40fa82a90626128a28fd0db052a03dc350869507021b0427687e91f62186428f805d8aa6017228fc3810d2a1a8407b829521b61b043f484ed1f621864337851e92630a64291c30f05b1147e36085230a3e03dc34a83810c8a4a74978876d0eca030c6f4806f1d1e4fd48df83dd1d62021230cc7630bb6412430c808d0aa600c449886e70dda4f8c323831527e53ec6045808927aa1cfc4eb84a303a606e403a86451f6241262ed893d11fa24fc00f88ff22660e948244619a382186286dc29501ee1a541c088750d8a2f2c1de84f10fd226ac24f8311062601d474781d3219e46fa7a5c03f00823ad2018c5530061395e9ea92f0989f0cac1db836090eb03dc35084cf09de1b042768f4a85bb0b3c2254295989e03dc34a8e57179613c49188caf082e1b1c86d89a914322a0c5488abb157a2ad453985b30e3a114c6128e35273625a44b3896b0dfe416464b88a71baa21d474683f10e9a0b7414a50dba462105c3b88947128a2edc5af90db27ba44b286dd0db182244b63cf8abea1b71ee499a4bcba6ca13cc5e586e70dda)) (q (ReplayFast.packedGroup 6 0x31f49d942afa31607dc26084bd070227bc5a885d9097a16343328017003a006c3248ebf00de0abc0c68c7d1ee2099418893fc999f29ac6678a2e84cb0c4424e8265060545c63d984e522e1462e8c584310f66462e0fb84bd098227bc8c552c1953e1dc42e0894518b64e528c5c4cf09c613a49d64ed7882e0b62708d06708192f5e8d98a9a8a470a5c2914b5183ee12f426089ef099e138c2748e1093df17642c6805d27c2005a15fca5f153629c48658a3483ef2f5c15f80f71dae07dc4f786430c8a4de49c88b3d16ea100c169808d0d2a1afc5a8516995662a34556933f22b745a461b49ef81ee07dc15f8ed71f1e19242008bd713de1d9c874c6950ec927be07b82bf17ae07dc76b8f8f0c9210041c089ef0806163434a86a10d7e4ce45a8cde3259527be7c79167010e177487441f79dae2f5c15f80f707021ecc0fb937927220ce48ad41f79f1e459c2c681f70cca177419c8b5100291776042873d0bb907de8748339081a07dc26786bf0d7a378c9b8933f13de1ee2874cf8f22ce24ec8b3893d0d2a1afc47f8de3255e250a76bced701ee0afc34a93e30ada469276bcbd7057e03dc1c08deb1dae2c949158085010e0a7c20688c121d21cfa76bc38101ee37ac5eb82bf1dae1d9c97c801f213b133c34a86bf0d7a30846f188ff126644f42d984ff044e14444628b5518b6462a76bc38101ee37ac15f869500ba3e7c31f840f0676020c3374e8189b218fc75b4def8ec218fc6f74deb86723a025ebd2c1213a0afc74880f70702133c34a86a100ba2f5c3608ed727c615b49f1863f1d6e37ac9ead3e30c7e3adc02e93f5082a0a7c15280750336436c9ea9374a1b724fc86d8926a7eb0cec1ff8085232d3b5e76b93f31bd74be46f553f3a68618fc207833b1b9e24fc86dc01f127a4f0481f4ed786720a9c74c81f89d530cec7544bd7a13a436c15f869500ba1a8496080f71d220e0426786c509de3b5c9a1863f081e3adc3ae8bd6a7c719249eec4030dd9436e35086952582427415f8e9101ee0e0426786c509de13b402e8ed7268618fc86d8eb786723ada86dcbd70eba105414f90daa7ab070c0634ed78cce4be49bf83391dad4be6333833b02ea261c9ba4ed79dd23b5c00a52c1a13a03dc15f922b053e1a8497c93d525814be607b909d057e48ac14f86950dd21c54350864502e6190c2a98b250702133c9ee840d05b20ce419982f5127e23fc4a186c521ea13bc3a892f8a7bb427407b82bf27ab10b491553cf84620c0a98ed33f0f71462e64f87510d71427607b82bf213a0e048c584cf263a1b049ae93911f1e19240b6807509e238429c8c6430c8a15b40b68074a6bb0ce49ae531d86721b14276931d1f1e4e44324531d86724e44322518b81ee0afc34a909d06721a841c08b9702e605b49e786430cca4c7400a8e9904621b14276918aa79f2e5c0b683390ada4e2a9a2c42d0819427607b82bf26f23e3c8b3893f07023a4449393c112764d1400f909d12794f0601f804107360e841c7894297af1d9419d8bd6a68b0afc07b9379099e2e5c3338175127e007c49d9103126613bc9bf505d88721eca5ebc93f124e007c49e905d11fd18f667c871917ad186614d81f885cb4cfc6c142bf8ba60afc2ed87630eb61d7c07b8381099e1afc35e93650c3213643738041126600fc00f88ff0e2a0e6427f91330b66089c1724619857e03dc70a875f057e174c3508ad30ae61af4283936501ee3a441c08619268a18f29dfcab914a24ac453b463d8ec616fc9b89005267e4b0c33f863d02e6103c20a84170502246486a52c3951a3734556463da77e105c2df900526e24cfc3b1875f0cfe4b0c31e90d5082a0a0448c52c3a5864c7410e91fea77f1d8c3af840f1d3218f4961931ca68b1a843b1875b0ebe1f949a249198de624646c953bda51e21ce43993a8a68b1f6c74586651dae1cf230cc5db0ec61d6c2df8927008224cc01f801f12760e6427f91330632288a15fc5db0ba616fc26793450ba6186415f936501ee133c26c93ada6a645f63b88947172a46d48d98a9b22062a2230cd1e101ed0afe2e980f709da45f407b838109da176c2df84cf268a133c15f93ad09b218629d6c7630c824e6e20784150592436e2178074857f1d8c3ad90db0c7618f426c840f057e105286dc7630eb6375c86d8647272305b49c5c07526bb10b48ad50db8ec64f1c3208eb7854e1052748c0f707020cb475b90db0af217e48a390671d224afa86dceb70ba603dc86d832d0d2a1a8427887650f02451286dc0f71d6e436c2fb935ca6df0cb421592d4a6bb1a8427892bea1b703dc75b85d3070247ec2fe80f101d20cb435084ef09e2451483380750736103414f829b127e24cc4a0801f127616cc38b86f3213d3ade07b83811d6e15e45a490670d7a21240ba90daa5b324cc882d105003d444e118911298d703246354eb781ee1a846a28eb6857f100c15082bf25b24d726cbcd971b254c7698e8014a6bb199c00a52bb865a10ac95d4eb781ee0e0475b916721b63204362535789b2021c9a1c6e727c21cfa139c27314e5436e350832d0d8213b483392bf081a21240b68739275a0a7c14d893f11fe24ec00f92f512853ade196856d20ce1a842068849257e05d439c829f05364cf25e5d0db02252e6e0468eb682a74f9c01640f781ee054c5cd864f22dd2e6e0a980f70d7a) (ReplayFast.packedGroup 6 0x4ab498c854d0aa601d49a4801284db03dc9b38087010a4d5c00f873f0a9a1c7437487bb053e2594226922b00ea09b40cf819913554d9e2aa84cd0dce16849a14f0389b20a9c0fc85530dd20bfc39f45838b064da2659c5d90bb624f23ffd3671565160e310933f0ffe19f498e896912ce25ac64b891b1baa3ec44d489e5156a2aec557910b070247fc37980a30da21b4c3a385830abe12cc29e81e31e052f065e087ba8fff32cc99f83df01ee18843558217263a25a44b3896b192e300448d8dd50ee2293455a8abb155e0e0482086f30cfe18f436886d30e8e0ad42c1855f09661ffa9fbd1470c014b66346868b25b132ce65986c1263a25a464b8c010ee22a4455a8e73155d4fd62ec86450c8605b42a48074a36b2ac46b98ab699674cfc8da8cb30cfa1d643b0868d223a05d420a90a5081e0a041558417263a0bdc4b48c0127ea2ad455d8919155d4fd66088ef907360e4288ed11d22154f8e0ba8b25214a103c3259147033e4ece2b78662a23b1a3434587610eb219f428c804111fe0e6487a911c996746d407b8cb302e61aac4b28695067210528dad33f1df64d72659d39701ee1b148da821b06722594206841719662ad455d8aaf05ca364a659c417267e32cc5278bb514c546d64b2933f0cbe01cc16682d3041e46d49ae8997081a05d43b18333127e2b749d6c23b0606005a8dacefb081a1d8c19d833304763be4181894d165a2b7400b8feb236a449a56ecadd010d4e5e07b86aaa6ff2edc6c94619885a3a6430c535d889a11848614efb889a1eec2308efa8d2b259434a821aa6b70f2c945534983824d229aac01320594d260ce80c699b3170466c513d866644f299ec44d08214b2e211879ea58f17ec30080ef0c3d3aa619685d3003205d459280e91d52193410c92bea58b42948a352b385ee0e3a8dacdf7127546262a78016a2fb05d42074c1d80e63072754c64b0ade419c740c84908260be41554bffa2161d9435585d9042224fa59ac927128624fc47f886d874a4aca34ac2d308211466345868d007d0e063c48aae855f176400b81730c9507de54a8163157103de28c886d01ee4e9428c40f7870203dc00d81f70a32195425e85d9055e192c0bb808901162c44271801d0d421a542bc8bad0d8a4d0c1898bfe8a330e0407b84bd0bb23aa41578b3503ed0e0635086951d520abc0fb85790702146474086bd15a63c4c9b285d90fc24e62740c519274a45f2291c0850e7914762d98a888a331a8434a8ea9055e07dc2bc85190d7a2b4c9b285d90c9621b49cb45198d421a5475482af03ee15e41c0917d1622195429191890a3214742718e910cbe3a0427184cf11c246d28c4d36509e616f43df85d90976197c32585a502e6005a8becea9055e07dc2bc8381099e45f403a816d033e3b34207876306720cec325933d0aaa154c152808323113a062d286350c723a028dad18902e610040415189a05a00548c4517d9d5207dc2bc8c1ca1d329141138a6a966b2cd4325509da5fa4b12754c2af07023aa484e87e51e25427675481f7228e19442e982af0af20e0434a86a10d7a13a42de80f71d223a040ba863902e6148c32f85070b4a496400a933f003e24cc49d867f22b5384695f832d058e3842754c1f70c9e451c2e982af0af20e04267869509de13a407b909d1d51436e00f8c91127542768a3829f0f7e18e44cb4ea9a6ba3a040ba801f12764d4c64893bc9d231efc14f86390aa6100485293f508213a063258401214a0cec99e4c7d85921bb2260ca4b14e2089c96d42af855e21b42604159988213fc0ac4c7b951a18be8638a988bbb29e48638a7a898307dc2bc8381055e13042ee8663033e066403786bf26d5177626081f7228e19941c082af0ece18cc31790e909d203dc200833b003e42742ee44c1855e1304436c7e718f5130615781f70c6218bc2bc83810d2a1af475c8b9b0dce130427992cb10d913060fb8633070213a48a380f708023aa485242af98fa130415784cf09c645f454e8ab5218e2a4259dc43916752f5e963935517ae1dc44a38b95176e33348da4c7d89d20aba5cbc297132f469420844c1855e07dc31884c127c200c400b866726850abe0fb86330c5e15e41c084cf01ee3a4489c82af132e2c4432790e908020cec9a449978af218cc89c862f099e265c874833b0672436c041937e932f18cc8a38401214a0cec49d893f1282324400f440186720a6c20a42af83ee0e0407b8e910c62133c74082af0ec20cec1998dcf227a1bb449f83a1053e451c9ad42af8af218cc89c862f21d107de0fb801b0bb212f426082af0802265c32144018f661eb4324858d265a100463e499783ee12f426089ef055e0e044cb8b9727594dae3b387e50946462e86887d8972f199c2ec8b9700363afc03884bd0ece007435090e926d61f941e0918aa6d74dac19e53ad932e07dc25e84c113de0abc1c08b9b10d94dae1e6923126d54e461e6836090db007435f823909c621b498691d58ed2475299cc32d0ec94b2e26086bf1bc621b24cbc1f7097a1764324816d0b1a265c33292cb002d265e0fb84bd0bb2163426089ef055e0e0499c86bf003a21b419987690782265a436c86d0d7a4dc2436d31d12d2133c271886ca5f31034177849ea5971a842738523a34a148c03a518b9d1e3afa7b8c3330ed232da157c1f7097a1764157864296a3))) (q (q (ReplayFast.packedGroup 6 0x115c7ee881700f6228c443902d083a0c6c38e879d1c4e256c185888d18c6325c15d8b5b069e398c09083b2a05b1a2437886ff0dfa1aac582820b042a05fc9148f849f531a242aa936723363b963258193212938d62d7865f07e22a0c0138a61076a16bc1f8865f1506009c530832b176a1a2459a935d203e054c10c82111f0a24fc2a6807501ca3b925dac3f1157640b455a48eb91d64c722d7c3f1156a1c7432f8a83157628644d48b3514e62b7c4b3896b176e37545da82410d822a4458c8217234e1a2435586f1212a38d43a4817f0b5e0c147ed879d1032105c44383c9252a0c2c28f80eb05b60cbc02991c8976b0fc45398ab50e3a197c5418adf12d2325c7468967176e34d455d8a1913ca26a4526822719fa1adc340810715fe4162561c6131585147e10b86891f521aaa1f8c3f1176a197c28f8770a6f7043401f415386561aac1b287590d161a340a9451f8a3e1a241958b351a321c549bd901f0d561ba437382190422027c2a68075010a03949c7537b8d3e1c1c975535d8d3e1c1c89f52f381d60da28e2c9c3074a292c3798a489587174c5614bef948229fc9798a66976b197c598c771128a21a65af8bbe87e3197c1f886c104aa1b04434423793164d7411b8b3090d34b4c38e8bb487e31dc432f86c507e22fbc1b58241238a25145af89e9143a2a4c55b871d181221a28e2c65f17de25145af8947176e1ee46d78f549ea7304c5db9221238a2d6a5f7c77117de2a021f8cfb10cbe4dec65786890ee225145af83f108a62fac53843f1928a2d7c3dd8f551ea6251c5db8c01083a488437883f0a6f7197c53c8a8114aa299c38e83a10ee625344a28b2d16be316c3dd837389fe0dcc7364eeb8c76451c775537594ae0e84534536994b20e845354de194f22a048818a7e976b29045da8a54970f4a2c48548a98ba603c49fb43f1915225a41f887bb05023782065c0cb11c921a627f894d165a2e1c61b86bb08aa115c3418868a6bb07bc4c55349883a0c6c1f8530990424ab634190c0a4770eac1d78a2696532ca41a6517d94820e945334b358d3a03da32fc26d0d3e45f4383909502da2cd46f2865ea2671e7455f4de5a34a21b259ac16d065a419c94984130dba44ca32fc26d22fa425438487070de23794360865f156a2af46c58aba8cbf05b4378865f234a44cc36e8555132e104c424844d06722cd232fc19f0ca21fa49569309089a48ec32f52ad9df225345968947176e2e5477b879b135a27a45278a6314ea2adc54f871d044e43d484f89b70d7537963788de5156a2af455d8a9124bb1c74835c79b12ba16cc8354de58de23792899d1670c921d8c2ec8413081e0a9c8994de58ee2251c5db8de5230b2a546b88ab89bcb1e6c6f28a63074229d26f2c773128e2edc3cd8a93156e1c746f25181a67e1eea8bec9ab156a2af455d902d92222aba77dc39907220efc5e54e91885a377e165840c9b374cfc77b8c1093573ec43ffc7ff157d21b6199925c8cbf127c25181d707b918ee8a38c8a8b0711ec23b84790026113423c847b224e40b47f5886d13f50ade27f8a9284db03dc13682b70d121aac80f858316223f4c21d80750a9a459c9ab45838d120b4c9568e911fa5122624487ac856f0adc31d85830d1a0adc345893d02ea09b44a88ece8b070adc2c1863b8d82461a2c1c2b704da03dc355863b12ca3b3c19991e116220b4c230840c856f09b42c187610cbe442c0ba89ab0d82478458890a5089a0ada4d5c17523c22c449ae90a48cbf160c99f826d0cbe1b048f08b1108721dc44a28b5f1bbe1d84207817525b1197e2c186970d1a1a2c3b0826d23c22c4421c8d1b0cbe0fb44528175091a429232fd33f1df61d848be911c8b0709b407b86ab1b3626ac13680f70d5618ec32f86c512ca478458882d3041e21242c1893ea27711d42398014935709b407b86ab1356366e10a8d9a935709b407b86ab0d8a26ac1078d9b962247824d5c6ab0c76259499f865f04360b4c424858311fe2ed4493458392ca086c16988490bb22b742c1846508c6005a424c33b230118ee8fd82191621160e10d82d3059a25942068695066605cc9d6426d81ee160c3448d9b109209b480f893d0676176c0ba89ab00624d0c2a6863b2632071492c501f8bb24d9a424c84900624d0c2a6863f0aaa24fc19d901f0c7718ec833840ea03f4c640e293549b371a2419c84d9054e3c0c2a685530dd2083c03a873f02da4c6475b4849909217642ed893e90934d9c4d5893e84db160c34480f704da0cb43558217043208444c5901f26ce366c01893430a9a18c431f9067227639fc4249375226711349bd501f8bb2176c9ab801f0ee21534320871d128a419c5af8ddf1091366e3449367135630846cd922b26ae021c0418085228e1534952866284db160c344826d00624d0c2aa863b089a4c640e2801526f918ee01893430aaa18fc31d86310a9a3adc9ea93f284db09b43b84d9b8d124d9c4d59357128215342a98339054e4d240fc426d8b061a2407b894516be407c13685d90bb64d5c2a986411b360a9c75b86e926321cfa6cdc5d90bb64d5c32085530ec61d6c0fd8927010a00fc00f873f0e3a1ba43dd8965089a46142078d9b226509b607b8583203e25145af868926ce26ac9ab826d0a9a154c1539349841e1ba491580750e7e4c6476649ab867605d49f18b250c96) (ReplayFast.packedGroup 6 0x2ccaa24c4b109561ad29f6d2fb27da29c2951c54d2545511e1de92790721511623784711405510e189849c926f2a1454f8a750b8224daa20c45115b550fe54f8cab14c53ce64ef8f391a4d50f623d80832187176c86143fd836606341fe53b38946127c1e58d210c8a192c0cc93b2a8772edc5bbc79f082e2ddca165437950a2ac4a1b8a4e96ef128c5bb849ea87308648a392c6a86f19fc4e38a74a86319fc4e3542f928a2bbc4a39431285e50caa1ac56f0c9550ce53d90e91de629aaa18cb81149229bc3a984d4a85f170449c4ccfa1d2333aa16c9fb083a3dba895c32b225550ae6458d27037a4bc2158c68d05614c66344931928531ba404f86aaa7ab0cec96249618aa64f5242dc85b12c21e7aa13c22b15fd2e0654c877114fe2e0453749c7928a2bbc4a68b2d128e0e941138321138d509605587dd14ea1c546ac409381262812a11c31920f94b1631992c4a8432b6c35c52438ed6490aa0fc5c126a134161fe80171a0950768c485588e532c14394872b15ad506e18d907ca8330f5425252a5802a4a92a0bc4791dd2021250bc76b142d50562e9864525e218024f7c68f0aaa27ba454c06f115140b68168074a8271d741b14d3788ce34daa08c4710cce1f724bbc5d912ed503e4da8faea81b1d0433853fb853e4fec57e893ca8174ee4693540995ca195458787b0a80f15349dc54058b823d12a01cd6514b950062b585b90b2e1b9a9feca55075a28aa9fdc29f10913d1678b8f44a7f305d404353f78eaa178a8fbc5d323ed4fce57287b2a7c716e429553d592e64192930d1470bf508c61189260a42717642ed921299930e8466453ad854e07e29c7c195032e0d8a9bfc61322ad4a164088f81250a2bfa9bec33908253eae0e28faaa6cf0be42075351863634fa99ec0c91a254c3e6fa837aa60f0a5c20651f38b8229aa81dc33523e5024e04c809320754aae27f8ee2a5430ccc2309253a34a346a916c90f188148a68a3863b0c86153439c8d26a44b00743479252840f081c14e82d8a43b23f46d78926a39f038491251cb8a9a1362680c33b27c6340400951a7a2c215343765161865a4a8403a4ee98d220ce477450ef89b237ac2a691a4a1870cec9f15065a28e48b2816d1470ba622a407893069d9f22a403a4e6380263faa71acd1b1cf64aaa6cdd0af0f6535766ae8f2c9a6f419c1968d1b881e10340b68cbc92ef1a3c4bb4cf7a4620cac2309153081a32f614f807497fb00ec01c86b8976b2c4491548858a9a15fa431d1190f3d115e69386131f050f9e1d584570ee50e064b383e726fd0c2e6758aac84db01cc92241f798c24882090c38102422cd40fb86890e0a09b435583b3197a4d020fbc38102422ae455e8b3515661c5c0fb844106161b041e48217152a0d842d987610d561bc469b430b870204840fb8bb51d9d07de1c08ab915661c5c55e89ed13622884431934104821b0454a85b30ee225344a78dd5165a242479f81f704c635cc58084fd05be0c2c4418885103a2c140e5867890c70e0455e812115722acc38b826d0de22f0c0b689511d9e4cd4360909f0b662a5229ec0e91a4d0ece29e88628703048459a83b307021a2438286ab17fa32f454188a304a92ff659a812107021c1434486ab07662ff465ec20b042a3e1458893ea97fb2cd409083810e0a1a2435583b311462594376854d25de2c4432782b30ee24b4c9b18947128a253c12a8b9518b624244c88a5525ce178c64c8faf01b226d2451c44110c708645888fd28a7b0b4c3828689042242bc2a68f8487030ecc310933f11460dac7d88ab515062abc33f8bfd04821b0454885b3263a25a44b3896b192e246c6ea838119d63cfc3a6826309f213f416f830b1106218c467822f0a7a0a4436b4bfd9f6204844518bb507661cea5dac32b076a11041b0869f1633086458887b292572ab4790874691470ecc4518a8321de29cc22986c126a1228e1d9921c902f0e6c9798ee08cbf2eac14a45af95022b7c53843b3824209b45e1870f0d3e05b421d8d1b076641948a243b3824209b45e1843b02da1c1437883b30d824cfc7d88ab515222abc33f85b30e8e24b4495891b16be1b4c3dd828126790ece090826d178610ec0b68705267e1c3c37883b3155e19fc2d783330826103c140844d0da63df448f896a8b5f2abc33f8a4d156a29cc861932f089a243c4cb83f1923633da1d9c9511b35048659a8121157a2afc55c83b307e216bc10b832b076e313c28f841723962aca2d7c121157e197c5438abd17fa29921f8c3b30242197c55e83f126820ed4344832b166a4d7480f8153043208447c2893d0a9a176c03a88a901ca05ac8248771128a316c65e43f194a22afc55c8ab322c21c5c48792fd125a251c8df82470ee50ece0908abf0cbe2a1c55e8b3507660fc434485af042e0f24355851f0e0e42543b19241273e15540ce93b88b5f2af4532933526ee115e7a9894687e31b0498743b38cbe04845438a7706422af455f8ab913da26c45108a51074a1dcc26a894708a2113c5db83b30e3e473a1d9c227074a2a1c1908773128a2bbc1bc894d165a135422784511362288474682bba7d21aea090cb350b5e2ed471a812106560edc28f412187e2197c0908967176e2c62090c3f11c6a1b045488b351576197c5418ab50e3a16bc5da8a6109fe09041b58a1913ca26a43dd90691812)) (q (ReplayFast.packedGroup 6 0x1cf417a82ff05f602243608b35282a451c10a84d5156e2a4c9d485b309fe24545968b7d129a14543bc80451c15135610a8771128e2edca14879f0d263b5a22bc6c1017e099459a859d0ee2251c4a68bb7165a4ea4a14875f0ec21a5c96c864b01724f949a641378c3a473205fd2b70d82099409087370e6a1c5409b89ad13d228745428a030ee2293c0d1894d128a2cb45779041017e1dac3e187d114ea509419083a5044e135486086bb089e140c41040bf84ca1c5409b92b70d82293c05f8771129a2cb4820894515de048439a87371406068c5428a1d135a2cd45bb8a7506420e9411384d506f21aec22793e8826f4adc360826502421cdc39a86890e2a2cd409b875b0eba1dac3e187d10ee2251c4a68945176e37545968aef08ae2b24355809f24922bf4376854d2876084410c808300ea05c40728645018e067c63b4137817e4adc360826502421cdc39a86890e2a2cd43b88947129a25145db8dd5165a2bbc22b8b7715921aac04f924915fa1bb42a68efb0bb618d43208083041e01d43cf847103a6105c0e3849d034204dc08a4efb8eca3a4c0f68083043605c460e864496ef1a2423f8b770ec617642ed8e290a16020c30e80510a5615ac2dc87070aea1aac0f48efa96ef1a243b292790b1f466c60e8ee488af3dbc5c18017002a004c90e88b91fd623cc019801f1fee30a43cd900f2082449c37e8321074a485c87a40bfa56e1b0413281210e6e1cd43448715166a174ca1780bf135a28745428a03149e068c22b876b14ea0c8411383a50ef225344a28b2d15de316c6ac83791de61d44083844f07c1115e0d18a4f150a28744d687651d260c5c93c8ef71df229d42c7894d128a089c87a844f165a2bbc35d83790d064fa205fc121166a1a2413287350e6e4adc36080bf0ed61f0c3e88771128e2edc56486ab013e1bb42a6924916ee086481643e7a006115c64540bf8e6a1cdc1f381a3285e174c34487150eca3a4c18b92790ee23bdc4a3894d129e2edc6098dd5178e242456493ff0d5611c40fd81ed0436020c1598171017e071c0e493d30f3619ec7ce85ab0e8a2edc86c8f5320ae28f452989c5103a08b412950d994824364533542f8ba63b943848fa325830b1c57e43e78d1250547b78013228e3fac7d183e7043227ea95bcb350d8a48a413292c1166a048439a87370d8a14244bb8771128e2edc34492b7024211c459a86c505461a243cf879b082e1bc48d886ab041609ac7c2849d0a9a074c03a52b7a43a085c8704ee58aaa466c7729224a453174c91482a3842a3e8a132c12128a2099415192b70d824bda95bc265156e2a4c15192b68a3714d476042a3966a0a8c36282b104ca0484a288a750546293c1d28227150a0c8450e89ad153e1dc426a894508a2113c5778c5b0b820de40838d3f07c31a0c4bd860685631a24a29851b28290a8e1328121166a1b042de85bb0a124b04344945319162214a0a42658242514415882650d820a8c5f78771128e25145db8aef0f3e3fdc5eb879b285e107c0148569238a270c1f0945b199a28444ee8a4917024ab440a542f97de1e6c8e289c3064250ba5f7cbef15021c5c53f4d9d8ec21a5c1b042a38242514413286c10ee2251c6ce8bb7166a51743ef875b0eba1a243cd879f0de2105c37386e927761aac2a6855505320a8c0448965055a01d404280e506c6031c1e58116a8bb2b2498c4d9d8d12154c6ce86e684cb099415886c5024251443b88947176e1e7c20b8b3528521d64a2a87d7091a1f7aa2ac771128e2edc33e87610d2e2e041b08ccd27a550a63cd86f10d56085c9a64265966a04842de850912ee1dc44a38bb70d8a3ab43ae930304ca11c4237921c84cb2cd41588771128e2edc132808915924eee344942884cb2cd436281210b7a14244bb8ead0eba4c0c3ad8689243a4e4c32186450a9a0ab484a86dd031a064413242ada7860ab404253938d8a0c443448b352546198c0cc8193033e099424e864b0dba46c290ec01500264872981c3c90a3d3ab63eb87df08e211bc248848d2632024400a80130d3e4eea2dec689011a154c4b986ef0dce0aa4383801d0a0f16f42838eac85630ac40908b3526064e4c3ef87590ee2251c5db9455282a514ca2b5455928e2edc2e98b350a36515c8018c8b0c86349c309816702e23e0ca2a80750ae215243558211010551564a38bb728a93b0633f8ec0a8b72ab4a2cca712862292aa2bd455228d146e2e994532006322c292851b1109514e3289147212a3e8c16386e8a727174ca15847108de194432694531a094c0e09082b128a22cd436285bb0a121dc44a38bb727261f7c3ac9303228e085487053038ee225344658093128a316c59689470ba64b1c6459415195e055c0d1888504e64c0498183a11ea627345408a79289f2f641b9488582ce42544dc8885276d4e4e59a8121285611bca27914685630484a288b3501160234a0a8651228e0ac43ee87d7089a514c3ac944f0d8231843cd86f1238a270c9c986aa8563048459a808b282a451c328808d28a2513c3608c61011a0ac43ef875912e651563cd86f10d5608649a649738aa625ca158c44d0922121ca29879b0de247144e182b1272708649d88caf2725514e84a9318a8a31dac23687dea89f1b1410a83130ee2251c5db879f0f36105c37882b19f461aac15882d8a89b24dc4a2544b8a02) (q (ReplayFast.packedGroup 6 0x31a809c0bf0d7a08dc756871d166a37447ecc6f11b093ef61e6935c9ba31a24355901f043208447c285531f164b446e880849f171cfc9dd4ead95024bec5478a7108a62fd211bc6890d7e2cd43b483bb065637049ae85db0bb21aac11b8211007e2d9a72dd07b0f3538863b387e51e261f5c39a94449ac3292c53893ed202533ee3b387e51e261f5c23784710e6a3dba67ac7e50155319e43f810507464c3c47a4bff83d201025fac4ff18cd2f2e195925527112d2e79a8b4b0c9a191c5e58177037a2f225bbcd61186d2be69c38a7a872f2a643938aa08563174c327839684874a24a08413d873a298205fc0bf027a2ad45578bf504861b049678a90848702fc09e8bf5166a048436282b12512090a564c6431fb2192a121ca4d156a2abc5418ac9282a19348a38243158608645a58a3714e604141d18227265e0c849064243956a2abc55d86f30e2e2a0c33f926f14c2256c18d841d111a325c72d86b70486091c1a44ac9949a2abc55d86f30e2e19fc54e8a8319421e6c57c83170642256c5398c970ed611b41da8cf4856302fc52686c5027a2fd459a8121155e2a0c55a82b128a229cc113932f0642243c48b8bb71bea49bc5618a370b7b04141f0c3a306f10ac655a8abb0de619fc54e8abb28a2436209ec121274a1a2459a80bf156a048455d813d0eb61d8c2ec85d30bb62a7449f82b10d8a29341f087150e6a1cdc9aa8b7715f208f45ff82110db607e21f0c0bf0562293409e85d3153a1d8c3ad8abb166a2ad40908e210fbe1234236931926ba2be439083e0856302fc09e85d90bb624fc3b18abb0d122cd4360820b15221aac27f82b10e2a1b6c0fc8ac9043a256c64b86ba85632cd409e85d90d821d6c09085bd1d5904f605f8b35024204f48cd8ae30c8a190c2a682b10e6e4d540b8816723990ac667d86c5024204f4321854d0c8a2b8c8cd80bf0d122cd4a28911d0d3e4254158816702d62a749aa82db08de1f7c3ae8b5107c133ee090813d0c8615343228ae3233602fc59a8cfb0e6e4d540b382a300e933ee2a68689223a425436e816702d64d5449f846f222504f605f8b35024204f467d86c515062aec39a873726aa11c45268f8b153a1c543448ab50b2230742c790d10a1604dc0ea8af907963a4c3e184a495f32a0c50c89e513522984695831b12b625747018c971f5a37546928fed1a264104340900f185e2be27c5d1471f4607ec16982cd0432298474d839b075212740ea8a3699f7048405f813d0e6a1cdc9aa871515762cd455a86c124522a4454e850912ee3e2c2d98cfa9f171a24981875d1d2533ee2e08a83143227944d48a611a560c6c4ad895d1c0620a46ea8d1323723fb4341868104c62be209ec689166a02fc09092a328a63e2c362921719f64d544eb84710b22198c2c7819f0332064c285849d038e04dc09e81410a5533eea28868928a62a7495182db08de1f7c3ae85910cc6163c0cf819d0a1604dc1f083cb06c50f865418a73064217045268abb143226a45308d2b083a0e744ad8fbd19f6318c41480d108a20f8290bc55327313e2e05f8689166a514c54e92a3157604843608a910b8213fc2de921726aa11c43ef875d0cc64c0c0cc81931a56071c4ad80fb1f15485e3448b3528a604842379392a39b24fc03a820f1f4544769db82ad26a94366539832119414306388820f0d5502fe5fa80bea05b292433f8a45283e28f27e3c59d0ab13e1e5ed87b29ea701c42ac4efb964228ca76bc21727393aae32794148a47176c2ec931f0a45382e4bd8d729be31dac23e87de98ef022c00d854f02ee192a5fad3a502412f5e7e9864505a6064403a4b8194d6294c6548a2896fb1f8c79447d1a65e28f2320cbb7269918d65fa895a88af16842ce84cd010d09963798ec083971bf457b41b18e6a3aaa05fc0bf04ca1c5459a812108ae1b142868635140e1cf417f81b10ee225140e58a85153e2ac497b85c10cfe1dac9a88d3f14c60c5c1da839083971dc44a38bb703961f4432092d08fa31dc44a68dd5128e2edc5eb879f0f364d34014856905862c0c5f7945b08423e74666881511163e1c5c041cb8ee2251c5db867d0eb21d7c3b0911d03960e645f78b81199a516a0e5c0bd1be2192c2b786448363099405f86350e7a0b6c04484570d8a1c5459a81210ba650548a3864d056606c429a855909521a2c3e88ab7150a293c558867f143a27a44d690f50ee229d44a3894d128a253c581891b165a24245318ec11ae641049a886f50b9a1fcc4bd8675039620523e8cc6128ad18d622b86c5017e099438a8b350242022c2cb85a10b3a06c409b8771128e25344a28b2d18b613545428a9f15624bdc97e867f0b821dac10e88bb26a20c5c53183b91f8e0e5226acbb70b3a02340458b3509aa18d498f86418f361bc43558211269918d632586430326307403a8de902ee1e7c18a857d0eca006420b86ab0f861f449d9821a89ab1d7c3b086970c964bc43cf841706ce4d320d8cb350ba65054325865102ae4bc40bb85ff0146184c3b88947129a253c6008bb7165a242426a8ab7135a28745278ab1147235cc33f9291208225ec7fa8103039a06c226ac64d28ae1a5c799934c88af02fc1328b3502421b0422b873d05fe13543b88947129a2edc59693a90f3e50a43cd84170cfa1d643b091e328aa2e041e486f327a5135613280bf08ae) (ReplayFast.packedGroup 6 0x23c02c87e50ed20e0c0328d871c4213542ee8a8089ab361c05f84d50d123e967d290df8e3a3ea62e083869f4b2a3c86f8dae89ab0c6c2e0933f25863e94379867f1f521352710ca87063601226c3cd8714f50e0e05f808f00b21f941c18a5914ca289c7aa8d60870702fc04780590fca0e0c53d92e7150e2a045158ca90e3a2fc21c1c0bf011e01643f283c10ed2095418d92131b0e012471086890b1e1d9457a8335139e0e0c01e90ab892209f2710c5c10636388468bcd171b5d3e964d289e11f9138861f78a32809301242cb4d87883a2a8454d871d101b361c3dc439799be2892047ccaf011e2a144d689e9153e298c53a85c1156e0e5c55f8d4918490e5e3b387e51c423acc558837f149d023e05f808f072e1a244068a7b19fe2a1a406c08f072e1a2465780bf0092203467fc5c1125f468c5df480d94b22a6c20e871d125d012612a82410d1241244d889ed1542299455c8daf12b6380c6fd8829259a32ac6898fed0d021a0c2678a3b01922bfc352880d212a01240eb8cff1f4a2a5267fc61719fd0e5e657911d21562a8452c8a9b15320e5c3dc841d174a364a855c597267e1ee44b38bb72761165e9a58ab30cfe3282047ccaf017e1d9c3f28f130fae1e343c78eb3168211bc238839b07b2186c2cb8735011d165e1ec8051195e1cf498985970a5a133c7dd841d26d93eee1ec839b22d217048558fbb144a28cc1bf8a34a2d3333c03b879ea23b4b9c54383ef14fd023ea1680171a4600540099111011e252a889c6f10e8d3b963848ee4a16b4d94849d3e12117027c376505787a6306281cd35112a93fae0cc81c69e231d940f686a69d7b0f6c60c4e2b89ea169c2944dd1a80a2afa6b0d04f0f7132b6169807497ff0cac2ed85d9134e2ffc71540f58172063c07a4c89a826050c97881bd09412cae18b875516560d8a5f9c43f033a504a497ca9f14f62a846448a6a90e7290453c8a2b09fe16cc023906c8c83006c2ed8fc70c95054e3298b11215e0b543d740bf82a631fc05f44d5a80a29e20a9c0bf0d7a1afc65684d502a62a4c52784ff240a38844398ebc82a7054c6b08caf017e135435e8cad1ba2243432080bf0ba61d9c3f28f130fae1134503859d0c96055c42d8a67125e29e242dc41d10b62fca320c0bf151e2ab43f28640921b297c52b9301121a29726e8c0bf195a35840a98b3509aa174c3b386890eca174c3b387e51e261f5ca15846f08e21cd432880151e2119063b387d70e2a19049164a23873a0ea451444d582a602fc35e8cad1ac232bc26a8ab7153e2a4c2e084ff1c42288a26ac0bf0d7a32b46b086bf166a13548898feb017d288e5118ab09ac302fc67a8cac99974dc4344858f207132b605f86bf0d7a2cd40a98cad0ba64c348e393410d1250bc3b48ccb0ec932b60a980bf0d7e1af46564cfb8cfe25e2656c2550bba1e025a5cb2f163d24be27f87e5240a33ec7898a2b14fe1134082839f21151e069698ab886b32adc38e8abe849f50fc51c4153817e093c2e98b3502a61d9c5a580bf079a093c8a380bf043219344978153817e0f3459a824f0ba602fc0a987590eba1dfc136926082a7093c59a80bf0ba619b40a9853d0bf6349c322942b282a1e1430a8d2101061a2c3b283590941054e05f824f0ba619b459a88a90d7a1e040a986bf09821a4c656864d228e086468280e9246226fc6ce8c770d56142437880fd0a6a3584760891d1236325c49692b51c5a4e0a6b0cab318b22a32336c68d0cd9341610c9283205e1aaa3c0cb35212a1e046e84b4b8bf650ac3c287da937f020c04380851a0924be6ff92310bea0da23a5c043010e4f8a349d33f0e2e2aca0a9c24f0ba602fc1dd832b166a1afc0a9826d228e17ec3c285d306560eec13691470bf6185429e88a900ea1a4c10886ab0ae22d2a349c32b07761da43a541538d2e1a4c0a9474b805a044c291c32b0ed2022423582392125093e05f8b350d7a1afc4df87671ac22a1455b8a93149e388455893a90cfe1c5c27f8917192e37d44978cf514ea0c8411387e5079a090c78987d7089a51142ce83750b6641b4127874b0de2148c3af86970c964bc494145238b3a1aac10885232642192c3b281931bd135864df90b520ae135605f87e5017e1af435f87670fae1c546b08f13140e1354487892d213a4ad411393831ce6292287cca9922c62a2282bc9bf216a02fc59a86bf22261af47f5c7670fca33ec5a08f130fae25dc238846f0e2a1cd400a8013224e3fac479894b126622e401984ff0642089c2e085b30d76396c48789150dfe2e545db88bb10ae415c68986810d0643e430551138ece1f945a08f130fae25dc238846f0e6a436600a9330a16b26fc67a80bea0db42d435a49bf937e02fc35e9005137e02fc35e8be89ac32a04556867f1ac13ea633f8e73121e2cb45db891b12d6364c83686d297d34dc499f8be91f5241363798d8496ef19fc99f8b76a0272d9c5e4821d089a460c5804fa9a2d21d449614be9a5f643524dfc0bf0d7e1af411b89bf156e2a4c5278abf17d229d27c5c32f209926fe05f8b350f02374434f90950e0e08dc35f86bd1f162ae48248a9514a229dc2d983cd246226fc1b480eb14753e2e8098781817e08dc34486bf0d7a015459a875b0eba1e043bf8fa904da4d7435582111f0a154c2a68f8b00ea0224042938f01ca05ac8ae907b822e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dba986c7670fca374433f930d08de1f6439b8ab1155a431c68b8a8d1f7228ca986c013002e0054501801f218e345c9a38fb9222137467348fbb264d25f67018c63136e181a15bd299056e4e246e8897d07b231fc7eaca81150e1c742e08a850f72177435e8fd5234525f6543897d145545363b4914c92fb17044be4dd1a7120adc63f930d06b237429c4c2b71ca32a8454d871d0f72259c5db8c7f06bb29ec6d78a9e856f1f9433386650ece0d7415b8a811ede11bc3ec82f50e6e39441ec84a5039231fc6baca7f150a1bcc6ba4e518fca1d9c23787d90e6e28ac63f8a7f150a1bcc64d8caa856f1994333835d1ca231fc2e083d90fca1d9c98694451bfe1f6430b8715056e36627ddc46f14153946333866518fe0c6c3f287670b824c34a228a390fb227cc45d8c9d11da29d47d783c11ca10d763f2876714f64c9c23787d90e2a1cdc63f8a99063627544cc8a9b0fca1d9c54f841d123243e437991630f3e0a444ad895d1052247c6738ec1117a0d7435e8eb300da01647dd497d9952432c46f8a6716be316c69f876907821ef47d7831712f94e1e6558a3aa6db28ec6968a76a64f004c00b93269ddf185c02786c31dde19bc0e181b911254d6696b8e0ea68f004c00b801512654cc61ed8c38a64f00544a553138e2e2a623c8c61b0f214536361914c8aef15dc2dc530f802a0cd45c893470ec94c362e09228a5f3172c2808e0ea5ef0c4c10a89f6a5b3247c41252b789da01d294cc065153a2a0c05f833f256e19f433f8aaf21ba1e649d28705242e4a6412a86a509da085458892eea5a3256c4af8e03121234947f692cf95fe22f433885650b66136a86ec9e513522aec20e86830d021e7c4ad895f1c0624246928fed15fe22f4338856521ba136a95bc0651e8b2a7454185c124522aec55a93a5157a1c747a252a981b2178a94cd0b5157549f60279298a1e7071493e47ab8f563852315c5c30c55044619b8110886b10d48794c7986ee042408392a891433cb445045a99e5a16a205acc7901693ece7ce8fb29d0f1a2c74352b58ba650e2680c1751a014a6630993d6936f00ec4db4cb3876a32ca644c3cb19111d2e01e874aa1e31dac8784c658a0631925e5c3b517954a4623192f89d030cb474046198672186293ec08924f948f660c92988f571eac91e5097844e425a114c68304514a2e3449452a50b11aca234adda63e2b7240bc8171ded38460398e109a8317e46a05261838a4d627adc67f25210c3618d830c9907320c7ad52558e6e505a8f5c31b2789478e19791ea82231dac08851538ed6478a858c57d216137763468ddc9f33174c7cc501987564062879c32b22a5124e24990f2a1831a348605247876a4c9a922c32f248d48663b49218819f02340674af18ac22bc2758c1b31d61373e1968dcea1ef12f487b513185ae44c2916cb0510222b5c1148afea4530c6c72c8dae93ef0f544fb521d985e136a90bc7051bb508a639082290d6d484e38f8ad6a39b1ee43578d0ea38f1cac11692fca16b1a2438286a5216a1a9a8c1c6890e0a0ecc3534fd58eb230624cdc4f513353d3e97d8f4f1469019663f80649d0f1a9474384cc9967085c627849704fd09b67ac8217011f09fc13d8311047d019605f808f079a3d640368065153e2adc55f83590b821ee46e689691526380c631807f01f609b453a876900b20cac7ea8bc884db2a7c2e0860709ea34b451c8c190c2e1d6c2c88529099e3492032c0bf011e0e041e6826d19661da48b48065228345041958715267e1a246e08e770bb24a2c2799244a2d30f343b4838117fe370499f91418b821ee48d1896912ce19f47018829176e332e69d8b2a996709b405f808f07020f347108b87196633fc3ac8c190bb932ce05f808f070209b45c38e2102361c743dc896912ce25b47018c63176e242474a4b87970e2a02136c0bf011e0e041e6806d1eb22a1c1368769223a01946598ccaa23b2ae451089ed136217045ff8a3b1b82165c559934b0d261d4c1938ccd1c0a256c4ae89551c06247c68986d10da603542b084ad05124a121c0c3cd00da0e045504fd5805a121c1f0c217189d0e0654d871d0f7225a42c78a8912ce246c5db89d51412266453d83e120b21da40328bff1b822a6473486f30da60a441c08ce78b9a339a6e0c6891b813d6610891409d2b3f6c5ea8ff7281d38862e08e211502299c515871d1d2a1ee2710cb870e3a1ee44b4896d121238841909051145138864b485c1105219f467f4d878d620df25c3c5c114e233fc19083ef0d122ab21f0ca7b133228244ea8a6b15362be461283210e3a25a44b38d3518c6325c5db905907c2163c5448c190eb21d748548a4521d235648208cfd0d023f522c7c71d20e10f864ea8999145e3b8c0828d2d0a020df42e6942684db02fc04783cd00da2a1c8248aa1157229dc19085970d120f8451d92df18321d6c3ae858f170e256c7018d25099e09b4352870725152e1e3ae879f0f36105c378941306c21a940708219042213b45c343e1864228844f689b1020a135444b88ed0c1613fc54a838314a2089c1f044d5972a2edc45d8d1320b21a0434180cd15fd0e0e10b90a90d52138c920406d8ece01b2047c0bf011e01643f28383150a26b44f48a9f14c62afc1ac831b1f910e0e05f808f00b21f943b4838300ca135452c8a6514be3d6452b44d5817e) (ReplayFast.packedGroup 6 0x29da781c76f001e3d1401f86891f9136b634482a704163d946d68f02890b1a24383854d090a4c7c9a14fc98d7e170426a91a311da240c30487b90c0e19d407d871d25ae072444982be9f3f0f6460c4f658e0e472a6d6d095234a36b27a6c3d70d7e3ea48658a3b04d2013c8554f4598fe1dbc007803f14c626b455f89e906b229d418c8fc89b6f15548918db6807f1a243b4846106660f0405a8af517ba0e4401f8e9921de10bc84a4f3788ee40ea777cb2527ea24ea75cd32f14a131762e08c5c8bbb146c00a93150bb93ab6333943c9d2b01c403787129c432a6c87c8a9e9ba3459c49e4d758092259a67fcfe90f1d336e1e98c74890b1a24383854d27c24d0c7cf84850a86192c0ba935699771afc1e890a898eb0cb4833914506c60864075807484d31af41344c438e0e458207bc6ab01ee1a9a61cc639082124a618e8f1c91c7020400b8b83224e44f447147339e5a19c42c389290e652fa685282aa979329d40338a9294172a540338a7693af199c23d87da930f0c64414497d839e19d243ac47b0bb9146e28d833b02ea261a2eec1731d6e163e0448667287a0abe2aa82ae8a371cdc15292550d1e0e062aa86ee846f1ef43dc844d0e2a3ba205ac68f2355019608493e880631afc84d400f8062019454e8a610b82003c55e8121016a19f433f8aaf046e2aec26a91a311da3d9205ac065001e2af454e85c1150600c45308c65024202d42209183156a2abc98e8dcd12d2259c5488d3518c6325c48d8faf01f60e0419583b5248e0d847ac8217043200b4588875b0f664ee4378851a8703181c2808a19135229cc19084531a5a4cbc5998375146e29341cd804f04d902d654e85c115763c2c53983b50092259c7ef87b8801f01940188a61070219f433f8aaf016a29cc3b5846d06560ed45818af5005e17640078e2917fd02d654193a507022ad455d80b5153913565ca8bb72342349205ac7530cfa279450c89a9218e2a4426a8a37016a0f2c1d98a4c816b1d4c26a86830d02089c2c788ed11ea318c5db8df5120a38e47ed879b0ce226d437e85ab06fa02d494b458fa18e1a0c34085c10c12181c08386af15fe22f482c895b12ba380c6ea921d1a4913562e084d48767085c36086a91eb242a42718cda87032a749d28abb0b820e045398c29076a03ec02488ed0c110e0654e8a83274a2aec2e08321117634fc481890f11be25542f180c9156a32843cf8417252a2934a068d58846f1c141d9939723050196018897d079a0e0463f87510cfa019433f8875173608dc55f8ab11d720d6450787b90d7a25a47ac8e7718c61fb4918807f0cde03ec0e281b91792127453a89d71a5a3bbc51c423780620e044be88750b1e08dc5408a8717d217722c7c8750cfe1d4433e858f141629ea2c7c8750cfe1d4433e858f1417019475c8b9b14163ea4756871d258633fc6c28b350de24eea505ceb917360f3435e8f5919fe2acc1c189d70fda39dc3379231038a06e424e48758cfe31fc03287670cca199c3f28dd110ea51145588a0b140521d603286650cce0f3403688750ece1f9461c86bd166a310c8638c7b1f764d1a621caad14e2292c54792d7044e324c47688f1176e2cb43cd86bb0de21c545c3d3190fb125f61c08c7f0ea219f40328a5914c619fc52f8a5d218e295c35e91a31e9a1d9c33286670fca348c50589fa87033a541e68c7f1aea0e0453d8a81150a3f5454385dd17d21af4710438198fe35d44be8237157e0d643dc896918c6325c03f80fb19762d9a11bc38118fe0f345c38be9046e2fa43b483cd228245a25f4c76920ae1af48b44b878ed23ea482b911c870331fc7a2838092fb31fc6ba8b87153e26b450e8abf06b229d42e087b918ca25a46318c9700fe25f43034b879aea019475c8c7f1736163c5c386bd0d7e2cd47d48c7517d24eec38e8fd8970f17046218fa9170e1c746e687b91e6e29a27d4d2df1571310e6218e2120ae1d6467f4c438b8229dc7d4832120ae32545d087591885163e5508a9b14d60e0461286bd12d2163c5444f0b86423c2a7d4ca77193a28ea6bacc7f079a01943b386650cce1f947d493891ede2a04363846f1aea1f640e490d29f5321d41e6806d1f521f943b38c390d7a170463a90c714d2290c9a3832106fe11bc5058c7a98eb4fb45388a4b25ae243c66f48758fca1d9c1e6846d23aa31d443a4fa98fca4a9c3b383cd264e2a7c54d846f0fb21cdc17a90f9094a127c30b92509d2b295452f8fa914ca1c743dc896912ce25b45db890918fe318c7018a5914c6414474a4fa980ca297c52c85c10ece199433387e51a4627ec3ec89f30e6e29747d28c7f14c634fc4aa8ccc9f4b0c5c65b8cae9e8b1af411bc23717d2401226acd2d09aa23b2665c32f010925f62808b330d6d01265ca8bb7199622ea018c04915062a7494c8f450cfa19fc557897d173643743828031268612149f5497d8b822a0c4d4833f274a2aec69584d112fa256a7a2c0491e8939461e192648f2f1c1455942b78f1a07f43cb4049a5320adc3a9930d18fe01244e6899114f62a1c6a487b90e3a2a02024d30d067e095472887530cfa3ea477786bf0092283e3a88a0f157d012619f8fa500913ea619f82550d7e3ea44d689e9157e0d647e44fa9867e012468b8fa90e3a28d29c9cd4323b94c3633f87670cca199c3f2938918fe4c329c4ca7f1f76)) (q (ReplayFast.packedGroup 6 0x19067dd80150cca284a2a7c7670ba61d948ec87e50a9e030c44e8bc50cca433c3eb864d0c812f162e987670fca47642a787650186227405d89db240a004c23787d91fbe0bd447f878d1ed217cc94648ff8ba62cd430085ff216e370a44ecfbb0026226e3328bc48a9f47643b385d311361994043854f1c02309a44dc7670ba61d948ec92050fca312c7038fbb002e226c75988fe9137449c9029111020a0c5c1d1822706f2226c44e8b2d10ae33d435e934724a213fc3a8887e99eb449c9029111020a1f943b38ba30f1a0cf430884670fb24d1c38a8e6c989747643f2876719ea11b41e087d91d0a312a703d1d9240a3c641eb8dff0c223f7c00b9111224e4d1c00f8e0712753f7e1eb87e50ece11bc7ef83110fb612940cb8eda9e331d9c2e98765062e476490287e5122e11bc04287db0fb20bd478c850924ca2e8c2748f68a4cb174c07e8b350c6218042fd90d70f1649b278cd20509c218449539266922f398c00b91110e7a449c00f893b265e1f6411383a3122e113478c52558ece11b41e08f0ca4a313fc11383a3020a483466f51d98fca199c2388f1298ef192c321819318ed474e044808306762fa65f48414a32f465c54d51cba70e2a82470c175164a50d447051ab998234028d0c7e71c39465e38c8a98a2db2c943219379008600f48b4c56b0a59224e329917316221954572829f112538d68b487631c6a1c2c2a687b327ba191a8b4c765176a2cf438687b288af16744d7864b02ea447422b5161878a282a6efc2ef08191c4e19690671bbe1c4a8a0d193155932e665c932e8fa3089c3e851398d16448e3468084a23b1a2c3468086a1f32b74271808697531da45d44c4d86763132877ce9d0f7943763ae8759054a393a869c75b227219120fec1fd14c942ae59282a1052e4fd40424fe98d1248c421e854d0e0e3e127efc3d727913f56344829f212a1bb27e4cf450d4a15c403a4f7195664efc5324f6596be38da1c2c31907093d364d783331bc61a2c28c927a9e8b1aa416a86a49e070abc0b990c31d6e020a157c08901160aba71ec21906cd38861ed8b589c0b119c3ed42e585ca1e6a583c9a113ba28445834db78afa1c4a6d6c39f1ab5355611f827c8f571f9c3d58e1c99ff08d413e4ccf89c63da24d7c68d135d33069b38412994b0ce471e4c7b8b8a17a42b9c0611186136a298c5310a5e15cc2dc4c398d7e0f441364ba9878a39aa50fc64b194a1912505c33308e6287a4ebc7b30afe45ca4e4c54922e5242e32a8b111786085435348978d861e32244d4090911224e61c87be8fa335543dd424d849a1e7a2cbc3191941121623387e50862387432982bba4721eaa121c3191a9100fe01f83cd0ede003c196842b06c6351410c8c8104861d9c3f292a708ce4dac0a18cfe848700fc1e6876f001e0cb421583631a8a08641088c8118fe090c74080f505762a647108aa100ce43a48ff42bb98fe1dbc007803f1a8a084410c83cd065a10ac1b182431d0205d407a82bb0192344c46f8e0316be256c3cd931d26950aee54f89ad157e287455b8ab1128217046e68c65057612a45e48b3323fd090e064842b065a121468d80750e7211342328463033a072c92c93270f7a2c5468941cb8aa64c7c324403f98fe1dbc007803f03961d9c3f2846704863acc3ed87d90cca27cc44b859714d6296454d8a99148a388418c839d265e3e7c48b8df5199d165e63f803f03961d9c3f2876f001e119c3ed87d90e2a165c2e082430cca27cc44b8eb3112619fc48587d114be0afc18c8f9f26b11f4633f86f3199a32844ad8319192e1f42485c67f0b82294c53889c9131a270c8b18e051942396c6cc831d063e16c42808f1c912f0f0447b489394ba2ab463d86bd1f3e016451990cb14dd165e2e08eb314c62adc5588a4f0cfe45b454986bd00b24ac453a41cb807e1dbc00781cb009a2a6455091ff043a43a42308f70839731fc01f81ca8577474c66341cb8396299455c8ab3157e4d2c8b1859706321e6c505895b1476380c65541cb8b824cfc3dc896912ce380c6318bb717aa418c64f81cb0f3e4ebc68983431a91072e2e08a6315620fbc18c8cab179228e201fcc7f0ede003c01f81cb0ece1f94233851b13ae00bc4fd85dd264e005c8938013003e431c86589331f3e242a0e5c76f001e00fc0e589991412013452c8a9b148a2a8453590e90e3a0e7418c87b91b5a25a422d84591a6a325c8f390410575072e3b7800f090a46943448f450396346c6f5831706762ea453289b113da2ae449e84a91b6e1bc4650879b0d064b420e5c8931e8a17043b7800f007e11342328463175229944d889ed14422ae453b8a5124b20c641ce82270b020dd4660889712b62e5445d879b1cba12dc7f686810d06072a242cf65090936b66aa87bc97533d14344876f001e2ea42268dad21de3d3475b4dad8d123d145d4844d11261dbc0078485234a346c18b833b1e061bc46db8dad010e02144b291969e0732848ec86af1b0936b6344876f001e36dc5694ba98b821ef45fa896912ce25b48d18e0318c62edc48486bd17aa344c7d7879b14ae2a3c06c80d70dfe26d2449cf450b821dbc007803f0d121afc6d6876306720cec781893d09aa15546db88ed212a05b4324864b03322ea47d4889326d93d360b690949b5b1dbc007803f1b5a12148d28d1b08c608fc7818a651e9a) (ReplayFast.packedGroup 6 0xb666d58a70845b08ac67340bd817a09c41169352817b02f4158427386263a7a116c27305b21934327822d017a02fc8a39325191e1bc410c8f3308021a9a23ecd6d137d09ce16c864f276a08b613882d90c9e19348a38467085a08b4389832d1c2210342fc82c71d861b14356422d84e202f416c91470c9a193c23390c3085a08b43b59451066609e46f28fbf0e7a0a6c31c85a101fa021a116c42d07be09cc992890d045a10047a284e91392083c30c44018d1a1a2c4e4422d87421dd44a78909128a2bbc4a38bb306320acc3628313080233241ba822d1e423bec33d83d5116d08b601b8bb70f3e3334547822d021216a2200c3a10eea25344658093129e24244a28c5b165a251c5db8bb3080227745468aad1fea513a200c79f199a1e6c21289e1151e1be46208ff50e510fce02a814a87171a3410786a685b30e2c2e980bd0c8a055c321827105620fcc20084cf1a824f1c2b694510bfa4a7430f82d924624e7c96a83cb00aa3ac40a54401817a174c321864507160ac41f980bf282a4a240b38fc90eb250ac3ef43f388ce2c940b681732312272419c80150a8a4e2a1c5c0bd0ba6190c0468b75011250542e980bd0c8602345ba8271258e0ac4237864511c205b485591391a4e17ec7e48f830d8a051c0a18311172e12749fa8b3d139237749e742b18fc60ac219ec76b166d0c3e3b5839885e31c548bc42dd867200541509315081902f613886650a1202f48a3864d0c9e18c407e935305ba33d417887590eba1dac139830f1a820cf49188e3c867b243431a934c861f3d143628771177250a2178d3530ba60bc43369231043235b44e442f198c24d3216ec0bd0c66451c33282dd262a100216ec6650a1202f431880fd0c9e199c4e48c4b002502f613885d305e24e949a982dd099e3504278928d0bfa055c30f80bd0f8a1dac18782d99bc20b64139430fa462322216cc32105b228544f089a5151e2ab455b87cd1c7619fc3b882890522041c97c8c011c3d0b66190847d07e61dc438b894d151a3c846c840c3879e42a205ec2710ba60bc416e8d410bfa187c946815709e213a459a84cf274a4d4c3338665067a030c0b580bd00261d9403a867d0d361a64237935f061e37841c582d9082e15043ec90f10e2a32bc13983f325ae1fbc57443f38ee24ef44a3894d128a2edc4538b2d18b6364c1f983731519150623793530f920c0c24c8495043a052c0228541151e4b5c5bf86b88a83275c5468f210ee2150428b49d78ee21c5c5e7438b9bc20a0417b8399195e11f41c547cd956e297c3b88fcf23d511f69de841d12190cf675f89c91d2a1a3478842dd84e24e9417885d3258e349c2fd861f0286051c076833d0f8a1f4c25082dd09490cf617885d31a4e4ee4332833d003a1a342ac87650ae231b219ecd2704e2174c2fd861f01c603b493182f127724e949a989c913ae1a2c3b28fc9067a1b1423e8e5085e3199413887cd26a60bc47c784e909e24a348b3816d00ea272410793150d1a18624e4c93b003e24cc8b1894085e309c42e98bc50ed61f4c3e2875d0eb2349c2fd861f01c6051c0a186650a12199c25084a5082e0bc400a89d685e309cc2e992c713920c4417782f11df207e44a681fb165a1fd49804bc59a4e09c42e985fb0c3e038c4d78bc513ae386a5e2c5d3135e09c4332850908f227224ebc6670cca244c6e149c99a4e174c2fd861f01c6021489c8d968f9b3b1c13885d31c7e1f343e289af1392133c7c784e922ce24ec00f8de7126527262e98d270bf6187c07680e3178627244eb8bc5010a18fc5f44ced8fc633b26e1d105268d365e2e984cd0c7e15244cb82971e7201d267acab71ae22a4a19ec01b09d24b1c19e4cb781d22582625c47927aa02125e2c33911f12e5e216830f093927265e187b31392275a5bcd1750bf5284e8a3864d0c662e5a4b0c32d257e10cc1638412861b0e7c18641178ba6006c19d8175287a045c59285f5018d249e04d8398922f174c77549138cca199c00b48ff8c2a388244bc5d30cca1cd42a989610c961a3c9fc458f8b1e146c2e9889713f61a3c332873512c1226e00980170079163e045858e912f146c756892713f605d444d48738d123c1242dc0e30bfd19064ad8bb718c6481c77144cb8ba618049dc80f309963d4a2a7d1471a4d1216887841085eb184444b4271890a48143f287670ba609c433e82f50cca38040558f130fae02fc22687150e6a16745d1806d0f1a192c65783d70c22055c2a78a4f152629d49288a388a9f32bc486854f149628d4547925114e1153e42d887285eb153c13887610cfa12148ec92050fca1d9c009846f1f763f7c3ec914f0e2a27cc17a8c4d113a32dc320489d8d7a2de2320d32b25da19045d18fa52652243420e889d14d22a346cb9382913b22742d98912913b1bcc4e18a4924a228ca320d32b11fe032486b80e903b23e9425284a30736105c126890c8a9f47643f287670ba6153c3328e010c81153e2a7827123b24814625889d22461a2c138489d802a2272242c7e5090a33b244ec7e50ece005c39e91270fb23acc2338917064223f22a7c68904e347643f287670ba61d942a78019067209c400a86650c831f5c2ce8c2684e31d9c3f291d90a9e19042e98765067238fc0f6832f0032481423787d905ea227447f878d0d4e1aa474a93f10be609c244ed0d701e5))) (q (q (ReplayFast.packedGroup 6 0x2a04265941a828f051c265867f07c5132e55b8a5f083a2a021f1ccaf0ee21c5c4a3894512362bbc76086d70de6298c51c8a75150a4f7c1f18b2082e3174c2778d272006184c7c18649017a05c4265806f1d2a156462386ab003a1b0410d470d8ba602c42778d272006184c7c186490d324e942a082710192199c33284790dbe0cec05b8cc1082e1ca40a3c14714ba1c34537472997ee43c20a3c14714be29c4386d3df2845051e62f8bb71826051c6c993df238629d236fc4ef090a0bbc15082971a4e174c80186131f0602f40b8910f010a06546f2849d1d0e1b041ee46998cce19940588913002605c42ac4485989a12122ddc6710cea073e0e781cd1aa512162e985fb1a4e184c7c184848acb251c4a68bb7165a1e6c8da454189863b12283c5650ce112661cd8ef708de0e4a14cca8526a2298a0b8c07109d602f20a3ca5d14be364c5314111892a12648ae40bd8ba617ec7938d26816309c4058850715060a6405f80bd0ba6051c044868902e219448a3864f212a0e2c7a28abb0d4e13a40fd8219042a24fc5308a4d0472044474d839d14e505c68cd86430c8a15340b3817100ea42541c5893e828f02f42e98689028e2b8c39a8973228d051e05e868904e202c45488ab50b664d5428484ff1372051c3289147055b42549e841478532141c05f80bd04e202c49aa87371cee1f3455d868915062a442e98645282a0ab426781470de214445308dfd2441141e0588299017a09c4832851b05e21a64216c87526a9051e34482ad212a1a8c0b58ccb16a103ce10c8fa2816303cc13880bd053210b405f85410a0e051c2dd86df034614242e98771128e25344a28bb711962bbc62d80930162265454789d114f229a482c83210d1226e4749875d05b228b41e592d51eb23fa216cc105074e0b9c8f740b18d1202c426792b50d5102c63b8894d1196024c16c8dd9134a02c236fc299017a174c3b5945106563bfc7538e9301061b7c0b8864a8b7702fc9a38013002a005c27f801f0b661dc44a688cb0a22133ca0a91470b0f1a247a2414784e202f414c80f3085a02fc8c185d30ee225344658147251e1c54267928b258d10b607980bd053241942198073065a119c68d42f18e6a154c5a188968563174c7c940f3885a0ac414c80bf01e61c543b88947129a2edc0a382f10e510ff62d984ff2501051e5968a93156e13fc61b85b30cfa4a02079c42d0a0e09c41588299017e150405e94510ee2251c5db870d08e233d43948771129a232c4a38bb70a1216ec0798daf14be16cc27f8511099e4a2c2e988850c8903ce3b8894d119632bc2848a8114aa299c27f85b30742144426789772516174c321864520fa349c2fd85870a9a0ff40b384170e7203cc0a393b705a21272386cf6f140627ec893942d24421fd437881fb1bb5141e14c80bd0ba62b8c2a98c770c9a141a158c299056110b62a08299017a4194039869908ce10b47818deb1a36225c2c7875d0c6a4d1c1d08dd70eea1c548bb46998c9e1c3482e4541853202f428d87370a8211bc3ef87590d32451c9e886f10ee2251c4a68bb71196022405f87cd0f36219a34cc299017a1cdc23787df0eb2146c044808d0ba6466c3218645282a153434c82ac90cf022494784cf251650522a0c299017a1cdc23787df0eb20ac4a288771128e304c5db851b017e33d42a08a5714f24dd49108b5b0de207ec353454185320ac467a80bd0ee2251c5db851b0a811f362e9864f1d5613c45eb9216853309c414c8ab504e20a6454885b3017a386c28d8a8309fe0b6c30c8abb143227944d485d3116e144443384cf14c24b1c8a386310f9a439245bc8c7118a232c5db8c5b0fde241c82c860d0e3e26ec33c47138d024be230cc7e31e550a6633386650ee225344a288cb165a316c30c80930532244c0099347002a2e0c6d988b9003e30a427f8e3b193e267c38f91270ea21734084942085331dc430c8947176e02f428d8ced19ea0a6438991470c621e6c3e6c6f11de11c4e05e851b0e6e09c433386650ba64b1c2748699278624cc19880e90bfa187c7f492d48d3315ec84a86a301e23ccc665935e853309c405e851b19da33d439b86190ee2251c5db85d30d324b1c8a386310f360a6437886ea8d33133c3b8894d1196024c6078e3b016203ec61482d88c331dc44a78909128a316c4a68b2d128e2edc3338665017a1a64676861912263dbc0099347002a27ec5018f6b1fee23cc45c8033003e38ec64f899f0e2636ca30cc0bd0d3233b43b88947176e33d430c872994ae36bc53c4619817a1a6467682db08de1cdc394928b0c311ca667a84cf09d21dc44a688cb01261ca44a78909128a316c5968dd5128e2edc60784ff1c761fbc64f80b10a2203ec3a882d90d721dac10e87cd07321d049994619817a1994284897704e21a643b8894d1196024c67682db19ea1ca44a78909128a316c5968dd5128e2edc39b8667181e13fc64f87510d721f3437893c30c311f36910879d1ed63fdc52f841f0b6633bc28a824911dd1ca63b8894f1212347c54047138b661c7c3a885cd0cf212dc0d3922c8d33199c332851b08ce244c0099347002a27ec9e0801f0eee41544a7463591c61dac8934619810a161e2e98b791a4d15066b893d288030ee41c940b18ee2251462d894d165a232c27f8e3b133e327c28887ef016204243a885872841) (ReplayFast.packedGroup 6 0x174c171858f26fe09141d3911085c7045c28d8771129e30144a28c5b15de18d405883a1048b174c2fd8d270c2603248888d2d1dc644542e684b50c0a140c0e68ada828f186408bc0b109de091408b81471152174c05f82e30eb23f247a291470c850b8e05f88a90ba619b417191470c9a08647a286ad0d1644c423e42e38ba619141509414848b02c42778117028e02c413885d3048a19448a3864d0c9e02fc7a2867d0d1a1a2c4df80a305c626a450c8aaf156a298455d8a8324de1c5c379841d12b625744af8919192e247c484828f05221b4429a864b02ae4d847fa8e0a85c7051c05882450c9a451c08b80bf1e8a1a342e9868b0ec21d641a794511f8e2b24236839922f60b8a1a7c147016209143269147022e02fc7a2868d0ca2174c34589bf0ec2193c1f3864b069e287c2b585290116184c2fa907a87cf028c7a2868d0eb219f405c85ff0c2634841f382150d5a1bc489882d108661c5422b839b094e1f2c24e4457995e1dd44a3894d128a2edc60988bb165a2bbc9a693ff143a298c5428a751472159435b91dd0b96140ca2044338fae1f7c246846f047e09da1f3cef70eea251c5db934d286d0d3e2cc84c3143d0b7612280b085434a240de87de84cb0f5444c42458ba60f9a08bc147016209c42e9811709de3aa4454834f0542073c32184570a6a2abc55a910b048a2aea0e7c0b109de0cb48a3864d043210cc0e7826509324afc16e80170bea1d2a22bc147022e02c427788a9069e0a84754832d0ba6190c3228d2702e6115c039843304ca1264a0e445782e61ce42a2857108ae1346108913488af4fd47778943010a007c8b6867f0e2e1b0487a8e62869f193c5e191fa84cb11e49834117828e02c413885d309de09948a3864f0542045c5578ab5157629cc3798ccd0cfe1c5c4ad895d192e247c99786d1149a14d4360864b1e8a05d488542a1816213bc2e9876b28a20ccc23b876508ae1cf48619138822f051c05884ef04ca451c2e981170bfe0a8424c817501c6192c2b585990a5214ac3608050854302c427785d3022e17fc064814704ca0a8432688e1069e1bc44e18db907420c64268868d0d161d2a268c6ab03f62e9a1a7c5d3028e238408b80b109de099413882a10c9a451c1a7875d211e073c3608ef90b06251c5db87a3082e103416e8297090b005c3a5434f8ba6051c4708117016213bc13282a10c9a451c4d7874b0d163d143608ad51df1045e0a380b109de099432791470ca209c43098117093212141a786f10eb21d7462386ab0d82259416985830819045e05886130032045a24cc08d016213bc2e9911d15ba3d14107829b06721b0475744858162051c2778265191e0a821a7cdd725121cf450385bb03b23d1436083dd172d0a863279147016213bc2e98ab1156e19fc38b82a1149e43d453a876b066611dc19e876521861a2c4a042a1842a1b047a286ad0d1a1a2c89882cb10922502132c5d30c8a2c940b680bc839f11ec0b990a482e3375c3ae9344828f02c413885d309de051c5578ab502e22a0c0e78ac3146e09948a3864d04320a84799910a85432c0c7a28a730d820c840828a4d265e089c1d1920c84cb02c427788a904e22abc55a85d31a4e14f49d293b922162aec29a8b03048b3f243798a730d823b04526891d192e4cba0e7c271028e2abc0b88a831c360b6c55a89e5135202c42e98a61063609948a3864f05662aec937841d12b6223464b8245146e13440e7903c848b13bc30985ff0192038c38b824d069e442c7a286c125fa0914526426584e22abc55a80b109de174c69393b90a6a33b455d926f0de6257448f8ec082e309c40a38e1b016213bc33385d308f2099456188a909320cb40ec853d085605c4206426584e2051c70d8479142609c40a38e1b08f22ad455780b109de174c8018d27090a184c7c1828104ca0cec66084170cfe1c5c9d28919157509962e980b12006184c2778d271f0619241388e1b08f21214150893f09864e9436f4147816213bc2e98147228e19343278265043212642a08f330b771a2c34690db1281150610c8b031e8a1aac36086f10ee2251c5db879b286d1266319864d228e02c41968961196e10cc66085f5093109960a39147056618c432786670cca099434c854100260b6c3b88947129e2edc484934d156e26b44f485bb1471150633386650162174c2a08913002a280c4fd9111003e24eca1686f3075a36ea2a0c4ef227215047a2469984ca051c32786310c9a02c427785d30c2617fc071849922723c142a0c6c10ee2251c4a68bb7165a4d3455891b50d3213d419e80fd010912663338665122600543a54265828e18cc3269147016213bc2338997258a0b1c16587610d55051e05884ef0cce19942e990031a4e184c0a388a90a7a3a149d28499277214d42b58541185209942968fc90d1a44e444d42658d821dc4770894515de099453f8a3314de29241908da284cb1dc44a3891b0d320994a2c8a808d3329d45279431150912662e981470cce02c4801861309de22a40ec853d0cca0cb4233842b19020b742068171122618d4731801f25ea24ea0b8d13905de1d943e284a2828f02c42778d270192174c80186130cca3e0c3248535274a1a643868171017602dc0a38a5d156229fc519831b083a0f8e1d6907c828f11bc0a3876b09920e6424c821d0eea25345968b0114be)) (q (ReplayFast.packedGroup 6 0xe8418c86fd15a201a440a43e795620f9c55b44b586421dd46878947128a1a143438bb718b61e7c3cd8ff7083e1be4242449994e20e8452f448b8b821dd44038947128a253c0128bb718b6242466693af0f3601ac7968a7106323f4406c86f90df6343c40a868520dd1216116881088fb1dd44a38b95129e24247e892cf1a4911e626782170d590f9e3b88947176e33341f38a7488af1f8c23384310fb61ebc3ae8e9116223872225c2c7055510ce10b83cf06c11006281887687cf1dc44a68dd50e2e3e742e0894518b62cb45b488131602251c5ca8bd509150f8e0b9847b0fbe1d6c86986530c890df6195810f080101ae01d803700d50d7637b83090e9108b68808afe823b00d401f811c82e32a1453f8c911501047601a93a5023a003c28d847902ed047601a8117274a05c411680bf023a1cdc3448df1069e0b6c03240c3874a0e841d38a4f14c6030c51c41cf9562073c55b434f89aa317a178cab10cfe51343b8422d953e29ec4ea8a0913320b6c54d82f10e6e37c41168a6a82e34e9428d8479069e0b6c3b8817104e22ac20b8c771128e2edc5ca8bd50b820f7c0b88a15156e24e43cf8d130f3644641a186f922a905c63b8894d165a1c5c6b985c10ee2251462d8947129a2cb46ea8f9d02e218221a7d3a50a3600d4181ca9f05e32a646488a9a822f00d401f86670cca045c00a89130026386c9d28a0305e2449c31a876b1ede2f2c23689fb2782408a178c035264e005400988b900660b8e00f82dd8b821dc46b88947129a25144a78b99172a2cb462d89092056141c6898faf10ee34b480386750212140c0c3889504523c7216cc0371071045e08b82d90a3600d400782db05ba045c01a8b7d0a36003c16c82e3156e26b45428771128e25146098c5b1f5e03ec61484c914c6293c7c68771128e2e542e092a9128a316c7d7894f121232ac4da42e385b2045c28d8035001e2df416d806505bb1dc4138c5c1128e25144a78c01172a316c4848e391a2621dc7d790630ce219d42c2827080cb28744d68a8514ea0c843b885c1128e251445d8c5b0d0621dc0328fae85b3045c28d8035001e2df416d8621133228244ea8a9f14f62a6c3b8822d128e25344a28c0114d62edc4538b2d18b638e43b59059108e0b64281881d05ba18242df82e31b822962171c0350a360d7216ec0fb1f3606bc614930514b10b664ea89990c0e18343a88ce701f61ae42648221148908b61908771128e25144a78c01176e2bbc62d89091c723f6c82c82d90a06207408484510c1208b41be42d98c1a3b8c4da42ad8e0a4e5c90b4117806a00fc2378035023a003c08b8177955e2aec54e8ab5199a2edc0bb4299893e12948d2923105ae065c225411d806a11bc16d82ad274a04744f08ab70b821dc44a38945129e30045ca8c5b121238e46898b691f5e09c433a411d839e27743b88947128a253c5ca8c5b1212344c7d788770cea047428181a71e61073e3b88947129a25144a78b2d18b624247d788771e5a05c433f80fb176e17040e78c29199a0a620e7cccd126d05c607d8b9517aa2edc2e08ccd1602073c10e8170839f073c53a41178fc611bc21881170f610ab601a8a9915364e946488a9e84e3069c08e8894839f2da4a258b0082ef1c5c2e0867f1b3214042818a19135223b44878faf160203ec10e8b3314e605c63b58e08828f147454d4117962218cc59d40bb809e43ea058c2ab04f100d605884ef022e02ec0a391470c9e00d40bb80e9039e05c20f8d131220d073e2e9851b05e234020bbc035022e02ec0a39147039e05c201ac0bb028e05dc08b864f228e00d40b882f110ea004a01ac1170176051c8a381f1006a05c605f8586806b09c408b80bb028e05dc8a382b30c9e0bc42ee8875053e44442c793551406005c31a8ca7075a0c6445c8033003e23cc0828947129a25144a78bb71baa2bbc62d89091cba2c848f382e7089a3fd4113817105b2354c38a8883006907c605d814702ee045c327864d0162174c30981f1017e21ca122c08b0aa6309a0f8c11701620bc42ee8875090905de08b87372515051e05d81170ba6466c32186450a9a051c454853d00ea05dc0f8941501061a44197820d053a3b0c75741f19a6e045a0bbc0890a3605da0a3c2dd0177045c12280bb0c62451c3288689251642547d18737211502ee12281170ba602ec4548d27277215340798074817b08d48a940bb848a051c3338665016209c42e985fb0c2602ec70d8a031ede27ec888942d06360f8a05dc2450ba6349c9dc81170a9a1554058827101761d643e2876b0fa602f407382ad00e902f669385d30bf6184c05e910f010a06540f683dd094107b636092008177045c39b82450ba6349c9dc8555019202c42fd861304e2051c33386650d121d9418b80bb017a443c04281db23824f0c19e81f103da1bc435486c105c605fc16d8771102e251c4a68945129e2edc6098dd515de316c602890927fe3cb42378303060a0d3c52f89c5144e29545318a5320b2339c696434fa0fa0d3426582c10e9e0d3c21983e7007600e457d443394ea443453343e79aa644540d48b20869f28e48868a2a861b4f7c6bd8a2685c729845418abb14e60c3451b4245828e199c332811704e2146c2ee8e1b1226004c47988b9048a19448a386311fa9091608b851b0ee2253c602894518b62bbc2ee86350162) (ReplayFast.packedGroup 6 0x16cc27f8047044e14544628b5515de425c35d837502022f62295c61109de1af429785330b2616e464385750ebe4082294c6850e01147618e87010a371a1c45d44df89ea27fa265d089151d13260e184c285274bdc95b4231954241242f2413580ea2f0c72a41118ec21d8c266404187aa013c02080c90525010609a83d5009e04440e4814b01c2085c360826d1eb209ec195924f008105c61ea804f02e209f2088c1110c26185c2654111826a0f54027815104ca032407781c9022208c42648530846304d402783d502a209940e480ef019208c4264c6c3099508c609a8265009e0f540a880e1022207541188043002e13241364111811a04d413281d507aa013c26f86c317521e54088849b23c6355226fc13504ca072402783d502a203bc06484cb9a7a2a7458e8d12846308241188014898719ac008866e891315f432e423f83ae3a8a09ccab516022aba090c011024104d636083d5009e04d4087826c826b0f54027829302720f5402780e101d604d424493e7047e14bc2828b8302320c4467f423fa7ce137c9188075062608fa25ad44300e9122e3b88aba87133bf45524139809e0f5409c82939dae0a4a11fc09104fa12741c4823e81230234044831104fa024424e448982320824119827a88fb004433587dc88f7251c4a2894f172a316c4848d251c9219c4267899a88af03c422b861109de31c44ef821108f317542eb893c88af115c1f38a3b152a0f347738ab90656490453b84e911522aac2e481051a3e369430444578eba10b61e68ee687fb1af4308908e87cf23fc02a815581e20f4c30a914302a90f8e2e18aaa870711043f387ae86fb1b0c1e88382869f177c01f43038f921f2c0e342f1839e3c949a385c9193e13fc2d9928111e107d63ae80110dde07d47698f1f011a02248db42af8d124254355821904223e142b7807485534b0491242938d8209b213bd0491f85091606c818916d506a60d481a706ed08b610c86a6839f005c86c41b18e6e37c20bbc87d052504de3b584770fb5047600b8013002a24ea08bc717213d030e3ac80f6806b0754a0c4011806a00fc008406b82e6287a034c8d1198901961968362805f133c2f44011806a01a400780690022047408b80650e6a01ac017846d022e004403480650e6a047403587d7005e124424680bf089a154c01a868912e61bbc04f80f91e3e09dc7ac8ef70eea1aa44a38945099e2e545778d25286501ae2a987590eb625cc377824500320aa2032c035026e01a4008811d022e01943b5846d0fbe1c540bb80bf0d120d3c2e08a03156e1dc44a3894d172a2cb403580c3036101ae34190410d6e1ad4527821d09ea01ac94241b18d12298c59688131baa27a44d691b31fda30bc1fe8f1c834703244594177953e29ec9938771128e2edc6d78a59018737041da837d17fd019601a801100d204dc0328117023a05dc34480bf069d019608b811d0d1202fc01a817714ea280ca2281b10eba030c0328771128a316c2008aef129a2cb45428a75064226b450e8813034631e2032cab70e4201920d8c117017e1dc44a28c5b08022bbc4a68b2d150a29d419089ad143a1a243ef87151026068c8758c79149e0e840618a630ec6426c7728e92834729d4542844f00c905de4cc8a0913aa2a7c53d8a6b264e068c54d8771128e25344a28bb7165a316c82c81770e3e4bfa0bbce8d1026339c116413796fa0042035c81f12ed01a6008811d022e00d40358069085a1cd42a98b43263e4c843258c1d02da05d403a82f1127d01a60bb806926aa0abc23d81cf07c501ae008811d022e01ac0d8813685e31a3c95141b186d61dac23b802f1e0618d209bc46700220c0c3ac875b0eba04dc39a81b115c644c49518d1a826f0c0c3ae875b0eb201ac08b90c300223c0c01a811d264e449c00b80150a1622e401983e70e2a164400f8771128e25348d98b95165a133c68988131d1a0324178925313f61c1c981842b06c61a9436283cb026d0f9e7818a030eba1d6c3ac8e4f053e48ac95292a30cc50c0e0358117218600447818035023a00bc3ef9327224e005c00a8715117200cc00f87712366251c4a684cf172a37545968d13185e204c74680c90d120bc46e789fb24a610ac1b18707079646c4888850d019a3c72178c3a108f901a60bb873500d21f5a0e7c1731d6e073c04186e11899073e4498e3482ef1d6c3ae8489176a1f1c73d40698aa62d0c98f806880d7045c22b4069a6422ed43d2829f0dd5004601a8011001e00449d2803508ce05da008d3a500d200443b880350606251c5ca8bb700d61e7c9a68d13082e0ed4195919c80d700d4181846d039d0046034811708da1dac3ef9289274a430c0088771022e430c08e87df0e7a447410e8715128e25345db8b2d2572427487c8d3b1d310046199846d0ed6004447b4069822e01a405f93a5006a01aa0b8c9f703d208fa035c30302e21704178806b14e2285455689e1134a19fc190848b096a32545d086f108f24712035c2f10b8205c46488a6f06421dc44a3912509a901a601a8117274a0c0c23390c3023a0f9c0348467006a01ac245caad14e2297c1d0848a80d300d49d2811706060f9c23390c3023a01a4035c42b065a2b84206816d2576084410c82aa80d31dc42e08947128a253c5ca8bb718b624245ea8d13199a4ebc72e84b70f3601ac79680d114de)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c9be44558e6211543dd4941a0f21e6a49fc6811ee511be238846f002524ee2eb85d501061d7c0f6c4ef03d924de35386a5043213c403a49338f362afa2f3cc3d0bcd2496232840c85f33c7c17c891388ca004a486c5db0bb2020a2c1ca71074e28d2042c7e71745020e0418084810f0f2477392310b05021604380850025059e0b38648920f03c430048fd8b76472c58d936c91f32aec4068abc91e71f9402c48e3858a0c52470ce3705d616a245cc5c3192921ee3de887b1df922de8a3937e913737dc5978032913322044aa48978d961892449d14728150bae3dc82eb0f79221635f806c90fb1b0462348758b9225e2433c4670f55216e3b381cf1745214e34487050f5a1a942bc8b72905f1dac3ec481f93e227d450c8795140920169898a9a90070f345cf457b8af617ea3fec3bb06c51fae55c8ab310062a523eec5fb0bfa15ec39c47338fce10da380d1990d4918d6327803e89fb2d7c4408ce0886f0cb421b87af0f622dec5e1871103264a4c1088e80839f1f841e68383088247a40e7844107060f345e183ed8d3e4bca0e7c1cf09423c4c0cc8eda839f11c423790b7094e0b4418a411d888e1eba01ec5070bc100ce1d28f78802f38dc9568c0910410056230913d0731004e009804326aa49646be81ce8027005c00a8013006625041f68015002e004c399894b00223c942e1803d00864d545cc84cf006625043b8894713f63e9c49c811d0e0a1a2404086ab0aae01cc10d40818e0a1a247e2403380864d5401e8e63002a005c009873312961dc44a28aef128e22ac5db80111e4a170c5c180810f3e00cc47e88050fba449c1138ef51de500ce00a801700261ccc4a580111e4a010c9aa803d1cc61dc44a38bb70f3e2e5460f818b0f360b0c45c88f30b862e642b488191246204446788151116253459688ab006618d431284ad1326136c49c870109fa14fa399c0111e4a1edc01e8e6300864d5400b8015002623cc45c80330fd6280c3b8894d128a2cb462d87fd07be18d400f932f1c923bf42e48b7106e6042428087210e651ff600b801500261ff44a18805802e004c00a88fd00864d543b88947176e2e0c6d78c2913f51ff600b8013002a23f402193550ee20044792803d1cc623cc45c8033089f0e944a28aef044e3bcc22784510642316c5b89309138d0dce4a28aef044e0e944a68b2d0d6e1d4c1bc8375035e1a0435d904118b62f1c1b98105020e25ec57f905f206d1fae00b8013002a23e401e8e6300864d545c187e30c32007c08e87170cfe43d44a1846d21e11f761cd83a50f92250a3e9cb951b6a22ea247c5c90c4a181c259853e807b005c00a8013091e00f464088fc807b010c9aa803d24b21dc44a28b5f0fa63094893448f80864d5400b8015002627ec2478771074225144a18b5f0fa700f492c8017002a004c5fd8f4a893719d422c8894891f010c9aa803d24b21dd44a28b5f002e00540098ff085c7225433a42658eea251462d880a807b010c9aa877105c61f4c9a3894518b62e0c0408f3b224e004479287fd1706020479d912700223c940219355002e0054009803d008209941ea814b13f6184c06483a1245e252a171c7d3268e251462d894d165a251c6098b8301023cec89380111e4a09040219355002e005400988f3007a22e40198805222201041ea89fb1f4e0e8417180c9069a0d2c0fd82c1098609d47248efd16e2123c24d8501020e2ccc3ee87eb19d10b8e3e982e3268d20164a28c5b224e00444058f2485c7251462d8b8301023cec89380111e4a0b8c3fec80b22210b8e5c180811e76449c0219355002e005400988b9006649f4171894a8fa7251462d801121123c923e6c8050d751f2e7ab8efc80871f343b387cb268e005400b8013008600f45c180810fa614c430b86112222252c3f28ba313f6432c4a18f3b24a91f4e3e586bd268d1f3600a8013002e007c92c871d24b21f2c9a387cd002a005c0098043007a17044a586110d7a14c23e6c7cb0f7225a47018c63268e005400b8013008600f45c180810d7a14c430b86112222252c6968cab12862d9c4fd47cb802a004c00b801f0f96357c92c47cb802a004c00b801f0b6600447928d4721111f26236838e8f8f0ff46194733929e24243388675128e22ac3998ad70b62015c468818110a51f16037829f1fdd1e8e2e58685117518c62fd863109991d2e19590a88e7b03542f147298eba1d6c07891288e1b15e41b392930bf21972370c0c901de1b7e2f18aa08d331da41e28b588cdf44c40cf868f0d5615e425e8c7d00e919ae2ea84e90c02199e89886aa8ccb27bc6e8462b80222a92294ca0d0022288206dcbb7172a170c3cf879b0bc20b0c0c5856910221ff4030882f11862494315866701b60d0c33285291175199e00384da8c572e542e185e10ad222ac26987010cca036c05480a711761b2c3154665972a17842b48fed0a3a2bfa319c0a7210518162a090148bcb17246e645dd8f7a21ec43b45bba09200442ccc5c11cc916465158a4125ce319a2c7cabf06b21ee227ec22709fa1c7c35d4583a79601d22b5c6150bae216a2b2d0891555151653b8227073a0c6451089ed0f36396c4ad8d3521422e4c53b4541918a14f662d90888a2b086403a435183f60d421eec4f909fa2b62080ca7706320e6c120833f144227b451d805107ba4d0429583df152a) (ReplayFast.packedGroup 6 0x31b62098cc10555319e70e8e310e2244ba630ca3d06fe297217ec2fd0479313612a934118971e0461ecd5f14f12d1635f8b44913322643134c378e6a1cdc0094c1d983a2a623e7c7cf1465309e54d8a4515320dfc5354b458d1a2d1260eca331546428c52e4c0f94fa29ec51590a314a9302e29c916a97ff13fc85c8c9e855f0e4c1c882af1d092fee009810f08d63c325fbca8b0b862a225f0ca470b8629125ebc7550ea217245458a47146249445364bcf8b9229b25e5c5c915552be657c8aa0978b23b440540c7818e020a5dac47109452ece543831b14c90f8e1f18aa087e70fcc30d4ba98ece1f948f64b9386560e4c5f081b510c92e0e2e4903d1b5e256c4aa8c6311023bf4419c8330c4d2df65db88ab0f3e189c20b8157082126e62be9131137120be1cd8ef7147a0eb45128a3d16fa2e0c3ae8333148209544178a4f18a22e4a417cb7d0fc6369c3ec85a3098607544174b83947a2df462889051726293c5d38255148210c45c14ba78fc61dac6d38e29172f2b8c3ec4b83a19a2e0a5c9c95b120a19d43cf8daf0392105c5208b83866612745bf82c508192dfe1998ddf062920be25284a1060a2df4167831521a248fc5bf882f14a12dfe20b8b7d1496009c520833308620e4452790dd0e3a4b8c5244b7d88da1184528802714810abe00c823883cb1a0c45d81e50d710ab638286891ffe0ab41574b798d4e1ab43458b490f652dce224806f0e0a3f4c7ff929315870cbc5614b69879e4bca5b3c3a30fa112263d884890f5d23f608283a31a5a350c783487390e623f21f6c3ed21292d7689b862696b744dc3124701805a146608685190e02020a290c6bd20ae1d643ae822d069611242904b55838a130a5a8c6bf1a292d0e1138e24967b1eb47a887ae96771a3410d4b2f865e0cc40414b258f5e1ec45e1869f25251c3607583b906c50abe38687b2801b10dc3828f0f16f600340cf82ae963b0394041422d8e2208b20e6cdc7135d04c607a836281970ea4098812f039a032a58dc7e1162f3c4c57dc7d915d34a24571c5a309852b763f38eb295ab1d643ae8cba95a714541b04ac99a86202a561c32d06623e1425e80828a430f4c919426d8d7e09b45ac86a90a42014a4acc4a1094e0bcc18a48fd8d121c145bd87ad033e01d4169866f15a521ce38587ad167e15e404047fb9b1e1ee21a5c6bd02690cee19d8082824f2a5455c85b30ba60d2c6318dfb147613fc093434b9bf62234543841d06360d2c0648601099e3542080d0e5157d039e543895902022a1c34485df0d3229dc3fd86a50d4e13c427481fb042a082c03a808301ce17f432c8abf1d3623f443947fb820211e454a8a870d8e1bc43cb8abf15721fec9104873873e28ea23cc61110e50406344875b08f204044ffc20b0d5217b46054101950e174c3ad831b0d120cfc52889ff157e107456186f102021aa40fd913312b622341a4839b07521e4c30a8a3a82032ae43ad85ed02021e4a561c6890d4a1a9c849896521ee167437449ff8d121c1490b86a52126259487b859d1c8d07f619f81fd1586174c23c8ac915721bc452883df078227fc3088545952a16cc2a24ac9854e1a243528a1321ee1362561c689194a30847b4833b09d2020a080c5df127a0f041eb810114a10e362ef87e7071a11142218ac90d7a2b0c3ac813495930e3463f8431150e2eb43878aab0b861f9c54a8ac90eb21da48b78b3f14ee15e427f92bd0d5619fc8498ab295932a541c68431150e1104532831b18fe2aac2e187e71d6642244768b95115624e42f086251566133c29a8080871b177c3f38b7b15662b245bd838c959331fc55585c30fce1af4298805914a229dc55c932f122a215c9b683d904d12b0e35e8f9f174601644e24a1f865a104a509c75f14071ba42ce86ec93ff0adc3c9848d092a37aa4fdc3bd17b927de2bc85fe931f11cc4c749d781da067c2fe49d58c2a0f4c0778150927b2a8430a83d915721e4c3e3893c91fb2a8430a89df09de2a541ec8ab911fa1e4a49ecaa1152a23f647e875b0eb2185427f85b31bf6318c64b85111c9239cc2678aab156615ac2fd91470e123e8c80f820f127923f66f98a948f2b0f645cf45318a6229943ca8aa10d8618443f382b68f2b0f5c2ef86c30a62299401587e70ed21e5447e45318d860f443f3878f0eb20df2285c50b0a6127461c68609267e2d724e4c8df0bc526fe58b90ec930f00fc32d8733009a0f5c2188e150fce15f491c865d089a11842338199094e0c144c38aab14b629b4552871d0f7a25ac6ea816315161e548658a30930f01344c3811b007e196c39987e71c2a15f42189239089a119c23089bf12d21ef44e2c8fd14c926fe08d85c31c06318c6968b80930f01342e1803f0cb61ccc3f38e150afa10c491c846708c2261c5138a2914760c641f78b7b1465261e026803f0cb61f9c70a857d086248e4226846708c21e544c38969138a23c459689bf13921e5c7398ab893931f045bd933e938b42244dfc7bd1529261e2e1873318c64f344df89871926295a4c3c5c3130d26fe3f3867f16f6422454642bba34a1f9c15d49bb8ca200fa4dcc40f1d22064c03a499b81ce020a4c9c3191b5925e68cd8b25010525de6318e030b32344c8f8497387763d6410b85230ed20cac089802c92c3467c3cd494b89d21aa2432d38f03b117662ec88649287)) (q (ReplayFast.packedGroup 6 0x15f4250849f03320b4403a4389a3d215f43d7425b82b2184c97d8a9b0a1a046c4588947128a253c5ca8c5b1212096c5388fc30712004455286711c92344c33a911f0b0a16d40c381d110aa23721c4c25b14e222c44a28b5f1572309454081590c262a6c00b8ab518b621dc7d7810725f63f0c306894f12122bbc4a68bc7128e2e54286811b142a27844d284010a022b6c1c48a5f0082424452581fb06e6095c398906087132ae450a89e1134a0c64954849b18f1096e0ac8613153622c44a28c5b1f5e03ec4a7890916be251c45586a125f60efc12d804114be0e2455c88770a4e2a044a88b0d219a22ca293cf631e2d0e261df836b01f64bec08d80110ed62a945ee8a81106619d20f9c7590ec20e540f9802c84b7096c1df88b1129e24244a28c5b128e2e5435081590c262a6c5e1838911a61d643b0868d0e010e263098a9b002e0484293838901f6344c33a80c921cd096e1df88b1128a316c4a38b950d4205643098a9b03ae20e43c0825b0712149c07d91af1a2520e6075924684b705fc525836b1162253c484894518b625345e38947172a1a840ac86131536005c55a811b142a27844d28a5f0f020eac55283890ce211ec7248d251fda19d488f80450b0a40ac47381a704b6095c16f88388f0300443c0816d12a1234e5e191589163005c424c77115691cae27180828d4305643098a9b002e2ad408d8ab70d42004455287f111da251c7d7877501f60e6c3068a710ed630a45ee8af714bd1a860ac8613156e2a6c00b8ab515721a76138877085e70bcc924460d802e2ad41d283a11496010452f4271928a09c45af82ea8a4303bc8f483cb242240bc7184213874a25344a28373165a2bbc62d909719be04243a88753255a3f94174882082b32a3c96b8017156a046c50a89e1134a1dc44a28c5b21122a940088ab9193e267c30687510b9a236c3b8894d128a2cb45af86b90f7a0bac599810d835e20e200bc11b0a422a3c00b8a9b007e2a942e184ff1c9223b41ec87f10fce043435f888519064352086ca4b15362a3c01f8aa509fe39244768b951a4a135c2698c63120a23c459688ab18ba170c50a89e1134a420c31281e50306029c57f87f3109e234c109810d0a7e06b40d5815d0d8e056454089d10e2a2ea2109c0792015043645585c3210618940f280a70fe6239446988210d761cac29f40c38e2a3a2a00bc50f021a29c41098a5f063218542908a8f142a27844d283d9240a2ae406187930d7e2cd45258aa5073a089c27f85c921121f345ff88f518c61cc46fa8969002d030e34e8ab7240a2ae4287821314be04345388521151e1d7427880c3154a17248448f1b11da318c3508a808187143c30a88b109d213c49028521151e1d6c1098ab911d601d4061909516ee2ab2061c0c307160b4c10a82c70106212496948eb81da19442fe48b18a1e22c459a8aa491631d7410992051572143c2908a8f0b921afc278908925a623b463186a1a34a22ac4b48ce08d3b481455c810d14e2084c52f83190a422a3c3f38f2b1c7e2ab499f8aa50ad7172467d450f8a42143c02a856b021a185434e80c911611a76287810d0a4201542b58615116203b4902810d0426143c290856b151e29c4525822714be13fc26089e7212a1aac0fd896516ae1ba43a887150f99143e30a850f0bf6277c30a86bf1c421d647a2924d0d49143e1ed86150eb62d62109c10d0c2a148407781550a1e084c2ff87630baa2b1400f42138a4204340aa850f07a61854109875d16b1084e07783d30c2a489c85f8ac50426020c25f84e513ae01d2287c331042e473a0aac0ef07a6185402a81551b1227540da850f02320cc427890bf195a0d92287c9d507a618546c481b50ad60462086c615021a15ac2878a5f01de2e0c2ff85d50422007a287c33f021a15ac30a8769078e1e4c34e8ab90d7e4b4c19984610722087496d850f212a26e4475469d878e18546ff410d8c2a0f1c6ff86150ed20f1c3c986a11706297c2908b35154a172434e86bf1572009c5408333021a143c86a4b8381de4e8257bcb83150114861ec8521154a1f1c01f452187b209a41ec86170236019c53885211bfe2ae418c862113c226943f38ab71f3e1af43e3875915362bdc97d84d5021235244818c650cea0b8c63e8d128a430f6430b8dff15723e7c2e4875914be019c53886210236278435e85210f8e2adc54d8af709aa0b8c084890312ce3194689867518fb0bac7984af795363ebc3f888ec8a1f0ccc1e387691e6a3a9c287492b8c4e18940c184ad15ed043600c810d0059143e199876913ce020c99682a714261ba439f913b0a1d10e64958439161e38c43d6492b8f62196473e48eb81da180a171c8df172a380c5af8be5120638e471b82eb05c51fc654d8aa5156e28544f089a501b72e5406d8d128c631fc41a440b7807e31fc0088c3326e200fc2e98793166a17fc0088c3316b218c44758ec90ba611845ee80b71e9923ae4758aad1abe2a32475c8eb165a25ac98e48eb802231fc9b988eb098118c601f85d30f262cd42fd91470bfe31f4074843d04324cfc6ce836119e62294355832f017e1bc40418631052a13d44b4896b192e37543c4892a98fb31fc008937098ef129c24f81b7216d177666885dc958b0f445624c719c7e00fa564ca3315923bea33cc6791b4a34b215dc7e11c3a3854233857d0575) (ReplayFast.packedGroup 6 0x1d9414085bf028a298c53a8a4f14723c0454941458ece227409f88ed18c6229c4828d1f14ae4d2453c413fa79a182464f8105145903961a0832d065603943b3800f0e124254344819707a230e410b826d16b23af45a886bf029204fc0a2836911fe1aa40c8936503ea1c5439b873506060bc20cbc341065e0cc4041876301ca1c2484a819701e213a4300913103320f343f28958832f0d04198832b01ca1d9c22b83d320ae01540cb806c87db068494e814a832f0f4c84a80eb0ece0fb40cb923d02961e144c1445781ca0f9e3b387e5254e3f9c5d143419f7a0f341a041f9842207e21a0c06d01c90be64ed8ea7010503963448341065a1c1c66d90670e0a003c38490950de210b41e68d4519ee3e2c1b186a30192039439c80830826103c36e86db089a0be41f3875b099a14144bb895b12d21e6c2c743e7865a32ec99c84c50cd216942d383e714ee24cc5288a3b044e0e8c32043e791921ef454f8a3912d20d646888c2a86831c1484a87070de20d042af80f108ae10b41e6939f065630cc1f385430935157e2da832f0662020c254832b062e1c140078585135a2adc55f89e9150a2a7c5548a750e3a170c56f896912ce25b470188291156242431386251a3e19c42f185e10d06029c2af8f1c8b0b1c1c91883cd0b6a0cac18b8341001e1bc434486a10d3e0da406485848d430f343c9879b12b60bcc7019231079a2ae41f18a771542178c064939f06d229440fd82270d4228ec30b92de8d4334d443783a304ae047c1bc45b58e0a003c38490950e0e1bc43448cbb079a4d7489f923126b60d8c06480e512e6126c2c2c79b12b6380c2a183e30dbd150e3cd886912a9126e55f8a85149e28e470c8a7506420d645b34419956e2afc55485e515250d0684a875d068244c40ce931086831d743ad800f0e12425438387050de21a241e6935d227e1a8c483875d15aa1da42cc935b06821e6c179895b18c64db21a0cabf150a29d452788fd14710bce2cc88c9177e468c57c401f894e0bcc250400f8e1242540e5801f001e00fc4dd85d3115203c41a086a30bfa1d743c18364801f1c14008800f156e2afc6be8aba801f42540e5801f1b52003a1a0c6890ba6126c4ed8584801f00440078ab5157a22a427781f79abe2a42093cabf06b230b200fc0110e0a072c38490950e0e1bc400f8543024e05fc37881f706821dc44a78c05128a2d7c4a68dd5128e2edc3cd8abf13d22a1454f835920d237b43a38a3906360eb401189cb0832354a0fbc6f10b6a1a8454381f714c91a862da876f0fd21bc48c8844d0d420e6c6c046a18de2075c14c84a1060a105c71345b58ede1fa43788abf06b2495c3b8894d128a37545af87490f760c141ea844d0531150e8a381270a8600449ec45438022150c543871d0b6a4ff460845b5802203b48fb85d88a8700440fb83419afa2992093cab70a862a0200fc0110e0a072c38486f10d12049c55b8ab9156a2a0452f803f2442174c24d895516be2efc3b4834115ea007a093c1cb0e124254093800f0022174c8a380ed11d647dc30a8a911abe2af2093c1270396003a093c0110e0a072c38486f1228e049c55d8abd1506298438e8d832441049e2e99021002216d45438abf14ca4884093895a8b6b174c81080110c1a16d42ec466d957e18361ac8a93141e456a2edc45320ed176661e8a868b6b1c742e990210f72259c4b58bb71baa48846788a568b0b19b4041454383ee297a293c4cf211905ae0b580828937174c2aa84e911250d4653d8a5915422be420e90ee86831da459b41cb83960d0401f41cb8de20d440e58ab50f3625545af801117d62af20e5c35103964254383852700221bc46d0849b11924cd2293d0950e0a00443f4835102da1bc42268527082e104420786dd0ec619246c0839b0801149e1a886f122110d061a0909502da1c24293435183961c141a0909502da1c243838ab715760d4454f85278ba6451c32490cf0aaa1b7419d8b5508290d464f48011157e298c4d6817f06a2126c53a83a10eea251c4a2894f18262d7c57789090e4a0c6433a8671035216ac6a982c11326225224dc16d1bc90d460b683511bca29d21a8c9e900222afc0bf83190742272c3ba8945129e2d7c57789090e4a19d433881a90b5622521a0d09502da1c1c1a091a512850d0684a816d0bb20cec384870512f20d040419131033a176c8d541cba12a05b4384870720ce0d444a186dd0396192c2ec85db0105072e84a816d0e0e419c4a1832d1982004473f8013263e072c6108cf717e60f343b643518d12310c8d3434192f24c7c2a9864b032605d403a854301050cee19c833a858b1ecc356841706a104360868a5f058a47a455c8441109225145af8fd326390b1618b810d14be11041b082c5043238c2162ca9b062e043452f8c7301922ad463493f6821b2ad43aa8317142a278418d8319063e2a04538843108c22544890815709361f8c55c852706820b1414b849d039206cc69080130236160433a89051202318c5af860905d604343de43418eaa2c447188aa51536420c47d8e0318020d02293c31706362a0418c8a7109361f8c55c895102ae11848908431156a1d543d985270e164a845528c5111f6189a293c6f105022ab499f9141123e25ac663449b88c210c470e84010f5d054e2208c450f5e06740a982d515ca15f4858865c8803))) (q (q (ReplayFast.packedGroup 6 0x273c12f9169099902ee3828ab701ca2aec0078aa9212a07d40eb814f0ee2172450e89ad128a316c7248b711dfa4e5428080fb166602ea0a7c9e9135a0b7454f40bb929e24244a68bc7143a27a44d680ed0c2602ec87d814f149e01141cd837304b21d0c33841f58e0a29d438280e51576003c5548ab7212a05fc0eb83bf03ea03b40fe8abf06b21f2c30680fb0c26053a0fec0ed03ae1dac23681b103fa492c009810f1c52071c3b1927903260faa0fec1b108da1dac1df868903fa1cd42cf859b01fa1bbc9c287650722175c0f7808283fb1dac1df84c309922fec92f8e290296097c133894b24f106c60468089098606c20fac3bf02362aa44f48a9f0ee2251c4a2894f19ea2e545af8c5b1212344c2c78b711dfa19d4064876b08da03ec0d3889511660b6c7864197809e2b2a072c6f10e0a42540bf800f01ca01dc08083d7110a065c3b481fd0f3607d4026835083eb257c484895b18c6380c2cc8d250c0e18240fa90292056141c71181a709b6074442a88c283fb26b44f48a63153e163c1218a74832f07d408c8197153e09b460c8a38832f04640cb879b183225545f68a3a83eb046c0fa879b12aa2d7c4228e4283eb093c58a858e828b0514555418d86763082080c10100ee01f42ef86bf212a1c140c6801711fe1854076875d0ece1da42fe866d0de224f43cd895516be2efc3de844d1371063603b807d0d7e003c38286f1031a23cc20c8197832e2a9454791bb2111065e3cd895512be2d7c48486710b662fac54a418d8e0a003c03b807d07ae221420c86f1029a1e6c4ad8c63031a2f2c9b6418d80ee01f43788d8b099505365528aab1abe2a2a080c0770d7e1a243ad85d70baa27fc041407d8d7e24ec23c40778e0e425403e80770202039c07287090292053412a8c4a820301dc382807d01ca1c2484a87070202495c0a6c3c108c237948d2818d16fe1272080c0e701ca1bc40808f551b0904060738077001e1bc40808067029a065c51a81f51549065e0078689004e065c2df85c31bc629f20cbc71d032d07d606b8960832f1af41c3414d80ee0404033876900fa039438393630782379404d8bdc8203039c378810115364974544410181ce003c37881008233005c51a41018f36256c4ae8e031baa040406b8c1f028904063cd895f121204047bf8a2c820335fc00b40e780ee01f40728a6501ce2a54378870502022ae2073c705157e1bc435e81190f8e18440fe80e682332afc062c0671936472a03bc70500fa039437880c5023201dc37880e50e0a01f406288c9023101de5328a5114ee0c641ce879b00ee2c7a08ccabf14c629d452783590231051655282851515031603e8705001e03943788145018a053499489c51b16065a0a6c0c5089a01f40728709212a1c1c0eb814d189a0f648d2849d12b20c54177877b0f0a104439c923c829b0f6484a81d7018a01540a2844d0e0a003c03e80e50e121c1c344865b0b3205348d283ed093a2c3418a82ef132d053657c9341125e495a062c145089a01f4072800f0e0a1bc434486bd018a05349a082f324ad05363838689234a37ac0fa814d0ec907d63ae90950e0e1a248d28deb081e3da40b4872a829b333c19d40c5828a113403e80e5001e1c1c38286f10d121d6c7cf87630d7a371c7b484e3010603144e2939b05e6126a0a2c14502931af41fe861109de11e47cf80512165051603e870501ca1bc40a293410a864c6a0a2c07d01ca1c143788145156e2afc1ac8c59152505161ef81451b16005c9944145957229942a28a5082330c641ce87d080fb1d9c03e9209023201f40a68705001e05143b387b70e121bc434486bd0fca3eec6ff82af062a0f640fa85bb082e120c3ec8715029204fc4ab87a082331c243838767053101f603e814d028a1d9c38490950e0e1a2408c82998fca3eec18a829884db431c54941198c361d9c3f28fbb03ae0f64157831512b212940cd847107e6004c08c80190fd901f60a681450ece1edc072800f0e121c1c38286f10d121af430b80510b761f947dd806d062a0e6c14c82af03ea105c24187d90e6a15dc13684cf00fa3da2136c303153e29ac51790e904d90c0e2f088e91c0620244ad879d14c629d41c28a38855f1f943b38fbb0fae1f6c39a8471008507d67dd8fab00262b8c3f6859b1b8e07d43b242998fca1d9c7008ba9234a3eac571414d829a0a0635e88f2829b0bc40a287670e121c1c382861b078e1f947dd846d062a0a620a2c1450ece1a241818615029a1d8c2eb85d501060abc47987850f160a043eb87d9134e044c987859b08ee486a157c7370e6a2e4447987670f0a1e2c1578f12829b0c0c0a2814d0ece039438486891bc61d9477f8337010613a47b4878506621cd436c850901f90cc60fa87d90aa249a2181c14505e31f945c542818ece022423f87d90fbe1e1c1574197956e2aa45278a930c0a28e20a6c0670d7a18442778051216611e20a2c7e5028904568af8114828b1d9c072800f212a1c14378889d00aa051478987d90e2a1cd436d86d915c6142426481bf037203f40a4814d2652065c19d8414832f065c52b8a2d14f229a4521841d073a089c136c6410f39065e27f87ef12c505360768615029905265548a75149e2a4c27f82270b921f320a2c767113a039438487050d12113490284671f7611c400987350fae166c99481f50dde) (ReplayFast.packedGroup 6 0x24244ad905115410e361c684928f1b122c4ad8c9715662ae43ac876914ee39cc9978a9506fa29421e8c3d116b1122e3c68aa10926122c9b8878b8f8e0f341eb80510aed122e55c878d09262afc55986f30fd61e3455086bd07fa122a249caa1156601b463f867f0f16124c3c78a50892731fc5e582410c2a124a3c5c06d18fe2acc33f878f0f1629423c7c531152a2f2c6de478b947631fc5558aa11572090430285c9152a1844249d3230f15076608180ff15b106de3f383cd0882127c25381b7092607623c6cab3071a1e323c5ca7715662ae43c58a508f1b2ae46668abe8f173dc49d18733011d1a4e5358b811a4a19c430b804f099e169c299459590ee3f2c476448b87b2122a1c3c5bd14ed01b62ca83870e2e1a4c38a806d0ffa0d4422687670c5e1f843c78011010a016c1eb88388b2b0e1c349806d0ece18bc3fe87e10f1a185430b878b0b2901b61c386930c5e21bc1ec806c90df0e1c38b8a33070e1a4c0088aa30c5e1c545d4884911e6023c5b08a6f1b5e256c434cc631015215633f8c9490930f3403648458ce219d43a08d1118a920ee08c883b154916562ca8a8e907729c49c9880a907329745248aa314de0e7418c8ac8906738c489882d118ed1e2e863880488d70cac5c9878b08d62192317c3870d26004435e83870d7e165438b8aa30c5e1a4c38b8a490b2a48143028a328b2b1c5c5464387a67e1654538933f15722ab433f871517520e1c047459595721c543b3846d0b291ff655b871715611fe63498ab88fb71f6c32692a08fb71da419980b50ba61da46f18eff12f205d41218649219e004c9308dee8fa303243e847d7968e14fa3e8c4170e8d1e563ca8cc10c8a19242cd80128f2b05cc593478b88821e1600f83608f0339d4208476d8cd608645e685ff06c613a4597466b86ca19ac1b4457789de1af430885330a5e164c2bb474786561ff2335c7610cd62cba390c747088f38c422387208e8f10743a38bc301e2112430086a309d20c0a3a3c76d0e8e3e1c2c2c68d0b091db620e86010e8f13c46cd47218cb238c45e182190e420d9c3a1c761165e1cae27486aa8e4338c410c8659178617e435590c10b091c3655281192146297a385c19b08211c2616584108dbf1c84909439789fe21fc1cb46d9801a21ca358ca23144e0e8c52946af8b924002350c3b9217d1a7e3b8894516be1ef40d78e3a82a3038c0a84665928e25144a78bb718b624243cf82c3115617243048df90cea3cb445d8627034e02bc40883e924ed183620b897e8a370c8c28d446988d211ac00945d9972a344a0ddc5d9037600622ecd29b0376006a2dac7591e81123e4a28c5b128e22ac24745918ee22ee472e455f8e5e1fe22a1c3a1076310945de428592763c12134c1c10225052630a91da811f09a40a4803f011e0e6c1e083cd07ae299c6578c0f1482237c577855e811f052453d826914562a0404786bd00da2a1c8278bea811f2a040a482690bb2186c1788a6714f213fc0a48a7b007e29f42e18a2b00a621fc1d888ed0d7e0a141eb8c391826023c52a81fb13250ec653c8a2b1482011c27f8a01139a089c1d193ab212e21fc2c8883b11e240cc5ec83b0829316d4520814907821f1c54082691456150c53c45b98d7a311a2bbc4ef0aee16e462386ad00e62cea0a4c149079a1f1c53c826914562a042da8a410a87150c2ec41498b6a2a043068a870e3a09a402886650c22175c27786bd02921f9c2998a7f22962a142d386f31b19199654085d90c1b1f9490285d714f216d45208a6715e629522ebc3fd113916d61eb87c7110a1764540459f8e963b5c7ac85858d16020a2afc22727560de22a2c8912111150e008860514f914766578352898b185c3ca449b9dfa03ec78642699502126c53d803f04d22a1c3b38f9f218e29e2134ca7d07b21c746af87b914f225a44b382691c062edc45587e700f301e4542449b95020f6490287c70bb1122e30a87928907422453c447f8ea61ac41bc44798c9e4bba181cb2f06cd01e64c885c30bc61e7c0c585e10f3615a450082c31032248c40888cf108e27343138625014e12b4181816100f206946668675120614748aa40798b86189c312863302c201e429f445791be2204841441d9db20fce108817881ab03544034021804219d21f6d02b09b50fae379871920d50e1e0088aa50232172464e43518fc23a2a1a0c1790ec90cde2d98ab686632ff49164303804a24aa179d1cd1a9d0b763a992ac85b7004433242a180224fea14cc1bf05410a1600e8b44802b0dac00a426d82de474a133c90d26f107e619781f884bf0cac38642598ba622da121c333131d07f62ea8ffa82f317540fe40e9866a05e2041c0e9010505a60b4808282df05bc04140df81be020a071c0e301050386070808282eb05d404141fd8bae020a05cc0b9010505e619b80828183030404140a38146020a00dc01b02f1006600c81788227006408941f5a10a2ab20a7d08719e102ee382800f01ca2aec05d8a391552172455b8a1d135a42540bf86f10d12122c4a3894d128a2e546098dd516be316c2c78e491dfa4e5469684f501f6040c07f8a7518521dac23681b114c60eb48518a9f029e293c0fa83990472076c4bd83071a5d07d64f489ad062e0ccc5428f671a7e1abc7d9414f89de11b43b58c29077a24ec3608f3b13f640ec1c986a9066e)) (q (ReplayFast.packedGroup 6 0x1c0446987ff0cc5234e35f81208fff0044329864d11a5198e3ff819d00220f44532870100ea085443786630e8217d434c486f91922f0c35647ff80221ffc007886f0ffe1bc400883d114ca0e6c99a83ad147623643ac875f0ec21a2c346937b018e0e4c91b815702d611345438bc320ee2afa46cc01107a22994380876f02421bc44858c8f157d1ffe00883d114ca1c043ff80f7042a2c448a388d3807e234c55e47ff80221a243ff886f818a2af23ffc76f02421ffc35688c911a51ffe00883d114ca1c0410a8b110e811c060738a5107562af21e8c39b00220f4492287ff042e039c5288abd074a0ebc09088d911b629dc51d913106ae15e435287590e011ffe9418369226203da1e8c0110ffe2af40738ad507a217d401f47ff833a00443b787ff0422086410b807514a215f42bc83af024228ec43786a48fff06741cd801111ba0d843b080f7001e2f0c3ff48dd8ede44c409092870d59236e008923111b30e6c1b183690656085c53b83a514a1234e3b780110e81232626780110c9e2a8401f91b31579099e48682671f1e1922449c34327ed21ce0b98b228b5716ac338433192fa03fc19847fb86564ba23a0cabf157a2ae4439934b11261d0462886890de2311c09087fa916f136410d47fb95562afc55e89b1179638e43b888fb0c4e241437f86f30dfa251462d86650d021a0c7fe87fa8e832af4628890515722af44398c5f172a2afc44986ff0dfa28844d886710cea1d040e48771129a375459688b714ca232451d897d102a222c966850d28924872464cbb7172a21cc55f934b11261a2437887e900820f2c96684cf0d56007c20b912c916f2a844d88a210a1a22dc2c88771128a253c62d8909281d22de65380d7075a251c4038b95113a31ea458c46327c21534929489d976e3972449d1851579093e344824f01ed22462c684c30c85223e3b888d90e9d21ce55f8c8f157921be34580e08f6b107427784470c0216140788bc317b61ed2337c70516f6214c7ff87ad0cde1b045a4485f862e24e241cc8150fe612b431247fb8ce216ac005862482cf24340cf819b02ce155406341338312062c09947eb81c617fa2cbc01d0d22122a1fcc2d3033601d21c6c0e907f1093e105821500ea05ac31d405981ce1af402c8597071a093c1e68f59007e166498e896918c61fac3b4832b231a00b23f5c5990fd64c744b4896718c62edc7a78ccd10be29ba3f5ca4f156e2a7c5588a3914ea38346a6932e849f00fc127478f9536244454c424f80b2165c1c680e7049e01642cb838d01ce4c744b489671c062edc60e93af199a04646558a9a8b2f00fc3c686890d7a0f347ac80770d4e1a9410c84ed09c62b0c918859700e9093e55b8ab119f225a4701824e8f1b1af407286890d4e1a944b284ed09c6122a2eecd25099e19c4715887687c725b4484896918c6380c6928bd5187e40ac7f689291a9101663c6803f07c61af407387e71c2a1eac21891a110a601643888bc3089a066499f85990f8225644b4896d07b2380c69a8909170219c42d385dd14b2477451745dd80a2349426785dd0a651e361f1856584aa023a1f1c6bd07c61d6404243e38d7a08b41a5844907c61aa42718b2f27210f8e35e822d069611241e680850fce054ca0942b78d12485c38290930d4a43dc27684e3011a027c24540e7856e1af406280e70fce214a073c2b70d7a031434480e70d4e1a9427184ed0f160f8c4b2803f09150f8e15b878b007e0adc062878b15421a2435e80e70d4a138c27686a7043201d41088b1d165e2afc26783e30bc2380c4ad879f082e4c42073c0e701890e1e19d8764856f294415b856514ca28ec54a83870ed22ae40628605155600fc2e98dc08acb0adc51d878d0b762a8454a856519511e36062868914a20adc51d833f152a1e344628c5b21120e1c9a08aab0ba6378a3c6c2b714762a54528901515711dee274818c8e9b17542fe85fb01da2b948b843c785b61efc8a342b7878e3ea42ef81551572031453b8a6514a20e749a082b70ef62a5418c861501ce089c27f874d0d120634274878c8ef71dec49e42b7818a0f1c53b8fa902aa2994528839d152a2ae42d983190c2a0adc78a87590eb6039c11384ff0f1a133c59a85110a822aaa3c6c5ff0d5603240fd8965069a1ba4584888e8acb237c62d803f0ac90f1e1e38fa88edb133c7ff43c795722a541e3874d8b7e352a1e3c0c50d1218541e38de326821d1e077876c8b2f2c74988455781921d1a1c3ca77070e1d443aa9250870f29dc08284ff044e21fc85d88f50ea637d41c341bd837a0062245c6e90dda16742ab44758ff61d32239c40d08ea11cc009438d8b2e177c1c6878d0b2e122c062478d807e2aa22cbc0c5002e01b43c58a9f209a2a621c6c0c50a1a170c1c6848b17922ac418c83ee89171af498e8f9f12ce1d6426a438d8b8601b435e848b20ae0e343ac931d23462ac2245ca631b7236121c6c01700ce415c56a931d12d2259c64b8bb7199a4dca062c38d15662ae455f848b12ba37540628e2d152903163c580c514a2124c532848b12b6380c2cb8ebd2395165e5508ab315722afc379849314ca1da453b867f0b2d03162498a651566122c4ad8c970f162afc55c86f3018a4cbc53b478b87fa3e7c3c5449380da2acc245895b192e124c6208a9489271e3482b878b0f1a415c51d848b12be) (ReplayFast.packedGroup 6 0x1dd44a3894f172a24243f58a6d219a1e121f9c441003e0f2c1f98a6d0a5231cc96a80c9245e29aa294c3f30082007c1be8773128e25144a788ab16be24245368a6b0b860cb453384410796046c2948a7709131f8c24487af03ae0b42294c03714da37b47e0867505d6306c44a43f3802229dc2948441103d007e1f983a5003e010435c881710e629b43c2c01107961dbc40f87e90f09207e1e58c7306c203ae075881e90e70fcc1d2801f25aa29ac1e58771128e2e543f545d98ee217644a3481f97862c6240bc1c91a791fae8ce8c1e8d730fcc1d28441196a29d200fc3f3074a0df45358041165e12a4196917d131a143400f8679a3e615ca00fc3f3074a0df400f8a6a86fb2cbc3b1861306f9007e1f983a514ea01042ef801f14ee14a63b8894516be0cb45df43f3808228fc1f9832d148214a43098a4520e619e4527801f170a294233ccb2f09520cb452089850a1a15ce04987711732251c5db8ff70f361e7c2b482c30ae514a601b809300820fcc59784a9065a290451f89850236143426f8a450a5229440088a4717c2007c52787711732251c5db80db1fee3f6c8258572803f00441e584410fc6122440b81d7003d14a60208aeb065a309452042d1894e0b444ac44df965e1d8c1bec0ef06f90fce02084df07e629141e5876f06c20d8c10880c901d603845258771128e25345ca8b2d0a5204845f085e28a53138c34586a51f92425460f8a49148e35cc4868f9489bf01042208cb5149d0fce1e5861301de4b541b2923109d60fcc2ff403b8586446a01cd00d042a38c201bc52913b2172401c80370076137c4f2860f11da23c44558b2d0d721aec33e867f0e2a277407285568cef024c3cd879f0c4a189c1618563030a446a2abd25b0dcd0fee1fd8f0489bf137c294c01113da4044631896917d6278226fc9d90b922bb483144758ebe0fee346868b0fd50f6e45f84da85eb318452f416f921a05ac06341658f3e2a1204cc2a7053e05bc0b2854b00e9025e46b853e812b04145a683788127024c23a852881270bd40498a1d1aba286404b89f5012a02642e486790cee27f448289030a8a380c5db8a05243228243cf90a31a26105c2ab89f885eb357450c89f105ea00fc5068a09012e27d404a80990ce215144828a051c06318c3618617009e349426f887685eb357450c809713ea02541ed82f514421d9c75e854514090f6e29482f59aba286404b89f507b628546af87c71409024e6ae8a1907f6207c6ae8a19012e27d423a8a210ece1f8417a8092903f357450c8a15012e28243f38873218e207a439cd5d14321f9c01f85991412285404b89f5012a02648638679140a45344fe4303888e180427884e9215e0c0a372c6c1042e0d843b08c6f165d1a66218875d1c3a17b64dc87ae82d305a403a459f876e1b042cf45b9842e1502104d227041205e204bc0971aba28622b6c33322c91506195844125d1124e3b5832b2351025e2498a1d012e0fee63f8a0c812f025c049ca050a82024a04bc493143a15b451087e10022285404b8095013216e438a806d06a217b44a986f10f5e2cf40398b3f0dd60fec79745ed892628742b68a210b72186403645b9942a3e7449a89091e5915b612087b70a631e2c02c4475942a1c7404b809908e9124e2498a15012e025404c89530cee1bc4379890314221a2435e85b909aa2822249ca15012a28146af85450a510f1e74781ba845b485c451822d0e0a1a9484982b70ada4d947188d9a86fb13842ff42db9c922a92150c1d30341039e195915080fb039c347869102ea0b6c03e8f99228e469415042db8d1e1a440ba87610dca15348d2841281cf039c45882db0a9a154c8d2887300250b6e26c83c681cf0cec19c8555078d03160b6879480fb136416d40318062031455c80e70d7e0404344807d0d4a2a542678e171b9100c6073803106fa00fc5558aa1018a2ae424992dd152a013c2988abf0d12039426a86a511da13b472494011d4100c6073837d018a1a2407280310d322712249c6bf01cd0df61be861511aa0df407383d709262994288c6bf0b3d124e1be80c523f22afc3088a95157216cc27f80e70d7e040434486a5099e17b42888de3118e406c543437d81ce3ea42988abf11d62994249868906f9235651d8a770c222a5447e890111a9241e2aa833a91fb316c95548eb9f521e643088617154216ec51d8d1723962a1c46f8e03007e316c440895b1556189c896936d02ae105c43648dd89fe41b246dc121154d236686784c291a71a2407b48c993ca26a456c46b18fb2495439a84c888fb128c18a90d1011a022423e44af867e1ac451f839f14490e36344838c87a312bc7eb434f80220d3c33183d101ce1a640628689001e1a942f9803e87a300441e8874090df1a2c0ba43d18cc6232458890c10caa004443783d10432085416382d30ec21a2c9a0870182ea104a1a7c01114ee198c1a78abf0c9e2c4432a88c9218221bc1e8803f043208543b0868b157a2994528831921d64d0422681752149198e008812111a6039a1a7c0110cc61a2406280110cc61a241a7870115651ffe2678ede8e032af46588ab88cc700443318701007e03148a3800f042a03da380c0110f321d02331c0110f32039c3a043d1962223247a2434f80220f4453287010cc629dc99a839f157a28ec35f834f1279198e00883d114ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f601b8f808bb700dc0498fdc8b5b024c01b8f428a1f00dc44a44df806e354a26bc037114112c601b87f6891300dc359444f806e1fca21dc03715fd0fe601b809315ad0fce01b809310410e56049803710390b5601b8093104d01ee01b809300f50b4e049881880c3024c03042cb8126205215ac09316090ac60498810849f00dc6a4421b81262392107c03701262f620b7c037012632320b5c09315b5017601f83fd0ece1d7402e8c7f02d605bc37882d705960b54802939100da00ec3b380310eba4c2c1078413011e394c56f420f8ece4c2c01d803102ae083c2ed808e841f1d9c03680310eba10342268bc082df05ac02e8c7f007e00ec3b380310eba1d6c3ac80f703f6085410c82c705a605bc352877f0c5e3b2498590050bfe104c206831901923e0c226850f17c62f0444486f3069a0e74524416f82d61d6407b821505a60b1c10c805d0ece00c43ae816f0826023c013930a82df00fc274816b0eb203dc10a820f04321d9c0ba856482d7017401f876700621da43ad8759228e086c12780f702de4a3427884e900ea1ce40b5816d0bfa082c0478caf0c2a4b92127c05d007e451c3ad824f251a13c43ee80750efa1e0c0b682b116ea2242158c7670ed24e34747424f80ba086c01f91470ece1d6c3ac8d270bf61df43bf87830c2a1aa41588f831736192486780130ae207140dc83f90941086e01f91470eb6086c1278649251a15c4767424f807e451c3ad87590fba1dfc3c18f59049e22a46938fc9017222447688642849f1d7427886a3227d086e01f875901ee08440b78b35251a13a40b5893682df1d6c3ac91d10d49017601f875d0eb61d6400788d3056a451c4f7805d1122153403a821b01e208440b7816b099218ea10dc03f0eb6003c3ac82b5228e0174448854d13de234c12780750ece086c2b2906502da2d5475b42b5801e234c3b3875d042a0864163820f05a62bf43808564818b25a44b68c631212347c955811880771da401d8a7518fe1da45368767006203145df896918c64224534896d1212380c5e7875d0eb20ff435e805919761a4a062c769007629d4538876700620ad40628a6d17d625a463183950ece00c43b4803b14ea29c415a80c517d625b448489691c061ccc5e783fd0d7a1a4c02c40c588761d743ad863501890e568448a68856b00dc3b4803b14ea1ccc52983df14e226343b3803118fe29b45e7839517d6259c48d83f314de0fbc29d831f063a1fcc43c8e1514e21c743789193056a18f21f9c769007629d45728e14872b29b45e78b5b17d500ee3b4803b14e1093e3ae875b049e085410584c90c7e01d44cd80c6807700ec3b4876700620ff41becd5f14d100ee3b380310ed21d64535803b14d229c435e90de80771da43b38031007e29b45358599131a13fc64988310b2a23b463184d7176e22ac4b486270306024c2f2879f0f36331c01d436989b215bc2cb4269872a09a41c842f3837e2b8a177d3ef15050b4626f8a6a84ef0f243724165965e059208ed23300e9027e220895905a2047203cc4410796122200fc0410796027c008820d003e1104244401f803e0df404f820d00820f2c08d807882cb03841b140798eea253c484894711562edc5ca80110fe2059403c842b065a119c2068259219a127212cc2ef11c505961ef8165129e24244a28c5b128e2edc2cc82591fb610845ca8609182e26d20b2c947176e05943cf8259812600dc5548a4f135a113a032c42b00c9083607783cb0c260fcc91884eb0bfe03ae9228178813f027c075861304b210f41f940eb813e0df400f83cb0236143413b80eb0eea253c4848945128e2edc600820d05e60c8433c8775128e2e5459582f3812600dc3ba894516be2bbc87e8e37129e24247e0881d117a251c5ca8d0f0ce23494258911f09b508365af8a9f1eca123a075c01f06fa027c13b84410ee6251c4a28b9516be03ac79483690f4a2c4410682f309bf309453d42f388820f2c5958b5f05e508361969091053e083457e870086d311047e940eb803e027c3b9894516be11041be827707960da46128a7f065a42440758c7286d3007c04f8773128a2d7c1be827706d233e497d4369803e0df404f82770ee625145af894707960da4064885f18e50da64038f5c84ef046c2dd82770ee6251c4a68b95165a0da426f8ab286d311041e586e111460da226fcab900823ae213bc093154226c455f87751762251c4a2894f172a2edc62d89090f3e24cc4318277058615a47da448f806e0bac71c85ac80f329f403c8a7a813f0df400f8041013e10f4247861307e5123e1e5848f0d720b34452409f86fa007c020809f091e1ae4215832d062a118c6ef409f803e0f2c3b7861301de4dbc26f809f18e64d6c3a084eb0bfe180c3af857d0ade4f8432f46b9879616643b98947128a2e545db88ab16be1ae4220848f065a31cc06486e1100e338454b448f812600dc3b9848f13622944555844f150d123e01b8093129e24244a28b5f1eee1ef43dc82eb150229f422d87230e32209c61f88d7091d1ae63b787e90e823ddc3de844d093e19e620b842b02c9027e00f83cb0ede184c077936f09be0fcc1b28c7326b6027c3a084eb0bfe180c3af8b4f0cbd14a69d3894c87e7137c96a437d87e629d400f898d0a1a2ef420b8529065a2cbc1be8a67095219e453545298796010400f92d514d6) (ReplayFast.packedGroup 6 0x40c44be428f851e0a243c2460f87ae2212133c4ad0ac21f5c133446b877615043f381b704d611aa26ac7e71e29088e10f822309a90cd603088c284d30cd413445938b421422297c41505ee2fa2291c0830a463712263c4ef0a5e14cc2c984c721663c121e9c03b162d03ae30a83d301d513ee27d853e8c072d2c997416f82de464a180c03b16361f841808a07246917e616f871880731b0432c8bc3007117760bc86008b1b1a2c9bd81f28b0f003c469457186561a822adc477124e30c2075c0ef01d61d1a2acc15b0c4d0c0601d84c300260c0478945158c0617fc71890c102f108263b1820889f723441fc44f781de0f3c10b866a89bb00ec47f83d71866014c7598cb3187112c634486e68903145497544658ebe477c0bc438b842e1b0480642d78d12424c35542678ac213720e5c67f0e3a1ee44b48967192e246c35a85891d8107160ba8266838301b480e41678d161a3407040a19276028207bc1ff08461fd2035caaf14ba0e84537405d82e6022c2e9805d00d6070419d838b214a10543ac91470c7616340e181670ab209b42b881eb01ed059e0b9840f214a153475b816700e907060e081cb15fa27bc14f9146838313a4345805d02e607140e0863a838b04847a241c1803a02242e99147055616348768549234901760b980890ba601744d781c1228e18ec2c681c505ae18041c585490aaa01d4155819b21d90e2e4d7818d04d90b5e2e984e9031a4a320e0c05d02e6174c0e084e90676063498b90a48383174c02e89af02e611948528761065a3d1435f86950d560b5c384406b82e6071431d85d3090201ac0b981c50c7607042e98b35262e13a40e5833b0716031a240c173038a322c31d85d30bf201ae090808b1e8a161c345806a884b24340ba8648827b3bdc526813d14e510662e9879487fb084484841098fc6119c34c40c58ea6251457783a506e60b7417483f280771d9c02e80c5006212c42ad810907fa109451c803b0831109630b8a931abe2ada1fec0c50212156c3b384251526163c4b4896d1c06318c48483fd0d7a177454f403b818a00ec40588ed172a428c1fe8a9e884b42241b6cc6312d2163a06ec5df0c221854516898101b904263b3855b0b9200c4632803b09620c64389876f09020db40848107084a0bac1f9844f0d06199a212c96912ce20a45db88ab127e1a0c3cd879f0c4a113c21284230ac60b2a240c4b10ab6172401d83190ece00c43ae8f1b011e120445d884d1052259c42c895b09ed12062e487670062120447689671ec6183a240c5c90ece00ec018875d176e22ac3cf8627082e055c670840f12d2113469a8c630901037606e88ed18c62edc48289690f3e4b2c3c140dd8632199c2e4899f09f63bf47e180dd12ce25b45db89091cba4b2c7b58fb681bb041c18c87bd05d6123c1b883f3111a20b422781e121320d3421280dc891f241424746678b923c2445d882908b623b448189671016123a2adc4b10ece0174018855b152e05342868aa50e3a0f8c3dc455b80ba1d9c1fe814c896301742588a5b00ba1d9c3ae87590cce0532258c03b0ece00c42e484b1102e156c40588188ab71d9c01887690eba23b463188ab12d2156c5df48198e3a046240bc0c50ece0f342e4803b00621ee44b48c63102e327c4058a931472010430b80590eba1d6c8ab80ef13ee411a40bc76700621ee44b48c6312ce172401d876f0f9634b4724836d0232025e4558bb7199a1e6c3cf86270c4a1bfc37e81850966162403080968ccf32ec298455b8856338226ac44f07e512c63b380c514c600c43ac8f5514be1ee46af896714ae1e2c35e84d514b103163b3805d007600c43b480c50ea61d5418c8321011e1ccc7aa8a5b0f7225a46318c97193e202c52b8a270c2e392c72b44819b0e183a188c4b11095031602e87e7018a0c442cc40c580ba1f9c24080c500da13368fc8c830d7e1b62240c7e700761d9c018844d08a61a6404740c58ece00ec0188cd50f8225a463184811c1a0312240c7e700ba0c448f88e690d7a320a188c3110697195c7188bad1ed903163f380c5062349c43d640c5902e177c08c8969192e1f9c02e803b0eb20c4459e8e150f5e01c40398b3f0cce0d2c8499301018a0f8a188c1190fce00ec5e1870f01ca1c440ce819903260c441eb83d90f9d0c4689880e50bbe318c701876700ba1da43ae875b0eb2100425389590622261c35f8481271a07042ad86070bc213d426784cd0d52082c06348178fce0f345b18c4517e62f0a333c7590af2199a40ac43b056120465228a2f0fe62a223fbc39505611fce27f8227020a0e8c43f90bb11ea1d4c45a47f19486292c2f28a468fd7089c3dc896918c6325c35b8751027d024e04988c88fbb024c88d433181260cc201bc037012620e21f1c03707c5036e01b809301b5076601b809303b11b7e01b80930dbd1e1604980371815117601b809308b90b8e01b82e2842700dc04982128197024c0654783806e23823bfc093006e239a1eec03701260f721b9c03701260dca242c0370126121216cc09305b11df601b8ce68e7300dc78e4719812623ba213c093084d1c060498037252d056e01b809302b51b9601b809324fd1b860498037222d1ae604991548b8f024c2e346b3806e3dea349c093006e438a2d4c0370b510b7601b82dc8cf3024c829463f8126416231ac09312f5)) (q (ReplayFast.packedGroup 6 0x177c01f895b1c061c7438643bb806211343de806508c206b2172c96d1212347c1f18a56835b259c5db85df007e1664095808f269a095434486bf234504ae03283bb0062177c01d803f00ee06b402c82e50f7a2fac2268a8f134a005c08c8a4b25ae47542a2883119ba011c349821d025607ec41e42e58bbe00fc032896912ce25dc5db858c835b177c01f8599006201941dd833f0d7e0b943a540658bbe180c018806512ce2edc3cd85c3115618942b1879f0586189c0c2896d121225a464b81ad005212b403088c309b6347c71187890ced06b603289691c0620aa032c5c3035a307c2f080c9099e00c43dc8715263a2efc34480e50d4a1aac37486bf12ca0f340324161814e060c0b041ad8062170c46f8e031102256c3cd879f0586189c0c286f10c4a158c29a87bd0f720bac0d687150d92162c2588b0685cb19f434482e5263a35d46dc46338a1e19d2317c0110f19180e01f8076826f2ea43f2803b078204dc2b68bdd0b46286a2fbc5c3172a2edc45591b90bc21e7c269818b059618cc22745f58c364a9a1e3cc7108620f1a270c53b0a6e0a2440a436d80761844735406780ce138403fc66d156d019e2708abf007601fc0338a39078230cc1ac8d61153d01fe01d8f9f14ea138451c81050a6218441b6807e8a6300ec76a8530805b3b5c01644e18bea13843018a390c5e184454f85f711e629d2317c5f52415180e2fa84e10076185c90445f78bea432c4248a628beb1af427045978fca165c2dbc62f055d165e23687e507a507a60f482388a9f11dc77444e189c2481454f8a93218e2ada270ca931472183c5278ab70022181403b4479a03623b2216c68b097a1a9205fceb304a9022e21e8419079a00ec05f87931eb210b449b8479010617d42fb8f451f923a1c32392f10116142223cc3cd26220d9489886a31a4d10f61e687610b0a4c44941843d0d36153a20cc03b065a10ac99c8585262102fe01d80bf1a8a1a5c99c43c3832206ea166c0d101b22052130c03f0ba600ec6e041f7a38e18d201ac471006905161b9877682431c1403e8441088e1eca03ed1f9024207dc8fc861900fa04843b8894516be253c48481451c620acc6be89a5151e28d41e18f6b1fc630244be87310fed051613084310ee225346ea894518b6106430c91e10de2051416684ca8833174c32793f302da3434483841884c304848fc81f7208647e403e812103ee1dc44a2894f16be242413089a5151e28d454087bd181225f47b585ad056638c40714261a3f2098409041f783ee2ad2166cd7d024313848fc8121059901f630c91f902b2165c55e8a950ee225344a288cb18b6372484484cf155634e42e9864f01da2b9403e940708f1165e8fc82618e3a09846b38a9084c347e46be85e511b60b32071cf2b23f21a2438282cd1fa61b1420b8445090e12545d684f11ffe07ec849820b04c2152c0bc86010192038c840838f061a340a270c61923f22af454a8ca315550f0e55a8d67157108fe076823e859b1a2438292170d4a13c42748bad08f2122c7e982c71c610a7632b8e310c9e0a742cb423f87aa08fa11ac68f1da1065e41b83f282a3013c1e1809d002608d4166807509d614cc2ba85fa821f043c0cb409d809e0f0c2db8075013a1384166823326f60542166c27b059a09f22dbc4eb0b6e14ca2ebc0770ee22a9a179c7e500762db470282f317510f1e01d83c117ba11841e3886c8b2b1c8c1fc458d8fa21e7a1c1c6f1070501de01d80770fca1f9c0188aa9154a163454b85950c06320452d85d70a1a3e7c5188cab07c61ee45ca89031089180e03b87e50b1a01642eb45958b2a01dc3f3858d15521f9401885d700b21af413b8217082e48c4406894900d9175e03b87e50299165604780770fce163454b8aa90fca00c452d8daf2036256c4aa88ed12ce380c2cc8cab1f5e30941758be5237a3fb416c458d80ee1f943c5814c839f1a342c6407780763acc52387090bae2a2c30181cf0d1201dc27f862f14da16541138a5b0d62130e91a86e70b36130a358c0550e2a1cd43e684c917ae27542cc462f80763eec23686b0839f1c240e786b514d9180e2eb8a8b0e120abc55181cf14da369c55291631551073e55185d7151600ec7598a470e1216541138a5b1092073c3178aa51ce22aa22cac5d715161c2401d8eb3148e089c30180771e0213fc5189205152e16642ca87cd099e1c545d48b868c072a8c3018aa90bae2a2c8b18aa48c071c2401d8eb30ede180a2ebc7090076175c7dc86bd146221244798a5b14da432c54b4709954a00c401d8eb3148e1dbc4ce874715161c2478a8a3109fe405434988c48e8f175c02c470995162a9c01885991b9a2a92301caa5148e2a9c43384cd011e2a8c18d86b514da0e74301844d07a51ad623683d28cb3044419d44a3865a43221a9c08d0112130a0b7c7e30f621ebc378844906a6119c23682ef15062abc55a87170cfe004455389a90b922094414891f11f605ba1a9c7e308022abc55a87170cfe0044553835314c20f2c1da83c9146e29cc5268d59122a215c40543538fc610040088aa7155e2ad45e187110cb2066454e84a30b860d4c3b583bd23150d4e33f8a7306320dfc1a944498fc62dea1a9c353149a0f5451b4347833a11241b1422f87e60d1c1174087a60613c404346998c4e1a5645588ec8ccf107c15a463b9836) (ReplayFast.packedGroup 6 0x2a5c10b810f14da0e9c518823b0bae251c5ca8bb70f3e1e6c20b86f1252a1ffc355410f813a085c03b81e5154d02f603b809d154e02f453683a709ee28c205ec0bd1516027403b8aa706562a943b8894d1baa021c7168aa2817b027403b8aa7008228c41d3859f14d902761cd8077154e296c1d583a1075a291c518837d14da296c05e86c10c2608fc087804f02a202742ea850a821f075408740bd80ee2a9c5368771128e406c53e8aa50666118403b8aa715161dc44a688cb1b92440c0a684cf15461dac05e8f3717ba38a4009817926f608d492543bb94fa406c4a385d686fb2a5c03b8aa718a201dc553895b0f3e0d142ec43658316109a142c6c10d120a1217fc0770ee62a9a17ec71f01890bc60088077154e1edc1e49303042e021c1b284cf152e16ec63540df87aa037c0a542cf86724eb2162c06500cd0afe37686e91d7616744f941ed8d1a07b2146c94f121200847e0845c84db3004010848e84cf16143554123824609b4146894504cd0a365388011179e29bc0158a73051a324453a428d8fc60a3469f8c670f6a32ba146c67f14dd090e4a388ab176e1e6c44b8664824700ac53981230c26090a091c02b0c3e048c51f868904ce18644a38bb714ea1e6c378887c85171bc484a8dbb01e242f2091c01114da29c4091826c84872bb41214123805629cc3448241131a184c2778a291dc21de44a3894d128a253c5db8bc718b624243578efd1c9225f407f828b0d5607ec5b885010436094c12b83070612048c143428b8de21c143cd8a7484db00445e78267128a316c9e6426780563f32121c011179e4f32015ca7104da00ac1218a691abe29da121c6110a6100ae136824300560144133852b14d1099e1458a75002229b413685df005628fc1218a29008e2f3c27f908911da23c445588cb0c4a40d4396826709fe42244768bb70cfe3664364879a851709b4121802b00a228fc5148a71051a29a414580110c0a29b2146c5770c2213bc223841d0bf50a2e5388a770e3a00ac51f8243145229a402385b305161d4446e428b94d229c46e68a7684db00ac145805904da29a2145c02b14d6019453a87e70db229bc33f8243145200fc53685c310b60aec28e8a52850f137c33d428189d20712015c2810056090c1eb836d14e229a4567813e850300ac1eb836d14e229a45e78d5f002229da015ca6b0486019453a803b07ae2e7c01586c30c35090e01d8243050229c49028a77050e1e1c619837c850f090c30a803b1a390a06121803b1e29090e1ec8a6b00ca29d401d8c1914d2090c3f0826d94ee357c538424380760f6460c8a6914d6019453a93310db229bc03692c8847b24144ad89691c7219c43cd879f09ae159c35c40638ed62e5c0554007975a110c03185471e5d0006003800101b108ee0b3928283cb32d462741ad8c02032416241a78a6e1892010c94f121225145af802082d717340b541a5958e0632053c23b047a0bf417f8ee8812f090c11c4065814e019495381ad0c2e21240088077012e06940d3808f0b861afc09590c7039b29a452193a3151904ae3f2803b055e039434484c315c61f540ea812a835b029c03292a71092177c7f341a78bbe005c1f341a580ca0bcc053c1ad034a046c032801100ee029c41880250399029e00b811b00ca004403b803b014e3e7c4ca40a78b86029c5ca8bb7115622742f084b72096189425680d9866a136a053c5c311da240c05385e31c0603464ad8e39096e503a053c9030cea23b477e81a710ee140406c80d1281e0744211884f014e1a0c21d41ad835a06920e6d089218e036c47641ad80763e7c52b90c7002d069604b8065002201dc2e181a5035a294c4c48e0d020a23b447a8b95115637d42f185e10c4a033425685610c1e28f43f983a3044e1ce41918378835b069404b8065002201dc2e1803b01ae428c46f8c5b11021894313853502ae1f940d684af119a023c5d484671c0a0d4c57180110bbe00ec0e6801100ee170c7068c5d279a13d43178be904da138c32c41a5834a06b63078064834b025c2ef8065034a19fc519862f145a431c15f41a5802201dc2e18a291302289c512822706321c4c45d8757105234fc7078ba111da23ec46f84ff027e3f0c3128fed255218bc2b087390efe28cc411828d050e1e12095c3d9094a128416790d0812f01942ef812b012e0a0430d40978256096c03280970256185c3f281a5199a2a3430785b6834b069420b812b0c2e025c4ca811b06d6019400880770b86177c4ad895512be380c6318977110224242f091191f5e401c31286270cea15840d38157021630c441a8667011d06960958617012e046c1b58065002201dc2e185df0f3e35e44ad89551c06318c4bb88810bc23ebc80386250ac212b40d3810b07b620d204bc097002e35dc68f40978256185c032801100ee170c2ef80171a3e24144818e03192e25dc5db8bd50f36025c16181e50bed029e2e1879f1af2256c4aa895f1c0622044848bd50bc6178431286270b56141c68f80a7095a069426d8739117a211c467839502c214fc38d828b123104ae1788064818321dc5ea89b70ce1019603285df007e01dc2cc83bb0182259c0d68bb711560ccc3cf860d0c4d0306032812b077600c401d931d0f72039434487151eaa12c43cf8daf082e023c4608333184237ac1e08bdd053e030425f8b128963))) (q (q (ReplayFast.packedGroup 6 0x1e6c378804b0b7e1d8c08788bb152e1a0465a8573100e2e6428680c9099e46c41b1404b933a05445548077154e027405e8775128e2edc55280d914fa3f6c7fb807915461e6c37e82b5101e1bc43448a6d128a2d7c7c48aab129e2424577894d178e2e543b28b2f02662a5c65a804b0d561a9c26784e30bd21b14064929480971bc43448a7d06422a9403b8aa703f6424c10b842d148e1b141138253000a14341bc87451c26012a099cb2f00f22a8c3448151155201dc553809d017a1dd44a68bc714da13a407982d70d5615442a581fb06aa0d6c1ab821708de01d43008a470332089c82d825281b301e45518c3502a22aa403b8aa7013a02f43ba894518b629b403c8aa30b7e043c7e180d8821f038c0bc40d98b7e10ac1968151155201dc553809d017a1dd44a78909129a2f1c536899d152e201c064836706c607ec1e583c91462291c06a822704a60014183830902520a1a05ec15115520cfc05e8133155502f60a88aa9036a251c5db832b00f22a8c315846d18521dac08780fb14fa3fdc7ed80d9010e02f206ccaa9036a251462d8947176e2e5403b8aa7133a2a5c692904b1f2e336425580d882a305440b48aaa82a301e4551800d8fc6003203cc07914da0a2c55581511552150492387e302a5054603c8a6d05162aac249821d036a2534596832e80f301dc55381511552078453e8321170a110403b8aa7155647a43f183890f5e111c32e87710e2206740cc8945252a027c577847d00f20e6c2268b21146107860a88aa900ee2a9c21b8c810fc62a945238aab19f20e945d5415180ee2a9c19f899d013a06d44a3894d128a2edc62d830f02a209046408a7d06423fdc12887a305a6218410281e10d0e0a4411581e683c33fdc12882b10efa087a0a8c077154e02740da894515de251c1b58a4702a22a2c00f89eb03ee146c0f041f78eaa335a0f0c1b5128a316c4a38fc30c0e24e40da894d165a267419281f682a3291c0da894518b625345968947013a05440f0820305ce1d4c1908a7d053a0e5a173c077036a251462d8aa7013a0c3c4a38bb7133a1e8c10f8a7d053a34b4518429d88560cb404e8077154e0f2c9b783631a622a5a10fcff704a21212101c077154e027418781b5128e2edc4ce87550b32172c2e6877d0912080c9b78a7d1fee09441584203836a253c602894515de2534465809d06d628c44f58b21008e0b9c81a903307f10786577836b0646087c343881b06f222ec148833882a3291c0da894515de251c04e836b067e07ec0a88203043e07841bc88bb053a0ce64f5859926de29f2101c077154e02741b4899d0672080c3be885c86d31bec1608dba82a30dac03b8aa7062e0c8453e842b21220d9c51889eb02a10ce687f81b4861f1be46c0429d80ee06d455389c7148d094637d841f1b7507e610881f906c22294901401580ee2a9c1288aa9013a1dd44a28c5b129a2cb44a380e30eb616fc55181db003a267430480fb053a296c80d8a7d061e29b400a821d065f2c04552430f8eea251462d8609180238e44a78909128e3f0c696810706321e8c24488511fc10a7607d829d185227ac07783cb24890a7603b8aa704a22aa404e8775128a038c5518d07155509460718aa304a22aac145caa50d9e175a128c20b0be217ac2f7851484171f8c93940e38416186403b8aa7155202743ba8aa90416038c2338a7d08da29b44a28aef128e027403b8aa701c6113480d832114b643ac1bb832f0422291c91389ea841701dc5538aeb01c611343de8aaa82d308fc55240e38d22038c0b48a7d0416296c197821105160944552428b8e0a0a72128c077154e2aa404e828b0eea1aac4a684cf09de232c6e48a8a841701dc553861915520274811416981c61a4400e8077154e0ce477482a71bd63adc39b8c37082e064494f909502d20da427882510d56296c0fd820b03d21fd41878a6c81c7038c53e8ee91bd63adc0c88ebb0031038e55583c3155202ec071829d853a08446cd84f11ffd038e55583c3155202ec14e83df00ee2a9c52d825503da038a1e1c077154e02745d7809d00ee2a9c4ce8bb70ee625145af8ded181211541ca863f15490df66f58eb7037e0d7e0c8801885ff11b43f187c9057b070c03142678b8a113a128d06709e21aac108835f0bb908fe03b8d7d154d08d6199847303cb0f0c20a4169997a122a067c31921f90266152829f0132004c2a380cf02d106d604e82fe82fb118c48941518192301a0a6c0f510d904ce03b8aa7013a1dd4600899d0479043e4b8843503762b8205ec32b013a01dc55380bd146205f496a40bd876a0cac773848100ee2a9c04e8a47021e2a2c023814d03f6001410e849302662aac3ba894d178e3b7416f894516be046c4ce855d177a0c1419f8417057a02f421382b50b0237b41fc41338eea253c60281331779053603b8aa7013a1dd44a38bb7076a0cac69d8360821f01dc553809d0eea251c5db83b50656043c1b0933725d6105c275879d0de2099a087c077154e02743ba8947176e043c69d80e6821f08441af811b076a0cac7738083090208640878469017a492491f80891b8a0e3a087c50504a102f61da832b08d2127443281b5011207a41c7409d813a105c5dd85d6813b027403b8aa7017a291c1d28a6d06560ebc518839b06c61a840648a971a2630342eb40bd80ee02741cd8aa7017a) (ReplayFast.packedGroup 6 0x66432c81c70b42010a0d2c03b034907ce19d8d69070d074e3b0833b097a1efa0dec57d0af50656308850881cb06f40f9840b06760cb43b0803b026e3ba405a82a502f2025c5d4866903ee185408a81d323b606540e380130aa2039437341d38076025c0f98761026e3ba40bc81bd053e02d419d81f70c2a04545d4866908160a940e9860104061b9c2a5855100ea3fac0214203826e3ba40bc803b012e07cc3b081bd016a0cec0fb86150c2247e4033804b0de217248dd813e83a704dc7748179037a0a7c01d80b503e61d8419d83ff03ee18543088ba90cd2025c205804b054a13942f984bd097601d40d081d3002616942d385c91a8e04fa0fbd1f909d217ec4f1857d0ade1b9a0f9c03b026e3ba40e240dd820a037451341e78b9242b430440b5854a0a7c02e9065228e004c2cd90cf084a102c05a41bd826e3ba401d81bd03ce1d841c0833a83cf3a9c0ba8414837b04dc774803b037a079c75380b90829079e0f381bd026e3ba40bc8761065a0cec37784bd0bf618548ed8f830e15079e09b8ecd03e6079c572866083cf469446041bd837a079c0f9c57d0ade1baa0f3c137037a3b348fc8660837b04dc774817900761dec3004137807604dc20381bd038b05e461041bd807604dc2038ea70812329434885d3037a01c4072848a826f00ec09b8ca5054e0714509817c838b04dc4a182a70d221bc4587806708ce10bc0188b0b0e2a36120dac7e1087104de0bc803b031a119c01891f900ce05f401d8ea70d1e154420286ef0dda1c547ec4097812e04dc3ed83c1012e04dc199803b0ba61d940da868d0d1607cc05b93e703ce17cc0e241e7826e0ccc04b803b0ba61d94346868b02ea18043268de4836b118401d9161078a04dc19980970ba61d9481d886f17d102c65f481bb00de06440584137826e06d20f0c691059d06d61e0803b0ada06d401d83c117ba15b42308097066600641a0868b253614ba00cc1ef1d32105494f842f003106d604b8333007604043448341054e0afa04bc03b007e06d40f381e1078215b45ee809726f61a3c072898a812f00ec1e08bdd0ada00fc0da81e703c2026c04b41b5826e06d403380650f1e00c20f3cdc71dfd078e3868a9a83c306d40338065009906d63f383c682ef17ec0a4860082d3023c54141338b0a04ca0b3c0311579054e29d8537102905460fd8ffe8267180418184f10d46366a087c71f1ad5042634891f481c7475c3cd40d987720cac857825f15a500b6346875902ce4dec1dc802c802b00540bc407d8d161caa03cc7b311820a7c7184077863e113a034c2590939012e03c8aa9009601dc5538771128a2d7c0348aa3198e2aac3f1846702122bec702406980d22a9203dc4310fc6119c0848e050fb226fc571406980f22aa40258431047e1124555404b80d201e4554807b0fc6082c0258aa30e0a2dec5d68b3f0af20b5a025c077154e012c52d807d14f9028e3f1870516f62eb459f84ed05ad01f618d867f0b323d1a03dc0791552012c53e8077154e2aac12a807b15161b0415b8dbf154501ee0258077154e29f412a824115561dc44a689451baa2d7c22a8ded18122a9403d871d0b66221c438406994fa01e4554804b0156028c545807d00d22a8a055c7e30696082a034c077154e1dc44a28b5f129a2cb44a3891b0cfe2aac12a855f0e4e33ac3c48f7d08aa37b412085db15be08bc0f184f900d1028e53e8079155201dc553804b0146082c5558d7d1549028e718803908861c444d140798096296c1dd807915490276175828c812b108c37f910880f301dc553804b14b602743b98947172a2edc03c8a97012a267482584b70b322e5445d85e30d061a04166409591261e7a03cc07900ee2a9c04e8773129e2424a068077154e02746c0407980f2090404a8077154e012c52d809d0ee625145778b5f129a2cb46ea8947176e02ac05e84b71cba028a05ec5b11ff1028e071809d133a0b2c38c82df04520b8435b87bb0ea61a045558375089e29b405183330ed63a9a055c74902c61bc454580a58d1221f204ac077154e012c52d809d0ee625345968dd5128e2edc4ce8aa316021c5c18791bf096e39742fc407980ee2a9c0258a5b013a1dcc4a68dd5128e246c5db83df133a291c05e8221044a01e45518717061e1bcc1ae91931cba0b4c0bb4079817a08741ef8a4700f229b407180a50666118404e8077154e3044555876b012a0e6415e80aa817b0f7c523807914da0ccc03b8aa7013a1dcc4a68b2d16022a8c071810f014a30843b58c111555029653684610e2a1c74555876b0fb202563b58333036208e447b8e2f077e156a03cc077154e012c52d809d0ee62514577894d165a251c609899d06324cbc11380f706ea0de455181af01c61a241078e8d21ea1a042a186e50de21bf4165844f014602942748b28809701dc55381511552027405e8775128a0364099936f0096291c53682271462316c5778094809704cc025875d00f2021c5514133954a03641ef8151155201dc553809d017a1dd44a28c5b15de29b44ce8c81148e089c2cc829d028a27ac7e1820f06f5036655280bd14da29f4190815100961d745548077154e02743ba894515de2d7c03c8aa3133a3e2455582f1148e2c7c4e3814508a20bf2025c151155201dc553809d017a1dd44a38bb714da01e4551899d154a036453e83210d12)) (q (ReplayFast.packedGroup 6 0x292202ac3d90bbe170c00a8caf00560bd4013850d00aa023c0458b6f0bc617847f680c909a6025c48086730392052c07d8dcb1f5d025e5778c5b205a3bcc7e182228117009c00a808f11be23a45778c5b205a20241bb8ef3133e3f0c5c681070445016e01590cb0f9d016603280670fce0054047803b017d009e00a808f0076009c02c8a8900ca019c02d808b15ba0952045c02700b22a24032806708820f34547805b006231fc0258bf70e3a1ee44b4896712d625b470188ab1baa24242f08b2b0c4a16ac1e88561243a0fbc3eb405b80b2022c516805b004e2a2403280670fce00ec30d90cb182a295a045c02700b22a24032806718fe0054047805b06d62fdc547860f0256073202dc02700b22a2403280670fce00ec0158f2308da016c6d383510b46022c03184c906a60bfc0ea8e6f1e19022e0138059151201940338f230fce02d202cc0590022012c3db8027002a023c01d8f9f0d7a23cc42485bb0056022c0338097026e05544c48a2714ba327470686870d0a23b45ca88ab1a4a178c0d3811482ab21243db85bb11e600ac00a8caf026e183c86587cf023104de42487b70b7623cc00a8caf0c1e309a045c015011e01945178a5908f234b202cc0270062022c0158059002a023c229803b1f3e2b7403380651d2e21ec301408b8d7a00c400a808f00760f0402d805900ce019454d878f17d61a244b3874b20362962013c03b02aa0f046198155002a023c01d802718fe47e43f384d51e92016c025846b0b92295c18d86b5026d009e00a808f02ee022c9028031004e03ac52b408b82ee05542cb806702aa2a3c0bb8a43132a0f0400a808f00621c7401387b914ae25a44b3896b0656325c4558dd51dce204c82080bd201e120403984f1031a012c2e9843d228e0984693808b151a42741a99013043a07e4291418d802a023c2e4855882ef019c0aa83c1002a023c547860f0a2200c45ce8a5682ab0054047803b005605dc90284d50062019c22987bd12ce406c0c68a5709ee05520c6c03b1f3d05de015818d02ee014429541778056063400a808f0642290c5168105074605dc0258b431df905de00a8177011d063600a808f07ae0db45168a8f132a04140c6804b002231fc018806708a61ef44b489671a6a318c5db8cfd0c1218fc115877c831b00540478efd18c625a43078c25006105de0088db1006104560668738820713fc2e48e0e81cb056c31440dd802a1592021c5c903ce20a4081891d008502de008804a816b00ec3c84097802a1af415b405d98c608f2021c6d3051e1b4200ac043002a045402e80970981010e0218067002a0454018931d12ce2edc05b896d1212347c488878b1519010e02e80970056010c18c8015007631fc3f382bb0f5601b40258031089a20ec3e0896912da380c69a8c63121217248ee87cf19aa3c540608e6880bb01744c3804d23420b1202ec043067e005401d80e50c2a1844029817707ae045401880b50ba6017435f8273135e451c14091471a4e037448b417781ca18541eb87e7234220cc70a413787de00c2072c03b1da9010e00a806d012e00ac01d81150062010c63f873300964c2c3dc84c512d221a45134043822a04dc6a2821700ce005408a8031263a259c5db8043016f019400a80e51531010e08a803100860f349b787c7002a01b404b802b007602dc0bb404380ce019408a8031031a063c02185d30831063e00a806700624c744b6890900ca01b404b802b267605540bb418d8c2201620bbc7eb0fe105260f5844a826f019c032801514b21e2c9854115802a1f9423383d2822323b484440e5999a2a6a06ecf8311b102d600a806700da012c04b80dd0055010e5448147153600540368a9907d61ee4033896b1c2a375488940158086019c032801501ca00c472f80b481cb025c015804300ce019400a804d007e0bcc31785990256204205ac04300ce019400a804d007e1ee44b48c6300ca1edc2cc805923e1010e3828e14802b47e409b804302f23adc2e98deb02ae105c1be80150b7e039403382af0062044405a84d882231bc474e8236816b00c438a8535022a18b2021c03b031a010c09b803b1d4e1a3c20581110dda12f405a8ecd184502d6021803b1d4e102c34781110dda12f42a58535194a02d4196815702ee012c07287150cc206d40188629022b44dc3dc4111826e010c01d8ea7081604447668ae50afa1bc4072871500ce19846c2834e822300ec753832d008613a430085fb031e0522021c03b01ca04dc0f98ea7065a010c36d8411226204442728996822318042fd819b0291010e01d813701ca07cc7538ca5008604540d285ff0c0206540888438834b13940e98074832b184401d80b51d4e03942f986610a96164c32c41158076329409b80e503e602d40218ea7065a476c30a8115032a0a7c15286e300ea139432c92050b421cfa0cac68f08221bb45a784bd0bf502d605a8afc822b10e43a681118f523a0c7184043807604dc07281f30086066c20886e309d200ec09b80e503e63a9c32c89df0b420652021c03b026e03940f98043097a1b8c7668600808700ec09b80e503e63a9c34786ed07fe06943088043186e1cd428481110be60a82021c03b012e04dc07281f30d1e069430a8115194a1bb405a804b1d4e0ffc9f0832d005619a402187b300ce00c430a871501bb03743e540438be6) (ReplayFast.packedGroup 6 0x82c0558a590b861784267822f028229745bd87050d123ffc5d68431167e424a117c317195e10c42f64141816e02ac52c85c321fd001e4a380b708ce348c65780ab14b2170c0a0846708e21f8c5bd8c37000d08b62e4894704861be46cf421389fe084a015c109005508ae3448b72805b1a2c01641a58fc60692114c06f1fa9088e3108660843f188432e401b8c42006a107c6210cb508163108dc682f718840bd404b8c92012a101c645009505d60ba804a83fb193402541f98ca2012a0fbc655009507ce31c804a82db05b4025417382e6012a0f7c637009507ae327804a83cf152402541e58ca6012a0f1c5530095076e2aa804a83b3153402541d3921a012a01bc5d3009500960128036824f049c04540cf8742033a0a2c3a50289018e2368062839b1e9441941c7877e2fea0e1c46d174d06ee01282cc8007000c0ec41b78d820a4a014c0290e7106d63b8808a805b2cbc01641a78d1208b20d2c4410711066e8988400832f1f8c2904195876e1d2a0c8c6c125ed02661538098831f409c059418da7fa05a20bbd375010905be9b4806482ab4cd40b34153905e02d20a5c6430095050649c8a5c827b192c02541398ee213fc4a28c5b0fde40943978731032d01ae55b8d7d0115003e007806a826f003c09e412b801e05ba08cc00f0e81045600782ee8127003c049410d801e0432089c00f11f104460078138820f003c1d94101801e4dda075c00f24dd03760078d2a8187003c39d40bf801e461a05ac00f149902ce00789a88163003c30e40af801e2aba04bc00f14e5023e0078ab4811b003c3f4408b801e2aea042c00f1521019e007861e80cb003c54e405b801e298202cc00f146d011e00786c4807f0bac16c403b928e19946cf40199dfa17240578ffd109a216431340118022488c025401788ee0ccc3b58017073200ec74c827905ee08e400b801880770ccc23b876b002e0e6401d81ef05ee100c5f4403b8ed6005c4fd833308ee10543b580170732004401f805924d600ea01fc76b053100ee3b5833308ee0e4c24a90f080331dac4fd401788ee0ccc008801703ca103200bc011066611dc00b801905f60d4c92140278d1612fc355401997d20aac03781ba802f005c199801108ee006447b839b03b603ec01380318eea251462d80fb00223bf40254027801e004402589a9155e172477e88ed18c622ac6cf86270c4a1bec36588bb1c7202cc0a9401788ee0ccc3b580110076005c02c81ef073200fc47b4017866611dc3b5804707320e4c0188017004e0bdc24a840c804f1dac1998477004e011e23b8333002202c400780fb00762aec23b83330022023411a82f7052e23dc1cd804718da4a6c0dd81931b8a34a40a081fd153d011e3b583330062005c0088477011a08d417b8e2e806311dc19980470062016c22f8be880b700440dd806f032238cc13c4047807611dc199876b002201640f7804707310166206835f0829011e199801108ee006447b803b007f0efc089403b8076070c9449242807711dc199876b073200c492190f3037e46b2018c00f0ed60ccc23b839307360e6410e8abb15621c545e8402b8dd202643734027873227ec11c40178ed625d200ac613098d003e013850d007e09040188059001e1dbc00a81670cc6012c3f285c90fe6327c01588f1092611b42db8b2d043a030c84e40158076003c00b8027007e090427f8059008e016c1e680151abe269434988c50a26133c033858500ca25a43de931d177e1134080832b07261aac108852280cb009c6af806480cf009c02c803f008e13fc0078017010a019c6af89a50d26231428984cf079a0cfc682924502f218048a3805d05b5021600b800f0fce01b622084470f6100c601384ff0076003c0428067109200c401f8059008e00540478d5f134a1a4c4aa88c5206a01b44b48ded05d60e5433c841f0f3d01b6013806589fe003c02c8c6320e24aac16d806d04c200aa02dc01701d6003a02cc059006204646af802680b3009c08c80558022016201fc03f00b6009c02a8a4b1abe00c202ac00f00aa005a02dc0110b92012a02ac6bf09b900fe01d800f079a009c00a808f09fe0154018803f089a114c015832b072603ec3058c6312d200c40078017004e357c98e80871495015601d800f004e004402587e516a2374c525403f97ea009a00bc055002e009c01f80599ba6012a02ac0270a1a00ec007805500ca019c30d880280ab003c013850d0ede01542fa816680ab009c28681471536003c00a803b00aa019c04281b708d60c14168896b1baa0e0c3a74055804e14340a38a9b145e26640078015011e4cec92e89051206240437986ff0dfa37ec5db8b5f15323fdc168868905960cac65d888b1cc22912007c055002201640188027001e357c52f400f802231fc0338031007e0054047901b12ce2efc2e980150b0e003c154838c80b3015463f8067002200c4013850d002a023c98e8e532615015602a805914b20054047831b004e166464f88ed1272406c54c80670fce133202cc76f00b6059c055804b00ce009c6e9805880b700ec02d8add0f6e037202dc0670096009c6af8059804e00540478a5f2036044202ac5df0096009c02a81e30a7a237a02ac0270b66019403380590fce177c02585c3002a00ec30786d900da1ad40158caf05ea0c0458d8581089a016c02a839d0ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec49d8133019206b4681800703e329746858a64835b03ac01c81ed01421a2c4cd8bc3127604cc36084ef015e023c02d81ad11122d7c67c80ab02cd03ae0f880eb023226ac140c0af011e244404541f18d8224ec277838b15821d842c2860103e236da075c0b70b9203ac14e8007051a0a0415482a1002e0aac14590848557408c53f42a9863242145198773020a25145688fa115de11fa150c9c31b0103ae14e8007051a0a0405b80af00b217240758017012e0c64082893911da3bf2075c5c9015e19fc1458e5901d50a76003828d050202dc2e4829d015e016433f839f0246005c0c6903901d50a7600383ad27be28cc51a80170cfe1bcc0c690392441010e18d8771016602bc00c808f00b21c5c2e4863b0cfe010a146c6c1009e0052091c6c1127613bc04b812307f64f7a145c31b02d232c45404281816e022c5588a390b920eb484283190636098653a80171509097e0fd84170c6109460f486aa8307006c05c40e5873e016200cc0e502ce08dc04580ab015e023c37a86f70cfe03940b380b70032040e03285c301663eb45d0871311f634fc081908311be14342f184db03060cd2081c1030109090e271813501bf075c06f423f9c3a1ebc0f2917283f31a2c74440e5815e00640728f5f00c9039607281f88387089c2de410b8d1a334a077c68b09d21a92072c0af00321bc407284310f663d840f540e581ca05a43db8019015e1bc40e1803704f21ecc0478441175a1114243825509e218042fd80ef00b20944970808481df016c0578169023642040778cc722f625a404b8d350215070e05787270cfe03940b4801901661bc43d9808f263a105c37b86f507de09844b3410b88a63a92077c87d00cd03960b480af003207ac71882b3088e016c059867f0e4e023c37a8cf912ce229c455891b01ca22ec366853904c2090c20d85ac80fb07dc145405d81ea0a1a01fc31902d2005c04b40198eaa1d4c05780b300ba046c03e8065003205a408a832906420c6c02d810b01161bec37c803f047e23b448189671dfa03ec61480ef02cd00fe0458065016e059c18d805b077e0c84194811b0eaa1d4c024828d11da240c6f68fc10eaa00fc304410b822a05a418d805b077e0c9c190832900ca046c0598441248e150406c80c9042205942548489106a042c0e981e703ca097a085c7551a26237c62d88811f5e189c0d5810a8033017418b86f10032025c18c805b212210ac1e583fd18ea059403881f90f6602241408286803301f4032805d015e1bc400c80b702ce070c04583bf198e0a363aa875312d2259c7018bb70092178c3cf834300b5070e05b816708621ecc0f2808f01b233e40c9c05b05ca14341f1401980ba0c5c00c89510386055c14e401980fa019402e836b02361d543a980af0166022c00b86f302ce036c476890312ce00647d780ef85d63f048de82d880fb1bc403e80ef0f6607e2077c05d00fa03bc9b7805b0632025c20b8431002e059c0e0811281df0c5c0b4811506360efc02d90bf01de48c492284f10bb901f602e83170de2064c0fe828d26de016c03e8319012d0a360b4811522560c6c02d4193832605a418d828d00b5064e02e936f00b60c6404b819312a207e20c9c05d26de016c18c80970eaa02bc0ab86271156259c0c980ab041f059c67c808e8327055c00b829c80bb064c04b831900b60174107828d888e07e2107c193022a025c18c805b00b21bc48fd808b041e02dc0b380af0df20c6419080b303820a32107c193012e0c6402d811500b21d541078b6d02ae1a64405420f8326025c08a831900b61bc48fd808b00b21d540598167047a318c696405d8326025c18c805b022a1bc410791fb00b90a760b381c1051d0176032808b00b20174032831900b610ac02c8755062e0a741b382871c1a055c34c429d80ca022c02d87550166032407a85e316da380c11e816680bb02dc02e8166841f064c04b81150632016c64080b50de2083c0458b6502ce0a6695780ae841f0c641908059015e02cc3cc820f016e059c0e086f9051b331c406896d0d7224244be405d863202cc02e8e0c8327064c0fcc237011501f623081fd03f246946f28075081a0b1c14d807d02e9064e378819302d20c6c02d8b6502ce0ed422087b30382111c0328bf11655064e02c8317086211844a887b30f5e10340ab81931a421f8c0b381c1051e0a340f284b500d10a3621887b312a2064c0ab831708c210341da83bd00b62594146829b02ea1a2c35586a70527138c023428f8eaa2d743dc428d8eaa38c403a806503ca115c654428b83ca01d2143ca1f19820522044c08902922492140c01b03c909e63d787ad03ca2eb2139c3a900b10986455891b04c2188c07242619156229c1fa86cd0c5106fe08a8ce482f706fc0bd425f82964e0402542518c26300a121c7550c460fda072c6d70c4a0a442e780e4847f22ac11f853b0c4908fe45588bb21060c9c0ad4237815e1bcc04741418d821ab2054c6a50d561b044b2400794be262405b85c90152251c4a2894f1802001c5db88ab18b6242453186251c9238e43cd8ccd0f3e16ac25985630d7214fc467863e81531dc402d4007929e24244a388ab172a016c05b80ab000e29642e185e10a0e178c6b88a57046a29740a086250c4e02a429d8157005225441938a54846b01ec0514007800e1f8c4a38b95016e) (ReplayFast.packedGroup 6 0x25144a78021172a22ac5af8909007a178431282eb181212b427d41618b862e540b0426983ca1eca0b0c8ab0bc60584841412f83ca04ba0cfc7050f5a2dec0cf86890dd21b9c1648b3f00e9063e0c7898884933c3c0fb81e5215e39f211fce1d047e07dc5e142338b864aa20f3c1e70afd08962c48624841305b403a414395ca050a101c16d1285072610b804682df0ccc94f839882131a2438281090f8a05e471886890e0a1ecc20b917309e21804064816e80ef0c7403b40798f7a1ee4226871500f103b6347854b0dcd012e0b6804b0c0217ec0768066837f0c2c55c41bb82ae315a0bdc80b1455012e0258f8f040505de3ad8179041208cc13441718ec61d6c1198c8482df1aac0fd8d0282ab1b1c00c80b30da21384369414b812e06fc0b4413b83c6052a09ad17f011503960ec86ec810f085c3a18086812b00ac570400f801e0e6c09b80e502ee05c404a8167026a02dc045816f011e016c059811b01a2307c1a2879f1af22edc0e488ed0275034646f8b951c06316c48180d0826b05dc072828d026d031e1428038812b039409b8177051a05c4007808b011e016c072811b012a05bc2e082e30bc64aa41a28d790f3e2e940bd4015802a280c0f840158ec21a3c0ba8412801f003c5d68171026e03940638177009e1434047805b023602541cd81910d820054095807502de05540bf81d70f6607dc0ce88b301f63bf41f18c6302f6227a007c13702ee1b040b881bb0fc605540398071026e03940bb804f012a016c18c8015026a05bc3448f5f001d06ee112865702de07942e1857900e205c40bb808f03760924051817102d204dc0638177012a0554785867d1ccd09262188e7c837705c432b816f03ca170c2ae809500b60c64063800f00321c5c33f88291a7e247476081bb108643140aa41bb8a76006436988df0b8605a414882890376178a112c0c70f5907c614f87bf02fa07cc4cb41ed985e17a20bbc17702e202dc0dbc0851ba6023a0d6c6b320ea113a0bbc15502e205da0d1c7251c6e16543dc417b8e4a38dc3dc87230a1d05de0478d5f0109050e0a186e682e302541d080072089053e3b8894d128a2cb45af92fd06de1eea0a1c1d900e9039604a830d01ca016a09dc5c91f5e178c07d81a2818f1bc404a80c7000e0e8407e8095000e0e84045808f0f36257c484813b1a3e021209dc095000e0e841cf8059063202dc09b804f0d8200540b785c30f36257c484895b18c6380c0608c9481fb2f0c222812a818f025409b839b02aa031c047805b073e016407e8085009e1b0400a816f02761c1400783e319f104ee378808b011a1e6c4aa8b5f050242540eb87bd184a11340b4842f094103f6063808f02aa1bc46ca40c78de202541cd830d0742126409d81d7018e05dc07e87051986053a07ec5b314c602343b8888f128e0c145db8e45094d031e04a83a10de2031c3828c8f14c5031e186813b03ae12640aa86f11d2a1114063830501f904ee24c8155212a3594007409594e202540bb8d71012d04ce4a28b5f04d904be0ec814a8247111409a4095812e126404a8d7d02a903f638e90a6818f0e6c09b830d009e1b040488170812b025c18680b7018e29d407e81d7093204dc286898d14a60644091807502de15742e180950b221dc45cc8061128e00044618b951156136c2f180090049031e04b830d01fa04dc3f181d7016e013c0c886c1041606dc5e18075026a042c2ba85330a5a210c3ac875f0ec21a2c0a1813b168205ec06340fd81fa04dc5298123016e032404b917f02dd03f609b839b1d46184c04b830d02de04dc1cd85c101fa1dc44a38945129e2e5462d89090bc63ebc43b8675019203ec71181c9116605da07ec097236605ba075c16d0095037e02784e301be06da065c33f007203ac08780cb0eea25344a2894f1baa2cb45af8c5b180a24249a780fd025e4c7408c412f8de24c749a08a51157228ec3fc91e106ba35cc37a867f102607ac2818efd0d5e0cc207eceb51565032e01c80eb01963ec45594003860e000a065c10f01fa032a087c33f0756054a07ec7270ff1032e3b9894f180a4d3c4a68b2d1baa19fc6848a51157228ec08790410d6e204c3a48f5b0006092406540eb807202cc0578019011e016405a81670e2e072c66391ff0c7a25a41108225049220fc64b88130006032a050c08f0e2e059c02c81cb198e47fc31e896904420894021c249107e325c0978813000500e627781ed0d8203ac01c80a1019204cc43e8ac10d521bc45e181fb1336010c0d680af011e016c33f87170416059c98e896912ce2234631891b0da214d407e834d09ea1d5430341ad808607b40758039014204cc43e8bc3133612a40bf84ef0d821aa40fd86f1158203241468799041607c46818775128e25144a78c1312362d7c602834d269e1d4c18d831d063e113c457842905724c7455987f90da5010e14680eb00721b0427781331582010c1059045031b0eb451d8d7d1469010e14680eb0072028436084ef02662b047c1887d0de224ec057808f00b6016433f8717073e025c105895102ce0634663896912ce300448d86d10a6a010c025413381d600e4050893b051a07b43ac87610d1604cc4cd93e717861eb43d981ad0516016c02c839f012e121c8bd428b87360c342438392835b03ac01c81ed01421a2c4cd8bc30f66105c36084ef0d5a)) (q (ReplayFast.packedGroup 6 0x2e5455c85c30bc2133c35286c11ba62a52019c02114ee299451d8ca7128e25145ca8c1318b60a4c550880b021900be0108a3b0202251462d8ff2804300cc01084410e4200bc923854101b20324108870f01c21dc44a28b5f008a05d413440458e1e358c076402f8066008400f8045005e1dc44a689451baa2d7c02f808902c2017c04487210882011c99f812f19e21bc43d98b79043201f2044c3cb18ea1c3c0f291e080bf0f2c220829507fa0cb48488c75050e31cc0448071030500be02280330042110490f8217252a320427b876116d203243b88bc3029e251c3558b95005d01160198021003e1b1c390804500be014c02381a680bf1dc44a7890904da4cea022c72108823f4c3448705243e085c6408763165e2da47ff936509ce2b349a1821f1d76168c6f4813c804300cc010805f008a35f47d887050d12014c96980f581ea033e382868900a609e4048807d03ee1ea41518313040e4d945a481d301f10246382827900a61a247e98bad0886111424381d902863e149a18ebb15c605c409d4045812200cc02f8045153629c452f8319155a003c3ba8947129a2cb44a28b5f1c6e00844a7890915de033c9ed812100fa08fc3d28fc102a237dc5254151934a08543e985c7037d04865388e37023647845e18fc102fe18ca048c00f1756024412a804517de017c0228021024201f41598cf9001e1dd44a78909128a2bbc0c78a6f14ba2a6418c86710cea43f40d4824509bd0486218805f01220954022800f004200cc3cc91e1178633e40bf81d702da26845378a5d14922a640d083190ee603244a38b6b18260d3480c81ff08523f444038267115d0246022800f0cbe00840198121032201f402786c107aa01140078431047e47845e1877503ae05b44a38945012206846098b5f019233e45378a5d18a607ec13f827b09223a643c04121801e1dd44a28b5f008a33e46b88a8c808b003c0108053057e0084029800f00be00cc02282551482264453387730e3a0dca075c417175a0d24276815080a71c14075807d03ca078a022c68907aa01140c886c100a5039603e8fd2808b005438282790d1242d43ba894d128a232c5af812f0b6601140728fd300fa0854189820712624722022c04504de1db428b404b83d600dc8f0804b178504360f581a31fa62eb427881d901010086019805f1afa2a6c2e18121155a00841df810d07dd00862e18a5f134a003c53887751eee0c644a380210a363dd415741219afa017c54d86c7050903d60c886c1009e042c352824309c64dea02fc05f14be048408780f51d690486019805f034600e40ac405f8242017c75a810f2805017e01981db077e04840e7870500be259437487151acd076e0078eb5057604860d18fb0806700cc6be8121088215041da8219021a076c03e87211fa64bec1f78aac83b735f451a8033024216e452583af248e03249178721153504866be803303b604840ef92d3024704c409141df9afa04840ed8a3514be329c4a28b5f0066009c98e41db9afa28d452f8ca7128a2d7c4a38b95075a428c1148a9a82eb359c8bf919682e7110438286891fa63e141a3856f043d04c64a88333013205b40b98bc323c201f40f981ef052e0a6c00981750a0a07e2091c43112a20ccc04c816d12ca2f0c0238b78804f01d434483bd004e1b0490b821500a701f409140278e0a09e4344805301ca3f4c03e81f703ca0a8c10a936509e6009c07cc6e726863aec2d189d3027903965d68443092e03940ec80f9212609d2090cfb10e0a1a240d1872100be2594374871502a6304202fcfff09de0482019cd7d14e228d41d3829115361dd44a28b5f0066017c52f813100ba076a098c44116be0a542e1832d09f9017e1d38775128a2d7c5568e37129e242457789471236304c5ca8a9b134a0e144c980cf00be4cfc56f405f8582035c851879919523fb47e085e90ea217141ca83f305aa22b4490844f11ae10a40ef8af100be1c0c36a4033852235f45388a35074e1dd44a28aef128e304c5ca8a9b0d8e0a4c52f822b149609b4098803315010a4e06b82bd13250a463908d7d146a297c653894516be29c41d38229a63a03d60d1872114be4b4c83f810880bb110421b805d065a123420780f502da38445e1807d23c103ce03e81a701e608641568293165d07c61488a6a83c71a240f881e304510af60fd802f1ffd0aee38286891df225145af812109de02a46b186e884570af45978441252a085c0d1822b2291048e0918fd283471a24382887d024104be5348f8914f10266230912080eb10c42308951066637ac73d9121054a02640b9816d02ea074c0098ae500ea1a3c37385a3025d058615d8a8080af38dc0d1805702c10b1e29487788493170c27e413188620cb412480eb03ee079403a829f1cf6287c2468130858b29c44058a34840707ac07541dba67e16ba02ec441065a229402e8c72802b0054075c43101d64fcc10181d2802b10c40fb81e515ca01d414f8313040e0052075c4310f664fcc07581db03c61b7419d817d22410afe5388f771501054e91d8152813f0f2c04f42bd8882487a15dca71155a226c525414fa67e2a6c54c8af914d6053c5c442b9a10a2a6215bd2d90da50abe5ca81611fda0c42154d08514dd0a8618c80c11a1d0a760d4867485232914734880521e90a2e29a91e4850b1dc4136c5c3128e) (ReplayFast.packedGroup 6 0xa2c3df40278042001401387e3006600d405788530146011a01ac02100ca009c05b85c300b6003404b8319000a02d41bf808e806710c409540278042019402d800d012e0c640598167011e093c5f540198e022c7a006c001001a00540b38027015e023c00c8cf912d2380c92380c90e4200be2e485e300c900660008027015e0064006801502ce150410c924701920ed41958441000a02d4047807d0f661c3c8ff811d0c7a091c05040278002003400a81670a820864108924701920ed419584411fa61c8403e806502e6170c12489c8801b00340028034801b00040b3800d015e00640e08005011e33e44b3891b01860ccc8ca8098801b000402d8005001a030c00081670d121c14059843108c225441998e7b0f6600ac0ab8e310e2a0a3c032824f0f710036000800500a6030a002c001011e00340b380b70156082c07e801502561724002805f175a10c42ae856f0af205a416b8019015e19fc38b82b70512040a006c001005e01942e0800d015e070401380010cfe025c0a583ef19020c6402d4027800216e402d800d038202bc00c802f00ca19fc3db808f041e2b9c1f1400d80021a24382802f00ca009c04b800d1f5e383464980fb00b20214360810b01be1a92013c7b7005e0004032808f0b72016c0138beb0bca0f8a013c6890e0a03d4013402f8002068c01980af010a0004970808e802b0004220812a801b0004032808f11da318c4b48c2502d2015c00a4001805e000401081a5088247a43f180b70f6e012c10f806f033a06644ac9247013e0e6c2dd800d00a2018c0fa40518002012c010802f0fc647a40d280b7043e066404f80b10f6e16ec028844100de25641cd819d248e2d9418b8b2525261a8c6718777128a316c09f4063855209943e7400d80420034000404b800200843f1806c805f000401081a523d202dc1e4802f043e000401091e90882067494a402f96ca47a40cb81cc804300043f187b7000e02ac1058021021e16ec01a805f005e26945258a71210a05145568715033d00d63f1846d0ed6018c3ec928910a608d4023402f8002001c010810f0eea253c484894518b62bbc4a38c13172a02ac3db85bb041602dc02f803503e208cc851802f055100d600080070042043c3f18b7b10a603ac023402f8b8617846b8803d005d0086000820b0156001c3db80050b76017c0108a711536432c51a825b006a2ab433f8e0f174213d429392d6806b02ac3f18853033e30dc337826b00690086000820b000a017c05587b70b76003c00380b70eea251c4a2894f172a304c5778c5b12120084025405f8fc632bc233822e809719c42d88d710572428c11985e1055200be33a829d03a2214445f83ec8043003c05580070fc62dec03d866f082e32bc73c40059b4e1dac3f1846d0fb22ba43f183bd08da369c3b587d90b46285c61b8eed099206e40cd839322f6128406986ed0ade2eb2000c021157200bc220804b1542017c5288771128e25345ca8dd5165a00149238541019208648bf807d1fa61ecc1188ab30ff22f0c6b984ab22060d740f6904102fe0004014400580422ae402f8a510ee22534596802f088229dc002932f1566014c0798fd2800b008402f8a5114ee0e940258ab90ee2253c484894515de25345968bc7128e22ac5ca8aa1005e170c8bf8b99099e089c9978ab30f2e1a247ff86a503f6011c0028253003e0c2451d873d023e033409483790cf60c8c2d8802480bf00bc22082770ee2253c484805e80971c84017c021005e02049a0809100ea048c098804a812302040178021268229940878773128e22ac0dd8950810300bc0108a65010203643b88945017e04c454380cf032201f42dd80910f4e2aca067c021005e02045328ab901b22a843b88947172a304c4a68dd5165a02fc0988bb3150e26c451d8027075a035c6ad89cb15661fe45a9908503da0b0458082b103ba17f205fc0cf017d03660868033017d02060108a6519462a5436080331542170c3b88c991476013c23d4033834600e2017c021157229dc007803315660394040802f004200cc559800f14ee299455c89b104820f5406c8aa10eea251c4a68b951baa2cb43fc91c716023a3410e80ed152a0644360804f00fa09ec13e81fb060a092c3fa40ed8b66058c79f89c104c6220c38c85fd255103660198021007202fa040c02100662acc5328a77001e2ae406c808101cb0b1c52840d986322a842e18775128e25144a78b951176316c48480c0810300840198ab314ca29dc18c800f157226c401c8a950ee2251c4a68945129e2cb457789090ff224e48e38d731d1a2fe42e881a907b900be0108033156629dc5328ab91476329c4a68b2d1d7200845328a3b194e25345968dd5128e304c5ca803314ee2ae44d88241005e2a841c280d713260b043fc8e8d03da080442e88610bfa4aa4169402f848200bc0108a651476329c4a68b2d1baa251c60980331566003c53b8ab9136207ac01c8a950b661fe48e3811702c6098c79f86f10e32478465f8a868067003c01087050d1200cc9a0877300a647844a38b9501b22a842e185e1099e3ffc04089650ade280c10f817d1d990366010800f14ca00cc528934114ee26c408480458e2a0512019c0330d121c140108a6514ee0c6400781a315421dd44a3894f18262424022805f032203ac072405f804226f2022c775128e))) (q (q (ReplayFast.packedGroup 6 0x5740af867d0d0219fc34184ef035a122405782d70d521b7c37886c10e9202f405a8309059501368d280f9053e02c201fc193011d00d606b879f049a256c3aa8e031951004e0018167011e016c059806d0e3a004c05a80c31abe1ee4042896912ce25ac1f18d35192e2edc6ea80652082204c72e84b7017a13bc15882cb0efa01dc414867d05ba025c019c00300da02443cd84170de202a405840138006059c047871d00b601b46af87b9010a0f8c032828d01961a247ec887c801b0ba412e400784e229aa001c00700c6003402f83ad00ae1dc44a28c5b129a2cb45e38947172a01f401a8051002602dc851805d00663bf47248b710d5e172434480bb011203fc28084ef0152086c35586e903f61c541299041000500ee3b5920f002d00d6003800d0ee2251462d8947172a018c02f8013016e428c02e80330b921a2405d887d0111004e00380571afa0282003c035000e02dc0068013061a00ec0c78775128e25144a78bb71156406c62d89091cba12dc01f879a807700d405b800d00260c345388265146900d60068013061a028407680a1001a004c1868775128a316c5778b5f207e063c5388a3518120c640828e371a5a1c4c0b58378802700340098007006a054c05b8775128e25144a78bb71156406c62d8c0512124b2c72e879b0f3e4d3c20b803b007f1bf41588847007d00ee05b804f037630c201ac013000e02dc0068035075a28d44c08771128e25144a78c011c72367c62d89090dfe031a01ac0350026001c05b800d0eea251c5db901b0f3633343cf86f1082e00ec3b589fb013630c201dc0df05560294067403580261dac23683bd2076001c05b89a50eea251c5db80cd27a6013400b83330389004e0509043001a0634050903f06d6003451a8ca720460272006c00d002601f40318051021e1dcc4a3894515de316c05680750632089c8758379035e00ec05b85c916e200d2056c00d0026018c0878773128a316c1df80d3016e1dac23680ad0065034e00680130077018c087802080270034009811b01b6001c01d80b7026e03d201dc11b01b602dc09b89a514e2292c3b980f7129e36041d889090076034a06dc0a1026e03b409b903f026e26945388a4b0ee60c648758947128a253c07b83b108b611645db8b5f1212302428783f901c60ad2009c00d0026036c07ec46d0ed60efc00b833311ee06c47148239186e3ba206dc00d0026001c087846d0ed602dc1df8775128a036c62d80ad8362126a027ca811e7a292a009c00d0142004c0879042802702843ba811b02650036009800f015a001c00680750ee6251c4a2894f172a316c484804f01fa0a8402640fd816e0a348448052801b02b400380b70026003c08d800d01eb063c3ba8947128a253c5db8c5b1212397496580c7936a3bf2006c0ad016e03d4009800f02361dd40068945009a316c12d80c7099503d60568007009f013c05b40ad8026003c05080ad01e903b67aa8c10815b004c050811b001e04cc3ba401387aa03b43db80b7000e1dac236903b009e005c1998a0b246e38a49bd8c3700261a3c3ef85510dce1bc405685bb0e0e37940ab80bb01b322643cd40ad8d1e05e4056404f809e012c18d87710b923d1c4a38945129e328c5ca8c5b1212014c060828d00b9013e02780cf81b21dc2027c6c1009e0a343b8894708f6033a076c0a1208601ac07683df01420dac04e877081db02841b5811b01fa0a3407640fd8ee2251c80d80ea80d701ac05040f98412379207ac08d182103ce91d827300b503b63b8894720360312072c0e500a503ae53c80e58d3e04e2019c0b700f6172433f803280771ddc33f830f031e00ea06fca7b1456170c59c40db928e304c80d8b8f045a29fa06cc947128a406c62d8482819f033c52c40d389721f72067c05d203629ea066cb951956036a062ca7b04e2012a05fc319038502764a28b5f013a1ef2058c4611add02b62748ed08003000414040ab800204d2051c001044501ae000806a802f000400b407f800201fa050c0010231027e00087fc81330004093409380020cda048c001022502360008358811700040da408980024e52040c0011c3101f600089ac80f7000455840798002023203ac00114e901b6000808a80c70004531405f800228e202ec001153d015e0008ab680a7000454940518002293a025c001150900fe77e86750302315a01ac0c5117500ce0008947128a22ec9a8831904c1009e37e8d80804300043b9894516be163a00ac001063600fa002c0050ee100363ba818f000b036c4a3400180421c840108441000a009c7e9800100a603ca000c021002a0004047816700ca001405a800d012e02cc2e18033022a05a42298f0b184a1a0c340896912ce25b44b782270e3a34d46318c971156242480b8cfd0d76306c31380ad0356089404982ed0506503a019c00100ca003404b8021002a059c01385c308820cb427e82ad11be240443581fb000a02d42f18675019231cc1cd83cb044e01640948256804f0004010801502ce001405a800d012e02bc0138169011e32e47c84027800202bc0328021086e00cc0478167004e055c01a808900b900d6841913719f1009e196844117be0a1c24688a48043009c0558027004200140b3804b0e0a1a2408685c9006a030a025c02102ce001405a800d0532025a01ac20308621ecc03c8e3112ce) (ReplayFast.packedGroup 6 0x2023cf59000101066408000807f22940004035876a0002017c32b000100b61b18000804b0cb400040218856000200fc219000100661e4800080270f2c000400d8002001c196842b079631d41fe843306c601c4070800d016e2db4233801b09460754034400d80020f2c003832d085610cc1b080a100f24a44924877117ce127a003caed0002003400c8013000e013477040138002003400c8025003e00846b880128033000400380b7001a0e6c0128019005a017c02785c3042e1dc45cc8947099e2edc0248e410f3500b60008019004a001c05b8041005a012c03a80530642000402e85c300ae085c055808b0192251c4a6939f0fa637543788707013e33c2016c0010082001c00c800d0736085c11d80b70ee2251c5db802d099e4382016c771128a316c84489b315110066000802509ee003c01c800d00be160c3b8894d003237541d38eca804b00040038c2901f634cc05b402194860e94534401394e20e94525400780d6001c05080130ee2251c5ca8c170dc20312009c69d1535001e3b8800d000e004c02d803500c1004e01d807f0002001c01d8771128a2d7c4a38bb700f202840238bbf005a15c400a8c49126d001e0508b310002001c03c80a1001a0e6c01783e1002a48c403380250ee23e2c68c808d267e0084009402580023b5c0bb858509e206f4012402f80020cac00380a1001a0e6c1f0859f0d82085c0ca84172462463c4a484ed0b6a00bc22686f12302259c5db879d0131001e00080a10236010403184f70ee201bc4a2800716be1ef4229803e80df020404c40638002010408d80a106d60f8420b87711776039202fc075074e017a030c051075e017a02dca51075e28ea027ca6b074e28ba01fc00d01d629e461d83711c7500d6600813300220ebc4c24021928e2e540108b6f006900864cc8aa1004229ea01acc0100220282010c6e11535001e0038a768033251c5db8ccd14dd0036010800d0032017c3bc894518b602dc027880b00e900c65e9800080331dcc4a380210032008405b800d176e22ac3cd879f05861dd44a2894f18b6301401a934f058a1bf42e48e4918ae199431284b30d06056a00cc03100010036000801900ae012c08d8021016e00fc02e808b015625344a2894f1baa2bbc62d89090b56013c03a801f0642014c14e80930cf600340c3850e809f0004026c0b723fa30a201fc001003201f401084f7007601440238053009a1de410980748077083400040198076046c01080b7007e011c3b98947128a253c5ca8bb715de2424027879b00b6018c01386ff00c23fdc2d58d7114d226545218321056a0062031c9a5000a2a6a030c991150229ec825800880b700043cd86f107963d64195876b0a3230a2027c001007e1dcc4a38bb70076011c1e580011eb21e6c3cf86f1082e03bc0b2404d80020f2c7ac817906561dac0168764807f000401f8020807700040268773128e2edc1e78021042e13dc11d879b0de21aac267803b0ed611b461492eb2076139c9bd403b804202dc3b98947172a00ec0008021016e1dcc4a38217176e1e6c378804f129e24244a28aef129a37543cf8417083e487c94a8317019248bc4cc8a9b14d6051c14e800d0b51013e5348a890642170c3e9404d8082000201fc01f006300c4614403b905629ea01ac17b14cd00ce21087a080430084011c023014100be000821702810096000893703921aaa011c775129e300460281330046004200ec00109e200dc0fe86010b0a17ec62384d10a4a079c041401580020ed4195806f087e4e3c1f08958802701cc344909503b23e12008c0030479003e00083c9042e19ac0789095010d0026001879f06ca307a001c33f0003000c008808f00b602cc0368001016e374c00780650012237c5ca80d118b6240c804400f8006000403680b70b920054344808f1ba60214008800f0736016c009805901e602d443e804f0de205a46cf903d11da0492009c1b10d121dac236828d038e03f439a924b0fda166c00e833d01d2486c1c840018006023c0b3871d0002019401f87b88003000c04781670e3a0044007805b00da357c3dc808512ce13bc80d816908c2004c6c285c900021bc45be86890151004e001806d00b6059c3dc8967203605a45db8011001e004c07980cb016a1a24026870710f9004e2778011001e184c23a80328023000c00980b7011e016c059806d0022019401d8dd30012237c0688881219600d462b8097082e49d2004c0650b8601b40598d25005e4aa47f680091b3e250447689030ac203042568ca1063a00a2004c6fd0dfe018446184db001240ac34a8024802b016c00a806c8077004c05b8003002201942e1806d00b605a406e901b2452256c47689031c060302008c013016e000c036805b0b92004400ac237015e005442a40118006023c00980b70022374c04284ef08ce016c344804f016a018c02c8077012e1dac01d81b102f2153c1538deb186e10bc0b7909504a101de4058d43017d018e0018013011e02dc0368dd3010a1a24027846700b603f404b80a70632018c0bc8deb04be0782031c6130d1213bc42089df01464254039856f116e1aaa027c0b700da0a3449d887d00b200ec37880971b3e2f12008c013016e000c036808f00b602cc0b480dd0636406c74d895b12aa23b449681fb110200442e4908918ae306c29a8829010a)) (q (ReplayFast.packedGroup 5 0x443cd88b91b3e03644ad868311da240c7fe8e03007a00a46924011800a002401180070e26019437f86fd00221a0c0ad8c5711f622ac42c8e0318c6240c4af8863281d00560028023000e00242e4803b00b234b41d1810511da23d463186411b3e37d448286ff0dfa20044be80030f3d004637885c31aae20a438a88fb0aad003e0058023000a1a240088055010900060118005001602dc017803500d21a24007804d0362374c11c8085008e081402984ef0001003e0028007006a00bc007805d0112013c03280c9082e133c2e185e70f3d002e0118005001602146af8166801b00140038237008200e408a800c8023001400c805a8017008c00380050012059c38e80111b0a1ee437882370de61bfc37e896912ce25b43448c63192e22ac4848031016a2034820801500ca00ec02c85c916e2204c62b897d0c4a3ff400540158046002438e85c32106061400183e502b60fa43408cd48023001400380090046059c38e8015012e007403287b9002220346c2896d1c06318c88c86ff12123834a07401d8046001400a809702ce1c7401d80590f7204144b48d3518c618243aa81c3016a003c01c401580460014003800900f2059c38e80150102007403280910022105c701933d00ed0076002802309da059c38e803b00de00dc00e81fd00b202d437887070c023934057931d01920c1c0e591ff12d20884123804280470014047400d91720192004c0050165001e0368005800a015c024807d000e008c0308041007e024c028877700ea2534596932f00f61a2405d804500550016024803f0ee6253c6028947176e2e5401180b7000a009c0038093001a0f7c647934f0dfe2ef402580090312062c5178a6b1d2e04b2024c00d000e0104011846700fe096402480171dc201840ab80b70ee6251c4558c568093119c0308021004a1a246f580870092022c61b87c303662ed2024c689004a00846f58087212a26e402f4023804601aa01fc00d000e01040498ee08047008c003839b001a0084020803f1dc2118443680b100c6026c9598148800b001454d401f80e6007c0244093800e0084006814d00ed00160068773129e30149a78947176e2e5400383df0b861e7c0028d81105603542b4804a80c7001c0468021001a018c01a846110da07a404d838e811b118c152807e80031194000408b812a0002044c3e10001021e17c800081070ff400040818902000203fc4a3000101de073800080df167c000406989260002033cc750001018e3fd800080c32db4000405f8e52000202eced70001016e08380008007000c2134053a6ba0002027c51f0001013658180008097000c35c4049a28a) (q (ReplayFast.packedGroup 3 0x119c739807f07e2243a006c0050046021438b867f016e045443a4009800e0014057867f046e02dc00680b50b92008c00280970e2e19fc1bf8d59022a243c233807f12364652001c023000e001400580b70b92000405787170cfe08dc00b806902d20874088890f176e246c49c803306520c9c0aa4001800a002c05b8001001e06dc0028023000e002405b8097016a089c00a850d002201641d181051016190447888f518c61e7c8258bc71bea38e490a8801000500460028689016a02dc08d801300220094010806108ce02340418067003e00b405c831500e212740ea801a8023001400380650b92025c0b481150e26) (ReplayFast.packedGroup 0 0xe008c002800b000208dc057867f0e2e000c0048085001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462270 : (runProg 6 (evenMask 217) (s2462270,get4 s2462270 0) p2462270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h96 h107 h112 h114 h115 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z868 u50 50),Z3987,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1460,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z303 71),Z3543,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,(R Z4086 u120 120),Z1004,Z1004⟩,Z1586,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,(R u71 Z1156 71),(R u51 (R u43 Z1760 43) 51),(R Z2776 u50 50)⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1355,Z1958,Z3087⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R u51 Z902 51),Z4013,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1491,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3582,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,(R u96 Z1636 96),(R u114 Z2583 114)⟩,⟨⟨Z530,Z3810,Z530,Z530⟩,(R u57 Z1229 57),Z1840,(R u51 Z2813 51)⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1379,(R u71 Z2003 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3436,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4034,Z951,Z951⟩,(R u96 Z1520 96),Z2320⟩,⟨⟨(R u65 Z409 65),Z3635,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u6 Z1074 6),(R u65 Z1676 65),(R u114 Z2689 114)⟩,⟨⟨Z563,Z3841,Z563,Z563⟩,Z1272,(R Z1877 u5 5),Z2862⟩,⟨⟨(R u71 Z729 71),Z3945,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1408 96),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4060,Z981,Z981⟩,(R u96 Z1561 96),(R Z2379 u112 112)⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,(R u7 Z1118 7),Z1721,Z2739⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u6 Z1912 6),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z802 1),(R Z3971 u120 120),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1429,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3993,Z873,Z873⟩,Z1468,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z4102,Z1013,Z1013⟩,(R u96 Z1618 96),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u43 Z493 43),Z3762,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1176,(R (R Z1797 u107 107) u115 115),(R u114 Z2786 114)⟩,⟨⟨(R u6 Z647 6),Z3907,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u7 Z1971 7),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3410,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z911 51),Z4017,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1505 u32 32),(R (R (R Z2300 u46 46) u47 47) u61 61)⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z538,Z3825,Z538,Z538⟩,(R u57 Z1235 57),Z1846,(R u51 Z2818 51)⟩,⟨⟨(R u7 Z694 7),Z3933,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u48 Z2016 48),Z3200⟩⟩,⟨⟨⟨Z162,Z3443,Z162,Z162⟩,⟨Z957,Z4043,Z957,Z957⟩,Z1526,(R Z2327 u125 125)⟩,⟨⟨Z421,Z3654,Z421,Z421⟩,(R u70 Z1091 70),(R u65 Z1684 65),Z2703⟩,⟨⟨Z571,Z3860,Z571,Z571⟩,(R Z1291 u58 58),Z1883,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,Z3949,Z739,Z739⟩,(R u96 Z1412 96),(R u57 (R u43 Z2076 43) 57),Z3245⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z989,Z4065,Z989,Z989⟩,(R u96 Z1565 96),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z457,Z3715,Z457,Z457⟩,(R u7 Z1129 7),(R u114 Z1727 114),(R Z2748 u125 125)⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R Z1321 u122 122),(R u6 Z1924 6),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1434,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z880 114),Z4005,(R u114 Z880 114),(R u114 Z880 114)⟩,(R Z1478 u125 125),Z2263⟩,⟨⟨Z315,Z3569,Z315,Z315⟩,⟨Z1022,Z4110,Z1022,Z1022⟩,(R u96 Z1622 96),(R u121 Z2532 121)⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,(R u96 Z1194 96),(R (R Z1820 u44 44) u52 52),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1370,(R u71 Z1988 71),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3420,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4023,Z925,Z925⟩,(R u96 Z1511 96),Z2304⟩,⟨⟨(R u1 Z383 1),Z3602,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),(R u51 Z2610 51)⟩,⟨⟨(R Z552 u44 44),Z3829,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1252 121),Z1850,(R u51 Z2824 51)⟩,⟨⟨(R Z709 u47 47),Z3937,(R Z709 u47 47),(R Z709 u47 47)⟩,(R Z1398 u32 32),(R u48 Z2025 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3470,Z188,Z188⟩,⟨Z972,Z4047,Z972,Z972⟩,Z1546,Z2362⟩,⟨⟨Z431,Z3663,Z431,Z431⟩,(R u70 Z1099 70),Z1694,(R Z2721 u61 61)⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,(R Z1295 u58 58),Z1890,(R u57 Z2926 57)⟩,⟨⟨(R Z760 u32 32),Z3955,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1416,(R u57 Z2083 57),Z3255⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,(R Z4073 u120 120),Z995,Z995⟩,(R u96 Z1570 96),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z466,Z3721,Z466,Z466⟩,(R u71 Z1142 71),(R u114 Z1736 114),Z2753⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,Z1328,(R u70 Z1941 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z3979,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1450 u61 61),Z2150,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z889 114),Z4009,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1486,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4118,Z1034,Z1034⟩,(R u96 Z1629 96),(R u114 Z2573 114)⟩,⟨⟨(R Z526 u107 107),Z3801,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1220 57),Z1828,Z2808⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1374,(R u71 Z1997 71),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z947 u115 115),Z4030,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1516,Z2311⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),(R Z4164 u120 120),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z557,Z3835,Z557,Z557⟩,(R u121 Z1260 121),Z1866,(R (R Z2853 u115 115) u120 120)⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R (R Z2061 u112 112) u120 120),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3483,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u52 52),Z4052,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1552,Z2374⟩,⟨⟨Z440,Z3680,Z440,Z440⟩,Z1105,Z1715,Z2729⟩,⟨⟨Z586,Z3875,Z586,Z586⟩,Z1301,(R Z1901 u69 69),(R u121 Z2936 121)⟩,⟨⟨(R Z787 u112 112),Z3961,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1420 96),(R u121 Z2107 121),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4078,Z1000,Z1000⟩,Z1575,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z473,Z3735,Z473,Z473⟩,(R u71 Z1150 71),(R u51 Z1749 51),Z2761⟩,⟨⟨(R Z628 u69 69),Z3899,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),(R u70 Z1949 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z840,Z3983,Z840,Z840⟩,Z1455,Z2161,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z870 u50 50),Z3988,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1462,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1006,Z4087,Z1006,Z1006⟩,(R u96 Z1614 96),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u43 Z481 43),Z3759,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1158,(R u51 (R u43 Z1763 43) 51),(R Z2779 u50 50)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1359,(R u7 Z1962 7),Z3088⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4014,Z903,Z903⟩,Z1499,Z2294⟩,⟨⟨Z368,Z3585,Z368,Z368⟩,⟨Z1043,Z4135,Z1043,Z1043⟩,(R u96 Z1637 96),(R u114 Z2586 114)⟩,⟨⟨Z532,Z3816,Z532,Z532⟩,(R u57 Z1231 57),Z1841,Z2814⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1383,(R u71 Z2004 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4036,Z952,Z952⟩,(R u96 Z1522 96),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3641,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1077 6),(R u65 Z1679 65),Z2693⟩,⟨⟨Z566,Z3854,Z566,Z566⟩,Z1275,Z1879,Z2869⟩,⟨⟨(R u71 Z730 71),Z3946,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u57 Z2070 57),Z3242⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z4061,Z984,Z984⟩,(R u96 Z1562 96),(R Z2381 u112 112)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,(R u7 Z1122 7),(R u114 Z1722 114),Z2742⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u6 Z1915 6),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z804 1),(R Z3972 u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1430,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z875 114),Z3994,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1471,(R (R (R u43 Z2194 43) u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1015,Z4104,Z1015,Z1015⟩,(R u96 Z1619 96),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z495,Z3763,Z495,Z495⟩,(R Z1184 u32 32),(R (R Z1798 u107 107) u115 115),Z2787⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1366,(R u7 Z1974 7),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3412,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z913 51),Z4018,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1508 96),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z539,Z3826,Z539,Z539⟩,(R u121 Z1246 121),Z1847,(R u51 Z2819 51)⟩,⟨⟨(R u7 Z697 7),Z3934,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R u48 Z2019 48),Z3204⟩⟩,⟨⟨⟨Z163,Z3446,Z163,Z163⟩,⟨Z962,(R Z4044 u120 120),Z962,Z962⟩,Z1532,(R Z2328 u125 125)⟩,⟨⟨Z424,Z3656,Z424,Z424⟩,(R u70 Z1093 70),(R u65 Z1685 65),Z2706⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R Z1292 u58 58),Z1884,(R Z2882 u52 52)⟩,⟨⟨(R u48 Z743 48),Z3950,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1413 96),(R u57 (R u43 Z2078 43) 57),Z3246⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3508,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z4066,Z990,Z990⟩,(R u96 Z1566 96),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,(R u7 Z1130 7),Z1730,(R Z2750 u125 125)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,Z1322,(R u70 Z1935 70),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1436,Z2144,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4006,Z882,Z882⟩,(R Z1479 u125 125),Z2264⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4111,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1623 96),(R u114 Z2568 114)⟩,⟨⟨(R Z522 u107 107),Z3789,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u96 Z1200 96),(R (R Z1823 u44 44) u52 52),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1371,(R u71 Z1991 71),(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z88,Z3422,Z88,Z88⟩,⟨Z926,Z4027,Z926,Z926⟩,Z1512,Z2306⟩,⟨⟨(R u1 Z385 1),Z3608,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,(R u1 Z1653 1),(R u51 Z2613 51)⟩,⟨⟨(R Z553 u44 44),Z3830,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1255 121),Z1851,Z2830⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1400 u32 32),(R u48 Z2028 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,⟨(R Z973 u52 52),Z4048,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1547,Z2363⟩,⟨⟨Z433,Z3665,Z433,Z433⟩,(R u70 Z1100 70),Z1695,(R Z2722 u61 61)⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,Z1296,Z1892,(R u57 Z2927 57)⟩,⟨⟨(R u96 Z768 96),Z3956,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1417,(R u121 Z2096 121),Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3514,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4074,Z996,Z996⟩,Z1571,(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48)⟩,⟨⟨Z468,Z3722,Z468,Z468⟩,(R u71 Z1144 71),Z1741,Z2755⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1339,(R u70 Z1944 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3980,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1451 u61 61),Z2154,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z4010,Z892,Z892⟩,Z1487,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,(R Z4119 u120 120),Z1035,Z1035⟩,(R u96 Z1633 96),(R u114 Z2577 114)⟩,⟨⟨Z527,Z3803,Z527,Z527⟩,(R u57 Z1223 57),Z1833,Z2810⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u71 Z1999 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u115 115),Z4031,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1517,Z2313⟩,⟨⟨(R u65 Z402 65),Z3620,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z560,Z3837,Z560,Z560⟩,(R u121 Z1261 121),Z1869,(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R (R Z2062 u112 112) u120 120),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3486,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u52 52),Z4054,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1553,(R Z2376 u112 112)⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,Z1110,(R Z1716 u50 50),Z2730⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,Z1303,(R Z1902 u69 69),(R u121 Z2937 121)⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,Z1421,(R u121 Z2109 121),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4079,Z1001,Z1001⟩,Z1576,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,(R u71 Z1152 71),(R u43 Z1751 43),Z2762⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1347 u59 59),(R u70 Z1950 70),Z3083⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,Z1456,(R Z2164 u122 122),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z871 u50 50),Z3991,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1465,(R u43 Z2185 43)⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1009,Z4088,Z1009,Z1009⟩,(R u96 Z1616 96),(R u57 Z2505 57)⟩,⟨⟨(R u43 Z484 43),Z3760,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1163,Z1773,(R u114 Z2784 114)⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1360,(R u7 Z1965 7),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z905 51),Z4015,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1500,(R (R (R Z2297 u46 46) u47 47) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,(R Z4136 u120 120),Z1045,Z1045⟩,(R u96 Z1638 96),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z533,Z3817,Z533,Z533⟩,(R u57 Z1232 57),Z1842,Z2815⟩,⟨⟨(R u7 Z688 7),(R Z3931 u120 120),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1384,Z2005,Z3198⟩⟩,⟨⟨⟨Z141,Z3439,Z141,Z141⟩,⟨Z953,Z4037,Z953,Z953⟩,(R u96 Z1523 96),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3652,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1086 70),(R u65 Z1681 65),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,Z1281,Z1880,Z2875⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u57 Z2072 57),Z3243⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4062,Z986,Z986⟩,(R u96 Z1563 96),Z2422⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,(R u7 Z1124 7),Z1724,Z2745⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R Z1319 u122 122),(R u6 Z1918 6),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1431,(R (R Z2141 u44 44) u58 58),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3997,Z876,Z876⟩,(R Z1476 u125 125),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1017,Z4108,Z1017,Z1017⟩,(R u96 Z1620 96),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R Z1187 u32 32),Z1799,Z2788⟩,⟨⟨(R u70 Z661 70),Z3909,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1367,(R u7 Z1977 7),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z916 51),Z4020,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1509 96),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),(R Z4158 u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3827,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1249 121),Z1848,Z2820⟩,⟨⟨(R u7 Z700 7),Z3935,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R u48 Z2022 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3463,Z164,Z164⟩,⟨Z965,Z4045,Z965,Z965⟩,Z1534,Z2360⟩,⟨⟨Z425,Z3658,Z425,Z425⟩,(R u70 Z1095 70),Z1687,Z2710⟩,⟨⟨Z575,Z3862,Z575,Z575⟩,(R Z1293 u58 58),Z1886,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3951,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1414 96),(R u57 (R u43 Z2080 43) 57),Z3247⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3509,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4068,Z992,Z992⟩,(R u96 Z1567 96),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,Z1132,(R u114 Z1731 114),(R Z2751 u125 125)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1325,(R u70 Z1938 70),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1440,Z2145,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z884 114),(R Z4007 u120 120),(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1480 u125 125),Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4112,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1626 96),(R u114 Z2570 114)⟩,⟨⟨(R Z524 u107 107),Z3791,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1212 u120 120),(R (R Z1824 u44 44) u52 52),Z2806⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1372,(R u71 Z1993 71),Z3103⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,(R Z4028 u120 120),Z929,Z929⟩,Z1513,Z2307⟩,⟨⟨Z391,Z3610,Z391,Z391⟩,⟨(R u6 Z1060 6),(R Z4162 u120 120),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z554,Z3831,Z554,Z554⟩,(R u121 Z1257 121),Z1852,Z2846⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1402 96),Z2034,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z190,Z3475,Z190,Z190⟩,⟨(R Z974 u52 52),Z4049,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1549,Z2365⟩,⟨⟨Z434,Z3666,Z434,Z434⟩,(R u70 Z1102 70),Z1698,(R Z2725 u61 61)⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,Z1297,Z1895,(R u57 Z2928 57)⟩,⟨⟨(R u96 Z771 96),Z3957,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1418 96),(R u121 Z2098 121),Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4075,Z998,Z998⟩,Z1572,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z469,Z3724,Z469,Z469⟩,(R u71 Z1146 71),Z1746,Z2756⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,(R Z1344 u59 59),(R u70 Z1946 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3981,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1453 u61 61),Z2156,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4011,Z898,Z898⟩,Z1488,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,(R u96 Z1634 96),(R u114 Z2579 114)⟩,⟨⟨Z528,Z3805,Z528,Z528⟩,(R u57 Z1225 57),Z1837,(R u51 Z2811 51)⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,(R u71 Z2000 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3433,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u115 115),Z4032,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1518 96),Z2315⟩,⟨⟨(R u65 Z405 65),Z3632,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u114 Z2687 114)⟩,⟨⟨Z561,Z3839,Z561,Z561⟩,Z1263,(R Z1874 u5 5),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1406 96),(R (R Z2063 u112 112) u120 120),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4058,Z978,Z978⟩,(R Z1555 u32 32),(R Z2377 u112 112)⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,(R u7 Z1113 7),(R Z1718 u50 50),Z2736⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1309,Z1905,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1425,(R Z2112 u107 107),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4081,Z1002,Z1002⟩,Z1578,Z2488⟩,⟨⟨Z477,Z3739,Z477,Z477⟩,(R u71 Z1153 71),(R u51 Z1752 51),Z2767⟩,⟨⟨(R Z631 u69 69),Z3901,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1348 u59 59),(R u70 Z1951 70),Z3084⟩,⟨⟨Z847,Z3985,Z847,Z847⟩,Z1457,(R Z2166 u122 122),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3992,Z872,Z872⟩,Z1466,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1011,Z4089,Z1011,Z1011⟩,(R u96 Z1617 96),(R u57 Z2506 57)⟩,⟨⟨(R u43 Z490 43),Z3761,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1170,(R (R Z1796 u107 107) u115 115),(R u114 Z2785 114)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1362,(R u7 Z1968 7),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z907 51),Z4016,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1502 u32 32),(R (R (R Z2299 u46 46) u47 47) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,(R u96 Z1639 96),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,(R u57 Z1234 57),Z1845,(R u51 Z2817 51)⟩,⟨⟨(R u7 Z691 7),(R Z3932 u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,Z2011,Z3199⟩⟩,⟨⟨⟨Z161,Z3441,Z161,Z161⟩,⟨Z956,Z4039,Z956,Z956⟩,Z1525,(R Z2326 u125 125)⟩,⟨⟨Z417,Z3653,Z417,Z417⟩,(R u70 Z1089 70),(R u65 Z1682 65),Z2700⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,Z1290,Z1881,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,Z1411,(R u57 Z2074 57),Z3244⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z4063,Z987,Z987⟩,(R u96 Z1564 96),Z2424⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,(R u7 Z1127 7),(R u114 Z1725 114),(R Z2747 u125 125)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R Z1320 u122 122),(R u6 Z1921 6),(R u121 Z3026 121)⟩,⟨⟨Z814,Z3974,Z814,Z814⟩,Z1433,(R (R Z2142 u46 46) u58 58),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z878 114),Z3998,(R u114 Z878 114),(R u114 Z878 114)⟩,(R Z1477 u125 125),(R (R (R u43 Z2196 43) u47 47) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,(R Z4109 u120 120),Z1019,Z1019⟩,(R u96 Z1621 96),(R u121 Z2531 121)⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,(R u96 Z1191 96),Z1800,(R u114 Z2796 114)⟩,⟨⟨(R u70 Z664 70),Z3910,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1369,(R Z1979 u47 47),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4021,Z919,Z919⟩,(R u96 Z1510 96),Z2303⟩,⟨⟨(R u1 Z382 1),Z3601,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z4159,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1649 1),(R u51 Z2606 51)⟩,⟨⟨(R Z551 u44 44),Z3828,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1251 121),Z1849,(R u51 Z2823 51)⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2023,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨Z968,Z4046,Z968,Z968⟩,Z1545,Z2361⟩,⟨⟨Z428,Z3661,Z428,Z428⟩,(R u70 Z1097 70),Z1693,Z2712⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,(R Z1294 u58 58),Z1889,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3952,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1415,(R u57 Z2081 57),Z3254⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3510,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4072,Z993,Z993⟩,(R u96 Z1569 96),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,(R u71 Z1139 71),(R u114 Z1733 114),(R Z2752 u125 125)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1327,(R u70 Z1940 70),Z3052⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1445,Z2148,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z886 114),(R Z4008 u120 120),(R u114 Z886 114),(R u114 Z886 114)⟩,Z1481,Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,(R u96 Z1628 96),(R u114 Z2571 114)⟩,⟨⟨(R Z525 u107 107),Z3792,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1216,(R (R Z1825 u44 44) u52 52),(R u51 Z2807 51)⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1373,(R u71 Z1994 71),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4029,Z935,Z935⟩,Z1514,Z2309⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),(R Z4163 u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3833,Z556,Z556⟩,(R u121 Z1258 121),Z1860,Z2847⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2038,Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3477,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z4051,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1550,Z2372⟩,⟨⟨Z437,Z3670,Z437,Z437⟩,(R u70 Z1103 70),Z1704,(R Z2726 u61 61)⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,Z1300,(R Z1900 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z777 96),Z3958,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1419 96),(R u121 Z2100 121),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4076,Z999,Z999⟩,Z1573,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,(R u71 Z1148 71),(R u43 Z1748 43),Z2757⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),(R u70 Z1947 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z837 65),Z3982,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1454 u61 61),Z2158,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4012,Z900,Z900⟩,Z1490,(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,(R u96 Z1635 96),(R u114 Z2580 114)⟩,⟨⟨Z529,Z3806,Z529,Z529⟩,(R u57 Z1226 57),Z1839,(R u51 Z2812 51)⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,(R u71 Z2002 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u115 115),Z4033,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1519 96),Z2317⟩,⟨⟨(R u65 Z408 65),Z3633,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4167,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),(R u114 Z2688 114)⟩,⟨⟨Z562,Z3840,Z562,Z562⟩,Z1269,(R Z1875 u5 5),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1407 96),Z2064,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,(R Z4059 u120 120),Z980,Z980⟩,(R Z1558 u32 32),(R Z2378 u112 112)⟩,⟨⟨Z448,Z3707,Z448,Z448⟩,(R u7 Z1116 7),Z1720,Z2738⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1312,(R u6 Z1909 6),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,Z2117,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3525,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,Z1579,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u43 Z478 43),Z3756,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1155 71),(R u51 (R u43 Z1754 43) 51),Z2768⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,Z1349,Z1952,Z3086⟩,⟨⟨Z856,Z3986,Z856,Z856⟩,Z1459,(R Z2167 u122 122),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462270 ok2462270)
