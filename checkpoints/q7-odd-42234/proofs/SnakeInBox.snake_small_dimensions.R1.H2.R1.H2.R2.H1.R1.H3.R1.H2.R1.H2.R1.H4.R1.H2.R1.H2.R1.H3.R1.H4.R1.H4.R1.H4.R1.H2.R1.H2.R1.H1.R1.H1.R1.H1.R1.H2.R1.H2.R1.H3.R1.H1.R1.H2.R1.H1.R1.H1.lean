import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 140200551866543) (lf 55531981545509)) (node (node (lf 3422724115) (lf 1187975) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 125907840344261) (lf 62129722712165)) (node (node (lf 119309428007063) (lf 119858981978166) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091735) (lf 14832738507) (lf 140203773485263)) (node (lf 237593) (lf 855787295844155546) (lf 990910679573102740) (lf 140204310388959))) (node (node (node (lf 188423) (lf 3211583) (lf 188423) (lf 188423)) (lf 128654538801323) (lf 141300197744825) (lf 1062977070778040516)) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 647239) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 14966972615) (lf 141303419347177)) (node (lf 6778298403) (lf 68723839311901) (lf 122610379350227) (lf 141304157569216))) (node (node (node (lf 630813) (lf 3211601) (lf 630813) (lf 630813)) (lf 11611234469) (lf 5033746499) (lf 132506789159081)) (node (node (lf 117108525703317) (lf 14630920282) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 972888033719779464) (lf 139104396091565)) (node (node (lf 1286173) (lf 128657088397396) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 5704933395) (lf 2023603)) (node (lf 30239724199971) (lf 1564735) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 1216014783430770694) (lf 1106053) (lf 1216014783430770694) (lf 1216014783430770694)) (lf 4228243499) (lf 46734412128323) (lf 495454789460115498)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 4093943829) (lf 129206375243971) (lf 7584210991)) (node (node (lf 253975) (lf 138554572243056) (lf 253975) (lf 253975)) (lf 279256166205636650) (lf 46734747664404) (lf 140754468831452)) (node (lf 101716168335525) (lf 69823216672799) (lf 827491) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (lf 58827026571307) (lf 7084410014100092207262) (lf 55531914428452)) (node (node (lf 5570224147) (lf 12214919222) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 8412634141899923931268) (lf 68726792478821)) (node (node (lf 828746454143238280) (lf 138550679928886) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015642742935) (lf 15906611405) (lf 1080995317913600174)) (node (lf 2617548835) (lf 4362575931) (lf 5503500310) (lf 1153061708850118878))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 141300197695665) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 113263053914246) (lf 139104396091627)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 4362543159) (lf 647245) (lf 1153054011731837160)) (node (lf 6778363941) (lf 106115557187757) (lf 121510733439131) (lf 3219847))) (node (node (node (lf 1417361) (lf 3195245) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 13356277955) (lf 131957033337000)) (node (node (lf 30238247673875) (lf 16912621692) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 1044953874296242312) (lf 9298240007368016167084)) (node (node (lf 237589) (lf 125358956118106) (lf 237589) (lf 237589)) (lf 105565532897448) (lf 6107586627) (lf 135255098540210)) (node (lf 88858040197222780681601030) (lf 69823350956091) (lf 139103053717709) (lf 3162383))) (node (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 4058562945784431853606) (lf 55530505183301) (lf 130307900334251)) (node (node (lf 819742003801809030) (lf 109962437656616) (lf 819742003801809030) (lf 819742003801809030)) (lf 32989107224596) (lf 129207314800843) (lf 7449960527)) (node (lf 4228112407) (lf 105016045559987) (lf 121510330785989) (lf 139104060407996)) (node (lf 128105521160359) (lf 106115691405495) (lf 876643) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 1581121) (lf 128108474425541)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681343016) (lf 1630279) (lf 68726792478765)) (node (node (lf 972878684850667656) (lf 116560715481146) (lf 972878684850667656) (lf 972878684850667656)) (lf 9076653869361651925158) (lf 647239) (lf 7584211053)) (node (lf 2886000675) (lf 4094124061) (lf 14564360344) (lf 1148553160883421374))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 1153027620231151792) (lf 7382777926)) (node (node (lf 1946361877) (lf 17046757502) (lf 1946361877) (lf 1946361877)) (lf 8855301943827497287824) (lf 128106595147973) (lf 130307900350669)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 532537) (lf 630857) (lf 1153054011731804336)) (node (lf 125355601207428) (lf 139100906021021) (lf 122610245001371) (lf 3293443))) (node (node (node (lf 1679493) (lf 3211631) (lf 1679493) (lf 1679493)) (lf 15906349229) (lf 13624729795) (lf 59930565173323)) (node (node (lf 3691192343) (lf 102264782405656) (lf 3691192343) (lf 3691192343)) (lf 3825623077) (lf 58829979607107) (lf 9298240007367613317292)) (node (node (lf 12684861595) (lf 139652607492186) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 14295916691) (lf 1024108)) (node (lf 100067236438150) (lf 69823350956079) (lf 1135028616360984732) (lf 3293455))) (node (node (node (lf 1695903) (lf 14228168788) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 11953940561512800755778) (lf 131407411765419)) (node (node (lf 13745439023113) (lf 128654135607336) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 1679437) (lf 8523735119)) (node (lf 12819095703) (lf 103916399648923) (lf 121510599237781) (lf 1040446)) (node (lf 128105521160357) (lf 106115691372719) (lf 7181459491) (lf 3277089)))) (node (node (node (node (lf 1351813) (lf 3178813) (lf 1351813) (lf 1351813)) (lf 129204361732267) (lf 106115691421881) (lf 130307766132933)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 5302198343) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 9076653868811560468630) (lf 7449731143) (lf 132507192107241)) (node (lf 2751766563) (lf 4362575917) (lf 50033282596890) (lf 141304224686273))) (node (node (node (lf 6198790635083801870468) (lf 3260747) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 4765294659) (lf 7382548518)) (node (node (lf 10182981046451145187346) (lf 12483436602) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 483379) (lf 119310502109321) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 1728595) (lf 679987)) (node (lf 2751782947) (lf 1135012671898730668) (lf 999920078253801626) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 8338874188302428700867) (lf 495455339820105770)) (node (node (lf 3691241495) (lf 125354526933016) (lf 3691241495) (lf 3691241495)) (lf 3422855189) (lf 113813212455107) (lf 62129856929871)) (node (node (lf 14832607389) (lf 139653278580836) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 1744981) (lf 141304224653533)) (node (lf 252227970163589156) (lf 69823216705591) (lf 122610177917086) (lf 3227925))) (node (node (node (lf 1450129) (lf 16107217008) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 117111747289283) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 102266795671606) (lf 101715094462613) (lf 101715094462613)) (lf 279253966913847318) (lf 630853) (lf 132507192090831)) (node (lf 253981) (lf 105015911211163) (lf 8117540287063797563540) (lf 141304358953151)) (node (lf 6789194545579406164104) (lf 140200686117023) (lf 128658163130562) (lf 3227941))))) (node (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 140200551866527) (lf 59930162274341)) (node (node (lf 5570207763) (lf 10201653272) (lf 5570207763) (lf 5570207763)) (lf 35737416622125) (lf 125908377215173) (lf 68727060930667)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841255) (lf 15906480331) (lf 140203773485231)) (node (lf 532509) (lf 846779546229620890) (lf 5570617367) (lf 140204310388927))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (lf 128655344107691) (lf 141300197744817) (lf 1062977070778040484)) (node (node (lf 7748434236364146507923) (lf 15704342535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 113812943986883) (lf 110016824881924623630434348)) (node (node (lf 10404369013426501156891) (lf 119859653066816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 466999) (lf 16040714439) (lf 132507057856689)) (node (lf 3020234789) (lf 8389107757) (lf 122610379350219) (lf 3162371))) (node (node (node (lf 630829) (lf 3342673) (lf 630829) (lf 630829)) (lf 12684992683) (lf 5570617411) (lf 131957033566408)) (node (node (lf 702645114753925252) (lf 15302008932) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691405331) (lf 1044945627757707400) (lf 139104127590605)) (node (node (lf 237595) (lf 131955623329876) (lf 237595) (lf 237595)) (lf 106115288719513) (lf 745555) (lf 1859795)) (node (lf 3154436131) (lf 35738356244535) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 55530505150531) (lf 131407546245323)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (lf 32989107339300) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 516127) (lf 139654083887216) (lf 516127) (lf 516127)) (lf 279256166205636634) (lf 5704810516) (lf 140754468831420)) (node (lf 92919941079177) (lf 96111964126363120197550110) (lf 7181475939) (lf 3277079)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 9371810785588751483038) (lf 486444291670442020)) (node (node (lf 3422773267) (lf 12482723847) (lf 3422773267) (lf 3422773267)) (lf 62125695672361) (lf 8412670170696942895236) (lf 59930565189709)) (node (node (lf 972861642219094152) (lf 139650191573046) (lf 972861642219094152) (lf 972861642219094152)) (lf 135802505322663) (lf 1062970472097464516) (lf 1144046262788145326)) (node (lf 2885984291) (lf 35738222026797) (lf 573462) (lf 1153061708850118846))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 869299194305118384) (lf 7449894983)) (node (node (lf 1946329107) (lf 16912449543) (lf 1946329107) (lf 1946329107)) (lf 7084346957107568115856) (lf 1646665) (lf 132507057873101)) (node (node (lf 102814874558611) (lf 138551351017536) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 7583948877) (lf 9445818464107210014896)) (node (lf 10773348923201055662114) (lf 106115557187741) (lf 121510733373595) (lf 3227907))) (node (node (node (lf 1679505) (lf 3244397) (lf 1679505) (lf 1679505)) (lf 15906250925) (lf 13624713411) (lf 1080992018976014504)) (node (node (lf 1677910035) (lf 17046839422) (lf 1677910035) (lf 1677910035)) (lf 12282388627) (lf 1663051) (lf 8855504637150434525356)) (node (node (lf 499741) (lf 128657491050586) (lf 499741) (lf 499741)) (lf 105565532897432) (lf 6107586579) (lf 17114783927)) (node (lf 100617059377319) (lf 35738356211759) (lf 139103053717661) (lf 3211535))) (node (node (node (lf 1433735) (lf 12483338298) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 55531042054213) (lf 130307900137643)) (node (node (lf 819742003734659206) (lf 116559507521576) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499191) (lf 129207314768067) (lf 7449960495)) (node (lf 10671579287) (lf 105016045559979) (lf 121510330785941) (lf 2089087)) (node (lf 128104447402121) (lf 106115691405487) (lf 811075) (lf 3277083)))) (node (node (node (node (lf 106662426886276) (lf 3211569) (lf 106662426886276) (lf 106662426886276)) (lf 10994736874783114616866) (lf 4362592317) (lf 128108474425509)) (node (node (lf 10403094675) (lf 13422362631) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126824) (lf 4899528771) (lf 68727060930661)) (node (node (lf 972878684850651272) (lf 119859250413626) (lf 972878684850651272) (lf 972878684850651272)) (lf 9076653869361651925142) (lf 909391) (lf 62129856946225)) (node (lf 3422871587) (lf 8389107771) (lf 14564262040) (lf 141304359002353))) (node (node (node (lf 1188989885655097350) (lf 3162443) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 4094042157) (lf 1153027620231119024) (lf 7382777894)) (node (node (lf 46731190542357) (lf 10201735192) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 128107668906183) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 125357748158536) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 925773) (lf 1153054011597586608)) (node (lf 125355869642884) (lf 139101174472877) (lf 120410684874907) (lf 3326211))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 15235342531) (lf 59930565173291)) (node (node (lf 30238650327059) (lf 105563317338136) (lf 30238650327059) (lf 30238650327059)) (lf 3825623061) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 14832345243) (lf 128658162139236) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 14698569923) (lf 8389492796)) (node (lf 1384489) (lf 69823350956063) (lf 140202699612367) (lf 3326223))) (node (node (node (lf 1695919) (lf 14630821978) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 112713432342723) (lf 129207851638955)) (node (node (lf 1677910025) (lf 131952670539816) (lf 1677910025) (lf 1677910025)) (lf 279253966913945638) (lf 630859) (lf 8523735087)) (node (lf 14966579351) (lf 103916399583387) (lf 119311307415701) (lf 8523726910)) (node (lf 128105521225897) (lf 106115691372703) (lf 15772459235) (lf 3326241)))) (node (node (node (node (lf 1613957) (lf 3244349) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 106115691421873) (lf 130307766132901)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 598087) (lf 68727060930605)) (node (node (lf 50031738740763) (lf 138550948364346) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 13893198023) (lf 132507192107185)) (node (lf 55528088969251) (lf 4362575901) (lf 6107578394) (lf 141304291885296))) (node (node (node (lf 7379382255801213173892) (lf 3293515) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315365933) (lf 5033730115) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 12886089792) (lf 86321931657363) (lf 86321931657363)) (lf 417827) (lf 128106595131529) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 696403) (lf 6577340466)) (node (lf 30239724216359) (lf 1135012671898730652) (lf 990912328639266970) (lf 3227913))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 4228259887) (lf 1613893) (lf 4058770143806306730026)) (node (node (lf 84022336846697872777953286) (lf 128653061865496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094107685) (lf 120410416455883) (lf 62129856929839)) (node (node (lf 990895282651873428) (lf 131957099724906) (lf 990895282651873428) (lf 990895282651873428)) (lf 33539064487963) (lf 46734814781461) (lf 141304224653501)) (node (lf 252224121671548936) (lf 69823216705583) (lf 139652943790238) (lf 3277077))) (node (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 125907840311491) (lf 1062978719843958954)) (node (node (lf 119307280507029) (lf 105565330604086) (lf 119307280507029) (lf 119307280507029)) (lf 279253416822489110) (lf 893005) (lf 132507192090799)) (node (lf 253977) (lf 102816351084699) (lf 990910679573217428) (lf 141304358887647)) (node (lf 8560118009301034123428) (lf 105015911309487) (lf 1876069) (lf 3309861))))) (node (node (node (node (node (lf 548899) (lf 3326247) (lf 548899) (lf 548899)) (lf 1400875) (lf 140200551833775) (lf 59380406698052)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 125908377247941) (lf 62129722712141)) (node (node (lf 119307280490633) (lf 128655075131446) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841239) (lf 14832738501) (lf 1144046262788374734)) (node (lf 532505) (lf 855786745484361882) (lf 671814) (lf 140204310257855))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (lf 128655344124075) (lf 141300197728441) (lf 1044961022799544484)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 109964519030918) (lf 110016824868412175078228012)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 16040845519) (lf 141303419347121)) (node (lf 55528357437477) (lf 8389107741) (lf 122610379350171) (lf 3187075))) (node (node (node (lf 147339658756124) (lf 3318163) (lf 147339658756124) (lf 147339658756124)) (lf 15906218155) (lf 6644359235) (lf 131957033566376)) (node (node (lf 954848892909928580) (lf 15704662122) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959840803) (lf 8560262138234951729288) (lf 139104127590573)) (node (node (lf 1946378261) (lf 138552693194836) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 680003) (lf 1859763)) (node (lf 3691307043) (lf 35738356244527) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 55531042021443) (lf 131407546245291)) (node (node (lf 711652314142883974) (lf 102265856147496) (lf 711652314142883974) (lf 711652314142883974)) (lf 32989107339284) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 270248416591036442) (lf 121510599237843) (lf 140754468700348)) (node (lf 128104447402149) (lf 96114251527134608856825886) (lf 6778806339) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 9371810785588483047582) (lf 59380406452260)) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 8412670172895966150788) (lf 59930565189677)) (node (node (lf 972878684850667668) (lf 105565599039546) (lf 972878684850667668) (lf 972878684850667668)) (lf 135802505322647) (lf 1695823) (lf 1144045712696787118)) (node (lf 3422855203) (lf 68723839311931) (lf 119311307448473) (lf 1153061708849987774))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (lf 4094009387) (lf 9445602264933595545776) (lf 6644359207)) (node (node (lf 46731190509587) (lf 16912539772) (lf 46731190509587) (lf 46731190509587)) (lf 8855234388183685070992) (lf 4899528773) (lf 132507057873069)) (node (node (lf 120407060603027) (lf 139650862661696) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 647241) (lf 1085498367919587504)) (node (lf 125905692598437) (lf 139101174472891) (lf 122610245066955) (lf 3252619))) (node (node (node (lf 1286277) (lf 3309933) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 14161584323) (lf 1925227)) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 58829040083011) (lf 9298240007368015970476)) (node (node (lf 4093878293) (lf 131956025983066) (lf 4093878293) (lf 4093878293)) (lf 101717040758936) (lf 14698586323) (lf 17047675062)) (node (lf 95668787273862) (lf 35738356211743) (lf 995415378645057692) (lf 3244303))) (node (node (node (lf 1695879) (lf 12885991488) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 55531042086981) (lf 131407411962059)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 981897982156300482) (lf 69826438324303)) (node (lf 12819095707) (lf 105016045559963) (lf 117112149942421) (lf 1040494)) (node (lf 101716705222821) (lf 106115691405471) (lf 811043) (lf 3178785)))) (node (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 4362592305) (lf 130307497681093)) (node (node (lf 12013707411) (lf 13422878792) (lf 12013707411) (lf 12013707411)) (lf 11216124835161333678124) (lf 4899528771) (lf 62129722662989)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 5302214727) (lf 7584210993)) (node (lf 3615787041520735256611) (lf 68723570860077) (lf 1794139) (lf 141304359002305))) (node (node (node (lf 1188989886728839174) (lf 3195211) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 7315267629) (lf 1153027620096901296) (lf 60479716769830)) (node (node (lf 5704458261) (lf 11275477032) (lf 5704458261) (lf 5704458261)) (lf 1466419) (lf 128106595147913) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 128656283091016) (lf 120409073901723) (lf 120409073901723)) (lf 466985) (lf 925769) (lf 811091)) (node (lf 1368103) (lf 139101174472861) (lf 999920078253867210) (lf 3350935))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 14161633475) (lf 61030076801099)) (node (node (lf 2080563219) (lf 116558433779736) (lf 2080563219) (lf 2080563219)) (lf 4094058533) (lf 12175328513094859710530) (lf 7584211051)) (node (node (lf 12684861589) (lf 131956697071716) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 14698569875) (lf 1024060)) (node (lf 26940786663461) (lf 34638576148527) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 927837191354318982) (lf 15301910628) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 117111478853827) (lf 1071986469458690250)) (node (node (lf 252215324504653832) (lf 138549740404776) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945622) (lf 5167996997) (lf 110621361578709332567638062)) (node (lf 14966841503) (lf 105015911276715) (lf 121510330671253) (lf 141304358953199)) (node (lf 128104984289417) (lf 140200686117047) (lf 15369789635) (lf 3178789)))) (node (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 141300197744829) (lf 128108474179749)) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 5302181955) (lf 68726792429645)) (node (node (lf 50031738707987) (lf 139650460008506) (lf 50031738707987) (lf 50031738707987)) (lf 4362543159) (lf 14966972619) (lf 141303419363561)) (node (lf 3020202019) (lf 8389140541) (lf 6107512858) (lf 141304291885248))) (node (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3984766962290204688420) (lf 5570601027) (lf 132506789388457)) (node (node (lf 117108257235091) (lf 13422960712) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 128107668906121) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 119860995244116) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543129) (lf 6107603027) (lf 2023651)) (node (lf 3154452519) (lf 1135011022429847708) (lf 999919527894007962) (lf 3178765))) (node (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 7449485359) (lf 46734143692867) (lf 495455339819909162)) (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 4094107669) (lf 129206509478091) (lf 8523751535)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 5704925252) (lf 141304224522429)) (node (lf 252227970163589128) (lf 69823216705567) (lf 139652943691934) (lf 3162391))) (node (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 125908377182403) (lf 1071985919098699946)) (node (node (lf 101715094462601) (lf 109963377180726) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091763) (lf 7315497029) (lf 140203907735759)) (node (lf 532511) (lf 855787295844221098) (lf 972894631594852500) (lf 141304358887615)) (node (lf 8560081976655523119240) (lf 105015911309471) (lf 59930162520133) (lf 3162407))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3162411) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 25841543503907) (lf 140200551833759) (lf 59380406698020)) (node (node (lf 3422740499) (lf 11275395112) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 7822338331541218279556) (lf 62129722712109)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 15906480325) (lf 1144046262788374702)) (node (lf 1297071879068287000) (lf 1548349) (lf 671766) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 141300197728433) (lf 1062975421309026468)) (node (node (lf 1677893651) (lf 16107044871) (lf 1677893651) (lf 1677893651)) (lf 132504104607917) (lf 113263121064070) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 128655746220096) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1071978770998051014) (lf 141303419314353)) (node (lf 6778331173) (lf 95509714830349899919622172) (lf 121510733439179) (lf 3195139))) (node (node (node (lf 1286289) (lf 3178861) (lf 1286289) (lf 1286289)) (lf 11879686309) (lf 3615931174303144902723) (lf 128108407095464)) (node (node (lf 1237015) (lf 16107315312) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 1044953874296258696) (lf 9298240007368016167116)) (node (node (lf 4093878299) (lf 139652204838996) (lf 4093878299) (lf 4093878299)) (lf 106115288604825) (lf 679955) (lf 1728691)) (node (lf 3691372583) (lf 35738356244511) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1695889) (lf 11275378728) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 46734412161093) (lf 130307900334283)) (node (node (lf 819738705199775878) (lf 105564391079976) (lf 819738705199775878) (lf 819738705199775878)) (lf 30789681315860) (lf 129206509461699) (lf 8523735147)) (node (lf 4228112411) (lf 279255615845777434) (lf 119311307530389) (lf 1153060608667254972)) (node (lf 101716705222823) (lf 96114251522628260181950494) (lf 6778806307) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 9371806279240076607646) (lf 130307766132963)) (node (node (lf 3025491222364862709779) (lf 12885426183) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446953) (lf 8412670172896167501956) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 109963645616186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 647243) (lf 1974385)) (node (lf 6644080675) (lf 4094124077) (lf 14564360392) (lf 1153061708313116862))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 1153027620231151800) (lf 7449665575)) (node (node (lf 5704425491) (lf 17046683655) (lf 5704425491) (lf 5704425491)) (lf 8855301943827497320592) (lf 40136872591368) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (lf 4362543145) (lf 925775) (lf 1153054011731837104)) (node (lf 94569275629700) (lf 139100906021037) (lf 122610245066907) (lf 3260675))) (node (node (node (lf 1417349) (lf 3342701) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 15235326147) (lf 61030211084363)) (node (node (lf 2080579607) (lf 100065759117336) (lf 2080579607) (lf 2080579607)) (lf 102266796662930) (lf 58829979623499) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 138553095848026) (lf 10537361557) (lf 10537361557)) (lf 105565532782744) (lf 14295916739) (lf 2072701)) (node (lf 100066833784966) (lf 69823350956087) (lf 1135028616763637916) (lf 3260687))) (node (node (node (lf 1433759) (lf 13422862408) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 11953868503918762827842) (lf 131407411962027)) (node (node (lf 1677910037) (lf 125355600674856) (lf 1677910037) (lf 1677910037)) (lf 30239992635415) (lf 1053955576194228418) (lf 69826438324271)) (node (lf 14966579355) (lf 103916399648939) (lf 121510599237829) (lf 8523726910)) (node (lf 128104984289445) (lf 140200686117051) (lf 7181459523) (lf 3211553)))) (node (node (node (node (lf 1220741) (lf 3326257) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 292768064666533936) (lf 125909316706469)) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (lf 97318524526761) (lf 5302198343) (lf 62129722662957)) (node (node (lf 32437539397651) (lf 128655343566906) (lf 32437539397651) (lf 32437539397651)) (lf 9076653869361651826838) (lf 7449731147) (lf 62129789829168)) (node (lf 1351717) (lf 68723570860061) (lf 6107578442) (lf 141304358904001))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 1597507) (lf 6577242150)) (node (node (lf 5704491029) (lf 12215001142) (lf 5704491029) (lf 5704491029)) (lf 450611) (lf 128107668906181) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 131954818023496) (lf 120409073868947) (lf 120409073868947)) (lf 466969) (lf 1513271052682756168) (lf 811059)) (node (lf 30239321546787) (lf 864795044787617948) (lf 999920078253867162) (lf 3178761))) (node (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 15235375299) (lf 495455339820105802)) (node (node (lf 3691175955) (lf 119856968712216) (lf 3691175955) (lf 3691175955)) (lf 4094058517) (lf 12175328519692063703115) (lf 69826572574827)) (node (node (lf 14832345237) (lf 138553766936676) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 981901281160872082) (lf 8389492796)) (node (lf 26940786663433) (lf 34638576148511) (lf 139652943790286) (lf 3195157))) (node (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 125907571876035) (lf 1071986469458690218)) (node (node (lf 84122774184073) (lf 139649252048936) (lf 84122774184073) (lf 84122774184073)) (lf 252231819058266134) (lf 7315497035) (lf 140203907735787)) (node (lf 999903581552459926) (lf 105015911276699) (lf 990910679573217476) (lf 141304358953183)) (node (lf 128105521160329) (lf 140200686117039) (lf 15772442819) (lf 3195173)))) (node (node (node (node (lf 73735) (lf 3309885) (lf 73735) (lf 73735)) (lf 102266259734699) (lf 106115691389105) (lf 130307497435301)) (node (node (lf 12013756563) (lf 15301640199) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 581699) (lf 68726792429613)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 16040714443) (lf 132507192074417)) (node (lf 55528357404707) (lf 68723839311917) (lf 50033282596890) (lf 141304291786944))) (node (node (node (lf 368669) (lf 3178833) (lf 368669) (lf 368669)) (lf 11879686315) (lf 6644342851) (lf 128108474212521)) (node (node (lf 117108525670547) (lf 14228267092) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 1044953874296258756) (lf 139104396091597)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 5704933443) (lf 2023635)) (node (lf 3691323431) (lf 1135012671898615964) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 647215) (lf 1089543) (lf 647215) (lf 647215)) (lf 3154468903) (lf 55530236715075) (lf 486447590205374506)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 3825508373) (lf 120410282221763) (lf 7584211023)) (node (node (lf 253979) (lf 139653681234026) (lf 253979) (lf 253979)) (lf 2287666513556575436826) (lf 5704925204) (lf 139104127525053)) (node (lf 252227970163572744) (lf 69823216672815) (lf 1859683) (lf 3211543))) (node (node (node (lf 1812111379) (lf 1187847) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 117111747322053) (lf 1941613)) (node (node (lf 119307280507017) (lf 116560447045686) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957927) (lf 13758980293) (lf 140203907735727)) (node (lf 4362313753) (lf 855787295844221082) (lf 990909030104334484) (lf 141304358756543)) (node (lf 8560118005452542083208) (lf 140200551866551) (lf 59930162520101) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3c38b4b2f88d61572596c6d30e592cae29d855c96531b4c3184b278dae1db2592c49109852c8e2f186810c0d2c8621983ef07ea22e44b788b695b3231431a8ad9163f029458688be95b32c6c46485e30ae2181c33f8681118e2c2c56c4b1d870e1da258dc5e316331a2430347bd808a134c41987bc962f0afc5584b158c6a2314589c5e30c0d2c4627785bc961f1e4c3b14b0d8a76157a585c7930ec12c263738630960f0f041ec8431160b0eb445c4b038dce18ca31ac635034e22d2580c1d5082d2bfe234860495fb117c24984ae95f715144c84af981a22baa57bc547058e1cea57ac45b0afd2bce33f876895e31a243a94aef837e18da576c53f0a822622575c3c305e92ba62f1868b08da1812573c18511752b962f189c695c7001c3ff87a790ba1e9a570c183133326640304adf86460bda4c2c045130a1ff256ec0d115b70adc17b47a981a20bda31ac8c50bc618d446386810daa065c30286330e2e062411881d310fe01e403b86330c621c5c0da843909f212b428881f906362b6c3d487a70f7e20ac003804508de02b42a0855e95b7096443f87cb0ffe204c03081c905220f3406c8ad3856e0bd231ac8c50c6a2b4c56cc8cb15af1b9c3b64ad58cc2196427b84d295a71e4c3cb88c911762b463448978959f01e403b81f9040606d43208ac7117918d646280790c6a19fc39787330da619045674a9780f20cc41918a9711752b3e45e85e313012b2e05882e4942302d45084635832e23142f1807900ee181431a831b03f206d431988c50da61b9c4658acb159b0c8c45b4acb8e961e2c1fa8ac5866222ea31ac8c50bc6065c22d8635117a01e403b8ac5159307e40da8ac6958b23142f1819708b618d445e845f13022b14563c49b0c6d2b1637388cb0dd61b4c0c48ac5116e18bc374887f138a162a562c1d310fe0bac3a5834103921e2c45d87ff07820ffc3d488b90f4e0ae41c48363000e01fc172463580f201dc320873103fa130c36981b5092218d2561c1fd0da606d43194ac186622afe15c838905c52af62f1807713c218244f1868108b622f44638abb8c82130a55cc9c5116d2ade24d88bc956b1ef40224ab385722ac629d873a955f01e418d832308560fa445b4aad84420df2555c3870ea92aa645c8aa787261d52552c3ef08612a8e15e89918f4a2642550c8bd153f126c2c24a9d8d121d4254dc8b3153314ec54a4a97951e22da54ac0b50abd2a4e3998a918cfe1d42547c3f508652a361ce875495171b4c4c04a89816a0b92543c6830ea12a1623586049507082c107859b0b2e046408e84d1099e2622419c85b10650eee22584ff09190ee61dd805307712a062a685b694131e6453f8a030d7e282253fc7650ec6172c5134a03876a280a53ec341062129ee4e884ec94f314142434a778a0a1232539ca6f0d861b145394a7594de1b0435f8a7393460164538c3b50ec929be3b087630766268e2e389a294db147c3984a6b8dfa1cc2534c3f50f19299e154842c94cb1b4c3b74a638cfe1882530c6d30ed9297e1ec877094bb093402c4a5b879e1dba52cc3cf0ee1295e03083e314ab1f3c429882294a70f243b84a518eca293e1c382e8949b17a44c04a4b8be61d223e9c7dd10b61fb23dac0610f6a1f4a524c39306c5291e2a1859a948b1d1433b4a438e721582520c137070928fe1d68764947b1aec02c4a3b8cfe1d4a513c6bf144d28e636e8a378bc218c251ac49b1467178431b4a3187d22852517c2c907fe0dfa516c6f30edd28ae13c80749453144c3b64a278d820162512c47f0aed288e15f82f2944320443f2c85b0fc9287e0ba840c8fcf21743f34a1b8592286a50ec2c90e960c4c212837e94370eb41bf4a1987821dc250bc5850a321db250ac2c90625284e2f48632942314ec2b04a0f871a1d52506c4e90b79282e3628058941317243b04a07856e0b9a502c4eb0b79280e1d9805894031b743b749ff893218c24fec2cb0025200642c880093f71e543b049f9890613224fbc6af0ec527d6248858493e717a439d49f1893612ba4f7c6e70edd27b62a189eb89421612406c7eb10a620324f4c2b907260b8a4f3c5eb13cb151439d431f856e0c7c17349e388d618224f0c5e10c0d277e34c869b0089277629e873a93a314044e849db84ae08424ecc83310b620a24ebc6250c46141c35e805893ab178c344865693a7140c122805893a3140c3b049cf8e8e0dc42db49cd842e0e024e5c55d0922116c22c49c98dfa1e4c3c449c78d0218124e2c0d901ae25d24e1c19705c5270617189bf832e189a4dec0a505cd26ee1bf81750b6d26e609b85b6936f0fb41bf49b581a20bd24d9c1bf05e526c62848674935f1d8c3ba8748935b19943bd876293570dfc3a0878a935317542e98074934f1cf433a49a5815e157a4c3c0070352261a4d1c5c500b126861d8897e933f0b34009499d8cee19f4128850300b1266e381870100e926663e58997808a26563d487be93271b5431949918f46001a4c7c5f709d619ea4c6c5f70025262e05b8989800e261e02287a3130b216c3de49838f92216c41f4981893618c24bfc6b70d6a01624bec4e90ba616d24bdc3d90edd25e61ce875292ef128c272845892eb07140e38973800e01843d3885d0f9525c63e5806092df0afc39d496d889e112c33a496b868a04424b4c33b11c5259e191833111f5) (q (ReplayFast.packedGroup 6 0x2645884bd3818e2b4a5e8c67307092f3604f813893fb218c44089fc9797018c02382c9059604e25e4c6d30ced2f06235856297430f043b74b9d81320dfa337c66f11712dbe36a88c486bb011c02585cd173a23043d2807717920d744638b571196150c29a8ba1117a22cc2c285870922031c5b74ba7834e0b9a1aecb9d11820d742a18aa116a701dc4408067098e132423a84a886bb2f0446185e1179223041ae8ba70a862f2c465874b16a50d765e488c10eba1d643c9835c974f2f243d28ba71796232c3c486d317992f3e1678748979b2f0446185e117922e7446087a500ee18c4248849b174222f445984c10aea044a5e5c76d177301e45dc4ba7979201e45d388cb0eda2ee636986e70e5e1aa44624ba7974e22dc5e487a50092011c3c68789172a0ffc38c8bb8974f2f245e58ba711952f2e3b88a59160e22ea5d3c2eb179223043d2878d0f121c643b18419069219045d34b0780f22c1a5e4c0470096173a5e3c031095d2f1645d8a0f11712d6e309874886bb232c2a1835c957b150c2c2435d957a166c3b882b5022a0f041ae8b5a97832e74460804700962f042e64bc380ee27e25e0c0770a862a7c45e848313ea13025dfc45b0ab92ef61e4876e97770ae41724bb9876e1d8a5dbc19715812ed646286810c6a2c4a5d9c2f10c712ec617a89c505e51f363e68060975f126c2c44b7f8da62dfc4c04a9786362a5a5d6c0c702112eae2f8873a975303445a24b9d9182011c02585cd0b9e2e742c68ba7917a2e962a18a9e97471ae45874b9d973a232c45987a51743150c59b88b7172f06143a58b96973f18f445a4b9d9166164c25587710eda099c2a1887f02f628a403087cb0f92217442d8835107e165c2c284f3088214dc59384d4972f22ec5cac79514d12e462a18586939719bc1f789ca971f004409b8b109703130445e466f8cde1e4c5c0466f971e0194024866f0e820df4110866f171e1d041bf873d0eea0df45ca85ab17212e56033806500c6012c02480470276004411084ed172319d433f8759133f1d44464466f971e1e9403280490f22267c1be837f17222cfc3378748972316a409b8b910e91267e16488b7059a2204431899f0e8e1d143d287910da62e3c033806500c6012c0248047172a1d645cb85cd02760e04110867103a22e7423e84590c4e18840d7863f094d2e7603c80770092218c46181b30bc218cc31881bf092222d422c81fd173711d43214b979102218c4cf87a500ce01945cb87089733031c17a4b978e8e13ac4c7837b0b792e564408863133e1d1c3d2804b008e23242e78b9509d616f41bd8a91131d2e5603380650e112e4e34986049723019c032888110c626343844b8f8eba2aac464466f8cde08825c5c0c70b152de633f86228f4b2e2c45d8b7b0f4a232455388b907de2de4463807900ce018c2ec85a30ea21d545b8867f0d060e1c46188c5086217cc3bd867496df2dbc0854b8d955610aa5c5c7a5151a23225c4c7810ce92de63d28b7b16f22e063cb89ca96f32dec3d288c900f22de4548872e96f3232436986f716fe23145bc86310ea2126c5c04b7996f223225c3c64111692e160df82f69707231437b872e97031a2445e863b11852dfe37b8b7d8bd223123d2c7a500ce018c2e085d896f7019c03185dc96f301e45494b778e6e18ca5bac38708552dce4618b718d261d425b7c57509812db603c8795151d2dae36a85e90c612da615b82e2965312445944b67814a116c2be4b65969a1d225b1c1a713c12d860d3860896bf2d643974b5d94c219d25adc37f11712d6633f860496af1b743b64b55816a0b9a5a7c1bf0c652d060d382e2957b165c39d876d0996177c32a86d30cea23123d2c06700c61e942ee49cb91921eb654688ba8f4b012c02385d1168222fc03380630bb2168c2d287a50e7a1d0429d888110c61eb42c38b0d018e029405180128f4b018c03385d90b46165445f8a9b16822af42c887451102218c3d288b705961eb400947a581da1d1415a888110c61eb44cf87a48f5b14ec4e585848f4b0bac29d8065009222e410f87a50f5a231433d86af118619f436985e1038a18ca3d6c5f112dd1e9645b853b10fe161c2c2855d161a01f406c8439016e001c3d187ab0f4a1eb43f687e902422d3c2088186969f22dc45d83c3166b0e241b14b218092218c0d74abd96821d242ef806300ce17642d288bf153614ec03c888110c62af43ca8b350bea004c2c88b211677041c08080a2966b22fc5a488bd16761e5454d853b00f216445a78b330c8a0d1c21984350f0e0fbc3af8b34969f230c3ca85df00ee2b645a68b4f02120d0c5a9c8b716a30adc39d4b4f80f2018c4408101151e03aa5a6c0110bf12af655e8748969314ec54f4b3b80ee2cec229844f09852cee03b80671102012c43184a9091a130a55ec8bf0b1e164429d807700ca2204024804710c6161c2c28b0d0aba031c24880a508b6028c2618109131a231411080130bea230c31a89e1157a19fc3228b0f076e0d241ff8384953722fc5a48a9b00ee2cea5a5c49109812d260638b47917e2d1629d858696772cec0854b43871222e25a0c5a10096011c2e64b3f80c6011c59ec0a102752cee0528b0c9673031c2c34097808e218c04b80c4966f03442c34b358ec20194024821f00ce012c33c86770b46115c2764b3380f21bdc354872e9663) (ReplayFast.packedGroup 6 0x30e61d68762983f24fc0fa8c3905520a744a1898d183e23fa61cc1f5086530b63408940983f17846168899112e22fc3c5878d0da626a43198631127a14bc24f8543138a161a4cdc1f5113222fc4cd8c2c982f00dc49f81f5131a23fc2088351112e10b41c382b706460b8c0cb820303f219040da894305ee304c17985e101b2295431949df806e0422410c093029e0312332c3ad0f3507d633282a9128630b44c688ff03ea199460b893f053a0c8c15b82a912860a042088351112e1dac3ca8945183e235406882f705ea098c0c0817b07ca2084412885d108a1efc3e889df00c2144c38b4c378c5e162a60fc8ff056e18fc44c803702120294173819703a207fa556c7450be62ab260bc6650552250c616879516e22512332c98d11fe199431f8c168ccb263447f893f0cca305e2158387056e0c8c1718c39032e06d410182f7006e034446a4adf836a304a332c641128610ac1c383ad184625120fac98d113207d4332874115be109c5ce8c4a95bf1cf431f88bf10e2307c4a2842b070e0eac1d48059090228ec3104665931a07d431f889910e22b7c154829d0546109c4a18b9d01d605ac0b980130bea11dc616879107020884332862095bf263447f81f5056e18fc063832305ee06d461c842a83eb263444c81f5084e2e74075816b15be1d041bf4adf83ea109c44c898d173a039c01b82a9128624fc61b8c2c83eb24fc56f894703ea31344a18c170ed9313660f870f0f35307e1d6842a95bf24fc0fa80c7131a23fc3cb87951286251434989e1032e07ec0da82b715bd305e3698c1e83eb263444c86411286305c21381f516ae251c61b8b9d0e82312e075816b06fd30de4c688990f2a2e744a280eb0d2605cc61b86d30f21305e2f086411286031c4c688ff08220d440e98899112e312c4a38795128a1a4c3038197056e0c8c17b82f5036a071c0fc803701d2057452a8c16989719045ab8942989309cc1c24c47985210aa622c1c50bda18ca621c8bf10e20e1c1d683ab07520b8c4a28059032e12043a9867f0c51295636f86e100c229541f24c418a061b3261fc5371307260c0304c3d870e270a61dc4770c4130e61c3842705c6065c0fd4b9d859a2e7261bc5e10c0e1c5c3198197186b0a04610c1b503f126361a08c21061e06d44c6892f093618dc60dc7350b09263660d893f131a1d2c4a3863f0eda1b4c36e86e7128625041548c338d4e1cb260dc98d0682308418781b50e96251c60989430552306a618c943185f0aa42194c21931a031c1a0874b128e30bc4a182a90eda302c3698c21125d30966128630985f26343a58c2d96ae251a614c3870ea5308e349875293371e2c3c6852502e601d24c6c3411462031c4c68c0b125d2636611894706820b2418881cb036a28c40638899117e21c44cd816b02e6038c517838514361e34009838707560ea44a287970ea6016411089430cfe1a4c239898d127e18fc310499b913222fc03a8c290f221b4c4cd8633185717a44a04c298ba6161c613c5431279308e1a082c9062206d451880c7184624bc24d8637184b1cd42c44c2386821db436986dd12860aa4610c641183f10cc2158799070e25143a9867f0e5930762408620983710cc2158799070e1d544a24c19870a0df40a8899c947b19fc33b46c98d7a28f2363c6c700ae1b225b2c0a116c9305e349871713c214bc1188c15852201843e488109827178436e8632982325ec3b78c0f879223ea606c05500a61b2a18bc5b504a205444e88058861f0c5c3a0830e9817126c2c54c0981a2162a603c14b0ea930161f08770967b0b243a4837d07060ff459e4c0384ee0882600c5cb0b9201625ffc425083a0c425fec05500ae0eda5fdc3f301c20c4a5fcc917071a249a5fbc5e115092fd615f8bf387860bca515c02b14552fc637f84010f152fbe00b801b0af92cbe29e8b2e97db0ae415b88f888ab16dc2dc845509dd1f2642d87c897d7112c2774be9802e05545134b07802e006c2bf4af78f221e241f787a095732984465420786ba170445f853b040e1612337c06101b61f3c42987e2840f127c250849106ba17043d28a9b0b1e164446185e1117e14ec43f807900ee2c1c45d855d08b611b4261855f040e232c33787931666190431a88b50c0e19fc39786d30c6606f40df81b9116e1d2c3c683ff11722bdc0be89728cdf0d742e088bf0a762a6c2c8858f09222c1c45d88c30aba11b403b845b0986157c10388cb0bc219142c380a5093e12843d2887f00ee031c03e810906360d140be88b7056e25d431982f30da60f041e1866f0f1d081e05288c3093e12842f0887f00ee161c063807d02fa060c0848207118e191436e8345157218ca103c4ab0bc221fc38786410a6e22d441f884110b621743d187c90f7e001c03080450372068415d820703292c1e1ae85c11536163c2c888bf0a7601dc5f4855d0b0e116c06384c30abe02940848343068e22dc583864497d3230c2f0807900ee1e545f2855f17d21574052845b098619141a3843302122db41e080c715a622da5f4c795166618d4303867f161e0e1c1d688b917cf0ae41714be58f2a2a5a5f1c3ff06312f8615b89b497bf06d431b4b8180ee124424d8b8097bb0b2418c4bdb8ce616f25ecc5e116c12e661e08b98977317a43738b4e960f232c3cc8b0711962ee43b74bd7856e0c8c17a4bd58022))) (q (q (ReplayFast.packedGroup 6 0x332e0b781389993257c65f8958998f1784662c6890c09330e4868a5911f1330642d8849197f178c3024cb19962256c3448954997b149438585db80de17722ebc5db00e2175a65dc06d00d2177265cc71d0e4219d265bc54f0bee1d2265ac17301c932ce23f84c0867305cc075403d80ee00f2192c32511c60c9c466432586720c944674cb18d061a4c4a94caf80120b3a656c273043e01240064cab991a240a654c8d701a22402653c5f7002532962be81570aed322e3d285bf1915328e1c9875299430ab4125823f0ced327e225847919253276167802900560c3a64dc055027132662f081bf192f1cec31b8c958b060bda649c67511421b42648c677191f22743134c8d834e27a2645c5a30b86228402c4c838a9a13ac27185a3091215da50dc2b9065e2d02458c3c3064a105a456c8fd05962162454c5f30a9a11f4452c4eb08b1228633a82450cf9227612081ae91330afc44ac3c3064a26ca448c96d0be612142768674911b06944f0401390f2004a444c8711111221e4368886910721a4441488190f6220242ec87d10b9216e43b885a90b321bc42c485390ca214a424c875109121164338844907721ac41d483990e620e2431c3e9143501d64318074904f218c4134027802a009a00ec85f003906ce00c81b290c309ac641403d802a00f201cc015007100ee00a803a8067007c0194035803e00d203ac86100e9003e0078074801b003403a40139152004a444c8990025221e4488012910722240094881915a004a42ec8b10025216e452801290b3225400948539106004a424c8a1002521164438012907722340094839913a004a413c881002501ae035801280d301a4009402d805a004a015c02b0025009e0138012803b0074009406d80da004a014c029002501164138044800f209c0034817904e205a3f9c8270fe52016413880480c3211403047b1908a1ec241ac84510751f0e42987c28f67214c3d947af90a61eba404c85310711eae42c87aa8ff321643fc47e190b21f823ecc8590fb11eee42c87ba900f217442447fd90ba20d23fbc85d10111f7642e87f68faf21743eb47d190b6201a3e7c85b0ff91f1e42d87dc80c31f4403047c38f9e0182022c7c700891f063e080448f671f0c02240078f66001a3d8c7b1000d1ebe3d780068f571eac0034a558dba29524e2c021138925d6011897496cb027c5b24bd58aaa2f525c7c555171d29d63cc8a7498d717cc6354c898daa293250ec3ff14392fee1a18bfa81b7008406d41c9804607220d9c2410365320e03c8c8296671e4c5994a79803629e25cac74b172929de00d8a76895300b425444a5805a1292253c02d094d122e00d848a807b009c01e40c3802e030a062c01701890ab603c82ac855701e415542b180f20ac2159c079056500e601380388077009c01d49db8452276a072c02901c903a601480e881cf00a407340eb805203aa243c01b090d0abe03c82ae839f00ac0e741d1805607420e6c02b0399123600d848c8913006c244448f8036123a643c019036506c600c81b0835f00640d74821802e20825f5c4ff17d50eee00d83ba990b17842f585ed0f47001c0d587a310b61fd2641c23f055d32060ac85d118ff015c1df4c7d806e044263dc4e90b6931e6354876298ef13a433a41f583ea0fbc50c894698eb13a42934c7387be1dba638c03702251f2e33585ba8f7f301c37680610f9621743df87510d221a3c0224c6f88ee1162635c6b10cea13fc3104c5f82de0dfa61bc6ab0d5a01625c6c21b06f91f263e48060931b091411041f583ea24bc5c6834711aa263447f831b056e30dc0688c31893630925c6cb8d186207d4497898d11fe2e3421783ad128a317c33f82b706460e1c1718197075222fc43883ab00b21a4c341893f128231642f9867509fe189a62fc1f5125e2e3429a8943055230a42164b8d931a23fc62f894305521e5c3cc8947128a2e3418d87510eda301428982b718d21b4c33f8c071286225c03087cb10ba1efc635893f0c7a1cb25c6cc5f12861e644a282a9171931b611c82e298d71a7434f804498d3099c13282f298cf02c41d282e498cb270c3144c638e720bda3e2c045108a1f12630c7350c09317e0fa8c5d8a6a24ba62dc67f0c4d31663698c578936306e60d863098ab1a0c3a94c53856e034419082f698a3031c17b4c4f8bc224fa3d3c7a7000d20be422882e986f034461b82f6988730dc3b641f583ea0c6c4c688ff056e0d1c46a80d105ee30dc6214c4b814e023a621c2b701a20bd417b8897184a127c2508b370a8e058c4ba4c1785222656022899510252916522837c9353011423787c1105b2164416499b84b6096417941f5931a23fc4d4899b11aa0c8415b863f03ea310c217499b931a23fc4d482b70c7e07d445f8871006e266c39e87410646305c14e82a31896016424086210c4a1ac40cb822105c631361c3837c98970eac217499b83ea00dc4c688ff13520adc31f8323182e0aa414e8943133610bc4ef8c3d870e307e05282e4982f10b461e8202935307d449f8c1f131a23fc60b88d5065a10cc154894318960a74140841106a21d3415b89a8905721744154c1783ea307c49f8c170552250c625829d0502263447f841106a21d3415b832313531c5c3b58899112e22fc369878f135224f42a185870b0a03643178a5505e5312e33f8693128a) (ReplayFast.packedGroup 6 0x361c68549a58a822692230c53f08c215726d5c55d0bbe116c3134da585721dc41ee83db079222ec4478d9d1b62061c05a8dab05ca36946d9c3870ec936c63f68a290f9136be05785609b5b2ce4084480d824220341094dab8ec60e1c54446d790ea1abc35c88770dae21e26d4c9270dae24a26d3c717050a33d26d2c67f0b8e21b44d1897f0d8a249c4928da38bc636860d386069b3f219c45a8a7511e61b5c69388f09b3b0ae41c88d31816e0b9243dc3571a6221ec4b24d93801e00340154d438cb213dc330487b91ea350c4ab894511ea0cd43b883db07ba1db46c4859511560ae430f887b05c60b940cc81490dce364c6cdca2912e1364e3f387f704260d9403f812090f71dc41ed83dd0722364a30fc6d30a9a232443d819705ce0294373895d0be6227433e867709c61acc30f80590b8615fa6c9c76d145222ac4b889970dce25742f98d730c4e1a9c29989609ae735cc4a24d8f8be61acc3134d73890614c449c4d43866a1db46c488ab1b32350c1c88d729a630d44698887d119623dc4a3854d0b820cd43b28761062e0e1c1288d9912b229cc3578d8f076d34c66988d929aef069c2f08b630de635da69cc5e30dde34e26c9cd9311d5365e3eb80b89a6334c419a8d310b821d941c387610a9a2c1c1a887710792365c6cc8d9b14e61abc35c88c5164e231a6cdc54d0b822c1c4618d2914ea254c59389549b33069c5f34d978b821d943b082510cfe153458388bb076e0c5c0a881550b7615fc28e845b17d61abc492860d834e18326c5c3b51406274428385bb1b1615fa698c5c10a9a2c1c45a87710792239c6948a751a6223c26cac0b90fb21f3218bc7650ec20c5c2db4d9390e222fc6c9893f14e6294c4904d9390e222fc0d38a1b124229d44a18b231282349e68a85c50b8e349a6c8c97f0ec5363e0a881550b7615fc6c6c51d17d5362e0498cca9b130cd46acc2b91ab1361e1738d858e6a156c3044d838dba25ea6c0c19903462bb26bfc53d152935f629f8541132135ee52989249af3069c2f08b63145235de304897109fa265a6bacb670e6a166a6b9c1a70bc22d8c36e8d718c1235be27e8d6d8d4601144274d43834e178c19a86071a862f9a5b3c60916ce0b9a6b5c5ef0a921cea6b4c1bd037225ca6b3c0a507120b926b2c7c91051358e36287629ac3116c6afc6250c42093c0d74d5d8d721ca26adc28f082d35661c78d5783460b8a32ac6af0caa30043b04d55804606e40ea87ab17ce0e443e04d5192b6348e29a89348cab1b142f98763049a090c31386770cf611f428f8a7a86af0d5c32a85fb1aa222bc69189469aa714ec4f94d5185723544439c54310e5354649e8d4f8a7621ca6a6c62b0ed92a0e54183609a97150c4f947e38f5e1f8a6a4c52d1331351e1ec89b29a8b0a3c19784169a6f1f5405c4d2d966e241a32ac3570caa253c4b28d2b8a860ae4439c8730e75195615c865512a2150c39d85df0b0a34ac56081970bd2257c357849b0c4e120c49d4d2b8a860ae439d85e91a59340e0b2859e8cab21cc32a48c18d0e2ad244dc54f08fa1162439c76d0e6a18ac2c2465585721cec2a1887311821dc43b683c9124634a4373894a86af0d44681889b12ae25644a485430572227c43a88ef11861cec2c285870ee21db428c844502d20f6c1e487cd124a0d5c694819912a61eac32a8d2a91370d44681889b129e23d44b285431a6d34e630389710d16265a44dc2b91a7234fc4a8889b10e623b446081a714360cd44918d291296181c1718d438ee21db4376868b0d1a0e446a0c3dd07b6266269fc2b91a7b150c39d4d398bc634f469c887311da23044a58d291436248a69ec8f7143634b269cc5e31a7222d443388f11a5234ee52988e69a6f069c50d8d369a73286c0d387351a6f1dc42c283570b0d34d62f1873a9a6702e43d787da9a632c9c4794d2f8fb21f021abc169004a0f6c3b685190f861fc42cd811906ad34b643e88cb12be34a4496435786ae061c1998be69a5702142cf4d299a2a172c2e48d2792fe280c3b14d039a0624444458915122614f42ae84650abe02dc0578d1b9a36166a692c8c1001e003441c4d23857214ec39d8d21895a161268fc2b91a01344e2388007106112b6222855f0aba02bc25684f91a25347615c873a9a37161c2f081650e76047c15d8d198f561fa268bc161010a050c08f4d158ec21d941da897e9a2711c441485ed132134463f087cc8fa7058408c811d030e1f4c06d4d0f830e34363d987f09a170ae439d82e717ce17942f380b7015e0e3c4c88ab51a1311b42ae4d039a0624fc49e8d058a863412681c2b91a0614f415c8d05113e1cec2f685e90bd62c342ae859713da02bc27c84d51a0f1eac41b4d05857233fa681c9491a0314ec67fc5e10e7533f63f6818699f70cc419a88e699f30cd419188e294370e2450d4cf7843219e267ac5330a5e2662679c917124e33c61e1836299df12dc3964ced90922bc442d4ceb99d6238c19f88ce99d70cb419588cc99d32414344890299cf05bc09d4ce5867e00c40ef4ce38d920164242862699c330dc33a4cdf80e6147433e88a1043d3376290851d08b1173e028804d0b9e2c1a66dc06900da176266cc17301d1335e29084a8960717a45814cc3998633563b88c0f94be303a664ccc919a7257c344895899a3297c4838ccf964e2412666c6d50cad)) (q (ReplayFast.packedGroup 6 0x38bc2e0854d070e280c17284851c6302942bf4e2f8b82232c43e8e050ed2257c36186c500b20304713858d191224ea715c01f11ee0cd44b282b91c5625640d382e7014a183468289509c5b150c67f460d8a9a1832715c01f11ee0cd44b1896505720d5c7158e2d070e1d743ad82e305ca065c05286270e8615fa716c01f11ee258c19a8acb1b1238b456582b90a5e14cc022883d0a86161439d8597088a17a426a4e2d92ca25442e08e050ed2257c33f817b11ee22bc36a8da69c57120c57ac535127518362e08af50c1938a6131825b03b937362a48dcc9aeb069c17380a51c4e25442cd85391ae9389e2a685c10af538962a685c11ba9388e2ef86329c4314d4474433386662a2270fc4830af938762a285849c3714ec2c24e198596221a70ac6750eb216d2708c3891a8934e669c85b49c1b1a9c3104e078f4e37f200fcaa7003d37ce313889d0cf535e644e86229ae714cc6c04d2b8aaa0b2c3a44d0d82c2061c2998d0c90e708141b0460d866a366430687c7870e2bca30fc1190b35007e43988f5003e0cd445587c6803f21cc1ab879b003e187c695894e8c3f23d419a8acb0ab23624455877107b60f743b682b914521b9c6bc8dfd12ba255c4cb86a70be635cc30f862690e71db43b883c906ae21cc7034d3982de16ea439c01f06ae21cc69c8e0d06ae007c4398d391be51f1e3b883c90f8d37ce3b883c91c320cd43e3c3db07ba297c6f987c70fe31f0c3f881868f8f1db428c81870fda1f1c6f04d398ee20f245ab8e190bae170419a877107921db415c8d390a321bb42c580ef05ca0b9c1c381a70ed238443cc86a9124d38464ad8e0512a934e61e48335159636246fe89971a7214c470a4d399bfa17042a683351596362407683c907ba0ae470d84830afe029470082e505ce16ec1c383550332132c3b48e051c2219fc69c858712b61cd432f4e118196279c3d34dcd8e7611142c248738ee20f2400f82b906ae37347088e0d10e63872706c3351bae3832708c77107920d5c7088d2b1c3b248c3cc894c9c230cd45658d890ee2375c1ed83dd19e9373619a876d05720d442a685c10b6a2a046e68e110dba1dc41e48e190ee20f240768e010afe13fc2258335159636241ee876d0572164c2418e1b0a1a1464277858b01de0b941738387034e1da435489549c37386c6bb89549c370cd43cc8d39124a1da41c38d989c03053c04980c29b9b0cd46eb8e0d066a1dc41e482b906a238046eb8e110b1a38546f985311b9937ce3b883c907b60f7415c8df29c33229c3cc888e9c2f23ec3cc89069c2b247c3cc89369c2706fc5114e118a9a170458385770af62a042da80a5029e024c09c844b09fe0b940388063070e13bc4bf87689a731e6435c86a9124a249c0d38d389c1f17b439d4e0d8ee20f6c1ee876d0dc61f0c3f883c90572061c6f9cdf307220b92702c6af0ed1007e15c83571c0a1dc41ee83db0792007c47a888511d6239c19b80b50f3223cc6ce82e5071e33d200fc77107920f6c1ee8333003e251444b89211b121e644a18acb19e9007e3b883db07ba007a705c19905cd007e514801e9c131abc3134acb85720e44565401f816a0ccc15c8d8905ce06640548021003e03d2702c3571c0a23d43b8876d0792381e47387990dba23ca702c3570ee21db41e48e05128a24843cc8dee9c0b1dc41e483db07ba36247018db11156223c0c387990fde229c29989969c070cd46ce4e0191be234c3cc88dc9bff0e543a9822f06c137f61ee83db12e137ee0c384fb1a1937e634f888c9bef02fc0ad4df589f6366a6f9ca291be31f240a48cfc9bdf1b744a14ded89aa011441e4deb82ca02140904de98bc218226f3c7e70241379669780b89bc71f1c06d4bad975a302a6f0c58b0b0a022406d4ddf80fa37762a385869b37265c6cd4ddb8fde061a6ecc4830c51375e01280210b15375624185769ba72f9c6ac8dd1833226226e6c3db07ba37326e7c547010a161a6e6cd9b1ab2265a6e5c2b91b3a0b94057812086af2a9c1ab4d8b8b821d843b2854d1b160c5a6dec7650ec61b144d144618f9225c46e3855f0aba11b42328ab5015a1e9a054c7c912e202a46e3855e815302cc0548ab508c21e9a43dc5190b0912762f385e50f4d0d5e43d835711ea259424e8dbd11bd372654a8dc78a7e15043d34dc58be6188a6dfc7c90f9a1eac2308ab49b7b02d419988ab057236746ac82e7033236f224ec8f5066a1274529892a893b104445580ed1b3a37121abc87b093a0d5a69dc0b7015e2ad43e089910f7606e401981da893b34ec24e88f68fc724b41e1890a893b232c457887d0572165419a8d0b1b3a35644ac8a73125a0e2456082e5033202bc6cf849d02fa04841b1449d866a0ae4465887d115e342c4ac8a73125a0e2417280b5015e2b040cc8d591b3a0f0c1e283c71b4a14ec2c3858501b612743f14d9f8fd21fac3d584610f6534ee69d8dbf1b3e33ea6e1c0c7168936fe19a8d3a9b7711ac2b04d3b857234ec2088d9f1b7e367417380b51b8636ec6e2c77107ba0f6c6d8cdb1030d370e685801f0046076a6e0c25d04ca07626dfc1a70332068c6ce8dbb1b7b1dc41ee83db145236926ddc85f10fe29cc44f4db9887e1cea6cfcd9f0ed936de2af85631afa11b455a4db58f922ad423685629b4b1f243e68ab508c226943d54d3b9b4a34ea685c2b9034e) (ReplayFast.packedGroup 6 0x6ee0dd8a5b0e823ba443e878b05fa21a418d83c1056a0bcc17a885f01ae03647838585038e071474b4f078e8e006c00b800b00123c162a1853b1e0320e444485c10afd3bf60dd8a5b0e823ba443e878b05fa21a41e0831b0016002415a874500360064312863d13662112774c3571db621b252dc35710da002c0048ee910fa1b4c5de883b0592296c4344ee98da606ec18d8741056a217c37f86fd0dee01d443b85e902ba18cc3188ee90f1a0f0417e8869188a071c17a80d71d2d3ba600580091dd10d5e00580090e820ad41ab887d1dfa1bfc37e86f700ea21dc2f483f91dd21e3277ec7411db332bc3c5435783760c6c0058009056a1d1c3a2885f003600641ab8b0710e23b644408efd0c4e21d47808867068e214c73f80b518ce0b9c0d08db69e0321d418d82b51e023c0e2fe87509e030ad43a887550d3e1a7478086030ab60b9a780c73510be158c304814d03362bb277fcad710ed3bf600580091df72a4444046018c02158276cc357001600240dd87610eca19fc35c86a91d4a21d443b83411b4621121abc00b00120ad41ab88711dea21d476c88811df31d4429d85fd8e7617f42ae4ee385ce180c2b14ed9801600240dd831b06ae21c415a8ee30ec60e1c75283431db13bde2f18ab09deb1d1400d800b00123bce00c86271de319fc35c8eed8ea222021abc00b001206ec15a8eed1102170441c876d06ae1b5c35488771ddf178c69e43578ed61d8c61c8ea510d60d041ab4eed8e8a006c00c87510eaa19fc11d86271dd721d434e8edd8ee21db442f82671452301c6d6c16313312f262a185968377002c0048745003600646d6887d1db6221c76e88810ea21d54553867f04760e1c1d2883b0c4e0b2443a88690d121a74191885b132e06ec1e0837517921dba0ddc85f001600242168281055221140d38a29180a07640dd89709dbb002c0048dad10fa3b6c4438771078210cc21782a9075a0d5c4354edb80160024529883b059229644344dad8e823bac76d8edd1dd632bc43680170012002c3a080150dfa1e242e988390a8606146d688649dd700240058741056a1e2c3c686ff0dfa1bdc03a88770bd23ba62ea8d3d107132be1f783f5195d3b9e35c8ee58ea6220276bc01500323b5a771c6a90d7221dc43a85e31dc30ad45584edf82ea05bc1c04edd80ea2fc42028cae9db7100c2038cae9db32a244294ed78552080a76ac6a70c4d3b4e4da88529da31bfc37e80749d9f034419682f49d9b2cdc4294ecb8bca179c4c84ec9837e0762763c6dd0e2d3b165ab80129d87179c4c448b1851e22c2760c6a90ce93afe0df88449d7b18dc0678d689d7705b42de4eb98d26004a75bc9a50352068405b8eb588da3ace23289889d6319fc3498eaf8c4e21d2756c51d0b753aae00b801501c20422754c017002a0422753c16d08113a9600483ad059d3a8e36a86309d431a7c1cf87569d3f06a45894e9d8d661ac402c4e9b837e17ac17b80d70f553a6602a80530d9d3a5e24f84a112e529763b187610c46056452e4e95875e0ec460080590a0e1d82749c12f0b753a4622484a89d1f1d041bf838504860efa746c37f04860e1212fc25f03220842745c5df0e8639ac3024e8985ea39d41e687c89d0f181c742c73705c53a0e1ff837c9d0313d423749878342261a73fc3a31cfb1a7c3a94e7b8bce39e615d873a9cef0e4c1724e7585ea098c17b4e73814e0af41724e71806e13124c9c5e9132539be00780288ca7194c1b24e6d8a8a1e9a6ccc3351b31160600b801b0b0139ae22d85769cd314f42cd4e678122030a732c2a70e5d398e14a81d89cc318244ab4b79831608ac109411d832e2de208cc11d023202e272fc287082d397612883b69cb712c422484889cb30e1c5f34e578be21eaa72ac1a71645394e1e48a009ca30f6c727c6e50edd282e3618a0a9c9b17cc35780190036189a725c5e91611392601280210b11391e3db80329c8b01144214e43870e10ba720cb5712c1356e1c48d5a9c7f286c4a44e3d8dba24a271dce331c6e2ad471cc6990ea138de1cb87549c6b301c2988ab49c670e54717c69b0ea5380e22f87a69b97120c3104dab8d221d4a6cfc5ed037218ca6bccd790ced35d62258d0b89fe122200fcaa7003d11160c280b8866714bc299817d078a266200fc01f11ee22bc19a8445128e0ccc68589588667007c4b28445066514a629d89468667007c47b83570666251c15c83350f3224b41c482e5015e380c6c488af158206646cf81970d7205f42948dab0e7514a656081990712380c6c48335057214f46c08dcb0a520d8c1e28da49ae7081408a83649a6717bc39d43338f3e10444b188f7128e0ccc7018d890c1b34345a243339c060cd445782b9016a0ccc1738389125a1e644b18d731529111600f88f712ca0d5c3068799125a156445781851aea25441c483350572150c39d8ac105ca187c2c281991bbe11146994e2b983e389a6bac389066a0ae44708559115e2b041728199014a377c713858d1276060c05c87d513222d9e2498e1c8c1b007c47b833512c60d5c3cf89650ab222bc15c8e2b11c238bc4ac81a71b320b9c1c880a50c1a25447198535127616346ba8b67023a17942f38d329c67156445785390e7617942f38ddf1a6538be00f88f712c623847178d89003e254420889630a86187c68685869c5f0cd4465887d0572)))) (q (q (q (ReplayFast.packedGroup 6 0x2c00486d711060b244358eeb03761d14027801b00323c543ca8caf1db23aa44228eab08620e1c3af8d991d5d3aae13882ac9d533a94004800b0dae220c7758f15172a3c646578795060a0b240dd80130e8a013c00d8019068210bc219875f05020a743138717043e21d4340867b10b50c16369800b001206ec00983051db21b7443e43058016002436b8883059221ac436830514a621f2182c00b00121b5c44182c910d621b4560804f009a0edc3698ea51dd606ec00987410e8a217c00d8019030a219418287910f161d640c186271e3e05f443a887703521b6c67a43058012002c36b888305fa0c12752c009001606ec0098ea90662221c7528ed910fa1b74004800b1d520cc44438ea51db23c9a752cea510ca3aa418d800900161b5c4418331110e3aac19a88670e8e2c1c43886d31e2e14946e18f0f00e93c5e004800b0dae220c19888871dd62e547934ea99d4a21943a38b0710e2002400586d711063cbc43e8dc31d521b4c78b800900161b5c44182c910d61d1c58388711b3a3bac0dd801310be013c026886d076e1da433f8717050e0a34799c17d19e93aa6004800b0dae220c164886b0e8e2c1c4388d9d1d4a21947548ed99dd61d043ca8ed89d53002400586d711060b2443581bb0026217c4368ea9068a21146ad8d8906650c16004800b0dae220c00b8015060a0422797c76d0012002c0dd8f2b8dba004a752c747160e21c400580090dae220c164886b1dd60ad419b80b515960b9c1728387046e0e243b288870f2a21f475283dd87ba1dc2752c00900161b5c44182c910d606ec0098e5110be33d25aec33715111dce37187728daf2d7400580091d4a221c36b8f2d1dd61d043ca8caf0f193c8e0a584169e1b13e45954f0982922c32783c14d16193a9675282b50016002419186d705ea0bcc0dd801310be071c0c180d919e93a9636b800b00120c8c0dd8013051a0e6420b4ddd816e157a36bc00900161b5c43e8eeb16ba1d041e0878d0f2a21b41e683cb0f221b4c19181bb00261d1400d80191d4a21c429785351bba216443a86250c4e18fc33f8b311089377642f89710f923772752c6d710fa3bac5ae874107821e3415a8f0910ea1784783873a8daf002c0048eeb0376004c3a383df07c21b5c4448bef0a6a21642c688531e0e2cda36bc00b00120c8c77581bb00261d1442f801b00321db437189710f92377443a86d70c4d377600580091bba06ec00982b510be3a9424e86970d2a1cec55a8dc7016e06841734ea59bba0ad442f8f3296bb002c0048eeb0376004c3a28f0d10fa2c9c42d8f231d4a1d6478c8b5c9d4b3bac175800b00123cac4438ea50376004c786887d164e216c6ee82b50e8e217c58388710ed2381433f88751e5e0f7c1f0876d0dc625c4799c49d0e76181c798c1a11b8d3cbe7868f2d8ee221f2795cf0d1e53296443e4f239e1a21f43b8800b00123bac0dd80131e1a21f4593885b1e461abc43a867f1bba0ad442f83df07c23ca437189710f9a127439d86070c0a10f40d087aa9e533c34793c76d10f93c8e00580090376004c786887d164e216c1758eeb0e8a1d8c3b08ea51e3221b433a83cf14c93c361918eeb001600240dd80130e8a013c00d80191e1a19fc31388750d02216c78f8f230ec23c6433a867b0e063c961b7821e9e33002c0288f189e473c7c17580090e8a1dec33b836f059d3c8608488649e3f3bac3a2800b00a21d8c3b4877b0cea3c6628e85a309d93c3600580090376004c15a885f1e3e0f0417a8caf10da3c64786841702c2052c1cc8cf49e3332bc436800b00120ad40dd8013051a266c0c18f189e3f3c7c005800905d606ec00987410f161b4c38b82811e463c9479088869e4b002c00482b5133606ec009828d1e313c867908eea9e473bac00580090306221c790cea508613c7e775879510da060c15a800b001206ec0098eeb0f2a21b47868ddd10be3c7c14685350a5e0e6420b83c31e420f340c2883912e21f3417282e30fce1f5c05c819d023e14f43d5859908761572790c00b0012216402182eb1dd6377415a885f002e00542ea80eb1e0e2cdc2c3858510ca036408589710f9a163441588710aba10e417187ab033e11c278fc2b5001600240dd80131dd61e544368f0d1e33002c00481bb00260ad442f852f0a6633d455a80d91d113c361438c690e2d3bae005800911023bac3a84ddd801600246ee81bb00263c3444182c910d60ad43a38f1910da0e2473982e510ca02bc4448bef1e3b163478dc53510dd3c6600580091e1a220c2a38587018e032c4328f1786863aa278ac009001606ec0098f1396ae21f2788c9f310ed377618d833710ca005c00a8109018e3772787c1cb07e20c3a786c0d71bb93c2e5b888809d7f002c004863f1d7d3c263a3801b002e15fc00580090e8a0064313867f0eb23bb277ec0d7011d3bae00580090376004c3a28eb1803600647584edb83520d5e1cc82e28377002c00481bb1dd622043cc886d06ae3b6c43e4ef591060f24164883a9dd70d5c43e87510eaa08ec77a8eea9dd3265c4b88a5b87be31a43b74a3d843a19da1abc1bb0f2e21b4004800b0f262a3444041bb9dd221f4004800b0376220477e887514b61d043c5878902ea0d5c43687451e12174c03a8bf104ea21ac1c68753147a33b2784c0090016220415a87471072173c2a18f0310e1) (ReplayFast.packedGroup 6 0x3402199c05104d3061443640c984ee0e12028c86900a221f4199800b001209a442280c910ea006c0058009003206fc581885b0be6189c3538ec481930d440058009019222041d685171032069c19182b708220b9c171814d074e08ec5b1459f90521edc01980b508dd145e004800b1102069c19182b710be0b9c1718c0519ca368439a85e70bca264403f80af00fa222473a8d210f9220e43b685170b3d33960a6800900162204208867f04760e9c40f87c50d2a21e43cc87628193069c19182b706a2104473f82e705c60e9409f8997156a1f0440987e5105a30146c280b5014e047c06487351b421824349843d08de33944cd82949b0b069c1918e7f056e0b8c1d287510d3a1f043ec82e710be361405c807d1cea37d26c2cd850bf9312e1ef877081930adc42f873b1cf617944c880c918953b3613982209d7f0e8c7174eaf87c2033417a426984d2014443e88691d5e0c8c15b885f0eaa1d446038c0514520e8c33f830510ea1a747744eaf8036002c004801900262dc443a8a870ea2216c33f85578be6189a182c01b003218f4314426990d20ccc028887d00160024440855710a60024005888106a210441348889060a2cda690c01b002e339e2e08b078a9a15fa182c00b001214e458385c1060909a619182b7016a2a241738a95180a08dc5148269103206041d3426990be35f43e4818903160f7c4cd8c6904d120761d387b31039155e1a38017002a155c0844c25893e299e4e28b4494771e64533455786660eb44348323056e06ec00480c705ea0f041bf816b01d50cce434805110fa297c435413f8d3a1d42028c869009e002c004813f06660144440855707820fbc1fb83f9043e01d4004800b0ba620e42a1851d10d60e4c612885b147619e2612c2bf10be2a0a411c39315e1173e21d84d28b5f0e4c61145578012002c0288881066606ec0268aa71076155c6738aab06fd155e19980090016014444088690aae1ddc3cb8013154e20ec2e785390376005c00a85af06720dfc59b84251e41173e0dd800b00122a1c42d8a4b16e221d22abc009001601444408869027e0ccc0dd801b002e1e2c39f82b7154e20ec2ab85d50ba601d412a8eaf0a761d5444483870afe16941bf45578012002c440885f1072173c2a188710e763c0c690405190d20c8c434813f0666002419c87950016014429c873f0f160fdc1fc80750ba6155c7668017002a208c3b285650215208e00b801508320422028c009001621a4028885301a2006c00b800b00122cdc5a28ebe80a300240058869056e1e54199813f0036005c41183c10f161cf466b8339184a014403a82551e0a3aba75fc5431e013abe15b885f0b0e161406c80d70daf383c74b40518012002c15b879510be013400b801500a205742ea86d7021604242c38585153e0d1c06b8859108a16342e68765070e0eb4171886b03323c2a612c795009a006c00a800b00a200242e988390a862a7c42c84c10b1a17343b283ad19be3c42411c2b710be005400c82f305ea06d40e381bf038a036406b8e9710ce16141a381f90dae151414e80750a1a25d2199c13f10d2005c00a8009056e0ccc3c783c107f203ac19182f305ea06fc068886710ca0d1c08443e58e7e1e22199c00900160adc3b584110f2a1e5c440801306460ccc55387910e7e208c5f783e501a23c7443243e590be0bd40b183e514aa128461248238012002c44088710a762a544118caf81b2161a199c00b00121e5444083ef154e21aa09fc869066632bc19182b707f20574369885f009a014475f88711dd63b6409f85cd152a26942ea8865188a3c5475781769e2b31140ae885f002e0054005800902d604d4084886b068e21140df863914463c2e1ea8e96827f002c00483f900e210440dd804d1e1622043b08765075a3c5478b813f0b0e1cec06385df02ee1e043a44f178baa16d278ac00b00a2198c2774f0b82ba2a544114ed983761dd476c4eeb87f206ec026800b00a2002439f85570baa1e343ca8797110217440098aa7150e20ec42d81350b7219c41c24ebf8da6005c00a8b370b0e21940638ebf02153b663a485df0e753afe59b88650b1a315c4374eaf818e39d474b85889047301c3aa8751047637ea1f2c85f1cea0bd43e187c9104638ec1f24ea9893621ba657c8690da60ccc0ae87350a8e15143188633094225d236bc00b0012175418243338da60ccc37f870304e209ec36b800b0012004c43488770bd200540058009003214d45a788590c66219c75f81fc8daf21a419986ff0e0621dc62d88750016002436b8012866721a402780750dfa149428f8701044232bc1998c5b10ed3a961d6837c866721dc005800900260ccc3ca8a8711010cce0dd804f009a006c028800900320ccc09c83ef0f1a0df439e83ad0d9a189a657c0750e0221dc00580090dfa004c43a86d710d2316e15b89f28daf14e400d80170016002429d8543111220e42bf85c11e150cce29c800b001216f4182c543107106ee00580090376004c3a2801b00320c14433833310ea189431f8f1a8667002c00486d711060b244358caf10da2b040dd801303520ccc143885f03063cca199c00900161b5c44182c910d632bc4368389066206ec009885f082e060c1994305995e21b4182800b00121b5c44182c910d606ec0098745003600641478a1b0e2e316c43a4caf9d4a)) (q (ReplayFast.packedGroup 6 0x278a790c1b514692eb642f82bd05762642438c7630f2a007a00bcbad10e2370c4368017002a0614790459f809a21d4232846d034e217c05a859f1a7608d40ef4f37809a21d40d3885f05ce355c05a8d3a9e6b0a1c67a4f2f8e722a52796c3ff0f153ca62f086329de70f4c4cc4bad801600245d6826910a53bb63c9878c975b005c00a8113002e00542c68bad10dd2f7e776800b00123bcc444831b066e219419a8867009a21d400a80190bc23ca42c68bdf10de0aa45644f2986360cdc4328017002a044a534c74b14d12f7e02688750bc2005400c858d10de190c24d8bdf03fd3c4e37c86749de73bcc169c73905a6157a77fc0511df70f041fa8f2c9de7013468088749de314ec2c44eed866221b2772c5eb0bda1eaa768c5b51d63149433a4e4d8e02174c3c84d4382c61dc2435c7910e3a1e32405c3ff0f210ce618c834301c90c1613c81cc83af09ec0e6408d82d6039203ac1b5063101360058009009a211419a80510376006c00a801903ae21b403a8013011a19fc31386290bbe1cf42f9864910ee1b543188633092206d4260833906220c64080834e811b002c004804d108a075c436807500260a3c04687170daa216c7268ee4811b075c436800b00120134422807500260a3c1ce88811c9a0c1203ac1d710da002c004801b003201d4313867f0d72202a03ac00b0012013442283350bbe075c436805110be3ac443e8d4307820ffc202840710d601d41c48ac105720d8c2868361082e066439d808d02be095c2a289729d6317cc77f4ea9857a1cea6a1c00b00123aa43c98d43073a2202754c73d00a206ec3c5878d1da21bfc0b98d55839a0c626a1c00b00121e4c580c7551101202e4bc8880867301441e0876f10fa0ffc435838916022b020ebc01b0032075c43c83391016177c3188d430c5218ec7544d4380160024778480b801600240eb887900363bca19cc1d710f2014400d80190da6202c313862506721c8443b86e710fa1d2c6a1480b8da6014439e85f310ee1b9c43e83338f2e350a0ebc00b0012006c00c81d70daa3bea0ebc0511e260fd40058009009a211419a8eb10376202c6c482b91dda177c2f986310c661cec43b81b508860c4418c8343018e214c0eb8333110232d45ca41d78e2e195c0eb84f301ea020c6aa4eed90163c4c0058009009a21146cf805107ea3ac40dd801b0032189c33f8717050a328c4408e4d10ee1d242f48f2e90173c4c0058009009a211419a8d9f00a20fd475881bb10763ca438b828b050a202c3a48f2f0bd2216c7268eec9e5f14e402881bb10be002431886330e7606d415e831106320d0c072815d1d2d202e6cf80510376217c00580090bbe17cc318863310ee06d40eb86590cae0c4418c825f08820d0c063880b0f56214c05380f49e53002c004867f066622043ca8c389e4f0e1c1d68be710d53ac602887dd8e963c4a026c0510036002c0048019009a221c1a08eb100261f7431f886f19123bee42d85f31c9a3bec3134eb180a20d0431e8ed69a870fd43c547dd8036005400c86290c4a080c33f85f305020c1643b804f8daa1c5a026c331001600243ee8387073a0e641cd83891102393443b85e9009e004c36a804d0c65013e35c8304809b002c00488770bd220ec028885f009a18c40278eb1000a064432c8d430cc219fc55a8515060a20cc3e4801309a605742ca813b16ae28bc43e4eb183a601441758eb11e3f1ffc0e4404f80a206ec027825504c608843b78e8310f93ac63fb899704be350a3eec00b0012074c2fd805105d6217c00d80191d6219fc3138629060a177c2f9863f002621dc43786870daa18c431984951dce3b540e487ff0fba1e9c0d582bd05c53b561318ed49dcf064c0c482e2930b26140e44ed584b2105a758c00b0012074c02882eb002a006475880130ea6220472688770daa17a438b86570cb218cc1408287051a06440da81c903f22004279834510161f044298acb04bd38262f98e089d63002c0048ee7060921a616188198a821cea2c0c49b0a6d0ce600d80191da90cce00580090d061a4c758885b0be621d20e0c53d0abd0146028886d10d23ca41998865002e00540e0810b038200240058f27111216040288f1f0782013c026833910320efc3ae878d0e7e2fba793cb4503820ccc4328017002a3c7278fc8690666219415b805110da0c7400b801505ea3c76063810a9aaf0e646ab41c190d20144436831d056e070478dc3cb038e0bca78cc40106f93c5674b85849e230e6417186d78462105a0e0c1c100a221b443482b710e214ec6e8885f168a035c36b85849e1702bc04741c190d20144436831d1ba20ccc43282b70b1a21bc0e083cb1e16151c06b8bae9e17217c785852d12e13c2e2ac87d70306104c24bc0b905c90706028886d03060702249c3490211070643482b700a221b418e82f501ae0bcc2ac8dd110be002c0048f0b073a0e644408d211072150c2988585132e1f0424b849312e207043d54f0b90d20adc028886d063a0bd406b8dd10666217c1728417133602e43ea852d0f913c1637b87a09e030adc575c31d15d53bae10e83848ff31fe40d54ee984e619da76cc21d08020e126fac2210705374615b831d079a361606c82f49a63068c6e84ce5873634c240cc869056e0144436831d0376002c00480c701d605ac17a817107860dfc41d4517856e) (ReplayFast.packedGroup 6 0x2403689870d5e1b0c277882714161d7c3a38f451e92120c2bf814f0b76336a7a4c859130e1ae400986af1e8f322442d4f4580121d7c4c386c300da1abc277885b0e8e16d441c85431e870ad44f94f2180121d1c3af89870cfe01b44138f210a8620e42db85b50a0613bc4bf814f1e4f3bec2bf4f21801217ec3a3875f130e209c7908f2712fe1ad42448f3f8afe15dc79cc0c10b253c9e15a8f269e6f140c2774f21856a3c84793cd3510b53c863a3875f130e19fc7908f259df615da790c009104e261c4bf81410e8e1d7c33f82b5003a163442983371df615fc052814f03760b9c2db81a910722e442c280cb093e264477fc53315693bee22d8e518bc218126bbc2510e8e1b2c606847f17df15dc2bf8a838b1a030a3afc009130e0ad441387590ebe30042e085cb1b221b1441c885b1dde21224c3c0091506004c5f785c90b8220e44138c01044e00a40168027003a150c66d8b910a6a21640b089871a42214c0c28181166e221c67a888305922e5441d8e5110b934862c6810a97df002403587691dba34843b08bef110e2a0c00987470e8a01b46bb857f08b63bd433d885b15ca21242418c8910b13bd627f84ec9dbb090c7924ed784920aba690c00900d21da4690876117de221c5418747104e1e7c3bf8d770afe15ec76b80090e8e0ebc1b883b10b7613fc02c4ed780120ad41c3888706620b8c0cb82cf17fa327400a87450b1a0d1424486490c4535de1c382b5014a0cc41724bef8012107421283ad19392a0e5418b0b17dd34863a385b7139e310e0a8813897df00244138a09110e21743b883cf1de92a0e00488271412221c00e8c010b82089c41c8a83161e21742a1859b0b2e1dc4514816709e60f440a18998950700244138c011412221c1d7883b1506294c42e4a83801201b42e485c109da1d144138c01048619ec42d83af10760e1c00488390e820ad400e8cdb0a863bb41e08a8297bf08941294bad8d2627824c3c1570b9a15d42b884c090fb090410f487986462da243bca5f107521d62368465130d21be2e0854d10db1da461e857e90bf27ac24f84d7088d1f762f0885f0fba219c43647dd93c222343ee486d9ad225c40ec8235132d219e0de8dc10c652196067858690bf06943eec19b1311167e29d8561034e06ec23282e705d21cdc15e8f070c0e1eac11d87c084d300240158029056a0adc15c8883107609763a58be28377068415d82e680a30fd4026c341061d006e05a8f38802f1e4c3c54015830a214a005c39903520ba2004c0090016005c0288015068a214c0dd8268802b013429c800b001206ec00b801b002a161454f849110b20974444859f10ca1634260459f81da0d3a026c25d0012002c4448845037621b400b8bdf009a21d43ee88391a4222042cf80ed034e2d8c1ce869d0d3e0ba41718c07057a37923eec00b0012150c54f885917de16341a7459f869e005a12ec04d10ea002c0048845037621b42f08bdf1b42069c12e8de913c6167a144c289034a07622cfc4fd08ca167c5d68f3684bb013443a81a716c637a417482e704760e6c026887509fa11945d68ab48377013443a800b0012005c02885e117be0d044228da1034e0d0c429825d10fa06ec3ee8838837701441fa874b009a21d40058009037617545ca878d11021e5c75c41bb80a20fd43a5800b0012211402688750bc206ec0728319036a075c31981d90f161c4c3cb88788fbb01441fa874b009a21d42f085431cf61cec15e8587019e01440dd885f0b0e16140638e97063209540e6425d809a21d40058009002e01441a1885310be1dc43b6826704ba20e42a18b911cf6161406780cb1d2d09760058009002e0144208834310a60d045ef8a291a86013443a800b001217844228da1034e0144175885f00321f7412e86330ede06f452b425d8dba09723eec04d10ea002c004823b1cfe0ba444080b51e7d097642f86f312e2201c373804d10ea069c6f484fd1aee1a8c058c3a501620ba200cc76b003d005e0288efb0e9621f450c800b0012014477d804d10ea1d2c43e80170032097443c8799110239fc09f8edc84bb01443ee8efa8033002c00480511df61d2c43e801717be0974440886f10ce0064762486f809a21d40d38b630cfe3c9c3b1425d801600240288efb009a21d43a5887d0e7a005c5ab8879003221145b1825d0cfe031c43b830e8033013443a801500323b5c154886f1e4207e212ec0511df61d2c43e801708222f7c6218b5704b9310e77d80510e96310c43e4877836a3ba458188769df7013443a81bb002e014477f887d07ea3bec2f08311036a0c4c51984911e8618ca76bc6411dad3d0e369801b002a002c0048dc311121e44260858d19693bfe77d80170016002477f8f430c823b1277fc00b0012013443a8f4500262dc477f4f45801600247a288449dd33ba40e64f458e1e3bfc00b841117be01440dd800b00123d1441d83e9062206d412ec04d10ea069c09f8e7f180e07643e28815052a097412d876e9e8b3bfc026887517be323277fc00b00123bfc4404f43809a21d400a800b001200640ff8ed7036a304c0094f419402004a77fc0090016005c02881bb1dfe0c4c0638b91168a20e479fcd2111113cf610f86769dd309ec7744f3b885e10ac393879a9df7005c02881bb1e76031c77d4f3b981621ba77dcefb06253ce60d38ba70e6e))) (q (q (ReplayFast.packedGroup 6 0xb5c3aa4b1980c601940338743155a012c56185f30bea13bc2da8d250a86209c0248221118a1d3c3a280471afe22fc4f98acf0afe024c15b82b9116e22e41c2838307d20efa567c5f3118a177c24188bd0936322431888c70da63e92561c04911862c642fb882700f62b3c18d8c8715863ebc45f813f16f534ee15c8e7696f72c3405a8e7f161a02dc29d887f1ee611ac232887516f634ec45a4f73816e177c43f86050c121a4c7b94faf80ce019403180491632321c56188c3159e0c6c73f85f7104e01ec55687430afe029404981bb1502349409f85430b0a21fc24f8fad9322301c55a4fab8bbe21fc31886330936150c4f6849f117a21943208d6911692b0e46185df00f201dc025845b1f2e181430484b70cfe1a4c0d388c7116a2b0c3964bad8eda232a5bdc5df00f201dc5d6860713c6231c33f88bd0c82130c594872c959f230c2fb882700f619343a287430e7a177c0328049190e1d44349869d0d3e231c56788b5039a0cd464681a70c12219c22d8c0716f610e42328637117e06fc2bf88b701220c525bdc7c110fe2dec7d4c1b90f552dee43f87c1156a1eac3e882bb042a0652567c5df159d2c6646185df118a18d458c4aad955a2dea7d3c7450e7a0d041894fa580f2012c7cb86110c2a1cb2556ca9115592dce05e8592955b2dcc4638aad0f5b1e5c3d64aad80f20194024872f0dee1e1c46287510eaa1a241c388c308622ab45e24fa38292391672285369f43210429b4f9f8a6a22f25b9ca87118a17cc5b94f9d8cda16d27cdc44f09193e6609b85ba970701e433f868917053e5e2278488954b01e45524f4b889e3d2a7cac43307de0ef27c7c10b1cd715ec04e80ea9c9f0e741724e0b859232dc3a48551104d308615d8e0a974f0f7c7274b9f8226044404880ea95370cd45d3456d80ee15b45af88bd153622fc29d85850922131c31d8b57118d2d7e43f807909362a7c2c58c1b0e6a151c2a286d30dba1b9c37887710c6e231c46281690d4e35a45cf872c8adb230c2b682071b5a232254dcb530c76120c4638b810dba306a2b6c8c30bc201dc7c788b3153615b4610857b014a2d7c0638111063606ec7ca849f093612845c088bd08b62d4c30481a7116a0d147c489c5116d2d7e2f080790b161db45c086d30dba116c5af88c68adb01dc29c8f49153e161c5c088bd018e15b46904c218bc239ac30481970bc21dac03c80770342069c45a8f95093622f45a98641118e1e7c609834718413e5643f85850b1618dc60d85470a8a099437887710f563e4e0b487cc9f1f03b4461876b00ca018c03385dd15363e3c7ca845b170216142a18f929f2b03b42f0806500c6019c3048f911f2734947008a809f23178443f85430ee22e443b6873b0b0a099c06780cb031a3a5a7c7ce950af536b643f8c070ea21db451487710d3e1a743798dac9f1b131c74884c89f17116c5c04f899466126c45e8c130c82231a7c3c6b108f619d429184589f0b0aa43954f83876a25fa7c0c6810cad325639c8c949a1725b46854f7f862a0c1418948578f6a215a7bec2cd11053dee200821d0e063de63c88f778e7a19da7bac74106fe0e140ac824300b13af660d85850b161bc439a85450a8e3af27b9c23905b2011455a873b109e17fc0c786a10bde26427b8c5550aa6220a7b7c50902b201627b6c2c50e753dae3b6855d08da11ac73487711452059c1338c3e9ed30ebc3b14f678eca1d841d88a2695ff1a7457f4f658a6214b40a589989ec722dc006800f11053d862fa88829ebf1e647aec2a90e653d6e43482c10f553d66022884f0d413ab62a68ead1501202626a88090fd53d5e459800f001a214a7aac2b7063a0bca7a9c7470e7e0c4418a817101c93d4625b8a7888330e1c1e0807900ee0eb420c83f5117222dc5f68be705e6065c0d381b503f222d27a7c28d1331387621c8e1c9e9314e42c24e958aa2153c4134517830a22cc1a28517116d00260048e949cdf00247374a0b8012282a74ec0091d3936460048d909a5300246944a5d8012297218bc009062d36f60048dbc9a4f00246934a6f801229ba6c9c0091b25362e0048d8a99c700246714d158012345232ac0090ca901ae004806a9977002465d4ce180123382645c009191501a60048068805300240144c9d80123272036c00900d900ae004802a805b00240164c0180123002364c0090d9130660048c18986f002461b4a7f801229fa513c009144d28260048a0894e700245394a038012280a53ac00914e9268e00489a293a700244e949d78012275a02cc00900b12676004899c92ff00244bf49a1801226826bbc53b16a1336e3a385bb0f4a16f24c3c97911751d7e0ac815307011afe75b8b0c8853002466d8849005a35dc21489870cfe009c77d84c2885300243af86bf0eca261c66d802b1aee212433f806b004e27840cb8f4900a62d8c42281fd03fe1c9421482ae9e93002442c8987104e289c790c53500251afe00487470ebe261c66d8f4b0afe216441386bf02aa004c4bf8f469aef00247a48cdb0ebe261c3a388271e421d947a784b70afe2fa40aa897f1aed3d3e3af8f210eca336c4c388270d7e190a7a6c15501853d2e28384888d7f1d1c35f8be9091215fa790c0091e92336c42489870e42004c7908cbb0f2a221c321858d00293d264c387470ebe15dc66d845b10923d1633f8e5099b7) (ReplayFast.packedGroup 6 0x266c60a4b758bf6081c14488bb08421d92582c3ad159222dc15b807908560f044da4ac980f20d041f4842a836f06dc45f82890a762d143b8876d142e3404176816904ce0ae47de456d8cfe36820dbc5fb00f201dc024856d0b1a22f40db831b066a22d45ba8b050bce321c5644b758a8e2a7a582c1b7063615b42c688bd16ce0a2445d887f13221e9c2968b7511921dc443f8079078237f4582842a96eb39fc71a41b78ada163445e8b671f1206dc6ed8b75116d3e2643f8739057a0aec3b8876d142e161c3d582671f252dd614488bb0ed617ec03c8fd91f1222d400f81a711720b8c1f48b749fb301246434f8980f201dc10181f9036a3e226edc1b7051222ec03c8077056e376c0cb81a7116a07e40da82f305ee0f04063842b1f9f30f40844ddb856e01e403b887905ce0e1c052842b173204220dbc56d0b1a22f45b3855901da0a2445d887f068e0d0c45a88b7034e0adc43c82e7029a377c05c87d50fae26440db82f307c2376a73ec3951cf93f2e22d8604905f20bc40a4af38bf6081c57942898ed610443b686d30dce231436e88c71f9e1bcc3788fcb05d615b47ec82888b0321fc3e687b50fc2210c2c08de0851321fc0c1818502fa1f343e487e1156a3784317849b117a190445a833b05113f6643f818502fa22cc3e687e11bc2126c45e858d117e3f5e29d8d089fab0f4c3b84fd38d2e2ad2413c5550aa6209a7e8cc8704053f3e03c87310e5a1aa43ce4fcd8d521d827e5ca59116d3f260c486069f8f07440fc4995932a0a4a7e2c39d1f870adc1724fc18d0625e27dfce3105c9327e23e8c9e9f7b21fc52b4acd843e2b327ddcb9d01c93ee63b88fb782d2161a1d0c3a10ea93ed603b80470226044404880c49e9f0a1c7a74fb38d360a3438b4f1d839a0c3a50ac3ff14292e0603b8b81161a16240528f1c9f63188431381f10c913ebe2358b2a9f5702940844fa59e0611c27cec3c114c93e462a98748937315544dc4a2d87a228b2531c75108b6298a7c5c38d0ea52f1627585b496330adc1794acd8e1619da556c01101852a862f486589513322445e4a43869e0c4a4e5c337151202d4521486f90de22fc29d8aa100ce2b14556886f117e14ec0258f9b00ee130c59c89ca958b114c25449cb955a230c4e588c90e8a1cf458c831b159a0c5418981b5060a19044638c1311962db45624b1996322f144e588c9155a081c33f8769070e230c43788bf0a761d1439e85df10fe3e2c3048be710f20ba42368465117239ec45b80b7015e1eac1d683190f8222ec1e08235846a105a7c5caad118621bc45f860316552f1655688c310de22fc2ef887f0c0a2e5e35f89e09633177c55688c310de22fc4e588c9040e1d1439e887f00ca06d431981cd03a219040f48f89118e0c4c4658bb507820fd42fb88bb104e3c2403d8b1916a7278443a8604963319fc3898769070e105a437caad1186272c46482070e8a1d0c39e85df00ee012c437845b089e3e5c58c857b014a209c04880bd11660cdc30286090cfe069c3b488b5070e0b9415c82b7117222dc5a984c70ada232c1ff8b87863207a41894b53955a230c43785df08b618240d388b50092321c0258f9700f201dc24884b1146606d40fe4b19955a21bc22d88c30bbe2c6431a86089633012c556886f1f2e163445984b708b6230c4e588c9040e1d0c2ef807900ca018c03386050c1219fc58c88cb0bba2d5c7c888c71a4a3e743964b19939623245568207118621bc22d85df0c0a19fc3b0804b1f2e16344598ad98f2a2b9a437c9cb11922ab410388c30e8601dc033857f0aee2b642fb886f163212a42614b199396232455682070e8615fc461857715b217dc5b9882690df018c032806710de34944e588c9155a081c3a1857f118615dc56c85f7104e02f44598337014a06ec03d887f1632150c4328b9101a2161445b8e9716a62ccc7d586f311952d4e4e588c9118e2d5c5cb88ca963321bc03180670bb121be4e588c9155a081c3a1857f118615dc56c85f7104e02f44598337012616ec333886f0ed20ae445c83ad15cd2c262e0835c956f01dc24184c2955b17d403384a9139623242f98aad156e231c4628077191222f4261845b09062b3e59588be956f01e403280670d721cb439987930e192ab62f988c5139623242ef80790c1e2ab4463863b117a126c3188b090da6232c3c9872e955b17d4413807b0be623142fd89cb1192177c43f86d50c622ab41ae8c89093e170445e88bf165618fc2998471116a20a46cf8990955b177c2f988c50daa18c455688b50c7e2ada556c9cb1192183c3b483870ec2177c2f988c50daa18cc0da86310bea209c03d87450e7a21fc5a78d9f037a22dc5ff88bb051e0cec20b81631d2d2aa65ab88ca93972ab41ae87a500ce012c4e588c30be617d44138b8f1551272e6d688cb13961d42561c1370705272e556874f0d26231c5c189cb0f2e2f12556c04b0e862b0c55688bf0aee2b3c7cb88c308b6177c30486050d26231c5a981a7170d2b3e3a18acf0aed2ab658c80a50abe2c6455685590e86019403180670a7a349441085b696332c644598ac30e8615ec54c88be96332b0c3a1857b117e01dc08580c70a7616247c58b2a95872ab43a1806500c6019c0258ac30be617d427788270b6a349458c88b31f4a22fc05e8acf0afd3e962a185f3118a3dce2af89f316f7)) (q (ReplayFast.packedGroup 6 0x1efc595845b0a76156403b8b811d462c942c747bf812e230c31f8a888f5b2c3405b8b2b153222cc29d8097118601e420887950a2e22e415c873b0f5a0e1c1c78763086a10c435c83430782231c45b8d0d05e91eb615c845b012e230c43782e3032e189c2b3c6af16f9145e3ca83ad154910661de842a840f11f42bf41b7857227ca0bfce9b0f8103e61648a4a81531bbc3df4097836e232c10388b70e9603e40bf84190f26231c05488b310de01dc032806300ce025c08480c7176a2e4469285170e9227f45e584eb19b5145e031806500ce02a445980f900ee025c08480c71722209c6924097836e232c0bf84190f2a22ec033806500c60cc410388b70e9603e405488b310de01dc05285670e92025c28b854d022234942ffc0c71721159e15a82c916860b9228bc567012d081e0db88cb02fe10643ca88bb040e0f0c45c83c10a2e22d419482eb01f202a4459807700c60adc0d3887905ce0e1c0528109173a03aa103c517116a06dc465817f08321e5445d832901f202a44598077056e069c1034517836e232c0bf84190f2a22ec1948517036a2c640db88cb02fe10643ca88bb079a0f2c28b81b5065203e43c988c7015222cc43f8077056e0bdc0638109014a002c172839b19e9145e07c85fb00f201dc0248c8703f1081e17a80c7137a042207cc1b7119605fc20c8795117602a4459807900ee0c6c07c88b9040e22dc15f83c305e60bd40da80c70bfe22d45608389032e0b940fe80a50216145c0bf81b7119610643c980a9116617ec45f858d0c8517fe0e98348840f02a44598345143622d207cc31b036e232c0bf84190f2a22ec3c988c7015222cc032806300ce081c45b874b068a0b241ff88b5034e0a3c0ec81b50632031c07c8101172234947138b46840f081c45f81b7119605fc20c879505d60d2428bc1b7119605fc20c87950a2e22ea103c1b7119605fc20c82eb056e0c6c3c988c70bf6081c05488b30bfe0e1c60f87ad0b1a3e7a3d6c07700c63e3a2ffc4190bf6081c3b4867f0bfe10642fd8207015222cc0838e951e4d17fe024817f036e232c20c8793009617ec10387690d9602a4459886f0bfe1de43be8e950aee15ec3a480bd06ea10a4225867c8bff17ec20c82070ed217fc3a3854d167e0dfa2ffc4190bf619fc1038f24883305fc05488b3119217fc38786930f421eb41a384188f5b05fc2ff870f0f42232434981b7119601e43d683ef188d1eb62ff88c90d26328c45c46358b1a15ea2ffc8c9118e06dc46587ad02ff17fc4648ae7130e06dc4658a97119202a44598635068e05fc45a463580f201240238f95086905fe57381b7119632340bf45ff966622f42ff88b50bf6081c3b087650cfe0e1c5e045ff80c617ec10380a9116601dc58f8347068a22dc15b8c150bfe22fc2c68e6b1a4117fe0db88cb152e18d446382b7117617ec103887f19ca31843b3838710f20b940d481a11b5a1a542ff8ab51afa1cea630c2b719ca19fc6308dad90fe02bc5ba846d08ca21d443c860707323b0a630cce510fe06ec0058db6982b06dc4658a970bf6081c0528db305c92c7e0db88cb152e18d460a8c61163e06dc4658b6d0e9617ec103886f0092011c02587610eca1b2c70583b698c30294032807900ee22dc15b82e7032e3f1a60ac0a9116601dc4ef8113018e16345a34bc1836e232c54b81a71d0d2e0e15b8fbe966718d458ec535118d18d60db88cb166623142f185fb040e1d8433f86350c0d2c5663084c095cf06dc46586931706231a4e5c7c90eaf128460440a98eae232405488c7036e232c4e58b830f2e2b9a4e5c9cb118d2b6637b879707de1e2a4e5cca30ea622e41c3839d11761e5c55247578152231c2fd8207036e232c59987930ec219fc58a441996c622d2054c5350a6602a20bfc75711720e1c55240a982fe232419b8c071cfe17843498605008a20c420c80a90c62205e21c846e883305fc4648c071cfe2ad443f86e10dbe05ec3e4417f836e232c0bf833d17ca22ea0bfc1b7119617ec1038ad902fe1b4c4e585e10c0a116c57381b7119617ec10387950eca0e1c1d6841911721e2c15c873f1f7d05fe4e585590bc23ca43188533163a2d8c4f086050e2e06a421c853504b211bc4188817008a05fc1484b1d836e232c2fd820715b319fc56c8760939722fc5e086d3015219fc4e540a99e521c5c29782590151272e2fd8207163a02d44e5860305d12f0645f80b5182a2f0445e4c159b5a178407680771bb6181422d8c149bb717ec076886f00ee19fc34088c50cea0eec60a4dad98c222fa054c0b5037621fc4f081a902f602a2630c53b13e930562c884c096eb31842ae4ae38bce3f2253ecae303910a261fa8a7c836f1dac0db801f117222d414488bb0bf62d8c33f8dad1192081c579c3ad0ed106de14488bb036e2bcc45b8b75154e23225bac34100f21dc43b683c10dba10cc3cc88c695e7297c0dbc8b9145206dc4598af3119239fc603887f0ea21a744cb8b0502f625c2582c6f30ede098c7944af383a606dc4598337051222ec2fd8079040e0eb456488b7056e3abc5828b7508621e644638ddb014a02d405388bf15e614bc7c48717182a06a411982e29f130adc0db88b3066e3abc43f8c691d2a25c42bf849d1f95376e15b81b711660cdc757828910fe0b9c17281a915e614bc60a871718d2052c67a4c1590fe) (ReplayFast.packedGroup 6 0x136626c8f8690df113c64f48278bc63e02197c32f1aad1efe2928cde8b030d04787456788763a0220cc2c91d050d762fa889a82ff09cc10f40978c2a3d2a046c047001a003c44340798132023203bc0bd0145012e0238a2a809300cc0ef40478096011c0c288b2808f012c04b88c30b0222f4023863b118e18fc45a828f130e21bc0248077117e120c0324077812e230c2c088bd008e012c31d88c70c7e22d4147898710de012403b84b700c901de03b8079014a370c08540798a76160445e80770ac2116c58a4065835e189a023c04b066222dc0bf804b0b0222f404b88c310de011c45f8ab7083212443df899f118e23145608b271e9222e446582c900c71d2c3a44047916e05fc03b804910fe018c463804705d2029405a88b31b8604241a281ae80c7018c46480790f7e1ccc39687931571011e387804700c62324025838702fe10443a585671631011e0bf804b00ca0e2445c82c910de018c4648749070e025c4618049008e209c1ae8b3d1c0a088243fc097118621bc43f48bb82d22d1245bc0971186160445e886f032e189424188bf10ff188c2b3c67f0acd05fe0bf88bf0a2e160445e817f117e14ec03b89f5098505fe02588b7063a0adc03188c90b0222f404b88c310de120c55b8b090c4a12440cb8f491c620b9a033c45b0ac5018e546804b9176160445e8097118621bc024804b00c622d431f8067117e120c5e18ab70b1a1064312849111661efc4cf8197066e231c46286cd16122c9c7a488cb0afe1e540528a5080cf025c4618581117a018c45a863f1176019c464817f118e21fc5f28aa890ff22ec03188b5012e230c2c088bd0c7e019c464817f118e21fc03c8077137a22dc1a08b6d0402232c0da86dd0c662a9631c84ad8e6a12b24dec0971186160445e863f10de01e403b89bd032e080c312834708b6284445949bd856e160445e80790f4a0b9c17188b3014a0e1c1a389df173210aa033c0971186160445e863f00f201dc3a8867f00ce26f445b82b7154a22cc1a382030402065c0da82e7014a31444ef4aa5812e230c05a8b550ac6065c22d8628937b2a9c45c8aab1591019e55388b915562aba031c06300ce23243a8867f083222fc0e9809711862c8428b86288f4b3cbc5aa44198b0222f404b88c310de372a033c063066a074c45d8581117a025c461886f02fe231c03388b9003e1e5420c8483161218943b281971cb1106619a81d3003e106433f8567117d145e22d8b2a8833025c461886f0c4226f44fd417f80f21efc3cc873280cf22ec28b870f1196018c0e98097118621bc03280670e162c9c462899f1af1018e2c088bd012e230c31d88c7155210642c088bd066a074c45d887f00f201dc03188b7069a06fc15b82f705e6031c1e0816902fe23243ca8517086222e41c383d510f20b940cc80a500fa348445f853b1e2905fe04b88c30b0222f431d88c7066a22ec20c8063116e0adc0df82f705e605a443f87510d362a9c34c8a551b3e2d3c603817e80c7025c4618581117a18ec463806500c6074c1fa874b068622cc3d288c90ea21a6c6038aa70d3222e43e082c9154a10940e68fbb06312a9619a887f154a1e2c1c386d31ce6367c3d58acf8bd6127c31847a58e960fd404b88c30b0222f431d806500ce2e543ca87a50ec21e2c4cf87088ccb120c2bf441983a622ec03c80650092011c0e68665159e22dc5b68418959f22ec33280971186160445e863b118e0cd443f807900ee012402381bf056e0bdc17980c7078205a42158433070e1e5417282e311920ef4052807d034606643a8835102121a6452a88b3169e319c2f589888ccb025c4618581117a18ec46381d31196007c36e88b9174201e42158665086526f604b88c30b0222f4241845b008e012c56785d0930f19fc4cf8b6f0e2d1c3618e8b688b03261c3868b1d0f7e01e42c088cb0f3a29843974581893616045a386368b03261c464870d1176025c4618b1d00f21efc59f872d0c7a22d44de845b0936315c25780310a5a1d4427d870f04ca06fc0be8580968f1cd454f4b43900e25c259fcb7f1639261e58e87bf137a116c4c388cb159e2c2a599c1bf1ea92c7e1c3887896331e7c3b14ae182fa2b8254bcd431ec91c3658c88c9163e2a5c3868b33118d1c364648097118601e403280670f321cbc399863d003e1c3445c83ad13ed2cce4648b1f11961b744648bad163f26f422d8acf152e27ea567cb09159d2c6603c87510cfe2c6429a88c70f2e2dfc39740a7814e0b9a58cc98711952b9e44e837c937b26f404b88c310de188454bc7bf133e231c64488c49513227433b499f812e230c33f86af133d10661fa89fd083126f64de8b1c93fb1d2c16483ff062126f63df8097118618f44378b210c4d261e04b8b5f11851efe04b88c30cfe1ae44cf47ad802204e22b3c75111922a6459588b3137a231c3d685671195013e147804e8f5b116c2ac8097118621bc0248b27118a1abc3138987035d159e3a888c9153222cc4de88c71656116c2ac809711861eb445d89fd130e159c3df49fd8ea2232404b88c3116a0a3c38b89fd0d5e2dba4fec6d3012e230c4378627113a19dc5b749bd9656116c29d8559012e230c43786b90c4218ec2c78b808f7f2cac22d8a991166156404b88c3130e1abc35c88c50f7e231a4c3c097118621bc31086270c7e07c42c78fb48f7f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c48c50ab829e04e2854c01f1235429e563893aa14b255c851cb6111e9428615c8a48a13f29244878c89122d427629d8942a13725844ae88f51212426636a90978bd22d3a7edc74b07ea3f6a84aca030ed1424e29d8910a12328044b0508f8ba616e2846d069210d422e4a989332113126c72550878c12331c0d388f0a10b286466450838842107c39750818ee2332283fc92720fb061446d4cc99992259283dc76f20f31b9c4a95071a0e22592825c5d30dfa412a83bc60912b141d63738b6111e141ce47b8b6112b138c67cf8e30a0e323dc4ac8cd31b4141be4ab8bd911e941b631c849b126941ae24d8936a0d317842f48952a0cf2584832c965164e2572831c77120c32cac4a34da392b623cc6d18954a0bf1da43b083ad0f3d41764b0895d1646255a82dc5e30c11416649f894115ca250a82bc5b906da1da282ac961127232244ae50539252247c6448926a0a323f429a8906966724ac4848b3311e9413e15b89b2a09b41246588750a09716d42a6848b0962149a824c96112ba2b944ab50478762016281fd03f208b003c821c00d154e20ea81fc15300aa3b0c81f8fe907de4106546808ca07f054c02a8a191d8540f64ba82f2a07722245ae8f56a07301642718ce0a06f05c40b58384a06b05ac04c80eaa067015402b83bca06318ec6e54bc58aa62f12817c3d507ae25c2816c393123940ae0de90298dd618ca731c1b91cc5409e2358ae91317278c4d2856313161572812c9a307660fa421850238a9a3ab45f585baa04317042a68dbd0ec21abc505815102aa3ab42dd8beb0afd407e37c86fb15714076397872904d608fc31e82aaa0371cf46708c371a150f9e41283e6a0330e3457850178776130a80ac0df069d404e6038ebf1b4d40460b782c9070a317c1218220a01f286c424500d8fca047a805c9fb0eca0ed4505500986860c3a00bc6ff002d401e01d81f8a00b072c18c500383422642800c405080e003a7ffc57d194a030a7fec1cb061d03ee2bf80fb0aed3fee20380e306313fe62038ff781c20c3a7fac68319453fce1a2803d02153fc61f4837e9fdf280c3b34fed84de1cba7f5c1750a4a09f47f4c00d001e21727f3c4eb1a0d3f9634187169fc71edc01a4fe18f421e32157c20103fe091c1574fdf8e021e427eec24705593f6e3d087889fb30e341b14fcb8df63f2614f872c9f8f09b41564fbd843e19e27ddc34314613ed65f8878b0dfa2ae27cfc75508261dc27cac7270e42094a7c7cf8f0b6d3e4e2a68a811f1f16d409784e300b12e361d78b8c867b0cf44698329119d0cf619e832d11f53d4e0158f529f1300e42604f87871a31527c1c3ab075201627c0c7691eeb0ec47b7c3af00b13dae3b287610762282a7b3c3af18013d6e3c98ea29e970ffc4fe879106320d1465a4235847608d236bc2370dad3d263c5878d04ee14940064f2f86f23142793c6f90df60032792cf250bee2112792c6750cf609dc37c8d929e2b02f431a4047808e3e0a787c0471edd3b0e0238f749d47011c7b34009808e0022737c0471cdd282e0238a0a9d3b011c74e4d91808e3642694c0471a5129760238a5c862f011c18b4dbd808e36f2693c0471a4d29be0238a6e9b17011c6c54ce3808e338a68ac0471a291956023865499c3011c670400d808e0032007c047001d30060238c008d93011c3644c19808e306261bc047186d2fa60238be894ff011c53f4a27808e289a504c047141129ce0238a729407011c5014a75808e29d24d1c0471345274e02389d293af011c4eb4039808e00e201dc047007501660238058933b011c4ce497f808e25fa4d0c04713413a7e17182e70c12053427e87c09d2f06a44f0823b05c53a5635486789d07011c2e185bf00b13a061268c869cd71e2c46583189cb32bbc39b82f69c6314ec3b68c07152a28a43b88d4304ce1fc2705c1831c89376e2fa88449b6f011c4bf86769b67011c2a980591346137c2da4dad808e0ec41d7836d00b2268c27185b89b27011c00788449af3054c58a4d6988020df413b879098bf05d462f4d578022123402b8c869a3716fc2dd4d078cf619d413b821e99bf011c006800f1075336e628867899571cf43c18674993f0f0c633c3291761318637b86790f16314613a821e988f011c35c8c1d14b9307e02384831baa18843128ca50a12093c02c4c1589ce0882056c9970f4e02b408b808e97cb1db429e86dd1ed52c560b58b1497c305d45f049878c82261a5f0c16d0b6d2f2e1078d0697870a3420b4bc1806e16425dac0bf01452eb637e8788974308141294b9d85361cba5ccc17101452e0633885bc96ff03740344b7d847e0aaa045c08b023d2dbe126837c96db126c51b4b698a0213ba5afc915034e239259fccab11c525a618e8968967b05c42044b218b7a16d40a98138963b014c2e84b1992321a4c48a4b15813204e2584ca8d12492b2654689289573011c0068e6e931714fc0d0898a956f0eec2de85b502a62abe28285d09553072c1884a51840a19f2515c4050e061e2a4fac27d0e1126f6023800f001a22024cfc0370405261e01b8200919709ec464c0471b25231e3498b62918b074c00c48c38822330a26cc5f709b122fe1908be0917b1a3474f4707808e053c02c47058e0a01cc38348b98a86346a45bc53d0b2d22d639b8f5a9167074c00f489b804a3a5a43fc0231ad1) (ReplayFast.packedGroup 6 0x45409c883b02a21da48508880a2b7106c6858611216a116c8ad87bf02ea44e28adc41b1a16184485a845b178a454c8998c7b8aaa31ec006515382da01a42aa85b6a26f45148338486a11f2f1428b88889a17106c8a990c7226e342c3b4876122b210743bf840a9a1744dc20d9153218e15348ac915b0022003475685252156423c685515b8836454c863915b0a9a0f048ae915f88ea432a8aecd750b7604e402a80531f2e341a8add1370836454c863854d12fa26f420d9153218e44dc2a6897d001e003442485e108b645643c38d0b2283003c00686090c0a1a4c0098641034e2112685cd0b228212228acc54d0b6a16dc6ba90ab211d44de20d9153218e153422d807304fa42d47ec896d1a16177c271806b096e15ec8558a81226e17725ddcbbb123944de137827507ee1dfc3b09137032e182448a895722af283c4925153877642c47ec8c9b21d616d43df85251f36450602b8cda99370eec64d800f0b7612343a1906780ae341a7ecc27d19ee336a20dc41b1fb218441e0906708fa1534811913b026e0ddc3a487852195419e8338fd8a27726e488785b4a0cf419c8315125801a14747ccc5551f3143464448b4910b1432e3b8885ca0cf449422d840122760ffc20091251372443c87685b51ec6003c29c8c5b10b53f667ec90670ec210743b450678836419c868915309060f048aa90cb228227bc36e895aa2ab257c49d8c8912c5454e868841b0c7a45461e087712239453e4ae908912712f1e49d88f7178e23828a6c9ef229724d44788bc711b544d63b89134a29317a456340ff81fe07e289ac91d12160afc8595067a1a2418e22d9062a05b419c89a87712059418e1e09062a28f2a7c42c514589fe112c24351438dba24628a0c76f123a257c7fa8962a1a33f6420d83c107ea43442a68483090a408c08a91410f061e143bc85b5221e04b402c8e6517da43228a0cfd907ea106c308913f8e92027c16750d187ee0fd430883c108b644fc86887850b6a16dc27f844b022a121c31f863b21362cac4888bed149144fe29c85530aaa44f65df8888a1a3449422d90d12277174c89cc00f001a44ce59588889fb344947ec840b00e617748995137817e0ee41298058a26b1d4c3b89110978f126c5e35133a24a3f64205807317d6436c2da5115922e1a0c48c511192be1a0c4b14fd9883618441e0911108fa15348118115222a1dfc3c290210e920ad404f888711023f6441d5115a22a1d2c8685131928244be4978c891285444688887850836184489285d317d61dfc3b0845b22521d242dd809f059e1014896ccdf154e26f2895d093166e2342894c5390aa61554893c55d111144960388beb21612cd615c8b34a247251c48e895f22430ae46a9511f82160c04089511d803e247288dc2b922330e245ae511793de249a888d111222a154c2aa90db00d2102288ac5b70b6a05b45f5911380e61022888c41b0c22101c3a590d10e8e154c2aa802b004e00a488783150b7242ac09c8055090e12dc31f810b069d43463a485b70b6a027c887441b883643448118137221e0db43b490c70782116c8889080958f06fc5635111880243b400790e6a21f2fac225806ca1a3106c863854d21a21da481187612156107471384b71aea16d43bf90e30815443600f90eea2170c8c1725109921222fc46f50dd8646242a868d0dd21a1441e48b891516be416a882cca31231440e04c80e4a2031b9c4ae50dd8836116c811816d21ba174c3c3877f21d209bc39790fca1ff322448750fd88b643ee8779049196332c465150ef922e24545728918a1bb106c811816d215615342da84ff08961224847c4b70af5415e39386410f2e06c4579c3b904a5106e20d83bb21ba423c57990570ec21dfc3cf508f88360eec86e90570ec21dfc3cc872721de10dc2a985bb06f20db4097908f08e6190402c90f98362094a847c3c108b6123c27887711276423c60550f78ee243c200dc01b11b543c64ac895f0bc641ca877c3bb21de16ec09b8cbaa1bb437487850f5801a004a878d0f121a143ce42d884915ca004a878c3bb2162116c87690e8a1bb106c1dd90b100e6100486d85dd0b69423e8348771004225644a3895f125a182445e818303422ad46be899100fa158220dc3bb2162116c86e908f21e6102c8788c9b21d616d429290c10f32438420d8766a1e70eec85890ed193616e43bf8760a11f0eec85883c108b6423c84050f1877616ec2dc855321df155465d508f877643b422d8c9b211d43b62e985b521d7154c2aa806ca11f423c874c00f001a439e4de90e590b6331c4244c9b801e003464d848ca1c31e6439750dd80de0eec86d85bb21ba16d487090e380e61772870c06f07ee1dfc3b38bfd02a21eb424650dd8776436c2da90dd21bd43061e090c0a157024c85550df88b6413286ec26f04fa116c39783c10efe420286dc5530aaa01aa4e3c95712ba271c4b050d999621d4a86bc91b1256435650d88f4a1a70e7449250d18782433e22d9080a19b1dc44b250cba1222592864d055213f427c5248918a18f05d40b68a80a18b0a3c49250c39962255c4ae868112c143063b890bf92b2257c5728962a17b042c85dcbed19f60b9485c80b511fe26cc47550b9919a26cc46750b792222d7446850b584fa09d433b50b391ee0cd447b89b3121542c60ba816d0b7142be00f891d215b)) (q (ReplayFast.packedGroup 6 0x45528b7cf4106020f0431e9123803e245c4f7891c9e83106c1f883010a9a18447a0916f08363a0c2e083010906153430e864922460fdc1519055233f1d541c38bdea2df106c180861107e215347a0861d1d0617042a6919f07ee45e48b7519f8a9a448e8b590bd08113d06202874b1e810fc6180861d0c22106c1e08a791ea212ec31f863b07e2448a8cec01f22ff2444849855ca2471dc489150bd84ea09bc57943f188b60fc44d185c722fe462c85e919b22d61024855807322d142f622d90bd233714e42ae91999282250c475909911fd462e3ca8a72a17b45ac1e0840900e609d41378beb04a616f41c38b15217945fe2e3845b07ea10143a58f410aaa031488f853922cf1574860c8d5215f06144904feb9102004c543885a9e8345bc8bd874887e3141422d85d102ae0fc4711d09b0eaa2cac1c9891087e30fd4202874b1fb6447c384917b0e9214e42ae9175122225141c689208603106c7a083f102ea168c7ec830112da103e292800e86033d0420d83f10b463f640ba8e231d0615bc2ba85a50b42141422d8489097643047f585dd081e32ec292917b0cf2028c43e823f06020c240fc90ae9fd717040ba87870ba6322c00689bd0bbe3fac42450c182ea190486085dd0f7e177c00f891522c32d7c30450c182ea1dfc3c385d31cca45fc2044e238a0a29dc7cd87bf001d0fc67a0841b0a0a396c22d90c1096e12ec8b0854d0aea1704741847522ce0fc471185c11632246c8c0c90914be259258cc751154e2c6283bcb190ea1388e8c3879b20ee1b4c13e840b23020034274864505460d0421a824d048607e433d81b51c454606424918b110141de1e08c752332012c13790b51fb201ac2ef87450b561914051830103f2065c3b8907687e317042a683c10c8244d41f886fb0df246041f9919aa303447c00f919087e331d48c3918107e2466e00f8cdea30f05c40b680690596028a8b3c41b1e8243048b084750b8215d425d84b70a0a396c8c3916707f20fdc8cbd1990e02465a8cccc75232f26f48cac00d232721248c5cb710025459e2e0854d22ce17042a687a1231609f459e810b231b45cc8c69191921a463e0c288d0a31b0e4c8ba518b8f121cf43a08cab216a16ac2048b3d22db028c0345167880a101c7ed91670e0219b48b6518788363d0486084bb096e141472d845b0dee25b4246854d0aea17047418c75230e46263cb8e64a30f19041e0917f230e102459e816d021601a405182b519f6460c8ab85e10c1242e45af89b5167d461e37b827504de415c3975185936623928c1c91b1212384c47a5157a2ae24528bfc407080a0056006808d223e0052860c50522fe123a7a0c45b07823d0420d90c10b8242028c0c40b0f3a3fb613e8fec9637190458d517f8a9a35d48af84889637007c48b891512362d7c58d50c7962a16f27a0c41b2182170422d90c720d2174c3c3877f02ea3d048745177801e00348724f4184de3d02863d0c10a9a106c863801108964572863d0c10a9a45ac20d8e830b8215bc2ba850508b6122425d90c722ee45ba8becb65027145ee165806ca2ef45dc82691798f2e1bf47325177881217e48b351758eaa45ce4959171830a237a8b7d16b17d645b6006915ca2d701c40b6916997d616f28b3c3f50e961d2488f82cb002a3862863c41b218217042e1854d08b601cc037827d04de2fac2de813916ca1de439790faa183106c282845b077629dc7cd80110aa6299486385bd22ce05d44d19169001e102c29290c1054e43828b4c17521c5459e2a980110f0a174c8008bcea2cb2cac49f50c7883629dc1dd83c108b6431c840516194ee154c1dd915f8022457653285bca2b72cac4a25141a1861d42863c01114ca154c2de81750efe1e1c2e9800f04de41a47a0c72f1a17430c3a889c694cb054c0b6813888370f0420d8d0b14ca184430e90b51e8211f4863914122b64494865515ba28242d44dc8f93150201b410d836d0cee094c38f870aa28315348a087870f0a19dc1ba8748a28315347c98a8104360ddc33b878314953d0620d8a650c2242d468583c122823d040ba912522b611dc865515b9e8205d4685841b14ca184485a9141078245148b24f41a282106c5328d0b07822f144dc915b10ba451431d8f40a28329943088d0b083645043c3878522ba19dc2d683751495450668583ef07fe106c53283c1178a26e48ad88871106451431f884506523e7613489b294cb450453290c71a163e748b0912508360f048af90c7078235d48b2d15d0a4a458e0079162a28329948638d0b1f3a4584892841b08b61dfc3c385d312da45746ba8761109217844de9141109145867ce8a65218e342c03984010bb93e7653290c70a9a342c20d845b178a26e47c98a810b6a01ac424806d04360db46ba8769137a45847ce86770bbe45027cecf9d10b9458620d8d0b13722f14035806d218e2a041b68769137a12dc7c9821b0a9a16d422d85e122c21cf433687891d16182434981971f2a004a8b0cbc50bc2116c33b86f71fd72e4c0094a659a16106c1e083bb22b645743c38a651fd5457633a86790e860de42dd515b8b6a16e43a183790cf5342e685915b08fa431c20d8611216a45743df83c122c2458e00690caa2c3456c863841b1a16184485a847d090645743df800d10b21dfc3c38677043e08fc3978f20a2bb42d41e08a8118f6) (ReplayFast.packedGroup 6 0x2e4c23e8477002a154c207907b0896106c282830122a1459e13a826f04a545462a983c10ba204bc2de90f9234d0c065c9841b0a0a00540fb844b0892103c23e83010c7a0f042e88053025e05646fa8771061537d61fd82c91be944a62de81530ba12e4e00a81f7081e106c22d8b9322521704826440f889e112c2a9867b216a25b41bc85bd02ea103a894cb932247116c82ccb2b20b143e620085d3001d2e4e0fb844f0896005420d8b931d0642cc0fb8b9308361704224844b002a0f0418090cea1ef0c8c481508d84a6065c730860916112e4e0fb844f0896005420d8b9313464234859c21b0cf5423600a841b0a0a123c32081f70892112c22d8301078243da5c9c1f70aa62e4c55b50858a4e003a5c9c01503ee112c2248301089e116c0ba9085216a25b437c800e86031004201800f0ba60bf637e852683ef005420d850507820bf42e08e8303ee0c048408b930c2242e43b890629727106c17e81f70a0a0c04840801508b61704741904d2172177c1e0877112b2258c5c98964a10318f43208488a0c7257c4b18a8712c93b4e8c989bc86030c0417e8ed320c541ee0ba916aa0c70c043224ed389061922180c41b05fa07dc741801507823b4c30e830107d20ea4153825304360c2c67c8fed93de329e478904f12090c2e48582b721650c0620d82fd0b8200542ba8ed30c3a120c30881f71d061534185845b0f3a3fb4653840d0e9a01c409a8175060245a2653c03d07820ff488f8bc7229a086c6534ed388360bf42e081f71d0600541e0845b1da60ea4153906f20c6086c87c5063a0d241c4846907a9da7106c2828489097607dc17e8e830b8215d42a6830b002a116c3ce8fed1da61d342068171026a05d48b5901f03620c0280fc74522d90c0610d87490cee1c7c1804ed387820ff4164911f069e420410d830517a60c5439e8ca78cf613a476b4bd39572407c274867883ef106c17e85c10aea0c2c00a83c108020ffc1f78403194e120c769863d094a07dc63a800d011a2ae4013912883ef418c01d81f7021a41444b38bd2a0c741548288967056e0bd4063810b20fe2b265438ac89da70bf465384830c9200541ff841b06160bf46538483007a0fbc2ba8349022633ec2e0854d002a0ffc1e09109002a18441f79175070e3b4c1668f9d951a221a769c3ef07fe0f043a487790f0640741c18137110609a47694ca788360bf400a83ef08060ffc2008e830b8215d418585050782116c72d84890976329c7ce864503e241340898c751daf3d5c0c2808c994f0ffc20183ef08020f048918f9d0c8a413410d81d118ea2ae44de810b194d31d62e9870118e9329e3a285df069607e476b8383026e21245c98ca69f3b19048378cfb20c6086c37b867909d200346c98f9d1ec5448e20183ef07fe10041e09123209a086c33b8701011a2ae4894c10b2351448e320906f20c6086c37b8676a0c733ec8468903209e23ba17ec2fd20c542e685a821b0cee19ec274870aa07f0b5c05a90b89ea30de42de47bf8b7a13a4205d03f13790da64828683120d0c0e4d183af1b790bf620d8a7714f218ec31f84bb0c3a184418580150a0a116c17e840107de0ac4891836907fe0d24894830286d3268c6d6821b04a50c0e20183ef07fe10042e8812f0b7a2e7c274800d111214ec8b3430186ea0da412942fd87fe29dc17e845b23350bf620083ef0562100c1ff83c108b60bf44d183af04a636f41ba87790e910bf61a48b9f19f6426c8b38739213a2a1c47889b31209005620d83010c22005485a830305f90c360df8c5286070fc43df8175001d0bf617e83010836116c181854d23550c2e2b78f5086070bf400a83010c22187420d83c1235e120c2ba856f0b823a0c18191b1154e4602181d0b522a2461c205834105460c0c3a4830d061607e4086803aa36b1db448e430385960c0c8d9c02703f146c63b8891ca35f116c8d5ca79225b18fc8ce42fd802a0c04308841b05fa448e2d187870ce90bf620d801507e20c0430890b52246153424185c30aea15bc2e08e8305fa46ac8d783f9141a1d248968caa941b0b3c5e68a0d001946be59e918d235b042c0fb810ca35700541808611216a192401e86f70cee08fc3978797231a0d2459e810e85fb42d420383f50e961d248bd82cb05fa38640138113235306147ab43f18aa60fc2891c0150602184420d845b14f218fc31d912322bb15548995123a16a141489183f9231617440a985bd225b13a489651238782116c595891111d6250c708892094e70cac4d943f1802213ac8ae4015a2460c0400a847d07e205d420d861d0a0a116c7a089a30bba01cc205822514e6280c2118252a34f1dc48d0c93b0a6a258a891c301002a11f423b83f102ea116c3bf85d3001e3fb4816cb2b2261005600a841b2342170418083c1224618f481640158836468474185c10ade15d4180848307e2174c3c3877f002a469682a9115954e44543a8401582ea18f47328fed007a005420451a187e2106c180861108b629e47a884bb0c7e46848ce51a38a7625128d0c1750b420f0422d877f0f0a174c3a482b51e82171c8c58dbd070e4684165809b012a0d2408490baa3430f0406291a101d60d2408890baa343101488f903aa2df01ac89c515f922200644a34f41a2fe2a9c8ad43f187e2154c225915f08350fc618083f11e8245bc24183c10ee2))) (q (q (ReplayFast.packedGroup 6 0x442c48351f5801a47d28fcc0bf23ef01ac8fac9bd109247ce00991f18d2639426abc5d508b629dc24683bb00aa015c2dd8ccb230e1c0c68386790e7a05fc7a4826b0f42355c0fc8347163228464a28a1111bd283651a8a0d23df2c648f3c96123c72d5c4b2519780de1c2a506ca35163647843218ab7096212ec00a845b23c6170c2ba8e83141a1cf43a0874b23d6465c0ae91e70da62c644ab89090bc2182479481a1038e18c444d807b00d1479e0ae8677239e090411f81d100d2028c0fc807b018e03745f6831b23ce2c644ab890911be39d40d0889b181147b65538918a3d71c0c10c8676941b31d43c88703141a19b42de91e9a39e461a506c78d0f421e443818c750e922834034809b013e05da8f3d1e71cc217844ab51e79bd22a9c48a51e5859601a2506cab91196013450651e3946a190c25b8ab720ae15ea8f0ca350c8939be737910383960c4418c83452205477e3c891690b6947768ea8cc8a3b72d5c49451d9a17e47560fb876ca2d3147c5f54cb199a243ba58dca3521f9271e8778cb1138d28d658d8a3521ce2c2c8ea91692102190402a805709fe464c2dd8d3923b147563a1854d1f9a0eec65c51699636191c25b8015146a439c585845b1f9a29d43b4871d22d2389c5c9905702aa0edc27482431b6e177c39e87450bba01bc0b981cd063241cc89ac01f226a474e48691c9879e23e28b4d0e7091a0eec02b85b51a72438a51acb1b08b628d43a1854d09160eec32086750dee472251ac45b146a475451a8b1b08b645a469c84e323a545a651a8b1b22d24204320805500ae13fc8c985bb23b3332c79390e2a2d328d458d91690da61bec37c91d78eda3fa28b4cb1b0c8e12dc51a9169091a0eec02b85b521c719e4871821ea3ab14148e9d081239147468e78a8102e645b28e7c13300d1405618c8311202a00a28dac6d3003e46d28e4c01f16f945a62bd8b9309d217748ac51619e7a26f2646c059043e02fc0354b938b6a47042dd4a3596361bdc51a8a771d06462458d8a350a0a396c63a80150dee29dc7419081191a45d45c985d50b4633dc79e4b939636141472d8c75002a1bdc53b8e83210215d422d886b0f1e1cf43a08cb90cee16ac10c8f3d00d22e4c0514f3d801a364c66f884907263662646c6f70e96473c43585d50b4633dc7374a3596361bdc00a8a350f2e1e2c732872f0e7a0a8479e4b93818e2fb467c8b3f16fb24545af8de8967f2cfc17a83c3124a32344734a35946a190425b8b1b0dee2e4c39e86750cee0eec2bd90570eee1cbc1358b7ca0af16dc8ac809300d12e4e51a84b71726190400a8b1b0dee1e2c82b8745056a32e41dd857b012a22564438845107622544415057802a2c6c43585d50dee1e2c51a8641172612dc8ba87490bbe474482b845b077619e42dd8205022a2fb48b491c922c1474602a848d0af602fc67d8bed110e211441d8883078626ca5c9cb1b146a190437b874b06662e4c8e7c2cb1c322204422884910760e346cc4b93802a2c6c3a5886b0baa1bdc3c58333146a12dc320897d0e922e4c8e6905788fe15ec02c90ab0b7619cc82b51cd8776326c33c85bb04e62c5418c4b9380aa12342bd80c1017e0d3c5c94a35802a2c6c37b8d750912464c33a86790b76015402b873d0e8a08140bf811519962c54630807b06321e5c51a51cb953e24e251acbed239223e41918a34a3930d941b3839312560f0c4844a3597da222c48a890f123623e451a8e9716ce471e0e291c5932238d2883cbfd0ed1412e8258770972700a41894b1b96362e4c320845b003e441a8e1d0231c4e47060b790aaa37f127c2c24b1b9636439c244848b0ed228245fe4cf1857e33c28b5c5b522d60eea880cc950c6d39be0068e6f11920c6258dcb931636116c2448cc909e244028dec6e72095440683487710eda41e430486050472440466388a3122e28a48ddcc071a8146e648d83d9121146de4c0893899d3240c4828ce9197d46be0e7822304fd46ae48a83c91249464e6ba84890a0a16d28c0cb15170d429648d83c912552ef63738bbca097245c1e489269727005422d8b930e7e15344358a7709162c2c320919b0dfe1e2c3cb9069209642925c9cb931616439e2e08a7697272e4c8738641002a116c8c087972326466c37f91a785421cba8cdc5d30baa43a28c9c7970c8212ec55b878f0dfa1c7c8b58beb0aea16f481a84331a420d328c3c00d027146061809175923623d4484892b06560f0c8c1516b8b6a45640388beaa1cf00543a5886b0baa174c2fc8b930c82116c8738017001a364c42d841b1091439e3a5845b21ce1d228b4c91522a30ae48a6c39306c9439e8bd82cb00d601a4873504b9e2e331c8b24f1797f21d525c9c01520d2116c6ba84890916191c02a80570a0a346c8258f17022a04e400682230dfe0a7c13f872f036a072c3c98797081f33145c98bed146a0e4c2078cf3120928d648a8a35121d33164ab8a3512712e4e8508915198a245a20dc1a720b5103e1c98ca315e233a4206c3c312490c068ab8755153a2fe20fbc6dd0dce256a00ac01508360f040fb855308961124207907b1726187423b830113460ebc6de9167001e10348d390f90efa149a206c1f7002a154c207907b1726187420d830113460ebc8b385c708fa11dc00883c108b618f453a8b0f007a10342c780c5223e4534830430183ee) (ReplayFast.packedGroup 6 0x24e2900c5d500de01c45f585b50e7e28d2656d1cf0b6d2e16006812d167747ac02c49f187260e74486465391fa241c644890489271bdc3c740ff93f62e1424184850a9a18743088015092625f432989f10e822e243248b3b242e003438191eb24020a7433b80590af632b409680fea42f27ec5c284830ca6482e009853510b12cee2a6897d0f42482c006870323d6480433b878f02fe15ec43085b101ff164c59d80ff0145482e035919f99be26f4507808c93e3194c5c2854d092625f44fd8483090a1874308801508b61d248cf87a124161dec33a86770b62192490b82cf012a0034656857b23d609ac2c98059068e07e40ad802f070e1d544f88938a43b14d4487521b8a6a23f290bc2cb06823272905c54d12fa2a043c8809f11961c0c3248ab9009a0b3a8cfc78b0da61c0c006889598ae2162329cb850a9a124c4be89fb0c3a184437b86770ca6225454087770e5e407415382a1043d225637b86772412482c6714653892627ec30886f7170a1534241863d007a00543a4878b056a1e5c3298895012a026c2bd83490212164a329c749056a0bac1658e19115a220441d801d108a0cc41c68c0b05ca301c03e853116ce374a249c9fb170a120c242854d002a408c08a90ab0af6124c329874b0c92164c82a8ff5068e467c2da8777242601641518aab0859484e0a8842ea33f4154324861d17d601cc90380590546467a7facbed1fe9194e3088749013e194a864c77b08613fd6864905520a23fd4487853512313fd682b839318aa33ca329c013110220ec7fa885a892727ec5c284830c7a00f42a69023215615ec2ac861d0c22005432985d30b26484c3a587770f0240d43979217025a124c15092199b263d8c42c914910b5485e671829b230d484e076863d007a42ac3a48bcd013e05040a89213206a04241a4879708621c7c3c55213856a0bac45688811076211442d8c0b07260cd465182e50d221a3c678c07d1bc9194e241863d0a9a408c08a861d0c2216d48ef8beb235a1d2c039850d0f2e481c671813900f608947ca83870ca6246c4958cf11211194e3a986530e6a1ce42a2921319e648544878ac711c948561b1836507860f541eb820f111e25ca909c8fd11c623e447d8363093618dc1e3887e8ca7483c3299211953e243a907ca9f11f9194e15f8cf30ca61cea8b7c8991ee12e1622d915d1709443606c889aa11f2a7c4974e23942625725c2c9fb0c22005422d8e2312fa44dc25b84bb0c7e120484787410e962e2488687770f0216c433b8f17001a47ac135805922de2fb490680a319b22e7c18d8b84a41b05542184b85818e2d1447f8b8511d54436308897d226e12042db910d0eea19dc9048059241747ac8c3520980a604b489cc06b043d423e4fd86111c4625f489b8481097612dc22d87492272423c3bd86751e2e16c404a800d013647ac02c810b14222aac0ad508f8c221d242db809f211d44e64be801508b61e2c3819138a2df45d45958921141e2442886c97d002a1e3c381800d211d2e265c485b4a0cf184431d91369c47005422d8e230e82477c2e98beb0b76027c78bc5d322dd388e00a89fb20ce3c5c22d86110e921d2c886863f1c45481e096910ea21b451424386490b6a16ec02a85d30eee461c819829d08613c5e3d091ad0b6a16ec2e98f170e82027c3c590c580d61c2278bc6110e921d2c86284b7097618fc84d910d1e2d46b65f591690ba61e3a886c5bb1726045481a8349021e2922862d145090e163c82a86490b762e4c02a8f17022a2c548d68a48a0cf27ec308863b0c7a4514243858f007a16d42dd8b9300aa174c08a9187179a2c5437f87490e961ddc39782a1021645d478b8a4997da419c4f98a490a763d4a82bc9290786241a7a9d20911fd326e8348b1b97da1cea51ac7090f21283686288ee93f7326c2a6848d00ae0eec3a18d07141a326c2a690e70aaa123402a848b096e1d843b48a3508b627ec3cf8425221a03146388f53163527ee5068c9b0a9a439c246876913f62ff264dca0d21ce28d464d80711a722fac271876914061d843cf8a0d21ce326c69c83bb1aea12dc71385d520ad473606b889aa257355c5c35067a25623e264dd067141a439c51a80150c86191425b84bb19361da423f8e270ec245641c39095014a05543cf83b70eee1dec1218db70e8a355c5c38bed239a3c5419e82e4a39b221c441832905c9355e04880289937439c24683bb00aa015c2da85bb17262f3458a8d57022a174c64d8d070e061cf433c91cd0ed227ec102838702164814903912aa4130f0c490520786ca0afc902c8fb2407061446751d997da2ac2833ca0d21ce45ac51a845b0c8612dc8e1848d077601542dd91d902721d84658c77716c92c6e65890be941b2c6c50687430a9a12341dd9066a40347fc2718677043232328ffc67504ee19ea8f7c323066e233a80fc06f00b2087c05f901f0ced283651a8a0d23dd478636e90e3920e297c48c4e8b801a3b147f44d5794ee12341dd80571a7232f48714a0d946a2c6c8f08643002a12ec50684b118ea355c2ea8e8b1d06168c88591f9963226f2885c70319ed3a2e51a8b1b23c2190c25b84b118ea28342ea80150976355c23f845b0af602948fc8059002a116c8fa8703052e08648f5827f03ca072c1298bed070e47ec8fe8e8b221624228fed10b12053a2e3498e8aa3f7)) (q (ReplayFast.packedGroup 6 0x459291dc06b00da01a48fa5239960a266291bc6d323ad48d637b9038a46701b4911c67523fe1c2a2edc0730bb53a2e035806d00d23a2a8aec54d1726408c5f58f4180e242aa4fdc927120a226447846718b461e448b487030ce20ac412940ff93f603fc7a085c114f218fc8ae85c1233b116c8ce515d93f603fc7a085c114f218fc308845b22b9484637087c8a2bb462c2e0917f19f645749088bed165623ac47f8f53136548463a58749059644ca7a0cf4101fe27ec908863b0c7a29e47418227003e4474445890f12361d543b687710de648760b18f649e8303fc4fd8f4109063a0c2a6861d0c22484431e921d23121b4c37b9223155648c649c8a4d12b9488e15382530dfe1bdc112521d93e245d43a5874905962202908c9fb1e82120c89bd21723da1d541c9921c93e327c43aa4f4188b63d02458c7550ea22fe43418919141e24a207fc0ff226e27ec45887610ed2488c908848514061e7c31e9212a113245c844890ea423488c7938a75177b48bc825921121262ef429d8920a42348c45de9210a4632a7c48f522f927648ae2948a9ea26f27ec07f88b10ec21da49118611245618f489b8485242b1d8490a8768a45b243c48c86dd18ad48ae3b087692446187430886490e3a32e433b84e9228a090c2a68ce302a216dc00f890f11ca24742ee815d153e315c5b3849b0e6a151c378922990fe18da911c4810c764856501879ea00f257c47b893b2292242a458c0ff13f6401c31e863b1162484e00f8917121e422448e5201921e0f2448f50678b72419c09c51e18eda1b9c8e4cb2b128146f63aa895ca36b1db48de8770a1ff232455c830e99a33344459c8b3122d419e2aa85b4a03f25e4486501d92c6257c47b90991215401e07f88b121fe3c9e8ea91549da315549114d47803224623f1c7e3123934ee4af85e9214d34469148916959b2a1c48c48b3964e2462458c0ff13f6187430888b10c7a2b342a68ca11166344469d86fb1e4e3d8c66f8fe91a8e364a688c8b313f61844566854d090a03fc458863d0c760054037815d1a2246d433b91cf150205cc3a68749056a3b7400f8f3b00d2407c445890f11ca246c48e88f90636089c4d983df180e14c46cd4d118c761e7465e86d3200d22ce4fd8611159a153465080ff116218f430e8d11116634ee33b8d3b1da122ce37d8f2719be22cc6c94d3ba412338c10c91869a230bac4fd80ff116218f431d815d003e222c48788e5123a126c3b68ebd0de61bc46888de0997b407433b4acd93f6419c45848c3a3921dba458c0ff159a32f400a88b10c92230c3cd8d3a9da317745404d3b9e7607cc21848b1959a03fc4fd86111a7622c4650c4e91da122c600a89fb0c2203fc65e8acd0c7e22c43cd8ca11a7617748f051e98532094a6a3c2bf0656351a8f0c9fb0c7e12ec25b80ff0c2200542db903521561d343a48bcd2426042c1a64ca180e201bc3858ca1086145be8f0876c9a77155442e883b0026360c7b848b193f6120c07f845b11612b3665e80ff13f6184400a90ff0c9244dc69d8341090a1e6c216829d054601649098ead159945b6014802b009934ee87f80ff13f6184400a8649226e153469d857322de45b42ee8eb189d23ac28b6d1e502e605bc8b6516fa26e153454085b509d2473c2c9834522de2b340299186a2df072c1879143813200a269dc54d0af6029469d891b1256294c4b24d3b9a7644e43b683311c7944e6198892c9a77401c69d912d8ee238f41e491429a7734ec48e50ff81fe27ec22d848322590ef612483bc997b32f407f838721fe478481950ff8eda40ce3aa8964a00f1db462b893a9f3f05445e648c39f3e24ac46189649f3f330c48e8a0f125932f61dc80ff13f61874308801521fe19241a09033090e153489c8f9f09d219d465e85b49f3f401c7cf513980e201bc8e7870b150219dc0b9824302fe0c3a87fc3870c7e1d548545007868200340e58581053a037c8034f9f99e6090c89c4cf38cee01ac38548b1a0c21dc424b83c91f3e246a24bcb2b124103fe4fd8611002a03fc8c587610ed22c2c8b78497240247a490f8151179a1d243bb85b517d614345f68c4300f604541c388b121fe194c67992152453243c6448918a42b151490a50ff97da43fc90dc9f312b543fe5f6921b1aa243fc39d8cf30bde4852458c4b70976120c31f88b0a43f16dc2dd85d317d522c61c38bed215640d445851e98e961d24165910f188616ea24bd16f13f603fc3b483870ec22c2c8c5861d0c2216548f487770ef61d2433a8677056a13fc102886104863b7402c817f00d605040aa807b0596026c90f84870c92156485d80ed092e246482b8360892f259c24b87d50fca48741b28361244b059c090521f896e12ec241863f116147a68b7897d13f603fc3b486110b6e16d40a884ff00b247ac8f450bb80760d2c0fc48b1821642dc85d8f5320ae2d7446788cd1162234a8b7c9fb01fe1da48c580150a9a1554130916f244a487a913cb3711b548961c384b7097618fc29c922501d62fb41a4811121822d744f988daa44b14e459c92238e8e1cfc0158318a2df153439f89fb2316184400a8e4d226e18fc8b786750b5a1e428b7c5550e8e1cfc86d88cb19be02346c9901522dd487e5fe848681ff03fc90f82618aaa01a2109c36506c6098410952218252016290fc0ff0baa32b290bc9610a6a) (ReplayFast.packedGroup 6 0xbfe37f845b08ee11f431e858f007a29245a3878b0e4e09fc0e7830705fe04444f88a10949300f42c781150e9640d48ba8349022229248a5526192162cdc470523d853a10ac0f4827ea3d32c0422585530b7604bc8f4923d1a72005493085d3001e3d6c321864508e601641d782970ece1dec8d35277834e23aa7b7c76908f23dba930cb010896113c650926108e611e48fa8ad7245d4986580844b0aa616ec097926123d149d624790758c8241d291ec47b24c147a6580844b089e32842a985bb025e34e47d485d3001e47a491e8b9b9736448a91ecb010aa6112c2dd812f089e32847d48d390ba6003c00a91e9089e116c8349275247a065c93b847324fa49fe4a2853b239549f68b28cc723e949de37f8059042e0a6c39782530eee0dc43a45275a3d21bfc23a84790c8e016414b9271842e469c13f8cc5870e06d43aa8cc4a3d3116c23b847d08f6016481682170c3a1bfc14d872f04a61ddc1b88b46a3bb2cac4a15071842e47a27d4d0711602112c2278ca108b64774580844b089e32847d450719602112c2278ca120e149964928a591205497e0e5827ea4b724cc924cb49127d41c67d490710c82433a91bcad723eb24d45a48940a34f085c9288252a19f41a422d8cc9219e453c90e91a7211647860d08608a0e33ea4834845b0c8e41c423a91e0a3a31494397513d8eda1b9c878c92714b224127d4c45b08fa49b2650c5531a7232848ff800e96c31a048354b478c221d22580cfa9227a03fc00a845b16022d1c5b090f123a22f447cc85bb1a7201ac03683730cf21c2c3bd876123e9474622d927509fe3dd49239127247543c65a38b61002a03fc7d48b0108b643c45e887691f3248ea878cb4716c203fc7d48b01227a116c65090f11f32488c33a877b0ece48ea878cb4716c2005407f8b0108b616c43b4837f059a48ea5b0c0ff1f5244f45b091d1210213fc7cc85bb06e619e436990f0a3a32d8400a80ff1f522c045a3913d070e474439e874517a23e640158029108a212418c81a7241721e44414bd18e8a16c45e851d188b649d427f83bb249249d42d8927b070a086c10e805902aa2f648e8912496c32d1c7d4913d01fe00545b090810c82015402b84ff1f3234e4015802900d62164424806d24161cf43a283191106126c6058b67146614b44e2520ba46a48dc81c4b61968e2c047d480ff002a116c90585df0e8a0df41bf8c5f0ce604dc7928b611091482e5a38b011f5203fc00a845b241649268938bd8a417116c92485b106fe0b345ec4b4796023ea489e80ff002a18446508b470c7a18fc92d927509fe482c923d24724e933ce166836f19e5496e8fb920ba24e482a8fbd2230b62496c1bf4b478c222c047d480ff002a497c8fb863b168e49242d8837f059a32ea5a3c6f7224e19d442288590b62126c5178883168e2bba8fbcfa924be44f43088ca1160203fc00a845b0c92120c8fb92230b620dfc3a09264a4bf18445808fa9227a03fc00a925f24e249d427f92750b6249ec1c29277043605cc034805902aa028a93dc2cd06de217493cca610ced49de93a85b1070a08748928cbaa4eb16ec939c3730cf549c689e861101fe1bdc893867700d63b7410d8a4b20721ddc1d58cbca4bf18445808fa9227a03fc00a845b0c92120c2408ca123ee488c923c5b1194249943a08385043601640aa8cbb0bba05cc05151f78baa3c5c893c5d5059a04dc76c912496033ea489e80ff08b626e42da85b724be13fc27481351602449c84091f6a24f2c0407f845b13722f664248bd910893de637b8f7896033ea492f80ff227a3e3c10d89b9002a184430e86770da62c0431e863f224e0df412982c905020a8c44088591106259c443839d093618e461882f1082d449e0e985b509d23e3c10d86770da6089c4dc8387139e292c679801d10b21d2c441849b10f230c431880d719092c0607f8fa9227a3e3c10d86110cee1b4c30e89b9002a116c580837d04a60b2438f8845110619245a784830e6a449a580cfa901fe497c4dc8387160143c637b92469687099c37388a3124e1a8c1e98b42a0eb43c4834876d20ea48fa937c6e711e14876834908b0eda181466382670d3e228c90e8934a34f33248a7875321161a2434f88a3126a302c5b38a9f1c6a02244c850a3a0d248fc84390a2a1e71bfc3cb91a69f5344f407f913b1b1a3e6442d926901fe44f47d4913b1b1a3e64879806b08b62c2c8cd50f3a27636347cc90f2a4db4784830526b856e2d72931c905079e249a7d4c61d0c2244f407f845b227636347cc85bb1a72216c09792630c7a18ec42288591f5249a656b885c9f5317a400e8f5b04d2220424d8f170e76338c60385470a8a089c31b85311f521f02931c0ff227a44ec6c68f9910b6498c0098b2710b9499e014802b06360c8c1878882a4cb496c3a45263a27a03fc89d845b243e175409b801310b6322442c84831e2d498692e8058a4bf44f407f8f8f24bb0ebc3b4525b859a3a2a924cf99249219d2736c9710a8e39b292cd05b197e1a24926525792a623c448281a710f143ce22d90f2a4ab241c72a88e2a4a7127c4c4441b9092211420d885aa4a3079413f524fa0d218ca926c1a711e944f62a685550a7244f2925c5e90cc1492636992478eda2172922c0d11815453e8a78964a4871cdc577524190b23d1e7a38012a47f41e43b6523d8c12)))) (q (q (q (ReplayFast.packedGroup 6 0x29dc28289af0a4e420212fcb8105fe268c1d78227209a1d3c664861d0c2217ec1128a770a0a005422d8595228a121c32484370aa611242de813516021d041bd879104a61b4c1408297001e14341a8825f23b92c061d789af16020df212fc71709f631742ae85630e6a18cc05b87c5008a203c426883d04be1a94269866097034134664822514ee0bfc282801508b63e1c2e8812f02b21d7c761837f0f221d1c5c0504d99921874308822514ee0bfc2828015209a268c2e383af1b7a1e7c3d4906d096211dc5cd870520c2420623b845b171e44ca836d145090e42cc2a984490e0a16f42938135001d41361128a7705fe141400a845b209a0164097815906fe1d1c16685bd221e13ac89950618a4e169c2d5906ea09b089417f85051639332630e822514ee0bfc282863b228a121c2a984490b7a054c09a805919920ebc6de871d16023e527f0c8eb037e23fa664c2250c76451417f850505fa121a5ecc6d323922934595892e881f284c83642fd844a0bfc2828a770aa644a2112c2ff0b8229dc282801508b6103c66482250c8611d407f904d0b823a0c7f087451d1a04dc91d4225881e0bfc66485c11d06170c2a68a77002a2f64008844b08ea16f417e813900de3a2c11290690c8e0a9422d906107724232830c647054a1e5c8c484310da60e1c8348755236d3a2e37b896c85fb005453b840f05fe14146648e5b17b2112c17e8e8308ea191c152854d0b7a170409a800f0dfe49c25ecc40f002a29dc43582ff0a0a332422d80ff21022f647614cc9881e0bfc2e08e830a9a29dc28280150c22120c23e80ff1d1633247f0c5c11d06086c85985ab1d8633147f04e8b85fe11f42418015081e15bc07f86111d0615d453b850510d618f43a58ec3007a40d409b85ab21663a2c0858cfb20c142162f48636a0c32114441885910a606fc24d80d11cb13a2e8c48cf38da62164526885a881f0bfc2e0801508b6103c679864308ea03fc8268e8317361d1474681371d1533ce20782ff0b823a0c2a68a77002a1844241847d01fe2e6c664d06f026e004c42d8a87242d2e6e859821b0b5613a47468cf307012c0610b9084881f0bfc2e08b011d06116c207906108ea2e6c664914f0ea2422c3449071951a249a5cdc44f089625b485986d31735418617f85c11602141400a845b01fe420483090a3199141be2de8e8d059a443a830ce83043641c43a28e8d17b304dc5ec440f85fe17045808e83002a116c830844b089e11d48378cc9081e1dc2837c2a7131e32e41218430a0c32c0417f85c11d06170c282801508b603fc8408f831e2e41841bf8137083541860d882cd0f5201b4837806922ed3c5e10d81b120c12c0617f85c10a9a005430884830c7a11f407f8f1720e2453c580874115560df2838ce830cf616ac746927b070141861538f8304a53c5e23e863d1d061534282821b16023b0c09b926910b52c0658082cd168d34e6121867a998b3e0c1c04bc7921e2d2448848e9921e23a447e8899123d2e768ea896294ef33145ce8d3908b641645ce8cc51a7229dc22d8477205927361d789cc973b2e7417f8f170b8e268c6628d3914ee16942828015178d2e7617f8f17134629dc2e985d50f26003c37f8b9c978f116c93a801108b611dc31e8a750b1e2ef401e8e8d059203141a48113178e2b5c8a54f17998a34e422d8f171f0f456c8ee8a8723913c5e6628d3914ee3c5c2e985d5001e43cc22d915b151a125a78bc45b24d9331669c8a7705fe116c23e85c1209a34e417f85c1198a29dc23e8e8308ea113c21b85a108b63c5c8cd86ff21e60a6c39787771f0e1d227d4c30122e53e1e15a825520d21cec4f888ab12ba255c49c8e610a8e06845268c0b02c2144c4b94f1788ea11f48674cc585fe170453b847d1a72116c826801505fe169474185c114ee11f423a8d3908b63c5c8cd86ff0536085c13f8cc507013c5e53b82ff0b8211d423e8d39219d103e2078cc89a7329dc22782ff0b4625b475891ff0da6003c2ea8d3908b61db48304d3994ee0bfc2d1844f23fe3ac400785d512da1b4c4c780151d06170410d8243047e3c5c3cd8d389e2f29dc17f85a3089e47fc758800f0baa17044c78e83047e090c10d896d0da6005465c8d3988622e6e4f8876d12c929de17f85a50b42141400a845b01fe3b0c53b8b9b21ce17045a382cd22652e6e28285a51d86168422d8b9b091a121c5a3863b059a3a2c0348f16973714142d28ec30b423a0c74682cd10b6220454380132102116c580806b233632ea580c483168e0b247be885b108a452442c4a7785fe005407f85a308b629dc3a282cd0cf6086c741913294ef14142d28ec30b420e145a3821b1d0629da00dc93511e2006c4a047a99f0641c402c464b854210c217fcb010896154c2da8b010896154c00891e905fe16ec69c8c430ed1103e8a7921d0ea90bfe8f48b01089e112c00a8ca11f520bfc2078b9b08b611dc23e91dd092e47248bf8f87242d103e2a9844b1a72174c00780110b76332c02982231886103c3d4912308ea192a3d4c4770c91103e91e829d2191103647f87a911a90bfe7d485d31602154c2258d39001e113c65091e9002216ec66580530446005422d90f305fe103423a9165081e456a524cab513220b1c558440f998e2fe48de440d8dfe045422d8647053e41a413f81b50396103a183c40d1229) (ReplayFast.packedGroup 6 0x2a2600a86270c7a06bc31e889d091a091c1268ac3083219c41e0840108060bfc00786fd0e5d19c644e825f0b4a14661be874110d5123600a848d0a3217cc31383030aae2c7c33889a31c0a0ec402c84e31f3248ca338c5f3049a42e45cd8e048aaf17cc31e871d15110c0e18187608a3314642ab8b010ce2155c2fa885d026e1464246905f13460ebc6de879f10c64072338c5570a3219c4580c63f22a919c62ab848d002a189c28c889d203a0b2482f89a3049a36f41be83e90f3d1686036806900d643fc9054557a3aa1466246863d0c7629d42ab85df0e7a1d142fa86711276217409b8b010a320f040ba830b07f61684892451991ee257c815885d00f624b445783851d1a08146ed8bd912160c2c0df8aef079a284c28c849512e52c0649d85a1137119c62ab86130bea1d1439e848d14ea18ec31e801516022ee4338876907620ebc02c850b0b62303c6538ddb07fa34ea6edc3851d9a4052653ccfb15ae498c6534c0f95ae216a338c9a30b8216941d78e8d18be459c0068670977301c4039806d224a04dc6074b018bea1d143a1873d1d622c044dc87690b6e08946ed885b00560db45dc83191ec12c062e285c1171e2c02758c06d026e26e4607c9a314323a322abc557091a18f400a86270c7624ec0d7824d0ed216862e0922a8aaf18f424680150c4e29d467d889d0c7606bc12687690b822b0c2ab86711dbe16842d28cdd001e097c1fd83c11fd92b0e1668ac28aaf0054246862714ea18ec31e81af049a1da46de85c10e3a19c42a985568ce3216c42c8845110e22247258b0313de0f4c5148c0e8aaf06bc126889d0aae16b41e086710b560e0c1648cfb1fd919c625384588b5b06bc1268247113a0df412f82c9026a41322abc4e50a4e12442ab82c914320df22abce4b24c619c2246c015091a40b42f98557163e21742aa90091d6216b485a81751fd12c7e2a990748e170f048654557a05a17cc24685571d62488c2d184eb0b5a42d40ba91251d8916b6758922309d616b42d184e3248e47da2abd02d0be6123400a85570e1641d48048f3b11011c2e2a98555246616cc27487470e7e065c035802900261c2c36e86770ede22741e08b8706fe2c7c7b84f3b802a123481685570be63cec804c2cd026e41844dc85bd217242d427184e900b240240064f3b802a41d4036806b2466004c38584e30dba19dc3b7821b113a0f047c7805903e205645468f3b110d41d627584590cea148c911502d891a40b4831506f8aa616dc2da812f09be0162836c95d16d62582830c13713723a341bf85bd1d06056428085d097df15347418beea09b073c13f800e92ef25dc036502da3aa123600a863d091a40b42f98f13147a3fa409a904d04be189a826c3c107fa0c2a12fc89d04be06ba816c48d191f18f400a85f3191e49e2804c17102ae028a7cdc74707093df61648f7c947b1bec51e4b6f96de06ba789c4e91e253a2e1f490088c970fac3254dab874636aa69dc3fb00192b9e1d18754952f1dc43b682671d061d541138a96891b18ec31e801515ce3a2c4b290071a7606d4164854d151a1d54496838707d212341bf8749063204dc1124e8b8c7618f4732cad7126a23c43b8849b1452302c54f8b6702d21cd42a392289cb73a3474142958f92204414a4ae78c7618f45738cc9a46e251c8038d3b127614a41f481b50936162454a80c720122382607c9a5092a21fa5ecc199177b0aec0dc8194970313940364b4789ca003a58ec05716392b9e31d8ae6960317d48684ae7a29e48dc55bca8d125929de15b8b548e0b399402c467193de24d44788905124e126c19d9243136518762fa802b202912c612683be891b1cf43a0874d0c4e0fa457342ff9106211417ec32b209d097e1268380844b17d401440ff8aa6003c09a85bc818b41c44ae4015844a03fc1dd82ff0a0a12342a98a7704be16f44d185c70022123c25d84b71f36116c00a84b1162a0bf482c898f04861d8c3ca80c50216125c5958611830a235217ec48f091a116c745864105f912c61d790b3161e416200ac22501fe0eec17f8505091a154c53b825f0b7a171c0088f9b08b6005409c80710962488c82c44b1844a03fc17f8505002a123c320919c802b089407f83bb05fe1414246855314ee097c2de89a31f36396c00a83af216604d425886450e0a149c0078297234d12c611280ff07760bfc282825f1f36268c859848f08b641d217ed06922ca1824595927684bf089407f82ff0a0a12342a98a77156d03fe12f80ff0896154c008822514ee0bfc00a845b05fa171c2de8115027201c403784b1231618743088791168e1c2415a898f040a45fc24b838906c9184625882ff05fa268c12f80ff0aa618443a0867112da263c12189ae8ce312c412f80ff08ee005453b822505fa187422d902c8c3b11dc22d8e8b0f262f643c744b184be03fc00882ff05fa171c225855314ee16f409c806f00e2268c23b861d0c22089428284b10ce2488c5de4671844a097c31e919c896329d4501864924460a8c5ef4449981e1f8a17ec25f01fe112c17e425fa09a332430e861105fe00545c089a323160ebc12f863f08922e3485987410ce1112600a82ff1702268c2588a7720de16ac22444b18e8e16a47464449a09a097c23b8b811992089453b80150b7a04dc22487410f2201b4862444989620bfc4d183af0c22)) (q (ReplayFast.packedGroup 6 0x89c7d1519da36e46748ee8a751241477652989110ee229641e090cf11fd467625585e10eda1bcc894919ca36f1aa427185c50a15467651485e10e1e20fa7f7c7991fdd20fe6a187c9107e14dc23684fb0c09433e1649047a2922e348234c3f8616191c255870f187e255c60387510eaa28a411d84fb1c8930fe61f88f511d617848ce88850eda1bc437990cea33b2214865c76d0de21bcc75090cb0ee130fe1858647187e46744a251a7945235043b8519d89561c3c8adc76d0de204fc6fc90b9980e391261fcc3f0bc21db437886f32252433a61fc5e10616293c32384ab0e1e44a48ad90b9128a04fc514877107a630fa8bbc83f0a6d1c1661b8704a19f433c3b8514986fe0df40979148a1731784894864d0e1e45dc6fc90b8a2ef1c3c8ad85e12252193451487712172432e09f90caa2bf0f041e483cf122223fc1648b8d224937066e0876f04b6098c0ec48a58bee22928adc1bd0de63ca28a5c94508da456a8a4c21b00b144a601280230c6d44964d18f8ea247138c285510f89fa1d42873c8430a6d2d6622d8b590029433e5a28ab10a7605a4043858505da018444d8825058a0f8a865c3a11de5432611a888c95d73c1c3aa4aa388da1a743024a4f861641a43878aeb0e9e2b5c451895311e236840d383350cfe00543048a4f09fa250423290b9124e1e6442382271b12268c48b83ad0ecd211e19a86a3108e21343e280b718422a8c17350b9834e0cd430484651b4213f4433876d0de243241e990b8a1930cd43e488470d4600fc74b82bd0fb942e611a86a3108e350c3e44a4f8b822c1c3b480a5149d42b605b839b05d1428e2bb8fad960e16347004aeb95d60c2c834864709563eb42ac8ad712a623c46d0869f0d3a421c84bcc072103011470e9075906211ba7d6d06915ae228c4a988f11282368434f869d210e119455882bb057a3eb25decc07134a1f143e0880f0f5608545de501d91de2d3c4814aeb95ae25722abc335137d123637389168617155c185861915d640742f986af091a189c88e81ad1346341c2719094a03b155c1858aeb14ea258c80e8bb7223940762ab830b15d629d44b1848d141604bc431901d176f18fc57a4aeb8aae0c2c30c892d15d617cc357848d0c4e2edc48e4aeb8aae2bac31f907522a92bae2ab892d20ea258c47b828f12be1b5438b867f15d541d62ab830b0c7a1ae4575c48d2239155e30c830b15d61abc2f98627032e155c83a90810c7e06b468389a309c642543b68e3d158248b2840c61906162bac35785f30c4e155c83a90810822227433d84e3212a268c2e082271a8e457c00f90932123157c54a908d968a02dc68650818d5e420412689a30f3e1d82575c55723a905966a885e90cad021615f8b3515d605940428974a1031e7c6de5075861612342ab86af23a9155e18586b9091a18f430c8557003e1ac656b89168aaf1ae42f986270aae1d846de824d13450c2e35889650616418e553891ca09f16f40a98e9ca09b032c44d502d81be00a2804c369065623cc34188f09fe3239448b909711f11ac63588ff11c81401e33f8ca29fe30c2c3588aa7215930c60a985bc937f328c4f4867f137d2ece24d8bb318613d8619188fc991f0c8c47f46b186161ac46478965123a18f435385f30c320ae41c9862711ee0cd44e14ec7825a16da647c6b10d4e323a69dc39319930ae41b04c0f8bda3a6a5dcc9bf05cd1c2e067858a8c33186400a46b1861618f431d92128617123433f8c0f19921ac474e812f06160b247f68f610c7e2ee438583871a761d4c47a892b12c20a3c7634bb9825e05641bf83c117721d448484fed9f06376a385c3830cd61c2a185c48d19923a7435986b1181e17ec7b0863f025e19fc1858fed154b3e0c385866b09d63314561879b87820bfa185c1590b861e6c7f68aa506160f04218875f04d60ab2552c751115623d44848961128a1b740df8aa5169d3fb65dc875112122ccc1e7892a9ec319fc766470b9f3216ec3a385530e160dfa79dc66b07053b363a892169d630ea46fac24506f933266078ca7a3aa418a607c48d0c321a9c31e863b0d7a1aec36487210e4604bc6538f831992303c6edc2c91fe1303e7c1812f086205d41f58c0f0a9a3a0c2dd8ead001e13ba664c12f19e63322653c12f0cfe329c1648ddb1bea0dfa6edc67f070e3c3c0aa8b07246e34ee3a98964994f329c5dc4cf39d062a02607d237200d2ee64b2897912592c7e24d8a9f0c6e14ec7f045ad8c7a16b41e083ff07de2c7a5d6c40307fe100400682fc8b5b17d439e863b0c7a21ac2e985d50b5a1e5c5f8878b001a33ca2d6c5f50e8a16b409b8e8d06fe0efc02a81590c3b13bc7cc45ad8bea1d1439e806b0c3a0dda2d0c5ad1fc2168470d4b9b88b201aa2d6d1f50bd218dc2d0c7550ce1146689289b886ef003c90c425f802a189c1bb863d035e18f444e81970c761234123824d158610640e78b8105fa097c28c8b9b02de1dec3cb827f0b5a0d2404689bd073a168217ec3c10802100c17e4b81970243b217ecf6305fa364a5cdc89d1586097c1be851902de1d048e88bf10f16003c3698894963f2ccc4b38a8d11ce413c47d4b018ba62eb2544c37f0b4a21aa1bbc48d002a189c1bb8a888ce3126c49c43778c7a06bc31e889d049a2c743388ac3083215341e087790efe100420182ff0e92003c1bb84e50b79) (ReplayFast.packedGroup 6 0x90c39e899c9af7085c1be4cf78b8229fc5f4cfcd0ec2289c5f4815120462c1a661c53b11fd2d0e0cb82e8952f30dc37d8cf68bb7361c39d422f95862202026cb4d059a1d2201fc30b045e013401f923f0c82176c54b8a0923692a5e8348a970eda123415c877115ae44a451489411e6237f22edd0690e9e190438792370a9a17045048ea30e4200543b48b07070e3dd405284f1152e2b5c894892706623efc0dd800b057a1dc43b68a2907a60f445a189711c063942117c04d007e1904185822f0bb624cc6618915249228246bd4cc38d520054383912324391c1e4d185a30b4a1c1a2edc6411f261aa400a85e10bb6153450487690ec22c1c38e81551652448c02c83af048619dc39e87450ee2330c1e0912a8bb719048128f930d52005489186a90bb624445298fef1241176e354876d0da6176c77984e91f7a19e412187689de71db437986d314521dc42f091291de605744b8908b2402418615490e0a04b3e4c35480150eda1dc436983c1204a448c82350258e8a19dc1b787688ecf3dd43b34f938d52268c2e085a30b4a1c1c3b686d31142177c894914e8e0f0ebc10d90b30e8a0e0a117c04d007e1904185870724b6190438390250ee208bc7c9853914ea423c5a492009f271dc41e0822f178a1aa42db85b509c613a48e78ef31222457c52f8f929de71dc41e0876d0de61b4c51485e122523bcc5298a5f1bfa422c830891e9e6311ac7984ef3921e337c54289e3053e08e48708ef2845f17845e2822f137214e48a350258bc244a4812914f9346089c3b6877114521bcc53a92011de6294c6fe908b12413bce486853103063bca798c73b1e621822852c3890662105a383c6a9002a15342e08a810b6a1da45e28b0709c61c1c8e783af215540964d186a9204a08ba7c9c9211f2623fa845c5e1225211ac4f18f310ab9418647e8f9394060d0451d422f8d5244d489283af054a086c7c98ac311110136185803f0c8208bc8a7804d21152ed62a3873a809b2a5c514849b1816031c7258a330ee22d9c4e281b5078224140269070952f2b5c49a48078d3e181c11b8752845f0c2c01f86410b2a2ed444f893312ae301c3b88a290a62201c48a8dfd1a821f9c1ca8753045e2a7c60587391bd64532403c30b176a255c01f86411266201c3b883c10eda1bcc44f8a97145215349219247153e24949368739073a0cc46368978976b2ed4919803f0ee20f0483092712149418651485e122521dc409f91bb1cfe302c0b49060a4e346e424d8c0b1466031c0da804c976b201c01f92710bc22d6493a854d0ee20f044408137059a293c746837f0bb63a0c28c924702e62ed41df52758a9a13ac594812f0b8616ea938d2330eda1dc413385e1225228a473f926ca48f19041549247107e164c1a38f83085549b671a87c924d305a460552478d56448a921c0151aea3a4c61b5233807e190449c870f217304fc73f90b89cfb0b241f4884b9f06452241fc54d0aed201e185803f0c821c3c403925b0c9a178441f884b1cfa469e55389109cfb178423589e3027e2a1489492329097224c487892f027e39f457591a6900f190492d864d0c821c3c2f08807107f24e44a289e30352212a403c5e10c821c3c09f8b05225228a43b8883f248607d44038920a48704fc2f0846b13c648cc542483f907e24ba919c23915d6068455a8d7d0e7648b616c8560a37739f48dd498b88d6262a576c5630aba02dc576522b80da13ba90cce8319e616d42718707160d3f9e2fb8fe6965317dc275845916523382830c88b20c1212e4558939128a178423589e30aba06842a0853f0f562dd442584fb0d45482e2fb84eb1141467649c8faf1289456e4878a0f123d2fde4ab893917ee2512830cc0724712e6616690611732003289ac5f709d63c4c51e80fea19f3e7444050258e86169c8594fa1951a24827c9c2531586065c4f188589e2f268c15390249977060c61fc9970a223e82552c21b1345293e1669060807f0c2c3238a4f187e48a401f8cbb0cfe1aa43568c3712ae3a0c4bc8ca3124a2a9448a4cbb807e0c2c3238a4f187e48a465d85c1243a486265dc30b007e30fc527864712ae007c48a8cbb16112f867418f92807f0c2c3238a4f187e48a42a6803f0b82282435480150ed215dc583858d1c0205541a78f4d0b6e3ab402c80910bba176c1d78be1039a0c3c89a403f8616191c5278c3f24521c3c78b86ad186e0c2c323801f1d0619fc2f090cb154a00fa865cda111c92a9609783ab1bb62a9278bc30b0e1e191c5278c3f007e3c5c00f88e519771db43b886d3078232ea78bc30b0c8e293c61f870f007e12ac3b687710da60f0465d915b215132ee9148f832292467478b8745059a3e4c33a84eb197542e651490b8807f00fc44288f52196239a403c3d31d42433a01fc5e10ab212ac67d876d0de21bcc894803f1256301c09f8e7f1c8900fe3b885e10c9a0f4c4b887d7100e48ac9268da11bd2482c27e82bd0d4600fc222800aa45704fc6fc83a1132d48a635584e308fe16fc285519d9e2e3a0a867c971180e265a61fc30b149e191c61f86a9002a46dc8ce90cea43b3dd43548768a3bb157427c91f723b9433e3b88a75219d486600f8914a19f0f0493290cf2355484e0068d92a33b1aa400a919ca41717846d0833b05c60cbc6f4839b1add47de37891e98a2218c28eec9a30abe))) (q (q (ReplayFast.packedGroup 6 0x30c75685bb00223cda5ddc54d0b1a15dc22d90be9033044c7de830b007e19140e98e73082200d43dc89470b82153432180150ed2417c41f857f070e16340528bbd17751ee64b1895f0daa256434088af16460e4485f8717132611941188291031220444d28990806b044c18589590bc200fc4b188af1f7a190c01a867f12fe05042e38603128e15343d2860703520e445ac857f1c022a0475685dd02ba33d23d2c0c10c69180e2f0881887231b8479482590e2d00d67398fbd007e005401a854d0b8215fc82f8390806b044c739803f12c60c2c4ac88af1f7a190c255864503a6251c84688e1016a0cdc0dd87a520be24745dd82b915960e3c6e487b9006a03d430180cb16a5180e34a860315691e964708337128e02d40dd88af0b8a268c54a85631406089c3d28d7d08da247484acacb1569423673981131f7a00fc846801522464252301c1bb05ce35f43018560a11b258c4d18227128e03b42088529211a157a8afc21b229a263c42e4e7382260c2c4ac85e1007e258c4578fbd0c8612ac32281d3125a1e7c739895f0d021b5457286071e52065c0d081a9036a14cc297871716d60a04143843922be11bc3e7c7cf1051457e4578461030a238401b81f9068a37444854e73925a25642f088af22722d64739867f12fe2fa43038e510282171c48e8389177602948958b07128d44ae05788749ce73e4c73989470b822b7a739c9591ce61d827f7c85f132139ce4b188af134643844d28227123a36745608e0790ea2d4c0d0869515d91f3e3e787c91ba2072240ccb53057a206261ad09d0e75044e185803f02263fba41ac5cf102b20d440a4c138e7233925a9c5e116a52fa64bf85c7147326843b24391a12a138c5c94113807e4754185803f0c8a190c2558fbd17d219fc0e9897f0282044c36e85e113c2394438b8533225228e460981a10352096402287c5087220c4401846f186a0722089c03f1f7a044c5f4867f12fe178489588a70c0e06845ac8e51072215345838e0102aa2a0475685bb1c3a47dc2ee866b1dbe246468e87710a8e381a1c8c67f11ba181c0d48337114e25fc0a0874f12860e44236887506a226843e28e730eca207c3cf8411074d44ae4d186b723a92fa601f8be923a942be56b894097d300545f49123007e3ef45f492148723229c46e894312320cdc05a82b90e76176c1728541072221d42b14be98bc2044c7de830b007e19142e085c513462fa450182a316ae44aa3d2c21b131e1e925f4c5c10f3e43845f48a99215d1e96151821b03ea45341298853032e0cdc3d2512b92862694895514f866e23428a6c21b158544ae45388dd12860cdc05a8a950e72176c2b1819710ea094c565821b123143862e28f750ec530d64f0887501ae2d12089cb570225230e09b806c822700fc18586450c863ef4461811318232b5c4ad41138226280c02385c509c6005428541138eda229c2f084ab0de21bcc089858d128642748ee8d09168a1da433f897f0c0e39440a081a910ea265c06a897082271bc42f08347006e12ac60887690cfe25fc0a081130182250c30381a91ca211b47224c118b82250c6e18110918700fc46191d495bf15342c6857691873ef489590e115be19fc4d088c28c6b153431a48c3861600fc321864518221b7401b87171826230c61a4adf807e1e7c56f87611f79230e36e83451185451e4e28bd6a1c344ac56f8fbd007e1e7c3b089a121c144ae56f8fbd007e43263cf87649823065c4f04adf9f7a0c2c01f86430c8a268c8648c11075e092456f8345225a230a56fc03703f22b7c870c92914a62462608c03f1f7a1e7c2e38d9091873044461890ca19300fc7de879f1346171c1268d909f7b3ef4185803f12b2429e4b18b7112c9425e4508be09f7b00fc1858fbd1fdf2d5c4aa4fbd807e0c2c32184ab16ae42e44b04e5385b2182269dc86912e92fa646888d31ca623724c5c8d111a6283c46f403f807e262c69d864117d228249174be9807e34ec320893b13163ef42a685c11fde0e1c5f48721002a44e47df90738e722a7a5f4c5c117d13ef601f8fbd1a77262c53a803f0616262c32389590bc224b45ac8d3b0a9a17042bb90258b1a3e4e0c288e09a7700fc88e803f125a0c2c4c588f70676251c4ac85e116b21d3c457870f20e6069c6d0902509fa11941648f930c9a34ec42383c121913e4e47b833b1f2534ee8db904693170c2c01f89590bc222bc2ca89651316190449d909721c2247460382b91cfe1cec71a87e5214e302c5b385471bd626440c8914c84270ae41c989e905ca06845bc80830426489469d50e192b217844b2893b115e429c54f8c0b16ce151c0da80c71cfe38d44c881c512160d041f4830ea15b0b9404180b8a12f00fc18589591316190449d89650bc224b44579139073a39fc8538a9f16ce3b9c2a391c4a1171ba44e2498b807e44741858647095600fc47b896512b217844c58559034e368434e869f212e18224d4cc071351262e1a8830b007e251c19a898a886b1e6421a502592b223dc0d385e112160adc2ed4bbd866e23824c5c959153a178455188af1cfe262c49d864111ee41cc0d3846510ce2ef27f7c7650e421da27dec641245d3e4e4af895915d222f42f088af0e1e409c49d864111ee069c7c990ad1c893e4e3748cbb0c613cc61b08365078e0482779c1750861380e13a837e9b0f) (ReplayFast.packedGroup 6 0x86c7bb47278dee32ec741403f806a044c229803f0e4e32842ea85d30dee2654320916103620ee4650806b144237dc3dc4a2187721bdc5c491670f152656323872f053e2afa393c6f70b823a0c65d9152807f00d422986f702261e243c7873d216a32ac33b84eb007e3a0c11f872e88a7044c00a80350dee1e4c4ca83b9201e191c22985d30baa1dfc5108ca122461c9c55fcabf13791c9e035872700b202fc58347278e4e456c10c9250957f003466f808d10b20074424833113d22d9c54f8e7f1c6a06842a38990944317542e98e830b46442c8cf4453932a044c2a68015211a265480780350c8e074c3c983b90e4e044c2a680150e1e16542e18e83044e2afc2298f7912ae24ac48d85e107120cc415c8ac116520b940cb8dc9239e02947ca807b040a31d40ae83c1080e105c1af89091336060c0908a2105253de64ca89f098eb21ac3a0874b0146074406e90ba88a7467c63a8f1308a6129255fc1131d06265401a87930772456c10c81971ef210144b389f112562afc48d500f806a1e4c4ca83b902261bdc320900f0ba617540d8915319424584914806b22b601646fbc12d1bed456e10c8f94a2a717542e98e830b46322c88585f722c1403e08989950a9a0054807908d978a16dc8e790ab160d403e3208995006a1e4c807876710d5403e0898e83006a1e4c4ca83b90c8206c47ca821907e23724807800d080e0aaa807c54d002a31d427484b30b7a024c2be4995806a1e4c08986f70816074c32089950efe2d048938ca118c32164443801d1092220424d8a9f06620e741348e7f0bc22d9c31b854705c606248e24b419d06169410d921c932b1e4c37b870f17c23dec89a8227043619dc33c8f790bbe13a41e083ff080602344de89671ec600340c1839d10b221244c08aff1eaa105c13289948817044c2a6803519f646ec7418f8f224e32844438849108a22041ce8b40822700d437b811318c2102a792c05500ae1ee2205c113006a1bdc792840b16163f664d18cbb854a1cba544d1dd1511102e20581130c8232ea792c40b0226190401a8793197720644f88cb996922512650c5f709d63282205c113006a1bdc2058c618f2e2f4e154872e8817044c32080350dee102c3c98bd30f1e1c1c5854bd38f261bdc200908d0e7e47743c291248817044c32080350dee3184205878b0f1e1cf42e985d5147a3f62205c6f70802100c5e9908d0e7a1cfc3c28f13246a102c7c74c618dee2f4c65c8cbb18c204bc90e821d1e4a21ac39f8f8e99771bdc6408a45043a32ec792c5d30baa3f6265dd13510d6433c39f8a4e9973100420187790efe44d465c8519219d32e664090cf0aaa0b343a48bdb8e8604dc5ed8ac297a71bdc10d86770cf213a4868840108063f62089c03502262cfc37b87971ce62f4c7f38cb906662c043c583c107ee456a65cc6f70e7a19dc879821e97a71bdc8c44b3f806a1bdc1f78ad923761cf43a08675246a138c1d59148822700d479281131513268c58541139e4a044c7f380350dee1d9c5448b010f121e2c2ea8dc9201e0032544c0350c8e044c5448f25002a448c02c87671fce12ac37b870f0e4e37242aa812d12fa16ec2db85d50efe003459f86730e920b2c1554b3f84fe06d44f889571256246c47a914b146632ec15c832e9513044c79280350dee1d9c5448b3f02a6055c5e9878a967f00d40898f250ece3f9c67d86f71b921554544815302ae2f4c726886b0baa168c0068cb90cf209cc3a280a3202a031c8ba8bed168a2cfc4884bd39fce37242aa86f718a219dc3a280a302e22f4c807c40505552a2679281131fce00d43b386f7246a01643a284e319b619e40bf901505551d9e3a582ab93e245d2089cf25002a00d40898793236e268c3b341139e4a00d437b811318c204bc155900f0ba62a2401a900f224e17542e98cfb0dee454c3bf8387243a08740078d9310922d061348b40a43b19dc3a28384a2a700d437b900f0ba617543bf8a45043a3f6682089bc85571bdc39e873f147a16dc15587770e5d044e01a86f719023f640898b0115132eb43c54113806a3f6437b915300aa138c91a86790e861d140898a88a2a700d47ec8059025e403c3bf85a322921d1465c500f806a21ac5d684e921d616f27ecc6f70e7a1d047898675175a14048a44f25806a1bdc8dd91530f26477458087890f16175479285a316153c967ec800f011a003466f900f1e49477602986f70e7a36dc1218b0ea2a700d48dd86f703620ee458e915317122c043c4878b0baa459c8cf4e13801a37225c4c6f70e7a1cfc3a58b891e2619dc8f5917509d600fc7098f3ca2a700d458e91bb077206c47ca821923ba454c2e985d5137a003c79e5153978a21ac6e4915318f5477639e873f0e961ddc7899175178a16dc8e78f3ca37700d437b821b131e19dc33c84e921a20f0420083ff0806456e00682fea1a31cf45e8886aa11b100c3c48b0121f23ef600690d09e5f1d448ba47b9a46a1ee402c4e7387f2384e2ea878e914b154c452403f8e7e1e143a5803f0b6d3726440883b141e221a630c015224601625dec4031777003c00688889033456c49c47b98e7a138c630430b91f6243470988e682271dfc79785bc807f473c1bc8408806b00fc0898963061625647de864503a6190c7398411006a257c3dc89470a9a170440c8c0d17762b9422d857f1c02)) (q (ReplayFast.packedGroup 6 0x22343208bf70956117c01a803f0e1e211c730859f12ad2fde4d480348b3f33ec73088ab128a23d48a5853b117a167c4f580b71c89211e834870f12a6228c4a088f1018a069c29d8da10e9e3d6c6f48d09134611941138846911b00d4042888d13533d6c4d186c1075e2c3a446c45f007e2fda22fc0351e9617542e9888d0c8212ac22f8cf70ab2021401f89a912ae26f4813874b17e126a601f845f19ee2234320855909562afc4d44f4b911a190401a845f19ee021401f908d0dfa2eb4435874b203d2236323803508be33dc042803f20d222342e985d51cda3e3c8ac912307fe1d2c7a55159a2522a74499892516ce126c54f839d066225e431b85470d223b9c8e24f8f926a302c06390bb07fe396e3a582c91cd5223601a845f19ee021401f9069111a2afc4ab893916da1b4c4059122911b254c49a8b6d0da6202c85d468d8d1a2232705c5a51cb5117e01a8793007e1c3c22f8bf7095603147308957125625148a5853b117a27ac7054e61953a133222fc03508be1ddc3bf85d50ba61e4c38e8085007e41a42ac8f8f0956190473089a8a04f26a467d90269cc312ac2ac84cd153a24ac47a924d117a3684730868b1c3a11bc4188183008926a6834895312ba249c47890871bf225e470e869d13513e3e83480350c8e3d2c7c751538dd2271431b5123925624e448491cb18ae126c6e88b670a8e1ba4865c9750c6d42ee834895312ba228c49a8905093639fc5b38a9f0c6e151c8e34f4b8a9a0b247378b871d1a0dfc1c28ab91d060efc13985bb00aa3d2c00884ee88bf117c3208035010a1c744058793007e407a846c80b203f407c67d84cd204f2a7448488f5056e326280fc95d1ef3249c1ce925685df18dc177873a88bf00d43c980850e3a202c01f90691ef2117a405c74b1015117e3c9895312ba39fc22f500f8dd61f227ecca9d23392fde83484cd018a2a74455894512722fdc34690269f2b24940c288d888bf1e4c834845f0e963e3e0628f79899a2a74495893912122db46e4c49b056e374437486370e762d062a28b298a8e25d222fc71d0f2641a4405886b12ce0f042008403018a117c266cb0912ad117e54e88ab125624e44de89090936060c28682b71ba23d540e38bb10f92117c2a28447099a2ad255fca9d1611021655f8b41007e0214255864119ee41a43878dc9122a245c486891121262ca40c18ae913d61a347224dc98572372279dca1b11d53726558893f11d6286c490446993921d2c79d4085806a2afc5a08cf7007e41a46e485d30baa47d47368bc71e5e49245b38c0b08d21d2c5f6873b1562160c4908f531eee23fc31b86e9010911a6234878a9e5f2acc4974469978e11a4449892f123e2cac4c4c6bf158111a65e38b6718160084797867f144e181c3028a85028211a484788bd0342151c4c44f2f878222f481389210e5e0a048524e6d8da61bfc006800f10b22db44244dc9806a2afc3238b4119ee00fc8348dc91346089c3608e6d1e5e1d2c5f68fd90da63de44c089329ef32ac47bbcb6d125d3cee03880730dfa10243c74f2f9b922c043c4886b0dfe3cbc29c8d1c9e5f171c2e28b1102da101c2de84ef1e4b004422b8bce9623461c0078b109cdb24544458917121e409c4884dc99b921cfc18b4dc98f121c645854cbb8e962c0465d4c75880a1e2a5a0cb4112ae24ac48d8c750c82435265dc74b0f1221ac37f8cab880e26f263ac03f20d22d044ae891b125622ac49c849b130218dc37486eb18c30ae4198838902fa1cec7738e6c97a7151c3d34b898e9621aa55fc035007e1e4c8348b4112ba246c495895711560ae450d8ac1117a1cec47a81a10a8a151c0c186410f562afc34587c0968300fc1804ad985ca066455a873b1bbe2bea3dfc9970dd21bac4b8472791de249444c89028e4724ac48d840b87120cc4089c2b91f7d00fe01a86f7007e1c8439186a9186e1aac089840b07de2b647c187412291102e01a8e73028219fc20585d30f7e1c9c1fb878b16821d2c21883870ea622ac4ab894512122d1406b8b52968315349068b070af612dc2c98647132b0d1c21947bf82b210c41fb8726881739cc1f287890f1e0fdc205897d0e4f337c65189bc8817054c3df4113806a00fc3908113186e04bc59f86f70d5a1aa433f8727132a174c2ea840a967f3b643a08bf0932b0f943c48f8f0b7a1d046408f3a8e4f00fc61b8113025e00d435686a90cfe15342e18be112fa16ec2ea912709d601ac205c9bd12f20232089c113007e30dc0a080350dee1c84354867f08162c043c485d5157e19045948ca30e4e45d2089c113007e30dc0a080350e421aa433f854d12fa26542ea8abf0c822ca46519175137a28ae3a58a2a965324542f090ca957f288445589571256246c49c91cb0bc2181c728833105723a5c2a28547034211a44c44a219946407a4cac54d0b6e04a43b3d1590e09044e01a86f7007e1c8461b86a90cfe170c2058b010f121754089864113e23cbc393ca2b1379102e08986410ecd044e4f88bf6807f00d437b8015022600fc3cb840b167e1ee41f78b41248d102e01a86f7007e1e5c7398113141215342058ca112fa1c9c32090f322c11c9e01a87970dee2f4c32347058a9a114e2db90ab0afd102e01a87971e4a1bdc2e18704807f044c01a86f708a633dc01f840b0c821c9c65087b9224e31823dccbe10f12) (ReplayFast.packedGroup 6 0x255c48d895d0daa196438b8827041a0a44417856684bf01c401f80350e0213a412f837708be324c368874305f9117e02a850920cd0dde01f825f09d200d438080730cea19e43a1821f05fb2c744be425f89d200d4380807300e2190c322854d12fa16f474190ab0f422284151873d0f223f6c21081d104be093c0fc84bd097615f212fc54d002a19e42be81b3097a07e2062c6ff07ee1e3a01fc03f0c7a18ec01a80c506060bf42e985d50e5e211c22f91f506ee097c3648719025e3a7c38f840113560e1c2d0471f801e003438f8858908f18ec446800f1f791cbe01a85d50ba60c0c31d863d0c321534435845f06ee097c35e86c91d0616b66528f39160d0dde01a863b0c7a1cf43a28bf1108e0dda22fc0350b5a0c0e35c830285fb00fc062872f006a117c31d863d19322ccc65d8ebb04be1aec38c8b8f05fa1e3a75dccbb006a117c31d863d0e7a17d45f88c9706ef00341bb4b33806a00fc31e863b018a117c3978c990dfa32ec580878f0e7a0f041f7825f0cfe1d445994cbb806a16b639085ac99331a9c7bd9135081a3ef464bc403163f01a4527c555149d1cbe01a8aff0e5e0c0e3c983028e5f00d457f872f0b5b16b412f4aff8d7a1b240978cf28e5f17cc37b86a70cee086c5f0440d8be63c4a062c03f0c7600d406285d30baa103435c879316162c3c4d1824915fe1cba206c035018a00fc31d863d0c3217542e9886b163e257447a8939137a17a424d86ff081a0ccc64c4b1f8baa174c4f887550ea232e433f90f295ff1b4c37f8895801a003c44a486b8be61bdc3538c908e3f17a458f440d9156246c4ae8939137a24ac2f482550936306c31b86e918c1031601f8619006a031435c8793010a462c5858b0f08d2268c2e285c704920934313872f0e7a1d0c2fa86ff10d62c442778eba818b00fc31d863d0c3200d4206886b0e7a2bfc3c787190e3e189c3c786f70da61d2c0cb80c517da33e41718387086103164748a4d018930c648d895d192e23d259fc9f1155610c257fc03f006a103443587970e9618f457f9174881b00fc31e8619006a2cfc618840d1236257447a8cbb192f17a464b89089bf317a464b4bf79bf2354c781440d97ee00d459f803f0c76163c2064f4b8a0216f2781c9111fc2288c47f4df9842623c448287371365103631d863d13e229a41e08cf917da0fdc1fc803d0ea21d5433f8cb90dfa420c5cf840d207e2c32206cfe1081932e61c98cde98631bdc3538a4897ef00d459f803f0c7618f430c854d1512170c74185bf0d922fdc618895d11ea24e424d85e9197632665778908986300d401f86190d922fdc4f883f907ee45e45884bf78dee292259fc03f0c7600d43cb8b3f10322bfc65c4b3f8e3a00d43cb8721007e18ec31e86190a9a292454485c30b7e2bfc455892b1236257447a89390bd240ac44c8909080e1014588850d0936318431b4aff806a2b663cb89f095132a04583816d215529262f990b5147b19dc43e8626911b22343908c37025e2cfa446c21d0dfe100451e90d10cf10176274805d186225f2346c4e9212d11863548a8884eb09d474a85a31f9902163c986f70d522a243c4405d986e3c4a01fc035007e41a4042805d12a629d444642139282245c58b890480bb021453a8085006a084c1f7805d007e41a45248ad915fe174c2ea8a9d1156251447a89bd0a762d14346902b0dfe27ac19989090656036464c82c108c12bfe3cb8a9d171223d256cc6411fb12926834870f128225748e491f5154614ec2af846b0c8227ac4788df91f45084e0428a7500ba00fc8348213153a246c55989448427228c4a0895d2392245c551853b0ea2119471b8f030d3e0b14524405d806a02143cb803f20d233dc02e8213111b255c3cb8ad9122a0fbc57f89330c8223bc5fb85d30baa22344818e9f8592211a446d02b065606fc4464bf794d21e3c369901c95ff293424d86d30dd218dc1998aff12052b6644f8e3717ee24cc3208ad911dd325e19581bf057e325a56cc33519460e4c15c8d8913d21a3c56c4e6187821e3a5fbca4d09361b4c374863710ce240c199c74b0665219e15f873b0a8a2714605456d8dfa39b2109c085006a084c1f7886700ba1e5c67b803f20d22a7447a8b890ba617544de856d21e52e26534878f1212191e3698b4e842700fc01a80850f2e33dc4338647095601742ac90690426246c47a868d11ea496492683351b420ae474f868b0e7620b42a2846e90cf017401a80850f2e33dc01f90690c82219c1f78a9d1272293424d86d30dd218dc3c5874b12122bfe6058b671389219e01f8035010a1e5c67b864100ba41a4109891b1272293424d82b90da61ba431b873b1ce6151443385d3181626f406389c50b022422433ca690f1e24241e0914684272a7402ec03f006a02143cb8cf712ba254c2ac90690e1e1dac02e86470956084a428c5b10a15084e4788df9210e0cd40d38da1180e219c34e8997008a2144418846f087a10e44f586f50c61017601a80850f2e33dc01f906912a625743878641126a126c5b68aff0c6e1b4c02e83ef0f161d2c85d405d92ba228c48b8c0704ca126c3b58595057239fc39d89970f661f1455a85450a8e1f7c42887eb101e264437a8213038a017419b8de0911b18dc64a89f30b0e0b04161910c908f0ffc3a58fb51cd5167e007884888bf0ffc5c44085810a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e44849183037e2d3c1ea863905ee17b48e64557806a023c30c85f306a61c0c458863f007e155c3ba87831522189c7ee8b3e8aaf1c04381855717f215342f9874913e20fe40348133013605da612c8e51d9223e25fcc54d17ee1acc6c78241131d155e2f98cdf001a155c6c948b1811e186401f864911620d4c93f8619006a1c0438184a7114a410c4f8803507f2186401f86490be61d543a883870cfe3ec431381ef08552fde2758bc5209e3f9a458c54d2432186e0d68d8e86a7023c01f803516960d4c30d88b10c7e426a458c03f06a6415430dc08f0c3200fc30d864911620d4c01a803f1696242430d88f5065606fc48d82bf128a26cc1eb83d50a760bdc599c0d70e762a062f68a3d91361612458c5f317be32ac382461b86a6023c30c863f1666129c93f85f317be2a04612870486a700d401f8b4b011e22c430d863f147a29243aa8e371f0e1d445fb839509fa40241b4835319762a1c45188f10426303c3e04bf794921d448048369057e2fda524cff112321b5448b4a3d811e186c31f86190be61d4433f8c908c3700fc88a808f0c3200d401f8b33094e22945fc861b07f20fdc821461b806a023c30c803f11622fe430d806f152217cc51e461b8c3200fc32480351666129c452861b0e7e17cc8218a490b6a16dc2718d0b1d3a19ac0a8923c9a172e140354a498c920a742f98619100a17440a98159247a10ac2de866b1f61186e3c4879107f20fdc21184211492012c006861b23652fe63d0878f15222922599c5f300e613a44dfcc99043e19f2458c035007e023c30c89bf0f421e3c3c48a890e7a2f7c45849bf97f2023c01a803f0c3226fc59987910e7a342c3828bdf2229342e30c8cab222933362f48ccc9977256c4838df911e532ae2a68bdf1baa2a042598c2497bf170c7418e9d1b1e090433b4b338a9a2a241fc83f70b8616fc5ef8b10937f00d45fc8411011e00fc5a586190c92129c59987910e7a26fc74181ad1522189a4dfca810e0a2fb408a815d184a194c84f8323137e222c48c890f193f29545d94c259152473a599c08f0c3200fc01a8a8907ee2ccc7414bf9811e00d401f8b4b0c3201c403987050b863a0c612878f078210245ef8b330c7e2fe2612c035011e186403887051d06170c039803f16961e84599863f184a1e4439e9115193313a44504c2587822f7c5fcc75120120da45538bed23092f7e74e8a4896971d2c7ed8790966719240d682a30eaa1d441c3867f0e3f363c5ef46d187f2045e66f800f001a3d8c4448849057e3402047c117007e19140e980350e3e25844ab85e1011e251459986d30a663ca431886d1179624242508c248da3255c2f086d31e5225842ca850d0e02430c4ae904908be0e44571865705d6072436885ce966717843c78fdb08bd023e38f89570bc2246c01f8961022e190c01a8b330da62d2c5e589090ab2255c2f084ab0a663ca431884a1093e27140e3808f07ae2f5a047c9571156023c3e48697105211bc7284bcb8e961e3413e8caa96971b4c2a6891b115625842ca80710a1a1c0428f90c312ba16f42da8153027201ec68586570cb214cc2e7843b17952cce2a6871f12ae178448d8117007e190c01a878f0f120f047ed873d12120afc5ac8a890b7e2ccc397892b065226d446f858d1ace15f2599c9570bc2258459990c312ba1b5432b8b6b099612442934b3389d2324a4ecc49f138925be68e891a872f0afc64f425f8b5e223208bc117007e19140e985950f42104412f906921860e5c4b08957123625744a286d50722412457486570cb21c5c28785cf0416205640a8290872f00fc8a0825f807e1e8408b825f0c8a00d44b786d30e061df43ba839712c222ac4ab891b128a26f42f08f290a6605743188b59036a1244452884712120afc62281c70a76128424f8971138a02b44d8c6970c0e08c438b443f8bc2117a1cbc03f0c86097c08b803512de1c0c3ba877d0da61e8432289b1178a465483b84ab0eaa1d441ca8397087d26c658e87030da612ac3aa9077072e0e543a8867f1fce26c421fc9d912aa459434c87c1105a11c421f84390c6127662f086931e5222340da88469363003475c884892df00fc3d0811704be00d438f89570e5e17843c8874b08bd223684e896f120d201627189b0822f00fc08b90690c8620144b0895d0daa25744b090c30ab212ac2ca8d0b0cae21ae299850f0ace27642e74805807e450408bc25f007e190c32280350f421c7c4ab85e116b2045c38cc54d21462a0208bc72f12ae246c4b08e83044e0a8c40286d30e061dd479489bd036a057404789090e32211c1288243131d023e4ab85e10c62127c2508f2911560afc0e389c512ea33d42a381170156023a423c34123ca0c42402c72f0f221cf43a0874b121220140ae8e83114216ac2758227123622ac2a688810646211c46f80dd00ed211e15f80d1159639d467a48059d061cbc4de91eb0432094491e472f87ee0fe44de471f807e2c6238cc34108551b46402883c8b431d4c5fc86570daa24647c5892885fb00dc5a5425f85fa00fc12f90c320d2191401a86d10b4201c43a587910a3e43ac2de90ed02a62f348c046d1a0d2430c3be8fdb0b431d4422fc91b128a2c5c48442fd807e097c36380150c860bf4322437787ae25d217ec07120d21c143d084110ab2430c25581d31d06342c113875112c2) (q (ReplayFast.packedGroup 6 0x31da4cdcbed1a02266a655c915111624644888917121a1a046554bb18e9630945b28c43027226be606876885bf087c834803f011e00d42e085c50b8e26bc33f87590f1e1e2482c83c10e962fb453e899b1ce60fdc588850d176243dc647860705be2c325d8d0691a3a10f45588b75912e2ec447f499ba0b2259c52890a516ea0a1c4cd890696eb0e245ba4ba180e2444a4d7c08f006a26bc3ca8a6e935f023c4d185c1007e087c01a89af04aa359c4b3905914a22fb468f8ba107121d747308b75a0d22b04172814916ea3474446836106c6020c107815f11362daa6b3c74b1a3310143c849af811e171c2e285c1007e087c01a89af162230944b390590b822fb468f85c50b8e2c440ae89a30b2a2e841c3875d0f1e05b42de84ef086e0f045f6906905ca05241098d1d06c20d8c2ad8083041e048444b8d18842741a41094d2789422daa68fc915111624644888917121a1a044d28cab99ca2d4a612c74b080e1e424d7c08f1346170401f821f006a01c44d784090f1e1d745d0905894a324a4492888f124229444934ba194fa2fb45d04b7592a6228c895894094fb245444589191222245c528c6bf16451396038801109ca04e42de49af807e087c32281d3011e1704175830b006a1d2c6fc89a28b4f1b54413430b922a222c48c8911122e1b543408b2307222dd40d08f29134a119453e421f811e00fc10f86450d5e17cc30c8627113a19ec18585a71c0a09340d7430b811e00fc10f86450d5e17cc30c8627113a19ec271830b131f38142db824d02a20162185c08f007e087c3228035231617cc35782610c32189c0cb889d0cee1c0c331815d0da6263c67d85c1134609344d7806923ca01ec5288ac111ce23ec490830b169e0f5429d8a8094a32464472890d051e3092331c08d1582337a10fc08f006a087c30c86af0be6186c8c5862713463f9c0cb8e05076e05442db8555110e2b0441d421f811e00d4439821f0a9a15542a9883b1ace221a10fc035043e00fc321808f14a20c5c2db8bc50b6a1dd408a866d0cc61d2400a8769056a027c1c38c4323ca2bb46c98c779a020d8a576cfad107d294604789a30d6e089c2e385c1006a087c38187010c9a16545288d91070e090c4c78aed17da259c6c98d0106c60d8417182e5031601fc0a2880d124a223c4908875092d203620b825702be2032576c74b0f1a101c006808d1ace337a528c08f13461adc11385c1043e00fc3ae8a5117da259c5768ba19a022e82576cbed0da6245444589191222178448688f90bb614cc4d28ce5188a21d45764a51811e1d7401a87750efa268c35b85c70b821c0c3808a51135e0ad46c98c77195617844924cab85960ad41c48ac119564794275898f1ae616f263bc08f0b821d7401a87750efa268c35b80150b8e1c0c38086d314a226bc1658d1f158232ac4d186b7002a31dc8f24cab801e32aa68fce1918ef18c424888a494a31d1433690c7170d087e0478035043e21ce3ca8d26843f00d40478c771a3e1cfc1f2821f0f2116ce2718674843f361c1e08743043e2fb44b38d9310e619fc4bf875b028216cc75948738ed219dc1c38872843f361c1e08743080a087c33f897f0eb605045288eb3066216ce15c85b294a324544458603122116ce3a1838905ca02940ad81150b6629441af421f8ed219dc121821e9b0f1d0c4d185a71141347e01a808f18ee347c5f68d931a02361c2db811506c60e1c3b4867f12fe050459a8eb3924a223c30189209b0f268c2e386b71bf2361c5d04d019b263d4c7598d01060d3ace68089029d3702341e18f629bf31e243c8875d07822e826c9c9151a02244268fc035011e31dc3a587890f220f0420284071a3e16dc4be8115011a2cd466f4d1f8782268c3ac875d044e364c5d0cba1124a347c4904ba185722b041c490a5032e0d841408ba09b2724544458911121a45fc8498d09134a39ec0c18eb29acf2b04655d1331092007435f888899230e244944c778a9a17042db8767178a473a5fccbf70e92189c5e68053035d2fde3a285f520292f562f486830b412e26598890c967f148c28f845900d926ce038806f0e1122c68e785bc84c31c0463b408f84c200fc0478b3e86a702645ea85bd0a0216da047c353007e09845c4870904aa01bc45886490da6023c30c87051d0616fc11389b3099613bc21b911512c2246c47a895d0bd222ac6668b6b1b3e347434285470f56226c0bc87c0971300fc458864904c20d4c369808f00e2147c4d98b3fa22a246c4a2912112b926ce30c854d0e0a16f42e190ab027215f403d858d222a258447a895d11be2dac2f4902b1b3e05ec44d48b1811e18fc130803f2349155e2c88f8884c3023c458863f06a600d438187010da60984455891b137a23d40ae8d9f0aae1d2c3ba8783121245d45c482bf065606fc4d98e9b0c720f5425087cc8aaf0d4c3698261011e22c431f88f50aae367c01a87010e0626f40ae891b167e242415f832b037e26cc17b863907aa4732130c557011e22c431f8353006a1c0c38085f30c324114548862710fa263c1308069035e04cc58e85b6967f2cfc2a98260967f17cc3a491e5178a2c745fb4557811e22c431f8353006a1c0c38085f30da618642a68bf90aae246c4de88f502ba2cfc3a58909057e06fc1958b4f05ee288c39a80d707aa2a0259fc15d11ea246c3a482b523ca) (ReplayFast.packedGroup 6 0x1d2c7fd4f158aa23c52144c74b051101de2a880769a37153468d4c21866a3082224c351089103163cb80c4907f170441f4c1580e630522e7c4f50b9d3bd62258ef49e1f09447874fad932e2ad44b881c31321267e1a3899e9f472ad48df89909f3f14cc2384ec78c52189450587430bea171c763885a9b8b1abc6e24d2786620e2444b894118562dac4c984a11a4d070e37081c30c653e3e3708ed50c653e2636f897097971d2c5e54f87815e14ec6848e97034244ac0228ab5107a3fba77ecefd1d2e000406a8da49ef7342474b89eb156a1f2479cc6eb038e284a789c5471582068457d87d51e07060c05c440d8d4e103277ecd091d933a5c6b68b529af317cc35786211af2188a75dc3890e1934b684e8d2d11b9235649088d5064e23fa75cceb30ed205441db4eb38a061b2a730c2490e65386613e86b914b931063108c4108b137e6281862095f7151c57d4d79a28a35ce8ff8af990fa19ea193c2bf064e2be2655ccab1231356e008855514fa16f25e5c7890e022f2a6a9cd4712c509e613c81d09a3f258436e89649977255436e8958995b01c48cb4bf9928e2a644704bf784f63c725e6c06900da01ac5884b97805a13025c4c1f70daa257a5bac0e90145167e006859e94cb2cdc3064a518a36084a38fc9350dce24ea2add07912b1155e4a086e7128d139615f8cfe856315342e0831684fb1b0c2e28760843f101c04642138b6a35e42de4165978a32b2047c03f043e0594185803502ca1cfc3c883c107ca153401f808f043e14e43a182132316186413e8cfb0562139433f85570c2606dc38f45579232245c36a898889cb33ec3b48627070e065c5f38a50856315542a987430eb2189c0cb90eb21b601a4331427d82ca00d401f808f043e1cfc3c883c10e86084c8c586190c7e156c2ab8c25022a0154875845482cb00fc10f84e5136600d413e85b50a3e232c265808f04260c5c3ba877d0b6e059430c82df0da6462c1588bf90cfe26243098a49166233344934a49a13a06dc4ad498992322e24472427d807e059401a808f043e084c30c84e513660b7c8c5827d0563292467d8bed13f632ec2f48d1d156215147a98b7484fb00d43a5808f007e087c109861909ca26cc16f918b02ca171c4d182270d8a1b4c67d827d0e92189c15a8bcd032e16f426582b10c2626244cd82e306aa492a4cdcac1124d262638f8ac11aa6248238fc95b1ab6249a309c8f10bd2266a158c911134a262213ec165006a023c01f821f0426186427289b305be462c2e285c71346089c362874b0da617d43098a7d0b7a045409c807b13120ac413e827b17ed0ac615881cd0e3e2fdc1c383c114c9266e55988ea9313222c48c88e51222245c63b8b6b1b3e14cc05b925282cb00d4047803f043e084c27289b30da6462c31f8989062e16dc2da877d0eea0454265851f133639bc7cf87690cfe05924c4c035007e023c10f82130c7e1864272918b134617142e386c5035a189c39e87450bea29f42de81151312266a53ec51f09dd262608a8b150aae0f045c344e5811e00d401f821f042613944c48b9714f932ae4948907113223ca53ec5b50b6e0c5c8c5861914fa1cf43bc8c2500aa014c094812d056632ac5c084ee995746bc5a34c2594161da43138bcf849a0eda53ec5b7022a462c3c883c114fa44fa5cbc989011e13942db8115006a00fc10f82130b6a462c3a58c251ace1e445a383c1172e29f43a44b97979a45ec5adc05509dd29f63078769070e2944532c2b906c5294648c88e51a8a24324c4c03509ca023c2db8115007e087c109918b0c7e26244cdd0531a22194c1e18556931304548c5874b106b1e441e085579a222cd482944e5806a00fc047821f042618642ad84e513461b142e085c5231629242ab873d0c4e065c560892911ce23ec84c89268aaf0d243248619006a1e445d0855714ca16f427785f5179d155e008835309de12a42de85571042042425e810c89cb268c36285c70b8a462c3a58c251ace1e2458882b10eba139438f917b16b5156e4d186c52316186431f81ad0c4e1cf43c487910eba0f048b3871f05023444852905285bf17043824213807e191410f82130a9a14e416f430b8aaa154c87590c485bf41a458d81d305d60c2c8348d1c842700fc322821f011e00d416f82130f2a0c5c3ca8d8b0822074c4d190590766089c369859514fa156c33f87628ab741a42ad8d1f0cae196438b84f50a1e083441a82908ab7254c4518b971281084e01f821f05be26cc2ad89890b6a132c3b382129313156c01f821f011e170482c899b14f9156e01f821f05be26cc322808f006a1d2c2ad85b70b6a147c4fa870922063e7c4d78bcc8ab70bac16f86d3007e19140e9821f011e170482c90690616262468f906905723474528833107120b942ad893f112e32ac7948b6b0a2a349e76a8c609a3f427468e498992a6228c4a08989124d34064948bb1830a23722d3c92706522412109cbb120d2084c4468cab15620afc2d389029763245448c891717622b92655c5a7127d31de48890930abd2dd66938b749763245448c8911122e23e48498465132627ac170c9c50b0d0b7e01f821f20d2190c047803505be45ac18b85b70f2a04545768bb117da259c63b83870ed219fc170838915622482170cbed20d2245447c90931956181c1708efc98ef259c5f68d1f17da))) (q (q (ReplayFast.packedGroup 6 0x17542e992c1252a4b0e0068f479e8e4122960d2bd0f4215342e984a7257f16b4026806a8b5b153422c85b109be331410b85ad00b14af62e984a70a9a1d24673883f009a164c21480c1252a11642d884df139a016295dc9571b4223d295cc13316d14ade151842b03c2094a506ca0d1b454ad64b088f5166224aa959c92b064e2422958c54d0b6a01cc0378beb0e094abe3c483f70f414a968618d510cae178c95289549a93206418088ab125605f40c185311a91435e18090d712ad33de3c98cf69d9b17048618ecca55b246c59a892aa47b1e2c91e87a0a557004416752a188024a8403552a987520a6421552a795f638d2949cc07252545ae505876922d645e25b9cb730aed4a8e74185bf0b82169410b8cc50f413de654e8f7893ab167c4ea89bc9c43255c86991fc9a473a0c2d28217053632041c04ced937a0e7467641a59b46069449289271caa239a0d2d2a51a464a8c71081a516454a9629a8932a547388459885350a2614cc0be818311262662305c91516be182a58ac21309de2da402a8b14a5430b347054c978a9a00441668137192e03a44dc929f8ae2028a073c403026a039a506cd510e2e283472a8e209d233a44263529d8a9a15dc2be8c8b017a17dc5cb529b80f20c6294cc2c91c154a5e2e985d50efe43fc0e5830f06220b2c65a52958ba61754007529395f62ad2461c54d118545fe8bf89029fc72bec7f148c38ba61c04274868d0b7a17dc4615291801a003c013528f956a4a360d08afaa51717cc60f51839d36337a8b2d18311964592942c54d25094a2610c829704fd4a1e05e857ca50b2e4c2bd52838a9a169464585710e8a17dc051806a812f35d433c8d75012e19f2792c4090f0e05b42de8f2516d12d6e2a6857f1726030c22b8b5aa5033d341c0527f8a9a487c583527da41a030a93dc55309d62c82640cf0f0e59187663f8c810c3949d61398a40a4e701bc03482cd0f6d49c649583cf121149b684e85848f6f1edc1c25261920622fc46c5259921622fc4704f4b84361ab433b4b8f826e2e3c4dc44559902115463fc05518fd2e3e7a58b8ea313462447d4b999c062e62073c0e702ed495e49b8b2712690c9615b89028037249c192801aa26b17147ba89a30b8e25fc10d9134939f273c3a390470d6a138c3b492730b71273e3a49125139e1adc3b44df99bf204bc50586210ed212047ba4df98b72115427f8df8967f147c2de813724862cfa92ac51b097d494e283837ca4a32a844ad524b89be142a924c00f001a02340098fc110b5491e2fa806aa48717d4036523792ee11dc0364a41859a290291acd5f08ee01aa919c20504fd48be4998903158e23ba00dc01b12a5489e3a0873d043a3062912c24f190d3e6e9048f9b0b6d487639f8ec30b6d48661228507070548264dc821720de01aa8eec5f304363a7433d427d84fa1d928e3d1c30c42140c02c51c38c4a093c3104b1f963e03fe037807101fd413e1f7878c9d671d941d98eb3209d46ee4518998a36f227c4cc432186422d528d9c29f039608028d7c927153a2492701ce03070546762fa8888a32f171c5135195990e09b22b1c53f0ac601144188470a3132a3448451858fea06aa8c1c8c9055d2da62de8b690b6d4606581892695530b241fd8aa8a2ff495448251798ed2142c7ba4ad3863a2b4a8bac903120a1a04483516b89be3dd28b3c5c71346282c0d68622a2cb09c4100450784a20efa247c507091d2fa65f490e0a2c31d747ba84e31f314576014802b062944d689a90b288f711ec310515b92b232ec3b6515989d243ac2dd514ba44e2b5c93045d18b7a04bc2e84b7796ee0bca8a3c9eb09a544fe35d8c1c8d9b015402986cc90bb3e6442e51358b560e025f1c8c9001e2ae47b18f7d17c5215e28988570de944ce38889788f6f3a3411040338f6e2ad401981a303bd44ae6de827d84fa3dd2893c2b7079e448e18e901c969b2d346955113850e1c5a870d0e10ec1431e87c859f1db3431c16681371db1440e20084030b3d43e603785d501fe325a868c4010806023207fc4eb01fd431e381821d00d617dc275867c86f30de433c47cf8bc218c4319881709421f3a5dec4011779205e2f089810c6214cc40b4f9180da17dc7c850c59d6e0b8a85dc0d92399298e5318b2aa147035c4c88e3aa13f268c2db426d840607fc13681d09c1b17cc706509b91ce426447d5097938a264a846c82715d2134a843cdd11eaa16140e2889a9ffb0d147fe427584ea005a841c9590d5e257a833c6af1b8a416643e8676a09f16ec5b28c42a09300340078858a0872b6c3168588a07f0a8c0d6899ea07b0f1c59a502b9a12409c6ee8996a04f1a5c0d489e095031cd4540501f806e34825c2c133170940262e090089ff705d47fd4c478c76311a785c2bd1e152e263878b889f630b2c7d84655a042195280ec2f501b2035c81e4c6180463182056cdc7015931062fa8c40973304dc5cc44ad804a12b25cbc027172d2e161308b849cd71d2c7354aed8b822bb2808c06f220540268e1883e9ff701bc8084e59837e39620e1c5ed03852f7e2f98bde80bb174c02e44698f2611a2423c3f3108d25de87589769fe715d48ae4ed18aa63b427f8c5e920553fbe7f9810c9e17150478547a58b861e9254bc053152d3f7689389b897b317b45ec4fdb825e48221f8c3f117893ef60ba90f89f63) (ReplayFast.packedGroup 6 0x41404c916b00d50266200806f00e641a432180990da6232c8b2863113fa45fc506922f16c216b204cc79110161d04626837a8013002401f85d301323a0c2ea88590f2e0a9c30a84890e612166004803f01323a0c11385c319ee219c12a86ff0536216439686c91a91219e2ea85d3252a003482489bd011a126c42d801d183638d437486eb02fa1f2242cc6ff0802348a04cc009007e02642ea85d310b2185494a800d2092337c24d885b0bd2306c31b86d30dd2219c1998f6290b3002401f809919ee153442c89e51fe6408c23e84850af6164c07685d50ba62b1c006904919be0234605849b10b600742f4817d183618dc54f86e90dd6219c2a3866e958f2bcc33f825514422b1a579c6ff0e5a0a6c02c8ad1825a01aa563c93912ba246c495849b0bd2306c428863693cb153458385771726164c06080bd238e17d44c0c83b0816221a42cc099001233dc2ea85d310b2095494a800d19be26f4046859f2032216a42cc9f120d224e44ae8957123624ac24d8a33183621463748c608c2b1bfc3cb841b85421cc204cc009007e33dc2ea85d308361ddc3c087310c2a02641509295001a26f42cf8a9d10b518563c087770e8200242a687290d761b240978479942a49fa04cc009007e106c3bb87810e621d2c67b809908b611e414f919a8133106c3a58009007e33dc2ea85d30a9a2c1c2bb8593020e03ec06081050c2a026220dc0090baa174c20d879707de2fc43c5848998b2412220dc00919ee17542e988511b1a408c7cc812f083611f4242805900d6216c42c801d1102089c5f1849b1816036460d8e350dd2403a23cd069245e260454e85ad19d1106e0978009007e33dc2ea85d309120bac1ff82c91d3e39bc5f1877b0836279402c441b88b611e420d448988b6002401f8cf70baa174c7368981158e0164244929505361cb433f8e5112f22492563c45b08f24392428c009007e33dc2ea85d30a9a21445838577014a164c0608107017a1b2431087450bea491c440888722ba2f8c4b38fc493cb0a6c4f24a158ba604bc0aa85bb1c064a5427749e58e621cb43bf85071be92606834893912ba255c484849b181626045b3908b146521462a68009007e33dc2ea85d3160e15dc2c980fb0182041c0828099142a185630a88fb120a2b44481461590a201648348e6d0c2a0a94101824f0e5921468348057232a18569178a9d0b5b24d456388f0813324e44ae8957137a126c6058401183628cc37481b516ce0c3c4e28908801302642e091a50ba6129c00480990b460d742ea92412542003204cc5ad10a2390c811811501321d2c14ccd110ca60afc14c88a7126e256c4b09009181617a4105820f01ae27948e24299857e3d2485e86d51aa10266004854d0b5a390c8118115090a11f442885d50ba6490404f812d013200343a480590bbe185c30a8af307ee0a646888fbd04a60e1c72e878b1cd61b4c5f68653217a41ac60d50bda42e31541b18bb3126939761fb877b1cb93ef6688820504e60c645f68fbca01345444b04fbd86ca3d261c9921695e7153400485ad10a2390c23e9023248212142ea85d30f42027c096800d0e92016430b8615217a00343c58f4904e22bca721c8510b5a153458385770b26041c0608e430eee1d2c3c286531d9a0ef621783bd0865390e0048b070a9a15dc2c980bd018203ec2d68b932482390c2fa8749238e4aac32484051ff9214600485ad231640242c9885108fa490400485ad231640242c988512046121481087770ef61dfc2ea85d30a9a027c096800d0e92282c02c85df0ed2090c1248e5d84fe06d472e89af1aa139768358636935f06d44c948518a9a2c1c5c980c1017a309450585f50ed22ff491545ad801226bc428854d1cba1d2c329878500122c1c2bb8593017a174c2538ecd0b5a390a766c96720aa414c15b839d1f7d39760048b070a9a15dc2c980bd10a2390c2a68b070aee164c05e81050182041c2e984a70baa100403592470b5a116426f91c70f420164324878b035a0a5c46581f89c8717542e992951e8d16b6583854d0aee164c05e806b248e16b2428c00920421dfc42889af9b1a11f47cc924090a3153458385770b26030405e8a0b22d645e4214806b0b621eda004cecd00121754428845b2046390c0d289af0eee1d843b28c0d1cb9390e83492c6935f2d9462189af1995214600488511b17430c6888ca320a92146004854d034a1ea6688840b20a506963ca8d8a80133b347de9069034a1ddc3a580090a9a2c1c2bb80a50b26041c3d4865320aa0adc1918e4f1f7e390c82947a9947e1d941c3837b8ca6259c7e141a586f6069422785f8834b0dec95e82550e8a3ef42ea85d30a9a2c1c2bb80a50b2603ec08380c1020a0c4c0d286c70ca6415415b832305ce393c7df819720a60e1c3d4885106fd06962bb859301f61d141898643034a1e2c51f87610da6459433f8a0c834b1e540d252bda52a17e20d2c6430ca6259c15b82e505ce0e1c0cb87690cfe09b40d2437b9f7a41a41bd877b257a002622d92c700121d9295ecfbd06f6174c38484a70a9a4af4861905512f24afc8294fbd8baa174c7de840125850dee834878b2582116c1bd92c7a18618144aa89331912254a1bdc78b2582408c0978d8d1f32116c2a6874908523dbc1bd929508f219fc365824b04fe06d4962d0690c0a25544c98952a583)) (q (ReplayFast.packedGroup 6 0x24dc4878f61194627a433f8693032e188c49945ad877e0d9c082921700123b6430543bf80120d9c381806f1db2023c16f8819169616b216fc54d0b820b7c5e29193090a263c6e2436780120d9c2ea85d3077e1bdc01f83330c2a3d8c28c90488dd71e5469443bf80120d9c1df81a5242e1bac553890e8dd70d9c00483bf034a1baa399cbe30e963d8a1b3c7a908b600242e9836719ee175439989f1115624e449589bd1236146424d8c0b04aa0cc41c482b905ca05f403e84af0a5a03c433747338baa174c76c92950e651ea600485d306ce1bdc01f885119ee129c2ea88a50e661ea2428c5c31d06168c61b88358cf21efe11f872c8f53129c45287bf0f5241223dfc03f13ca129c452854d0e461ea466f800d0b3e198c71b8531003a2a7c73f928e8f5301ac2a68b73160d1cce76c800d209202344de8269003a126c198839d05c62a7c39a87530c6e08e40c492a686cf0d9c00483bf10321bae90b860b8a6a47b2289ccdf081602321dfc5d50ba63b6494a800d1e4241221b3c0090a9a17041b390210ec21d944bf815102aa16ec6ba8ce686cf002428387770ef61dfc2e085d50ba60d9c27185130b2620fc7138c830be6381430c8155077d144e00485d30baa1dfc3bd87770a0e0d9c27585c10a9a144c6ba85f31c0a1abc30c86230e920e1c0cb8429059616b443c88fc8a2717042a68ce7017a26021b3c5c1250a164c2ac80ed06ce24dc449891f121e41241988389057209540be82e50306377c05c87d50f921b7c2508c1a86cf129c2d6854d05d603b42e08b9319ce116c2dd81150936302c54f8c1b018e008439a87390a8e144c31b81b504ca0c64187866f0e8a027c214834502d219d433e88a90cfe08141b3860a8b5b414428cc49b18162d9c54f8c1b0112036439a85132195141e3bb877b0efe17042ea854d1db2146494a84290e92411c5e886b50cf216ec1b98768877b1c141fc83bc89b71d2c3c8436d879a25d214cc1c515f500ae1ff8506801300ac2e082990012023c741836d083e1e5c1538a930f2e24e44ae85e909132a2c398441f93e224e44ae892b123617a424d8a4d0c6e1bac428436d805617048d28299801200ac74185bf0532107c2e083ef149e0ea482a836d0e962d2c1648fed1ad21c242d5852300da0d748a0441f87de00fc3cb82a70f1a1d04758873286db0d44329905506460adc208822706da2f5c1798d5100421d545438937038e03647b2436d86da228c49a895b02c6327a1b6c755150e1d441d288a7126e1a3c52681630f7d0a66015836d0b8216fc7418009053200fc20f83c107fe136c57f847d09123e742b6c1371ab61cb411f8249158512264958909110222fc56982cd026e237c0638076883f0024527850709b611f48674299805617042ac8299005617043d0836d0012293c3c786d3083e11f4920436d8056170474185c306da12241e083ff007e002426d8aff238618a42fa84b1035a090456182fe891300fc0048a4f0912141e175874b0592202c74686ff0dfa04d45f1448989121cf48e184db883e136c54691ae89b741a449c895d1256372448444898f221b4c20f91c30bea433a20fd231157e24d45b6895286db00ac2e08225844a414a14cc3c10802100c1ff905312ce0db4329802320aa0e7415b8ad32492071c1728185029205f403e850d1b290896546905480570a6401f854d001216dc2da802b044a1e5c534903509123fcc5f591ad14da15ec20f82a90b2600f408444898a9a00242db83bd02da1c121dec79719ee15342db8705160e15dc0948e01020e0ef2112c02b044a153400485b51aea2fac286829919ee00fc2db81150912477c1e089f12559122639e874b06f6259c5f68489194604744f44489921e245c48688f91ba2126c2f489f3168218da1bdc92b1212246c1e192ac844b0a6467b854d007e00ac4f283010e4500ae14c803f0a9a00242db85b5025e04d404c802b0f2e0fbc3c7878d0ada1cf48e340998a9a44ea015c54d001216d404c85b7026a2d1c09789b9053200fc67b837b160e15dc8e380a51c02041c39e8745044a490c0158315011a26f413489671c9d0dee14c8cf70a9a00242da80990b6e04d45a389b917020ac6676808c853302642a680090b6e04542da82b1020a12241bd916916960a621bdc0090a9a16d42db809905620414244808f1b161c144d98129238e1cf45448790856302642a680090b6a0ac43d084db06f645a48d6907b169610221bdc00909b6023c158854d0b6e04542da84cb13ca3fd41bd8b4a89b702642a680090b6a16dc244c9b9026a2d1c920436d9eaa194a158c54d001216dc08a85b50562023c1b689e522d220d427f873d240e0efe50580590ed20934311436d9aea1ea2158c009056202642a685b70b6a26e40978135168e10a41df84890ef20db43a48769141617e2244cb4706fa3dd426d8f46877f0dcc4e98768813300242a685b500e62fac03780990e090dee36992a48133002404c80c50a9a16d40398beb0b6e2e3c1fb8b070aee380408392a920de4902082c7950561026604c803f19ee153400485b500e62fac03785b70e0a1bfc200812f24121e443a0837d0a0e0efc061c29b0e59026604c87a10a9a00242da807317d601bc38284010f1a1d2c7668652813301cc2a680090b6a2fac03785b719ce20fc38280a5029e024c90480c3020e) (ReplayFast.packedGroup 6 0x26bc48389cba3de2e0a4d7cc5523de3f0c484452d890611e41358217160e15346ea858d1c0214b47a6806b1fda10ac620863f06991e1e3d087868f7f17542e98009252a003429684ee8f0f00242418b070a9a37542c68e01080211e413b878b1356055474741f38a9a027c0048483160e37542c68e010b76174c8c590210efe1dec3bb87870f7e13bc2fa87491152260494a89af03e5260648b840b124d22a6494840b12311efe36187be83e715342418b071baa16343a28095184a32d402982cf04460c3c13f834f03db07cc0f686248f0f002404f918b0a9a37542c68d010f0e41fa435c18512511e1e004809f20421dfc2418479040a15345838dd50b1a38042dd877709961e1c16687490bbe1b5433047878a9a027c0048dd50b1a120c5838e010b76132c810877f08f208147a687690cfe1b5432e46ad92ce18fc0fd819705cd11e652086ac834b06040bd8cf4813f17542e98009095615642ca809f0da61dec23c81a5252a0034009885b13aa21ac8cd41a5813e09dc004877b08f21e1c36984ab0ab22604454847525420692454d06908f212ac2ac81a50b4615345208e0b0e8a22a24c0c09f04ee00243bd84790f0e12ac2ac8981148206924c0c0091302271e23a806a9303027c004877b08f212ac2ac89810349263e28a85ce9303027c13b80090f0e1ab2454c63109222e6a356c54d0aee2c1c2c68e01250111e62e087610eca1ab412886ca813f027c2e085d30baa002423c8011001a4a8444a4479813e17042ea85d308f24a547694479813e17040048479112b12ac2ac81a5a1861d4448d82b90349224e3a8906c88f316942df840125463b0c3c5409f8baa174c00484ab0ab211e404f9295001a337c2cf801310b6007434085e31646181470e84f908de20a4433c5e3251a347242cc45119ad214618d8cfb19f20fdc18945a192ba178c4ab41a5a0d21cec4b085470a66214204fc479001215342d08f1510b2116c23f8ff3204615ec04f812d096e12e402c90fb00f20694433874b080a0c4c808834e90cf0cf41a590ef060e394433f91750ed21d841c38249049a090c3bf8d9904fe080c0da8add11990c1e481830724c12166004807b0022174c255854d160e2e4c04a84ef09e2140c3df90690bf2018c2ac8bed10a3271c39d843d08de20a488a8819a0ba22ac80189568f7f069488345a188f217542d0845b2046332c6218c0d0ed243ea2d0c5d3001214b423c854d0aee2c1c3dc858d172605546068b5b196a132c27784510ed2430c83486c70f7e1d243bb87850b420a7493e45a18b421c8a3dfc741059e10142c087a98f421e2a363c6450072130a296c05508fe1ee223cc5d50ba611e494a800d0b3e004c42d86811982116c2ea85d3001a4a54004854d0ea226f42148ce70f72015450a44798a5a100423c86c70eee1d2c3d48f830f7e04dc4d547a98012015402b847f17de2c1c09b8f15014a26ac1c387a88d8f11e42a686c7009a1efe004806b08ea41a429690c3080215343dc812f0b76331426582050cbe1d444ae46c78d8e00223d4d1ef05ca0adc86c89088af302f42c685788d8f11fc02b80550a9a1b1a23cc52d21861004004854d0f421e2c3a087a90f7e11e474747bf826e04bc02c821706fa092413f81b50f72116c96247b98a9a15dc5418b068f53015402b847f1d1e04dc5f7452d8a5a00242a690e10ed21ddc7ba83af076211fc363c04d17dd14b63638c0d0a591ade0c288fa8a5b10042e980090a5a1ab42778f9900d51ab62a6847f0a062bb42dd452d802211d45f78aed13990d9e74e91ea85bf3d2c5f0417194424aea004c00905be1bdc01f86b70f520d9c2a6852d02e21e4439e81650b863a0c61b87bf0ced05c600482df0dee00fc35b87a90a5a0d9c04283c107e20fe40b6840702e21ab401e82ff0692463405e81088f5317cc35386230cee1cb443e829f113914b6296800905be1adc2a687a900ba1cf456c8b008f530b7c35b803f00120d9c04286f70f72170c7418c370f52467c3cb87288f53002437b83670f521e4439e91ea8f7315345e291930e091ea62a683f104de464c54485c3186e1cb2296c00906ce0b7c04286b7007e1bdc49c849b0a5a01bc3d485f30d4e416431147a980120d9c16f8085007e255c51987a9036a00241b380850dee15342de86ad09d623d403481bf1f6224223d4c2df0d6e00241b380850dee15340b681290f221e3c61b901b0e7a1e5c33a85ab0e451ab667986ad054a1cb2296c00906ce0b7c04286b7123600fc37b854d0a5a255c2f986a7081a188c33b89bd1f962272296c0851272126c455870f0c9a1dac5b68a33036a099429689bd0a1a017437a873d10aa2c04030879702fa24aa296c939115603144958ac1032e493414f81fd03f600bc01d834515fa14b41cb89088d6f00fc00483670dee2f8446186ad1e961cb439e82a5175a1e42346c3f90f411856068832d1cea272a305c1330b790efe2f991c285bf0efc89b8367011e00242a685c102ca0b7a1dfc3bf06ce00245f080570b5a182c1f783a9163e452446187412092316457b460b80120d9c5f085ad077e182c369870121f22252305c00906ce2f842d687a100a62bdc3dc878f0e7a3a74125824f08061a343219291119207f45d645ad8b821adc92e43bf86ce002438183bf07ee1e4439e810516963b6404792170b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c004854d0b1a15f431a808f251603dc081c07109d22c8207bc08f014a3e3425f80f7006e040c24884a9158a13ac1f881cd11420c3c3698bed146e24544ab839323f918d604f8009118643e43664377813e170474180090a9a01cc0378ed90e06023c5a583770c6a0044363873d0e82228407484a90b564a7c25f46c7a55e1e4231ac09f00de3b6493d806a89670d2c0fd4377811e00242a6858d0afa12fc05e927b09510d9e04a81138e32002204ac09f06ee02542d181131d06170c2f98bdf1d3a363c3818af882270d9c08985d3012a168c7418377013e00242b887030432442c645867f1e1e1cf43a28ac50d8e0a2466c84b3097e48f41fb8a2122e515c62ea85d323f112ce381928286cf027c004854d0b1a15f405e84b30e064a72144c1cb14560a243d0429787ae1852128c4eb00d502561bb81130baa174c004854d0aee163404a89bd19be3d5c65c82b910a102561bb854d160e2e4c04f84e309d6025439e825100d602fc1b3805884a302543c2874b0eee1cf404f83770a9a2c1c5c9885909c613ac05280090aee1634363806b03ae02fc14e8059086209448f54095813e0ddc2a68b07172613ac14b85f30e9202540354297813e1c0c1bb854d160e2e4c42c84e309d6029400485770b1a1b1c03580bf012a024402c87490432199c14b851b880a401214bc29717da075c1fb827f256e0e1c8f78fbe8a0f2fb44b391911cee45ca1bbc1130baa174c04f8ed9252a26f4006801306ee170c74185a323ba102e5b890c686ef027c76c8733055f0024191854d0aee16347ab8b371812151c2218c95094205ec4ba41138baa174c04f80090a9a170441f8ce70b1a044c5c984eb0dd60abc2f98c2502aa3812157c859014a1bac36381d70e961bac15787490cda199c3b4876102aa3d341db877f001a072c94442af812a10a20ebc9671f2a46442f09129081606ec47d88d31812128445f8b37093e2f4c81741138a0e2fa204fc113013e00240eb848321f9027e00481d70906044c7f9845b013e15342e085b7020a389c2da92b10c6a12e425b8beb1d7201c4029813916ca1d2c1a581d121de0c1c1578cab15ca27ea0ebc09f00121e1c38c85bf1d06044c04791c30b8615342fa8bcd0e8a1cf42e08377169629f46ad8213022a15c418c851b03ad15c61e083f5222a4ab228dc73d0f1a3e9c3d04377813e00243c387190b7e3a0c089808f2386170c2a685f5179a1d142e083770b7a11445b484bf00e216342b88b7486ef01ec8e1873d0bbe024c2be858d0a3606b4314867f04961efc3698bed0e76445448d890911be224c31988bf0a8a12841bb47bf8f121e443d0842107ee07440fd451ba22a30c2228c51b08a22da23c3c7870b82044c44a80088f0f002404f871882db26cc0b68790896b0d1c63e434d801e3b4a17ec4011af508be9048f1883e71b541c882110cb9044e04f800903e6120c17e85c102260024241854d0e962d2c16483ff0e922cfc3848a4f248d044e04f81f30012120c2a681130afa08bc25a8137017a16f428d84bf098218fc01c422f801207cc241854d022615f4052809f05fa08bc5c7834d0cfe0da419182b7177217d45cb46cd801e2e5a089c09f03e6002424182fd0b823a0c2c6852d096a0d34089867f0e7a1d046e586270c7e22741268bad06f914b6004858d192d12d60048483248625da1a6c009013e07cc24182fd0ea208ba089caf70e1227d4089878d23861e8431f834d255108be2e08e830012120c2a6895d12c217a436a822f11ea2d3c484874b05920ffc3a48a4f0bea2202117c1ad0c7e470c31485f51e1e091411742fd8a9a16dc4dc812f0f7107ce0f985c121be07cc2e085bf013e153417e84b50e962d2c16483ff169a1e344d987490f423e0c0728d6906323e9c0e644b585fa07cc2e090c3001212ac2ac875112ba2584455895711be242436a8f2915ca071c297853320da10e4237882910321f242a3886485fb00240f985c10b1a0bf40f985c122810bf683490c325760bf483641f38a9a027c2db812f1372002489d87b8834b319c36a8ace822717d47f5409f82263a0c11385a30b82027c2ea85d303e614b425a800d04aa44544b088ab034a237a25ac5d50ba612d494a89bd0026216c65c8c548a5b07cc08985c10b46002404f84830a9a16342be80bd096612d688a906d09220d7403544b3a52a2e5a0f9c1130b4a16fc7418009013e120c0f983ef198a382c12082450e8a189a0f9c1130b823a0c004809f090617542e9854d03e612d4200821714823ffc2d18e830012120c92392a1238612cc1ae41f3822607cc1ff929883e7044c2e0809f0baa174c0f984b5a49226f20f9c009090615342c6857d017a168c2ea92472542307c1ae863f096a0d245cf4113813e00242418b07014a15346ea858d0ba638042dd84cb03e61efc29687870d9a0254048811312ba245c46d82b90726214619b8fbe82270fdc4c0874b0b020c6442881b5132624644e58112930326bc4e585e91301272e4b08393123126065f686d5199a198434188df1212246c8f7835586aa26d2366c54d090637542c687b916b6014c3668dcb1153189c31f81ae8f0f1c8c4548bd5130114b604f854d0012120c5838dd50b1a38042dd87bf03e6216405285d50ba610043c3852d059a0244701838713a626be4d789cb1209274e50e8e6a935f) (ReplayFast.packedGroup 6 0x4a44082859f0c76130a082d291005a178c3448da11576211203cc0230012153403c863b248e307c6e58625227e470c2c6867f0d923a0c5838f4d035e0a7c082879707ee49f2082ce830a9a2c1c0118cf7020a1c8c3a9839323210416011829f1c020294004854d080228bc50a838106960ad413986ac80f3008c37f80791d060a6c01f810504971e5c1fb82138e56053e7878430820b1534004802300f200fc7418cf70ba6041414d86ff21ae053c2028093048a1cb20a7c14f1f51073e1a280372365072e80f83490219053e2c684cd21ae00dc2628491158a28cc0da82cf03fa1d240d9878504fd041601180791d060a6c2d185a50dfe33dc2a68401042e382c950838104fe1d1422c8387036a1244519875512ad027e28d8a42812b0c947104079804633dc004854d0aee1ee4583858d00a602947a6814f00f2088c04a879705420fdc90640958dfe075c20290d701270a7c92f40798a9a16ec2658b07014a00242bb858d00461bfc67b84011c0611e451789ab056a08143cb90691c4245cc83f86890cbd008e049807906ee027c2a681cb00462d2c44987010cda182c00640238396025403c845b0012120c049809f06ee0414047847f0a9a073c380800d02ba04cc2b885b7044e15bc74883bf006e008a0e7c1cb0126025403c8377013e073c1098c7b0f7e3a0a109c095001201e404f8377020a11fc0ae8571044e21420e7c09f020a002423f854d0b1a1e9478a80bd00b2073c39e87910f121e841fc8421001a04342748212839f002423f8483013e3264649800d0b56037403b87410f221a343c441cb812a116c0048483012601e404f8377020a11fc38186c716961cf45f681cb074a073c33f8e51052d073e5c291eb19e5072e00480950906027c381847f012601e4363873d169601cc1bb8105011e16343d28f8d00b200dc10c91eb039e092c13f81cb07ee1c9c48a41059db218d2049c07906ee002404a847f0906116c04f854d0b8216dc08281651fba3c543b38093025a31ec713897f0e0612e45c2826d0e7a34620e5c45b0bc22d6419380371f1901e604f85d306ee17540068ed900f6002404a848308b601e41d281cb0596224c14485df22520c9c4aa895711de38dc15c833519460e4c34c89e71ba50c9e7288609034e199a0e5c09508b60024241809f0ba60ddc2ea800d1db201e40e583a50e062fb419383f7052e39443c3867f1d06168c885429792aa227c46c89571206498414b8e3a8f0f116c24183270a9a17845ac845b1ca217843048197034e199c14e87ff036a1e1a3ffc47f08ea4a2413f81fd191a2062333c8f50d2623ca1d2c919123647c448a43279a020e94183869322e5072e0048095090601e404f85d306ee175400687031db211fc22d87a51e2a01642d285a31916086488585df0e7a1d1433f824b00ee031c06f8bed03960fdc13f81b5064e181487b43278c0a0bdc48141cb8f42259c3c583c10c0a0bd44814079813e174c1bb85d5001a3b6404a80090b821bac78a807917da120c2e0845b12ce0e9433f8769002a0e1c13684b91c5501e61bb88930bbe174c2ea800d080a0b2c3a5809f012a002424185c11e2a1bac76c825508ea116c326854d039633ec1a79015062606d403c85bb0cce1da41c391290c6646447ca8609064e069c56588cc864f394430481a7057220fc47941cb80120254241809f06ee174c2ea800d0e06170478a88930bbe28ac20282cb0e960bac3758ed904aa01ec23f845b0c9a15342ac81d31cde4a5c0e585bb06364a2433380590ed205041c391911f2a44a4728860903420c9c79481c90ffe2b3c3d3432784720ae4172832710d620fe11c86950dbe2ad43e887c916f2058c0af835e864f237405c86951a5d09b61a58967074a19fc3b483871d0209b41934819897215ea2d6c1fd03fe0a8c1a54571a44233ca1dfc8190bc218245af8aa724990dde1bb8009012a120c23a845b24750dde004809508ea01a41bb432796fa2f9c18381a711c6233419388e686ef15341bb85c10b6e0254004847f08ea027c2b887a5077d15c602c85ad02710dde04f809508b60024241847506ee20fc0358570907f17542e98ed9218e47cc4de43778012027c04a847506ee0efe3758853030a221a1d2ce51060d0dde004809f08ea174c2c687a512fe00540138e9086cf4acc48d40f7946e255a04ac09506ce0ddc04f85c11d0603dc31a808f077e216404f809506ce153400480f7069a17041bb86351d06089c3698701107e0034012815d026616f433683a511271d2c6954859813e02541b3854d001203dc1a685c106ee18d4741822716961efc0ae88519696008e3c3802307491efe04f8635001a326439e879107822fb43df8aa711a222fc47c47bf91be3b3c4844635918643e4006434d8b1a4a1a07bc09f012a0d9c74180f70c6a023c1df83670a9a027c04a80f70c6a040c1bb85c1069a1efc369883f0922229403443a597da21448f68755154e234447c8615074a3bfa428cbed12c2246c46f89090c2a14cc19b9094907f18c42f08819922a2a9c4ab47bf86ce170404a83770c6a153404f8103069a3a0c90580688f0f1b3455388d111f2453c56e46cd91be314c4844635813e02541b383771d06089c2e088c321f23d5c4de800f0e660cdc15b801d0026034460389b51cea058c67a40f7812a0d9c1bb809f0b82)) (q (ReplayFast.packedGroup 6 0x1caa04ccc3716750246004802300e201e423a8cf701260ee404c8777012a0024011807100f211d404d8cf701260ee4241845b24521bdc2a68c3700b233bc10c91eb00d615ec12985df0e8a02440cb809f0c120c1a04dcf1500d50266914829b00b202566fb806a8127002403c84750906116c2ea85d3004601c43268cf70b2a3b6431a90c70e6626f4046801d0bc209a4191839d1ca20b9443c869d0d3e060c6ef81a1156a20cc4c88afb10bd01e62ea85d3004600fc03886f719ee01e404985c31d062f7c2d18c3724162a5c33c88c9137a4a4443e823f03fa3cf2049c0790baa174c2a685130126008c03c803f00e2153404c8a2b1c1a030c2bf409380f217542e9854d0a261dfc0118cf700f20ee4004807124521bdc2a680950132026c61b8059043247ac12985f3036215fc04980c3814a075a04dc07100f215342bf8b93017e094204ccadf001102562a687250536328402c806b017e15fa03cc5d50ba60024011803f00e233dc76c8635252a4a4401684c280e301e40048023007e33dc2a68095090611fc03880c50f2e29a404c809b0b6a16f42e18e83054e29ac8c3815d1ce61b4c144409b8f2e45a45f58a6b0e520a9c367409980461e5c06280090906116c67b854d07de1e3c8d686fd0b7a04d487440718012025423f847500f2008c2a6809900e245a437f86fd0b6a170c0898bcc80e3026400480950906008c67b8fa9012a01c42b780991fe6002423a848300f2008c67b80c30f22026c167911e813715345d0809a818702542b780991fe6002423a848300f2008c01f8cf70a9a1d2c86b8037018604e452884c68187153404dcb15027101c604a8099001211d403c854d0b6a16dc5f5807101361d2c061812d00d9030e241917c8137002403c854d012a16dc08a80990906008c67b81048133002404a8475090601e40118cf70a9a02648b486ff0dfa16f45c7813505610266004809508fe120c22d802319ee01e401f880b0132170c74185750426030c09c809b001211fc10984750906008c67b8a4f00d601b40b840c39016008c67b903501d60b3490c856c813301e404c809481370f049309109198e41fa04ac079004600fc67b854d0186025404d879714d2039c36986fd048e170c74185bf054e2c441fc878d0e7a470c0ae803f051341a45f68a9312ae242479481c7038a1cec2a3889b01ed091e1de802281cf008c3cb854d1ce61c142e18e830b7e0a9c5358b10813702540618079004600fc2a6809b0b863a0c2df80e70d92470c31485f5048e2f34089824b8dfa1cb2089d2b91621039e0738095004633dc7d440e7813616fc74185c3012a01e40048023007e153407391c3069a17d45e640e78012163404a8023007e33dc16784c8812b01e4004802301ce02543cb83ef0e323a0c15383a90861039e0118009007e2bfc38c86291b963a0c2df8241035a09343a285f5005615b43cd837c812b030c03c8023007e33dc04a82891d0600ac089824b0dfa039c0b8424b8012008c01f807905123a0c0158113012a16fc0618cf70426092a089c02319ee00242a6852d0225092e1a58e83007e05c418f82a50e5a19fc12781fb036a092a18fc0390986128c01642a184421062144c02300f2030c2a685b7026a26e467b8b8102e1092e3668979235d025603c8009004600fc2a6858d0226025409a85bd08a212fa089cb8f026e49542de409580f2008c004803f018616340898e83005633dc04a4213826a100c7618790812b16342648037012a0d2405280eb0219025604a8f79249a23d418f890882e3003c15841138a9a16d42db89b9026a2d1c92a84ef005a4a4465940c3804633dc03c8009007e1534039806f0dfe031404d85c31d06030c6b3811300220d4c5b490ab027205c43648629035a0aaa09cc58d0395044e061809b0b7e170c037807300f2008c01f854d164213bc22b91c70012008c01f86ff013601bc03c854d01862c842e1813908a2359c0628cf721ae044c0b8c98b06020d9a089c58d1ce1030e011809b1d060a6c03c86ff007e10043c8874119020bf204dc11300f3008c2e985d500f2003437f803f04263a0c14d824b0012008c03c85d30baa0034061821300224a842418cf71f52084c2e1802319ee01e42e985d5001a00449508e830536030c2ba800909061bfc01f854d0bf205c404d87490eee1cc2136c03703f905c623f80590536120c690901f09761cb4834867f02e1084e01185d30baa01e40068009018611fc811812d00b20a6c14484831b1a1bfc94284b719621cc2061c00900f2084c011863b0ba6175400686ff04da170c74186c9018509b601180090c761bfc008854d05122c1c05f8b930d9213bc31480571f9206ba109c0230ba6175403c800d0dfe09b4741829b05421e5c1fb803f04250b3e01b90d68543008c2e985d500f200341368011254233dc004854d069a3ea2136c0230ba6175403c800d0dfe09b414bc797054200fc398426d8ba601e42ea800d051209b204fc405013d09b62a6800900f215e40118cf7160e2e4c265826d0e962d32144c011004633dc09b8f99059a10041bf84ef0a0643cc63f426d860e0cf483f917323221a242f18af11f16197c47d88d306b20d5203cc5d50ba6008c67b800900f2116c24190e90012271c03c410586020dea03cc5d50ba6008c67b800900f24a544de885b005a) (ReplayFast.packedGroup 6 0xf4004858f0baa2e7a0f6c917122a243c5af85e313c5075e49089111e7624fa0e5c53b1c36161c32981b193d627644c9419f8a8e1ce4194836d203905c624f80d901ae3eb444d8697033e181a0b2c8f913d6425a09cd05324b647d4897853b1c362d140c18ae913d641ac24f86810daa264c598871715c6271414689848133127c250853b063a3a240e28dd11052226c7cf8dae802b005425580090b2a024404c8943213a256c2f48d1d168a246406390db0272100415b89070e96039a09cc5e9001230d2073c2c901ce1d22089cf0d132d026604c800901d614ec2ca80150956024470d8e49168a09540898927122e0cc41c484a1093e0ae488d817d05ca0e5c057866e82272d1406384910a7600242f486d51326128424f8d1d036a271448688f91f821d2c202830f06323b444b78745056a0b2c41d847708b2168c61280530446044c13f877b1b7a1d841c3867f216e3ff44c4411383da0aca075c9211a4e244204cc00921b6165400a84ab0122095404c8941124e3c245a28113225603ac3bb85df0e920b244828dd101ae2a02089c8a312ba05f48998fb319e903ae06380091282100486d912b0eee2ac415a82b70e922414073d24724ea0c6204cc0090b2a0054255809101ce100470d8b4501d217a404c40e9818e264c250849f036a271402688fa8133039c7848b45018e386c248853b1c9210042ea85d306623f0436a89930942127c0da89c501d644ac3bd80990eee03a204cc2bd057602644c881058d0a2302075c7a11cb62422074d0db01d21d2492381371c0630f405140e980ee436c3a28f7d08ee116426585b109be3dd47c083810cfe081432d40e7801210042ca889712423f0436a899316d612844a28acf036a01dc04f8587018e2714061c04d11fd027e36a8acf03061b54198809f0e2e333414685330f79027e33f86850d0e1da455a83871dce2bea04cc7170cb20a04919409184aa01e4048809594922462048d06901222504451892712a6245c4cd8f0906620e2415c80939f0e0b92048d06900460244559891481232c8c572853b1c921afa03cc255080201c44a1909d12b625549368f091a1222f461f407180e2250445189531e1214ec70d8b45204e1284684849f156a46ec06a8e7b132101c6011802b1c362d144c984a1093e031c4e281b5120601363a58bdc80572c8c0d0868115d222f457283510a76392470d8b451d6e3c2443a8ab501aa1f444198db504221b640154023912e248449f868116c62c8c57286d503421f3a00ac009002a344452491f50a6a17a479740158baa174c0048401002a1e04465913100460b246e18318805719744c78cbe802b002400a874b004744c432982b70a7627cc8fa40158802436c00485d30f161e8403b80150046004409b82cd14823e64277921f1c06140c1c3804d0c5201c444e402388021e2c3d08077002a436c015802280ef268c2d289cc805710043c587a1001216542ef924720a647d492d912f030600ac7ba875b00ee492c0354077889e122a015c8bd15d22ad441987d122520d443b4867f00d6181c5428b53086e068449b8541228e07ca011c7a1004616ec90f87490802273415a82c900d6137c7ba80591f021b2c312819712ce00ac17340238ba6129c3d080090b6204bc3a4837100d61da422c8a0b091d005611280150eee09f432140158012436c01180151f02142c92585b100d60b3470183870c9201c682991f5066244bc6e180a30a3602947e18652804710043c5875b0046002409791f5225e2c34015c0a502b5008e50586428013008c03886f7007e00ac2e18e83186e00243cb8094801300ac741802300e21bdc2e18c372416024403c8009007e33dc049809900d2473c03b8791080e2cf48c6858d017a072a03bc73d0e821d2c33b81d110fa08fc03b834b03f60aaa03bc0dd00ed02660388023007e01e4048802b012633dc37b8e830b8630dc8cf84e91069024e74180230dee170c61b8cf711860b7c87c821b0e7a1d1446492910cf21e442d58bad07060a9425881fc80571534038897d012201e401186f702ca33dc4de803f18f62f14015879706661e3c1e083ef05fe337c8038f8480571534038897d012201e401186f702ca33dc4de85b7022a00ac66f90a10782136c8c1402b8a9a01c44be809100f2008c37b816519ee26f40468331073a31ec5e2826915720b9405282e3032e009c4648009007e2f8416f802b0e7a04e43c885ad1759024603c8009004601c491486f719ee15340378ed9018a359c04885c31d0630dc04c920b152e086414d873d0e8a17cc2d5806b0f220f041dc82530362024c2c680bd00ee31c4063831b17da0bd4484809b954e23e2049c0e90146029428340918012024c011854d00f216dc0388bc50dee3b6403790ab245215342bd8ad10121024e0388ed900de15342298079804600fc03886f70ba6175403c87970126170c7418c37012b0a9c3954093804600fc04986f700460ccc7b18009007e1e5c157845b0906167c2f08e510c1219fc0d38f852425024e01187970dee106a048cc3700b20a6c677407980e2008c03c80911d06168c54b4079801201e423a848308b6008c67b85d50ba600344de859f04d200742f08e510c121a7434f81a125261cea048c02300e21bdc0049229007e024404d8cf701260ee403c84750129026e61b80590536))) (q (q (ReplayFast.packedGroup 6 0x5c40e18d12855f0034016801d0a76009c2af8b2b168a2d2470d8ddf030605f422d8e1d09f2412425084c3007e004c0b88d1308e2070c6b2429f802a174c2ea9295001a00740048bbb063e0bac3998cdf053e004c06d8a750119036e15c818306620e240be8b5d05ca2d1470d80af094219bc06d83c50fbe3c44089429f802a174c2ea831f252a00340168027157223240048bbb0e1e2d24824829f011a462c1fa805121fe19141a18591098d0a7e00485d30baa2eec18f82eb0e66337c006929508220a7c2cf912110b617cc3578663032e0aba14fc0090ba617545dd831f05d61ccc66f9295001a00742f08e1b09420ae419883891f1e0a7a18fc74f0012174c2ea8bbb252a003400e853b1ec60c7c19182b71bba2d1470d80d701b2128424f8327011a462c2cf8d091ef63b22193c00917763d8c19182b7203a036406b83cb15022ac218fc0090ba617545dd9295001a007429d8b451c360c7c046918b0b3e37740b8431fa52a17542e9800d00122eec5a280d71c36128424f80d912ea264c42d801d03060e5c66f81710b3e17cc357912b0e0e1da47ba877b0b6505c606b84a1093e03644ba853b0bc234240b886e11e510a6e2ef8ab080ef0084337401580ee0a6c208825504fa005403b88731db20a6c18f8703066610444b0891b168a031c2c088f51b1214ec848431f8536005476c807710e60c76208825505fe09f629d8c07161a386c5a28e490a2209f217fc91b12120afc159c53b0e7617b470d90bb16890a6e00a807710e6002476c829992222a9c4a241b1857e301c7198e3b036212843e480d907ae161c14c82fa841f14ec6038e3314c906c62c58c091a1901de12a807705fe083c495888f1c36301c25081b11619083e0048255002a3b6403b820f0b2a0b3c17582ff0536386c012849109422d1415982eb04aa446c0be866e853706144458e1b09422c3414d8b4485ff002400a8ed9122225145078920859f193418382ff0e1e095418e8e1b004a128424f82ce863b222c70d84a109362cac0be87b509f2439a183c921128a244447f838d1ea60ca415f83a11bfe0d841b18a230322373c406420f84aa1e8451581991c360094250849f041e0bfe4868aa71255083e10782cf872e0a5e5078908841f246448d8183165605f427c8cf5041e38ba0ccc94301de244203bc0150332118403b41998332005412a829705d60b3c447853b1c362d14250849105660bfc54a866e85ff05845a242cf802a0a5c70d8491004a2d1425082b305d609540be81850cdd0ace29d807b1bbe01ac2b0845b11490a7e14f8b44855f371430c8626852f002400a8ed904aa0a5c70d82af11f614ec5a282bf01ae0364158ce0f11350abe70d80250012095400a8ed905570a5c250849f072e2d145f68967053f0e245ae82e5053705f46ef866e852f424c47c85850b0e035c06c889b0bda0b045584199802a00240cc894284eb164401c84c68333002412a8ed91222248413a849b125e0cc41c482b915820b940be81971bbe226c0d08199127e23ac31f8dc484eb306c2c286df0e6a318431b40ef9242225c47f8f5306520afc51182f5038a035c06c889b1836161436f8545072d01de381879304e9005600a80770dfe0a5a03bc01507ee0954144807701de256c4b0853b1ee509c65bd8b0c836309f45a240ef8822053c4518b0d168a386c07784a102c237c20a7cb451c3601342f4853b150e25ba026c0c70a762a1c4c9814f036a01320a7c1b1121101de12a801500120a248c59069168a031c03b814f04e20a46446891884e3005412a828923162d14063814f1c3614ec724906904e2254c48289eb1a123c240b84271802a031c0a78077231641a4148414f80ee462c3ca83f70baa1d2c1098ed104e229bc0a78eb28523347424f816480ef1e541fb83ad00ee1d92144c411001225044a1827f23162a1c4a2427f8daa24fc3408b2315ca1c5c4c9881704620754417829084fb058407787f0841f060c0be87c9073e2ad2061c38d180e3e2c348868f156a07cc39d8585058e0b1406141f38fca1ce42a38afb041e3cc200ac009002a07cc01e801b8a76006c48b8aa712b9006e2f489f112dd005600481f3002a00fc37f82550f26091c29d82130036249c48b890504a72d141e180d7210d084e3a58c748037002400a86ff007e07cc3c982470a76006c255870f0bd209446ae821284a3347448642139c36128429d81830bd234741098914848f225c615892112220ae439d82471aba24fa123c2b906620e2417281851e25089654e892507422cac3aa817d09f20e7c8db42239282251454e893e83e7002400a870f03e600f429d801b0956095470d8b451c922cac27c85110a6e05844c1421982fa226a109cae9117a391201ec897128230ac4908945073a0cc43a986910d1e301c3d98ab50fb600f439d8585057a0aec061c49f132100f639c8547088a0b9200dc03d083e00f400a803f0dfe1e4c398829f04de005c39e874b1c32006a01ec5d3002a084c01e800903e61004061803f043100f639e803d248d086629d8a632395084e004801503e647d47ec925a83e7100403b8f5a818725046158921125e302c24d80c7183618dc54f8b670dd206d40cf80c283db424c2c2403d802200242008137059a005c30e8e02803700240eb81ed17da0d2401e801b1dee249488c88d8807b) (ReplayFast.packedGroup 6 0x1c489088f880e31b5429d817080bf225c488892111fe1b5419e805f01dd00ae14686870e2d009600a8025005614ec03888fb0daa05c6567899313d6299a038c015004a00ac01085fb009a01c436a8f090a1a17a4567817d01221a143438099934a3eb2048c7171e1a3d3a038c53b0e1e1c241458f63001a003c1348c890daa2dac567899313d6071c038405b8bd235da015c70f0012248447f86d516d62b3c84c89931ba244bc25088eb12ea01ec8ce9237051100960048015048e00940b888fb04ee2492012c00912ce00842ca804d002a0094286802b07821b5402d8903064a32245b58acf13260f2c038c9c50131016e3408717050e01c2015c02b12060c940d2402b8122016c01540258e1e1c24012828b826a100c3c8873f243a17142db40258a763d8c2cf8caf117a0092123c70f124223fc49f824704ef1b54129c1c71e5108be203900121e908a6343828b0e2d03164c880d70b0d030e15f83c30a7631a443d813881232c8c36b802595d214ec7848025132e1b6c43d8970804b1a0479a8716804300940108ef080f30eec80b8bc1097d01360048079002a165402680c301221bfc0628d6713e214ec12a891b1212094c495420f9bd608a2048c5950012005403c804d01860244047820f0e0617cc6b38a6304aa0bfa107c009002a01e4026808f01221654061825500e608bc4fa814f05c2083c3a5878d0f42104413e420f950e245c4828a0f041d053e4ae814f12c108be6b386c70e7a298c112c95d0bd2117a061c897128a244411286ff018a359c49083070bd2030a112c89704aa250c04f87031ace23fc50781b081230054026800900f2165411286ff018a359c1678090844b089400a804d001201e411787031ace09bc13b831d22ad09de2f08b71052109be21f8956845f430c3a8853b20d225ba112c015009a002403c8595128a24fc11286ff018a359c1678300844b0024026891100f2251408ec5af12850136004807900e6005476c8401023a013437f803f0f221cf439f8225045e08c43108beb0a0a1742118c6c90d7604bc90e422f80e63e6c2da812f17d6471a112ced9002a031429d8255001227ac11291c912ba254c493846d02fa3a840c191ba844b14ec76c906913d600540628255044a14ec4f59129002a1bfc6b382551212255c657897115d222f47848996809b01e476c8401023a0954117804d04fa2572026c53b009a3dcc4b0404d809a2daa117c0791db2047400a840108221e843c6878f0e821b4c13b837d070e46f42f48631009a1d544b0404d8a7601342c3411d80f200542008a4f1db200244a28223248e027c37f803f018a359c08e892082cb275c0d68058823b23fc1ce8979023a21e204fc941150e250a048c3010b42117a03cc015013e14ec0488079045e023c118918b02ca249c2f48250846308bc00a809100f208c4494891910e60aaa118c09f0a7608bc00a80911c9201e412a82310e0621cc6b3890d124a27ac47d82bf0a76259c8158971205e3612118d069002a14ec1288b95163508be00a809100f2027c76c8401045e24a4074c92716d603a45a2422f88021e541d6878d0e8208ba0b8c53b1c9227ac1188953124e2e5478485870b0a05c448242318a761b544c98acf01ce24942c38b95064a43dc48182f12039039e591868115d21c5c0ea82311e12305a048c6ff007e09ba03cc01500f2023c048816501ce0b8648c82ab801229220b2c06f00e61c0c2f986af18d647ac7f38d0b21b6427a073c09f00f2024400a808f0822039c8908165032e266a0b2c09f002a145c76340e7813e14ec00a808f1a22245c36a899316d62b3c0da84910b0e031c0b284051ace1d2c037800906323b443a282cb164248d48b48ffd0b2212fa048c2550012027c03c801501221c0c6b380e6839714ec48a88f90bc2364c43482c1147904e6193897081cf14ec724841105561612048c00900f2025400484110b2a14d40484079813e14ec03c8401002a04e489587750da63b6412a85870b0a031c07383171426072c1708906862f24146e88c452399072e04f853b1db210042c385850306005403c81390da601cc895877504ee29049238e49018e039c12a8a1303960b8414488e316621a1c79940e79da2039a09cc4011db201cc09c40799db21044004859500f104e63c8873f0e822e3c11783b1075e36cc035407984aa04e4255807884df1e4c1a483e504de1cac8cb8316867b2b3c1cb42fd8f1e1e4439e873f1c2908be11782fd13450a2631f91671bf1091e4a089430daa225c49f8b230d0239540d087cf1ca1027e0048255013e24844398a750511027e04f800904aa00542088247128606646b3870301d5091e00a808f00121bfc3c98085048d027e0048255002a3b642008349013e0a24490409f80120054200834912863b644a086d5183609542ca8411067a44ac25084010692250c44b8993036a0b8447f874b059235a418c875d018e027c2c342e1893e12840cf82e086931bfc3c9878e867b01c44a143279e120c9a114c38b082e08a41af4043808636fc0c48ac0864f3d3c4cb838b082d0a7e34b860680930a3c02440158baa174c00a9295053e26f4157873320890abe0048bbb001a00b400e8027055e0c7c009803f0a762d242ae904908b6130a18fc53b0a6a157470e84f9161a2d1470d8b371bbe036425081490fe2)) (q (ReplayFast.packedGroup 6 0x544398085009a10247538021011e010c0ae83291e12037429d8919122a03bc29a8d091e9e243c03c901711ca00bc0df81dc81d73d3c85240e9802a006c4398023010a002404a4043a162361c2de402580360054439808500460024026879105fa1cfc3a084eb0086009206ec32901de030c511833d0c5e386a061c3c30796072a04ac921122223fc19483c31446071c0cc404380d204cc021853b161a029459c80a28087244446a80dd02ed00968c18f6319be2eec006808d057e14ec009801d06523c245f982f501de32bc0e380d7067a010c06140238036013400a8023004a0bac3a583ff1c9a2c7c39940258036005401280e90e7a1cfc3c1809509d23d4433e40e98046006c00a80950e0213a457b90eb00ba16f43a281371f2102560128023009a100c4de83ef151a4342012c01b004a1cf439f8741012a1c04130897d1e1e20148a440958046005400d8b1f009a3d8c00782ae804b008c00a8a4f00362c7c004804d1c9a1e445dd8f63001e1b4c37b801d00262b3c6228025007b17ec01e4025881626f2011c01b009a0054011809505d60ffc1648e4d171a411c39989a309c604d42dc4023802a006c04a8025004644ac2f9877d226a273a011c01b004a1c043698023009a03a420180ea81d3005404a804d0f1a03ac07f80690aaa03a2075cacf0a763d8c2cf80ef195e178469d8f2881d344948b0914c804b005400d8095004a1e442f986af1b5a19dc5528e04812b1cfc3a08be9224a1de45c64025802a0a2c00d80230f221e2404a84e921d6009204ac53b009a440c7b1803f8bc22d42012d0ed224a1d6410d86788047013400a800900461c045de8bbb01fe2fa403489b922c22f6c89a4023809a0054004828b00462eec39e873f09d238545f44023802a0134004828b0f221e245dd84e921d643b42de875906f1006e00d8023004a00fc00a8a690f2e4454004801514d21e5c04a83f5029d00fe00d8025002a29a43cb83f50e961e444d98023149e00fc0da86d3249e0054527804d0f221c2492181b50da648dc207403f85920fd43a5833913f900960128023001200fc11281f301b72a9c48b403f80120a62012c009002a008c00d80e907de009407580db007e1e5c3c6878f0e7a1cfc37e810101fa08c4310410180122fac2de85b5025e2aba07ec53b20d22c345bd873a81b7036c4ad40eb8012008c00d801501d2009429d8b0d150e2bac75f8751004202bc48282b70d321cec77287c0804b0fbc026801512ba00944b087970f1a1e3c39f86fd137a04d490e8b6909be16f2074c3ef185623fc0fa809511d61e5c323878e81cf0c8c48340db8a76157c54387510042241c15b89a5016e1a3c3488ab10f8217bc72b409f818a2ad202dc9910f562ad43f4820b071e04841b2403d934a2cac78685351a25006e011803d00b6006a01ec0230079016e02d874b05d60024011804d002a202c1ff82c90f1a1e8437e8733026a115409a840306fd016e0119189004600f404f805b124d027e546805b12b900f6004803c812b027c4a24025950e01c4484402380120054011918b172a009404a8a7520d20a4204ac009002a008c5ca918b20d21044894809512820c7c48240958e1e1b544c9809500e245d4481839101cd025647f8f3904fd00963ca83ef075a1e343b187411d62268c51f4023804a013400a8023012a036a072c74b12523bb44e4821e81b71d2c4ad8eed1392101c8008099801a216a04ac0250046002400a874b0132272404a8023004a1d2c00a80991392202c369852305920ffc3a58a4d142624dc0da89fd063234041a280fd0202131c26086190c8902662f48009002a013404c853b0e96036c0728eed080e347466f40e58e9608bc51a40db8e96202c1ff8eed0e1102663a589431dda27242038bba80bf3c8c7994023802a008c0128009009a165402f850d01ca14ec0108099124e24342f486d519122b3c39d82c7058a1eac0038837106242347cf849681330024012802305d60054026805f01ca026448b802101b5026628686d5159e00ac2f480211e1205f4048868501310396004802301d5017e387874b0e121e44203900119be2eec006912110b5008e004802507fe008c074892080470024012804d0e961c3c00a880b0da62b3c384850d0a3e0b24011894102fa0394185805e81cb3c2429d88a320d2254c8138d090131008e012804d0e960ffc3878015101626cc36987090a1a148c28f82c906a216544c981b513fa0c64063802302fa17a4894802b159e3c2404886851f5a2ad43f28122804700243878015225e008c02f8555034a039202fc74900be16f2011c023127e1a041c841a581fa04042638619098105c6120822080bf04dc92140258e9e00240268015004a017c4a088a3124e24144ad85a70a7600fc15b8f0901de05c448b81a517e63c044a981c71df905c60048941060641a4558405f804a05c402f81f38bd247620d2c4690f26386439e87431dda3c943c44171804a05c44d4890682e3009402d805e82473c240918f0a80bf00242ca8897185624844a188ff06520adc4d489110786288c44c8d1d0712060c78890a5038e0a4c0f98810804b00240128941120a169c02f80ef8942386a02fc0091282249c02f8acf01de071c1e58b7681df14ec65788a30f9a22d4159405f8012250437082b705650096004802500be) (ReplayFast.packedGroup 6 0x245c4895f0bd218c431990dd0012242c4af85e917122d3c004890b188a22bc8aa84ab1c4a120c56784a10b1a339c4e288e1229602947f180f4812b00245ce809516ae0024485807192be01c44a3409580122e748ea85590012242c5c48959115e306c250849f217e3ca46228817138a20a457d85868127003c87a408f8e06359a042c80f042101e63a583ff0f1901760078098809b14ec1918e971e1234240778caf133100f637f8212804b1af43964023811e251200dc7fd15a90056862855c8013008c00d864d0012013400a8595004a00f438080791c9a1e2402e83f50f421034049874304c219fc3a88945115624ac48d808512ad024e27487010012040c4be85bd163a04b461b8cda810b178429d833105720e245608ddd0125017600d8023007a1c0402680791c9a13a402e85f31932314433e405d8036008c012803d002a0174026870100f239343c4842108461e5c0428aa701b9023e49f8b711285021600a808f009a1c0403c8e4d078213a400489451236242415f8a7311ea02144ab85f3193219f443e817f03f50216484896101ca0bfa03cc4e90e7a26fa02ec701174239343c7873d0e7e01743d0403d80120094011801b009a005403c80850e9602541fa80ad0f221b4c14c803d154e337c63b80a501862a6446840c3868603840868f1d13be163a01ec53b137a258401e85ed1b3e18cc31888f5036a12440618846807b2b3c455803c812b0054026801b012a0216004801b0046009403c808501d2005402680c50be6023c53140e9802a013400480c512121cbc056832301d603bc48d8909057e2b3c074901c81d7258437082fe81d3242448d83d505fd031644b8945122223fc5dd815d07f202b44a18e3b018a1b7c90840c5988a2b3c57d80c4810b006c0048025004619342ca830713e224ac48d89090646021203cc0250046006c004804d002a01e43a580e907ea02b43c886d301d6023c29d80dd154e26f44ab80f7242e3ca424881b50186211c8f28bfb04e903ae4a28911023a24fa074c015009a006c03c80958e960094011809507e2101c70940958f223c143c6407980120094011801b0c9a01342ca80790da20024012801500361654026864d004601e40568095004203bc06e80e9022e2cac3aa8e3702ba1d441ca84fd132e25c4075895512061c440e182bf205e071c56790a305f503ae2f0825e81d30024011802504dd0396370825281bb41dc48d40ad8f2e124a04ac411009a002444b8945122223fc5dd893f057e05742f0873b1c6e025431b86330b061b4c17d8e7307aa1e5c0d88942812b151c0e381c515f6226c6048cfc80f30c1c29d807911f62494272890c80f30c1c03c808506520a5a042c53b052e00840778caf057e0f0c5f98f0905ea071c0e2897101ae1f9c1078dbe80f32a3448d40258036009403c85f30d5e098203cc0150036008c012870110e613a417e8ba10012023c03c800900420054026870110e613a417e8ba1010a14ec04a80ad01ca24948139090815b005443980850c9a165405689551922178419882b91e12024c56040ad8a1a1c0427482fd0782165419882b91e120e24560817d214a3c441728287015e36944b8818b0fce04841af40958a76008448c89151a12409c7848d931cf60af47d14079924224441e081d700f2430419882b9071242940cb834505ca0a040fd8203014a0c2401b858f1fdd010e0cb8eba804b006c00a8023009a00940218009172a17cc0478dc5032e1abc6bc862108ee03a4331407992222b0449040438036008c0128015009a2e5404280790a76008402183c1045e101c66f808d0b3e03bc684817d1e1203aa021c01b002a0214026802500f2008401180430da6023c05684a901ba0254074c89300d103763a582eb009a00540048ab9001a232476883192522004c29a8b21202e22b2056c0ef159e14ec5ca8bc5001e030c4d1815d09222c3411385890c6218e403e85e110fe249448a8c85158102563a1866d116101e6004801b002a0134012802300861b4c0478b950e962eec49f8921080e3ca47bb81b500f2479418c80e10c2101e63a5878d00122e544908085178a13ac2fb87590cf621f443081d704da1842021c015009a023c3a5808500121e441f8822f080e12a4006804301fa4a4480b85352091010e59087430cfa228462840258036005404280230012023c012918b0be61abc310845b16560252012c01b10e6006c00a8085004a013400480230086008404786d3015a23ec47c8f63120603bc5b68f290bc223f4318849100f20f1412c90a480f3005400d853b0186240c684815d120e00844b880dd0012238c03c80691ee2182a06ecb310d2e060c4cb40c3977e2292056c53b195e030c15f80dd125224940778c45159e3ca40e389c50bc234244b889b101590376061853b195e0372061c53b195e243448a80ef159e3ca406189750586319a021c0090da6225c48888ff127e178431884a1067a21cc49040258046006c0268015004a0fc4074808f0952010c07ec5f320cd010e0118015011e14ec00d8873009a1024753804302ba0f040428009004203f447d890711f2240c07785351a1223f403c901712d2238c0178139051e06f40ee40fd8012006c00a80850046023c439804d08123a9c02183c101fa24a44868535057e247c539807911cd03f600480230036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c44480091a4a14f4038855d08b605ec440826913e6017435785f30332189c2768057035d066635785f31be505ee822800f001a004c44480091a4a01c49098755038205343a8823b0a7a157427e87c5109a2ad441987c1105a17ec00e87330b2e10ec45a847113e61a840cc84d480270024692876b00e2484c007800d003a05ec4de904506a21ccc0fe90410f2e004c84c8abd1722150c4f6828901b2127c117c6e1045d07f60048d2500e2484c007800d003a1ccc19581bf03fa0984009854305121b4c370827f078229cc17c873705820b0c88682ee851306fc19586330e6e0bdc17981690bd618e46cf8bb301a2035c44d89911c8e38a213fc0f70f1d09862f9800900e21a9c37b88911e9601920fec0091a4a003c006805d0bd209fa0bdc00f001a05ec1449048820717a469f407183fa0984038808d02063fa4007800d04d23c440048d2503a600742a182910e6620ec3318389166a1cec172807f19090a460fe8071011a3d540e281c717ae040c7f480091a4a374406b889b157909860388260851714f44f941fd82063fa4007800d00e202340fe883b0e660f2c1e681031fd21ccc007800d04d201c40468331001234942a1801d0e7617ac2f689ed12e21e9c13ac0d7208507f60818fe9001e00341348071011a07f444083c11572232474d83890e960c3c18c8345085240ea0fec0712081040e038808d001e003455c88c914b21dc444183c1061e0d148d44071801e003403883230206220a038c28b1fd2003c006801d052e20e40818f63056e01c47578a5f107607f41d483ad1f060e1c4de926b0ea6222433f827500ba02a43b642759d06153427185bb06e61db4369867883fb01c40fe828b23ad07f61458fe903fa1b9c02e41fd85163fa40818f63056e31a4007800d052e297c41d88391d5e009c00e88c9136a0f041488093055229d401a89bd0de207f413a8c070f92065c44482e307462ad471a84f1027e41248a4859f0e8a1a9c6e5429185161b747f4407182063d8c15b800d001e009c55c8f5700e20d1c7e7410385163fa4007800d143245b2038c00f001a0abc44080711eae0d1c14b883905163fa401388c9053a0a444bd883b06fa0a8c4d182211c0a03ac081429185163fa4006800f1eae0d1c14e8290855f0a2c7f48a1905163fa4007800d22da3d8c43b80711eae0d1c007800d004e23241be82af04420a8e151824103f10abe007800d22da3d8c0388f57068e0a5c41c828b1fd2009c1be9149043613c427182af0be600d48ca42af801e00346028c07003a1d443aa867f074619d46cd86d318e501c67ab8347001a003c14b883905163fa4208801d0e8a0a748b68c9d00e23d8c09782af0ee230141ef80f70eda09f436986dd0152222404982df00b90abe007800d110229d400982af164e0172157d135055725fc3b4429d851628647f440719eae0d1c006800f052e20e41458fe9082200748b68c9d1ec601c44de8c07180a1dc4514829987be1fc2038c3810e8e1d143a78a7500e244d43e58768852f0a2c7f48411001e003400e87710eda0f04133916d1ec6301452f883b01863d5c1a3828d11020eb4148ca3b1e550a366038db085170a248248ab9119201447b180091a4a0a2c55c800f001a009c25a8347021216340528b0d11110a2e0618f56851300245d28d2484ff150c13bc2690e7509d6007800d004e232410081fd06360d041a381971ec629dc7ab426f87ea0c3a130c3310119097e35c8b0a82f7120c016806900da01ac013817b0c7613142c68a091dad05ee036806b00d2120c0bd85f304be30043628b970b1a3d5c0c2808d07661d8c3ca91d51fd1097e0bd8743090600b40138dd50afe1634261860f1e9a1da20bdc48302f6015402b86c3115204020bdc17b00da01a40358483002600b40138b970986163431f8f5701d6484c69284ed157a2e444f6849f0196033c43f899300ba1abc31391791ae505ee036806900d6120c009801d0b82300469282270d8a2e5c313858d032e3d5c0c0817b0a66029c55e8cf5156a127c0e1899084a701b4034806b1d8a120c31d8e0d15ae0172123c3511fd234943b6877104ce0034007801d1452058c4b887e704632e442a18d170b3508be42b89710a661f9c3fe8d1709aa1662112c053043636da10fc79918f1084e2a28d32816702cc2af420f9e1e05642fb86270a0a112c69c80588247328442e411d80122404491894d12961bdc19940818a7a1d543a8855d0476053427e8ab5008a20c4427820f01020b5c08e81230e75020600180811f49083e29e855d08ba04762ae84fd134a04744c8420b8a5207ee00481a483e71f8c22491d283af334c4b241d19292253c344894a839724e42358956836324041e78922834b14ec6134199837e126436f863882733dd409c837e829f1a547e94139859a10a2099c495093225ca091cecb0bde1a8208ece7b05762eac350411782e603da081c20103fe0a8c643410180b2282c60e40ff88e6003c25184c281fb0d1c01b81d1040103de2ec80090bb903d628485cc81d7002401a40e997222532025c07300de0a74100804b0855029e19b82bd014d03765958abd08b62c92062c53d12a1030e2a18b36812b178c5a8407180e200245ce4071812a00240388ccf121501c68ea800900e102b605b814b05c902660b18d84812b00248328b57012a) (ReplayFast.packedGroup 6 0xeb41f488631d4a04540ef81f7047e10aa0fbc9a318022534734894283bf0ad415c8919056e241c0ef879512c6218c08a83e91d4a0eb439c876903ee1ad473e859b129907de33f820503ee49420efc3e9075a10ba074c3530b1a42744a184ab082203b40748907195e077c004894d157a2c3478685110a6e05240c387f31085077e074890706a616344a18e1b213a32bc191841101da03bc24f8963114e0adc6ee8299203903a61a9858d12862d14063834b213a0d0c07481df12c6386c137891910c620844ef426f9a9a34720efc34305d6031c84e841101da00243a5894d14620ab448c40e986860d4c2c68943168a031c1a580e903be1e541fa874b04de2fdc3c541df83be258c56b8a1912b60c3c4bf8ee883bf1cf43a28f7e81d30d0c1a583530b1a250c1ac81df01d212f40638fab1619077e0a088f305d60d2c1a9858d128603b44538359066a253407480dd157a2cac4d28f0d005e144470e8d3102c2077c0ed82590cdd0d660048d53025e218a1a5c3530b1a0d64004834a86b30d4c2c68961128610444b1827d80ba09f21aac32b0512396457780d90e6a1cdc607887b18d21f321a9c93720d603b44538ba5129a00244b18a9f16ce162c39a8547145218dc3b8805d138a05a4337434d8eca172c6c8434b928625344b088a70103020458643499afe250a19fc82910621f444c8804513b6152c30f433d82aa2f3a19cc3831c060882193cf6b18021b147b443218e021c0c006431d801a03841f98f1c862f150c48043118a862542184c2b911c90c0e051806881c70ae448e402981c600a2062c0c5128d0c0631d913e81bf33ec67c831b0606037c472801f0e960fd455388f5172a005c18042ad8fa6166a06fc0df11da33ec67c82c907d2150c1568ea511ea1d542cd8387022a0e02156c31b19f233ec1f480df11da0ab467d8cf907d2037c18d8308855b09cc156430991da0c1e0e682ad8bfe0c3a06fc337119a33ec67c831b0012007c47283e9060e037c52082ad061d0c1e0048cf919f6007c47283e906060c241888ddb025e0c5c18388f100122b5c47b4317944e30dc36488f511e22a744774311801233ec00f88e5070e0eb43aa88f48613002467c8cfb003e2394181830911ea2aac67d8009003e239467c8303061223d447b8885062216fc71888ea862333ec67c8009003e23941f48ddb025e0c0c18d8059054e10aa136c5091e1e09b2184c7991e2d0c1e650926686070c6c67c8cfb066e233418183110592239400f8307061223d2183c3030f2a0c1a188c303061223d4188801f11ca0eb413543118f2a1d2c5ca8bfb06170be43c543098eaa2a9c1c3826b11c90ab613981cc84d70b24215826b047e0df2135c2c9055a09ac1be4307886610bc140830304920ab47558fc7060e23dc3a5878a860f0c0c479801911ca0b241d6831111ea489c36e8fe511e10c0e1fa83e911ee0064472430186661bf408b8f1c85ff188c31485f514f21da207ac76501ea1d8a0bac17501ed0bf63c582fb93660be629280f685eb27442828198859b0b3403442e18a4205cc00642df868a3fda167c5f31496357c163c2cd08fa01a2162c6f90df60032157c6df23d10a8e3d38463132d024e3208092853b19dc28f867a852f0d04518429187f63baa13fc17d023e143c4044277935a3b7a136c37f1d62054c02c40bf817e01a2134c2b7064109865e289b900d1094e23e8624848f154c50241fd8de60f6c3b741c18aa2153c034419b87da0032036c55500d7154c034c06900da01ac006417b8ea22592094c1290b75024e13684b28003068400081bb05c605346f2408d925a002449140718ca2165a02ec76d04ce1dc202ac63f1b9500d62f986af0ec218842828a5c805b101c0064027924638fc476401d985a24fa009c68f0ea1003e17382e3029a08ec40e400d801a004c8eb400d801e0034016801d011a004c7f483c91076091c464800f001a009c441802d07822ae400e808d00263fa41e4883b1efa0c6439e86e700ba1b4c36e80931e96306481c80551fb603dc90e403189f21572016c01322c5009e00e808d002629647f4401d80263fa401380131fd21dc4007800d003a2224038921300263fa455c88c90eda1bcc01688831d163d5c05a8c21168a14ec432904d1c3500b60098fe90eda1bcc007800d003a22245a282ed0565009e0389213001e00340cd401d805a0adc038921300263fa4016832b004e003c006801d0e7629cc1ef8c05181e28a43e6402d804e01c490980131fd2003c006801d15722324441802d02f61cf451481c11d163d5c43281fd0e7617842cf825320922e9424d8031107212bc01a8d6083fb1cdc15d82bd0f5621fc3e686f30c650706007800d107601c49098013118a3fa20bdc00f001a220c038921300263fa455c88c902f6066e462883a82f70fa47be8318805b46fc013c013001a003c2a188390a8a151c7f48071242628a40bd805d0e6a2d5c3b8809303824124914802707ba301441d8e7d1105009e007800d0026150c41c80351fd201c490987351452151c2a28771038241243b686f302f6017429c8411003a01843e6887f104a1eac013858d1eae0cfc880801f07c5009e0168027098a4a2c22d8849033637a20e0c49b181618dc0b4887e82f7004c56b8fe8802700246928543001e003400988490bc209da009c00f001a)) (q (ReplayFast.packedGroup 6 0x447489c80e3071203144a38ac105ca0844052834d0caa2ff44ac833919ce0d9c22d8f44867338b44a8421192be01243cf911d2272038c0628947123a24b41c489630422256457285e305ca116c39d80a519ce0c42108c1d30bf640844a8895f071222bc5c481b70a9615240158a131dce1e8a062c1d3123a24b41c48963115e156456082e5032e02bc06289590672083c4af8b89036e00ac6be9184841f1abc4fb80351c121d841078210867325640cb85ed0312264c319895f21061b4c01a8e090ec225b4108c63f14f103d61058d1c818b24b448e8d9d1582258c45782cb1c0d01263cf80f512be2fa411980c5128e08444b1855f067244e449680af00910ce611980b7128d01265f48233018a25644a3855d12a222bc68482cb04aa0122119c2331ece0d32108c0f512be1e7c7b589f7006a3dd44e88505033218fc8d040f58f3e258c1088959064e251c89580c5125a15742af80b7134a254445780f51eea13c419c80490be239e219cc64d171200aa14fc745056a270207ad12b064e03147b5876301ea1b140a98f430c9a0ce2108c92d12c6178c34088af15ca181c14f83310bc60d44457873b0422020c2a5854105ca25444a383870b821d92108cae50bc61a0430381a10352084214fc1a103521a041a882bd0423060c29985e30f8a1f0440787ab0876209c32f86db042108ce51c876080931f043d5843b0b2d00ce0d3833500920a7c1198ecb006501263e287c1103e1eec02483a6883f14bc6f68596883702f42be440f8b821da2206c24d02aa0162205c5f31b8a1abc6b986211dea120423b807310fa101a204c12321663a0a203c6770cf6147c27643fb86fa0ff41fd800c819f033c065897287ef254c36a895487e31b5449a43ed92c21b544ae43e588ca18221f1c3e31c0616dc2dd851d00190f8e09a89ba87b726341c043bf801224b21dec47d0c4d019602b86c300c90eee31286290bea1b2435e83ab00d20ce21dcc6e11f110e9600882cc8743235c05a893c873f301405443978a862192132c63704ca18c21add2690ee1043e05e810e83a307443a781d720d20e7c60391f700ba350c1cb41d1a0d20e7c3a7800903a205863aa823b0a86161c0a5873b0b3605840438ab506b640321cfc69d0d1e254a160c2c117550e5e1cb89530d3e46ea1cbc6910d1246da1cad14302d600421c9c4fb15c10e36041844486f71bc44ff4379856e34f21bbc1690ee10dc60e08c1e86db2e9448742558342095473d43678b8248521b1c3f5068210b21aed10f16550c7e09f923885971a5c1cc81a91d0d0abe32082a3806e0372148c2bd015e0b9a12ac7350e72176a129c49d0c0e18140d082a2845f38742384125805204941814207a2523eb20cfc545033d07ae39b8c0e82db178415741238012048a09dc00922bd04de0b7816c82630434939412b85920a42034c12b00d104960928068821b04c403440bb817601a205ec0bd00d1028609b8068813b0284034407b859601a2035c09d00d1014603d80688023004409d402f8d5e00bc8b986af00d61a9c01788df129e150c4b08e9d028219fc2f991e7157a2e448e58b370922031c06789090e960fd404783371afe251402888f51aaa22ac15a82c91236356439d862b1b4d0146241863f00a218940f184c2805f1abc353896100d6253c74e81eb040e10440868543157a27b45c891cb093e031c4e2802e821b22ac18f8944805f22ac060858d203e348408688f5005e0c6c144871503b9081e0f586af00d61a9c4a7854312c222ac74e81410cfe19344958a59157a27b45c891cb195e127c1cb82070b1a120c0e08ca4840f253c55e849f13da150c4558945045e02420f5c6af00d61a9c076894f0a8625842fd890903d624ac10389450aba14d427c8e1d08e22c345c88ddf02fa378c41442078d4e1abc0f587a10cfe01ac8f38bcb0e9624ac4a785430be6081c369878b07820ffc203891b01ee147433e820507123322103d2b51836472c248858d090618fc25f41eb8d5e1a9c0358e9d028209548f380c10e960fd404781eb1fbe00340708bfb02ee1d1c8f28153040d07ae047874b0be607ac290851d06ba45ec3a4855100d107ae3a5834301ee045c18e8ff917f604240f181eb04a64792047c07300de03dc047425586861044076894f1156251490b8b0d23ce27b45c880a507ea031c0b087f113be095478e435f806e25aa1acc0d916890d2e1e587cc84c32534123c535126105d61668a4a82af2d5c4a8412da25a1db2094d27112c901ae35786a700d619fc094812d0012478a096c00919462d5c48e4129a20a2582051c12d00d101ae54886af0d4e091c74e812f0d6617cc4b0806b128a153474185bb1d5a13ac33582cd02ea0e12035c8ab001225940a080a300d624241918ba7056e02642978cf5073208dc13487f080d704bc03540a3825e04a4484806b859201ac875915902ae2d145958535018e116c49c80a312ed04a6455800912ca050415b832304c22d745d380990a5e1fc2035c12f05920a440068c5f07fa05641c2866b02523e64035426186620f3c15b870d174e3d543b98f11031205f46d242479d3a04bc12382cd0d661abc130834b00d23c3c0ab855517310d2e13090eb09d216f40a9813700b2136403442ad8a76285a14cc7690c5209be1c38b4283ef1ce42af41df856a0ae415b8919120e) (ReplayFast.packedGroup 6 0xc5c038c597099e01c22ecc79317da0b1e2ec8a7e80e31d44038816083b7076c2c6860283b7164c46781db11c60b1c00489010be6240c30c860e858f00244678901058e186637586b6858f24243078751120619fc02a429f858e0a7a308c5e1146609942d341db8012240430889030c0617cc0e9858d0906233c675839717222af406586190c4e065c4f6849f10fe03cc0ed46198cfe1abc30ac7511211184630886eb11f6180c2c692028c2318444838b711211184600489010c1e28243c9823311f6286c47c460f9212182e3a8869d0bc20582301c009062e483a19fcccd09a20cfa093c58d024d0c2e3a5830b14d1177626785968bb7474423445d99ece3d6a1b5c4030802003437e86a90bb2272428e836b0cf11766354873d0cee0dae1b587628bab21e41718e8505763e3c0e486328ba7058c20b45d186520adc1728f1117ae061467842998afe029414c44678e6a30ac2ae855f0852119c2f683528b7310ac392842e8b6708d436b89e08b6311e441b456b891e1f6a2b3c4d50b2d12b62568e1a894f1dc402e8a290b36059c289414580fe051408f444b91fa296448f443f821a0dfa207cfd500ba11b21fcca2908c645da1b3c5f5089618821a9c0af016e147a130c3f913290356728839109f211bc06a88288247282409183ad06a609841b383e3974a24da1a9c54d0b820aac0978e93087e0f8a091ca0906a6048c1b3893711ba24643b88a29066e060429882b9094e089c74b8c010ad625521b3cb5702470d4c01d85670dd634a450480eb06ce05e433f840f02460ecc21384251fa244721a9c6eb14120d4c5ab8af48b5f05a4289456b9a5228242f986af06ce38143248387076a10742128a03090a38240cb8d7303ca13840e0857f014a02f4733830f23de0ba22b3c6eb12762e944a844078182159a1b3c6eb0be61abc6e28621090a11f45018367080e38141208c0084df15d405287430ad6189c13787688b5b1cdc15d82bd0c12001c83a4127890640c43a181268acf0d1c63844c98fc211aa19fc6d5199a2a842998717067e159a087c037068a132423a902d021d0e96371846c80e722745b7406f80e601bc07b413780120cac662837d026e0e922d3c46b1002072202fc23500bd101620284d48b471f1442686a48b3f1a04492459984b2305a2c1cc010eba39820b5c63f0b96282c0b5458187fe4a6c517457996fe0c0a2bac1c10af910163fe846c805b101401645718be635cc313456f8c7637622b6c4830be601540cc40d588c603542394563838219922aac1a3074621e22a9ce5112b104a609490cc8aa30c8c48241758d16003a098c1750261153e37091128a8347bc17144498d221a3c55a43e38a9a0f8a195c79507de11220f5c73706560a240f58c6908d50bbe17785888a5b11e42354529891e1faa291c5c91802280c6b1451f88e62ad228dc463156910866eb84208067375c01940819bae0202067cdd7019d0e4e6eb83928773375c1dc439f9bae0e7a19fcdd7067d094e6eb82528a27375c52b431f9bae0c7a287cdd70c05142e6eb8d308267375c09942899bae0a22284cdd71d69016e6eb805a8a0f375c30a45039bae219a04fcdd7013d00566eb801480bf375c02f404d9bae0132048cdd7012113be6eb8afa89cb375c68944df9bae3d3a26dcdd71d6d13666eb8b52852b375c14a44cd9bae404a262cdd71c6113066eb8be4897f375c75e44bd9bae21d225dcdd70fb907ae6eb81ea8973375c6e344b79bae35f2259cdd71b4912c66eb8dfc8953375c6c044a79bae350224ecdd71b3512666eb87f0892f375c67a44939bae1ec2003cdd7000d123e6eb87ae8917375c3d344799bae1eaa239cdd7132111b66eb897088d7375c3e644639bae1f22230cdd70f69117e6eb87c280c3375c030445d9bae22e222ccdd71909106e6eb8a548153375c05443559bae126c1aa434b974a24e20bcc9590bc205e2146cdd700ba0a320b5cdd9035a30020a3c7510eaa165c2cd823b09ee051c7ac41278bea106a010c40306fa086c1bf8127021a17dc21b845702d600240ae897f0cea1d8c36987950eea116460087490a720dfc08a80210b3624f2010c7490a720dfc08a845d08aa00847348923120231144d282b701de1eac1a58c6688bb157c73483a088b3049c15544578436043409384e100b1115618c8313068a3ba2229c6411f0911461d6821e889f0aa41a3898688930eb43a08a3f04db09b43b1440980d201621cec9d11ee90ce623a8576827707443a84123867217dc050839d0246346c7418f8302750e762fb80a10e8a19cc2718f8307050ce622483390812138c2748f83073a0032224c2cd09d6102221fc4eb059910f631e82a90682080a219ca9f126110a621e8db8884326942ae8ddd1d69107e166838283ef0b5c0fb439d826a26da1a6c1810196081a0bcc9630c0a0d3429a852f1e1201044578e1d08de05e41c88d64869b181427c89630c0a181c45781a103522ad41a6894710ea35f4754434d8a6a0d32188d0a706210d362ac9080862325944b1895902f644448d0834d0be619fc6e580eb12a225941888c070d361a0c34c81610bd6107a1a6c96302f601244b291a10d361a644a384ab069a2bac208860c869b02d42af8aeb0ac50ce61f591ff09c6212a024c049042324b44b2839d206503162f38f6c8093012448e892d0f3e))) (q (q (ReplayFast.packedGroup 6 0x3c6c476840108063494286801b12460964131c99702fa11b212cc403064219fc27e8695129217cc4fb8e0502d619dc3bc893d06ea292c29c855c848b19fc4a78951048a0e1c5878270848b0964298824484b3006c0c18922848b12ac00d8923066210cc5b3849b0e6a1ce42a3863705c63b9c11c851e834b0af423c413780362a3449140a981521db2086cf090c190216166837f06fa043410e8d24803702144a7801b026e05b422881b912a105b63cc83ad07de0cac776878b05f23bcc38d8c38826f02144a7801b026e252c56b89510f2a0fbc19582fd209d04de4a6801b010a253c09b841502af0eb43ca83ef0656413c3c5827705f104de09b893d01de0694042894f00360eb41a884111176106c0ab89510f2a27dc4a48f292056098c23641578ed6055a09bc085129e006c504894d02ae043e50483ad0dd61e541f78a3f0ec630042e485cb048a04da072c0e50099006e48982b9003625242f08293021e252c042894f0dd60962087c01b12920b742f08085129e1044504894d0daa05b200dc10f010a253c00d879502e60b744a586af13ee280c4e885050ae10b7616e891285e31e5435789f714062744240857085bb0ae42f48293834a1cea00dc085129e244c4a8801f003624c431f840b0371006e489801f021e02144a784ab0036252c6bc863d04e314d44a6410f922602144a7825b021e24c4091801b1295096e3ca852302e5006e2f48951003e0dec3738b031c9627bc0fe83dd03a612c44bd85a70322125400d410f922602144a7810f02e60966204895082e71e54805410f980205ac1d986c510e10216149810f12a2301c5148085129239fc6a1831e810b02144a68173127a043c12c893112a228a41a884110ee21db4605849b04ce10cc0b485130e6a0bc431b425992a218ec2418e0d03732b5c4a5411d80ba0f9a087c085021e104408e82b70372301c12c80ed0ea21d541d180991bf509662a3854505d6235c16e88bf0eae058e0b189748453163419c411d929a1e5c2088901023a0ccc03c864d0c3106e6042894d07de1e5c3a887550cfe0e1c0dc82b5056e24041858c5f00f106e64f9873b1296177c37b8675148a0d844d5417386ba09c42ac8755074605ca042c085127a09c471c8ebf02e7069439d855f0bda17ac1a94085810a1c443a84085810a074c0b98411037214cc75f8c07021e1f0460b82590386096c319876f0e6e17ac4a882f308f2240402882c90e9632da0dcc7170a6a19fc3498931129217cc02a41738822252c4c986d500263f9475f8c070b3102161a888ed0a7e06e40de817312961b54009868304522a8460387c5010905ce29f81b506a223b426689010a560b241f4876d12a21d2c281831902e629a229fc35111da133448082c91326252c0e0852b1e522524525874b0eda2542295c90107d21b4c36e89510e961e2c281c74b0592023c0e689fd17fe0d0c2c044cd821e104415b9099037e231c2aa82f305ee252c4a481690be6106c6228b4f0bd6301c266867f0d321f0423c805100fa11f45dc445780fa122a20ac77112a110265048b571299067e0cf873a82e705cc18543eb896e1cec1e3c2bd0a12394c2b043c38a7e11e203ac0751e510ce60e083390bb10e466ab8f7f017a0d3a1c2cc0b093617a45b3915314990dc6013892282db409c72a868115ca195c38b816d072220542e74361843a086c22b800d09ba3054204419b87d6066a16ec90111ae32a46318b3684af1a744cb42478bc247dc18f410f86360cc419a8323066e23b446b82571202091c16d894d021e18fc5b88948821f163408742db8b1a19040874247926224044918aa71226091c4a682db12a21dc45148c0b00ba16ba16dc2c907d21d2c3cb8a3117f63ed215fc60705b61d4a149caa71225095e49e875505ba2c32106c7930d722c3c75185051ee907561e6846c82bf18fc2f9837082432b3c22c86330c62062444d848b1ba23c7a016c37d070a0ec41ca40278242105409083c5078e2b0419882b907120b940138149092e08e4115871706ca00b41dc412187120cc415c82e50292009c20b8f1106c22cd40af807f04ae04843f587b30a56117a013c94d06a2009a049cab1127900b603f8de6804f244c0168aa7129e294c0138950805b0e2448083c3057e0ca4208870f15822fd47888417032e06d40c481d51daa0a044768293012620442778432804f104448987930e9611a4016878b0dee1bf44a581170bd20ae419883891562083449e873b09360b9429c8931014a061446b858d203e387c013402d882200b41e0879312260ae4198838903062b0478884170502176c33f86b90d5225244a58503197e162e27c8ab488d31d2c7768469005908363a582eb06620ae41c482e502fa18746ef858b0c3e1e2c1e0802d030a0d84286820d00ed187e3698c1a8c3b1e4c553894e8c333fec17c460f8bda11e2084c9490012256205dc34701760422301cfa11289150615b85408bb307042bb857b08fe02fc02c43e79a8628a4289428d9a860a320edc1db0c06163418bc9050bb2241c0048317120a0f9c543890887cf233c30787950d6d018603083e68c1f241c0048901157a2e4425589050ab2183c39d8619120645d4591852f031a2b9421c80d48c330c9c5f6460f8bd224122ecc009062e183c48487930bb21cec2ef85e3188e240a307c0091202) (ReplayFast.packedGroup 6 0x1d2c1b58319077a106413981cd06d60b241ff874b06320ef420c8273131a088402b8053047e04c40648297073d04c616483ff0e960c640e68b8702ca1d0c2fa8131049600321decaab01910dee13d837a874317d42268626873f2b24838436b818e00245c88002850f17fc18c40c987fe0b243a582870632032462487b681930324405806f06d50e5600480031cd225121b5c74b05920ffc143831301920ce41ca837d02a210943d486c906d50e56064874b05920ffc1438339131a0daa143c3ff0592002414380c906f701bc40540c987fe0b241ba837b01921eda1bdc009072a014c0a88c0308310dd63a582c907fe0c640da895d0da6284a0f8c0e108a907960f281f113f90dc6166843e80eb1b4c3a5807486df19dc1b0867486d70c4c18c81cd052e2e1c0f3872d0f410ce63a58f2c865716344fc42fd8012000a179c39f0ed90b764aa82c78a860252159c0c311a50a8606188cc853710ec27a827e84331d1410c42878f6e0e540298151054109de293800c84e308740e642198bee19a40348382841b28a420741b989a2133c28f41b1834233fc29e85490a96122c24787db03622474496838905ca061478141b18ee21db4378840f096224320cecc01067106560cb8e0883230cc476d40a9830635b2049c28f1f1e174c0c1849681132e8c106863d070e319200dc4631a6d000e00d892300062a344a740859faa02a203cc6a70be632f2001c01b12460cc403c80031faa28a4516846d0fee02142f080890c9a024c0c882bb0342065474b82148323000c00d892301263f5451680850bc228cc09bc89b057a2ed2049c0890c9a021400d892300063f545168a2908d61f843a78a590eda2d5c31780930b4e12fc6f040938bc20cc415d81a115c63a5c0c18d70811306e40014085810a2522002c1c90322001456a408580f2244c001801b0ee21db456b8b57078206c4369894b129a0b2435485f30cee3b041b0837f1eea13fc041cc6b0c7a019203cc01b06e100b639a8600804f13e42374003826e253c00d8923004e244c1988951010a19342f4800300f2253436a86870d021a144a48b6b132606d404989f30a72110c01689011e724264622819d0112020c56982e5079a0e6c24b42058bea0ef20cec33108e6124c3fa8ab5100606ac1cd85d4805b0ffc3a582c906321d2401685f522863a343db8c0301a701bc6b340938036248c0138913056a0aec15e82b712020ffc3a58319005a08143308515088216c426940798036248c01389130f26024c15b890107fe1d2c0ce80788007193400d8923004e244c00182bd056e034c480894d033f0ffc3a587931dda067630c878a800717a400d8923004e244c1988093129a27cc36a80d30a6614bc001808305ca3334015839b0f79024e04981218f260b1a069c5e90daa14cc2978ccd0cb22dac4c9844109a606442d84085826e253c00d8923004e244c19889511296048411c894d0a9e02141e0840108060ffc0c18d251202143415b8ad31eaa3c440e280d3033e17ac2398efe81a7034c24b408592a2006c4918137129e252c090819d010a08641cc839b04ee1abc4a485e10c0a181c16a873b0852151c2f0860703421814239858a8433006c4918027122608e44a6854f04e21ce415d82bd043109c6042801b12460cc41728287053624f405784d912921abc138429b8036248c0138913066207040558e051f7e3bec4a440ab84661d6405542878036248c013891306620504672897f127a09663b480ab948a086c60040858036248c013891304722534198854f0da61c041908717010a057401085330a5e137c21b846d056a0b241cd82e5120202ac622848a833b254400d8923004e244c09b894f129608e44a681211eea13c40ce86d306421c5c0ae852f0306137a0cec01b1246009c48983b11eea26844a88239048a1d740ce85df0e8617cc2fb894900a2181422d8259127a15fc05e818511ad09660c184d8833b006c4918027122613c41c3894d0662153c4ce8675040a08741b7837309ba138427f800d00a2057412c87490a7207044f58585127a226c24f8ddd057617b47738195033a081a12cc01b12460cc439f874b12020adc1728fbf014a15e41d042458f1627444d342398dee1e4c35482388243252c09b894f0036248c013891312a219fc12289310242253437b879304732c3c1b5878b1eea0ec439e89d119c1048600d8923004e244c198825902420f04200840307fe06140c18417046a349448082870e2605f428682b7188a2b4c23684b305ca01f46cb4121929e252c12c81210536096400d892306620b8c11c82e5004e244c4a78f7509e2279c6ef81830f82168c0d084788537006c49183310e6e1ce415d82bd1f1e006c491821984321612090c01b12460cc433f802712261da40908a450436300449e89a504e21cdc15d8f8f0432386a138c01b1246009c48982711489048600d8923004e244c19886d30642008415a82c905ca0b8c48082391e360a24090854700fa0a4e821873a84b3006c49183310cfe252c4a7802712260e1c1cc839b04b209dc190815d00420ad416489011e36125a13bc3870036248c01389130ed2291410d8c01127a07dc138c271053619d2138c01b1246009c489833106c228bc4808f1b0565096600d892307360e641c383311296253c013891307820ffc48082b714e6)) (q (ReplayFast.packedGroup 6 0xaa41da8e1709110ed65558908852711cc0a7427998462422080c3b5020106ce0d980e705262d5c86e41b3a3de33e40d9896704f212d635c827b8cfe185213cc0fd0c820aa439641b392ce33e48f780fd0636190401b82a9040643dc74081b3244a09e207ec44f0c820aa413d80fc84f312d4227803705521904101819704f224244f081d1148a026a25ac44f04f228ea149c29323dd0da65918e51034206a419f429385fa0a4c0528369161a323a1b4c2fd19f2259c2c685ff09690a4e67c831b0bfe277a142c12f000508b614280ce81bf0cd406f40db86d2036c0b585630526120c31f8625032e029419581c1045a0b9c15a82b7240a018c20ed1d5009108b61b480db02d6158c1498055141602fc21b8141090618fc31281970cfe02943a7841102e60ba4173873705720aec15e847910360e9c11691d512be12fc32c43698656036c0b5800902e60cdc4708b5711b90a4e06d816b0ac60cac39e87450bea02fc6ab8a0b0ec21da4149831b23de002420e83128527036c0b585630bea02fc5058769070e18fc2418629032e029417440db994e0bf42a184cf06561324149836900ae036c26689f285270adc4f988db01a20a4a1b4c3690ea1133e19584c9066e47bc46d88dd00ae1a0c651914e865718fc01b832a899b0ae456644c985fa25742a189f3056e0ae4261c90900ae246a25fcb8912c512ee7ba837e820b11cc082449581420e52249c5ef0be20d4a1c8c07b07210cf63b4833d0afd00f63a587970e8a17d4165803d039a00a418c447b890e29e4883436788ee02ec080435f86be02843b485f508f63dd2012c63d004a04bc05085f506ce18840b2850501d5009631e839504720dd419c836714fa01641528024889b3dac3b183391ee911062fa8c6e887f17d423e8620868b0dd421f40d38e960ffc06981c10e91034e3a585f5205a0c4c18c8345039a09ec069443f867201620b7c7630ec20ce4501413d82de04f2219c0eb2382000a214cd8d17d63d041ca44258b1a289220dc7b700de0e52131c18304c5105e24f8e1a882b24a42cf8926803b00744a1440b8e76150c17e44098bd23b5481444078bd21ba44ff44038c42189c31f889c88032dfc00642f182ae0bc2136c2b517da0eb413640d981b207aa038c54300e10fee19b914f154e237a1e6c4fb0e2d027e39a809e809b0adc026400185760002135c3e904d50abe3a582ae877f014c8ee43bd8b2a1732008c59500210eee2ca84ec827b165409e439f8b2a175a001c5bb00050e562db80028143028400140a38146000a1bdc5bf00050dde2e1800286eb171c001436b8b56000a1afc5a5000504be0978002826b04d4001434b8b52000a19dc5c100050ce62e28002863b13a4001430b89d6000a177c4e3000501b6036800285db1534001405b8572016a00ac01505c90b8670683ba84d70d0c13542cb87ea0c2a157c2c90b010a6e19882ca84cb0d0c18e41658c7a0592092c07b024909462c6840684970b241fd42459e1e10ba0e7c63f207d042e32081ce811b150c12840098662023448f8ba518ae002400186f1077d0026198808d123e0cdc4b382eb0936302c5d28a9f00061cd42a3800904ca44e41bb807681d716d4001408d86620cdc4698cfb12ce023407586410c7e000c49489250a86409c2c380c7021608fe2c6835e82170434490408d99f60cc419b88d3063608fc063810b23b62e44046423f99f60cc419b88d3006e0c6c088858d124214ec2c284910a2e130a085cb450216163449042398b7a000a0c6c49b1836378437886f30991042e01b8641098e12445c581108193049c241858d038232943644075819208e412280750216002420880030e1e06344a2834b055e45ca0c6c081189e08fc49f410b8012000c5468957128a0e5447a817d157a27b47eb81831b9e0cec24f84ba80eb063437b810b0bee01d2085c239048a0324085800900061934125835100a22a344ab924d0bc2150c2cb859b0c12060c14d410b8012000c0648239048a0b8400480030472091417680bd0b1a00dc00480030bfe042a176ca8d06950b868b881850c162362161c5431b9e166a0f3c49f03ce2b3a125c41113e2246c86a8956831b002400180c9047219fc0c68751123634144ab418d986e050433f8239048a0324004800304961d444ab89091ca2150c19485e105de278439d849f031a0b0c2398b9109f20bb42d98ab4849719fc0048003157a1d4411c8245082219fc37b880b011e092c19c87210192255c72885e10ce2116c95d84c3006e45ca125c3ff05921d2c170852106320c4c00681cd068a317c6149172848b092c11cc6f704721e4c3548fcd161e0dac1d9824514050dae3c98fcd0d5208e437b800902b20edc12482430bb636dc2fb8a7b1d290916122850119b5092e06480090006092c492860b1255092e06486f70e1e0ccc00480030a86092c4ab8751180e2b9c2cb84f7153e27b4722424b8bc21cec15b8909047f1d4434e816083cf099437a409f8bca179c04f4131974a23a2064c6f70be61a9c03ac675099600245e4800280af0dac06480570e960b241ff8319036a073414b80750f521b4c1ba90d91e52434a064c74b05920ffc1bd831880eb0b241ff80570e960c4c14b83190192079c5c380750c321cb2064ce99131a494a03ac2c907fe015c405813b00ea255a02bc3ff0592) (ReplayFast.packedGroup 6 0xfc907400b8016025c060892d2272038c48e8959158204b40d882ec825b038c89c891d125a0e2417280a5158206c419d90250af503060e0809701821dc43b691ab025a04e6682890c825b099c7ea8abd0a8604e2060c009012e0cec00591b50ee21db48d586d3025a178435484c90ed20e1c0608a29121a0ae42588d1d17ce279c2a381a109150306060858d017a15ea060ca53231d025e0e0809712b20124387892d001612ac2ac81510a8605dc4af819d059224b408380c0833b2af42a184ab12160adc0c881830a223914279859682ef2af42a1870f12b2178c73d873b057a27b424f848b08e6210441480270a6e1a2c2a94151925a0cec060c0c11f25050e3b8876d07821b4c12c4107846630043ae859b043604541c14097820e002c1cf87710eda050c0a48233012e1e7c06080530d521da47ba847f09ba15fa0a4c2670a862af47db862b20f239ec09b41438ee21db413392650a862af47db81399cf6178409b41078016021c89e82c91432041a060c58d084a15ec7ba80c10a05041e043833b020e3dd423f84250afe380420d41078676140c097837e810f0cec119879f0d521da40758f7480170704005405b9aea10ca005c00b00b6021c496913901c624744ac838903622f9a043c52b010e1aa402d800b00121db43b892012356099c298907303620b8c1738387029a1da46008a291a86089c28d405b80160cec0838087125a44e4071891d12be25641c485e302fa3efc39d821308b6151c560860503421a2c0c1805a820f0cec005852b0d521da45fe8151076e090c0ce857f0aee10cc2c9830b0179021e8da800b810e0cec00580fb012f30041d7876d0ee21b4c1e080aa8017021c60082270676002c4af89590bc6150c69e82bb057a291c2cb81430371002e043833b18020ebc11387710782025c00580ed020e0b2427a837e820f1dc43b6826721e2112c08386ed1a8614c42368149132d002e3b883c10eda099c1a885930afa150c43d8fb708b6166c23681150fce0dfc0a282c90015025e043877107821db41338c01044e17242e58351014a025c076810705d61c7c514853104c60f9a083c0090ee2112c2a88d430a62104c0a58d0e812f38045568138810f14ac04386a90ed23dd41d880eb073e025c07dcba51275025e3b8876d07821b4c08382cd01f615ec2bf85931aea025c10e8373094a0c0c293840081f702f407d41078bee138433a40fb8b2638045568e670aee05dc6ba8097043a129413b40eb85de000c054c4cd026a0b12043c0a9125a257c4ac893b0bc622f407585311722150c69e8b67010e39ec23c81830f8103ae054895f0012256449d88bd125a156429f8503070e3dd427880eb014a15ec2c980ed00022d9c0c18ddf0a3d03ae83982e4815303ac054857b0afe164c22d80ed05660bac1878769070e10648348a29020e03ec304430f88b619fc20c90690c090ace00490f124ca178c3048cbf0cfe1da41c3855101f70b6469e40a98012029405480ed0182140c1c3855105d628a408340a9814a0024075877107821db42958ea30e9e164c700857708b6002c164837f070e3dd4278841920d2182430281a901520b9432787390b2d002e00487710eda099c7ca82b321e2002c3768393197d03ae295853f144e03ac2bf85151ede0282075c53f0a060e1c052854d01da03ec6ba851501d604d4037800d0a1a158c1758107801201741728739057a3ee42a740fb8a9a03b42bb80fb020e15cc175877107820c3c0da91810eda3f540c6871e8ae703b405285638012154687887710eda017437682e50e720adc15e88fb07a6153e03b85868a9b164c70085150aed14fe09785151e7d14ae295812d009114ae3cf82331e4d05564ac80e31dde257a0a8c15502a215fc6ba800289bb1da41d88f751c0215cc733812b22f2137400683fd02ed06766ba8f970cf5014e02983af0339014e15580530339148e4ac895f058e242a290c2ed02aa054428a857e89d72b5c49344298b920bb421484eb0af50ace15988fa8a2f415c48c442985da10a42bd4515800636341ca4503a192289c3b444ff8ee20122214c2ed086610a42bb44f5822a291a276c0c3121510665d28932855f294c6d4876c84e70abc20c8273131913ae177843289d31dc449644e381c634f226fc68102f102a6493876b0f3e1c3c05443cb9686189a0eac3cb03a9134e0c185d0882b249420a8604899f0bbc33d44cd8142132618585f70ce9057e0af80da896b122414e845289131d142fb80a10705114e10d90b303360dac66243a5843a1c0c33b43238dca0e92073c32301cd10d633a8f4b05de016207ec0fd08a510b61568c0508d909e61ef83e10939093e01b86411fa2093c10141b38d920eac2dc40e792ce33e407381b3120e18f413c890b096a0ed63cb8f5c84f309e467c80e70366241c31e8967055209ee596876c84f309ec67c80e70366241c31e89670552104470b86b914c21caa073c27901ce06ce0d985351ec109e613c90f719f2259c18d82a9076a242c03a87970aa210b41f788f9086a208c484442b85de03aa1dac31b04f2259c67c82a9143210aa13cd0f704f2241c1da81b31ec2259c7d78a0911fd09e613c81b30e1e190a13cc38721ee1224073827912ce0eb45f685e10e7606cc7b089671986048c6448550891343dc2f081b31ec2259c2088cf90e1e)))) (q (q (q (ReplayFast.packedGroup 6 0xae29d8b67168a36ec0628456805311b4057848a801701b424a40058016001417e802b00521abc2b684cb179100a6014800505fa249c2f4808d0052002c002802b00c624a449380db132606d484d82c913fa034c1a7402b805200140a882fc805300143b580090016020c014848300c600ac35785f31c12015420181970cee1b4c190815d15822464472828f1662076429781bd037e018402f402b8016002400282fd010600a4031807b01b6120c2fd804f05720e2456082e5014a15d42c6907f1ad61b544c985e913e600ac773854b0125013e48b88e51a961b540c1804f05760af4567810480f7256c081891880c7097c5d186b9180209342b7402981060014004802900f60bf4031836c80f70bf415c836c80c70e2404b802705ca150c55e8ddf056100a6002808305fa002400580870e96018c3c9825f17461ae42348c010b96160c1268249040a04f48e880f70c7a00a42b2856904dd00a603d839100520c0a043c00501060bf40058559010e097c5d186b90b0618f40984087923224dc28b8907071214c42694083800a002400583270106120c06086af0be60e940678e0900aa100c3ba83210efa065c0e68107010e1d1c13780210b1a076c1c38540810f048435785f300aa120c704819708060c9c067877506421df41d281cd020e1b4c32682fd0bf61d3c0438a4b18020ad414f822705ce0e6c0528e1f0b1a076c5d882a1166214cc2d14107859240dc18c40c18382030400580050242020c06d84ab05fa17ec3a781071802089c2a1818302fa27b408c8533024e23c48dd85a30dc22cc2093c533157a127c4f6817d030617a416182068233256c2ee8e44820f002c241800500121da44368dd50afe0ec415b858d03b62ab43a583908183002c0028083064e1d643ad81c105fa37542c68273062e0adc6a5907c8107002c00280090182070404140cf8be608940e08c01010d0306002812105fa030449b893507e217a4015818313da2b3c0be82c30a66081a060c0c10009020e2f983270242021c6008083044a19243ba82ce810f17cc3578769070e3dd4242857f014a0f2a041c5f30d5e0bf460085c904360efc30d829d08fa0eea002c0090016021c4968083121a0ae400c8005123e0704241816b1f7e0e1c70291b4800b2e940438083121a24b400483dd0032074c15c800b0676033c35c863d0ed20e1c0fe8a2905c611ac236819710021ff46e28623124e445c2ef86e716060f6400240cf80161e7c32a82ae8107021c00583270f3e1ae4496876d0ee22b5c36983c1124e09642f98f75090a020a043c00b02321ae404380cf090640c4093856f0e860cf40b5801f231d033e043800b023200242ac80cf025a24ec48e911d01c60e2431e82e51582025c0cb8dc512be27cc204840708d61f64083412d94a60db2067c0870016046435c80090bf60cec1768769070e2ff4067893b123a44740718ac102fa074c31e886d032e3714290851512be016408a8409080e089c1b2846b03161fe2067c0870676002c08c86b90ed20e1c0048d4314a6243c5168c0b09362a7c62b8b670e6a151c37891270c6e01dc77380ce810f002c08c86b900120c9c0438483206218ec093856f0e7a1d0c3a285f5053230040b5875d04820d3c039838307820c148a18771062a4962043c08702320024005812d01f617cc35c87710eda050c1e086d3070e0ebc7ba83b1053e338c635863d00e504b60968ad701f504b65d2893482370aec0d240878016046435c800906760bb40438769070e3dd4242857f014a0ba41e581970bea15bc05e854c8233002c024879f0caa0c9c45983c909fd025e08d903c804f0f1472f400b804e002c17e8559001204b4492891505720e2404b807512aa0b94560817d1a7e04e436b822b078a0614297836508be1f6c08c4139958204e417e4177831e1164003848b051e213c1dc8717079a1a9209cc18f157a377c22c889b078a3842049c4730126461204bc00b025a009c00482fd0ab2025a096c02700160bf409c800b025a17840ce412d80160bf4013800902ee38b403a891905fa156415d82bd157a2e440c18ba5025905de8348177033b0ae42054177a0d20bf469e8917117a0bf42ac873905760af40bb879314fe0e1c55e8b91030610240dc8d03026d05de48b891921de1a0429a833e820f060c1c64097924a24544a981830a860ae456083891a3a084c172818f1bbe11cc3ea8444804f0704013406387c60bf2029c52f0a66098a013c1770016025c00482fd1722031c2a185850242009c49289ed093e014c0ce82c90e960ffc0318319020e2e342ef81b504521cec31988d905761b84067419d8a86240c1928f1b1ba22cca029d06907ee1cec31982b5064a06d412e4027801605dc04b82fd1722031c2a185850956156473d802700a60b243a583ff063206d44f6849f01aa1c44794405385fa150c67f82fd056a0adc08381db00a5009e00582fd0a8639ec090855920d21cec15a82b7057a067403185f9086e11cc41480270c0a10540c1814e833b24148ba836882ef002c0908929030604844aa82fd0a8616141a885e1093e1cec15e845c812f002c17e809702a32e9448f40978016025c0608932812f002c09080970592018c2ef82fd0ab2150c55e8b91030639ec39d906b057a0304096c9ed093e0a4c06a40c1974a0bf204bc2fd0a86) (ReplayFast.packedGroup 6 0x4dc23580610c6e20046a2805e82632504096c20b13e504ae25980611785047e2fd80f7856e035e29e80c1895a1cea031c0630b460e64636402d805a030406b89248183002c01680c101ed041e297853d0aba2e4454f8e1d006201dc0e184e481ef0bf40be89a501ee193408340078bd617b400388310a6614d423841078a7a157406284ad148e387468e803104fe165a07bc53d12a641a468e811313e50306016800b01820bf206bc00b05fa031429e85e10e760ae415e841708b90306062853d02fa26942ae84bd1582009204ac0c501a500b6002800b0ed6082c0028c4f005a002c04a8075033e030204ac005001624844a1893f05360bf455e8183093e14cc3e0811b011500764a1893f128200741b4402d801600143a7809500ea002417e80d70a7a00b44928325120625540be852f1e36269423580ef9b9a183c39d402d81ae031429e8fd7005a23ec586855d056e178428784db1a3a003a016c53d0059035e47f8c4f06f100b673d802d0e760adc483829b084100b639b8fd7032239ec2f28353005a0b9a04ac00b000a1dac105809520d21cec0048325056e23ec09c8904812b250447f8095127d030668e89108117313c39d40498e760c9415b82bd22ea1362021c8ff0652082c1608caf157a2e440c18a470b2e035c28884d10372122c247846d03aa08d436b82090fd60a0c11e838b023d00964d280c080170094021804900161aa4002808b128e14f42ae845b01de17cc3108e090c7618f444e911d0332041c14e871d073a092a077c9470a7a157458680af125a05f44ac84db1582030629e855d08ca39ec29480828117001401280430092002c354864d011617cc3b8876d07821b4c06080ef014604b2077c2c906de12ea060c5f3060231ac31e810681170024326808b01462482045c7711faa294c060893f14520614207818308261f9c3eb85e101161ce4856408b8b36022c39d40a38a7a350c018855d0b2e0174514843b0809009600581310be6010c0248005004a24b44a3890b0a7a157422d8e091c1a065c31d863d0e1a041c1c38142804b010c0028025124223ec29e89a5056e297c6a1873b010617b42f58528804b010c002802514a60302021c00b009200140b580430146007c07740a3825617cc354863d1af23714310806d060235cc0d6847702ca0c741ba80a30ed20514206812501ed03be0028049001605ac021812b00122474486817d145a03ba0a1c71d13ed03be4888119212607b45e3803101de127c31d846d08d6046c6e28997032e0d5a021c14302a2010c4968a5f11f5010e024800b02d6050c0a8801f0c7a3354021890a82a307cc8d841438092002c35481510016012435480a91eea01b40c58143143e087424490b482873dd41c0821b02861da20c5c6a901523dd40a2823904360c2c20f416b826205ac4928049125a00142f091f712420bac387802b09d105ae024800b026204ac326870f000a1d3c0b5894712b2247400480e3032233941c482e5015e13646b6820b1a1105ae024800b026204ac0028771079246ac1e883d312220024037c1190bc247dc12a813d08d601bc259412b8d5202a40958151867201b4075412b82560b247ba837f070601b41fe821b001a016418e83750509051603d839502870dd402c4131800a04c4496894712b2242c19482b71e360132098c005001204c4490892511f60adc3b883df07c204f62f08a2904aa1cec25c846c826300140048fd5027a1dc41e883cf145211ac23689030232178412a84b909661cec037c1a907ca046a005c00b000a01bc0988103928e257c29e8102826301bc8da412d9242294c488406f80de002c00289470a7a257c496835113e605f4089c53d0b2e020c268811b0fd101be1a8800b00de2b5c49380c1841a3f543f380838a7a04c2037c0050aae1db2012c13d1241002e005895f20960d44037800b000a2504493895f009204b470d81830942127c24d8935145a05f4012846d08d623c43fb811b065e08545ec84b280df002c878895e801717a456b814301062b5c0a1800b125a01240968009023203bc70d8b49093e24ec01288f71fe205f4236846b02360cbc08940258c761ae4012806d1ff60d7c07b82f90a3a1cb400182a50689002e0a1812d009244f4496890b056e1ae43a680ef0182041470d8b49093e24ec891863b078201b40a287490bea02843db837f00de1d7400541458e8a30ec16640258d7201b40124143800a2b5c4a3413d94b223fa096c005025a251c4ac895f125a002409cc11901a7034c45e85e304aa12dc39d82bd0a12158416c905a8263157c0a28e68825b13ac91f800500921c3c8578a2d0a762d2468481279faa0fe2015c05d0a763ee4684846d0a2600ac1fc40d395d2034a03dc339085501263cf841d00f60484369876d00910486357876113ee05642f986770cea090c4e8805880f7012403d91da8233304c6ee407b80921db402486dd009200146f7841d0c9a255437886f309823f5403d41078d5e19dc33a889d228a3822082cf6b089a0dd4505410381c627ca069c8bd1569031629e8ddc81832c5c48e40939282178c49f408d952a2382021c91d00863712043c2b71aee37342f6827508f1020e0718ab080f711b43fe846b0bc214ec73d873b026e046c23284470c0a13dc26b406389fa2caa02fc1930391013e39d922d13c5)) (q (ReplayFast.packedGroup 6 0x118c1138937120e0adc2988ab5016e052c8fd4025920e301407680050822417c5058a290282126200dc01b19a2027400d8115004a0d141138b2701ce24144a082b714b602640568496804b00141d6809d004a007c00d80e7022a003c208874f20be282c5938141025e2414478894102b60adc05282e505ce30840d183a7134a157c1e1881a804b006c6688115015e00140078025039e0d1401b863f068e006c07383ad020a417c505812f0096056c0528b27120a281c0cb820308460f6a012c02500370454007804321c6003c08a8043015e006c00f88e500c223e2023c005070e280c17184810329010e357800500860d1419c80aa803717cc002801b039e18fc023412b868a381200dc0510a6a006a08fc33b05da417c29f8a0a82330cec00280211c0a280c24282ef033104568ea8b57013a250c32680a2816700140e7863f006e18841b38477205902be5ab80b3001e02bc04e81151a8e041e0898106822b2d5c04e80af0166003c07b8c10815f2d5c46e8337001e35fc05789428227001443182c9013e04bc09a8a0b20be0d141b5834b042e003405084a30881041e00283ad10c60b2404f812f113a282c32482fe81ef01b42f98005068203dc31f8dc5035a011e1a2804681ef1abc002816f0be600ec07b8e0502030d141ba83390c3606b48a28487074219d49118cad0a4a1eb411c40f7800a280c1d98427099e0bbc0bf8d7303f1027604e91d481672d5c0598d2c80cf02d4033826881672d5c007890711ba0cb4057d1d50042351c53080ce815717cc229831d077d019e0cb80671c11027600780050d5e17cc0918483080649e2023c1011c0900862f986af000a0154091401b91fa360c487400f800a2d5c00d800f0042351c1d6826a804347545ab80050036003c1a181df12aa03a42f0873b213a150c0918251067601b404e400f96ae23744aa801b000a10443a78337008e23cc6a3801f034e218c08a8e010042256c6d1905b0d16116c00787390156250c0e0857f148e0cea055c3370166034a010c06d00420d22023d1d5000a2d5c00d834103be23744aa85e10e7642742a1853916ae25542f091f7066e3a5c00d800502461dc4055833b1406011c23f886c8157151c2a1806d067624643b48acb096219fc129409f800a0fa4752409d8852022650182aa80db00141f4886305922e34752821d06c201b203dc33711b501b609a812f014201b4006897f00b217dc33a852500f501ae4318e0100430b24002886307d20eb45c681c118020aac2bf812308ea01a200dd16f16ae255400d895b0bc6241c00283ad00420adc61a895b12aa0b7419d87690cfe01ac22d8cbe80d70bb419d800501d215da00dcb5712aa01442a1801a80c31b74144405b920e030c46e40538676010a010c02116ae34b2028c051008701b40214051800a0eb41ba833912fe016410d84b4808700141d6876905560a14185831d0cd60b340cd8ea4804345bc073802100860cec82f8c110cfe2c9c4a9890511b630140688adb18122cdc3b6832315c6110c2a3848a80871db40a487708043039c00283ad004212ac3b687710da60f04055825903820aac33f814104321d343a482b50dba32ec2f08e5123ee3a5c27c8e44804300b4010403f85da15dc02d857a805b048c00240218042009629a925680432554483895b11ba24dc60288bd189628a423681810a62265a00dc03f120d002e1ac80c51fae0adc39d809f03520b8c1c78024800f27cc4a0400580160bf4002800700ea006c01088fb1242249c15b828a8043001c00d802d00162e8c12f8159070e1ae403a800905fa1dac00283bd09e22ff41a8820b004204640be89a5008627cc171808911e22af424f850a80870adc08989048043010c4a0401b805a002c5d1825f02b201d417e8005077a067c5fe401193e62412003c00b005a17ec17e8005000e2484494853d134a157422d801111f6006c49386af0be6382431080510ae2132c45b401b93e62dac15d8533087214d42724011800a002c0038921005a047c17e4007801600b42fd82fd002214f45868d7f02fa02bc2ae845b00360bac003864d1c12065c56081070041014616483ff028500860a282c91231001e00582fd002214f42ae8b0d015e018401685fb000e486a00dc00b00c200b417e80110bf614f42ae8b0d015e006c003c0070e75006e07b890680230014005800900c200b42fd82fd0e9e250c00d80530c9a1abc00882e3032e38246e28021122205f46e6806b08f607ec31f8d1d11d60cbc028817680d711dc62e4021805a37142f986af00161d2c16483ff0e920e840358319170e3ba2008c02d0be6002c3a582fd000a0e1c1c48e0512220b245178749004202740a9801080a70014005876b0261006e002800b0012018417e88ff1e36014c1728099030627b40618ddf0035014e002800900c23c6c4a1839900a5018600580090ed60ad439b8739056e0ae415d806102322c340be82d70aba116c09b813902560516005802d1232256c1ff86af0be63824310814383ca01ca09cc17d120e04ae2978f8f025504de00582fd00c205f415c811280c3002c15c82b7056a00b417e8005128623fc488874b07fe01844a086af0be62e44063845506320c4c1a781e103d23712030c00b056e001447f82b912220ffc3a582b505fa264c0da828680bf0aec15c873713da) (ReplayFast.packedGroup 6 0x1c00786b90c7a3d7a007c007001e004400d802d0a860014019816d193500ce0088007001e006c291802d800a1e6450480750d52251c5fc8b4901fa24ea00dc011001e001400382fd0212242c50480e7128e006c4af8f390099006e17e8005000e28244a38051123a01340e383d5144500460078007000a0aa41a08033005a150c00d9069000e00442714033800a1e64547401b800a0aa43cc8a0900ea006c4a382c507e62654046402d800e0044007800505fa042448e8a090bc203d2010c7711a86017404183e70fce10b200ec00b000d003e003800f003a002c3b5876d0ab613042ab400b800a1e64005401d800e298400dc6a920c20012008c00506820eb41f48a3a801f00145048006801705bc3608a27068a29c2003c00500161e543b5800f04b605cc003820b003600b400888f3120e27cc144895b0da6048200dc0050f2a0fd43a582cb0f1626cc01a82f10c9100460058005001e001c06f825b0ed6082c0b985fb05fa1044016801d233203146bf801b00210076005800701be003c002879513ee00d40238648803714f42ae853500620082003c00b000a003c0b9825b0ed6006c105802d000e241c4a18ba911ba486c002825b0f2a00d40908321041e07bc13040078016003c0028173003600b412d876b0416039c2fd82fd003a001a016c0050f2a2fb41f7826c800f14cc29a8411000e35fc062855d0022008604c81870fde20ac117401d81ce001412d879513ee055c107838717da270a007c01d000a002c3ca800f0e960fd43c589b305f22e5200ec01d000a002c0078b950e961e541fa878b0a4a1b4c3b586eb1456045c10582650042009649f8a9511b100862c880390c8a178451b8f29092206d426383191dc2423a00ec00b001e006e0028b950e961e541fa878b05f600143ca834107ea2e543a5878b0a4a28ac68a8117048a0c4c7d3842f1dba19ec2808a02801f002c17e801b120e0adc4aa85e1001e27744a1401b801e002c00d906905fa007429e8ddd0091007629a801c8037001417e876b0822082c0ab8bed011603046bf802c801f002c00286eb021e2fb4834840a8017003c00580330042447400d806d020e044c08f401b804200cc007911d00360012010c0330016003c002804300420104089891d0096073c1a2820b004a06dc4af404b801e002c019804312c600844a380410226038c48e88e101ee0cdc5aa8b5d12be36744f98533046e264c55a8189096d010602091548043046401091548087003c0058ba5127618fc01089470a7a2a5415188e08043008406d4033801e258c485803312be012c0298043001e00cc4af890b0016258c0028347097e264c0da85351276073c31f8037068a07fc1008197050221e43e3871680a7003c019895f1216002c2fd896300c2014c0254061856e035c4a34053801e00cc4af890b056e039c005896301b624ec25f89f31e722dac622854b013204ca021c00f0066257c48589630086012e84c88f68087003c47080331216002c2fd896303a6010c4a3926b04d208dc25f8c450a6606ac3fa87fb096e37743e24043801e00cc005896301b62bd2019c00b001e001435785f300664474021905f0096251c29e855d08b638240cc889d0a020a741de819b0ebd012e00780e7006623dc005911d1216033c01fc6d3051100ce019800b0be61abc007890b056e039c0028021128e00fc02581cf008e04aa025c00f234100fe4b1853d0aba116c5db86208067002c007890b11c2019c4a380c30231006e27a88628017003c4b189590016251c002801b01da1044813810c805b0314813860c8017003c4b189590066006c005800f000a00fc19d82ed00da00b201fc00f000a006c0058b91018e00fc88e82c9013e09c4745403f800a08fc091401b801e25644b18033001e238400d89471afe0cdc005895900da038c02581788037003c4b18959003600ce26f895e8037003c4708337001625644b180050066038c00d833b05da00fc0bc867f0ed221b423f8a02807f0cec01f403380d6001200dc8e1066e14cc2a18397157a2e442f08e9713d6127c1a6400b801e258c4ac890b01ce002c4af90bf003600cc4a38f0901a500ce4ac895f0382116c163833b0aee163457a401b801e2564005895f01ce242c470801b128e49ac0a580d28037003c4ac800b12be258c3408b130342039c85f845b12160adc2ac81c100360cec436857f181a380455683950006147479b401b9ad614cc69a854b08e620a429a846e8017003c4ac801b0016251c4b1890b056e0392005c00b001e001402982ed067600b688e802d04a21094044400b81da003c4b1890b056e039c3a7800b11ee007c0d38a9b05c605340308947165e3f5c148803280c3003c48582b7001623dc54d80e7034e0b8c0a680ed0ab2150c6ef873b1cf602e42f2856a8017003c48580e700c2251c29e800a80c300141a3800f1722031c07d858d18f9012e05a8ee28037003c4b1895901ce238400d8051123a2b2c48582b724b20f5c0bc8507029d00fe2c9803e8037003c27688e0801f02bc0078115013a006c5ab8c110d5e17cc0218d470166010635785f300860404012c0050d5e010c2f98e0514060ecc1778d06803702bc07680050822006c4838c05189600942558a2907f2010424c40258036003c057809d1286241c60281151896438c01283451452))) (q (q (ReplayFast.packedGroup 6 0x20e00283ec80ff00140bd406f800a468a036c00503ad01ae002906c80cf00147114065800a42a2030c0052395014e00291b880a30014508404f800a21ba026c00512b9012e002879c809300144844047800a24aa022c00511bd010e0028944808300144b0403d800a259201cc005127100d60028956805b001447a4017800a246a00ac7710d3a1a7c0228015107a11b460281670086129a00ac69f04ad0006002800112ae00544aa801705fa009671c8ebf180e1ecc3f58aa70461005e000915b002b000400a807520d2005c205401b83d61cea00ac0050002255c58480050002255c4ac870f000e1db483c86e7154e24543b883c10382003c001c041002a3e0c662837f04360b3402c830b06ee000a00cc041002a3fb2000c00500020bf400385590bc200640128961204e00b4495853503062af42a1849f0e760af4299801a805b001400c802512c2178400082fd000e15645c88abd174a150c4f680c7093e1cec73d80d505720adc34a891b121216b43a5829724990096000860b05f900760b087508033001400082fd00ea04ec2f0802c800300140008311000e156472080050622178409f8e7f180e091c00c835b0039000600280010422001458285e123ee1c3c023892b1faa11b401e8ad70a8a151c01c848a8003001400380350bc2201c5538047123a301c09f8ab50002075c303875303420092000c7c510aa2ad43e085e10e1e156432680490a72150c00e84ef002a01040008fed248a242a024c73b13d6079c08d40478bc2201c6038d43048d010e2a484d50b3901061bd86ab01d500d60028965160a17848fb870f15ae1dc401e85450a8e00d40208909180a25d464a8a328083104417583e6806b2c142f091f707ba12c424581a113c2182427e8034807b178439d8e7b057a00144b285851f72226a01cc5e1057606840dd819105c62784304814d1add00d6230846b109e046c74b86a28067001439d8d1d056e130a016c19d1236015c1bc8908805700144958a531235009616a84ef0e75008e3a8867f04f500861b8800c801f150c0a34007800a001c0118005000e003c4ab89551d7e2bac4d287551c7207dc3e0801105fa456a008c53d01dd003e003800f0022009401082fc804b0014198827d0621003e002800712c21784813800f23463c2473d873b057a1424019400f800a258400782fd001500865b88080801f095429e80951fae14bc4d2855d08ca11e441b8566801700148f34007800a001c4a28aa71222002c0108008801700140038945127e301c73f800b00ea251c09f8997006a00144a28e7f180e04fc553891103ea23ac93b8dc11a861272003c0050e1e00940078005000e0024015894501be07d48d3402b800e002401580df066e190446c802d00720ed44ac4039800a13144ab402b800a001c00480e701be0cdc32082a9005601d43cb8363070e3a044cf88df15e2236a015c0070012039c015800705a63be2015c00505d610444b285e123460ab43b88d1d160a3ee42894007800e24fc255870f001601d40158946806b0834490402b800a42e44a24007800a1c3c003802592ae2bac3aa813b0ea20e8c326835d1eb1001e002800705fa01d429e813b0b421cec15b803500ae2422003c007002200144b2892b145a3f5403740078e1e00ac17e80750a7a41a439d82fd00ea0094002853d12ba39ec45e80c5000e1572015c0110055009639b8739004900ae0028965160a00ac6a1813c805710440154035800a0ae448d8b0d03a20b5c3a9402b800a0adc39c8737004a25943b882ad005500ce1688608805b0aa41a3824e804b095439d8e7f15d60f1a010c1f501bd00762a285470037011455a883108e611bc8f04019960a47dc73f873b1cf63ee415b82bd11360c7c2c4861100ee069c19a80b0802f001419282b900ae245200ac12f186e02a2007c0150bc2003c29d8e7a802b00148d1893903961784027401184aa1784007ce7f15d62a8c1f58ab4801700141114007934a1422002c007000a28240038011004a00143cc86b9003a005c5f6800b01ce003c00a81731746150c1c38a03076613c42828019003618ec39d86131b120b946158467092624d200dc1af0c5100664f98916802b001c0088025000a1e6435c801d0016003c0104011800e001450480070016001c00b80050a8600440b68075193500462a1801701ce00444ac890b128e0adc5958015161a006c70e8f071bbe0d4422e4011800e005c002801106a20eb410f80190146250200cc0e7001e0014208874f003224fc47588ff01260adc93b81751b4100663b686ed00ba1dc429e8b0d07ce39a42cb8d43058201fc268852c802f001c00b8025000a1e6435c801d0016003c016825b0032257c0718d4a805b001c00b8025000a1e6435c801d0016003c01083f502e62e8c01e8a030a0a0192012c0050f32003c4fb8fcd05ea280a010c10300330064358401d9872001200bc005000e1e640108017075a0fa4164809f0c9610c41538220802f00740108005000e1e64175800f005a0fd43a5801714120ccc16585430da61bf40ae906904ca009439d8309057a2b3c79489eb10fd00b60aa800f000a104400f89170a861db43b886ef0dda3edc2894021800a001c5048075003a114400dc543002225644a380e3161a02dc2fe850e8023003c0028411003e0084488400f800a) (ReplayFast.packedGroup 6 0x142088007001a000c0458019000e000c04580e700020cac5ab89370a32241a006c003011600340298a0100810036001808b01362a9c48c8a01180e14cc75f8278800f0d1c001800f05fa1d2c1fa801500ae0b245548fbb17f640b4190800d0bee1e4427386750cfe00740038751005d00762fb81c1009d005600a80170572150c39d8ba50bc200e401a84ad0656010a00ac003163200c431f803706560374025400f8006022c0768411051a002e001800a800b02243b64003801e0024001800f01ce0fd43cb831b185e037a001c00f00120cdc001800511c2003c00a8ad700f5005600780df0c7a0aa402e40058006003c06f83370012039c002801f003a008c06f833705d600540fa84c5007201bc54f401d801e039c004833701be000c002801f0b1e0c6c0158021001e0c6c073800901be000c00f8337000a163c01582eb003a0192015c6a70be618f415483e90e5a0b1407082df0222078c311401d8006003c0738009066e037c002801c803f003c0738009066e037c0018005003e00ac011c9470416008c4af402b801e039c0048003003e00ec00780df01ce042c0048003039e007c1108037066e001431e870f00560b241f481f501020df43db8f83026a03fc050402b801e012c55389172126008e16989f2803f037c31e8337000a1c3c00f803d128e008c010401f8d4e17cc06f863d0552267c01b844f039e0cdc002804d008600ac021864d02fe028c00f404d866e037c00280df0c7a1c3c00e81f5004702040118e0c803b104400e401f899e35cc02c830b205a02ea00ecaa70039001617580ab019200140108015803e0192002c63d055217cc3538e0d087e121405e81c102ca04940264003801e037c19b800901ce001c00a82db11c2011446c85e10ee20afc1e08005180e000c0e8401580ea256401e893b0bc22a9c5d282bf123a00540364075866e0bac034806580ca00e2034caa700fd01961ad818c809b1a9c04e401380d20bf2007c065002601d417e8543001e012462d804c801f1c3c00085fb00260bf4038800e80cb004c03a82fd00ca01a602685430bd200ca032c01300ea015c17e803f954e01c448b4031954e0db2011c48108ee02847f64021a0c600f200fcaa72111006613e81f48027004c034870f003200c4009c023003200042fd870f0822007c4a3803d11ee2bac3a88755047607dc03c895f002627cc7f88449132e12dc25488131cc5007e00c8023003e0214000809300ca00b401d864d0be61a9c01580a300920adc53983c1007e0082049c0190046007c042841104f90216208870f008623ac6038a2900fe23fc7f08c4b180a155456d8463052a1fb40ee80f3030d01fe20880a48047006400085fb0046251c01e8aeb00fe1d5411d81f700f204b44af40798e1e1934039c4fb1eb1008e3878019004600c604a84c5008e28b40378b490062049a025d1a70085008e00c802303ea0aa420880010c7a012c02ec6a704f5012e13e803a80570fa432685f30d4e028c53080218cee19d421a84c9043a0c741d580208047104400c801d05722a9c6a78042803b244413e801680330064034801900020074058803a803b012c53080788033008c000802b007a23dc88e8c070032257c2f480131fe20074042893b015e126c2039085036a0174231809e80bb126c3858c0b11c2031c74540198be61a9c818893b174a0d541768019121500ae2088023003e000402e8073005600ea039c023003e01cc000841100ba00ac73240738002120c31d8e0d0046007c208805d00e61db4146926f061a02b2042c63b0906357c3a285f505c2028444e81af07520e0a039c63b09060b241f4807305c10176472876d0ee20174514848d0be61a9c818890f06b60d54289402b8d4e17cc3b8876d07821b4c7a5836f035e081467182cd07560dfa011c023005601a655b803c8057008c025800100d200ec04980a9005501a6011804b000201a405a874d01661dc4275808524c502ce31e86a7016610fc16640b5809602a4058ca8d09d502a6164863d0be61a9c70680b30c461ca421f84850e7e06b41628059017e0492034c76d236a1b4c03c403b95ae0132011c2a9000218f4011803d15ae1db402686d31865008e000803b00d202a43a680b108fa0b3401180b38382292a058c03b0152000431e8e0d0047008c057c95f12760e1448540ad95ae2412054c001007618f424180c91c1a02a4470895f121649642f480d10eae0adc17b873b0426151c0b140a98002008e31e82a9004501a60348aa711f21464487409f9b562ad2034c63d09063834553891d11f20bcc48b403b8822000431e8341154e027c1f482c9015200ec052895f00e201a439e85f5155202843db40699b960c04364812f1fd900ee05580a907d20d0431e803b0b2646cc21e8171038202b430b848508fa3e0c0b28069070102b631e857d194a1b247338fa70c4102ae16483e9068218f40d9843f038240b405e8fa706061884034848502c902a631e85f30d4e383421f848502ca01a47f640a585d604743b8409f855218f4553891d15ae245c2f986a71c1a10fc24281c102ca02fc092809d858a1cb2027c04f19b90056176801880071a241a884110382000c514805d0029001600283fa80af001402b4099800a1ea204ac0050c05024e0028128811b0014338408b800a0c42044c0051a3d)) (q (ReplayFast.packedGroup 5 0x400582fd000600340208049056e004c2a18ba5005e17cc007803900aa00b2006ca8d000f0014004800b05fa000c023892911f60adc71c8c071d7e1f0400380111241001e0058005008e000c494800912ce3afc47d82b7180e0bf46e68e39000217ec2a18ba5001e247c47380070656234a004c00b0e960bf40018005001200042fd8019002a006c02080430a7a007432685f3005e27b4062801f07120e6400b83ff05920264369832103e20574028800d0121007e001801b0082006400582fd002a010c06289ed0a7a00740028009000219342fd874b05d61dac00f801707fe0264369832102ba024403187371f1e017a00fc00b05fa14f400280090572347404b80271b9a0b942f68028803b002c001808300d6019c316803280372a3400c401580320014005800900020bac17e8003002a006c020801707120ae42a182e500261cec2f9802f1d0a025c01381970c4e116c2418039011a2ebc25789ed00fa03c403b401b801600140048001002a00144f84019800a002c004800105fa000c02389291c722a9c75f8c07121a1f0400a89210eaa2c3416b8010802b070400c400b8016000c045800500061db45468e3c801f06fc144873b0dbe036417b400d89fa168a003c2b7001900160038005008a0cdc000800300820054016800f05fa35fc021801317222af44f683970a8617cc01780610196127c241840310fe189c33b81970da607646cf822c80331d2c07c8056802b001c0028045066e000400782fd1afe010c00985430be600bc02a8060801f001c005400d8f8a1f044cb87fb001a06ac0538478801b071462282f7019a0ee2003c00d05fa009400682fd000a001c001805a801b000c0458005000e47bc5ab8003120e237451482b701a2301459b89e716520bda003c00705fa000c5538ae7180e1d443aa8387001a1a6455a87e50461003617e91ed09ea28ba003c00300d2022a002c005000e00b406f800d00920adc0df8a7305ee05a400582fd0a8627b400d400d800a001c1a1800f05fa0fd40068012800f1044002800701da005400e801905f90076076801505fa33e400085fb0006241c47985550ea2301c0388072802b000c0458b570006241c47982b714e6301c1f083df14521262003c005000e00541a1805713fa023c0e64015800a001c1fa82fd068600fc006c08f060d001e001808b01da10441464005800e039c00085fb000a0bf400a8049056e003400e80d703e9007617e832b174a00e2008c9a50021005600282fd01da104400a8019980e2b9c6868b90802b001417e8015000e039c0008003010207d4074815f07c50056002800d802a0bf2002c0030116) (ReplayFast.packedGroup 1 0x1200144b3800b05fa001c000800d0086012429e82b71e3627b41ac808708d50006002800912ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h46 h47 h48 h51 h52 h58 h59 h60 h61 h64 h81 h90 h107 h112 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u40 := (R (R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64) u176 176)
  have u16 := (R (R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64) u176 176)
  have u8 := (R u16 (R u7 (R u6 Z317 6) 7) 16)
  have u80 := (R u16 Z739 16)
  have u104 := (R u40 Z2011 40)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,Z1575,Z2551⟩,⟨⟨(R u1 Z376 1),Z3942,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z1731,Z2754⟩,⟨⟨Z563,Z4068,Z563,Z563⟩,Z1354,(R u70 Z1940 70),Z2846⟩,⟨(R u48 (R u16 Z752 16) 48),(R Z1478 u125 125),(R Z2169 u122 122),Z3254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3608,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1053 u69 69) u81 81),Z1620,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3966,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1198,(R u51 (R u43 Z1763 43) 51),Z2776⟩,⟨⟨(R Z602 u5 5),Z4091,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1378 26),(R u71 Z2002 71),Z2896⟩,⟨(R u26 Z854 26),Z1497,Z2303,(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3690,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),(R u1 Z1653 1),Z2692⟩,⟨⟨Z460,Z3998,Z460,Z460⟩,(R u57 Z1231 57),(R Z1847 u104 104),Z2794⟩,⟨⟨Z633,Z4118,Z633,Z633⟩,Z1406,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨Z909,Z1534,Z2361,Z3375⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u8 8),Z3898,(R (R u7 (R Z298 u5 5) 7) u8 8),(R (R u7 (R Z298 u5 5) 7) u8 8)⟩,(R u7 Z1124 7),Z1698,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R u26 Z1286 26),Z1884,(R u51 Z2813 51)⟩,⟨⟨(R u16 (R u7 Z691 7) 16),Z4163,(R u16 (R u7 Z691 7) 16),(R u16 (R u7 Z691 7) 16)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨Z979,Z1553,(R u57 (R u51 Z2490 51) 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,Z1581,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z383 1),Z3950,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1174,Z1742,Z2758⟩,⟨⟨(R Z574 u80 80),Z4075,(R Z574 u80 80),(R Z574 u80 80)⟩,Z1365,(R u70 Z1951 70),(R Z2855 u115 115)⟩,⟨(R u1 Z795 1),(R u26 Z1482 26),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1060 6),Z1631,(R Z2593 u122 122)⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,Z1207,(R (R Z1798 u107 107) u115 115),Z2781⟩,⟨⟨Z610,Z4098,Z610,Z610⟩,(R u60 Z1382 60),(R u48 (R u40 Z2013 40) 48),(R Z2906 u104 104)⟩,⟨(R u26 Z863 26),Z1509,Z2309,Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3811,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),(R u65 Z1670 65),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R u121 Z1255 121),(R Z1851 u104 104),Z2801⟩,⟨⟨(R u16 (R u6 Z644 6) 16),Z4133,(R u16 (R u6 Z644 6) 16),(R u16 (R u6 Z644 6) 16)⟩,(R (R Z1423 u90 90) u124 124),(R u57 Z2081 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z919,Z1538,Z2372,Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1132 u151 151),Z1705,Z2733⟩,⟨⟨(R Z525 u107 107),Z4036,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1892,(R u51 Z2818 51)⟩,⟨(R u7 Z703 7),Z1455,Z2148,(R (R Z3209 u122 122) u125 125)⟩,⟨Z986,Z1561,(R u57 (R u51 Z2499 51) 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),Z1587,Z2570⟩,⟨⟨(R u65 Z396 65),Z3954,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1184 u8 8),Z1746,Z2762⟩,⟨⟨(R Z578 u80 80),Z4079,(R Z578 u80 80),(R Z578 u80 80)⟩,Z1370,(R u40 (R u7 Z1965 7) 40),(R u40 Z2862 40)⟩,⟨(R u1 Z804 1),(R u26 Z1487 26),(R (R (R Z2272 u107 107) u112 112) u124 124),(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,(R u6 Z1069 6),(R Z1637 u80 80),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u26 Z433 26),Z3978,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1214,Z1828,Z2785⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R u60 (R u26 Z1388 26) 60),(R u48 (R u40 Z2022 40) 48),(R Z2910 u104 104)⟩,⟨(R (R Z895 u81 81) u90 90),Z1517,Z2317,Z3325⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3820,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1103 70),(R u65 Z1679 65),Z2706⟩,⟨⟨(R u43 Z484 43),Z4018,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u26 Z1271 26),Z1869,Z2805⟩,⟨⟨(R u70 Z667 70),Z4139,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u121 Z2100 121),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z950 u81 81) u115 115),Z1543,(R Z2381 u112 112),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3918,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R Z1716 u2 2),Z2742⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,Z1339,Z1905,(R u51 Z2823 51)⟩,⟨(R u71 Z729 71),Z1460,Z2156,(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z992,Z1565,(R u57 Z2506 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3598,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1034,Z1614,Z2579⟩,⟨⟨(R u65 Z405 65),Z3958,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1191,(R u51 Z1752 51),Z2767⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,Z1374,(R u7 Z1977 7),Z2886⟩,⟨(R u26 Z847 26),(R u26 Z1492 26),(R (R (R Z2298 u46 46) u47 47) u173 173),Z3305⟩⟩,⟨⟨⟨Z188,Z3666,Z188,Z188⟩,(R u6 Z1076 6),(R u1 Z1644 1),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z443 u2 2),Z3988,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 (R u26 Z1223 26) 57),Z1840,Z2790⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,Z2064,(R u57 Z2928 57)⟩,⟨(R u51 Z902 51),(R Z1529 u90 90),(R Z2326 u125 125),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),Z1687,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u43 Z493 43),Z4025,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u26 Z1277 26),Z1879,Z2809⟩,⟨⟨(R u70 Z679 70),Z4152,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,Z2117,Z3198⟩,⟨(R (R Z973 u52 52) u148 148),Z1547,(R (R Z2430 u107 107) u112 112),Z3415⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3932,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),Z1724,(R Z2750 u125 125)⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R (R Z1347 u59 59) u155 155),(R u40 (R u6 Z1918 6) 40),Z2835⟩,⟨(R u48 (R u16 Z743 16) 48),Z1468,Z2165,Z3244⟩,⟨Z998,Z1570,(R (R Z2537 u81 81) u115 115),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1003,Z1576,Z2560⟩,⟨⟨(R u1 Z377 1),Z3944,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1165,Z1733,Z2755⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,Z1359,(R u70 Z1941 70),Z2847⟩,⟨(R u48 (R u16 Z755 16) 48),(R Z1479 u125 125),(R u43 Z2185 43),Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1055 u69 69) u81 81),Z1622,(R Z2589 u122 122)⟩,⟨⟨Z417,Z3969,Z417,Z417⟩,Z1200,Z1773,Z2777⟩,⟨⟨(R Z604 u5 5),Z4093,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u60 (R u26 Z1379 26) 60),(R u71 Z2003 71),Z2898⟩,⟨(R u26 Z856 26),(R u26 Z1499 26),Z2304,Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3696,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),(R u1 Z1655 1),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R Z468 u90 90),Z4002,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 Z1232 57),(R Z1848 u104 104),Z2796⟩,⟨⟨(R u16 (R u6 Z635 6) 16),Z4119,(R u16 (R u6 Z635 6) 16),(R u16 (R u6 Z635 6) 16)⟩,Z1407,(R u57 (R u43 Z2076 43) 57),(R u121 Z2942 121)⟩,⟨(R u51 Z911 51),Z1535,Z2362,Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),Z1699,Z2729⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1886,Z2814⟩,⟨⟨(R u16 (R u7 Z694 7) 16),Z4164,(R u16 (R u7 Z694 7) 16),(R u16 (R u7 Z694 7) 16)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨Z980,Z1555,(R u57 Z2493 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,Z1584,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z385 1),Z3951,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1176,Z1743,Z2759⟩,⟨⟨(R Z575 u80 80),Z4076,(R Z575 u80 80),(R Z575 u80 80)⟩,Z1366,(R Z1952 u104 104),(R Z2857 u115 115)⟩,⟨(R u1 Z798 1),Z1483,(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),(R Z1634 u80 80),(R u51 Z2606 51)⟩,⟨⟨(R u26 Z427 26),Z3975,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1210,Z1799,Z2782⟩,⟨⟨Z612,Z4100,Z612,Z612⟩,(R u60 Z1384 60),(R u40 Z2014 40),Z2907⟩,⟨(R Z868 u2 2),Z1510,Z2311,Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3813,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1099 70),(R u65 Z1673 65),(R Z2699 u124 124)⟩,⟨⟨(R u43 Z478 43),Z4014,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1258 121),Z1852,Z2802⟩,⟨⟨(R u16 (R u6 Z647 6) 16),Z4135,(R u16 (R u6 Z647 6) 16),(R u16 (R u6 Z647 6) 16)⟩,(R (R Z1424 u90 90) u124 124),(R u57 Z2083 57),(R u121 Z3038 121)⟩,⟨Z929,Z1539,Z2374,Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3912,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),Z1707,Z2736⟩,⟨⟨(R Z526 u107 107),Z4037,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1322,Z1895,(R u51 Z2819 51)⟩,⟨(R u71 Z723 71),Z1456,Z2150,Z3211⟩,⟨Z987,Z1562,(R u57 (R u51 Z2502 51) 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3546,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1027 u5 5),(R u16 Z1590 16),Z2571⟩,⟨⟨(R u65 Z399 65),Z3955,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u8 8),(R u43 Z1748 43),Z2764⟩,⟨⟨(R Z579 u80 80),Z4081,(R Z579 u80 80),(R Z579 u80 80)⟩,Z1371,(R u40 (R u7 Z1968 7) 40),Z2863⟩,⟨(R u1 Z806 1),(R u26 Z1488 26),(R (R (R Z2274 u107 107) u112 112) u124 124),Z3292⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3661,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R u6 Z1071 6),(R Z1638 u80 80),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z434,Z3980,Z434,Z434⟩,Z1215,Z1833,Z2786⟩,⟨⟨Z619,Z4106,Z619,Z619⟩,(R u26 Z1389 26),(R u48 (R u40 Z2025 40) 48),(R Z2911 u104 104)⟩,⟨(R (R Z896 u81 81) u90 90),Z1522,Z2320,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u65 Z1682 65),Z2707⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,(R u26 Z1272 26),(R Z1874 u5 5),Z2806⟩,⟨⟨(R u70 Z668 70),Z4148,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,(R u121 Z2107 121),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z951,Z1544,Z2422,Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3922,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),Z1720,Z2745⟩,⟨⟨(R u16 Z532 16),Z4044,(R u16 Z532 16),(R u16 Z532 16)⟩,(R (R Z1344 u59 59) u155 155),(R u40 (R u6 Z1909 6) 40),(R u51 Z2824 51)⟩,⟨(R u71 Z730 71),Z1462,Z2158,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z995,Z1566,(R u121 Z2519 121),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3601,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1615,Z2580⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1193,(R u51 (R u43 Z1754 43) 51),Z2768⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,Z1375,(R u71 Z1997 71),Z2889⟩,⟨Z849,(R u26 Z1493 26),(R (R (R (R Z2299 u46 46) u47 47) u61 61) u173 173),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨Z189,Z3668,Z189,Z189⟩,(R u6 Z1077 6),(R u1 Z1647 1),Z2685⟩,⟨⟨Z448,Z3990,Z448,Z448⟩,(R u57 (R u26 Z1225 26) 57),Z1841,Z2791⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1393 60),(R u57 (R u43 Z2067 43) 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z903,(R Z1530 u90 90),(R Z2327 u125 125),Z3353⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3866,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1693,(R Z2723 u181 181)⟩,⟨⟨Z495,Z4027,Z495,Z495⟩,(R u26 Z1280 26),Z1880,Z2810⟩,⟨⟨(R Z682 u80 80),Z4158,(R Z682 u80 80),(R Z682 u80 80)⟩,Z1434,Z2126,Z3199⟩,⟨(R (R Z975 u52 52) u148 148),Z1549,(R (R Z2431 u107 107) u112 112),Z3417⟩⟩,⟨⟨⟨Z368,Z3936,Z368,Z368⟩,(R u71 Z1155 71),Z1725,(R Z2751 u125 125)⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R (R Z1348 u59 59) u155 155),(R u40 (R u6 Z1921 6) 40),Z2836⟩,⟨(R u48 (R u16 Z746 16) 48),Z1471,(R Z2166 u122 122),Z3245⟩,⟨Z999,Z1571,Z2541,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z1578,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z3945,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,Z1736,Z2756⟩,⟨⟨Z568,Z4072,Z568,Z568⟩,Z1360,(R u70 Z1949 70),(R Z2853 u115 115)⟩,⟨(R u48 (R u16 Z758 16) 48),(R Z1480 u125 125),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1056 u69 69) u81 81),Z1626,(R Z2591 u122 122)⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,Z1202,(R (R Z1796 u107 107) u115 115),Z2778⟩,⟨⟨Z607,Z4095,Z607,Z607⟩,Z1380,(R u71 Z2004 71),Z2900⟩,⟨Z858,(R u26 Z1500 26),Z2306,Z3318⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3756,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1093 70),(R u1 Z1656 1),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R Z472 u90 90),Z4006,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u57 Z1234 57),Z1849,Z2797⟩,⟨⟨(R u6 Z638 6),Z4121,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,(R u57 (R u43 Z2078 43) 57),(R u121 Z2943 121)⟩,⟨(R u51 Z913 51),Z1536,Z2363,Z3378⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),Z1701,Z2730⟩,⟨⟨(R Z522 u107 107),Z4034,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1889,Z2815⟩,⟨⟨(R u7 Z697 7),Z4167,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1453 u61 61) u157 157),Z2144,(R (R Z3207 u122 122) u125 125)⟩,⟨Z981,Z1558,(R u57 Z2496 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1585,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z386 1),Z3952,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1178,Z1744,Z2760⟩,⟨⟨(R Z576 u80 80),Z4077,(R Z576 u80 80),(R Z576 u80 80)⟩,Z1367,Z1958,(R Z2858 u115 115)⟩,⟨(R u1 Z800 1),Z1485,Z2264,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1065 6),Z1635,(R u51 Z2610 51)⟩,⟨⟨Z428,Z3976,Z428,Z428⟩,Z1212,(R u40 Z1800 40),Z2783⟩,⟨⟨Z613,Z4101,Z613,Z613⟩,(R u60 Z1385 60),(R u48 (R u40 Z2016 40) 48),(R Z2908 u104 104)⟩,⟨Z884,Z1511,Z2313,Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3816,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R u65 Z1675 65),Z2700⟩,⟨⟨Z480,Z4015,Z480,Z480⟩,(R u121 Z1261 121),Z1858,Z2803⟩,⟨⟨(R u6 Z650 6),Z4136,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1425 u90 90) u124 124),(R u121 Z2096 121),(R (R (R Z3050 u107 107) u115 115) u124 124)⟩,⟨(R (R Z947 u81 81) u115 115),Z1540,(R Z2377 u112 112),Z3385⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3914,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z1710,Z2738⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,Z1334,(R Z1900 u69 69),Z2820⟩,⟨(R u71 Z726 71),Z1457,Z2152,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z988,Z1563,(R u57 (R u51 Z2503 51) 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1028 u5 5),(R u16 Z1595 16),Z2573⟩,⟨⟨(R u65 Z402 65),Z3956,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1187 u8 8),(R u51 Z1749 51),Z2765⟩,⟨⟨Z580,Z4083,Z580,Z580⟩,Z1372,(R u7 Z1971 7),(R u40 Z2869 40)⟩,⟨(R Z814 u145 145),Z1490,Z2276,Z3294⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3663,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u6 Z1073 6),(R Z1639 u80 80),(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨(R u26 Z437 26),Z3982,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1216,Z1835,Z2787⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,(R u60 (R u26 Z1390 26) 60),(R u48 (R u40 Z2028 40) 48),(R u57 Z2926 57)⟩,⟨Z898,Z1523,(R Z2323 u125 125),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u65 Z1684 65),Z2712⟩,⟨⟨(R u43 Z487 43),Z4021,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u26 Z1274 26),(R Z1875 u5 5),(R u51 Z2807 51)⟩,⟨⟨(R u70 Z676 70),Z4149,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,(R u121 Z2109 121),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z952,Z1545,Z2424,Z3412⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3926,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),Z1721,(R Z2747 u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4046,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1912 6),Z2830⟩,⟨(R u71 Z732 71),Z1465,Z2161,Z3242⟩,⟨Z996,Z1567,(R u121 Z2522 121),Z3488⟩⟩⟩,⟨⟨⟨⟨Z88,Z3602,Z88,Z88⟩,Z1045,Z1617,Z2583⟩,⟨⟨(R u65 Z409 65),Z3962,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1194,(R u43 Z1757 43),Z2770⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R u26 Z1376 26),(R u71 Z1999 71),Z2890⟩,⟨(R u26 Z850 26),(R u26 Z1494 26),(R (R (R (R Z2300 u46 46) u47 47) u61 61) u173 173),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨Z190,Z3670,Z190,Z190⟩,(R Z1079 u150 150),(R u1 Z1649 1),Z2686⟩,⟨⟨Z451,Z3992,Z451,Z451⟩,(R u57 (R u26 Z1226 26) 57),Z1845,Z2792⟩,⟨⟨(R Z630 u69 69),Z4114,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u60 Z1394 60),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨(R u51 Z905 51),(R Z1532 u90 90),(R Z2328 u125 125),Z3372⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3868,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),Z1695,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,(R u26 Z1281 26),Z1881,(R u51 Z2811 51)⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1440,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3200⟩,⟨(R (R Z976 u52 52) u148 148),Z1550,(R (R Z2433 u107 107) u112 112),Z3422⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z1727,(R Z2752 u125 125)⟩,⟨⟨Z561,Z4065,Z561,Z561⟩,Z1349,(R u6 Z1924 6),Z2840⟩,⟨(R u48 (R u16 Z749 16) 48),(R Z1476 u125 125),(R Z2167 u122 122),Z3246⟩,⟨Z1000,Z1572,Z2547,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3517,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1005,Z1579,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z382 1),Z3946,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1172,Z1741,Z2757⟩,⟨⟨Z569,Z4073,Z569,Z569⟩,Z1362,(R u70 Z1950 70),(R Z2854 u115 115)⟩,⟨(R u16 (R Z760 u8 8) 16),Z1481,(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1628,(R Z2592 u122 122)⟩,⟨⟨(R u26 Z424 26),Z3971,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1204,(R (R Z1797 u107 107) u115 115),Z2780⟩,⟨⟨Z609,Z4097,Z609,Z609⟩,Z1381,(R Z2005 u104 104),Z2903⟩,⟨(R u26 Z860 26),Z1505,Z2307,Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3810,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1095 70),(R Z1661 u161 161),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z474,Z4008,Z474,Z474⟩,(R u57 Z1235 57),(R Z1850 u104 104),Z2800⟩,⟨⟨(R u6 Z641 6),Z4122,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1418,(R u57 (R u43 Z2080 43) 57),(R u121 Z2944 121)⟩,⟨(R u51 Z916 51),Z1537,Z2365,Z3380⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3906,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),Z1704,Z2732⟩,⟨⟨(R Z524 u107 107),Z4035,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1890,(R u51 Z2817 51)⟩,⟨(R u7 Z700 7),(R (R Z1454 u61 61) u157 157),Z2147,(R Z3208 u125 125)⟩,⟨Z982,Z1560,(R u57 Z2497 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,Z1586,Z2568⟩,⟨⟨(R Z391 u137 137),Z3953,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1181,Z1745,Z2761⟩,⟨⟨Z577,Z4078,Z577,Z577⟩,Z1369,(R u40 (R u7 Z1962 7) 40),Z2859⟩,⟨(R u1 Z802 1),(R u26 Z1486 26),(R (R (R Z2270 u107 107) u112 112) u124 124),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,(R u6 Z1067 6),(R Z1636 u80 80),(R u51 Z2613 51)⟩,⟨⟨(R u26 Z431 26),Z3977,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1213,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2784⟩,⟨⟨Z616,Z4102,Z616,Z616⟩,(R u26 Z1386 26),(R u48 (R u40 Z2019 40) 48),(R Z2909 u104 104)⟩,⟨(R (R Z892 u81 81) u90 90),Z1516,Z2315,Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3817,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R u65 Z1676 65),Z2703⟩,⟨⟨(R u43 Z481 43),Z4017,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1263 u81 81) u90 90),Z1860,Z2804⟩,⟨⟨(R u70 Z664 70),Z4138,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u90 90) u124 124),(R u121 Z2098 121),Z3158⟩,⟨(R (R Z948 u81 81) u115 115),Z1541,(R Z2379 u112 112),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3916,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R Z1715 u2 2),Z2739⟩,⟨⟨(R u16 Z528 16),Z4041,(R u16 Z528 16),(R u16 Z528 16)⟩,Z1336,(R Z1901 u69 69),Z2821⟩,⟨(R u71 Z727 71),Z1459,Z2154,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z990,Z1564,(R u57 Z2505 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3551,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,(R (R Z1609 u64 64) u160 160),Z2577⟩,⟨⟨(R u65 Z403 65),Z3957,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1190,(R u43 Z1751 43),Z2766⟩,⟨⟨Z586,Z4085,Z586,Z586⟩,Z1373,(R u7 Z1974 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z845,Z1491,(R (R (R (R Z2297 u46 46) u47 47) u61 61) u173 173),Z3299⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,(R u6 Z1074 6),Z1640,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u26 Z440 26),Z3986,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 (R u26 Z1220 26) 57),Z1839,Z2788⟩,⟨⟨Z625,Z4109,Z625,Z625⟩,(R u60 (R u26 Z1391 26) 60),(R u40 (R Z2034 u8 8) 40),(R u57 Z2927 57)⟩,⟨Z900,(R Z1528 u90 90),(R Z2325 u125 125),Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3825,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),(R u65 Z1685 65),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u43 Z490 43),Z4023,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u26 Z1275 26),(R Z1876 u5 5),Z2808⟩,⟨⟨(R u70 Z677 70),Z4151,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R Z2112 u107 107),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z957,Z1546,(R (R Z2429 u107 107) u112 112),Z3413⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z1722,(R Z2748 u125 125)⟩,⟨⟨Z555,Z4047,Z555,Z555⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1915 6),Z2834⟩,⟨(R Z735 u80 80),Z1466,(R Z2164 u122 122),Z3243⟩,⟨Z997,Z1569,(R u121 Z2531 121),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1051 u69 69) u81 81),Z1618,Z2586⟩,⟨⟨(R u65 Z411 65),Z3965,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u51 (R u43 Z1760 43) 51),Z2771⟩,⟨⟨(R Z601 u5 5),Z4090,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1377 26),(R u71 Z2000 71),Z2892⟩,⟨Z852,Z1496,(R (R (R Z2302 u47 47) u61 61) u173 173),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3689,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R u1 Z1650 1),Z2689⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,(R u57 Z1229 57),(R Z1846 u104 104),Z2793⟩,⟨⟨(R Z631 u69 69),Z4116,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u60 Z1395 60),(R u57 Z2072 57),(R u121 Z2937 121)⟩,⟨(R u51 Z907 51),(R Z1533 u90 90),Z2360,Z3373⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3897,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),Z1696,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R u26 Z1283 26),Z1883,(R u51 Z2812 51)⟩,⟨⟨(R u16 (R u7 Z688 7) 16),Z4161,(R u16 (R u7 Z688 7) 16),(R u16 (R u7 Z688 7) 16)⟩,(R Z1449 u157 157),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3204⟩,⟨(R (R Z977 u52 52) u148 148),Z1552,Z2488,Z3424⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3940,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1730,Z2753⟩,⟨⟨Z562,Z4066,Z562,Z562⟩,Z1350,(R u70 Z1938 70),Z2841⟩,⟨(R u16 Z751 16),(R Z1477 u125 125),(R Z2168 u122 122),Z3247⟩,⟨Z1001,Z1573,Z2548,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
