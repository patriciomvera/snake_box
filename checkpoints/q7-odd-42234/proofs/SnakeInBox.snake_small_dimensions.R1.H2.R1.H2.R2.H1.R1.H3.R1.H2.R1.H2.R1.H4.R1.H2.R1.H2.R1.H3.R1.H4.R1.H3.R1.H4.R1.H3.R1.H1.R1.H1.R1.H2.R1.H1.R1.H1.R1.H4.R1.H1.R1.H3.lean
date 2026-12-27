import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 130307497681061)) (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 16040845519) (lf 62129722712109)) (node (node (lf 1261056277933637640) (lf 15301640197) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 11584834534455803985946) (lf 122610110881943) (lf 7584211025)) (node (node (lf 11476983971) (lf 15704342545) (lf 11476983971) (lf 11476983971)) (lf 175926021685304) (lf 139103053717709) (lf 141304359002353))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 15301656676) (lf 11611234469) (lf 11611234469)) (lf 120410282221763) (lf 6913040425)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 12685041813) (lf 5839167571) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 1105937) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 729175) (lf 811091)) (node (node (lf 15369347237) (lf 125355600674856) (lf 15369347237) (lf 15369347237)) (lf 15235342531) (lf 8523603999) (lf 3416479))) (node (node (node (lf 1630343) (lf 3244369) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 138554572243056) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 8120770601)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 15301640199) (lf 10805813397) (lf 10805813397)) (lf 16980091037) (lf 136903762026697) (lf 25502392428)) (node (node (lf 819747502366670982) (lf 136351656640566) (lf 819747502366670982) (lf 819747502366670982)) (lf 125908377182403) (lf 1144036915530088654) (lf 3293455))) (node (node (node (lf 1679493) (lf 3490139) (lf 1679493) (lf 1679493)) (lf 3288719405) (lf 6376005711) (lf 130307900334283)) (node (node (lf 5838921751) (lf 1089553) (lf 5838921751) (lf 5838921751)) (lf 466985) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 14966579355) (lf 12214255633) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 122610379350171) (lf 210015244632158)) (node (node (lf 828759099802173576) (lf 119860189937736) (lf 828759099802173576) (lf 828759099802173576)) (lf 118211393167559) (lf 6913024067) (lf 3359011)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 129205167022243) (lf 128657222615126) (lf 129205167022243) (lf 129205167022243)) (lf 936859236700815496) (lf 129757741858980)) (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (lf 1499315) (lf 7583965263) (lf 68726792478797)) (node (node (lf 50029859676187) (lf 15704342533) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559979) (lf 999917878962176198) (lf 141303419363565)) (node (node (lf 15235113123) (lf 16643981329) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 1135028616763703452) (lf 141304291885296))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 12685025453) (lf 138553766936676) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 8121016393)) (node (node (lf 3422740499) (lf 3375481) (lf 3422740499) (lf 3422740499)) (lf 12416491669) (lf 6107619411) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 12214255623) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 5973385289) (lf 1859795)) (node (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 69825364451407) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 3424597) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702699) (lf 139654889193596) (lf 11879702699) (lf 11879702699)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 5704491029) (lf 3359103) (lf 5704491029) (lf 5704491029)) (lf 855785096552530086) (lf 1531272257522515988) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 15704342535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341807) (lf 136354006204616) (lf 208915598770236)) (node (node (lf 3288670247) (lf 116560715481146) (lf 3288670247) (lf 3288670247)) (lf 125908377247941) (lf 1144036915261587614) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (lf 7583703085) (lf 7449731147) (lf 131407411962027)) (node (node (lf 100615985488019) (lf 12214255621) (lf 100615985488019) (lf 100615985488019)) (lf 12416639145) (lf 990909030104334484) (lf 140203907735787)) (node (node (lf 8191210140627843104918) (lf 13422362641) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 122610245066907) (lf 1720444884026638398)) (node (node (lf 58827026571307) (lf 131954818023496) (lf 58827026571307) (lf 58827026571307)) (lf 963883583378350214) (lf 15772459235) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 7449927779)) (node (node (lf 139273) (lf 3342701) (lf 139273) (lf 139273)) (lf 12550856883) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276715) (lf 999917328870719638) (lf 141303419347153)) (node (node (lf 11342749859) (lf 17046683665) (lf 11342749859) (lf 11342749859)) (lf 6644342851) (lf 6376087639) (lf 3187075))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 16643981414) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 7584129097)) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (lf 101167016476820) (lf 14430150867) (lf 132507057823917)) (node (node (lf 1286173) (lf 13422362631) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 8120901717) (lf 2039929)) (node (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 105785658223678075989245982) (lf 3195149))) (node (node (node (lf 630801) (lf 3408215) (lf 630801) (lf 630801)) (lf 11745452199) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (lf 855784546461073558) (lf 121510599237843) (lf 69826572574823)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 4228309023) (lf 50033349713947) (lf 141304224522429)) (node (node (lf 92919941079177) (lf 12483084346) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172895966150788) (lf 193520355442768) (lf 3522841))) (node (node (node (lf 647175) (lf 3539297) (lf 647175) (lf 647175)) (lf 132503030849705) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 819742003734659206) (lf 13422362629) (lf 819742003734659206) (lf 819742003734659206)) (lf 136351858475176) (lf 12617996333166656897094) (lf 140203907735727)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 999920078253801626) (lf 141304358756543)) (node (node (lf 58827831861283) (lf 117661971955796) (lf 58827831861283) (lf 58827831861283)) (lf 4899528773) (lf 15772442787) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 131956025983066) (lf 4094042157) (lf 4094042157)) (lf 12175256455500821782594) (lf 13208364209366475784230)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 941365585509941392) (lf 110016824881924623227781164)) (node (node (lf 120407194837147) (lf 17046683653) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 66526426882133) (lf 1085498367919390896)) (node (node (lf 15369281699) (lf 109962437656616) (lf 15369281699) (lf 15369281699)) (lf 14161584323) (lf 6376054863) (lf 3260675))) (node (node (node (lf 581639) (lf 3260747) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 6778593321)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947558) (lf 14698602707) (lf 139104127590573)) (node (node (lf 1279055281468424212) (lf 14362001415) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 16980091067) (lf 8120901705) (lf 17181909176)) (node (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 117111478853827) (lf 140202699612367) (lf 3162383))) (node (node (node (lf 1417361) (lf 3539287) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 3691175955) (lf 1105925) (lf 3691175955) (lf 3691175955)) (lf 8120639543) (lf 117112149942421) (lf 61030076833871)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 1558295504352788506) (lf 140754468700348)) (node (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 7181475939) (lf 3277083))) (node (node (node (lf 9961593105864873607174) (lf 3408231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961229026295952) (lf 14966972619) (lf 1941613)) (node (node (lf 5972877333) (lf 14362001413) (lf 5972877333) (lf 5972877333)) (lf 34638576050203) (lf 12617996332616565440534) (lf 1144046262788145326)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 1144019321196298398) (lf 139103053766869) (lf 140754602934462)) (node (node (lf 102816082665643) (lf 128657088397396) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 7315693605) (lf 3162419))))) (node (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 119310502109321) (lf 125909316706469)) (node (node (lf 1433735) (lf 3211625) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 1261056277933621256) (lf 15301910628) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 11584825526706189451290) (lf 119311441649815) (lf 62129856716849)) (node (node (lf 12013854883) (lf 15704662122) (lf 12013854883) (lf 12013854883)) (lf 175926021685296) (lf 139103053717661) (lf 141304358969585))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 12684992683) (lf 128658162139236) (lf 12684992683) (lf 12684992683)) (lf 129206375243971) (lf 8121098343)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 12013838485) (lf 6107603027) (lf 139104127639781)) (node (node (lf 120407194820755) (lf 1187975) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 66526426882121) (lf 811059)) (node (node (lf 8412490009117514285188) (lf 11275124776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14161633475) (lf 52232909938767) (lf 3449251))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 139654083887216) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 13282196226605524254760)) (node (node (lf 1946329107) (lf 3473789) (lf 1946329107) (lf 1946329107)) (lf 105015777091735) (lf 8043744303020015894674) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 1135011022429847708) (lf 119311374647496) (lf 208915598770236)) (node (node (lf 819750800968704134) (lf 138550679928886) (lf 819750800968704134) (lf 819750800968704134)) (lf 117111747322053) (lf 1004422578034032798) (lf 3326223))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 3288719401) (lf 7449747535) (lf 130307900334251)) (node (node (lf 47832446984211) (lf 1187973) (lf 47832446984211) (lf 47832446984211)) (lf 8120639529) (lf 990910679573217476) (lf 69826438291503)) (node (node (lf 12819095703) (lf 12215001142) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 121510733439179) (lf 210015244632126)) (node (node (lf 828759099802157192) (lf 125357748158536) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393151171) (lf 6913024035) (lf 3522851)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 837765199746654370) (lf 131955757547606) (lf 837765199746654370) (lf 837765199746654370)) (lf 972888033719779464) (lf 125909249589412)) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (lf 1532083) (lf 7583965261) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 15704563818) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 999917878962176150) (lf 132507192107217)) (node (node (lf 8338730055520019054755) (lf 16644186232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 1135028616763637916) (lf 141304291852528))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 15906250925) (lf 139653278580836) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 8121016361)) (node (node (lf 3422773267) (lf 3408249) (lf 3422773267) (lf 3422773267)) (lf 12684927125) (lf 5839151171) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 12214919222) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 8120901717) (lf 1859763)) (node (node (lf 56628540153895) (lf 138549740404776) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 69825364451359) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 3490133) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702695) (lf 15906480331) (lf 59930564976683)) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 855785096552530070) (lf 12544182333624451366932) (lf 69826572574827)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 1794139) (lf 208915598770236)) (node (node (lf 89462576903014139050622984) (lf 117660227125306) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 193520355442768) (lf 3408153))) (node (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (lf 7583703081) (lf 7449731143) (lf 131407411765419)) (node (node (lf 118208171532435) (lf 12214902838) (lf 118208171532435) (lf 118208171532435)) (lf 16711622839) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 10805821584) (lf 13422960712) (lf 10805821584) (lf 10805821584)) (lf 140200551866551) (lf 122610245001371) (lf 1720444884026638398)) (node (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 963883583311200390) (lf 15369789635) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 3288703019) (lf 125358956118106) (lf 3288703019) (lf 3288703019)) (lf 58829979623499) (lf 7449927751)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (lf 12282388643) (lf 132505178595533) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 16644087928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911276699) (lf 1777753) (lf 141303419347121)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 6376087631) (lf 3195139))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 16912449638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398221003) (lf 7584129065)) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (lf 103366039732372) (lf 14698586323) (lf 139104396091597)) (node (node (lf 1946378261) (lf 13422878792) (lf 1946378261) (lf 1946378261)) (lf 11658900734477227884572) (lf 8120901705) (lf 206716306915384)) (node (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042054213) (lf 122610245099727) (lf 3244301))) (node (node (node (lf 630813) (lf 3424599) (lf 630813) (lf 630813)) (lf 12819226795) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 14295474325) (lf 3506559) (lf 14295474325) (lf 14295474325)) (lf 1515577) (lf 119311307530437) (lf 62129856897103)) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (lf 8523341879) (lf 1558297154224275530) (lf 139104127525053)) (node (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 23623041104) (lf 3162395))) (node (node (node (lf 385055) (lf 3375461) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 963857191810515078) (lf 13422862408) (lf 963857191810515078) (lf 963857191810515078)) (lf 1531963) (lf 12617996333166656897046) (lf 140203773485263)) (node (node (lf 2886000675) (lf 14362484822) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 990912328639266970) (lf 140203773386943)) (node (node (lf 10994520702001000833058) (lf 119860995244116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436416071) (lf 1053967672365564066) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 12175328513094859710530) (lf 7584145509)) (node (node (lf 1450129) (lf 3359091) (lf 1450129) (lf 1450129)) (lf 12685090995) (lf 1080978823360118928) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 17046741118) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221082) (lf 5973401685) (lf 9445818464107209818288)) (node (node (lf 11611218085) (lf 116559507521576) (lf 11611218085) (lf 11611218085)) (lf 15235326147) (lf 8523604055) (lf 3293443))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 8121098313)) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947542) (lf 14430134467) (lf 9298240007368016167116)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 119311441764553) (lf 140754200232120)) (node (node (lf 100617059377319) (lf 12214648886) (lf 100617059377319) (lf 100617059377319)) (lf 125907571876035) (lf 140202699612319) (lf 3211535))) (node (node (node (lf 1679505) (lf 3359067) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 1695823) (lf 131407546245347)) (node (node (lf 5838659603) (lf 1089543) (lf 5838659603) (lf 5838659603)) (lf 3825655849) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 12765570287405265141786) (lf 139104060407996)) (node (node (lf 828759099802173604) (lf 139650460008506) (lf 828759099802173604) (lf 828759099802173604)) (lf 98530627489893313900199942) (lf 6778806339) (lf 3522845))) (node (node (node (lf 1302673) (lf 3424615) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 16040714443) (lf 62129722712165)) (node (node (lf 5973155863) (lf 14362386518) (lf 5973155863) (lf 5973155863)) (lf 94902964506261946789871642) (lf 119311441748167) (lf 1144045712696787118)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 121510733455517) (lf 1153061708313116862)) (node (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 6778560549) (lf 3277107))))) (node (node (node (node (node (lf 548871) (lf 3506487) (lf 548871) (lf 548871)) (node (lf 129204361715875) (lf 125358687682646) (lf 129204361715875) (lf 129204361715875)) (lf 972891882211819716) (lf 130307497435301)) (node (node (lf 1695879) (lf 3359083) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 1712209) (lf 59930565189709)) (node (node (lf 1269787) (lf 835589) (lf 1269787) (lf 1269787)) (lf 11584834533905444192282) (lf 122609976631447) (lf 7584194609)) (node (node (lf 15235080355) (lf 16107044881) (lf 15235080355) (lf 15235080355)) (lf 175926021652528) (lf 1135028616763703500) (lf 141304224751857))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 15906218155) (lf 131956697071716) (lf 15906218155) (lf 15906218155)) (lf 129207314784459) (lf 7584145481)) (node (node (lf 3422724115) (lf 3539315) (lf 3422724115) (lf 3422724115)) (lf 12685090981) (lf 5704933443) (lf 130307900350669)) (node (node (lf 120409073901723) (lf 11274616839) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 5973401673) (lf 679987)) (node (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 69825364451415) (lf 3482023))) (node (node (node (lf 4899282953) (lf 3375445) (lf 4899282953) (lf 4899282953)) (node (lf 7449468967) (lf 138555109113976) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 1925227)) (node (node (lf 5704425491) (lf 3506557) (lf 5704425491) (lf 5704425491)) (lf 105015642841239) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 14832345237) (lf 835591) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 136354006221012) (lf 25502392380)) (node (node (lf 819750800901554310) (lf 139650191573046) (lf 819750800901554310) (lf 819750800901554310)) (lf 125907840344261) (lf 1144036915530088606) (lf 3227925))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (lf 7583703087) (lf 5302214727) (lf 130307900137643)) (node (node (lf 47832447049751) (lf 11274616837) (lf 47832447049751) (lf 47832447049751)) (lf 991289) (lf 990910679573217428) (lf 110620845065368920025317422)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 121510733439131) (lf 210015244501054)) (node (node (lf 1400875) (lf 13422608456) (lf 1400875) (lf 1400875)) (lf 927851487757353094) (lf 7181459523) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 972891882211819656) (lf 1062975421309026468)) (node (node (lf 927837191354318982) (lf 3539307) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466531) (lf 7583965257) (lf 68727060930661)) (node (node (lf 50031738740763) (lf 16107044869) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 972895731106496662) (lf 141303419363537)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 1135028616360984732) (lf 141304157634800))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 15704342630) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 6912811049)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 103366442500260) (lf 6107586627) (lf 139104396091621)) (node (node (lf 981886983952629915) (lf 12482723847) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 729173) (lf 1728691)) (node (node (lf 56628003266595) (lf 139649252048936) (lf 56628003266595) (lf 56628003266595)) (lf 46734412128323) (lf 69825364418639) (lf 3227913))) (node (node (node (lf 237585) (lf 3539285) (lf 237585) (lf 237585)) (lf 12819243183) (lf 14027432133) (lf 61030076801067)) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (lf 828762948696850582) (lf 1531270608053633044) (lf 62129856929871)) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (lf 8523341883) (lf 52232909905995) (lf 141304224653533)) (node (node (lf 97318121824421) (lf 119859250413626) (lf 97318121824421) (lf 97318121824421)) (lf 8412634141899923931268) (lf 23623090264) (lf 3424537))) (node (node (node (lf 385041) (lf 3490145) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 7449862223) (lf 129207851638955)) (node (node (lf 118209782145171) (lf 12482723845) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297257) (lf 1761367) (lf 132507192090799)) (node (node (lf 10805805200) (lf 14227767313) (lf 10805805200) (lf 10805805200)) (lf 140200551866543) (lf 999920078253867210) (lf 141304358887647)) (node (node (lf 58827026554915) (lf 138551887888456) (lf 58827026554915) (lf 58827026554915)) (lf 1646665) (lf 15369789603) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 3020251173) (lf 14630568026) (lf 3020251173) (lf 3020251173)) (lf 58829979639883) (lf 7449927719)) (node (node (lf 663569) (lf 3309935) (lf 663569) (lf 663569)) (lf 12282388627) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 87421711769747) (lf 16912449541) (lf 87421711769747) (lf 87421711769747)) (lf 105015911211163) (lf 5973401685) (lf 1153054011731837136)) (node (node (lf 11611185315) (lf 100066832859176) (lf 11611185315) (lf 11611185315)) (lf 13356277955) (lf 8523604059) (lf 3219847))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 17046683750) (lf 1433647) (lf 1433647)) (lf 1053962173263995074) (lf 8121000009)) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (lf 103366442385556) (lf 14295916739) (lf 139104396091565)) (node (node (lf 4093878299) (lf 14227767303) (lf 4093878299) (lf 4093878299)) (lf 12685107373) (lf 729161) (lf 141303956054201)) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 140202699612375) (lf 3260685))) (node (node (node (lf 9887797121271134814212) (lf 3473751) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 954848892909928580) (lf 3539327) (lf 954848892909928580) (lf 954848892909928580)) (lf 3825655849) (lf 119311307530389) (lf 62129856897071)) (node (node (lf 6375858207) (lf 16912449543) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 1558297154224275482) (lf 140754468831452)) (node (node (lf 97318121808009) (lf 131953878499386) (lf 97318121808009) (lf 97318121808009)) (lf 56630687899719) (lf 1859683) (lf 3195163))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (lf 797232803100295312) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 963870385950048390) (lf 14227767301) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064422427) (lf 12617969311018801217558) (lf 140203773485231)) (node (node (lf 3422904355) (lf 14630469649) (lf 3422904355) (lf 3422904355)) (lf 860289795624386718) (lf 999919527894007962) (lf 140754603065566)) (node (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5436416069) (lf 1876069) (lf 3244337)))) (node (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 120410416455883) (lf 8121016421)) (node (node (lf 1712273) (lf 3391859) (lf 1712273) (lf 1712273)) (lf 12416606373) (lf 1080978823225868432) (lf 139104396091627)) (node (node (lf 120407060603027) (lf 139271) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 5973401673) (lf 1153054011731607728)) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (lf 13624729795) (lf 6376054815) (lf 3326211))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 8121098281)) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (lf 11437233557518980268054) (lf 14430134419) (lf 9298240007368016167084)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 136903762043093) (lf 16711876792)) (node (node (lf 100617059360931) (lf 128655075131446) (lf 100617059360931) (lf 100617059360931)) (lf 117111747289283) (lf 140202699579599) (lf 3244303))) (node (node (node (lf 1286277) (lf 3391835) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 5436465227) (lf 131407546245323)) (node (node (lf 3691241495) (lf 1106053) (lf 3691241495) (lf 3691241495)) (lf 66524279136297) (lf 121510599237781) (lf 69826438324303)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 122610379350227) (lf 2089087)) (node (node (lf 792726454291169416) (lf 116561655005256) (lf 792726454291169416) (lf 792726454291169416)) (lf 113812943986883) (lf 6778806307) (lf 3359007))) (node (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 14966972615) (lf 68727060930667)) (node (node (lf 1261056277933637652) (lf 14630469637) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 11584834534455804051498) (lf 119311441748119) (lf 1974385)) (node (node (lf 12013838499) (lf 835601) (lf 12013838499) (lf 12013838499)) (lf 1144019320927797406) (lf 139103053766861) (lf 140203706269886)) (node (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013063) (lf 13134568224772871192612) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 14362132566) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 129757741859012)) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 11289668611578869858322) (lf 5436465225) (lf 59930565189677)) (node (node (lf 32437673631771) (lf 1089638) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559987) (lf 122609976533143) (lf 7583965233)) (node (node (lf 12013887651) (lf 16107315312) (lf 12013887651) (lf 12013887651)) (lf 175925887434800) (lf 995415378645057692) (lf 141304291885304))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 11879686309) (lf 136354743648356) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 7584145449)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 12685090965) (lf 5704933395) (lf 130307900350637)) (node (node (lf 120409073868947) (lf 11275395112) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 8120901719) (lf 203416228479026)) (node (node (lf 30239321546787) (lf 131952670539816) (lf 30239321546787) (lf 30239321546787)) (lf 8338874188302428700867) (lf 52232909938719) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 139654620758136) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 46731190509587) (lf 3539325) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 1531272257522516036) (lf 1957999)) (node (node (lf 14832607389) (lf 1106022) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 136354006221000) (lf 208915598770236)) (node (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 1144036915530023070) (lf 3227927))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 3288703017) (lf 6375989323) (lf 131407411962059)) (node (node (lf 84023517546408279781031942) (lf 11275378728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8120639529) (lf 972894631594852500) (lf 110621361578709332299202606)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 121510733373595) (lf 1720444884026638398)) (node (node (lf 32438747504683) (lf 128656283091016) (lf 32438747504683) (lf 32438747504683)) (lf 963880284776317062) (lf 7181459491) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 972891882211803272) (lf 129757741613220)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 16107217008) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 999917878962077846) (lf 141303419363505)) (node (node (lf 55528357404707) (lf 16912621692) (lf 55528357404707) (lf 55528357404707)) (lf 5570601027) (lf 1826911) (lf 3162371))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 15906218149) (lf 16107044966) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 8121098341)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 103366442500244) (lf 6107586579) (lf 132507057823949)) (node (node (lf 981886983818403986) (lf 12483354682) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107757) (lf 5973385289) (lf 15168323762)) (node (node (lf 56628540137507) (lf 102266795671606) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021443) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 368657) (lf 3359063) (lf 368657) (lf 368657)) (lf 16040468655) (lf 14832771277) (lf 58830516477995)) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 1531272257522401300) (lf 62129856929839)) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (lf 4228309039) (lf 52232909905947) (lf 141304224653501)) (node (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 8412670170696942895236) (lf 23623090256) (lf 3490073))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 118209782210711) (lf 12483338298) (lf 118209782210711) (lf 118209782210711)) (lf 16711622825) (lf 52232641372183) (lf 140203907735759)) (node (node (lf 1335331) (lf 14228267092) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 999920078253867162) (lf 141304358887615)) (node (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453701) (lf 15772442819) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 7315234859) (lf 128657491050586) (lf 7315234859) (lf 7315234859)) (lf 58829979607107) (lf 6912794663)) (node (node (lf 1187977) (lf 3342703) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 132505178579145) (lf 110016382146554406048989228)) (node (node (lf 102815008792731) (lf 16912523388) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 48934106603593) (lf 1153054011731837104)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 13624713411) (lf 6376087583) (lf 3227907))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 8120999977)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 14295916691) (lf 139104127590605)) (node (node (lf 4093878293) (lf 14228185172) (lf 4093878293) (lf 4093878293)) (lf 12685107357) (lf 991321) (lf 17181909208)) (node (node (lf 96218610196643) (lf 119858981978166) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 1286289) (lf 3490135) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 15906611405) (lf 13355929156955920744490)) (node (node (lf 1237015) (lf 57349) (lf 1237015) (lf 1237015)) (lf 466999) (lf 121510330785941) (lf 69826438324327)) (node (node (lf 10551960982613777399830) (lf 16912539772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8523341855) (lf 1558297154224209946) (lf 140754468831420)) (node (node (lf 101716168319113) (lf 136351925076026) (lf 101716168319113) (lf 101716168319113)) (lf 56630687883331) (lf 6913040483) (lf 3244315))) (node (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (lf 1080961229026328720) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 963870386419851398) (lf 14228168788) (lf 963870386419851398) (lf 963870386419851398)) (lf 34638576115739) (lf 12617996333166656798742) (lf 1080995317913600174)) (node (node (lf 87650737709102135901454371) (lf 14630920282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196298414) (lf 121510733455565) (lf 140754603065534)) (node (node (lf 96218878664867) (lf 14227914836) (lf 96218878664867) (lf 96218878664867)) (lf 114912455614661) (lf 7315693637) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 6913040457)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 12416606357) (lf 1728595) (lf 132507057873101)) (node (node (lf 120409073885339) (lf 1187847) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 8120901719) (lf 1153054011597390000)) (node (node (lf 15369314469) (lf 119858042454056) (lf 15369314469) (lf 15369314469)) (lf 14161600707) (lf 8523604047) (lf 3350935))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 7583899689)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835849238) (lf 14698569923) (lf 8855504637150434525356)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 16980091053) (lf 136903762043081) (lf 2072701)) (node (node (lf 783718705347707014) (lf 131953610063926) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840311491) (lf 140202699579551) (lf 3260687))) (node (node (node (lf 1417349) (lf 3440987) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 5436465223) (lf 131407546245291)) (node (node (lf 5838725143) (lf 1187845) (lf 5838725143) (lf 5838725143)) (lf 8120639543) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 122610379350219) (lf 69826438225983)) (node (node (lf 828755251310133384) (lf 117661166649416) (lf 828755251310133384) (lf 828755251310133384)) (lf 118210990497987) (lf 7181492323) (lf 3522847))) (node (node (node (lf 1695889) (lf 3506535) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 16040714439) (lf 62129722712141)) (node (node (lf 10330573028832359645192) (lf 14630821978) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 11584834534455804051482) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 15235063971) (lf 1187942) (lf 15235063971) (lf 15235063971)) (lf 1441185969646010416) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125705) (lf 130307497681093) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec61a98764975f166c5c18bad95ba13c25d5c8af10a52ea654c84f09717232c42747a58ec61e944684b898bd21cba5b3c0d1024e02fa58ac19f109717a434d86088f471e8c48882e5162a2d9a231c46108c51f0e0138025099d1e7e03c879f0f851eee3b483850e0617423d1c0d70f76038447487a305a62c54425873896830d145c148e5891a1742425cb4116520b4c17088e5120a0d1442589150f0a1dfc48689191706189446488f10f5615044228b8890970d1446f88d900422e2c4768329109623d42a0804b11e22ea43d588c9170624643c1862512192ea640b838304be187c0f1819f12012e2e1a2836b171624625d3cb83174b23245d1c7ab173f219c2e647a38f76038447480d7162a1e8c5984b81895216442aa47a391d2008c01281030f9a1e8c40d87c90f562324594834507022e0c48c877f06d6245419488ec96f31cac33847bb91f22c5406b87bb16f20b4c39c4b7985ae2de45c088e896f32d0429e88f50a7e23c45bc891905a60b5c17088e911ca2b4c1448b9f12092de601380250f062de44864b7796ee133a5d0c847117e21a25cfc027004a18944868785122a133c422884710921eac3d087a3119221a446087630ba61d143a086c7090a0c8c33c8719039a0ab25a0c2d30e791eee47c8b1501ae009c012802302061f2c3e687a10f46211c43587bb159e2d025cec7a1108e133a5cdc58f0ec92e661ca83e4962b148458a4b9786721d6a5cac12706412d1e3578068962b2c545a346e18dc21d823f5c8af0fd52c5658a8b6b11d12d2e176873c9693144c39e4b15969a23e407d851301ae2d241a98b149693144c5a48b159232241458a8b4a9693241446c88df00422e4c02488e50eba144c0d58b490f1214d429688f111ea12c439e862112020f1c273840f05521c443074b938a262bca5c8c6790e852e3e1e3860696d31acc5b4484b90962caa5c6ca6f10912e2e5c38b8297132cac47a4b8791921eac433859b0b992e16148836b06352e0e2cd876496cf00940118b6697030d145944b7f8ec22df65758866960b1ddc582877896f7095c0464b79899e12345bbc8490ba62dd63d1886a9097212c3a287a711892a4e54988c896e716542e64b718f422dbe40c838096db0bac39d4b6b8a262c5a231c4630ec121d645f887496d31ad40344b678e66040c5b2c8b316c721bc3e74b618a7a2bca5afc3c70c152d76191831a96b71b5c30c4b5987022c6c40c4b4996921e1448c890d0a6a14b447888f515aa2b3c1e9858f120a1d9436888cf0f46200443d82b90e4618625abc7fd16ab232c40b4b538f4622b23e9c8b70fa52d461918380969f22b4457881a969b144c39b4b4b95e623925a4c77f168f14dc4884b4582ce0df25a1c76508da1d8a5a0c4cf11e92cfe145831a8fab22e43ea47bb8b1e17323cac0790f761e543ea859502252cf62a0873c96771ccc5768764967313c42358760966f1eac4648764966b0ce418d4b3385561832595c027004a2caa598c2eb0e712cbe0cf8608965b0f240344b2b8942132a594c28905d60b2a593c3290e892c962d9842b0ae92c8e35c8068964322ac58fc8bf11792c764558b1b8f4222f43a24b198a7a1cf258bc2eb0e792b5e013802515ad2c56313862d121a23c4589c783162314fc39b4b0f8b2a1d92586c58f0a152c2e2db8510961322a43994b07885a15d2582c5bf0de20232580cb01108d2c0e356871e96031e8457fc8ab0e652bf63b18afb95da1cca57cc28905d20b3257bc7a710952bd645f884695e70bbc39e4af1833e076a577c76315db22a4575c8cb11912ba62da851095cf0a54149801e8fcf229c3f348098f562022572c3d315a92b8e1e3840e95c31a8c3ab4adf8a821cda56ec853115e233a417c8a7105d2b6e2ef87268b4712a42d18ad987b213c256bc4a309952b56258853b0a192b4e14482eb05992b462298068956f112455b4acf896214f42854acd91921eac40b838090470e3421d8419076e20cc45b88229597182c30484550d6201a2564c60b0c1211541e54ac188fe2b02563c2090ced2b162ec86830ca12b0e45d888591962212560c25b01192afe3c18774957b176432c4ab38bd62aca55dc20306412ae62258572956f112c3aa4ab58e5a0c342b74ab38bda007a558c1f906392abe2f6872e955b1bbc555c7810ee92aa607280e314ed21f644c887c954f03042644aa58752181a551c36f0b7e1df2550c1270add2a7e1e98482953b038415d4a9b83560ae254cca93109d2a5e22b866e952b144c2848a4e95271eac4224a918afa01a2547c33d14f92a3614b8299003d2a2e33886770462112c0344a898f761ec602a87950f611e3e3c7800a950f17bc2168674950b17bc2f8801e9507002c02a878f116e1eba540c8cb0ff929fe3dc88b7107929f635586a900d129ee21585b90ad929e61ae876287bb0f7421383a694ef06bc0d88a75801601e43c988b90f7529ce3dd807894e31d04537c7a3118129b61cd83970cdd29ae06884e694d306441584a6785b21cca532c6231375298e0cf860a94c3296416c819f14bf0b8c4ca4a5d93ee188c4fd4a5b8a3e14cc4ef4a5985a60ab252bca5314ab289c518861b147d294e5298a210c462892529c61d0c5e28ba528c51f1409293e527852b0a3e27c2527c9fd0a2a2832526c129001a01a2525c02b015e04ec094807b00d1) (q (ReplayFast.packedGroup 6 0x1cdc289854112d603841ea85cd09ee337e5c5886699bb027404d871c99b71e8445e874099b323242ae807f00f615e42e14cd79192331e03f807b0b9132fe368876099732b8c4b548c9998e32e465f858f00fe01ec2e38561131e258c4c9807d00f60df45d888c90f5622ec66ac74506460ca459f896699a70f1c4bd4cc98a6e1cca663ccc713160b946644ccd976e1d12664ccc9198e262c666873299a31d04667cbb70ec133366638537131533266648987197232fc4c78cc71326163c04e809b115222ac3d587a1119222f43b087410d8e19e43c3871a999725ec638c09d012e18d46384cc99962331e2ae8cc58a7a2c5a661c5cd0e8a330658f8868997f157403f807b0af2171a65cc55d1972261c02b805b0b6a162c65f898b0c7625ac65c855d00ae016c2da858b197e262c04e80970a76103c1e38a52997f1dfc6524cbd81a20aca65cc05700b616d42c5809d01361e0465c871e997714dc5ba4cb980ae016c2da858b0d5a25ec60b805700b616d42c587810aba329629e8736985b321c3974c0d87420f922aec05b00ae157460685b50b0d303661b855d12de163c4c98ca5130e30b46064cb78cd20c82616c69d013a026c04b88730d8e1c7c4bf8785131614ac3b088c90f5622a4399861d0c560b4c4bd8c1b92be067c0f14c0d9306264c2fd8c1a90e7027404d871d0e9a1c622fdc645013a026c46488cd0f561e844398cb713161e1458185d90c8a303439b85fb185a17f265bcc19013a026c03f807d196b1ab4659c6fb0e3132c6654898a995f1b1c3b04ca5932625bc2c78ca4995b1be43374cab8c3625ea654c62312fd3296652897e994f14fc39e4ca58da21d84651c8c90f5632864338c9f8a5a173264ec52911c9326e39b898a99330ae464bc8cf100322bc4004c95919e21ee457887a9927234c57b84c6992318ac4af4b03960625ea580cb010991323e368897e991b14c4645c2e50e653226298873298ef015c47180ed01a930de02d80570b19157603f807b0b92016c02b858d18ee163c2ae8545186e1dfc39c4c3785a625bc4b9851509420a24145896312ce31b461b8c8390ae21bc402455d8aba31dc2c78c82990f006400d85f2990b214445f889c99071cbc4b789730a2a128403f8923190617ac1f58543013a025c20483a9098e211e5e68846990725fc4b789730a2a25ec54c8c8312d52a6625083d5076613c454c84c69907027404b8c4907420e6c2044c49813a025c03f892300b6238c6244c818efe188439c8c7f85de257a63ec71f0d5a306263dc61d12f531de4b7897318ee262c2c7851916eb0b9439988ad8b9a2dd44564c7986461d125d4cba918ad31de03f807b00b6015c2e4858d18eb1dfc39b4c7381c213cc5d1cba3109d31c6207896a8abb016c02b855d0b0d31be5c588a898db03842794c6b80fa01ec19c8b6d06e931a61d984c698cf0d14594896298cb12842634c638b22172a630c6cb0ec1317e260812898bb0bb41664c0d8d0630343c2898e98b7311c4c34c5985de1ce262bc4a10991315627883d30811306e60d876098a710c42ba4c51869a2c3a627c7810ead31363c0875498971e1438f481f8be61cba3d4c7a9103d31261e883eb0811311e30d897e988b150461d4c438b361d823a4c4a109922e343a44c4184fa0aea537ca6f10ed30fe1758289055930f629f8c3b92d6187c4bf4c3784f60a244b18c1f81c20d1c15d45fb983e257c2fd8637131530c6146828f003d17ee60f895f117a2274423818d0bf630dc61889730a7e30ea618c513130630c44b78541187718e44b54c398ffa232c3e44c318bb2128461884cb01820ac261bc2eb12c618e44b585410a7e25bc4b984a11306176428984cb1862030415983231866259c19c898f186b1a0c3a14c3384fa1c9a618c27b0e4d30be3bf8754983f307c4bf4c2d8a7e14f44b583b312dd1e4e45c879295132a2403c4c2b81c213d2614c0e10579309e32c8653087a1062612c6d71779308e1a8838498430bbc0f14c1f831a026c04b861d03c60bbc4c547af8f5e015260bcc171315303604e809b0cf219ec6064c158b1e165460a4c1d8e8a2c843994a7194e222b260dc6d712fd30664bd8c178c3a25fa60ac56d12ed1e46604896a8f1f1e443c74c1392fe30461ea84f0981f1a0c3a04c0d8e3e261a605c8c515ee1322604c62912fd301e204896a964b12e45924c0580f21b943e088631129300e0f581f10aaa154c085810f082e104c5414c01869a1d9a419c8b710652ffe1cb844707a12ff6259856e97f71d643ab858316d12fe62eb8a3097ef02dc0784bf588a211343034bf3956e10ba5f8c45307952fbe22983d097bb2f745f789990c66278a5f7c63f0c6226825f6ca0517d7186c5034be997d2269c4cc862513452fa65f4863f0c5a28ba5f4c9e90c4e27925f3c62d12fd2f9602c805b013a1b0c38f4bdd97ba28925f1c8f30c5a241a5f0c04502052f7e508853d14012f764f48639134d2f6e5ec89e50c72268a5ecc61f0c4226625ebc59514352f5625c85750ada144405a857f02510ff628583fd0a212a462bf8a9097a71ca42734bd1868e0e025e7c3bb0c152f363d08bcb90d217325e4c3e10a192f1e33c8606978b16442e64bc392121a0c4804bc195ea22aa5dfc22d00d12ef61a98762977706941664bb98e822ede57588ba976b1ba455f4bb38b36) (ReplayFast.packedGroup 6 0x32c2654c07d00b2238c4918d1090e725cc67b887312c52bf6410880690e734646548987160615e44b7852b132621cc363835305b22bf268dc5e90c0d33de58189730972134467b85110a1632a44c3897f1a322c0c2bc8731097201f403f854907be2b9c439872f0df617a463d4cf7960615e44b98d191952261c25c88e3124603b463b8d1b19fa1d441448cf69a3725cc3988b030af212e426885090a9203b404e809712fe1874204897b0776345a68ccca9130e31f4658c05700b632c42c64d1791c6248c00f8ae7155d345600d80b518a532c64bf861d0c5225ec4b5853b1961344e33683209a230624542820c8a47134429187789a1f01ec02b8d0d817604a2573c8e312462b9a685c07b00ae0a4414a81289a1312e428880ed05220a4c5ea842d003d341e144872e9a0b238c4918c310e5d340e03d892301e22fdc05a831a99ef1cbc15983a102fe007a581cb0319ed340604e8097124601fc206840f07720faa67fc09d01361b1c36b871b0d3a260a62ac33906e92c0e5818c550e6d33f604e809b0e3e01f403f869d0df621ca67dc2d3070133e628e88e498ab33e43c2898718aa311c4bd4cf980ae016c2c54cf79316306462ac05700b631542c54ce999d2262a658c629196133c61458b88991f323c3b14ce995c61e42658cae312d5315662a8ce919e232c267ac2c50e5d2b8e04e809715c533c662589871606027404b805700b625fc2c38cf5081e33c267ac3c719e318944b54c6b872e181a62acb0309a201f403f8cf119ea262c62a86f90efe1d5c635877898ab01f403f8c5499db01f403f8cec99eb33d44bf4bc19782131a67accf1182533ce147872e99e3015c02d86ad19e217a44bf8c4b131633cc2c34c4b8d5a027404d8c4a99e718a430383c712d533c6356809d013601f403f86fb0f021c7a677c4b10a1133b62f486f699d70d343b14ce990e6261a671c6d107aa2eb43b04caf81c20b5c636835319060aea62ac6a30ded130e00c801d0985304e311898695530aec55482b88f7b1ef403c4b0392ee015c02d85870b16144c62a898b0a8214f44b58973095216445818c130a2625fc1ea84f110ae21bc4698873195e264a609c5910952261c24685cb10d622bc4298c12960715044b5877f1606261c66cc54112d618944bf4b03813a026c4bf861f1605335e3568c4e98ab136c28987910a7625cc254859118aa22bc66b4c7d8f02027404d8c7c99af21ac2e64c55813a025c4298c5499ab01ec49182c517ed2f36437886c8abb016c02b855d0b152dc633e87408abb016c02b858d096615745b7c28b0e5d22f65b888bc8f431ccc4c5455d80ae016c2c6852306d6258c3b7834509a2027404b855d157e262c16c87a10e66144c299896b081e25fc1e38c7a8f43263c395805700b61634259892311c622ac3d088bd16de260c3a087450d060c8c4bd8bcd0bda17ac18f8127003d2dbe45587a1117a1cac259898f09a2248c4718a85024e15d43368c79063d1576395805700b61634259898f09a2248c47189870aba2a142f4812712f615d4346866d063e0c8c3a588bd0f420b5c5b7455d8966134403f805b0aba2ace00d812718a5157649188e312fe186c559897a8a47134403f807d00b6015c291855d0efe1e0c3be858b0b1a1bdc25984d119a6248c47186690cbe1cbc3d38a8c8abb148c268805b00ae15743c0858b0b1a12cc66a86e90ef933565e68cd385160c625e6c07d00b208340c481870e5d2b0e561865291930abc159819f05e11f3e590874a8f4f1cb42168a87062e15d2291c28b0a45157666e898a8a471d44268807f00b6015c2c6858b0966148c3c1877d0e5e157400d81270aea0c8433584308abb01fc03e892311c62a1437b45238a46258c02b805b0ea216342c584b3131e0c8c268807b1246262c16c855d0182137406880f10a6e1ccc45987a70f9e03f4070850b12e5157616c84b30ab91eae33c87188abb25fc3a288bd0f4222ac39985130a6618742738cd312d5148e02b805b0ea216342c584b3131e0c8c268877d0e5e148c4c58745117a1e84455855d05a633222aec97f0136025c03e8923059206140df861d03c6067c4bd452380fe01f449188e30f062ca437b8669150a02d419044d180f6248c2c7855d119225cc66b852313161eac4b182eb051213443b88b290a421734079886901a21e8415788bd19c513463d589630512148c4c582eb19ae157466c88c900fe01f403d805900ae2db426e84d10b860abc158856106861cbc1b5877702fe0c84334820c969b14842e647ab99b2335c46489730b1e01fc03d87ab0ee2170c2b08521131e173443487a1117a33523fecbcd11791eae46489730a46262c66c898f0b1e01fc03d8b4d0e7231cc16985c30e4a03842b085cd10ce21a43d587a10ffa22f415d8b270e8a0d144b38323167d339e2548c6c99cb127c3974b4d8a462d344c54ce3864633643a2898e8a47148c66ecca9130d148e66b858f0a461e0c65d898a8a47336466b855d0a46258c66e898b0e6e1ce42a082ed12d62f9e5f3895e99bb263c04e809b19ba1ba44bf871f17ca19e465cc741117a1e844558cb919c318a44b54cb9813a025c1e3840f0a26322a291c55d119225cc66b8cd90b1e027404d8ce113161c74374898f05b2027404d80970e3e2f9433c8741117a1e8445587330a26148c65c4ce192fe))) (q (ReplayFast.packedGroup 6 0xf3601783cc834700b40d14c9b888e326a5ffc02f17fd364e10f82769b2317a435286089677165459d4adb885615b244ec8bf113a2b6a6c7c42b0cdd363638b84750e3d362e30e89f69b1310ac241489996fa1742445c89911151f3e3e787329b0f2d4c3994d858cca15ca6c1c5a513e5221e45f88869b0327d430d89f69aff277431489f69afb0f143074d7b8d4a19bc22386069af329744fe4d7782c20c6a6bac69f0d4201a26b9c20106311ee63dc80789ae308941064245848e091415c4d6f86ca35b62d087649ad7169425484f09ad3097c0f14d67963e21426b2c5d713e91e4e3c9800a96f32de418c4827914e209a11cc23b04720ae26b1c2070631209641f88b91049060e0c181810631358639585e90bda357e10683189abb2b746364d5b8dae1d8253fc48f14fe01e26acc2090631355e1ef850c9aab0eec3034d53834a07826a8c58f0a11353e1ef85089a9b16d43be4d4b89721cba6a4cb650201351e32981e50641351619187429a87186c4fd4d418c3627d269fc429074d34f625489f29a770f143034b4786420c6409e8a8a8d7b1ac45a346bb8d76019c35e4c2d817a30b2415c8b7105534e613e835d05fd34de03280630d7d34d625985790eb22ff45aac56d046204f455b806886f3058c0b38ace86ef0de40438376909f0b5c636838116aa213a699c0e10a4a13d2698c255041934be2c1858100d134b62ca8cba83af075c2074d2b8b32174422f84f09a53059c1bd4d278a2a3192692c2b1055a050c06a4d218652274a564cac91a3f00bc3054d1788a21262385c70b128e1e0c62c8927162218b44994d0b85aa2c1613e8807868e0ae2385cd17100e1e0c5828d170f062c44403870b0de2342a688c89d0e4d1c2e4038d170f062c4404685bf0eea1c2c688878318b2201c5888d210d5a347a691c1930c1134463c18c591a213486627871f067e09d25edcbdb1a3f28844f1862d13412dee01f8b7a9a3b1bc41b687769a2f16f45564d118f062c445ed4d03805600bc2734c698a52128c634470b8e16340a685c24d0e2e1c7435984989a1312c429e84e49a0712642278754900f312c4bd878312fe201c39b4cfd86e616fc3bc4cfb92a6023266cc1630a21335630f89dc996315bc2b883a3086132ae2eb85d91459321609e8572986730cc6428c6c8f7322dc3dc4ca98c3e285264dc3970861323e50d854113c131fe015814316d1319e3938c8509e130de015802f09d130363c6877490db31ec4c5485386d60b42424c86d130e2c0c4298c370efe13443bc834512fe148c2bc896f181a31fc42488af1956206c3bf86a30eae0c8c6334c7f9606214c291857912de128428a84c709a2148c4bf8853160615e44b7886d130e30341d4861b12f61a8c68d4c6799f61ce261bc52312fe214c581857912de264c436859b130e1b44618c7610a2a2e92606c9870a2a25fc03e807f13061bdc3648a851326166c546cba50ec12a163bf877490db214c4bf8c4b12f63204429878519f9214e5428987186e148c4bf8a8d0a2615044b583d5181a264c2cd85cd10d621b4457886f10a6234c27b8b831762035c6334c0d8f061ce43168c7e951b2a144c38a8d13262ef63c18736951b2a144c38523186e2a344bf84ed1a0225ac28e898f013a026c2cd8bbd0e321b1c5d28c42977b19e434d89830dae2ee46214b8d8d8632ca546c4ed151a25ea571cc0f13052a364bf861f15192a1661b852309da2a144bf8625151b34044b54a8599b230da43bc8e3124630c2439c54115c51e963a08b8d098d199e45788488bf70a44397455d915e21da291c97f12e621cc4c586670a46201c4bd45239246238c03d84d1160625cc2ae8873131612e42fd872f0a4614445fb8d091306177c573829117aa0e5c208896719aa01f403f8c4b0c0e261c37b86790d921df4328899311160d343d248078a7e187c4b545fb92e61344439898b1606148c333853f12d625fc54288070bd617ea542c97310e6262c4bf86670a7e25ac2f485fa900f12e4288897f0a7e25ac03d892300fe016c68a80f11a2e17ee30f897a8a4725cc439898b0cce14fc491807f181a157458189730972134403e88e3124601fc3978a8512c6201c2ba8d0f06260c5c546852312fe17ec33b8a870d3a1be22fdc99312e621cc4c586670aba14fc4b589830dae31dc2fd8bbc98ef18944c3480792e621cc4c586670a7e248c03f839d07c9199e2ae8873131631d4439898b0e6e25cc2688b030972142c40380ed0aba1424542872f0af231dc3a8866705860aba3e6c8af0f992a166858c8f15cd199e03d805711c6248c03f805b0e5632a433383190251201e4c984d1160625cc439898b0aba12e4285807d00f6258c1be8353150a1d443c288070e79323e1ce8574900f261c4c9896301ae0b4c64d82bb100e208446a8c8e9937258c13e8d0312cd2a164398c9a8abb1574439898b12e6015c02d853d0b19199e542872e8abb2c0c26889730972142c658807d00f6248c03f805b01e22fdc05a8d1113261cbc68a85750cce1df43ba855d06e9344625c850b016a258c03f805b1a3a0d141ae8d1112cd347625c850b016a035c4c789630eba01f403d807f00b60df416b8d1112ce0ca413e8d1987022d5c15d4d1195660c843978cf78cda15d2658c97310e6262c02b805b198a1632542ca850742314a439c97310e6) (q (ReplayFast.packedGroup 6 0x2bc6d54c85846212cc2bc8c3709ca13a42a08455079a01a41cb8c849c8b18ac4fb4e43942a186c50c4e41894a129c3c74e3f891a14d42e54e3d8b1e035c5674e3b895e1e5a71cc97d128a2a2271bc62b144138d632089e29c67286c3158a149c631794717c4ad10ad38b64d6862b146938ae4d58a451c5318ac5194e278c5a27aa712c6ad0e29388e5fa84989c4309ac46c4bf38d462fcc69787549c3f12bc256810d14e92fce35c85e90eae08b4111860d0ce219d41e0847b17e538765e685ca9c371b445bf8c9c9c332e946d84e178bd21a8c3aa87570c0e114c70ac1470b0d384e66f8cf89c23145428e89dc9c1f2b743b04e0d8f5223525d3c521174d382e1ae82ba9c13177c36b8857119a1d82703cc6d137d381628f87329c0712d41e083a69c03288c2ef8a209bff288c36b8a209bfb1cac1654dfb8dae28c26fcc9ad0c4228d25d3c34d174d37de5e685cc9beb035c1654df3821e2a0a6f8c0950ba137be5028591142525de4bb80170026005442e4ded8c6e268a6f5c26b119537a61db800b1051300e40788851806194a3ebc7970fad379e6d38857119937961da84c69bc726a45138621146137864f9859113e1377e25484f29bb7376c6eec5950b36280a6edca110b22287a6ecc27d0571375e0fd86729bab16f42df80169ba711cc23e840c9ba30d1c194837e9b9f08245a3448b891612245444dcd8c3a281a6e5c4010e31372607084f694bf0b7c52f4dc7937a1a0c4dc4dc58d7a01a46e1c3c90c19370612a8259031536fe1048d750ce136f66ba866e9b7719dc46e820a9b7311f423c83a69b6f010401e850c9b6b059407b4db388fa0faa6d4cda91b630d343b24daf947a1a0c5154dad8d9219426d5c161025136a65d889ae9497292c51b86831449347e0168d1e92b700442f4892712b5369e1ae87649b4b27444dd827d06ba0bf26d1c0870df1368624086f91b3f021c2e44d9d805a00ac1584d9b8be21716146872e8b83171404485c09b33021404085c89b2f12d42f7872e9b2b05940794d178a6e14d44f54d118772101a49bc537126d2f46146872f02fe0ab254cc2e105ae2652525c67d0d1a288a4adc4b30bd20f0421684e90cde23742b986a51495255e07089b6830f00740c3842f0ced254e2f785f1003d253e4a5858b09c5252e273814509c5251e14784b70e5d249e2688577124d250e07682ca927f087c338493b8a3e22da497c397077a24ba49bc521141924ce016802b056924be33788dd0d8924ae16982eb17a226fa493c55f0af62374034492385620abc11681a292430d1c16a837e922f17a425983c111ff10b41d348dd8cde089433b48d985c20e1a465c27d068e0b540d582b916ae0dfa3a4c5150e9122e628b8a98803f243c00f48b791f622e2457c8f7116d229e47588ae914b245c45348a392262292450c91b1145227e48588a0913723cc44f4893920e226a437c9031125218e473886e90c323bc431485d91fe2182046c8e30119216e471885c902b238442d403b805200ea018c8db006100860108814917f092468b404980520122025c0290095011e0488033008d023646e808c802f005c0464015802a0232009c0130119007e4a7801e917324ec00f48b7926e007a457c92b003d229e4ab801e914b254c00f48a392b6007a450c94b003d227e499801e9137251c00f48939286007a437c927003d218e497801e90c324fc00f485d9246007a42dc921003d020e041801e8103020400f40418082007a01fc03f003d00ee01d801e806300c400f481591b2007a042c085003d00f601e801e80ab205402a400b902a002a03cc86300f11e6e431879a8f6b224c3da479d91261e723ccc8930f3120e644988388f2f229c3cb47c7914e1f1a3e2c8a70f891eb645387ac906b22e441a47ed91721fb23e0c8b70f811f7e45787de90af22fc6884821917e2172405c8bf10151f7646587dc8f7f232c3df47b791961eda407c8cb10b505de410817682af20840ab4139904204e23fdc821101d1f4641087d08ff321bc43047e390de215a393c8a50e4d1f8645187268fbf227c39347dd91361c9a3edc8a10e4d0a1e3fd82868f831fe414341778fc605da3dfc7e102ed055e3ef81568f6f1f740ab41398fb604e203cc7c100f11ed63df807880ab1edc02a47b38f6601523cec7b500a9002e3ce800a8f371e6c00547998f32002a3cbc7970015364e3118987121e18ac4d3819f0c5227a41e3860b0e5217ac4a785ed003e0344274872b0566051c307823108ae01a2563c5f1158d29de01b8a76985b02ec6164d1589823452559c4c1156535ee2f48d7a9a0315046804be581362f925adc5df16b52cd61458b3484db024c13640cb804a032a073c03501cd06d601b81b4836700dc0d943db80720f6a1dbc027076d208e0138822891f025424740478046011a68bc09b1b252fde04e8d16973301045cc4bf1805e2fc25f7c02f17dd127601e8bf687d701041f543e780820f9a1f4c04107d10f9602083e4879f00bc1e7449b813a127224cc09d093109e604e849a81ab00ac06a4275813609d20b5c09b04f1026604c816a809300ec024416d813205b2025c03b00952b060208ac081e300f407840f3807a03ca07bc03d01ed03d601e80f4838700fc0e143cb805e0f2a13bc09b04ed070601f81c0838b00fc0e241bf807e06fa1e8c02f07a1) (ReplayFast.packedGroup 6 0x1284471827b051232bc47543078c36007a14dc28b001a003c0088f4b114a1dfc47d8c37060e238c13d872d00ba0184449829b0b7621742c384a91a06150428988f31822216457e865d11d6346407082d305de0af40d588628cbb1ce4008800f001a0bb47a2429b91f60044006800f112630dc7a588a5060e36cc3bf829b0eee1204471827b005e00a4030808d0b861bc437a857904f2242c47b85df0942145463383d50812226a14dc8fb186e003400780111e962294183877f11c609ec02f834502ce197404685c306e215e4475829b11ee3cdc28a82d31e7d19760b3808b05120dd2183c307150a238c13d872d00ba00440078061001a224c32e885d0b0e12a468185410a2623cc1ea8c11175621ac67c890f0dd2242c2ef8c66860f1dfc3bc8a8504b61cac02f802f00c200b41b78307011a1d5c37786f30c161afa471c72d0022003c006858f0b36164448d885d0efe2a143bc825b0cba0dbc1898e3f01191976542877f0ef2096c39688e300be0174030865d06e602345268e3f88f615d232ec77f0ef22a1412d8e3f0e5a0dd414d808902be1d5c37b865d0ae93d3e318801e9c7f1e0c71f4f4b986e0174030873f0e5a163468185410022003400788f31e96240c30f88929e9b336c4344e3f8e5a00440308abf176a1de437886ef086202340af8574986f0a24006800f002230dc45288fb1c7e23aa7a0c3b5075e2a0a71fc011001e00340708f41118e38fa7a5c72b1a3d3d26008800f001a38fe5938e3e9e871f7445d4c379e86246c47d872d186e23dc28a828911d612842cd827b195d3d1e23c85729e870a2447d872d186e23dc28a84a111d63d0c0708c6d1e8221627a2cbe310c50a6e14d8d189e871dfc3ac872d0022003c006858f0b222a143bc885d060e096c2b7815f06e93d0616b827b0022003c0068afd05760d1c71fc28b10c134663bf88ef11d609ec008800f001a24cc39d83230a260d1c16b8d190b1e3cfc71f88b69e7f238c008800f001a038415d88050fc631b472a84a9115e321442e4e3f8b1e0044007800d0a7e1c2c479801f1c7e3cf676a83809a3323ac49988ef068e0c8c3bf873b04f61cb4008800f001a2a143bc825b06ea02240b18d19116e14fc79dc3e50a21346616b80e11a313ce62cd8da89e6f24cc3ac884915213cd634a832f0e953cce35386a500d13cc603280630d853cbe19182b29e5b0e7c23883ea9e570f5c1ec8a749e530cfc1a0806895a31d5c3aa833f06822b425dfc7570eaa18240a38bbe9e4f18b44f74f258c4e26b2791c62d13593c8634d87149e3f0e541f54f1d90ae1ffa78dc62113593c6630d8a429e2f0c6c11183209e2b186c51a4f13865237aa11fc23f02e607ca788cb3f063e094c6b84f0f86620e1a786c36b06313c2e0cf86a70d4a0ab4158814300d13c261b980f29e0f0bac1644f0582ba03c20aac15514e5090e15d824305792cb627284e7028e2cb26ddc72b1b753c0e1e18ecc9e03005400b803c8b5316a43704eff805600bc2754efd8bae241a77dc5a90ec108562d28a0483eb128c2aa417182e208540fa4ef9975613d277bc1010fa2216277ac8bb101e154a3fdc7fb118d3bce57b87e09de309941bf4eef8c7e2792591c6b716453bb601c803509e93bae02a88429dd312c473d4ee7869a3a3c3b24ee585c23a42195c32b065a1ebc771c68f0e810cb619687449d4b0a4c752432b86561a443a14ee185c20e1276fc1ab1bb13b761cb844707993b6e1a683809db3189451a4ed78bda065c3044bd38a820f1c5e9860a8f5b1eb43d94ed58f5221c2769c7a911b13b4625184c69d9f17943cb4ecd896214ec2714ecb896615e42724ec9963e1ffa763c4b10966376a762c3c709cd3b0e66085ca891702542454e39920a38e2760c4a109e13afe514861b14653af6337874d0ad93aee40788669d73150473d4ea79d4e15b275bc3c71d6b1a6c3034eb389820a543974eb1947217645134eaf85263ab62f8872e9d5720842ad4ea982c202fa753c1610ae53a960de82c89d4718ac5174ea19016206274fc62b135538a671489aa9d3b185415c4e9b8d461d6a74cc39d08ee0f9274bc62313453a5631189f69d2707943384e0b84fa382a748c34d17ad3a3e4668e8d963e2c9a745c44509313a261a68e87964e3a1646387a917af0ca41c0491d97ae1d920a6c41b1076015448e800a814f053405381129d0701140804e818c5a28d273fc01510c537ee00a88a28f4737ec51c4023804a008c3d180fe9cfb0f1c3074e7b878e138a73cc3c109c52ce63e987ae8b5b16b459c4bad8b5a2eb43704e638b3e398a73bc7590eae1ae454845db8bba176c3c94e758b363952739c4a5094e1e4a738c3a90c1539be3dc87bd0f2e0eb43d74e6d8302082a735c7ff119a0aec3b28b0d81ae2c32734c6a30bd21822733c4a1142139961a389c487230e4442b43ad894a0eb42634e6388c6172a730c51518ad397e3198a2e9cbb2c445ee4e5b8a7e103a72cc4a50bca1f7a72bc5f103fe19c272ac4a109e5394e25087de9ca3005c009803e9c9f194c21e86589c9b17a4353860c9c971b5c5194e459c8a266a5aac7590eaa2d542b74e498c6627ea69aca7d0ead32162bc87590eaa08c42598c371a6a321435186b700d204f40a1857309d2391e23c8c9a990b15e43ac8755046212cc61b8d35190a050c0348ab70ae6)))) (q (q (ReplayFast.packedGroup 6 0xb947c44fab9b0e206a7d4c72d0ade2ad47d3c13d02513bf61a98efc9f4b177c3ef4fa3801a15e442e885b1a5e1cb4040803d0082021414582891f460cfc45388a10b8e2fec2ca85110f0a36a445b88a3119e147c16c8d869f4700346278c4d067e34ba7c5c00d1f153e86110820a9f3f226c31d88a29f3b1ad43ab4f9b827e04aa0aac46102a9242e34e801f0d46242c4374f97855e0acc17781a2995f12846574f8b8a2624ec3968db69ed7166c2e54f5f81c203f279fc01105953cbe07782ca9b3b05740794d0387aa2f8e254859109e12eee07782d096a306fc12c8f8a91df12a4477491b8dae1d8a489c48504be1c6247dc485081123de06b8bba91e7187445148ef8b4a13ca475c0d7068a0b2a470c3571511236e2d2876486cb1e043bc429b8952164427941a9894213d202fc56d005f1204337402d8de616e43be402b8da2224a014c0f305a1004612b81be801b00344898029053600ac01682eb0561003e0d282d0801b0044007800d06ca00a414d802b005a0ba415840298022003c006802f1146017c01485131b3a1ccc45a87a903520e023cac281094e215a0d4c29b005600b479741538ba61184247408d87562a0a02fc29b005600b47978011001e003401788a311d600a4289834710c2340c4528b1d14cd00be01485131b3a23ac14d802b0022003c006802d05620acc17787350646218c02f801f04d600bc1a2835312361de41c3858f1bee2072017c011001e003414d802b005a0ac41778863005200bc5f188b680bf0044006800f053600ac01682b100521cd41598d9d11d6017c48d808d114a0ce40a98f3f11f5054e14d802b005a0acc006800f00220234452833911de23ac13e835305620bbc43183230052144c6ce88e111b63dac29f88f711e6011476d881b1032205c3e6880110162bac08081031bb2054c17f8b430eca036406481a90f2902364758353053600ac01682b3064636745ac405f80520a6c015802d05621cd4475805f0022003c0068b51068a0d1c43087771a3a1de404686e9041a05841904b5180220034007829b005600b415983231b3a00bc45b870b16b22292017c011001a003c44988eb053600ac01682b105de218c0d58d9d01c22d4415f4029801a003c00888eb005209f44308d03114a367414d802b005a00bc48d835305660c8c5ac402f801a003c00888eb005209f44308d03005e2292681c29b005600b4487c339056500be008800f001a1cfc487802f115d243e0068011001e367414d802b005a3d7c46088c5118e2d4c5e687a91a06244c15882b305de0c8c43188d90a5a09ac1c085cd121e0d147cb4f5f853600ac0168f5e9f330ebc263402991d60a6c0158011001e00340168029068e21841598323067222943a2800d0022003c4758029068e218414d802b005a0acc19c802f11ee0c8c158835312360d146ce88c1118a231c5a98bcd0f52340c48982ef10c62364296826b0b9a243c7cbc58f0f061de2014cd9d00513cde28d8c6c9b3b0a6c1698d9c80530a6c015802d00522d46400881b16a20aca681c011001e003439985271a0500a64758011001e003415d802910362d4c79b88a311d60044007800d01c2340e6468d03116d3cde4758f37057100a647582b9053600ac01682b3064600a27cac4a309913cde14d802b0022003c006802d05620bbc79b4f9386da0c62014c02906fd3e46374878c9f1f007c7abcf5711253e3610383209a07340c4574f8b84a219c2473c25b06f90726103836d064100a612f81a5005200b40e481dd11cd3e263998b4f969e0e027c3c6cb0ec53e161d787969f07224c7c0c623003d3dfe5908a669dff320c636406181e2144202ec255064100be02e802f005601842738eff0966162a7beca8110cd0d961b28862920f1b743dc43658c56241a0a9c3650576054c3b24f7b814604427bcc25104193dde1b280dd05753dd6311889298df1ccc63784f49ee715e47b8c4b309d13dbe2ca87650aaa0d14082831a90271e744094f6d8a321cca7b5c53d1a0712c46814f3f91de0d7413e859b1e7d3da61c684189ecf2c846444f6598f20c6a79fc5211e7d3d8e60888929ec316742e640e581ca13ca7afcc7905653d7631488929eb7189c4314f598fba22a27abc62311453d561a2858f0ef90d861b08d6c9ea7146462b4f51887e31927a5c3811e9304dc62b4f458b2233e279bcf3710c53bf6453834d052221821b1c363048a1d8a481c2070ce10a6e008800f001a0a6c451872b1205347e1a982b89207347c77e89029e6f06ac4834efd8c3a241a499c16702c20c72046c6f10dde023214dc28b053624cc77e8f3700be01743c283429e6f0a6c39c4efd85360044007800d003e3cdc77e88e69e6f0a24475829b12660a2c47783231e890a6e14d8011001e003417788631e6e2f8e29f8be29e8b09ac46589069e6f0a6c3958d1f12061cdc14488eb051623bc1a38011001e0034177886305a609ec3968f370f0a1e0c452891b1cd62c7c7a44f378022003c0068633003d3bf602f8029005a077c0f1824b04ed38fe485801e9a3309ac4904c3791262936312801e9217186c44948e38a3632ba32ec4a11822337c64e429b91f60a6c48d800d001e00447a588a511c630dc13d872d0e5619742bc8d030a82217447984a91a3e240c48588511dfa215a485c5131822241a32ec8f70a2a) (q (ReplayFast.packedGroup 6 0x1ca4272896f0a562bfc27f8c1b0e5214241d0850b09ca25bc02c898b0a5601f403d807f15ea2c7c571885b016a15bc4bb84a30f221d0426385f712f52b8e2f685f115c625ea60dcc5b00b2262c04d8097183601ec03e807f0e5213fc02d8c5b0bd217ac218856d12ee17b442d85130f2225bc6248059131625fc1e38ce0985f180c1594c1b85a6260e1738c1a8f23128c02c898b12fe1cac3998b011156030458f874506460acc0cf8c9089ff01644c5879100b2262c66e8c2f1306027404d807d00fe31144bd84ff1965316e4bd8c4580b2305a617c059131617a460c498380b2262c4c1897f185e25ac63d84ff813a025c2f585ff0812103c27f8db2985f0164314898a982b3bac2474b8d907e123a4c1c059131625fc609809d01361c643b6871e80b31ca404e809700fe212402c8513171a25ec2f485eb130630544b58eb90a7e25bc4b983eb094210241d485ff188a261c62d8cc7185e1e944c74c5b98b62e344bd897f0bd2260c60a896b013a025c2f5807f00b214fc1f584090bfe31144c386c919da180c1d4897310921ca475c896f0942144c04d87a5131e2a143aa875b13261cd4191876103c623544af87a91c411e9633e87a498b7016460a896b0a7e25cc02d807f171a25ec2f485eb08622124394807d00f6163c2c88fda982b25fc63b8b8d12f617a462286791896263c2f5807f07da0f9402c85130e52316c4b98741118222ec46287cd15d62f3460a89930f061ce416985cd0b1e3164288895f01ae3a0a60ac05b00fe2e344bd85e90bd610c44c1897f10921b5c60a876098b72e344bd84ed0bd231142ff83ed0bda17ac42d805910921ca42a18c4981a213a2622c09d013601f403f87190e3e1e0c37d4b8d80b231142fa8059013a025c02d8fdf12fe187c4b5853f171930ee39a81e0971b31241d0840880b335444bd8c5b0e52212461d896f09c61cdc04e809b00fa01fc3c1805912f617a42ff8cb280b3016c3948849187625bc271839b0bea1cdc3c1878509ca027404d807d00b201fc068885b0be22e327f1c5c70a1530ee04e809700b613146a8897b1fbe103c61d4fe1974a2ec27efc39b07a130563948c149fb715b44bb4d518bd2260c4bf85eb0e6e1ca404e809b012e01f403f8fdb130e1e143c1898f13261bec38c86d70cf217fc207874107ca22ec5758c430ec235444b94fdd824e15ca7edc73d12fe17b404e809b012e01f4312896b081e180c313895f05da07140ee4fd987360f32640c97f189632044bd4fd787361d4a3ccc8570ffe2a72143c799050d3f5604e809700fe18a44b58fd3881a3c7c2074fd1865226ba7e7c2ed0e71334e19c8cd29f9b23543d4837e9e7f3cfc1664fcb80360352490c34704fa2484750cea105f93f2610486749eeb0ac415681431ee93f1e14582ad1f8b0cd419b80689f870a342f682b1055a1824305814308aa3dd611880689ca325fc2f486090c161a6c7288a2f051a0a3c31d8f75077627927e0c2970532229a7dfc2ef00913ef62a1804908113eee0fa8fb98ff2234a7dac4b11f693ede2f6860c9f6b14f42714fb3898212fc4534fad88ae051c0344e3b895a38ea2edc8210aa607d43b28469029e028c09982470f6a1ef453987d90f2e176c088828310ad3ea619d87569f471d643aa833d15953e3e53e83410eb13e2e4b180150026005c4534f838bd617b44534f638f2a09fc3cb469780aa224434b4f5781a2034c0954f4789663d1c5fe4ba19742315a41cc41b10721f62799c0b91b293cb639682c9059a3ca60b180f29dbf103c796840a95a3281c76f89ca801b00345684f0b801a3ca2780c00d1e012c8e0068b229cef00347994d35801a34d2728c00d1e152efe0068bbe965b00345964b55801a2d526e7c00d1ced37160068e509b7f00346e24bf3801a2fca6dec00d1b7d36de0068dce810700340414d99801a36626bac00d1b79249e006892681030034040403d801a00f2042c00d010900fe006803e9a5f00346db4041801a0102692c00d1a5d1af600686bc968f00345a34c37801a35d25fdc00d1a492da60068bfa959700345b44a91801a2a42547c00d159501a60068068951700345454a7d801a29f2479c00d151d1d9e0a3813f063900ae61b886f0056224c3b3854111e51d9e61b889310de187c44d475388aa0f32015c00d186e1d4c015872d008200ec42d84e308aa0f347b18b6914fa1d9c7ab4f63801a00ac396875309c6115461b83cd09ca010401d81431eaf1d64206800d005602143888278986f1d4c3968f5711463ae444d802b0d5a30da7abc02b0d5a3e0a7a7c5a50ec11d9e118872d0d7e0f0c15084e88ea70034015885b0e9a1d4c5fd801f1eae00ac3a687671dfb2b7c44d4767801a00ac42d8d2f0d7221bc3a6875317f63d3a015cf8b003e3d5c3b3802b116d1d9e006872d1f4500ae006802b0b0202147c58279008200ec3b3889b0a8210323b3c02b0af221742c884a91f16007c28e8cf910d62eac7b1402b801a3e2c00f872d007a01043aa875b1f5221747c7877f11423eb40158efd0a2216543b388b7119e12a45d58fb3113614747b14fb38e5a150415084e49f1f3e2c7c74fb1888e10ba7d7c22904ed3ea600680810eb63ea43aa8f8b003e3eb43bf8f569f5b00343968081010a1e2c2e48fa38a7a36da7c5cfa30eaa1d6c6268785064622844518f8b1dfa) (ReplayFast.packedGroup 6 0x324204bc8df1825023e1ae8dd880ff03b479f407d864601ee06082ae80af400402b88cf16a61e844bf900111d6258c7f8895f00ae233c400866715c625ec02c862700f6261c1d488df0c0d01ee571897b17ce25ac439896f0c4e06ac4c388df01361e0c4c984c70e4a347a02bc07b12e62f9c4b58059013a025c02b840f081213ec1ef8d0480af015c4c5900117ce25ac571897b07520f1c1dd896f10ee1ccc4558af520020164397849f098d01ee02b898b200201f44b7873311562bd403d8ae312f60164801407d80ae262c571897b17ce25ac02c83c7200501ee1d48d2680af216c03f897315c625ec5f3896b10e625bc424900100b201ec4c780571ffe19e457a860910d20664604407b95c625ec5f3896b10e625bc250884912c6400403e807b1896261c04789930efe1d64191833918aa259c3bc83470b1e213a047c0e10b361eec73a407f95c625ec5f3896b10b6258c02c809d012e01f403d807f0a7e1cdc20783bb10ee023c6a5877f12ee3a0c4c9408f95c625ec5f3896b013a025c29f840f077621dc02c898f00ae19e43048199011d40065f3896b15c625ec29b898b10e614b44b7485b90b6144c29b8b171315216e144900115c625ec5f3896b078e01643978947096a216c0cc860aa00323ac4c5896f15c625ec02c90010e6622ac57a84c70752400e3058607033e237c4af863d130d400602c849f1a0d23ae1448ae312f62f9c4b5884910e63fc4175896f0e72257c6538973188a302443588710cce2eac3d48fff131e312c3bf8987132609ac73a88eb1dc13ffe571897b00b2015c33c8aa51a4d311600c819917f5302662285cc97cf30244c58ff117cd3ff606084ce9ff70a5c397409b813a026c38f4ff989621cba7eac5950b953d363448a88988b01f403d807f0b1e16444bb8fd518890e8e1d1842e9b0f166c6304c8185220dac1644ae789ee260e56e8b8291bf2b8c4bd86790d5a237a48fc28917f613fc00c8f3e91bf015c4c741558a56361a02bcc8112de260c3a088c116a6015c644898a80af1d0446387a9118a2f34460866713062b9c640896f15c625ec02c807d00f601fc02b819902aa25cc28a872f1faa2f144bb415580b2023e7a6872e80af3fc44af896f00b2247c04788df00ae0c8c397849f0a5a236426484c70ba617341c0826304ce032421f87b102a9015e02c805705660354059872e93070b4c571897b0136025c7fc898313153fe67f882e112bd3fde46087409feb130c3974ff38a56306a65cc3291a31320665c898b19023fc6571897b0136025c61046e18b3e1b8265ccae312f632e44bf4c21833e3082640c95f12fe2b8c4bd862b0c5a262c439896a988f05ec0d1481390260cca620c2090ce12ba625c8ae8982f06e41644be5868e3102573c28b0512259c4b188bd86520b5c1a388bd0e852b8e623898717ca25fc5718ae71902264a5f2cc47130e2b9c4c98c170f062b9c4c985f5013a026c38e86e917c93fbe1cf83ea9fdb00640bc8bfa9e9b12f425d885a9a1f0d1415f4cff86462e1261ec4eb09ca12d41e64c31999a1d8a573cd0f15ce30f44b94ae78b36343c6188c1715ce1b1c04e809b12fe1b4467f8987131e1c6433c8d019e9a1732670c59b094233842784ae795ce13b428e851512d634044b74ae7909201644b9852d0a6a25bc4b584b11f6a0ee4573421b843608741c34feb8882174a7f4c21904d930c660b8d0f187a25cc2cd897f0c3e25ac6808c3112dd30f660b82eb187a1cf27f3c2891e0d3f9625c85fa9ceb145473a4fdf919e2eac72a4cff8da2261c3c28cfe9fb7098c3dc4d0f9a1e257c310897e9fab130425f885a9dd72ee4741c5951761343e6878c169aa31a743aa4d0f8136025c03e82ef03c607840c881c48e0f174438383848f770d4c42c8bab0f5221ac46787ba99db2eac4678bb295cf2b9c3974ce989521694608492f878224ba670ccdb10a13376198874499970ec42634c5b8822316a663caf5110e131c3288467104532d606b8b28996706041904c7d95a60df263dc4bf0e5d16be06f85af09e516b65c58aeb0b592a862608aa098ef06641594c7186aa1b8c3b14c5b8cf219ba624c8cf119a199c58f84c7178f1d041d48bc6988b01642b7872f0516343a60dca710e6530661948742980f03541594b03885a15b257fc26b070d21b61cc872e8a471be4338405992fe016443644ff856202b45fd44d187420f9202dc3a107d501664bf85e900b6263c02c898b013a026c03e807f0c46261c63e8cb480b701644c5809d012e01fc27f852309da14dc4bf8aff12de316c2f583eb00b623043338c65075218a4603405b98b617b42f5885b09fe1344581805b00fe17a45598b2712cd21b602c886c95ff01644c5897f19c213fc29184ed00fe25fc57f897b0bd60fac04e8097078e102257fc05915c718744c54791824e0c7a27fcc1b00b2262c27f896f1832016467444ff8f22306c27f805913161ca457185eb0bda25fc42d80ad0a163f52571cc1b098a01644c5805b15c51e4660d805913161cac394805b09ca1e4416982e712be0ac40cf8ae392f63f7c638479189fe306c39484e512de01644c5852b00fa01ec03f805b15c625cc2508f6d11562bd42638aff188a17a43c884311fb5311660d83a900b2332c4c54aff8752027404b85eb074225ec20383b312d52b8e02c898b1836))) (q (q (ReplayFast.packedGroup 6 0x9d2881c42d0415440619182aea1ff005c0098015116d039e05080e6a1fb18f44d150fb833e268a780c6f10dde3c0287cc1e103be089c13b50f78de61df287ac28905d23672879c3c909c543c65fd80d500c6068a877c14709d137566ea84bb0a2143b61b5877ca1d71bb4138871896ff2dfc2e750e9851e0a3445049078dbe241a873cd1d0eee1bbc80150e3a1c615ba872c4b317fa438e2b6811f084a01a2554c8010fbe178455450e1897e130444950df85da012286ec53d19dd35ce19d8d72a1b715045a550d985d20a247ba50d79e5a06e401f50d596d2431c86850d38a822ef2868c7570eaa160478550cf9d260bf2866c26b1dc1432e0c882aca1931d643aa90c78d663c2a862c68d0e812b464da8ad11339430e0cc860ca183188c5054205840a005285fc72d032a0cfc15950bd941642ee3118a06a15742ec19f8341215542ee39682b3216a135c591875aa1730c7c0af812aa16f246c50350b58e5a034c15950b38dee1df2858c33d067601a2857c7590eaa0cf459150ad88262a22855c72900d2370e5918dc29b4702246d150a986763492853c7811f45429617882ac9587176461a86831585428e2588a07096212dc25a88b70e5218a4315861d13be26745028b5f83262d7a602c763168630120d3c2d504fe069c68f50a1901634e284fc12b00d2057c19d81fd063142765768ceaa1371ddc3bc82550902004a7d6c31520a138de37586ed002537b66f68e37134137b630e8dec80af015c7d64fbf80ae3efa7bac0571ee93f1e02b8fc69f7b015c7de4fa380ae3e8a7e1c0571f85003602b800c9e17015c7854f0180ae3c02591c057164539de02b8e769a6b015c69a4bbf80ae2efa596c05716592d5602b8b549b9f015c6e74c8580ae32126dfc0571b7d2fce02b8bf29b7b015c6de4db780ae36da6bac0571ae9005602b80148027015c009401780ae005a6eac0571ba9349602b8d248d7b015c35e4b4780ae2d1a61bc057186d31fe02b8c7e96d3015c5b44acb80ae2b2a548c05715212a3e02b8a8e8093015c024404b80ae012a560c057158101a602b80689517015c5454a7d80ae29f2479c05711e53e6e18f831902be3e6a7acc4a11eb23db284cc4a5094e29da84bc0570af615dc03441078f66041c3de50958bd617b4451509380ae3c2c3ab9091845e0aca6fdc057002e37ea67dc0570b7216ec67d508f8b1e1de2846c77712de0b42845c72908aa115c274508980ae067c597860b08aa3dd2843c623146942161a98a428a0f141c6da508386a60aea840c4bd01e13f1602b8fc4a0ff051c1a1507d846208bc15a507ba072299a83cc05714fa19c283bc057067a0cec1858069152210942b84e7f80ae005c73f5075833e0ac2839c47b20e312e42ba8ae90ada41be09f9008a0db26ec4e08623137d41ae834850b096212f406a5069815a03c2833c36d063209543be4d7782ce35da832c51d1821418e2bb8572a0c30d4c3b4505f944e284c6968a2a841719d433782550415417630d89cea0b718ac4cb505980ae0054009801710c1415e3118a14a0a719bc8298672a0ab015c3748d750ce61ddc829c5f120a3094c105504f80ae15f42bf8f0b1a693e3e02b8f8f0ea941360a282aea097015c3568d3b177d412602b83c71cf6181c305894b08ae08bc0344ea98e561ca40b28ea8a08f11dc1ce842ea08b0074214820ca08703b416850418326370281fc01b01e540260ae9008a07b047c18f503b87c21422134c32f04d20dfa81cce8d11553dee2ac855302a23dea81bc6ef0ee940d60758080a067058c05f50318b3622e428a84a1119e2334469866717562c7c5e68c6518ae13c43a087451ed60ed409b83d90d2a3052817c46f1d1540b63a08bb7176140ae0558110a053079432950278a7e3a62812cceb176e3062811c857119a1daa667cccf181d408660c8bb71b61407e575880f0eca1d842a9824708d2301280ec27d202d406e224843098c7145463150198942405e7a18740a02b2754809c9cf0c362742808c16306e9403e2ba856d027e04a2806c0630b19402e4ea868d139d402605a812892f7015c3bc897b0ee9401e16b834717ad401630f861b13d1400e02b80131e0140066a189f69fe33fc47ffc967145d3fc63108fd78c36269a7b1cf6314423f265128fa18c4a278a7b1cf051e5728bc786c61f13d13c1630d863113c939b670185750ada04fc227858c9c0711bc22282789b8b2ffc2ba856d027e114c2c64d9d83760b22682c2ed064206040df4c9189421454633872707b20f5c57e8aa898970dc46254c558b7a1bcc3ba4c4b8dea1dda609ca2918132b8c5194be784b61bda5bdc61f13d92b8e30d8a409327015c00a8017002622924c7c6211355262e205840d089a0f424c3c9e50c6228ba4bfc24d03c125ee0b18ac092e718844ce496f84b213ea4b5c0ef0a1513ee02b84fa92cf18cc4d14943852a250a2c4c057027601a22c2c58500ca16224b1c7231ec5257e01c8f2a925f0e6c49741878e56061a475c5f11f91237e1488f0c90ef17ac701487384a239b22ffc5ff1fad216e0bd8fa0909f02d4782484980ae0054009801711251eee05a8d9c8f43015c5bd44fb802a371204ec9ff149239d4507409b8fa2213204bc3a90c1d01662cc84f080af01647f8895f00ae400447582d512c501664c58ae312f601644bf8097165e) (ReplayFast.packedGroup 6 0x4a7e4de8a2d1bd62692656d25300be32b294ec9db146a290c4d68f1313894a6e6858ec9164d4a664d08f1313714a5e14482eb234a1cbc0bf8922a52b0d1c4dd4e119c22277c29489f0a5272bd46325291964e2edc675528f8da233aa685c1ab1a154a368b78d4d08fe0f92945d28722b14a2614788a2a50f1d143a08d210cfa2c9c4ea528581c2382a941c9d314763b944d25281811606fa93ec34d138d48663b2927d243149fe27d9003059d49f636b9278a4f702d401e4e659cca276a585c4b9161549e61a689d0a4ef059493b5155a2aa291a93bc15d0ae1399e7338a00a49f493c3b051fd99d647f202fc42b00bd00be215802ea4eb0d34939c59b139549c614482e9055949be6368a06a4db38844cd526b95fe268a934c013023a499e0fd8068a4cb26c431489baa4c7272c4da834715a149864d88c111375497e1a389bea4bb0d1c4d9525b84fa270292cc0ad0079495e1788922a4ab40044fa52538cde095433a5251939e29e44dc524fa49a1b444df8da713a949364e88da71375492e0098849002a187443741fb8dea07ec33852498246020288ec2952239491e514861d146549163be923f0ad9490e0cd82aca48326e430d89bea47f11ec64d422384460aca91ec353135d48ee2f882050ce148e62f881ff0ce948ce08c8123246601a291bc50d0e5e03b42f8803ca46b15b49128572a467395c0405231a2ea0aca917ca0f146630444f6522d868e270a915ca0924322e0a914c2cb059200f40de9002a44f383476d522582c245d2911c52d13f948864ec8a331476270c36b8a78a43f0d344e7521d9dba0f34229856ca4370d344ec5219869a274a90bc013025148568f08745181e3482909d2130da21b2c5165213945e1b5c51b520b89664374905850ca423094c1268232a3cb0e6c1cb84bf0cea45f453683150aea059c8f2520f840219d2906c59b1411482e2d99002a4130df48edc16723b5481e48d915ea3c71cac2f891e2a273400c89c842b0ce536262dc86f31b1145be2da916ea3ab0a2c8ea5205a2fa0804901c6710cea10ac37c5201937a19f44df51ff8abe19bc24086f8a3fb310c4e551fb96ae43328fcc55f0ee619ba8ebc4bf23ad47de3978d9b051e02028ebc01b085a475a8fac625141547ce0418374a3e30a341478d2ea3df27e4500891b13ed47b60a28147056547ae17491a4a3d303844e551e784b61dd28f2c481002d478e05f8080a3c32c9c4e751df93b2270c5198a411bd626aa8eec293052a02128ebd1d70ae9476e044815f193615d28ecc27d1eb1475e09f815f025147567e282b29e2b3c545214adb89822b6c00951d382be0204260856ea3a30b7c4dc51cf84b6375c8294c95992a246a8e6caa1234e15b28e5c01308f23f762608fdc997b0a3c65e46498c920bf28e4ca43238f26b43138a34a38b189c4ea51c3909e14428e0c447072e0f2a8dfca33237b29148ddc623148146e64e886d113a946de14484ff059946d64e391b393a246c63168996a35f27744fb862513f546b64e389d1235718944ea51a981160dd28d3cc9b072e02128d2c2890561462e8c58db09c97392c51d51a38026007a8d0c03d1e7d38fe71f886ea33f16e42b6919d897e1304042519b945627bc3188a42a2eb02bc8ba5157949e27f45228a0d0942455a8ccc4bf0982020a8cbca2b13de187c51a519580ca019c1a14df99bf228aa8c9ca3f232328c48c7c62513d546364f686291465462e7068ee4a307292c8c18a28a3130a5c12b91878406062a8c2c36d06de00528c1ca3b0cf629028c0c9f513ee18844cd517f8eca1d8c8ae86d122bd45f612d82530ce145ee0b3815f0ae145e61b98371002945de30d89d4a2eb04ec094420f80c6083a52dca5b13d61474506517393f61284505517193f2177c4fb516f897214228b6c9cb094227228b5c5b90ae145a617790caa2b327b48ac8a40a2cf0bbc15651659452263c51951639492166c50751618b3628128afc59b140d3c5678a8a2aa2bb290c2cd8a0aa2b728d450389a3145a361c70690cca2b318945194ed9945e0f544f44e0193de3b645214cab995638028abca3f14721e944fe51558b362832528ca51144d454e290852d13e145464f88a0b0f4a28228a7c9b1137e453631289baa2970cf40345149880211341e54e7ba14639ea8a3d0390e654516183886e9aeb01a42128d74a2870a2c338869f186e40f67e2903c9607058c0ae832086b712fc581435986b20d6c53951418e521434285847d09a1442e00a910a9f3b0cfc7ce490f8516243a89fc4b31e8e326c2b9513da1d20aca89dc5790966373c3aa86a3164604f40a18f470ae6326c27451398dd61bb4801513798ca131c2518a02a26b021c04486f6a26712a42c8851f09e144c614287dca25f1cbc146828f008144b639582b081d712f40758510a257064c5645129901e22a26f9c10b1be5449e09e812ca24b2ffc20451238f024352890c16105220c846bb82230419447e01f82d08ff71fec17f511d8526020288dc32104a20b4281dc53b207544660dd82d0a22f0dc41b980169ae306246b8510da20e16fc8865115852606e45dd5113802e0f8c6ea511186e603a4168510da20e16f40094bbb86e62eea884d1092219443e42384c8a21b059c240825b2217004c00b88a0a21312040b3825b0029441e07684bd0a21441638e87150456)) (q (ReplayFast.packedGroup 6 0x2b444ce82dd136930a64fb92e518514fc65fe8f7102be45d29f7c29925fd4ce621593ed267229ea9d3c42b274d4f263c093c8a7db30dc98453eb9a1627029f4c37306e24ca49864e9386522c7c4058c1905fa19e474953e784fa215a873c29106d6439c84653e5802a005c43752ff8ac24bfa9f1caa127c3403497b53df835e0ae29eeca051ebe26e29edc9c31ebe283a9e9d3d31411485e4e889cb138e45b46084c53a42e005c62952fba5f610c29ecc3710eed4f5e1b98992a7ab1a0c60c53d39ebe26f29e8c36d1b6e020a9e7c4b30ade45d427453cd8026005c9de53cba79216e424c505580ca019c82a53c98dd21dd29e3ca33258e27fa02fc5ef085a017a67bc729024e33dc3c8531980c64c6214fc29f1b2d4f1654082bea78716d43ba5055a0aa01a247fc4bf11fd4f065078b2713954efe685899aa77b22949ddcb2710c14ee61b79185002e004c4575055884a41527d6c7711f5a15d29dbd2351ee12b36566891aa76b29f42bf88f391e61d629d9c2010f214ec6128818103894ebe093808483b308b411481d8a1af12e486b4d85823e361481e53ad883a10841f553ab8182424a9d4c279080d413e8278f8ea74f237487253a5a6fe425a86bc4bf0982435a9d1c20903154a3e2f8818aa3e3290494789d89a9f353c8f853a18c36282a745c71b1d1619ca898ce4122621e3a9bac69f26e94e7e0d1817f02f64dc29cec7b1107e4d4a987c575028a4c3a9cdc297063d4e66129831a910b22148144c5f8ada317c2b8539783f20c629cac7ff05714e4e2bc8b691aa21d545658c7f027a44fc7b85391986e1bb46eb538f803203525cecb9d11554e3664382990e5d4e2e25984e2a71308fc61353879fba22ba9c2c59b13bd4e0e04a85d2982f0a4c60b53818d261d029b6c6a126d94dfe19a819b05160ab29bec08508614dee2f8930926f60052881c01d0bde440a9bdc6ed24754de62f7842d11b94dde59389d0a6eb10944755373884a4c460a28068a0670a64988903300254dc681e84250ce94dbe08f8574a07b0a2c81e8068a6db0cd41398201033608ca9b2c83f26c94dae1008a909b6f17c414b8db6a6d30a6498848e186aa23829b3c36906ce4c329b2c48f0b9d439684b90e4a62f17bc2169316a6c70a2c7e29354a6c31a7c2128497078615dc22c535f81260e129aec0131cfd4d6e24b8458a2974d546b9914aa6b33c2c3ad5357907a123a9aac31b0632047c9a75353891e174a47fc5ef11fd4d462cf85a114e633743d8534f840201a29a6c8ab163e33729a5ca9121c5311e1108c4691c333744704f499e921d129a4c4671ed14d1e58f8c0ea68b03b41ef8040a687108404150d9a1b24654938534193a21b5c4e9533f81a23dc299ed33d03422a4474d533d845a1a8c2f481991e161094105533b8aea04fc73b40db81b6257a998c6d11375416e82d89d0a4072d4499881bd24054ce609f8574a66f12e46834cf3898233ca99ad0e119e6224a98cc4b326314cce7d98cf3114d4c660699318a66306045a850858eca1d8484286d125654cbe93b82d0a59b4b34523532da12e2ff2995c0631e2e0cd40938c069bf70dbc1b6801306da0dbc6fd52fda5fa467a6fdc8491bf618ac73f53298b7240da993c9ed07aa283a992c33b15214c8e1b48367002948365758b3722be246c906479185321e42990cb9703422a4298fc42d074e19bc23f92a8a63b23ac104818b085619c412c86f8a6372ee43b15319a12e13a297bc28b024e4bdc550531787be0e9a98ad25909cd4c4e25f856f0ada047c2108068a623049c5508f17063615d484b8147261f11242c643dd87ba0212986c0131bf53f061488fc092071bb4481530ba2fa358a79dc01720063cea984c42b0dd619ba983c54709c54c1614584b30032049c55080d125ee15dc981c1a123a94c0688392f8a5ff3c5c84b52fd884e021297dc427002d4036033900c8a6714ac29952f9a5e6144297bc57508923f1497acb3f063e094c10652f38bd617b401e52f1897e005c0928574a5df0d3473252ed948e4a444eb52eb8e5a159478b52e9891a2772973cfc50516301a972c99b035626ca971c19b05614b3e8ea828b04424b3a916d22d13b14b863748a6ca5bf010401e850ea5ab1e0c96a52dd938e26644f28d0b13612ac619d8ab0a5b70a5c0fe8320a5b318cc4d552d78b6616dc00b520b8a7a482a96ac5b90b761ddc3788016a5a71d8436b92c2a4633e9c91845338a662772614cc2913654b461a389cea43348643b052cf9f8a0c62630c7652586318484252cd86a62702965cbb113714b260dd825ca58f128460852c588e6120438d52c3976226f202fc4bf1d4e017c9298016a5831e0c68e52bf9a5e366218bc3170ce9344e33a83170e5d15ae395856b1a25356614b8d58a57b0c3c33a52b1852e4ac20dbc1b704b94aee2508e08a573484c3b052b78ada15bc223811f00d14ad61a989bca2b728d451792b322b53c9e51a8f2713593c967928a429b83370437b4ecf9d9e1ef2842d085137d4ace1a989baa2a3454450752ad8e5a1ca49564aff946e2bfc4d252b184120c82957c3c923a94ab600a81b7230d4aae51789f70f4a28b28c3d18700294aa633792530df1499693289c0a54f273c4cb862113a149de93b80f29b3f022c6cf529da53a2922952ced914154a8e2599235227e326c950c08922e9) (ReplayFast.packedGroup 6 0x4076655949113a227dc5108a2d140e26ec34184a12039524690a88c70f522f5ca485481897214fc79d815f02c652042ba41d183a25304a57949d05de4592a4ed05d05a60bac177949ca98307443c48738a97f186c51554bd8c363e820e8c1d1295e0744a5e8a2905de263aa5ec1d105a60bac177949d292152b629f884f0a15527674489c5253626b29f9d4ad139107460e8949d146628d493c937711762bac5c193f3140d52760e893f3293952ee5bd8a28a83b52ac15782b1232a50729f9c73d0a7e12e49f99484a96b123c03b826ca93b074437e949d1e5a4fce144856f0e5e52ac89682af252e066c9f94f2d8512130425f8f2d28b22feaa55c0af02760352a50c2eb0e7a14fca5a41d1a9420744a5554b98e7a144ca5b54aba94652ac39e94af85a652a2a55d00d20fe1cd429f94a9296a0b5c4dd5457939e0bbca3041d183a2515c39e84b90a12403483f8fbf289e353c1ef8bef081e113c2c6814523da3e5c0bf872ea8af074429f94af03a214fca2b9487a90e28aaa2bd4a1201a41fc0e887350a7e52d41a6945714524784a5589b8a8af074429f8b7b2942403483f81d10e6a14fc1a694570a2612e41948b272522230445d8667101252dc17f81052972366c2ba8e99085a144492c803d051e3e5aa5cc61f289552de13d8725154f2a9c15754b585120abc0a280d50036441c076894307ca2b4c12b808906f5515e0e8853f19ab33544fa41d18dfa52840e88b1729390746a5987350a86515c47689651396276c4ec89cf0b3640c40e88da8a8af150ca2b81d1a01a41fc14482af055a051406a858d0032006c0568453089e068c5698b2903a2095c204837b01120faaa59d4a5139152c645c89eca9431ce416994a1295327445198a3524f23a149bb54a18dfa1ce4a508b11295252bea4489cea9530bac17794a917b228a2a54cbd913424784a5489b8a95b27fc500925d13362b445ab8ee4a943528c175949da93a5282a54cec91a1552768a994a8a8af5294a51949d0a26515aa50c8ed12ca272ca5089c8a953528ca4e9457294952765248a2b138a399ca4e5457a8ae270c5079163195f09f46575457a8ae0d34a548b272957231c3d482d717ad52a64748961136a40c479c54a78bae0ecc77954a593fe28044f8859b1dcd528e4e88a33146a457c77354a193b627644e789af293f40c45d9549d964e175c13e8f42a937115c227871e9e1b3c34517549980361304a198574a92f15f45488f0b045e1d5a936c7a924d952566e7943f1e15524e31989ac9de73bcc2635491939e518631089969e0f523c14494550e52130425f8f0712161aa4a308f74a91f1e147ce8a912191431e8638758996b0d1465a4ed3964e3b4c46350a1820a4282a46d2991449522e009886ea913187c4e354878c3e27baa42c4b90ade15b474c91c2a9070d6c25c856d0e5e3a642f88511220e00f2786cf0d14493f268028fc891bb28943688a2a817715d446e80bb1b4604a2a40ce990a2151fe22b86c48b8b17b42e2507d834244b483e860ca8fb0204042808318a507661468bd10e5e06140ec52e3a67e0a3c06892e3212d51ee3bc877523522f9a94cd299139d4ea60208085275151e690986c9147951de144872f283e0e9488b906f165151d64ea89a7253626fa8d0c199234151ce1468c44a8e303dc05f546f807a2b4aa36c3b313dd51ae1138229056551a68018ad2a8cf18944f752038c365192783c28924062b4c783816322fa0dea9f2c01327c951964d389bf27fa1ffc685505da0ba2752a31d45505d6130425f8e3f123e51860bc8f2ca8bf2d5c685545d992e0afaa2dc53d289d51660bc803ea8af45847734baf87aa2ebaa27c4b9289e142aa2ac2eb1b360a2494b872f1e7e17bc92c5453a4561b5c8fe5451803603c2a27c5091d3241baa26ca110dae2822a25c9e70dae27ba6ffcdff145551264fc86d71401511e4f694458c5a26aaa21c9dd0c5a266aa20c4b30af22d52a1dc77528761de2a1fc6b70afa1d52a1ecaad261950ee8398be6a0df15b48378574a873067411954378cbe062a77cc1691182035c77c45639522158c35592388ff709f41948c19068e1fea729ce531419065e35c81970c1950d6548874d03421832a19c47b086150c67b8931916462ccc3ad542f945e50b64df8d0b134d50ae51689bd1a162692a14c19f23d5509e5f38778a84b0b644de5423935e3d7c4e554219a6e1d6a8d4c0892351507e044801b084e04a42ba541d845a506e09e806896732ce4053541981822c02a0bc3471f15505654887512827066c938541188fe11ec1d38084a81f08c4159540d93a218a44e34d8f8de6363a839c47f20e5345605a8d150aea11242b7532f8bd20dcca06872d097e13041f580810a8a01242038e0304f21a94227860d02f24cbaa06c5e90e5e4474a05c35b201a4ceaa04c221150d4cee216835b2676440aa03cb71145949a691d9269010536b62ef8daca80b15ec84b8e771c9a08843385403885623729ebc77904b64f5aa00c7410e8a0ca480553ff945e431451053fda2e64f9c4df4a97884a2a5a9fdc9d913fe283c4e184a104fa1f729fcc06508ae317a9f5d3eb14614fde1b7808126d313049b453cb8d621af408f932ca61317a498450558dd21a6c82a93cb0e294fd60d09097260d4fce09e8342a5cb11242ba4ad193924b946ec89b285bb))))) (q (q (q (ReplayFast.packedGroup 6 0x29249108c9729d9502e0e8865d1a1a520439a92df0f0612e428580d705de0bac16994ef295d4b7e25c940b25bd52bea578d0ca9df53bc4ed89d3135e265c1a981ab28ba246aa77ce8928bd520632e87370a7e53bca408d0d05de35a4a5754818eea50ec3bc8c550dea5202a77c65d0e6e14fc68682ef29de53c6a238a32a9df074468682eb1f7e197439b853f29be5304a6982ef05a653bca5754d3a9a6271aa77d4e928bf39944e289ad28be2f5aa60c7750ef24ca43789480a5bf12e428585e90d361cbc30480b702fa4b7a6b4cd690c5a18944d34d6993d2189c4cc4d0d9a1a19740e88739194e012c25c878929be35a44ec8a491c9633ac4678801298253b6519945329d7270c68589aa9ad3074432e8ca700961ce46868789097235a44e394c129a72744a2991b09ad3074432e8ca700963434a698a3524f252a49bb832905c2231c4d187a91ad1534e0e8865d194e1ce4686878929be12e4a6994c129d3012ca2994e928562d5c94154e98dae4a42a69c65d1a1a12e459388c70f52401c4e294c18512534a6b4c383033e35a2686c65d03a21ce425c87831a1a17a4a6694c128161cbc24e912f15d1539e0f88c26a9cb112c30354e3a88627daa70c19f24e13f0e0cc8fc2a9ab189c4cd54cba8ce28d2195caf5163e215c62b832b0bc2178c062878ea94b189c4d554a3940e282ca4ec627133951d63138994a8a7067c1778fc303c6077c13881c4a42f28d45168a2f242619f481251ab85da2fa232ec65d13b227fc50784a1235629248b194d5138609f447151ab83a219748d592169e733ce45195217948227fc507851513b2532c4e18c21868e038416b8c1f100a20045b1881b020243341c280431356097c61051ab957e1e0c37886ef27ae083c4c94f398c4a27b232ec65d26ee230440094a3140e27440e8949d2996311660f89ba8cbb311470891ab242e3ce44e489cb13b6271c4ea859b0cb93ce68d592170f122cc479c5217a356311470881d129be51d44e589db0b36514c56e9216a8eb074462291ab28ea38446c494a4a9bf17a434d94c98c0e18248e081a10332082a6c4d4c929be2c9c4da88c11b12200434d8d0b165e2672a64c5e92991537e59388c11b12199c34d8aa518c946ae62291ab28eb0bac2a1873ca3430a246839089098212fc8d08ac8a3573114a3a89c7235653762a18bbca8eb3114a4e854315e62c9c46094751002189496e54db90021f7c2ef942aa9b3066456454d1a4a650de42d8674988b3114a1b94d113b653544e5859b0a2a535e5d28da8a9a35344a6ac2eb05123cb4a69d41d209b41342b754d1988a3ce659388bb118e2bac3d49007136a3ce44e254c9964e362645d8d8915d609f4a2989c4a86f28044f889c9069a2e0c4698bcd0b363e968a985cc9b13230445d8aeb28a6399c7d28a3c9a1f38345c14c45a93a36240e894cb1cfe26bc4e589c90a2a45b416b80e129921ca439684c1097e21840cc8c450c160bbc7df83a9132e50dc26381ab0e6a21143bc8a811a1d53260e885c5299217a4a05872f051e2182a64c1d1299639fca3d8d0d0e6a5322a67c627132d3626a4e81d11b12532e1758289188a507479694cb299b17a46834d89a93a07446c4873d1cfe53267df94369cff39b43948bf504f211d473f5437881a103c78f847f1cff46a43be4d8983a25274a1b87351b121ca439684c1097e311484480850106007c0408e7f266536262e28e6d1a1a17a4a0594c10e5e44bc999828f1b1200ec01f8083003e43e473fc3291bd639fa686c5c5298e532ca0e872b051e34340328063027e1b04a64856ca99715bc2ba900d0892163483f86c1028a0abc395828f2993469c30354c7811244d43be815f23b615bc2ba900d08921b0421894c58bd6181a0acc14902b20262a61c72f02fa1822a46d25d13660b5ca465437a93a074439c87790eea51ec12d85e906ea0bbc0e194c10e5a130425f8081033250dc30454c18bd2502c8fb549d8f062cc43c1877903a22afc3788375041f1e0c3bc8739157e1bbc3788bb518b2070ca4e87290e5a130425f808103322a3c107818aa93b057c8ed856f0aea112421885eb0e5e0a74305548d93e226cc5eb93ff96ae307a800c621134d307e13e82d7183d33565f68a0a925733544fb47ada8be43320e8c1d11256304a023c047064a1eb2495c1d120020bac17793ff125652329ffc9d127fe26ec901c8c7203b1ea4803492b83a2400417582ef1f7e407425c8dc51cda396ca4482eb2802231c3d4892b0c62401c4d8492b865224aa80ed1770bae480a800c1d12002478446387a9118a2f34460866713ea273c512873d0a26401c2e989b9091a0a244f1941d194e2814796949d18ad400639e851303a2400480e89d1145e4ffc3468329118a231c5e687a90ba6401c24689bb13ca0a24653941d140e3cb43a4949d8ade0304806907f055d40760e8901d22ed41362ba900d089241fc826858ca03b074480e8ca7200940760e8900128022304333873d0a26407413d8725296e09f4a0e84c901820ac4116861b20fe26fc796856ea03b0744a0088c10bae1f7c30d9172a00340040e8c1d10f061de49948abf0de22ef4a40873905a60d145da8cab203a27644ff93d7141e270c250827d0f3140760e887830ef24ca455f86f1177a520439c82d3068a2ed417582ef2039524613e8f1d1a15) (q (ReplayFast.packedGroup 6 0x501660686f52619176e25185da9f13147c7c4517f8eba45fa84fc019213d3cb625c8f2c80ff006403f52cfa59e50c2890c1672241461e2f79186a7eb128c2ac53e98dfa51e2888c2952221410e14a90428bb700942ed524b802e492a6c2cd8500d14f4625993f498c31d746305033824e40ca5d7c51d175d4ea601d93a8a13f427c0974e51833e39425d6c3d9175901fe14a807ea7570a2c97a48e38942238a890c0872241424e03390929e230a2c78853918bd2501299cc5b926714b3ea1a949487bb46741ee52a380ce4b3a8f1c4e12545474e0b391d2a30f1ca48f15071852e461a70bc5b520e12fce5f98e169a9f1cb46a7538b80c64e42963c517258d4d2637a93d0a62f12fc98b53018e524c0297cc72925f1472e8e58aa0a3af475c1ad5169851a45a2984c4b1207541062f690409a07147468150638966418a6dec5f11b794bbe17992ee832f17b40cb52df8af24e2a21dc43b2691411604590449ed310ec7b451098ee64422799c5051e653ec61cb8fb080af08c402b4f8986963e22910c093070d46ee60b81b906e243e28b9c6271351357631189d49a9746ec5194bff86aa1b8c3b44b77946a18745154b558b36356a430c26d070507463c093e906c902ee34d930880f7074496f922116aa357425c904f2946366c5ff944f0a261cd46a594850ea21d3405d917316ee27244e389cf10c20ecc246828f00f52dde0e892df16aa4884a518d5d0972366c8278bff289e352ca4287510e9a02ec8b994ad0a264bbca33944f0e6a144c9d589e514424cd41d9848d0e5601ee03d8b76a7571b449d5546793ee4ba436885d316fa33aa8b9c1d116aa48846ae94a317fe3c326a5d04f09720a24a2a941529052ffe25c853f0a161cf48378fbf1c062ffc20740bb897217bc1ad842d2206352c2bf80ba9abb07445aa9221295a3574783946722e648840e88b55295a35747838fa128cd532680289e2a8cf3844a338a2ea2e727943188a209f4340147d04f078bd21a8ca644d5d83a22d54a5183ed295a4b7c910915322e63c1ca7b89d1139645b44d786d10b36357483054f7a2a64bbca77917f13ee281c8af89bb119e12845d5926e9e0f07445aa94a3209e4b7c17582891e5a3c1ca0a856f0ada52ac2128f0b055d53be5f686d119d6233c4008c1f295f186c4dc5173a2a62754486894d145e27ec8b98a0b22ba28942eb8db1119e234c3338bab0fbe2f346f284f105060a142e88d2b07ae1e4c5c654ada5be2d5491081d1146a290ca5f94a38bd21a8c99e8608808f264448c89db1cca271460f82d701c21ffc402880115ea2d8c40d8de502023d2c1c090cd008d261e4c38a20a8cf27548b98a0b13d20d345d74e07a8ce290a5f5ccab10ad2b26564856d2382182c307872b0d6e3dd2564c729097e2b225c3d3fd11992d565c38beb16aa12e42b7856d295a381c05a9027a5e6341a703c50b204e14425aacbeb170e07449108b5505d60a24796873d0ade15b468394ab1c064694157819f0c063c2c9d68fbc96ab488496f8b5529ee276a5aad2df17d62e1c91092ef294645fc46788d517561ea47038b5529de4334191899d033e0bbca574b55a5be48840e88b5525de528c8bf88cf1756381c40094ed11aa1ea48a98beb170e128460f90cd0b362654930819f05de52bca7ac74f1afa3c2aa57c2ad056a1cb4a55856e9c0f454c8b98a0b22ba381aa51ca11146a28f473389c50bbe528a5f5cb8717d612e42b7856d295652b41758289252e46946a58191074a17caa56c4b9295a52125f5cb8717d60bac1448f2d0ade15b439794ab074a17cc0bf82b097d7454c96f8cab244252bc90994f719d6233c466880129da4ff45f589b9183e28125f5cceb119e2fac5d584a129e953de8a989cb22da27544d789d30b3635746c354f58c36457ca79d26f137553be4da82d71db553b64f88c1f136552be50889db1cce2714a51c27d29433c7460f4f1988961afa5c3cb5503a21d343a88a910afa48845c381a10c12183c394872b0bd6459c15682b30796012439a94ab0aea380c64d847708192e1e5aa81d10ea2488496f8b8729423c644e889cf13aa18844cb863115e614fc4e34f199e2a484c9778ceb11aa1ea478c8d81294614b49d554a3944218c486689e51eee268a9d5cceb11aa1ea44698bcd219a174c246861b1342278c7bbc53f15e53c669098ceb11a62f344678801119a32ac4868985145e27ec51b89bf0a5a09f416b8e590f2a173415c8f770b3e29da5c3cf15202a484c8a98b871e314d1617582891e5a1cbc1578c8701a92e1e5f68b8719d53c668ae8ba519d5397629f850b268a142262fcf1914692d5659881d11cba52540e88b550e6e1ce43aa8759046212fc25c92211a6e1afc55b845508a2317c04483eb05de3ef272ec1d1292a397282eca07200a281272ec1d1152215f491092df18b239748a9915b20ba4604655946528f2528c25094bf19d6233c33387df099209ec9d54e7f8f0a373c3568e7f0eaa17ac548822d0452183c8a4871ea90315f42bf8a9115961d5c114940b8e3e363424c52df83a21dfc39c9221209e0baca3d5221a91e074273fd43f0d5a2efa686c0e113e1197631689ec83a3343432e84b903a20bac7df94810e6a142c28492210f1239fca27906f1cb6353c1f08b891935488668694810e6a3efc175865d03a21e0c96f940b13b2) (ReplayFast.packedGroup 6 0x50549388f0b0e9e362467d877121e9362630783c5159135464eb89c104fa283425094a09a83078c0ef824b038930e602387ab148a238c52b4b8785ae307c61c8f5e91c71e047ce8a91218e31323d5c04713fa275c5278a0d094228c44a889110e7e3a14593858f0b32230446286671ca62f346938c5704f60a0c13e83a9018227043d58a27170e0ac47e188e3033e17a4a668c21234246749979404970f0ea41748b871a53389c4d44c218bd23ad25c3ca4f05d21514024840f155312142e948e384f652dc7e1907d232a0d0c83f813d209a467465847ab964e23145e688c10cce22ec6f283b3075e44c441e861b26a509de42d8608808f01ec2c787ab008e27dc50389d10a2a09dc70c8a3484ef163c6c4851514661ff49bb40478f5617540238b8705d63cb468340478f56177c2eb87230e4201ec2c78aa91842367c69488e3008e528c8b88a09147a48644678bab1cea035c594827729b5011e6cf8d290b1e27d45028a251456487c6d88baf119e278c5d58e7501ae2ca402348e380f6163c3c494b31aa22cc43918d411492238c4e14c21955230846c4c77f209e52546554c2180f616ec2dc85d50b1e308450793c11d26231c80e89b4984317546108d891d270bac1448d071d6612fc91487a106e251a26c4c7210a2a350464189c29a8314542f185e10bae1c841948745118223143338bab179a349c5958c57258e3bb472a85cb01423d446f44c21a9fa49b44ff4aa98bae175403d858f1842367c694948f296635046a88aa905d60a247f38fc3211206fa6a8d467141d2aa62eb8d410bbe1c8c39085d51aa22cbc97785151b1224544c689551492270c4d58db1175a0b5455488ce9aa319e434d8a3b204228f26a0ca291dce28aa610c07b0b1e16e42dd8d512a1a1e0c62c85df0baa30846a08a0929ee43fa6a0cbbd0a261c842ea8d4129ee320c4de4d4199063e2a610c5d70e4617546558a291372268496886e91a163a4c3ff47ab80f6163c3d589f7140e27442508c211b3e28d46948db1119e23345d58e7501ae2ca49f389ba9843308451789f713a201ec2c785b90b7621246a0837121ea3f9c4d1825904d61ddc3bf8a3306523b4a6a0ca070942145464189ba9843274450389f700f6163ca478e8514651eae03d858f0f56272c8b689c9170e30844ea8d411b3e276c69486d11652035c7078e749a830bac4e4851500f6163c2dc85bb20b20dc487a8ea51fce2ca48cc825901ae1ddc279877f10a2276458f92d5250d308617589cb139214548b6948f13b230846cf89db1a522ca406b92991ce930862dc85bb291a41625c3c9af1396272428a916d00f6163c63947ab80f635043d58c211b3e34a45c391c714160bac59481652006186c502862716623f0c4ce8789233a3e828e3c07b1842367c69491c71fce2ca40df80191b29471e610807b1b3e34a41768c1716520594801919d01ae12842c7851509e62eac4678db11d0a29247d0c1651b3e400c23c8c59282a1eec2b94b879a821eac610807b0b1e2e1c5088a0b136a421446788011a16267413b8bec970f2e1c03d8d410f5630842c785151f42471c5d290849f43290ca168c9721092e1e6a087ab18422e1c13bc2ef00f6367c0cf8fc3038a076c7d78277055a08ac3958b2e970f01ec6a087ab1842163c5c38fa1008f145425083ed29de011c5154b8794862e1c8424c218f5601eca1a8c20aa1f0dc487a54358b1e1dfca1a95078efe2cc2a1ad43514165254a835435a92a3164a1a5465990626e2a1ac51509425194a578c8398da320c60f4c2180f616ec2dc87ab0b1e3084a1a899314820dc487a94a4a86b01ec2c787ab0b7216ec610943521fe282c1b890f5293950d603d858f1d094b56a669454a533214493fcaf5163e215c63c94b6995f1dc493f81bb059e0b2414a80f2984332bc4e18a0f0a2a29046108c12995f32bca328e85136a4426789899c9dff186c94c4e858a2a3242657caf30a2632463fe8b26930722ec59347ab80f63244a478d9f1a52163c6578b2901ae0594801847309021eac5078a492436260c04e47ab96523f9c14482eb28ce128406b873d0a2613cc27f885102f22c7c0df8c19039a1eaa657c58f22a63a145078a49195e270a742d15328ce12846198ee713893246a47807b0b7216eca86878318b2163c8a9873905a6324450789ab1386128477f8d0a992316e42dd950d0f061d742c78e852a064b540098015282e3e2c40a80310042324487f4e85868a44241ba824d286a3a12a86d48d2a17400c27d8ad2a91b0dc4a814c9184fa3242742ce851831350603d858f1a82367c5008db1119e52cca478d291a8627d4a4682eb05123f9c5948fc329db06fc0cf84fea91b2004a764eefa91a27fa6a0ceef13fe523c3bf89fb292a3502777c07b0b7616e4a7e8eef24d954261758f2d299949b64fd83290e8a5234463837121ea49b28fcd0f528a93bbea81837129192fde77789a28e3b1c745fb87169aa31e0c2ea8e7f19561ba46a8869d23f21ddaa7bd4f72a05541e30d8a04aa0b31b44e254fd8026005ca7e55038f061bc43bb5501a3ea277aa7fc013002e005444d54fd802a22baa7dc6c913f153e62f494f78d3645f2a56c9b10c3e26e238dc2290e3539fe3c28e7f0e6d520e2288278a8f317446608c18a8cf3b9c50854358cf21c5a255c4ab07ae319aa18c22d0c1d))) (q (q (ReplayFast.packedGroup 6 0x15d4184842526220aba656c42d097e32b4362947f08aa0d6c7538f219b721722656c4bf085a32b498f925323fe3712759c28b198e3acc48794ab0e5e31ec59a84c1233202041be4eb38516331c75981a3045e48146b94eb386720a2c177819b055e2a445cb94ab0d52361459a84bf2332474c1be4cc79d6631ec01f946e98c31cc4023828b0a9648246308f5b26de2ef4960878329ba144c9948b3118b22a641f68f211f5a17ac2f68fb32966004c66354b38b764fda663c5ed0bd6175425087830bea3e0c44f889310c60384a8f81ab0b1e2afc3bc86c7068a0afc3ff8af5198e349c04bc679012d3ece2f681a10c0209d4a8b84970e3d3eb6145872f2a3612fc7bc951700d210c40cc801523da047c2dd85709ef31abc69d4f218f062ef463d8c210dd245247904f5b98c21cc40238f5b1ef23eb47d985ed0bd61ca43988047241252cca9095232a3a019c8068fdd154211e421855238bda17ac3948731008e0a2c1568fc70e7a0cd42a192f7078a36cc30784511f795486093828b22ce0bbc39c833525ee16e42dd877100260c84124825103b552ce2f685eb007600fc90082ef03bd3ece7d685ed0e523de4398804718c23d6c0cf8fb3240317b42f5801f10c6189c4494fb383421cc4023828b024e4bdc9d585bb055651c27d6c731008e31847ad9209051652dc39784c11f5a0664304860b08aa4b9c03186c09f5b130425f801f10c6189c99a4f798e62011c6308f5b05160bac1b58c8116523eb42f585ed25e6496409392a31ef20c827d6c7311f66011a7add209051617a48d08fad296e48040e18f5b270f17a4145819927453d6e1458b89098217a4a5b8c7b1eb6007a900c5e91f670bac7e1920098c31cc4023920905163ecc630951122a652cc9c387290bd617b4a9081272a3a3c5c35881a1201a0cd48e99211239554862f685eb1f0622842cd88af2a3f1284639551d85164bdc0938db527560a9c05f53878516546c9c3801d03322a3c03291ed066e047c81e8b3f04060df4044843122f54e1ea8d93872a2d546e03181a1151d545e7e28069023e4eaaa59cfb318c25444398804724123f0ca8d8067270e1ca42f5873d0a8653bc1e28497033e3ef46d992f700814e1e35786072a2e52cc9c3551b85163f147e382af03425466a5593aaa9671abca595387888e0efc2299386aa2f111c1df84531fba2282a8ad27f1199544e31689b0a96712843038447077e114c1e28fdd1c22229ca5988a4aa231cc4023828b05d63f0c39e92010e5217ac2a194ef033e068430180491e7e1eec97993ab25ee3f146d994f7892e1022a77cfc729431abc6be520185d60a2ca5b85fb1d663cfc25f803c98c33ecc398804724121e245988c5922b63c9463094d513f5318625091530b36318446788cd17562c7c63689c324021d027d9c731008e482414585e92a123ecc05d8c210d36240c3048199034252849b18fc500d247941be8d77010213040669032a9430f1421283bf08a63f7445788a71142226c44984a106a62eba7d9c731008e0a2c904950929423ecaa6dcb57057d52de17790889f6717a45c48c7b093e13047d988af114a228428a94b398922ecaa50c5e905160664104931d0d4e4c86352903ca4130a2ca4a83392772522ca5094b30e9a15fc5489321180e13040938791166a07e4904860ea9670ce45cb8b230d6e1ae408f903d166a3c44101837d02ce022465854a1a9160ce414582eb1f860ab49908b23023e3c42a45c5e90d464c843044d8f8bd24684a50836f21fe16e46c7842b0de61dd4353948aa9434684016928921fd527e2b3831ca80718944ef4fad8bd246847e0836f109216e4379940308561dd433b8ac721c23eb27e0d1a1005a4a244244f439e861d12429c4fb002e400c7c58fc110a5522e5638677233a3eb2a40cf17041951a62458265869e09941c25467a9023e8a830ca4922c64182a1fcbcd1ed550d62dd940586de1de286bc5fb05da435a9dcc77f1b9f373ca1f90b0a6df4b043c1932920fa53f42dd8778a6a71ea41c24c5d852231729a4c62713414cbe6438eb2a11f0d1484753258eaa4c943ab52f186de4a2294cd0c724db49b494493e52343468414c812703914a2609292b1245149b61b6918506de005ca455229810e16ec9fb91c7885a4bc28d0c6f5040e4d242f79131885a19da863c5b9005a10ac3798ac7233a467c2ba900d28fe0c54339507d86da4ee2826ca251446292c312901d904636b27d0c7851ea33e8c2be857f21622b2c3ab4ed388561bac63d8ac70109341614882cb1a0a0b4275ac7650ec20d143638db698f717bc63d4e9388564dbc9f64b419326004c42494fd09f6400c00b801521fe0b444378021102a40c45a04e719326004c42494fd002e005487f8f8b10de008440a949e9bcf10b410480809b133cdc4d74bc7a7422812195c27d1bcd0b6e57a8b1f178e349a15ec1ab09420b6c070832b0ffe0af26a8c19f0c163f0c84483bb25111eae31089a8808f011c4eb87ab148e45545278e189873067c7e18d408f57011c4eb8a31141a27f43d585d50bae177c5138a392946291461c8eb31a0e2c9c25f88c11146199c0cc8e711a4d30e651885d7144e17544eb89fd148a2c9c46086671002349c9f583a914c626a23d5c04713fa1eac52288e3147e28c461c8d511b1245ca713ca910add3626a4a819f05d2) (ReplayFast.packedGroup 6 0x9969a48a2081ff03fc398804705de1d2c319916904ca25f61b58c168e97318492a463385de00bc398804701fe0a2c62f8e3f04cb152c3988047005e318465580ff0c66460c1918cf7094214541328a2f1482261448689bf0e96230446288c720322eac5e687a9050209fc16b80e11ec213d41c383810476257a132c5150942186c482894512fa28b44dd8a332556303c1d788c1118a231c80c8bab179a1ea4140827f24de3d843cb85990f7a0b5c1324d9985021e5a67bc4a12306288451289b91452288c28a874b0f4a230c4458dad209a119c6394c5f8e62011c145836b21ea317c10682212655317e398804706d62ca41458bd18f760c82319c28b06721dfc3ab87591a6e2a44a4b82250f22301a07fc02f18c203fc4a986331456524c5214633a306484c2cd8761119a2c7c3a08a2925b2290207fc0ff18c21cc4023828b067245a46cc8bd10c66317a5e8c0190afe2a440ca8c068c67318407f8731008e0ce48b486330b3600bc8c085151b32007400c828b172e34dc603819502f640f478c8cd308aa11441a2917b06fa33dc04588cf07d62eac71b8fbd080918ce07f8731008e0ce41758f2d17a103fe0178c610e62011c07f918312a63aa48b2874111762bac31991c89d530a2c1758f3f124613fc3dd8c471ad30aac18f49538f123162319c59b210903fe0178c610e62011c145833901fe321c2f983a11d52254c092811f180e311c0d18cd300ce08bc1a287570c66145476c837d011609e46b489230182315c4228aeb239233de2cd8cf69ad33efc39a915b081a35a276ccc61005e3aa4398804701fe321c19c8953023e4d12319c9f513f618cc4cd4ea9805e1cc4023833905160bbc71fd167055e066ca8c4e37894213c47828ed881ff1cc4023828b209e1cc40238339005e318414580ff12a6047c60381a3045e2e5c2b28b6e9b3328849a48a2499ef484c3b4495385164eac18f806700c6311c97340ff8e62011c19c828b22ce066c548951727562e5c22a844b024a03fc2b68f211b3103fe25f914521c100be3988047005e08b407f91a126de1e0c5da84a12652163c2dd88530a2a31ca116c28b0be2082465691430dd60054092831f26ea3f1207fc02f291e31843988047051638fc39480ff28aa08b42d78d9f005e1cc4023828b18c2523c71f872901fe515411686fd12a638dc2d7812706fa004c8e58f17063611cc02b8bef84ea1c624a9c5af0b1e0a2c0a58d771d52454c1918fc5018210dc7d9895309422ea462b83d5108a2cde5c594f28b5f049c3948cf71f5a15d207fce3f0e5200bca478c610e62011c145936d168208b409380ff1b3e081c2ba8425207903fe398804705163184017948f1c7e2d04116812705de1cf428985ef0dfa03fc71b837d0026472c9b1936906362fbc02b84370926163c6d983230e323ecc2508b371a8244b402580c107da315c4a98845171616bca824b378e52175415581d5017e102406b84a11caa214493f8a33296228a207fc731008e0a2c630802f291e38fc5a0822d024e0bbc39e851326da1ca437e808902963d6c738854322ce35047e380c107da0c8c0218437084a15d42c78953140226cc686835305ae2cdc3e480fe92a712844a98ba918ae00e4235884515ea2e2c43495051be253cc37187b9107a123c7b54b418bde1ca4a478731008e0a2c5a090e306ce47e2871d0611c6e0bbc2f7828b0026472c21590e322ce44b402b92590ce60c2459450e3a0c2004c0938729085615d42398e3705de17bc14590e30f220abc33192590e32073456950e3a0c2004c093842b0aea11cc8e58e3705160aac02b80bf22721c6418481cd1fcd41861b480e916512d0637e8ed31142020c0408b409c7f1cc4023828b1c7e413e260872e975312845d44fb3940226cc4ff8ccd1765254e62b88450cce2bac46089529eb70a2c0448e7105561e446bb8f5a9ce3049c26080bf1b6a40ca71fc731008e00bc1458cc7291e31841164cad8dda081c8a149538e8a41844e1422d8dfa31ec76988a101060204738402f98c21cc4023802f234208b494c90c71b0a48a465680131092186c4a94d85a34200548c29288995b00bc398804705161cbc2608c61045a4a6463d8307266908b63bf904e805f31843988047051600bc39485ef0be231f43c48e3f24aa049c28a8c5928c608b46568d8519ee2cfc6cf8d7706f93616093828b1f8a0a9c21280bf1b6a15d2656c4a10e5244b47e380c1084a315c2ba88450b1e2bac5c590852a0908b662381a3045a1e4263ec28b067232b49d98d73007e020c040803d18f932b65488b970d523612017cc610e62011c145802f04121be4656931d03163ecca3181c304ae09645a34fb3a4aa19e439880470516459c1778323056203043a48c12995b1cc40238c61005e1be43c4820903220654a31939f207a51fc2258ac71b4215c409288e71ab20a9439c46f984120064145833919a645a418f811f14fa301c902939e805f1cc4023828b198e3acc7d9802f056652ac18f8b3f0402081c1be8cad011202048e986f9019a2ae654b8068805f3f1419a8425195a38fc2608127157215d401792a89f671cc4023828b1f66068c623822f045a481418c4fb38e62011c14582ef033632b471f84c1024e2ae49b88f5b005e17249548d771f5b10947e24ab98d8a51fc55c4f5b824e130414590e326d2)) (q (ReplayFast.packedGroup 6 0x52ec3a28b1f119a1d842d0876329761d1446088c510f62f3430c803906aa174c04a83f314fd3cae421848e9e370bb46ce8f2c9cff1e147e74707805e3ddc3834e37a5a64acc3b24d8f897214242858e3707c23ef2383c02f059e39fc383804b28a5344e29a852d13b9338625c85090a163a646c748dd897217a4610869b2382240c68985750ae64b5c5f8470789720a441768fe51b3a17ac2f68c99024e03b44a180bf06d233848e585b3261d0b3e46e91c911ba0b3c0178f1b00f6163c92788cf11a623544008bcd0f5240148278f2b194e0b4ca67834d15a214b43835139881a102c2268278a09f49e4826d0cd13454016a1789d49e572fa446ec02f1eee3c6c03d858f059e2bcc28990e3233623747959005249a41344f248dd944223748278a24a1c7012c86b50e185ae26ca86bc2ef1871413e4f19251209b123444c42cf805e0b3c80dc53f162d40068008ad2859f2fa401782cf0a7e2d2a167c2ed005e3c6c03d85b70b662d2c280804b059d40063d08b28859f3eb40dd897f059d3eb627d90f89e3700bc7d6853f1e362fa27efc02f09724f84a424f1b9e36254a7dec84f1f6715d480d856e9f5b3c6c7adc7890e6d3c6e9048f5b1e353e168028a251446278c2468b7c9eb700bc29f8f629e5b16cc2db850109f63172281c53f0a0613441d08c5d0372021278dd20915e633da782c18505a13bb6205839b1315367614883671b393b66516862113493ace2bf8a9117e22c8c0ce860e96fb17445be8d5a9ce30d4c5664e3f8afe2a44591819d0c1138de25c85090a160e746c7c84f0ae935be12781e099c30a64076836706d213ec1664cc7a76a4c92656c2911fca0bb463d85f11932250c09380ed06d22c943d082cc993300f401f82cc98c3527c90743bf877e181a621cc990ec52d062cd92b8850f0a1c519438b9526315a143d4a5148103fe7ef8d5a805f1cc4023802f01fe0e2c505828717d910ee6c2922921fd0e2e9608783265250d487f4287805e1cc402380ff2412363c5048a0f0bea281c145854b141619f43128b71118623148a9888b179a36b42e684110b1e119c4119151093e171439785750bd6049c45b40ff805e281c39880470516284407f8a09289a177c1438a0f071628146078683199e230c45d858f11162bac329876303ca0d141a99369064226d409280f316510e2e01789f1050e283c50880ff1412281c2ef893912e223e43988047051610eca8889b506a6246c46788cd0cce200443d8b1f0f2a1d043a28cdd0d121a2c19187b30f5e1be44ce81ab034e2d6c3cb8e4107161fde29684c68df3067c8b3443b941e28445048a0b0f122dc445d8b3115d626d41a9917e850f00bc3988047291e482466a40ff805e28445038731008e03fc5078287140a4e84116843b12e626d41a98a07140a175c4f8893912e223e414581c726da1be43a0902d118222ec2d0859f10022bac3b186e30f7a1fdc8a98ad88fef1c9484c87f695b3199c3ef84c7050209fc7c246f98c36175c34986950df2233c4668667163e1e543a28cdd06461ecc7cb80c115b213343ef83af12c52b664008725094a1e5c0d787f785ae347a37cc3530ec62d0c6b78bb10dc64d445398079118e1ec43fb87a90662218221dc731008e08b41458cc70e522d04a2a4287805e1cc402380ff051617a4a8494b7133a0a1c05d8c210d3608b4656951b0c1243fc21d88b71eb60aa4738443b877e47949b14287940e189c50540ffa91e522c1438eb30bde03fa143d48b291e17c437c40ff916e130463e402f98c210ec8c0843b01fe31843988047005e4b043c19329286a21249f2862126b900be21d8c6101fe523c37e802f050e45946218a21146a28b456c89ba988745946218ce10e8222ec5758f1b0b362d549614ce18d0636bc48489810b3640c49614c438a2a28ac4dc91612a3d0a1e07f948f005e128421d8c6119561cc4023828b05e60bac1438a3514661454782428785d60adc62184a11956145471f8ed920321d0493f88c110a2199c7768b2b1a4e315c1d780c1014a248c0b782869887145471b443b98c203fca47802f176610ec4fb89f5140251244fc89ff0b36333a5d9c78318b110ee6708c6101fe523c017843b144228d451689bb14662b668af8683205910ee07f948f005e33841778c610a96128465585151c6e3cb45d9901924fe1d044288869119a23044618eed0cce222c5958de51a4e315c1d780a51886264451e89c51ec209fc3cb883708762b1436c86db0f7910ee20c843b15b12ece28a84a1122a29248b189551476270c5d98e4b175a382446788cd0cce2eac4438de509e219441eb841912c620da796c5151c7d3c8652491631e332e945d94ce1894203fc177948f18c200bc6558fcf15e61e0c2898ce1146a28cc782d27f10a2233473a8cb517053386398804705e6318401780ff291e0bbc15b8fcf0f062bcc2898e3f094232ac76c901924fe1d0443488c10cce52e462b80c1234a064479690d70be617341d2858f0aea0c2c3dd8b28988733843098c429db3128448a8a4922c6255451d8e4b1c122d5446788cd1756221c73a84f10ca602a41eb8175050d38fe2508cab1c7e36bc2cd8ea9a4fe2f2a71fca4922c6392c5464e37894232ac5158a291bfe545462140ff81fe318467bc74b18bf317c4b3c9671441317e319874b944a400451746338c36) (ReplayFast.packedGroup 6 0x434c9948efd2582459a77ec16b21a641545ed4d118c5a271a107cedd0bfe19da0b5c4b3041e022404585b926521de43ba8ac108ea11ec2b68575212e3bf494c831306160c54397816b0d770bbc9bf416ba8821aec0b5823302fe17cc0248be90a82344277ec20f0b724ca4a3d87370e7215048d5420fa68a083c37b87750b76212400b8013002a007c3128efc841f434c9a2820f1f9e4e7c1b9950c841f434c9a2820f286a2124a7f862d17664d72107cbb3268a4dd48699399041e4e7e3bc85bb22cd083e1ba8773041d4e668698bdaa6eb2afc3bb85bb06e94d169a290d30e3b1bc4a81824d0e394dbe4dc89cf170e28129a2cadf18b22fa28b6c541227143c687889229b13272c4e4916d1b114cd64ea8dd9137d4cae2ba856d027e507a992c12506de021c1459310a63f021c0408299262133366668760a63b0d4c4e15311a9020c82987c35306ae24a403c52f984021a843384ab3824e2acc55052e79ef232c40cc858d028a4752972c515141d4b660fe831e95674b9455952d7802e005444952bd954215b48e680410076380c2044c618afa42c4548857f14fa08046304ab5956a1cb48a586a9084a1d6c95e8570956b1cbc9a58ab50d561d6a961ccb1023e2c8c303875b078a42c2658c5711962111ca7243d187a21012956c36f06da461400b93e500260c1c42452ab8c3e212294cc575024e0c4c8fc872ea51311ec7ef8575024e47e4a08513da4a244f2929d44b13c944f6801913ca4a30bb46ce524f88ee1012926c3390eb14906024840ea45328bc9028a36a413189c4d252058bbe194a0c9c087011646640c992aca3ff17ac2f680829e6f128479b51f98bd617b404243dd9a460f741dd8084972b0a645ca51e59f5e078a8e3c1e504b92ede3b28bb70e85470e1a98dc6a32f52ec51951818d3617a4481517b9542080c0fc93130105459ea7f884922b718b49ae511f8096447a89ec29105da31743d082caa23f435c5f44f3b9876181c22580689e371eec1684e6d9fbe0a442fd85eb25e6447a61dc60b045e181a4bdd2411375247e03d812526d24ac4040407b810e02248e3402f805e12e403f85b500f6247c29f916f0a160f841ef897b0efe1e0c7368a4d20060db49b488931fbe3714078853f1696012472d491f805e01fc2da891f0f06530439b4a4d81122a8c1b792892269247e7b1802f00fe16d403d84b927723f7c89e8c3b1e36247c8ad92291e75247e017807f0b6a01ec9dc891f1499456e25c8b89005a0c4c5924f1ba77216d41b693692402293261dc02f00fe16d403d913d09723f7c9dc8ce10096456c61d808b038a43e439a93c308f611fc78d4c3b8b6a12e479d836d1a9a1de44b7824f1875456e7ef80892452531a89ec4b91fbe4ee42da836b0bf64da498085eb0081413ea6489e48d8b019403186c49f4351244fb4a89921225244c08a889ddb24044a089791511293625c8b6e8d83115c3604893808200f428845af9126007c312889a8a0753fc167ca4d109101fe03f807b0b1e0b3c017948f0b5e3bb42818fa1209e28d44d189d1231628ca827d04f227945465e68c9ea28b325c6d4513d8092329ca69944729d22a64a2f4cada6ee28ca281c503195a14fc39e904f85a64fcc827913d2287517c4ed513d8a060b4c7fd93f2a09f29247fdc52d29ad32b68cb8cad1b513ef6a7589d89f4312e42f4869b29be1cbc304853f053a1cf2776c5af005e01fc03d858f15e60bbc289853f009630e4a6b91969ce328cc30f8a288b5f00bc03f807b0b6e16cc17590010a021cf2281c9a305c252a203fc2cf00fe00bc29f850309723e8439e8e7105163efc3978ffb1dda0f841ef85071b1e4e348b285f30b1e16dc00a817f0b5e0c8c7de8df88b5f0a2c603811f1cfd141e25c828b0e5e29bc02081270b5e16dc2838013017e0a9c73f4ffb851614fc25c85e90b8a17ac6c792bf0b6616dc09380131cfe3f1415294a09fbf17b47fd4e7fa7320c7a738c02f203601fe281807f1e4d2376191913c80ff0b3c7d088dd005e140c03f84b905161cbc73f8e71005e12e49c6807f05161cbc7d0948519c240347ef85f302fe06245fd903d0e6a115c2278fe58e3e1c5412782749fbf0e941d08f1a9cff247c738c58f1c6e32b64698bcd1a26173248fc5ed0bd600bc7ef804125f12376017850300fe0b3c46e8cad0b1e247c8cb4d578c3e28aa48fc91f1aae4acc6898d69974a1d926abcd130c5a3f844ca491f9362344c7f0407f89720a2c39782eb00fe247c0bf8c990bd64a5c62394ab1ad11c3e2f585ed115d140e0178f770a051c1e69780f11aad140e2818707232d140e167870f0e0e00bc25c850305162bcc177872f1cfe4e345fd819b0322545c2f98065074a0e8406a82af064639c478d858f1f7b1d1445d8f2d95d638da78dc4b91d5b470c2ba4e719466270c51d82d71ce139fe025851309720a2c6cd8c7b1a8232b42c785b30b6e1404756828b112639fc4244ead9fc252b273fc127017e081c6b44cad851631ec25c8d9b0e5e16bc769808301023cea537c2971d591c3e3c294668a071c1c1678e7f005e012c1768d9d05221bf425c8fcf1fca32b439e85d5190e144c2818f1b0a2203bc79d845b09fe06340cd81912a2e019421b841d0926035424182af0d8e1c3c19181e1034a3cb44fb8a2113ca28cc51683b30d06303c53785fc9e5b)))) (q (q (ReplayFast.packedGroup 6 0x15ec1f480110b762dd498689eb14621bc413787190d7a3d725bac0110b6a296c2c78b749137226c1f48f1f0b7616e42da801109663f249868a4513ae4ab4809913f07820f240828499272619e435e811d1146321c7d64fc987d2004444d85b509664b8c80991e3227e0f041e485bb0b723f242dc849927261af4302811d010604f414682b2a7271bc438c826f00d204748ff94c301054dd630e93e4a5c74b8c99953458c3a28b2999ca21265318a44f152e38c3a18d44f2489b8022226c95685bb002216e444d930d0b6a12cc7ef90131c8e0f047ee8082a5b7425430352ada01627aa88fc9eb0c3e28c2805ca311ebb187c513489b8966447c7238fdd1eba0f047ef889a9ebb0fa4259828b0e5e402c7ec85ff0de2113438c827117b5226e7ae889aa51b1874424528b8022404a932c27303c608bc38c4f9f852e00541019185063121de30e8a2887d300442da90111f3e425c2bb857907d221dc8f1919314b616bc533926517d206748f54877a326296c2d7873317d20b4c61d819d0e563dd430745af91562c7c94543e99f3e158484b85b907d2461496d43e98b6a16e41f490111f3e157c43b85bb0b5e3c240094f9f802216d42598f9f223e48068f1854709c947ce83d8a32a357188c5165167945e456631489e8a29f188c31d89e4a23f12cc2da8011260d3f267e488489f3f40442da801109663f7c8098e4707823f747cf801ea02712cc98350118022295a6d5cc2d1f4e50846d5500b8b7616e45ab80150be53f2631494fe9f5b1fec4e04f7d941e307c4e14f1f8f024e4a789c0d116cd3c261b693ef01053bfe24c87189cdb28e451386831489397631a8637133137de83784311f6601948044d6f9f1643fc5c3905896cf0a2c8ea833504420c7a0e2cf13148105ae259801b0532049c9fb80f71542137405f4011896605ac3c181c5002216d45b38e5d21b6321c67b4b67802216d486e853d038a12cca2d836b0bf60e8494641d99e3e44e2008c1c505d62cf40ec81c5002212cca6641d9838a05ac3c191ab002212cc0e2816b16ce0764a2a4b67838a12cc0088b6728a932be1b8877c96cf0714259873d16ce3abc14492e31b2e32625b3c4b3243a136c1ad4011838a05ac3bf84b300222d9c643828905d6341c2f58c9901a2469415781a10c064c641a14c8785262aba5b3c1c502d61dfc259836b05222d9c093936925fe44fc99f4b6786d639b20ecc5b90b7632ba008c1c509660a24175872f190e07640c2803f074a00440dd839b26322d5ca3b93a50ad92d5e2dc85bb002d00460df825900223cfc6ca877c83b30bac1448ad31e120b220e2c1c502d61e0c3bf81d90b6a14f45678a4d16ae363c0ec85b50a7a33825abc4b3234229bc4bf900283b307140b58783096607645ab8541078e41248a785b923f2049c2ba8e03249d2d5e0ec84b3038a3f7c0b587830efe0a2c397804b0bd6435ca59920101ee2d9a0ecc1d902d61e0c5ab497f896625fa5abd05519ed261e197848a92ff16e4379842b274e15d42f793ae92b7004c00b803a8ee7004c00b801e83b305ac3c1898702d61e0c7e441c58ee605ac3c1877f0966071429e945b1b1e245c0ec8c12922f17a482441d9a0aa245c77f8966838b07140ec85410ee605ac3c184b31d720f1c8a790490aee139c04491a90bd247e48ba94990ef907660e2905503b1249ea0b905883b305ac3c1877f16ad07160e2816b0f06447a0e2c16b0f06012c3b984b317d207643be82ef124e021c89a90f91b360712493c77d124e00b423d8575185a403a493cfad12de35ba0ecc4b305de249c043815f21f24cb40ec81c4924f46a41ba87a112fd1dce259816b0efe1e0c2c785b50eda40446fb85e9124e3ae43b989d91482270c50789ed0a42307c2468f7d0ba11dce0b587830b6a3c4c259877f0b1e1db48088df70bd2249c75c877302d61e0c2da8f1309661dfc2c785b90b761db48088df70bd2249c75c872f04f6256c194900b0cf248ec33881e526660d1c17e8809102e401a805c04b22b2401c16b881b1002307c86b92629bef402c4ec89c3141e148460f8df71009402e789900b202622f4a5789baa0173c4c805868d140a3bf44dc4773939627444d78773138d45664d889b5091a1494a3c514f8966150475c83c7209215dc02d8279080940460b5877f0f0616d42dc90109d933b2460f5011a022453c82a90e2a29f01245f484b30a823ae47e9857704f140468c18b5720aa40448ac50558a822bca808d1ad1832231c3d49007229d3c4e4df8a0b13aa3bf69ff900696af304c48b8eff1346281c4e889bb27fe32e248bc9bf13aa40145ab90068ee714841ea848d1b920c1e66f85d082d73164259816b25aa05ac259877314de468466394351dfa0a2c6cb8b89122e00b47e08013060e49b248bd1a1286a3c4c48b87749e271bcc9564917868a16d42dc885321fe2124009935d1532038400f826b0356536c1c24773990a3bf4652816b0966366c3b987790eee00b42dd86f513262124009935d002e41647c58f13003d1dce56f91a9096605ac6cd83e90ee617a448b894723ee47ca3b9c16b09661cdc3b9877523ae1bd490e837520224fc48fb815f09ba461a3b9c4b31b3616ec3b9837504a6415447f820f9dba083c33948ff91fe4cfc0415055a12e157c49384dd0ce61cac117940e9dfb2ecc0b58bb50b76) (q (ReplayFast.packedGroup 6 0x331c84b4d85811210ac807402b805600fc11184b314f60d6c2b79319267e138c7668f710a2603046c28b65279e366c0404b65802204945b2930c9b0b021c8d08128805700fc0158d850abe404484b857b0bd24e4473b8e4d0dea50da6c2c02b007e12cc98c8f71246a10940348cc7a2b2404261dc371223100ae01585bb0b7200fc00891a11b0a33ec5ab801323e500ae01f84b30af23dcc0159235084a4c6453e9358970f275c4e08b87141900ae0158cc6807f0044111939f255a00fc8089319096617149d090970aee068461d860f0bd6015c9d353a1896615bc97d93cea73f0f1c52b532b8f1a1de2982c477073a3eca97dd13502be1df295ec0650842020409452ad807e404498292bd04460f1c14590970aee068419a9201259e4ab48ea8f9f002e13749d452bd807e404411183c7260a0a2c259856d0ade3dc409292bd00ce0cd496792ad25f54af62c4844b257a3ede0cc8fb6a57b4c4c95e52cf86da4e5a7c9d17b1f2505ae111853b003205aa956c223078e47e461d520186de049478b403f844600442c785b520220f1c89d8a39147e00fc49b9201212e15e40d08a450cfa30ec84a8cbd06461ff43a3520184460f1c98c801109663dc499f9235212a3cea6b7c67d1186222c6d6403f802216d489d8a0d147e33ec51c822320220f1c259836d126e35bc1458f71267e00fc0609095148a28c4683867d0bbe1b244e08d451ebf0b5c7af4d458f962c7c443865303ca351418c51f39f0221226b7c5610aee425c111828b16ce3c4c19a8e7f09ba35ba89dc58f197535be2dd85b916ae00549d44b65a1fe214c16f8a6716ca3d7a01fc5b504460f1c99f8d9526323dc406085bb0b7244ec9678b230ee21cac2f685eb23fe2e5c01f82d11add464e7e28f9ea0270a2c97f4fc9a6b23c2c8484e23873a36ca6fdc43f0b952dd651d85d914512936024840887d3281c7af89ba84470fa452686e92026088c2f4869b0176388c33886090e32092442d422387d22dd452686e923e600446fd83e916ea29343749013232615ec84b8577186e088c7e4930ca3270fa45ba9193202737ec5ba83e9002243948d0897f20263bfe978930c9bf72dd41f48fad0dd237ec8f98eff0bd21a6c05d8c212a3635ec304867125c24cb4934885aa3e712cc04491cb0af6425c2bb8c371cae126438c821f0452089c5438cbd01013bfe7d68dfb07d21ba45ba91930af6425c61b8eff0447395c259808b08564cac04286731b76034442d82229dff3eb46fd8eff2495472e1ad856d0ade109408c8c3724653bfe1f486e916ea3bfc3be519389660d6c90e93ce9dff12cc8eb824d243a4fc42bd8577186e3bfa8c6c9e50c6a28828b3c2730e3137ee00883e916ea1ba4872897f00ce1a8424c871904e637ec3be51598bd230ea4bfc6f308562b1c4bf514b93a247cc4dd50138af21aac19d875a895717842554b7580220fa42dc8a4d0dd22dd467d8a3113d618b430f89a9144e09c42f4869b1c461c62780d14f0c5218ac2f4869b165e266276bc673043e1c62526c0111f5a464a015c76d0ee215e42dd84b32342472c5378b5700561cbc8a5856b0d5219cc2b9830f0eb5226e0cd81dc8b5f188c8ac43e99dae00442d7889b13d60fa4526944f27423c0484b84db20163d760d086b10c1d3c06259856d0ade3a64288884f02ba02d48ba8f011f4e353416182c5055d293676b80110b5e226c51889eb07d2293480990970aee459c7ae5013896615b42b78aa11d320494288884f1e0243b276bc0110b5e226c8c989eb146228345228ed713ae48042bd9097255a1af40d0860f23c6404c40d9007231a2702809c9d714622004809918da3d618b44d45013983e270276bc5af0022464c51889eb07d23b5c84b861f144e546c98290949daf16bc008919307d212cc2b6856f023e3b5c809489b8b5e0fa400894410f02464a2d7c5af07d24e7ca27889b0a2615e400893a1275e46329d0c78d28754e7e2d7828b113615dc7e28579212e0fa40088a4d1d5a338426e9329a3aa4e84157516789664f2c7ef939f112617ac1e08c3a9d5b0dac9944a5b9a9a1c243bc4a4d802212cc3c68c0d149a1de41b58be7158211ec75645af87d2459c0088a5b113615e42d793a5275f4ebc46093b596a6322a9d9c2730336078a9d7c577212e15ec25992150e8a546c0d085ed0bd60c8c9d3ccbd28f94e9644d8579231916be52d85af1915459e44d8577212e00448b384e105163f1495191d5055e0dac9d0c19b05e14e7e0938ab3293215d42378719043e08a43c851678022226c2bc83e922ce4e7c9e593d10c1d4e7e52d9399991622ac58f9247229e4e4e5168c0f14414ca615b829121da3c5c37886ef024a214a945c61f1445459e008889b0af20fa4259878d22ce0a2c52b9305181a1cbc5f391f914ad459e1f4877891370fa4259856d0ade3a6444d8fad22ce144405a815d2006213c78092fd21da4f3c6438edca2cf459c900c0110966480494551679f5a12cc1f4856f0ada047c9458ed789663b748e692b70d7a3b5a8a7c61d26513eb68a79166913712cc1f4856d1d3215bc44d86f11f5a14446a68371109d3f261378efe9137022c1f4801111361e34a1387749f5b004425983e90ada022c64d93069137022c25983e90ada326c2b780111ee604ec0578a57164647fc30343e98b72226c2bb8499212e) (ReplayFast.packedGroup 6 0x1cbc0de9094844716d485e85b50022293c2c78a5d0942088c517862b134e543c25089bf14ce22a45c58c6c8447188c31e89a32a1e26ec16c8733166e22a20dec127172a2cd43c6909a836f097c8e3416b95221584558403f8e5a15a455d919880570e6c1e7401186ea425c015816b0dd215ec61b8e5726f206f41119361096600440409233051e034405f81630ef9004601f8223005605ac374801106ea425c2bd8c3707d2395c9bc81b71e3e4c3400990031326256c82c8041164e2ba4460893b16a61ccc16982e327664d7201fc223005605ac3748375212e15ec61b83e91cae4de40db81bd26c23c7c978803f04ba256c02084e109ba102a1f4c49508563b5a1bac4b302d606f401586e9239606dc53d8adb002a0d6c008930d20060104574893b1e3e0b9439988ab163e4f34259822302d606f401586e9239606dc56d8a7b002a0d6c008930d20060104574893b0ade4d848728b65018209720dbc1bd044600ac0b593610dd212cc0438caf06ea15ec84b8c37036e4de49c5826f26f61cac2b3871901060fa4068947087d314ec284850b07ee4c521bac1bd005605ac37491a1010e088c9b084b306b615bc8ba93cf09ca0dd408e8d9b0105089e30e89ce837b16ec2dc85b50b1e004411181bd19f62d5c00980151b6624ec00a895b10920b9439988b3179a17442428409078e4dd20dec16b005606f42598223002205ac01593610dd2366c11383c70772020c068894709ca10041ba811d0ae61984875901086eb30dc034826f1b95089e2598d9b234216d427488ff1c4648d20ded0970abe4e2a0dbcc3724cd05ae0de8223005612cc0db857b212e15dc0b583c70772138412e82270512341c4bf946b06ea48fc37785f320de45e478243758056088c2598caf0efa1c648ed849518a5089e0de81b7212e15dc111816b09c20974008802b1e3e0f1c113425d805600441458fc51d5a4ca20b5c1b7212e15ec015816b0d7a37220b5c16b044606dc2bb90970af606f401584b304ba341c1ba86f10dde314c1b987790e1a0fa44b5805a87d3101420484dd0092066c8f543758aee15ec0158223096632bc3be837318a64cbc2bd84b3283e12542bb9097201e04a4a3e9305198e065420484dd23d6012212ec01100563c7c0b581bd044f30ec49b825d1d9105ae11181b70aee425c0de801100563c7c1458fc51d5a4804967816b187624dc1f483750dde089a1f4d3cb1b91089e49b828b1f8a4b3c1ba849507d247544bf82270e310fa649b80c109ba103c024924304e60b4c38c867907d2322c3e543e9915622cc58f8b630e824f6a1bad19310a6005c986899327ca227c5338b21181d06de0de8223096615b42b781b7078e326c044808b07d2478c9228c2d06ea469c7d382891a0e05fc15943e9802212cc11181bd0ada06dc64d903b126e00ac78f83c7247e0f0c14591cd256e43b47e2819505660ab406083e8836f12cc11181bd0ade15b4008802b1e3e4cfc98c84e31ee23b3428980c10f7606dc37886ef16ca4fc45c38f3b0bda17ac95e937c970f2e1c1448d0705a20e940c285f2836f06f40db93f10ef906de1118ecd26324cfc25981bd0ade15b40158125036e3cec8fc85ed0bd647fc02d895b29ee4df20dbc1bd21da0a2c7b880c10966138c28982231d9a4c642b6801100563c7c0db8495083a11dc20480691f8a012492183e985a60fa43e5ca39144e291450689c11ebe4d1c3e543e987d21cca0dbc4b30ade049400881b706da39320dbc4b30ade049414582231d9a4cfc2b6802b002239347c981b71f8a012424b93ad081139369f28e1da51a4c320dbc28b22f63e4c13881b726863f124b5c53b12d53656982857482d700ac78f8223096605ac6ca4db5841a237a6cacab3024e331c2ba4d4586de1df2663c495249d30ee111853b1b1d097664588ab11522c7c5409215198d07de1b6877c837b0044111802b037a16e42dd801303ee097461d801900363c241e385b50b1e3c7c8094c3b84460f1c997425d837a088c0fb913f078e30b20fbc1bd03ee0a3c99f80d1212e25fc6e441f7837a16d4259828f267e03442b080bf265e36d20dec5bb0b72088c0088c3b078e09741118c3b07860ee41e385bb0b7216d42c7802b1e3e004437880832326351484b826f03ee06f48094d458b7216ec11183c30772020c8c991e3051a16d4008913f1b2a44647d392311c9a0aba61dc5bb0b7200ac111931918762d5c00a804112b6102424b80691eba35126e4c1a10c1d35162dc85bb109200449ba8cfa98774c640158223187647fc35e8b8e9877088c2da8d95002224dc2dc858f00563c7c2598d451b92404c1448d0706e20b2c61d805b05a6012420484851c3a1ccc52285cb19824852809ccbb1d93275c5228a0d13823b2490a4dc986da404a6a2cf71018216d46ca8011126e163c0158f1f0966351491a8b871a0e44641d28082970f4dbc5c38c8b05ca22ac4598b1f16c64f4c9ed93d528453516060836d051632ac6a282cb05a20a9c12883189a8b456451c8a45141a39b44e08a311ebe1f246a28b8b0c2637228accc8b05ca0fa64598b6327ba18741f4425da49633ea0dec371037a097288cc371037a0a4c16850119bda378a70ece1d11653df613892c89c9b0644178402b8022088c9cf802a998f3df44ec497f80ae424201fc97f25e2004a015c03f0056))) (q (q (ReplayFast.packedGroup 6 0x322c10983e9007e1bc4008802903f62d946a6824d01162bc46578345155222ac58f8257185a22a45408b270972021c04589c31c5609f416c82bb01ae2ba428585b507ca0ffc0cf81dc955322cc5e688ab163e27643a0867915521c62616c03f01162bc48a58aab007e022c578914b11562c7c90a8876967323d44b689ff139227e44d9832914ce09f416c88ab11524d343e7880b15021a2434582ff16720aea5bac08b1bee44640414b65949e42f43788caf115907ee1f4803f0b76084c0fd8a5692b700442a4944e8427022c043803f12b6084c1b88caf12de410c52b91ff266d084e01f808b07d2256c57884b9046a021c0088b6513f625344868a2f13aa28dc4df925f0bbe09f416c8a670c5622ac45488b51016215c54087a9266a0aec0d780d71c822ba43f885b51f660414109826d07092d9601f808b07d2256c5788b6514ce41b25b2c3e912b600fc52b862313a24a544548a811156202c25c8087011626ec13e82d90576035c57485b51f6604148ba82ff225e0c8c31e872b21f60aca2dac01b0b692bc625c80110a2614cc8b7850b07be37da4adc02921790fa601f836d12b60fa41b6803f265523ee378878c87d300fc2dd91a101160fa401f80290b76430401f85bb234200a4503808b07d312e455988fb14ad07de548931283270f7c0304029846a00fc008854b09da07dc0148a31008e46841b6895b032509760cc951680b3291451c85df094226244a88911144e39b4607901911820a0413f8bab15b203943de895f00b1064e5228a39131225442768a3f07d2455c5b8867d0b321674461879f111620ec7b48dac805313b400881f7149e00fc0c98b6516ea00a43788caf15e209745c3d03919152a9634d85e9154909763788caf22961bf4276823511da24b44b289af04ba299c2cc859d11561ef457a8d2707522e1c61089d2970f299c4558af51a4e12842ef889f113a0eac4b14af193b2270c16c8f6d11522a0460f40a7814e084a014c03f03ee30b4008803f03ee064c5b284ed149e2e1c043808b181a25bc127862313aa00a4399862b05a62bc44d34b8789da2e1c616c6f518192e1e5178a4f010e022c55888c116a61ccc31e82d3134630344b7824f15e12dd652e86f1195e15a25b2c03f032613b400881f7149e295c3788caf16af452c43b861d166f273c4dc832905b20d1c5ac47e58fca1dec555c61d23a21cca4b5c0110acd064e01f836d12b6064a44fca6711662f344558b1f15ea0b6465d8f590b321674140827f14e61e4c3a28cdd075a0cbc9ce477b913e2aaa0c9c03f03ee46841b6936912d6295c8ff8b370c4618ac4d381930f1a1dec1458b2f033e0954820831900ae47343054b3795622b6e4608abb96a63232558ca2f280e28ca555d393146525ae01f836d002229744adc6f10ef923fe547819d00d103962ce80e48fcb22ac4548b1f242a2dd49fd41f7807e16ec0fb45b9807e16ec52b41f78b7213b4008803f03ee011c52b81fb0fca27546468029946e28bc2ef808701160044455802927f907ee043808b0dea17a43518d7b247607ec88192692332389a3f2c01109da16e40fb804714ae188c2508235120a251451689d10c7618f44f289a3292a067ca7a927113760b6417d8f6c805332bc1b8828912de00a217dc8a9150222ac16c834704fa201c15d885701c617942f387930fca18f40da402980520b442608d1480530a2401441f7811600fc8d0836d11fe28c451f8a5703ee09545ca91ff0c4a189c4f582fb135123fe1b691a1011600fc52b81f704aa2e5447dd1ff11f616bc311862b05f6269a47dca2f0c7618f44f282fb134516e601f85b90b771bc455545b9802235e21bfce0322490bee71f92c284270c941bf821305f516d625f839d201d00fe008802f0b7616e401f8b570b6a43fc00894fd0b1e33ec47f899311f6214c742905891f70044a7e88490a2a005400980410076299c45588a911662bd45c58bcd1a4e4b1c2e583a911f653fa47fc03f0b7216ec42488ff19f524ee57c935c91ff16e42dd801516ae004c31188e3003d05ae31189d0807f00442c785b5007e46840b548ada7823dfc4da489f9efe26ea12ec92d12ca27444d78a67115622cc12e8af5179a0f641ea8d271ec2172c3cf8dfb1e5515a64ff89c913660ca492e82d9169e299a2afcb2713850fa651c8a4513fa28345278a3f22ae19f45b886251182230c5d5888b1d8236b430d83d91045088e9fe89d4807f0044017803e82d732ec023403f8b6a004401f855f008d00fe1f483ed0b6a00fc0088a4f0dfa08d42c7816b0ad225444c48a39141a28c44fe8a450942088c5138c0f118223143338bab179a379476085cb1ec20f6453f4569807e0fa42da8569140e088c3e5c61d140915a6008803f02d60fa42da8a4f0b1e088c6458567046a22ac45488b3163e2e2c5e68ec1248e4e4c1ec8b1f15ea187466e8d270e8a3d846fd832f1dd9159e4fb861d13e9088e11185bb0b7247fc7bc951b2326545a1f4c0110b6a293c2c783e90ace283451889eb17464b1a2b3c0110b6a157e527858f115a293c64543e980220fa20b5c36d02d6429a1f4cd7f13f90dd677789c884bb22ac4548b1f17163b049e042238de20db40938b95167e09247e284970e32015c2258fdc807f0044017803e837b320c4ca403f8b7616d40088223008e0db401f8a570516) (ReplayFast.packedGroup 6 0x50a474f400b875e002c3c9883b14e63da40f786db15791c3e2d88c8d007e00a4039801103a216c45078d4b13260dcc3bc877d0e12293c4558af50e1e0ea4632470fa48e183c3038199033e17ac45281bf222116c6039859d0022293c4ff8b87139116760e882b700e600a401f90ed06d60a443bc878d0dde214c99281250ee60c8419b817b030206245478c81046f0ba46f641d1802201cc527854b03a216d48a5859d046e26f483d89d2846f16d452785b10fca452c11b859c8bcb067c3074237846e2e1c4d7423794ce08dc4558e8d125916c64e4925d167116764ff89d9147617944e141d18022293c03981d10b3a00a43ae854b0e1e23e44b88a0f136a282453382d9115622cc45a8b1f179a1ea43a28cdd0e820a2c191832f0cf21a2402a88650ee643fc22d86ef0ef616c465d477b9846244c2e94773824a0dbc18d470f8022293c03981d10b3a00fc387877b0ee6270c458896385b6257e4558c8a916300443948f83113f17b49f147738022293c03981d10b3a1c3c3bd84a1002216742a582d91eda22ac4548af5171606a444f8d2716020ea40608237145a18ac4d2819f0c1e166635791d4846f0b647b688b3179a4e0c25088a9171603944558af51a4e2cac45a87a9163e1d1466e8741065e1a2465d80550f62166441d8a731ed20d3c3b982370baa0b6a44fc2d91eda22a4540803f147628cc44f895f068a2d944c685df05b23db44548b8b09420394458495f8dde1df2458cf6d11562bd459588a9171612847ac879504fe257c615489f805200fc4c99325024a0dbc14b85ed06420c6c658817b028e2a3a3bdc77b113e22b630e89b8913f1dec65582d91eda22ac45888a915ea2c7c43e8a8117162cac0d489630c52187451189790e8a227c66e8741065e22b24b1c8770ef51c3e008803f13ee27fc4d98a6711562c7c4b5862b0c52266c4ee870f092a1bbc3a08679165e1c6439491f90bda09cc97b470f805200fc008907d29fa4da499281250e1e4b9a47dc7450e823d841978f4c8b3b27ec4c2894d121a282c51b89bf145e29042ef8a6705b232ec7ac88ab116222a42cc859d050209fc57a8b1f10fa2a043a28cdd0e820cbc73788ad8d121ecc0d8834f0db623ea3ebcb1f15ea12846f28f35075e1ecc4b18a9c846f22d43d488ab110e196411b83848ee70b641eec23d070907460088073149e1bf431189bb1efe2ac2039c029007e004403987731462011c0e890ed0522088c51f847b0c4e189452b89a913d615c41ee87291c7d1dce03988ad0fae004401f8773155a18ac52b8aab134d238e174941525fa06440dc92711f5e076a3b9c03f0052238c3b990b296eb43b41b58ac986ca1bda555d495282a2aaa456c0730c4622b2555d49505d2067c2dd8ac8915b1bf431d863d14ae27944d194950b77067ca7a92708ae31cbc2dd857485f708841064073802201cc023857105f628fa30bd435287915c603989c105ae01cc2b889c08b77049c8fc45718dfa00440238a31141a293c2b888590fa2189c4d48a57033e22b448745718dfa00444fe84a11462189c52b89a9033e243c06094ab01c23d7c59a84f50f920d1430b93c484471bdc6a2930c80e701cc11188e3146d088e039822311c6282a111c0730ae2088c47189be844716ec3eb82d90bbe00447b688ab11c6088a3ebc8e3145d17962ef827d05b23d622b8c0730ae20bec4df457185b201cc2f285df0022293c2dd8f6d115622a457a8a81171606a4315862905f627a44d387d70ae22aac1a28b658362038415f4aab8bca18a43158f6d11522e2c12184a101ca22ac57a8b2b150222c443e898513d2269c3de8571068a23ec30b8c2a91f7186415c83d712c515c652b8029007e15c485947d78942184c61545e585f628ba2ddc01111c627ea17dc7811ea101ce03991aa84870f642dd40738022293c2a588fb21763a542508623120a25144e889bb252a09f416c8f591eda17942f388ab115222d417d8af510162a043d4807303de090c7a5830501c61f5c08948fba1761bf40088a4f05160ce452b86230c7a297453089bb13463db40cf88b3121e2d8c456c0c11ebd15c63be847b07ba2a4463292eb07524a221eecaa10ae247e41ee811f16451dce1b99179222e468a0d4c039006a06a449c45bb8b323b022dcc9d3068e26f21ffd2d1137107ee1b791850ee507de060890e805300440178029007e07dc1b881fb0052291401f81f706da0fa64eb8b27118e1ea4127d007138107de3bc88fb0ef900a60fd81f7007e16ec0148a0d09720044043808b049e32bc1b886f512de410c8078b751c06326c1ce85090a92102487a8048849f00a40fd8a0d049e1bd46a685b90bd21a8c8be424f83f607dc01f85bb147e00a450684b9010e022c52b8a312322064c6fb8fb315d2142c1fc912f212a047459182138c1e067c8b941938036064a0fbc03f03f600a41b6877d049e095451891a1141a12e40458ab30b7628fc52b862713523f7c45181f706761ae4a1c41fb805200fc00883e903f6084c37a8caf07fe16d46a694f9115a14ac2b34aa98a562722456c21307fe1bd4008802907d207ec01f8caf0b6a3534a7c914b155622ac58f803f07d207ec10986f5195e452c4568b2710ed22b601f86f5195e089c8a545b5949e22b21ffc03f04261bd40fd8c0c842700440fd83e90052022c01f8b6515e2)) (q (ReplayFast.packedGroup 6 0x4a6078803f0016010c8398d4d0ef607ec25c8c0d0876004404480291b8a201c5748e17221a0b0c20e846f12b6102402481290ade403483f858d0d8605144324129809245d47d381291e62219638c81d50569201e8398d4d0972303421d808908ee4cbc80747e587c2256a3bdc03f0016010c32180f18086002c01f80f121da1bbc2b8c57114ad03c60fd8043007e03c43bd87d78de602ec606477b801600fc07881fb00861c3c6a687790ee71bbc3c6470f897200fc94c8fdf084e1672078c1fb0086002c00880f10de610ac592802d218e2b1c08f8127062a0214386cc37150d03c600584b90e1a2ba40218089271a03c2386c01103f6010c00583e10a664e622cec03f00224f8c04241fb8086002c25c803f0b3a07ec2b890730eea1c3421585e91d791c3601f800b008616740fd85710972321c04480290e1a2f54886841d084e4df2386c03f0016010c2ce84b9155a00441f0847707c615b47598be88ae312e4876829108f615c20fdc043001600fc0fd8643a0e646a46a641fb8b3a010c005803f011212e47ef85b515d207ec0c9806124b2213c5508a910afa2d9a0fdc00b007e07ea2dac4b908fe11dc94c8d4c8b3b010c01f8aad14ad15a69c6806083f700442a48ce081c70dcc0724043801600fc25c802905b6010c07180e525e200440af856f0aea10942c6814502be058c8c391d7097247da071c03f0052002c02181fb294600fc12e8043807e00a400584b905b613bc6a687790dee1c2402180ef15d2142c071855f07be0fe47d9911d0c1e048ca2c82d081c7002c01f802909720b6c02180ef15d2142c008854907be3ecc0918041222a37b2021c00b007e00a425c82db09de35343bc86f70e1a090c0088af101c6385c5858509247e035c2a482e519161024459804316c60402071c03f001600a425c82db09de038c3bc8d4d0dee090c578870916ae15a41ef8fb302461714020456996ae157e2688b990c0d13be25c816302be365457442db80264b5a0fdc4b926961aac100833b0f222a1c0fd8d591125090e00584b9005200fc55992d7024a4c9400e8fb283f70dbc8c280171125038e0058029007e029e5648d4c801700440fd804703f6002c014803f05b6029c379802d0eea475c071878d23ba10ec3948242887710ac37980111b0a29ec2ba900d023a30dc829424388561bcc044867726724fb442d84c123da10ea071c0a7001607ec8d4802c814f00fc014800b014e0b6c0fd80e5068a475c8bc837313264164009832916b20a241698c98814f002c071801105b607ec52785b50022452c2a585690bd2258c4ec89c305be029a071c03f0052002c07182db01ca0dcc92540e58efa3e443bc40e380220b6c0fd854b149e16d48a58569044e029c16c88ac814f128439988ab115222d457a8b1f10162a045c587a91656157c0d4824301ca09f41a3880726be3d2c15d81b1035e29cc07187d5014e39ba21dd23122d50b6e00581fb29460b6a0fdc00b005200fc00881fb03a23bfc379842b158e46748cf8575201a047c09380690c86228a0e8c1d1261a01ec1b7859d1a8907ee0058029007e004427785b103f610ec379842b158e46748cf8575201a047c0938069116e190e2f78a968b630adc1b5802d123e214a0fdc4ef001600fc0fd86f308563034563919d267215d439581271da507ee2d8836f002213bc014800b149e3e2c42486430c4607ea321c36f1326004483e8a6711562bd469383a905b20d1445a87a91e9622a45408013002a005c40a803100421f5c610926c8b6313bc01f93690016247c0148fc1005a1df400b80150dd23e020e8c6f303a21dd22cec125256216740408669172913be01f800b09de0b6c6e785e90ede16766308ab489df00fc00582db0efa17a435190770ce24dac74d42db807e002c12ed3c914ad07462158ac7233a467c9a5874d040219ca039c62b13390166315899a801701cc01f8011001628c40238059138243b41b587790f1a1bbc16d40598022293c00589fd007e00a40398a0d03a2214451882431472011c43c88690ffe29144c489511222152c02c85f509de23044618667111631941d4859d147e16c4a8d86070c161abc12e45b180221ca444f90948b3b189433e901c89df177c3a2874119ba2dc447d832f0d120d3c0d886db0f62186441f888307aa123c32185cb05aa13bc15f40599472177c52284a112a224445138059181e1b6c46088c30cce2b644458c65106e3da456242db8516291451c8029007e4c34992812506de1dcc1908323066e07940bd81890e8a230ca1a877d11161e343639205151e39b20e8ca45002227f457a8b1f18ae31943a28741164e03041d483230cf239b44eb828b05661dcc0cc81a1261a467497b92da801701cc2ce85b100162b6c9e0400b8b6232342d8800b0b3a01cc0e88011149e22ac3878011163e48541448af5005200fc9438f5318ca1d143a086ef01820ea4191867905b61df4a14877b055e1ca48fc82c3201a02fc13a811d0e32124c2c6470f963e4854014803f05b61ca42f585ed1f664ef409193cc801716c464681d10a9601cc00885b1141e16744ec870f08b628ec51985df0942293c45588b315ea221c42b8bcd050a0a0c005477b8ef61ca48fc856f0ada047420e86bd1b9201a23bdcd070c1606648ce400b92aa24544c68f5318ca3d84060800b1452) (ReplayFast.packedGroup 6 0x2ac2535caf315b6459429e84b114d653c2657c4e708a63422535d0490bd617b41e38a6b11492b6e507852115b5326616c8c8898c30a248444c53819213222edc5db0ec130ee1a28c30985730ac50c4c2d933e30ae3138a14981b1cac7e291d50b120c7c73f86631ae12f560cf860524812f4e22982b323da13842c3496b939625ac40088cf17052e664e28a111402276c28d8c82972b329c7df8e5a970f428c2724b75882a1b643284b6992ea002c4c84007800e028c9fa81f508ce106a111c59b0b22271400589b6841712c44a385c50e5e2dbc69783c10416088a5b2c5950ec12d5e4b1800b12b52ce62908f18965b018c2c54b2b9492165450e4b0b8ffa4782578ca111fc226d2574c345167d2b6e79089c29593248c05690f0956b26ac4e18a1d13da283c441804501c23bda3e4c7c915d63a0a559c8cf119a234c46a8667163e2f343d487c319ba1d042e685d327060e14220821b0b2a167c2d087af127a3f6c4cf4ab1938627fc5248a1d155f14b42ca8ba51d052aae2cd8b8315ba3b0254ece67001616d254bcfd113852a3e18f831902be239a53fc345063229ea49dc9b313e2280468689f311de2b743b145b5927616d44f84a7b9cca4bbc91e4a5b9b8e270a4b5cdd923d20afa4b1cdaf1491256e5098a1d0d06285a49fc353136d24ee2da8d3c922b4bbc6ec48fb811609d2471c9c513863a244d7409b8136040a45bc763119e234c3338bcd099e2dcc4f948b18b2a26da451c81715d6206c4008da91c7a420a450cceb247a1d8a44fc29725b1220e07085210535219650084a3005e287a403c78919491f960d080688faf320c4e247918bce215a3bdc05721a11c3e0b285c28e1b01a45918d3a8d871cac39683a68d63283c5e28a1c8b931f2c50345c38b86002c2e446438b7a142230bc4c90b6b128c2508a028b63286414d8a0a8b3b28cc514861d1489163613183491dc115a60528137150513be06984ef0a820f1c5e9894b03321632277c9ef0ad213bc37c8e811359163625a84b7114113be2b484ef01a6018c5968729296e3c9a277c56913de034c03285130a7a16344e2942905d626b415784ef05c201147858fc51bb629244ed85cd10d621c43e687a9020232d45eb458d8b1a13145ef80e105ae144c2b489ef00c6019425984ef05de26b402281010f922a0460f89db17123f7ca8b44ef8ad24c6406982b10c0a13ba2c6c4c517be14f42898a1f1bb615c62548c728ad31314396828921d227141e093191296287c2898bdf058b12a416244ef8ae228d4277858d05d615a22c6c72b0e52034c89682af0c0643ba2b8cb8f0a820f1c394894a8ad328d44f7804b0abf435c79144ef93de2cbc79144278946287a20ecb4b21b614fc0178a011422318c50f43e985160abc7e380d3045e01a2162c4ed1bb631ca12ecb690e121d6a121c4c5005d088e3968e78830f1db43b78168816f142428685bd0b7e02dc01e90030dea061a105c5e91cee18340d081990416112403441fba812440a0e8d3e91469055646782d902a9052e500946d1455048e350893f0e2d038e0d08608814f400c27d893a80c322749ca40438d121a2c3d9403f86d61de2016c7ef106e4e22008c6f127b1002e008802f001500a68f68c068017002c01f80a70246018401484b90022022401686f308562c9453d8d85023a40342c693f920a500a60918043014e00a401f930d01c6010c0538a4500c20fa2091c043014e291403089d7001600a401f812320e635341a2814b15d2385c2138643164e0ca488682c3058e231c45187a917ae0e0c170825f135206440ed41cd9ade2dc20a5c00b007e01843f28123808628e400889fd001612e4014803f261a13bc6a686c7039a270429680ef15d2142c51886f70dfa296c0a58a270abe0f7c1fc8fb3223a183c09194591775052e00880a70086291403089d7164e23145e688c311160ca40a5898912a2002c25c803f0c3e2b0c56281ef082215b42ba900d023201a42e9843708ba29fa0e6c043014e291403089d70253480c59340a7814e018401f94a304b9029e02180610022002c25c8029007e029c0448aad20e635343ba864302522ba45ea910d058a109c451895b155e0dfc471804882532ab451f8a3107c2463a053c043001600a401f930d09de029a030c043001600a401f806106d643b43bc81290ee600fc01480610016010c09485b1048504a60e881cd0ae22dd2030c043005200fc094806103f61f5c77f41fb80c204a400581fb04861bbc3878d4c83f704a400584b9007e30340fd808908f611fc11141fb807e303401486f680c304a4021800b005200440308eff0de610ac592802d218e2b1c08f8127062a1c3445140618086289c094800b097200fc121808903f628c430f89eb0326018400c859c83f7289c1f0911e8253010c00584b9005200fc0e881cd02523f7c0fd85b515d215a420e842721624df492c8791024e2d9c1064569897216d404482238aea049c03041fb807e00a402181cd03a2088a0e6c7810c2d04a60e88a27097204a42b4836f024a2cd2094ca3f03a2088c31883e113d503c60928fb28087002c25c803f008607ec07890731a9a1dec6068129039a2ba49808cf488771ac438c41cd807e41cc25c8089005200441f0847707c611c4807856d0aea41bc8ee900d17e2047435e87190c1e09d40e981cd0599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8845b38a8f020a04841be808b085e19cc0fe849b143203544df44fb8a4231ca24dcd87119a235441087a9219a267c254855483fb285c4de80d58a4215c2053d153142a2e9446d402990921e143bf828b067200a45cb80a7005e07f440a82ad055e030406a94ab00ca34dc18f8b3f0cc6197c1048665188e0d1427d88a506d244f42fd84bb073e454c2e08483090a126c20e8a35142a27dc4538a06883b376c5e388af14022e8420e48b78cce315a457c8af143227ec453c8a711b522be368861b0ed227d450988a791a62f3463148a5868a00bc39784bb10da2f1c1c5c86d1bb616d48a9838b10df31cc4e2438b871627cc4fd89b31a1a1b44167438b99da26dc1c588da90db21b451a4815909207f4053802f00522e5c3c2877f05160ce417782eb1f7e1cd440a82b3180e52ac03280631a6e0c7c60682090e5e13ec25d83991dbe2f72436ca0713ee33b44dd481585160ce41178c470346334c18f8a8f05b600740bf815f00ca34dc1be8677011610ba0fec84905160ce440a82af0e6a07f240ac029172e1ae4351833905161be4053802f0cf221243c2877f018252ac18f8b3f275607941a285ed0332182c1d484511e4a484c3b188cd110e4814904922888a328d44fb92130a5a22da0fec33905161be40248029172e21243c2890f0332181430084fb0e5e0e7c2058be8814f00a45cb88490672029c59186b701a60fa448787350c0a13aa053c1fd00522e5c424878505160ce440a886d10de029c03486bf01a608247cb40a788aa114496f80a7248121be4248b970f0a21bc35f845525be029c5ee486f94fa1aa40698c3c90db21243c288bf05160ce439a8541055a0fa4025817b188e1aa4106825103c1205642481fd00522e5c3c2877f05160ce4669831f068a057c40a82af07d23d5c354844b08aa12cc2b68fb525be163c28985411c0248344338f8510bb28bc47289e4902b0a2c18f815f05d63efc39a837d0116520c2c484b5096212cc7e98f570ea613aa2c4c4e309ca11542c441fd80522e5c42487850d721aec67b402990921e143bf828b06721d344318f9b005234942c186bb0b0208840fe8049055a0acc5e984fb05d61cd426b88150c1e1cbc04483a104f2101c5ed4029805205ec11084fb10ba214c2f5886d0c0d217627d80d500d23e5c22994c490930ce43ac885d1092218e2bc802e90bb0ce43ab875908ae0084145801910a634d40348f11015e424a429c063028a3e5a424c3390eae1d6422b802105163e6c1128d2500d200a40a2817b1f2d2056145812b1cfe0df459f44fb810a020c040801e85b70a2c19c82da88cf27cc7308a0285b742e466940a785160ce4177916924860abc1f480d101a61aa4788812b010e057c1068cd28077374c89c403195d6203c7b7402185160ce43ab875915c22c8c35c813f23da06649d540178a6a174a00ac8490027004c9ae801f0c564c32009c01f261a262c43188b50f5221bc9f2819f0062005400b8013004200ec27d81dd04be0e12018c1c7003e4c3400b801500260b6405388a680432174885800b12ee007c986898b002e00540098815004200c41a2890b1326218c4558af5163e208416d88af09461d1466e93bb0e82131c191832f10a6110c59f87af069e0d4408287b903ea119c9fa42db803e4c3445290ff214644ec16d490b90ba442c49383450016242a493c1c7124d22961a2885d2216002c0e38017002a004c57c88a51216249e05389269217005c00a801319f62cd4485812b027e2e5a57cd00309f633d457c892699eb2174885834510a60d3c1a88cf499f70054009828b262204ac03183371abd33d600f930d10ba442c4c5886311522e2c4558821163e002c4bb84a9002a005c0098815004200c442485a30f7233d4191832f06622cfc3d781050ab210f43a04cf5803e4c344c58b1d10c5338e25485a50aa613c41c9841a90bb007c986898b10c621744598bcd13161732658c33929c1217600b80150026163c2cd859510b921be00f8e1c8a0729f43ad42cf91de1694707404189521694671401f803e002c4bb8015002e004c28190ff0b2212a44c5900309f631cc658401f802a004c00b886f003e442c42486d10a06442c16794ff21fe166c4c58761119e2eaca85804118da3e2a020c50321fe21bc00a80170026010401d84a122da22ba658cad3114d140e281853f29fe0b3e00a8017002621bc1674503802a005c009804110de00ec89c850290df005c00a801310de32c467a486f90de53fca858f8b21fe33ec8698b39221533eea858f8b21fe005400b8013131622bc2508ced2216002c670897699eb21bca7f8015002e004c02090030a7e00bc2878bbd0b8d33b60708ced1ce92ce62cd8b3899c316446394cc78946324c741486f802e00540098cc7255621ba663c015002e004ca85803b1092514c8ad4cb18a7a12c4697498b8a26005400b8013008200ec424898b261a18743148cb0931721242898015002e004c020803b1316007c312913929fd262e2898015002e004c020803b200614d4a7f8cc713162b5429090fe998f14d4a7f8513002a005c00980410076102c80183c7177a00bc45785c70a2a143c87f4cb1a7ca53fc20583c70a5622ba431c017002a004c01d84fb0e660b4c171884910c618740ef819f27c9224e3568c4c90bb43fc42e84b9112529ae5358ab1805e) (q (ReplayFast.packedGroup 6 0x33466c4e2f898617120dec997133e16440de4e2786822c8a70ac7551c2a1d5a711c28d051e02025e9cbd30eb5387600585869c2f0a3c06682b29c2703340404e0f8d72038a701c4c31fbd38063bf8df78ef21ddc89a8de78902170a6ebcaeb23dd373e2ca8b7c9b9312f45b74dc7819a046c0ac8b3e9b8b30e439e860b0806012a6d7c5911905365679e8cfa85330a640404d878c0613a248bc541122d0b1650f85210589361608081030142032a376c6eb0dda00526bcc9bf1416038428d88a681d702240754d758a7e12f42854d7185160c7a586c27d1e3a3762283ca470c3a28d2233c7290ce211ec33a4085810a0a2c04582071cfe0c641b3825b109e119c15982af1ade29bc397850703462c342f7853d00ce375c017842e9adf1ca425d84b91abf19c433b844b085d141e045828b14de1cbc28681a3161a17bc2838067085e375a233c28b1cfe081c18c8367109e0db405794ab096214f46cb8acf14de4afa042c28b010a0ab41578c4706320c7c0af8d5f0029021614582eb1ade311c10482b3097a1cbc2f7808124b202bc18d8d71002a059c23380849ae302241be85bd18aa1cd42854d6f86320c7c69b815f109e00542de86f318aa1cd4285850f0e5211dc33b4d5f815e04eca55812b096214f42d9945520d512f625e84bb0101255e6898b1122a513d627884f50b22255a6a6c7291f8a0a9c272845309cd35161b38f8c9733384c68145bb85de1ce42dd9055140116ee1778ca7098a16ec03f8dda8b770bbc6538a11094213143c28a43005228d45cc85bb297d01f643588690cce2c7c7ca807d0e8934f6653804a9a7727a46348a249a6f0c7c18c815f06f920e67b085cb0222117441c4d2f942a189450c4d1586de0db400a4d0d8b7e0052680ca4319f7123400b4cd18b2a3342067c0cf01012a861ad8aa1010133d66d48ce7946a27144d68d0b13b533661758fc3033e332c1448f3f162e03cc27e8d0699970a241758f3f010e058c0df8fe6815b3f0c14491a51e7e02b492c84ff25e614be1e0860a811b128c2978f95098e332c06480c5011932f606082a716921322583c4bf160d31f6104939a817717a405d869b23024be43378671002a35d46f384c115424d2c0a2903286bf1b8c1af8762988b3bd43a045e18bc238ba61ec4b7096a02043948b5e981b0ee42024c07a5da29125e3c6090c0e06841e48068977f14c44fd4ba18a6e488a586c22f03452be63a08a4895d328ac2ca8a1295c3130425f808085bf0b7c4df408582ce3362041c6cb147d0206040808501060052553c4eb09d212c42a34119823215ca547cc4513a1264e39c877f23063404520498ba0a61df24bbc52719cd249e57d8da69217227445548e5961a382a45fc6ad165d22be2519016914f236c56e88ee914b203c45d40138b7e16f4009486fa12e4eda123c761048e1d92431c51f0b9921268a689b08e03271454b8a7b1f9a2282334c5e90d461d543038453177d135e4d282ed1379126e30d8a14883b0dcc00a438ba9f627ea1bcca0528ca273a112d1a90eee12043bc41d99a4a135c85f40a781320522014c339051621243bf87850052006400d88630936029c25b80d106f20abc7cb82eb1f7e1cd403384e71e260f3409081d901d7022c1be40a790c6126c1a28849014e15c401480190f0a1dfc1458339114a0304a5580b3019a02b418f8e7f114e08940348a7d172e1124227872f0baa19a41c5841d06fa02246bb80eb08cf142c29f84d0883b0ce4424877f0f0a00a42b880a710c6126c1a288a5018202cc05680192956229c0668a7d172e0a2c18f822500d21124227872f0baa19a41c582eb28aa2bcc6538513233635a42ca8a19142618c44f0438b8516376c2e091530b6a21bc1c5906115a6515480081a515e6120c2a183d3083a13c4428885517562bd4410887d119e186438084671ede290a431c5710052006442487850efe0a2c19c86f910c6012445788bf1cfe2cfc4538e9b0d4617a45c480190df206fc00d80b301720abc569873506fa181c04481d917e122fe2b8886310920ce414586f9009200a43c2811b015e2c8c1578b970e6a161c2278453081e2fa2457c33905161be402488630ae200a400c8849097a1cbc5c488a7023602d40578b23055e243c5cb87350c06161c227840f2281229e1458339063e4eac0318224814f15c401488490f0a1dfc1458339014e12f44538863171228d44fb8a15242614b42ca85cd10d2219c4108aeb03ea1da40828ae8914f029c2b888490efe0de445280c1146a27dc50a852d09461654887422580ce08942c38b96914b15c4014801905160ce47cb806700c6161c7e44379893600a425e857110921dfc145833901a232f429e8b6106f24a5c623837d063e022c05a8fe2814f029c503486f9422376c8a98d68902b0bac15740a7814e2054431c02910920a2c19c84b701a232f415781a10e6a3494272481586720a2c01480a70032205415682af034252ac0598b8927552056424877f05d621b2053c8490efe15c46ed80290f0a0a2c19c849b068a029c50f84a90a4220545008c730b9a271443582eb0cce2a9a40ac52101a20abc175886e8ae300a400d801910921dfc01784b310c62a847ee933f18fa391a24dc02900320a2c19c8b35015e4a8c7cb40a79bb6029c00d80190516034465e82af1f2e0bbc1758067045e) (ReplayFast.packedGroup 6 0x52dc35282eb1eea3f0c79f80b919b101fe73b86a50bd213041458fc500fe0bac61f80cd055d15c62d28353136901fe2f484c10d4a3f1460d8dc9008e39dc351869b0cf232e4679834500fe251c2b8407f95b6376c8a9807f15e235e616289c499e72b6c6ed85c1051619e459f83190236045c10386650cbe020400f8d97073e454c2418741090a3b0a65cccf10981306e14585e9041206646ac91891a6d2e1e51789d1142a268c1358d9489831a8c34d86790f123164260873890df0bbc0cf8dc48c7b16544cf45c5994e2fa2260c2eb14f64a7425f87412636230446388010f52401436889d1137632e44d144bf94663ef464b8eac85bf27ec6bc8a1880ff2ee48bf40478d4e002c260804710de01fa023c6a30d3646fc2f484bf266e24dc144869b098239dc33c82df008d12fe34d84c10d4e39dc33c8ea30b8a12fc289893709da2e8484b80d3170d0b7e538873305a60b7c31e90891d2d17160058a31147e291c4eb89c10da22ee453c44bf983612e4751800b0d36130435386790bd221bc67985c5010212fc2c78a711b5636845188a3f148e27f470d89ea9b570eec98b4da18e660b4c2d78e5117d1306e751869b098239dc33c80471b423f0c1698c1a9b4317a467984c100161a9c34d8081085a12fc63d8da11b3e36ea437c5e9096621bc4a38daa808f28c40238a3f26320f1c8c744bf897e4cea751c6a30d3646fa6d5c5c501010b7e16982e7134e318416f411d823a020269ac679183132167e18e13055d21be259842d078221ba604d08714852f0614c8b88898339dc08f86a70d4a3f146048c7d0cca2f042ba8b07098202025e0ce77023e1a947e28c7d051639fc6bb8bc1002930262f4932126e12f06145919d17112ede28c84a117823db214cc29705310b6e2ca92b884430514692857901a2088416d4b418e4a14ac26446bf89da164435f915c95a71cac16681851e7d2a0e75189a694d30eec040474f896a160469286ab247207fc233842e8d7f002c50c4571896a02022afc5550aa604cc1c68a828abb1d642c18d3486ff411c1bf43f3801627bc51a804b1aae002c2af8a3487e31b5c01783f116c2281a1f8c22b1c96002c6ff86df0dba1b5c017857124a614742cd8683204227442768cab005e12cc59c89bb271a0bb414883f126fe2b4c84b81b92a2e020421b842124ee0b2c1a28bb715ce0cbc19880df1c710fc634183f307e2174443588690aba2c7c2fe8c35031a0c8c1564571a1b62ce44dd444b805e08ac225800b100e33548c1874111762bac5a08f14889708ac514822b1811088e11189b4845708ac01742b59f0e48aa150c2ef14d108ae2bc82b51ee60a843ad822b01a62c8a115c17f056a4b7c2a0804b0ae232142bc82a10eb612cc7b9923508961afc11787350456078c5ee42a1856a4b7c2a0804b0af212cc2b88f73246a321439a817f0e9e0aac307933f26b20a84210872f010206140ef8bdc856b15c464291e31d961cd46d583c91e1615e48f1875b0c0a0ad26d5c57123c63b2c2a08579227e12cc0bf8edd1d4e36ac2b64ed786de0052769c5d119be31b235cc61b14250cf68578d250d723ea205ac29106d600fc3bb8481226a1bdc846825511be0c8419e80b502553b26313899e9d7b05fc5f44eb390021f7c2ef942b13a5095e12b81c29d5b47c45194ea58b7a40da6b7ca4119f627b2102c4bd040a35ba74fc6f30dea0052740c62713ed1c1e73487070a7a12c439e829d17111c1e0148f0683c3078474084bb003a006c653853f07be0bb4284850d02ca1c1a740c1e10bd6012c703d0d705de31820f0c1e11a792dce2f6912a8d970304a1441e183c206e425e8081052a2e241768ca71f9e1dfc5b0817f005e2dcc4f28a15145e28b451a848d0b2a1b2c5bf4b7385da329c7e7877f02fe381c17681e1037202044a18345097a0a545c48b4b0a262d840bf802f24261d8c4698bcd1d022dcc50c4e8185da329c5b0802f1d023a5631289e09d032d2c2898b7283c334f40bf82ed194e012c0f090f9049a3a9482180809a7b435c1778d3c9cf316546ad4e758b26154a67ac41521592c361a38b0c985316544f94abf942a128c4fb4a91933e128c4cd485389521e164f08785133d1f5e4da84a9136d1e163168a148e4f28442548a1e8e171f5c4ed417f8f0a05fc86446c3869a273205fc0bf010110063bb81670ee908a600a85c30de22afa074c1670eed00f6074803c82ff1e1439b85130e720b4c11486b51a4a2a44200869d00ae2b2c35982eb00523164429875d0e16089454e817f08660a341478081195609ec39387e115fa2bdc3f19263185244dc27a83a907a61b0a429ccab10a614fc5ed4427884e2802429cddb0b6a05fc13d87df0e4e233c57e8cf482ff47b4429817f1fe9385617782ae842b085450942298f0a1d543ab81470e6e39d40348229281615040178e149ceb1e14033844f18b23f92200c7850d5a100439c87550eae051c114806908a6113c30781d31fc930ce4e489f1136645c461944018d5a1e1438f87370eaa1d5ca4d8147281601a420094309ccf2c7c41087450aaa0c8c082831c9ccb269434189a09c1b09440df4ad39fce3ca45694d95869a31447068ee099fb0b5c6ca450f98aa312c67e8014807700ec89c85090a1e02248404e619f72155272bc01d0bda5362726d29f13a538fe2ca8e1a819b))) (q (ReplayFast.packedGroup 6 0xb5453d89db11a227440d587130a822cf41e38fbf1842102c4b589d307a622045ad4713a36a134e17784d284f312a413c44d389a626bc39c8b191396354c3c187129aa72cf48d647139672276a269c8d113a22d2c17690db1f9e14f44e3804b13960f546e989db0b36134c39580d10782181c03f89d31ab6189446789d510f61c4c6a98b5a89a714f44e589db0b3627444e383d50a26234447b89d300fe17a430384d30e5d23de6ad88cf175621ec27b88f716b5385e63094291f8638062f580809ba727440058dc7139a27547a28cdf99be340a660ccc119f5371e3c18fce91a34a9c4688bb320292bf62c88ba31a051dee2ae877b1f1d234657e88d113b626bc59c89ca95fb27446e389cf1c021504a4448d1939e371c4e88b6128c12206440887d15fa234415f8e3d1b51371e4e4802f139a371c4ed8dd30b2a173443588670cce2bac1d9839e9ba7144c6e989af1c0327444e78b4b28c1374e0178dc713b627244e682b70b2a3fea6e3c9d1139e371c39c878322ed2f16289853f178a272a6e3d45713a137162ca839e88db11b411e87b89b77388c1594075898a00bc03a89cc8767128c26383a913a201d44e383b3139e30844e985cd10ce2bac6ad89db176646c203ac84702fe128c26383ed0dfa01d46d588bb118a203c5e685530b9637ec1c6845d104b0edc412848e9b57273c4ec84a3098e0ea47ca83ed11da259449687450e82087409b86790886015430388290bda17ac1db809f0012173475d855e80eb05fc4ec84a3098e3e5426288ed12ca37941d78dab181e337479a87af0fa620cc00388211795001e25185550aa6001c0888075083536ae4e484a3118223143338bcd098e0ecc4e385cd162716542c889db1626272a6d0d0ab033204aa5dbcf6d11562c7c5db84430e8136561aa87629a8b16842e64cf381ae0a6a670c9cf19b318744e847e9976646ca0dac7e9036932e673b8bc698e714ec82446cd8caa195c36786cd1d9d31b63bf8776985b04ac397409b813613222afc0250abd228e15b88a2981716d460540b5801602d205bc00b016d306e3ae90849823186c8184aab8a2a2aaa5fdc5211da52f560bf8e008ad300942b44ae78b362b9a5bac0d1246d084e3118212858b2ce41624957898a255a48ac2b712292dce0b092fa95e300745b94ab58bbe2dd23d3c5211ebd064e25d81928e9f048498f45af9e0216ba2b1cae12399062e146818a825f04bc3a742a1851a0a8225bc7a705310a561488d44825f158c570412b896a04ba068c2930255020606880808237046c0404115822a0202090c121010103b60768080824f049c04040b18162020205ec0bd010102ce0598080825f12dc04040af815e0202095c295010102e605c8080813f027c040401b803604aa07ac01b01e9006600c812e9287006409540f3803203ca3d0c28914d22ad42df85bd0f42250a55ac28914d22ad457889438596250c8134641934619044f24af186e61e8255ad4730512022c55a83e1220e2bc45fd4ab5811651cc14494ed15692bc60cf81be956b012c0459473051229a42858f3f033e0ab42a48bb323c929a67e184bc90df2a0c3fbc62321f91db60cc84bc8d4b2f347d2465f943a164450744f5a2a223121f5ce95142901062928040873f1d846d891b8803f4c7452440138026501400f428fa93a281a13cc52119c1056e6369260819b2a644008bab24c63044547407f819a0a242f4886f019a0a34147808105160a2439680471cee1a8c34d867900fe034c1e084e70a26150429e81c515322ad40de885309ea3fda03fc6a3008e0334146828f01020a2c144827b00fe1a9434d86790092056c13c8be90776396a1bac3471d0d0af652089d524be3a1a0adc75d153a454c1ba81c50eda1324012815b037b06f44da415b82b6547c4d78e851385056e111815b037b283c50391091395056e2c881bd12ea287450a893d057a2732066c07f008e39dc35286a30d3619e42f494b70e5e127c066804902b63f1432f83eb14d212f426087f722a616143ba8dc701020e641cf8edf08121cd424282af0182302c5ea8af09817283c4f88c0b0e812f5635f859118592bc68a985cb10d62bc433384c913f52bc6435866717561324a6a94f294d317a40cc93871b6e46240e147f78d4a3f146bb85e90e5e011c73b86a3097a13042e1858508fa11cc6e38a6908111d0e4ef8c731361197e37a86f30cbe007c1b7831889eb20045d592dd24c62a3c28e83d509e9062e0cc818a82b7056c1f5c5e9296e1a6c5f4415b87d60b4c2f494b70092033403f872f093e011c73b86a50d461a6c33c827902b60d148d487f70a2614fc2a08e2f06ea1d0c3028fef08111fde02486791fa6103c7fc83a90eda1fdc4a3c9ff1d0e27223b6c8450cce2a044608cad0e823ef20adc69b0d4a01fc06683eb04f217a4a5b80490e5e011c73b86a30cf2251c0ad87351ba61db20adc73715be1ddc289853f06ea16146f38e2f02c2056c3a182a5055205223a1c60b07520eec89b80810cce385c46083230e86477a3b6c7350eda3f4c2df8204928f17a4a5b8049019a01fc397877921ee1df439a86f50cbe3f4c5ea81c3031612f21f5c5e9296e0124066807f0e5e1a9434d8f750e7a3f0c30284bd0982150c13c8409073e0fac6d9894684f309e42398947a35243da260c9471b2e0202066c5e90e5e) (q (ReplayFast.packedGroup 6 0x275414582d71dae0e041918079093e128c39789fb163230bc1779183134e1d044608b6b145d01e69098a430d8e28dc7698a41137e0b5c76b8385047a0e04198832f001628644c2890d129a3b642c985970f7201e43d788950d121b9c2ef90169db326fc9098a4305ae1b1c51b8ed314823b5c1c083230016286413c8a0b0c92275477784b113f614b42e68869163e3b648c187409ddf484c521800b14321b1c51b8ed3148219244ea828b0e5e17543ef901710be362276cc28b0df2269c0058a19145e06ac76c8b6f185e27ec770c4a3113930be29e84e1185e139a76cc49f00c13b5e51b921314861b1c7698a410c92275414589bf05ae206c40c8801163e303c512874506461be44d38a9b145d19264df827d24be0ca48038819163e202c3248746857b26fc16b82bc9da7002c50c877f150a100439c82d300522cc41778075044a26fc4d385c3194a27ec2518a2f0bbe25aa767cef711dd1eb636489a50f5a26f21c5c38b13ed31ee63d89e89d87288451186c914493ab6364920898f7279436489e6974f28cc52086c9147511f62598eaf08fa0a442b58c7b16eb425c0938201066a0c7a23ec00b1486275423e8a0b22ba2e9a23ec4b31d5a3abc29e80ed16ea2b3c23e85b720013ab61448d968ad70a4463d856a80bf017c116834517362a822b5c4b30bf63abc5508127052a15cc7a3801523a615aa72dc0c11cb5399631f89e09cb70c8c40a4e019c2602fa6c3c5ab0f72241c77d405f89664d8c11684250d3e15dc2b9805f024d20561448814832f349419f819689c317b470041978b06349459181a1032e0acc3958e23078218320cbcd250342160c59184e1032d2f4e19e828b1b0e34942bc874d03422f4c15981978c1a065c7004d87851636845cb8b230d6e034c8ea8d870e5d218e2c888629c5f1dd43bb836d1a1936aea2e8e829a2317ac0764bc5a0d251441e684e6978704ec4264b6b90022a6a5abc0bd103d2c4e254879895cb18b44ce4a5ba7ce26c2525cfcf17d125ae0d58b0c92c7079418f495b8dde169e76b87788a4b14944b58a4b0e7e2f0c73685a712b6258c8698b5692b7169c39f8bc31cda14944b58dab12b6296c8e182d716d62c4c2908bc520aa39940d58d111236233c400887b057e2d6c06b8ae49a233b645114b6b8a5a169a5abc52d1625256e39f8bc31cda2dac2d3c52512d61cfc5e18e6d0b4e2c4c2a08b170e7e2f0c7368a4b0a4a25ac2d38b1321a6258c5ab8d110b2a256c2c785411b1d3446292896b0e7e2f0c73685411496434c4b185cd0e7e2f0c6888e6c96af1cfc5e18e6d149614944b585a71626434c4b18bc51672220452d45a78a4a25ac39f8bc31cda2d5c29f85a712c61314017895b0b2a1734688cb171e5a219a5abc73f0b4e258c5e18e6d098a00bc4ad84a319562f142d28ced0b9a296c43482eb24fd169e39f8bc31cda292c3c184c5005e256c251852512d62cc45888a5b178a2d5c27d40df8952169c06f84f2978714dc39f8e5b12c6002c4ad8cbb0b2e1cfc72d89630016256c7568525178638bc52586fd05ca32ec3998593116622d46888bcd0f5201b42e9821b18293ab619887451d47230474acb531aa535b61ab8d6c9cb738bc5e18dab0c3a288c345894112f2354c4548aeb18e222ac58f93511ab5354e29b8c8a981b0f7c60645258e7e0fb42928d531cd934ce2298fd88a4b1cfc7518a5b1cb6256c2928bc51956292c74a85130a7a2c4c69984a305de2ecc93f8963119a3a0a009c78325823a940094ea39d2a1cfc72d895b0a4a2f1452585130a7a2c4c14482eb00fa17342ca89631d2f1e0c5984e9587da2bcc5ed4e5b805e14945e28b611a67396c6d545258e7e149452d8d3312b6002c59c89629a6736ac72d84a90e7e149452d8dab07aa292c6998bab119e3a545d989629d2b470c46d45259b561cfc2928e9515fa256a74ac73f16ae0bac14485251b560f54005896311ee4a2a5abc59b0b222d5a72dc62d1cc938fe2c88e3e9ca3128c93f4e3f91662f344314d0d8b7a343271ec127017d38be349868914453816126801495db38145768f4e9ba700bc2598fb29b8b16dc2d980149b1b1c5c6c686fa9b5728843418a2c9b13191c2a9479184fe1e426a9c635266534466888a230d2a2a22688c68b0d063bb25e2ca090d062812589c9f90d0627d24b5c9e70d06278a48ec4950e29234646088bb16a62bac399891c909b21340ae8942909b49ec0ae801a8b5716ac1ab87648fd330f482444d382c603ca1d9cd9b010101d603a86fd11a20ecc269802f139a27242fa852d0e26276c3f4886b10d2199c5d58b1f109a14fc4e585911b12541c6d5484d93a201d457994ce8fd3134c01789cd00ea1bf44e4852d0e26276c1d988ed125a2f142e685d30e7a1cdc2cb82d30efe27643f4884d0cce1ea44608cdd0e8a2c5c1979469135d1fa6269802f139a272429685cd0b22272c2e984850766128c26383a917291c4e2ca8ba51b8901d64ea84d3005e27344e483b3162614b403a43b3876646b2365c6cb09910ece269802f139a272438989c70a522cc43c189db0b2a211c1d94713a35a1c4c4ed87e9138d1c4e4e384d3139214a44d7802f139a27442ca8e3f1d06275446786670765134e269899713a2344438988818a822c5a389c9d109a6265c8e284d3132e274438990d31a211c4e2698997135e) (ReplayFast.packedGroup 6 0x1ed2058c5e90c1207ec29184b300161cbc0be80b11d963d6a291c53d0bd21824a6881fb084a148c0d0819900d2047499645238bd21824a68842b0016367c42d85228ae31d842b88762842b08544dc8f37140912fe15a874b056a259c15a863289372ba425f8595093512fe2ca8a18856b00bc15a42df937e307c50542b589de12fc15a82de8ae315c449f42dfa4261e245888ddb05bd12fe15a863d097d1c066c189f08c7b1e2459844bf8bd201fc30486070342066438083c500d20eec07584bf1f8a046c59f44bf856a17a403f86090342066427780750c7a12fc33886c725211c060178fb1255118f603a84ef03ca21cc8288fe7153212fc194863d200a2c6c3ff463d865218f44d186d1252118f6135892126621c02279c85b01163ec2228cc2b133d0b7e8a98a8c856b00a415a94a304550ad627780290db20ad42ea872b0bd617b416f8b1705d63cfc289853f01ae49642da8ddb055e0e7c19188cf11aa2eac3d484f30b6238844ce42df89de484c03a88a1170e233c400942d0c4e18f44ca8a9106550ad6707870d06820ad461f80290c160eec7118a7b056603041d484ef0db2484c03a872f093e114445088cf10023acca16827d28e90ad60cc82df056a0a2458b82eb19963cfc29f903e856b00a436c80490fca0ad427747e58a7e0f7c01d42df8052383c36c81990e1a0d047118e13102a06642778029056a12f439742b594f60b7c8a982b511a62f346ed85cc8db317a473486a329a2181c7d883c50776022c42d87b489df1b647938df9123215041e38b3d09de3efc35e840f0c1e125c3f249199e4e00bc48c82eb162e329c2898ddb12a62f2a48ccf271bf226b44e282d5005e109c50f817f1492280451a86fd07da012406f91430a5a14fc48c84c9098e03041d48c21172a102c24b83df1f8a47540d0819900d2046c9d54919940214b4524899112322bd43338869118217342e98cdd0e8a2be42c9832f1fd630524f3c2990e5d037e6bc8a1081b71484435887117561ea45f180df0536163406d4407889e101a4c3c3c11781219643284c692a705fc5248a0115ea2c7c0178a1f0e8a396c7ca410185c20402484c4b10a7a43742868165178922560af8942900b0a2c2608209151631f23dac6710cea11ec21747ad86320da41b380148e8f019c22b8fe48db3472436c89528dff1e2456f46d99486532c2dd91c88dab0ea4242840e8da71c3c16844d79d824a4c428438b81020aba0fecaf50cce21a446087411add0746258853d1a1234cc273407980f2484c36381d107162e9c3bf8a8518da1ce41a284d703fa38bc686807527b20bbc3d641fd80f2135c3648a0900f2135c364921303a2002c363838b174e2a142c7877f0e720bac0fe44d7a42601e40e8838b174e1dfc39b85130d8e31b41a28a850b1e1ce4200802905d60bbc11289a30b86433429f881d179a21721c5c74709ae0a2c363921300f2074400586c9142e1b4c67d89e70716150482a8b170e7a01244de827914122a8c7fc803b0db235341f0906700290e2e363838b0a5a174c2e687030dfe163c3a090ed0efa231c4de83450f520b5c1c244d780f21b2490981d100161b4c67d89e7142e01d469086d507161d1429688c70ba617343d487030b22401c46c8a0909ae329a36ac54120aa2c5c72646d380f21b244348b1f0da634843a246d380f2484c0e8800b0d921b544358bab10d22c7c50b90c51d861d04348868f1042199c4c089090da60bcc3da8a090dce0e2c251852d19ba3e542638a890f5e165c3e988330aa60e3400347b58516002c50b85210b2207f414d82eb06d637d23a3c079242607440058a2d142a19f43da8a070a42164425482790b9a26ec4348b1f104230643a3855513a20c8c0828b848f6b01e433e87b505de329c3a08cc118f51ed603c86c913461714909807903a21b1c36482e104d619f417589bb0f6a1df41a290cd19b620623dac0790d92251448286cf0b1e1ed446288c7179a1ea42e7838718463c3c4c347b580f21b24a0346d98db214fc39e8079145a0bbc90446d98b7a1b1c71787710b1e1cac394877f174e2a8c36c84d1163214f42868d4d0e561ca4005831b1f3e213493d839b12951b6663d80790716327431888691d862c7ca0387451d5a192619186f880f3484c521800b14321b1c51b8ed3148201e458b85130c92282c2c884a90b9a21a458f88210aa61554323810518321d1c67f89d48c9301e458b851305d6484c52186c7146e3b4c520800b14322c6429f89fb13d2128c3249287118223143338bcd098e0fd42e94649a1da0dac2808b2880f3484c52186c7146e3b4c520800b143226fc32489d504f2282c5518079068a1df42c785bd0db221a458f8821181e289437389fb0e82128c6c446e785162c6429e84b11ff2353461746d9851617342e785130a5a14d4242873d13f627a460684b11ff235347cf8c2f0be501e69098a43001628643638a371da629044df864913aa0a2c16b8985121a253403c872505021b9c344868b2306191c5ac832306621be43d789a7145e1b6436d81ab0f7203742cb82bf0aa61fe440246e78e82231c3d48381070a0cbc198823d0dce164c20a8c448dcf1d044628bcd1176203c3738597188a173420985350f624d92373c7b519ea1f64088855880f3484c521800b14321b1c51b8ed3148226fc13c8a0b0c92)))) (q (q (ReplayFast.packedGroup 6 0xde0d48925006e25540bf8038806f06a4492803712b21e0c01cc627129900de0008939039624f425c802f000224e429e8037006a00e458c8b1705a624a41a982bf1006200443e881b16b63a444a48cf100e9072e0008939006e00d40e589350a7a2c6458b82d312520d4c6d541cb8352249401980350a5a072c17589290f9204020e5c001127206a44928ca70c5a24c20d4c001127207844aa81a912b234f4177819f18c249c470b85e9064600bc4a4893d0b2a1b5c66641a9800224e408ecd3d05de067c70b80718f4246da000c0350072047449e84a900022564038859109f22eac43581a90f06253467c86271262249482a8c9f126906a608e893d095200d401c80710b2213e442c87d100661cdc2898c5902022492038c9510c3a250408e893d0c5224c4315892500e225542548035007244cc28f885118de2c7c1698745029b0c8c4a940718c3a250431589250c5224c4311894d00022564276803700721e0435687552096175400189350a3206a442a887d0c321b1c3ba8e250eee1c5c20084731c0900160cf800d0c1d000e73e819d1a49000608e893d095200dc01a80390b4a13e442a887d16b6252400089510c4618ac30e894d124a2c544a04001807200dc08e893d095200d42d284f910aa21f45ad8bab119e21444108b1f00e20014001800111ae32fc4a6817f12aa154c2aa81cb0e821d1434a8693026a05320e5c11d127a12a401a80390b4a13e45d588cf10aa21f465f894d02fe255401b8b5b10a2208458f88d700821d043a285530aaa087421e81350d2d047600589590b3604745d5886b1699047600589590b3600d401c852109ed045e13f8d98812b0bac3968ac91e7d0246570811d017d01be1b7831b063201b46ac81210bde045c53e866f0eae1dfc374820100de3a6c52b406f94fa01a42f784530c0e295a036c2090402048408b842300d101ae04380890f5a34da028ca1902fe286a027ca7904461d82026c83b083501062838989008225d40178b69096625e44b8806b00da013c037804d00a238e4048895d012a072c2908b7d1132260459c834d12c2259486d829112d22e2430f8eec808301044c6897912e201ac036804f00de01340288e390a0e2624048895d012a152c25481cb17f6173c290896110d621a457e8667163e25a486d896d0e8a396c30b404192f225c428389890082146c5b4817f130a01ac036804f00de01340288e390122257459c896121b62f3a020c51b12f225c4035806d009e01bc02680511c72141c4c4804113221dfc56f852112d2337c3f540418a36141c4c4817f130a25e44b8806b00da013c037804d00a238e4048895d008241544b4451b92da25e44b8851b0a0e2624014802f12ea05fc048895d04f21c4c4b089910efe3f3a4bcc09112ba141c4c482ef0a0e262458c8507131202444ae896d005e25d460489690a522f7c9c1897910d621a40f08667163e26347ca8b270e8a03044b2832305163852604c507194e26225efc06b00da013c037804d00a2187c71c4bcf8c4a25a244cc095039622645c14bc58e5212f45d3c1790c112e760cb84e907920f047858dba972b13842744953833e0ab43958bcf1c45207608d80688fd716446f845078a6e0b9439988b3179a4e0a0e5c5910b362da20c6c2e91c2d0246035806d009e01bc02680511c7202443158988812301ac036804f00de01340288e39012226340bf818c812301ac036804f00de01340288e3901220636313898481230b84035806d009e01bc02680511c72071c048922126be0c8c194834512ca0a2c049896106a6264400987830ef21ddc6bb8de681270a2c61f8fe702f206fc04582510f590246035806d009e01bc02680511c72024c048881b102e20743f58aeb179a18844bc8507177a26444a98b17031a25840d581ca92a701ac036804f00de01340288e39038e212c54480ad184a2582056c2eb015921961dc84e28f3b035c05f45bb8efe0ad2283c513270513be73484ef1c1e1a8c30394d10db2111c8e08d2526b113bea45933c884f28646b58a0a81c717a4071415382a617321f9c0df0f3907ee515814b8a0e037e2778af301be144c2628bdf0a8227bc51a8afd143e13bc0a58a8d01be1504a43414b81be150428984c517be27bc51a8afd07e6287a06fc51309de28040a5853f0b7600bc06f8ddb0c7a327c4a988688297280428984ef03f60bbc43588690cce2c7c2a1814b14922c9c4ed828b005e01f450f414b89de07840a58865140107ee4f781fb13de012c27782ef146a30e46ab41fb940213bc1448a35005e287c2138d0102fe2e5419181fb1182199c6348cbd285228aa5cac4ef0c3e1be45154b6b8c6a27ba58dd27b0a212be62eb8a0494eb25444888a74872317a43748670871f0e3c1c84ae980964eca158c19b05120ac4548cd9701012a361768e17005d2a2e64488ab163e1d14542c19f064649c24b3c127063d24862988a00923318ac4d648f385320c7a173c2e7135921ce2958f0b055a0acc16980c1173a1cca2b1cae10ac6391c2b947e58912164c2e547d98e4a1552203c12b0a763b34273894b0092020403483df080d18ce2cb85cc8bbb177414187dc8abb18cc854855c8f3b3024523470d913a28d2319c8f30ea9148e3ce87b30fb21e5c1c68f7a83f71d14524411995c2051c0a18119085a02fa0bec01d0be2) (q (ReplayFast.packedGroup 6 0x246c25e8c4a815b077c1f58a1d015a212c49f8a171566246a0efc3eb143a1c7439c8af105de067c02581df03c6092c4ad884b276628546a08e07142e50a414492710bd61b5ca558e1306460d0c61883452621256e0cf82ef03be078c1258faf187e350239cc18d21c61c761f58a1d0eba0bbc5798ca712a6144c6ed86c38646330a1f5c4510d860bbc0cf83eb29ea254a1f5c73107d60142361c0290d861c745018b8311aa1ea43988051219a267a38ec73100a21d740f0899f1cca07840bf82b50962065c75c4451942a114462c895a88a31c742288739058a280a39cc73908a2037c38e8a1d05de1cdc2898a1505ae0d4c5888ca513e6395c74484bd00ea2acc1458cdf9236312e5c48a1692b7267c398862700a11c7659889b6891b02e45e0445188a2312c0bf8a1d0e720b4c246832916b20d1c74b89b6891b01d4960895b0ee9114650a858f08a2312c2468b111a1a16f438e448d936e12344f0862d1766267a625ca1514323164764448186d61ddc240948d21ce05940b08d0488a33a5c7e7845086f700fc5da837a891b280c56f89f322a6547a183c48d060d0dee625877506f61de2183c30720c9330682b8a1a997f022c04385c28fcf130c6cd41b3828a0d0415741038f7a1f9c0d941019a2e1732073c2e10202039c0814cb983de07ac4a04c9d93623bf44ef4c859466462c4d144d380aa20a21bdc37b0de61072149c29309a52f465e88b2881a303440768f3e98f70204665903e80b70f1c205840f08e2016c76f904898df0a2c1048c2c987305fc5b09055254930be41987ae97cf14840ad437b9b460dea5eac3c71d723b7c61e804888032f543bf817f169a2f9c20040038b062c8c0014c238a7630320ecc1d90255307e2de9308982b06ac53b4c118962341a604c08b0dde2fba596c067165930162f48cb8980706448f54bfb86d63c6c5c24bdf810213925e7c75b0466349235fc6bf14152ea6509888313712da69089396969b170c00a91e70ef12be62c086b307864d6a572cb3904f2037c0058a1291f73f94a0588fb09311abe1e486ae95b3282c50c8279137d2a3e50a8279137529e62f4866e94ef3a0c64b8d1e83af0f1c22b844f03ae39f253ac18d21ad29ae5de8a6a883b0dc420e4a738e52430c0954991833e39f224ec165093926366838dfd05a20ba40df4563824e158a041c079010526261488989002924ce0cf82e929dd1abe357860e9137226c38540f18966021c09280f1003a24cc145931102ce15d41d2872e926703c4259807b085a17bc75390970402483c118893293130da498841dba762076a08cc5250e8103c60928119265a002c14c80f104020cd4035411981e20a64259816702ca4bfc08c8ea681e312cc14c808901e2059c09283210e9e06243974083810628e208cc12506363c5c21292b1023201a24c2cfdf17821d3a4c0c5eb0bda259a4bcc209251d25d61168fc50402049c6b8497189f21f724b6c68b0d121eba4b4ca0d22aa16440058a1a8d23308451d446590422c7c5b887410e8a15542a986910d1e04d41c98465009b01540264965951e281a4b0cb3913bd25766b289f692b32be4503495584fe24d24a8ca0715ca277a4a6c78f0f5d2526512817f1451045e3dc87ae8003000408b4041808229d234bc0410d2d148e00080410a45036e02080da928b00040208d868d9b010400086cc928301040008cf488db0104000846c8abf0004020855e811b0004020808c8ad3000402085688bb7000402085da927b00040208f4080870104021493980824c3a49ac0011bd124c60008ad891c3000402088e0925b01040009350925301040008c0486b301040008358924b00040208df2920f00040208906820f0104000810691af010460848bf8082426244cc0010082407a409c041102521f60008041180521ce0008e3a90b30004739485580023902401c001008239ba245c00109151e6e000879a8f2700043c947eb8002010470f479780021e5a3c7c0010f1d1f46000804114e51ef600080410f791ee602080010f711e7e00080410f3d015602080548f6701043d947b180821ec23d7c0410f5d1f260208a768f432ce466a47279fae2682309c6bd178d135e02080010b4a3d3c3098ba91d82135c42883af0bb5145e1ea85171751197632e8a328e17397471a89a08a3f23ac224817c89a70b3426982c88a371c9c3858a108a3336bc50545078eee0c840b08de689f3496c4eb4473948e275c5188a271382175c195441b8cee11e46af43c5909a143201bc9b90c3a26ea019ce23190900064a28001127200cc01b8b11126218b462c8924806b1ddc3ba917d1a1900ce4a882e5006600d429b8d490e6500e6305860f0e5617b42f586bd1c260aca01bc03712a200e44aa861d1282188c314862b129a24c449288bf0d5a067c3958e7d0c1e24d41d483c510e5025e2f58d06807300dc4a8861d006e25441728941007224d404b80370e7e1e1a04bc00b127a128c01b89510c5624940cf8c890a5622ac57a8b1f098e025c3a04039806e25440008939006a428c239861d1282106c4548a81007224a45f2892d16de18a4270893109ef14ec7624039806e254430e8941031a00e2239c2e512a1106e01b89510002428c39986290a2624c40e5d04903530f1c27084e6807318ac4924037806e250400089390c3e18844988f771249) (ReplayFast.packedGroup 6 0x18f61438a33141e077c524852112aa150401789ff0d6221ac433866715d618f46328b5507521a424aacb17050f2b6c0efc00b00a2077c4e182870cbe0354507479b8a822f520e5c4b103950a1e4aa81df1a7a1e6c5888783050d185e14585ed033246141f88dc10ef9077e3cd901b0f36255430b854103bd185e4aa8a0f0a42002c32f89ff0d6221ac3338bab05d60a2430b8e5528e6030406b94291e7d25563cd896718261e0c5888bb50dd21ddc5078cbf02ce255411489c3092a371c882496b885e19ca4b3ca3314521e6c00589670a2614fc32f8a0f12aa270c59882eb0f06186c4c94967945228cc5de8ae292ab002c13c80508e1f1c3c16548f982f206fa465c36b1b6d227e43385dd01b51e6e4f694f10f3639c23d2c00b06da081c3b386730892162a3cdc11d0016014450784a90cbe27b429a922f175621ac62c800b00a21e0c7a28a408e6f32fc3be46a1810e0dbc98844bb8bd612ec5b7468d8bd631aa146c28d18ed182e02381851bb61e0c35f81b506f6189c3c241b5830a01442c881b48a9f04f442641b5830a06d46f7854f0bd201fc597454f830a01440238ddb0f06282c0da8def0f0a1a3433e87411182230c333888b0c4a36b44ef854d033e0bbc5798fc320aa254c4ad89f1080632f4896860a87e317a403f860886b720541b58b8517862ca20dac18500a216440c280471bb61e0c505861b0f0906162a780470e7e002c3c4802f096606d40c280750b1e0bbc82a8ae90096425c86b83f11b360d6c996921d24924f3a1f8c00b01be1a3429283f12049153e0c28075036a088c00580df06f64a6c8af44b7805e12cc96a41b5896e0dec00580df005e457c1758b3d036912de01782ed008e1cfc005878901be061403a834d0652163c25990db009612dc7578d070e5617a42f7921d27664c6404083431f2d12de00580df0d1a457c48d88cd163e30d45469160830b002c06f80470e7e1e242c7802f01e212cc25b868d0a9e0a442fd86a10f361e9462e82ed227a0614165847b068a15d49068127117617ac39b47a58b1e011c39f800b0f1200bc25b86a10a9e1e6c25985fb05d62b4a3cdc02f096603c43dd903f0aea11ec6e94779a07e4962350c54f05d600bc2a780470e7e002c3c484b70d4212cc2fd873d0ef2061414947798966163c3bc8bfd0aea4cb422484dd16cd1de614887bb1e7d1a8601784b30bf60a4434680f10016037c2c782ed21b644f402586a10f760b2c1a2830b062a48344c088bb0e6f303c8b046a1896615d4996846f24c9153e00580df22be002c06f822306a6011c39f8789005e12dc34684b301e2246c466934722c23f7c1458b6f01ee17ac2708e3c896f03c42c790e50dda019c9bc8974808f163c02384b70d1a2ed46ed854f00ea00bc39b85410d41153e25b868d008e163c5da80df05e62cc42a786c71d1e47f22a7c54f18b20dea2a7c0470b1e12dc3468bb504460ca406f915f1196342c12f87ff0e2e2c7c69a44b7808e163c62c8b31096e376c3bc871b00ea088c13e832900a20dec16a87850bbe342c3ff880b05fe153c4b54779868a1de225bcc5906f6002c06f873722be00bc2a081b58c5a4e12023c79b06f63f3c02381b5001612dc3d282228f371e1444f807506521cfc59882231bd607123c2c785140d0dee3c2899c836b011c3228079113e01d425b902501bd02c63cd81b4808f1a343c2889f0162376c66a8047005d02c634687850d7e227c39f858f06f631640de4047808e02c244fc4b7113e002c06f802f0e6e15049c2915d01be18948af489f8b1e376c3bc8775007e0dbc1118b4d0de61a343d2c0510e7e1afc3c288f9140e177c5f685f50e6e144c44f85b518161e9431281cd202e0294209841712a9227e56f94028f4b27c42da87a48d1b1e1450444b78cf2163c35f867d0d1a1e145048a05096e17a43048607113e376c3ba94d10de63ec244fc0b1005d1e162cd859101be002c02844b78b1e282450284b71bb61de43ba836f0de62d3225bc02f096612dc5c44451808a163422880e68e371de43ba836f0dde2d32350c0f10966439453786ed0d4208049bc84b70ce6259c817871a8e93411c1f2847f0cdd1ce61f18d3e8e3b160c56546b98b0234942bc90b1213e227a0bec5811a4a15e40ff817c8a5f1ca427244518f8e1ef21f5c32f04361f3a0f1c2011f2d02b609e829480a301444cf80ad1426188450a405180a227cc82a81e313c10afe3bf8c5880a3285439882bf143a014405686b8857f02b450982bf1766390a15fca1503c62784579853f1bb613142da8b9305de02b450985d71d510a764348c9e83c702b46548a12815b02b406f845103c6267c3c18c2a83c7078c4f080ad01be11443bf8a1d0f062bcc177819f20aa14fca39895313e6280c4ad83230806182c307912d0cf203043a441e388a202b406f87831a5d077e59e90df00b502b60568a150eba077c0f189b7127e0b1450184b10a7a2c6415f872b1c460a7429742bf83be267c0d582e107d6200443d82bf01ae2e242868a1707a62d6a1f5c8cf19bd078e50a899f0e622c5c3168c8e815b11441f5875d0f12077c4cf82e1143a27cc2968e8900ea0a2c50a80ad0e3a06640f182eb1996329c79f903f1406376c06b80b9178203fc50b471d83be1e120f1c3eb143a077c4cf82e11d1201d4145852d136e24fc6768ab31406))) (q (q (ReplayFast.packedGroup 6 0x128c2629153053a132406084c7075208a4305804906e61dbc951814f1c0634c47338869081313147d2414f84520474049800b023223045d58ff1029d0dce89a8df7169a2b0423a8408853b182c57a829c8453024c3c18bb306e62c44024822905161c6c68e84691aee059c7e283350eee141c24b8fe50dd2083422a801d1b661022114c0930f060dcc588860b17660474240807481d31e0c11280e90451120624088c1164d120654c88011d0a498a234c7831a3a1c6c1148de7092a44121b9c093098a53740498bb30f06047454c895706b601d439f8375152e3a1c8478cc286b71e0c164cd1d1d4a34342d342c79dc6154c1c684d3076d090e31089b8829f2ea4502411d823a182c58b85130ffa053c59880930f06002ca00874506460d6a0a7cb1716621cd408e84c5051251cc0a7874506460abc37c81fd9e7e332c3bc414f962e0474289860b0ff9047658b811d012614fc598878305122f740498b310e6a1e0c29f804b237612f4289811d0016014425184c50e7e053c1b5837106e6500487c88c1058e199c88984c90182507405f414f96621cd404987830a7e047400580510e7e0b2c16480ef0a0206ec00a90f70a4a04640fe88c51a762f3467d904e823b053c049811d05d6171210ac36b05220bb46538af114d20b2c68885fa829f3a5c049414d8f061202049c0bd01be090c02882eb01262d242ca8ba50ec21b1c5e5859509462c7c410927f0e8204642a985d518b5024e17584a3162e144c04988cd1892175493f40938b2a3b9c03a8765068a024c19184f50e89024e14886f9012502f626280bd0a4504ce1d48ffc817b037c09988cd163e1d042ca84a31042154c21e8745043a155409a88d3179a05342fa80bd004e0e3402a8829076e14a41fa8fd4817b04cc4678667094602f42628d13098d04ce06f85950946053405e814f0266131c1d48215184238da10ac0df257217a403f8606826713146894111814604cc088414f81be165425188450cce203c46087410e8a08742aa81350cf2154c21e84110eca1d84123814f0d8e191c2348a791511053605e84c50a46053406f859525960854294884718d1085674189b0829b090c02880df0b2a328a05ec0df098a00bc02885951dce02f40a682150dfa037c262802f00a2165425183ed00ea12fc46088bb118a2bac4078bcd0ec21d9412392cb0aa615549598469029e175c3e887df0faa02ac088805308c6173a25fc4c5005e014406f8745064602f408c84bf0b2a454c5d287651d6a0a2c1a28a7f06360804a558f96817b12fc0a6821501be131401780510b2a454c05e8ba51b521d843b28e3705161b1c1a28c2100fe17a40718b471b96081c13a40bd898a454c06f802f00a2165439e8ba51b521d9471b8eb505160d14610884b17120eec15280bd063512fe25f80df098a00bc02885950bc63b9c03a45e38b2a0a2c6518e371d6a12f45c444bf829a1314017805101be12fc4dc852d0b2a178c58544bf829a037c262802f00a2165439f84bf1376321431e44bf829a037c262802f00a2165425185d7097e0cac31ec0750bc73a0c77588cd0a4a2c7c63c8084897f053454c80df098a00bc02885950e7e238c2968c9f198621a41918b1f010a046210ac4c5097d0536262802f01be01440a68af305de144c29f84a3098a21b42f18e83119e23345d5927f0bae08522f1c8e9137226d446b84d6829b037c262802f00a2165429682ef029a330a291c02f00a11206240803e8a3316545d28da687630d1c2628d1300960b5c743809d02fe14641d88af112b5146616b83471d0e02740bf827d094627a428c81e1144a529c51743b1898a344c1d889e313ca23c416b834704fa0adc25185d714b61f8458687ff103221a457b81b1035e0aec1c086330fca036606c8325064e200a1d8c34704fa128c67d8cfd10d62f3419283270cce131c2648ad718d20eac1d880c50f661e5c51085e30fc10a1e01480750946344c2a1851915e601d41a3827913be267467d8ed52199001e06480c504f20b5c2518741164e086c22180750a461ebc0b7800904fe1f4c41982870c16282c5b88006850f0a2c25e872f0baa1f820a0c14102d9077e0bf91ae813b18f45148a33131e0a1c4ff86b125ca283c01781df16560144251863d145229242ed8ba5013a2e0c06b801f068a077c52482ed05960a4490d46b192ea14fc3658b170d61176e4288bab15ea233c63284c9075e176a4f0c8cd1042233c33384c9026615524c9c5ab048e1f424bcc1b912f126067e5881e92eb18f48cb428792ea1b2c143853d14d50a1e14389758c7a28a451989750a822dea4bac63d145228cc5a5898e92cf241c3d7446388c625563dc93568d97290431e8ebe8d230154421465d8bfe1cba31ec65d141e18f44f681df1492458c28e8adb0d221b2c2598a33264e25541488b89147623dc176944492ab18f432e8a33264e1a440ef8adb141e27b428e8a4924362b9c06b818d05d60a247e18f3e8d97077c02886910cba2b6c507863d13da1474524818d05d60a247e189ab1e7e0b8402280d71d9d1a460ef865d141e18f44f6851d22c62e8c9e3465d8d2226ac31e865c8d231a4431e89ed03be14d435882ed163227fc01780511656128c64f886b0cce1b2a358c1df14d614f4558469194823ce431ec1df0c7a2c443c4863d194e0bac31e853f14d5) (ReplayFast.packedGroup 6 0x10264db8365143a137c0288a1b0746284c47e872b0bd2285450b8401115622a457a8b1f150218f44f9852b19ba2c9c3a28741139a0c8c4b68409018252ac5a08b01167e21541a293de8813014450d82b3033e102231ec40111562c7c395805109c21d1419188c88c07138430192ae8803014450d853708010d960288a1b0a6e0b941b2873288eb1ca40cb83c917290d9645a87a9143e0e8c509863d06460e041a2836508e918f650f8cd708e911a625d927a86cb11a42c78364860f0c1c09540a18142106212bc6e90f02095c3bb46318be217bc336847908ee2c6c6b84617897a082423344d991be43b41038d0c880301442008a1a860f014450d85370c2e287426f873311562c7c183872902321d043a2867906460a340cc84d90c19185e0288a1b0a6e428c1838a170c2e287c31888a9080118c65758b551429186606087a68b07160c35c4617a24611d2200c4df0e650c1e50a80511436100430e85af133e0c1c50945e3827a250a2e2c1610d41040e31081028a7314e45f042c78256219416345a78256219415e454f966a52ac48741b784fa0ca45828dd105fa06940db452385221eb428dc54f0641141e9a787b480db081c100806d002a107c822881c88eb11d450c45018802267a26fc05105ca286a269c3510fa112fe2f487e88903153c18c447580a23302234c0511976286a232c365155a1072204c62b133d10060288e3287e3284c1d1c0511436187450a437f946a002c50a4373852e4e8a19ec6750ce2368c23d896e860f17b45af42c78256138c27283c3019e01a215ec12b17bd090e6d08b9d09be1384306415b94ca26fa02fc05f132a26ec0ad8242844b0894200415b82b626ec02f89952a2606a60248541078e016c20584b107be06a489742238a820f1c0cb8da109c5056e02f89bb132a26cc00389c302fe189c4df405f860e017c15e8223136a14842e6886b175641540ad405f858e270c15e805f16c2182a02fc05f136a0c1e5b082bc80bf0b1c4e182bd137613b429087d7198617340058a9710ce271457592d30d76421484b805e858f0af40bf8b61044626d429082c70fae002c4e28ba518350b1e15e8b61136a1484111817f137e26ec82a830713610af615e89b1136600bc4db80070a5a270c0bf8af318b200a429f877f0e26088c28d42bd9366001c4e182bf138a26cc00389c302fe26fc4dd802f1162386a15dc41d053b4b14556425786de0db400a86ef0d3a2ab423c867306121d5a117cc6913d508a677089fc83c31d043a28cdd043a110c34b41b183620d3c15c41cb839627dc0038a330efe28bc1148b1103c22fda114c52d0016001c519877f17e628bc3c28df70b9a0d1443887a918b241320e5ca2f03961dfc19e8adf13ca33ec43588010c7e268c0f08fcf12c9072e519800713ee08a428985210a6a281c0e589e4845328bc00389f7045217342e98cfb0b1e182c24289e50a7a12c45678c0d1d8a41242f69258845328bc00389f710d22c7ca0385e900fe2e3c5978bf683c708b455041cd8826154a0e1c8b3179a35120e0c44f0e29053e29d8e7a816f0f241e083c70962002c03f85e90e5e1d2405b414195ba35aa08ec353136502863cb883681270004420407d81420aea01dc1c10386095c12c8db6800f1cfc049811d045201f400381410a7e2bcc15e874b0a7e26fc5178af3134e06ac024852d001601442518169007601e451b83d30bbe186443c887f15ea2f3426386d50ba50506114811d00fa05040a741699a7a029e03f80a6829f001c1148f0c814f17a46e48209270e19c412c81c2800f08a4003807d023a029c4f286311442050669e8be8814f001c03e811d0c4a189c30d89e31a7a2662003c09300fa14fc003858f1a9e2bcc00580510b2e164c114811d0946029c3a288c1118e199c43d87a901ea05040248a9900760f4c0a7807915fe49ac33e84a3039a105c2ef8627132a405c30c82810f91053e2f483f10eda1cba0a0c07d0a7e2bcc1148c5e81eb009c01284cc814f01f429f8af304523fc4049811d045201f4003832900ea0c8c2c7853f1a9e419c0538a2115e64d22053c53f15e612ec024803b07c2005430b90351ae9001e049800b00a2128c296800707da327c43588691986199c58f882106620cbc3e184c7218a0b1a003c52d012608a408e800b00a2128c64f886b10d221c45e68667163e20843d487c30992131c003884880fb182c03e8075098a454c648407d8452029c5f484c5014e3844049828b0c16002c02882ef00fa327a053c22901260a2c305811d0016014425184c5014e03d48a9829d0f861324060814121ae053c5d5886b193d053e262915309462b64204886908ca2f8c147414180923efc83a40f58c1613d408c40a781ea08a4049828b0c16002c02884a3098a1f9c053915302820a7426480c1055e3e5c1598fbf00ce0804117837f0ce5029e262809300161f9c07a873f0516182c2c2807f0bd22e246bd814101c619bc034868d074602cc08d8089014d03d6049828b0c16002c262814f0fce1bd4379801506de03d403f85e9171205043038b3f0732048207ac093029e1bd4379801506de131400587e70516047430581411aee0c6407a81e2828313148a986c281eb0504a55816901ea49620a7c0930516182c0058051094613148a9829d099203040a786c31c29053e049800b00a2)) (q (ReplayFast.packedGroup 6 0x29f42c080eb12d50bb60a6831500fe04ac1898d97015e30b45c480b502be062c185811b024e0bb42c5841f211619ca185c52f09d2150410742ed816a053418a83131b2e01fc0958127015e046c0af818b185a0c2c17686732116424403442ed885e3ec422484e880ff053418a8a6f09660c4c6cb85f1112a01943da815f016a062c6af841b01d62ed40fe807f0d89015e10480570a3d07f63bf855c830b14f4657414d829a0144014809d068a02d40c28729093e04ac2588c7d06460cdc40286c703160dbc06f8763119a2c7c41081fd11d61044305855283fb2e4404e41858516365c05a8a6f16de33c41d980bf02c606140c581fd04020c247cb41fd9ae219cc8458fc483173a7c47341858cda35c47e28449088e13a20a6c0b5001603c41be82531ae23f142129062816b0a440fe80b5096605346cb856b1d5e2dd20a6c2eb03fa2cf40fe80b5052212cc397814d030a17b42f58ad30e7a49640c584db0ac5062e05a829103fa12cc39785ed0bd6049c274857716ce425a0c2cbdb029b02d4115809d0016037c0fe82ed029a0d1439e8b190a2606149068b9e829b494417680b5052207f4259872f01e2305c1659311024e0e8490587ba816b0a440c5836b029a0bb4928897d059602d4988884d00c604f46da40b5816a02740c5836b0522053417682cb03fa25f40958d9703a249ec92c860b170a0c8c249848d09c9124e19181470b16114c273848d8a26330a05ac18b03fa1dfc2ae80b4829b12340a6818b06d60a4424981471fce2ca44268e0d0641124e1b5829111be2e1409f884d1c1a0b42246c18b06d60a447f383e9165105360c5836b0522053424688cb04123a7c5818b28891b07f4148814d025616a20a6c18b06d607f4148814d185a123424980ed07363ed2249c7bb06423c5c9888d310e6d12360c5836b165105360c5814d06d60a4424682d12232060c682813d16e6250a246c18b06d60a447f383e98302146c0c1418b83160996014809c842b02740bf8ff104ca25220e8c4b10522365c53780ec8317014406f818b03a2126c10a8cd50a421734435886717562bac4778cb522fd08560fe873f100e07460c580df00a207f40e8859501be149466d88cd10d21d841758b3d24a614d42e641d1831607f41758b3d03a2085434f83e79f8a0fa20e8c1fd0522365c39485f1076651540e88e150b820f9c7e2848d007a44f4376841f0926120a246c29116520cf618580be842b07f41488c2d0e5e31bc23393230a462ca20c5c1fd052208542f48c2d0316066442542158e7e07f410a86ff0f12292a10ac1fd031a07f466280df00a216540fe829105d62c5c7e1851302563cfc63d87bb055e0cdc7e286bd079213a42278ba50ec21d9436383450e322f441249310831707f4148807f18de30b419e818a83fb00bc0fe84fd0a02085414882eb19960d9481f848d159113f60fe821505220bac58b836509fa16a65c4945483fb0854014809d000e266c0fe85a9029a27ea2d4c0071d0107f6014802f03fa037c04e800700a230a406f800713f2406c0038d130b9a219c5758e7913ed07f6148802f042a00a404e800701be1c044fc82eb1f42333c66689f506463f0c0fe88148a731a94469450189863aba0a0c14111b5122e2f7866302360c7a10ac029013a001c245802f042a27d447a805105da05344fb80df18521cf428987fd27021d1479a83310f622e9426fc5a91325122e04e800724aa085604e8007005e014417682910e622d2c32485130e8a23045d5848b08020dac10a82cb19e627c2245c09d000e00bc6148b4b0a260a4404e8649198511ee28985cc816b05fc3bf80b488db01d44eb440989c20cca200c0df148d0fc620b841312990fae98586750ce234dc23d87ac846709cc119436585120b347f68f3e866713a45ce83c90c0a4d6211ec7b11719086634d85e9171e19bc817871481cb17c4620405180a2286c29b82e51612014450d82e50a6e039447e8aeb04320d5411e8a1d0e6622ac45988b5163e2f343d483eb0666173211ecaeb04320d141b289cd166a0ce4072893f051608f41748500847b0abc5e182ca843303946b683650eca1d8c5a1823d0432287211ec05114360b9429b80e511fa1ccc5ac88d1116622d41978bcd0f520e1411e8333925a3fac3a0421980a2286c17285370e7e1ccc45988b516c62f343d48385070208f423682190fe2204441e833300a604dc2e98703091e14e4136407d814a01f21b2c05114360b940288a1b0a6e014450d8365143a039439988a9116622d40e18aeb179a1ea467583f10d8e0d3447e8edb070a174c192832704be08f4242848b14321ab438c436581ca0d3426f8e8681cb0d9450e840111562c7c59380e4874713840698bc681cb0e8c5098365143a287c204840111562c7c0288a1b139a0dac31e874519760c8c2c788df170a43b407294ab25460a34698463d939a102450f836b0746284c1b28a1d080222ac58f828900a2286c1838d0709c24a8c3a28cbb0646163c8338d60881318f44e6828b081118f64db8365143a137c0288a1b0c3314dc7d59006881318f420489b71ff2280c20088b316c618641d18a1306ca287420088ab163e31e4159819f0a0118f62048365143a137c0288a1b0746284c4f98c8911562c7c5938745139a0c8c145863d0182232231ec0511436137c2958ce51601) (ReplayFast.packedGroup 6 0x324403a4187830e3a7a112c65319721942107c09d1532017c009837500e9082e04e8007002601d492e894683fb027400980751d12037a0ebd0d301d1072e144892318f63cfa0c5c639039628820b4c26b002601d439890cd11b20d141a6832306523f9c2008c3f013a23e412c8c6c81ef2fa4074c01300ea05fc04e800701d227dc29e8b19177a0b4c06f80f700be09f4451900681ef001c66289f681d305fc04e80f10a7a2ef458c82eb01d103c6003944281d303a402f40e1802601d402f8e0b01c2498a074c2b71532037c009807504fa12c429e835d1cd62c7c0bf809d00262c9c03a4047856e011c05e82b7008e02dca804047808e14f463a80e9013a004c03a8be9117a0adc69e918281d314f45de4047808e277c4ce8bb323e90356009877f044902de258853d01aa17a405b894b041503562588b1900fe0a7c1d940bd80262ed43c186e901d2315410c8777096214f46868253049a083c745894b186d011e023809d038e3af2023c013253601d2014c17b05f5004e0238013005e0354003809d02fe02f430d802881ab004c07b40b582fe350a01dc0070429004e0148013008e00ec4b9803b01aa004c39880f113be062c8698400807700a4023861f01aa05a4009817f013a182c01d80290bea149405a873103161004005805121a612a43a08d6717cd062e00980b500be41544b04169802603540bf809d0c1600ec01485f50a4a011c05a805f02d240b406f4169a1a62f62078c0290c3e011a06ac0290bea00ec22580470c3602f600980b515b1011e0098a07016a017c0238b3901bd011e0098a07016a002c5474029802602d439880f10802002c150802902fe0274009873101e210043c18047017a434c0058051016a017c06a801317662542014c0bd0e6203c4200800b002600a40b4818b14160a3c31289df002615043cd8b3d078e30f40eb894e83171cc407884010016014405a827900bd016e2a0805a82d3004c05a805f15ca281205ec0bd01ef1cc407884010026002c6f089f10b6a02d427d805e81e3099407b818b007614940789055035103c605a80f70076149402590d717d202d401d80f70a4a017c0c5804b21ae0a2c00980eb12c203c405a8169119e004c02881fd05432a3c50341fd816a004c02f8bab0c5a02120c5c007016a017c1a9875d00763e840178013016a454c49d40f7977205a2078c4b301e21cbc7ef80f70bd638f20b4c0b5002600ec3058e3681d7034c2708612802703ac29e803b0026062c0bf809d0a4a0d6c06f8169016a017c5ed8eeb00a2363c2c7902c831705a40098cf6830b1cfc10a416996c203ae05e801313ea27dc01780511a86004c01d80b500be05fc1ad809d01be149477540bd800e0992009c0eb00261b9c05a8be902fe0d6c04e80bd29c5053604e8007235d03ae05a8d3c802702d469e8ca705a61b9c0178051007602d402f8029013a001c47a89f913ee266c31389fb0026037c7d08cd1185239e460a868b199a2334392827f05020cc441083f10aa5029e9818068810b220c4ce407f8a7a12c40c284e706160f3201dc03b00520274003807f010a0d6c4fd80b502d23602042c03b00520274003802f0b6a182c05a805f09f627c203fc029013a001c01d802f016a017c03f82c513e101fe014809d000e00ec01780b500be037c6148bb1119a2c7c3a2832311a62f3403f808508f62bca03fc28b016a1be405340578e56122a01dc0b500fe03ac363814d0316127c259830702563564958813d020a00ec0fe8a7d01be3b1c475857108223aac466403b80fe062c0958d591f8a12cc9588057027a1ca405a830d186e39dc22a82a109d60aac1b98af300750a86095854109aa0a845ee430d80fe062c095814d013a182c25983072562041424f88eb0822156c410886908f601fc0c5812b256212cc4758d59027a250c0448fb100ae13ac153873c831703ac537818b061a048474f80df0dda2f040a680b50f42017a0c5c0eb00fe0cea0a6c0eb00fe02d42588a6f029a062c08d8316831712c429e894b00ca0c4a0a6c3c1096229bc075807f029a01a40c2818b06770c3418bc299196e279a186c28b1b2d062e0578d970bde108c18b414d878212c4537853d00fe08040c584e31a1205343958299072e483a0c5c07f096214f41e083c506760804033818b1e2e0a64543858a831701fc258853d07820f1419d820100ce29bc186818b0b150f161008319063a1cac14c920f150e0e741e243c1896203ac32d8b6e86270ee41e0830b872a2422176c66f14da108c4a5806881d70a2c07542bd89c6253c22b84490cdd03ae03f8db71b2e03ac15e802900fe36dc6cb82ed02560c2c1d980be861714f404e860b00fe02d428980f702ca1df406f80b51fc2017a075c07f05da0c6c1918db7025603ac10081471a4a01a404e845306160614273860b09190c2e03f8db715210bb6075807f1b6e04ac5c48d97040202bc1878f9681d701fc6db80eb03161cac89882988317365c093832081d701fc6db80eb051605366cb80af064103ae0a680eb08ae112433940eb80fe05343b380ea829b01fc6db812b09ca13a42a08987041d03ae03f8db7025601a407589e720f24be4497858b09d103ae03f80691b6e04ac39585e91ae6162c185407f816a0534189831502be365c03f812b024e02bc616811b1712062c18582ed03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62f793791571017e570816702c615d49b980be80b72b846e28b251d2617bc093404f800e2914005865f1975011e003891113ae28e4087810b07e100ee0cb8758805f24942ab40138b2a3b9a003c04f05de011c58c803b00260254495804f002600ec1778047005e001c15f809c805f2c640c54013808e013c009807502fe2ecc5b0809d01be00bc0038c291dcd011e027803b0096016c009807500be037c03c804702fe2bcc04e854314ea1494810404780b6017c00980df009e01e490c88d3179a233c5d58047007601fc0288095209e14d482e8ce910b9025602782ef0076012c7e1895a80ff0bbc0178e17089501e60da8ddd0456027202fc047009e0bbc01d805b1766017c04e860b00fe385c8c18cdb10d21734290853513bd017e15f804e808f00ec02d8047013a05fc06a8168808f013c01d804b21ae017c02d801300ea001c305852500f202544f880472042037a04ac01300ea3bf402f40858016014203ccefd140d013e01d807901d202140058095054200ec027809d00f203a404a801300ea017c042800b00fe182c023885317ce3a34428409580f23a5c042c04f013a00ec03c80e90c16016c009807501be033490c81bd190a0a2446a87a925062c5c289895111ee0f54772899880f300ec5f4404f9d7a00ee01d8079009e0bac5988b3d016e05fc2dd407980760bbc82a8c5912a6067ca7a80b6809f00ec027817f035202e2027c03b00b6083c11182b50efe2c4406a403b80b6004c03a8cab00762884027805f252a0b5c03c89a31cbe05fc1ba809c80f3004c03a827d05de4154653802f157e1e64503404f80b600ec5168a21120a32ac009807505d6013c82a8ca7005e27dc55f878500a202dc64f817f10ce01e4517867b10f9013e1758a21009e02740038b3d13ed013e0bf8ffe807702140288095000e00ec10a82eb000e02740bf80131f9e329c3bf8ddb01be328c1cf403b80b602140288095000e02740bf8079094632ac009807500be09f43ef88cf00760bbc62c8ca70efe013c06f403b810a014401d8094810b016c0098075001600bc11584b301be41542a0809d167a149416982eb00be29ec042827d1cd62c7c60c4095812a02d444082eb13ea266c05b817f1c9102d604a82eb20aa27d405a80b6812b152c02d8013012a0bbc82a8af3194e144c2da8de11865025604a89a11fe205fc1074095802601d404a8a7b07fe49748698ff0812b2a64009807500be09f454d87ff163e0614593809c80b7004c03a805b005e014404a805f04fa02e40bf80f101c203dc0a689f713f649744ae8b1313e214fc579899b23f62b420a6c52d00b600bc02880f1012a02e4070814d18b2061405c414d802601d402f877f0a32037a07bc05b005e03c404a80b901c2017c028801300ea0b4c8708a990946329c62c91530efe037c6ed832b06f225642ed85d724dd03c602d802f00a2025402f80f1017205fc143805f002601d41d880f681e3016c04a81df01730274105800721c10256009807500b600bc02880951a2602e40bf809d000e27dc07883291766330c2ca80de81730254175801300b602e40c5814d0efe0274003940113f6277497488c5179a005a0a6c73b0a1e150a05cc09505120bac02d85e928e652dc1b28ccb029a1c1c5c4903f0171062e017805101be16546898013174a0e7a04ac2eb0026016c01780b702fe406c07080951f9e1dfc06f8ddb0a720e7a04ac02f0fce0254a2a40e180261b6205bc09d194e01fe0098075164e23145e691530c16173202dc07f0a822c5c03f9055009202dc02d808500fe415454c80b7002605fc3bd877f01be29ec070917e810b004c04e80cd00160144869808511825002042c05f002601d44008bab12ca342c04240cd8c16033205bc07f0a82415400980750962245c0c5805f153202dc13e817f03ae027406f8a7b1d1a39aa0c5c88100fd02de03f8541016e02f67118d4f07be127456a40b780fe15042588d9b0b4e415454c8d97076602dc05e8b2d001607f205ec01320fe3e5a05bc01300ea017c13e807f20aa2a643bd85790efe014406f8b87182a1c9a03fc0b7017a2d8425887071b36515403f8b19053e020205ec013016e1dec3bf80df02fe02f417781690512385c6cb818b073e234c5e681c513ca281c28e885c838b02dc05e817f0ef61dfc0b4801301be0bbc70b82891b2e062c1cf88cf175652f43bd877f01be05fc61c8a0b08fa1484213418b8b1e3774763921d07663dca0b4c01300ea037c02f8a7b12c245fc467880105be18944b240bd816e1dec3bf80df02fe02f402f80cd12c20dec31f86be817b0a2405e8da1171102f6175945503961cf426a829302f2469205bc26b016e094c0b48e97017905a662c809d00160144305801300ea062c0b48b6d00be32740e28b99008d062e4d1818b13c905a628995010c1612a457e89e913321d0c2e68ed502d1094e13580b718b2094a135cca5016f027405b8789037a2c640098075013a02dc06f860b1d1e004c6d8807484a7027430580df002601d406684b700a2314404e80131d1e01d2066c0df00262a6406640e1992e03820dec0df00260b4c17782eb01d2182c066d14501c102de04e801300ea002c028878304a60bbc17580b7193a07140de860b1e8a12a428e80cd10d5094e39e853d04a509961518a9084a7144c04e860b0026) (q (ReplayFast.packedGroup 6 0x3cc92380f31d461d02079c007126e29144eb89691921033e00380d5006a1674003800b00a200d406a8679015a045437480f3019e30dc09886fd0e82230446288c70cce2d4c5e687a91aa6244451389d714620ca414483831ff22e844fe85cd0ba6128c30f86331bca164c0a9823d107a09843dc41158dd20d143be85bf0b7a081401a80d50cf202b407980cf1a0d03ce0038115068a1df42c7922d19b632ec40c80f2822b0174078853700ba053407840f789ca13a429d8752819f1ba40678777068a1dd42c7850f01aa02b402e8cbb01e3001c5228e8713ad033e00386e9186e02b4394872b0be217bc07b86610e2203c42de877d090646a41f080ed0bfe142c06780bf027e13a42a440cf800e033c2a440f7a06a045470040f1800e035401a859d000e005433180ad006a1ba407883711efa4042078c0070cf21d0446387a901e203ce12789d681e319e43a088c116a614dc01b40e1800e2e82056c69f186e19e401a86e901c203cc55182c9015a1c4407880f702ca345400a815d1b6e081c39585ef02360c820b2c007154616f40b293091a2d0596289853307c2064c1e8415d8a261ba455180d50016345400a82050efa081c20d8677073a0e5c20282bd0a6503ce07085370cf2035401a80f3029b491c07bca71006f299c01b40f381c214dc33c80350dd2002c028829121da0dac2c780f10e8223045d58b530e660b4c16580d71bbe1722078c0d501c200d492340e1800e30dc34f8035144e03c45fc80e081e3127c7e2828b1b36015c39740e1800e0354522800b00a200d433c87411176203c4608667144e1a7c61b86e9202e09ec07082c90e223f14074877d1a2a03c410486630cca130424189fd07c208ba078c31f020a15642088ac700ae19da074cd0d0ee2358a056d0ed09b202b468640e1800e035452286790016405c0288741118a2f3445d880f11822eac1798c37026219145068969016e15540558a310172172c278843907ae20e206ac69d0f02095c3748f9d0eae3e3c78587770892414a036cdef0b22373202ec00705ca0b5c4e04035800e1ba434d80e101ca17a497c803500ba2e3c095854705da2f0202ec6e90bd21a6c33780e104ae0174072806d040e002c2c280d50efa0dbc1848311002a02645c48429083e02cc0a4850681ab002c2f486e90d3619bc23c80d481c317a4374869b0cde0174005860909e6308201ac69b0dd217a401a87810cde017400580e10efa53e4074836b06de039418a83090622005404c84bd1ff210a423b841f0a2216142839069029103a637480e10efa53e434d85e904ee0172070c69b0dd217a4337800b0b7a03567d88c20819b2d647aa8cc2816f001c0058051141a12a44b4855280bb1a6c1c8404f84da1e5c3fa403f87720e9a00dc05d06d60a44005803f010e013c168911904a20c641908b57027a006a027c03f01160dac005852304aa43b42c78cbb009d022608c88c116a63322027c00700ba00fc005808b06d6148c101804f01da0954876858f148a39b466d8869193e173c2e689fd090a308c68b404f807e002c045836b0a460954078403f800e0a441b58089001602dc06681890e5e00fc02e8de30522002c1b58089016e03340c4872f007e01746f6403f807e03845c2403f86d6305c799803f21da1b1c169829100160fa4066818903ca05ec02e832301aa03bc26180e92146013c29285270f9d03a60038a4514722b0c51340d5800e0352070c00706d63ccc01f90ed0522002c1f480cd031205ec0ae80d58ee641c205bd31101aa1202044c0e1000e404402ec36b0522017416880890306237c12881bf00ba0382044c29106d60174168808903020944187931081130a441b5805d05960ba4044805d05220dac19082d100162dcc05b9281000e0a441b5878d21190226148836b064204f402e82d100161af407080e901e606fc686801d02f202dc3078089178a144428583f907c903ce02e813d0d7a0a441b582cb05a2022c88c8259049612f415287190c1e1134079849907ee1432079c44d1b961262074c29106d60b4407481bf04b203c665f90ec81d30a441b582d10bda2e9a070c29106d60ba4165405d86d60a44005805d0a360c6202ec05d06d60a4400580d504aa43b465f80ed0a0a17ac2fd40df8bd60e6430640d5a6220834031884c80bb0dac148800b019a080c02e40cd960602da05acb8529560a3202ec007016a43b401f805d01de1dcc00a405d80ba02d487680b90522002c1b583e919020b4c06b80cd0e6622ac4548b1f1716037c06a8a0881bf035c005829b00a1035606b800b0e8a2dc419185b1170a1bbc0ae8014819b001c0058051141a25a45d18dde8173001c49b40b582ca3434079409d801601440fa89fe80bb017487680070b1e32ec522405d813a0dac14880b50172033402e9310819b002c4268063027a34c446f40b9800e29141b5829105a225bc3778d4a816b02741b58291001602d405bc3190bc60c8205ac09d1466095400a86ef000e46f204ec36b00160224043809d02ca057429190ed27ae26240148189226a1c24304409d86d60a44168809d21da44840b08cb2813b001c148836b05a2291404e874f037238a204ec089052200742e293d706d60b2c16880870dee06fc38481cf009e183c1ca8dd4812b1ca42f885ef02420c5a03fc67100da19ba03cc79f112d) (ReplayFast.packedGroup 6 0x27aa048c0070a8d01fe0038a0c80f7001c2a44075800e27f2036c0071461017e0038a2680b7001c52b403585b2249a015c0071742001c0158a450016100401a858f0b2a014425c805b0d8e1bb460381250aea15bc212866b201a40f202dc007001629144fe802b006a10042ca8051097216842cf858f1222016c46088bb118e199c40088090f52017c4eb8c07069a0ca403a81050aea15bc0368425201a05bc034813100f61f443718a3080f71f5442c81130146132203ac00713ae12e417f83010e4a13e414282830482131ca668041075e289a036c0070802275c1a684b9148a2c942ba8b070ade1094711900d00d2384c048903501da00544e0805d06ee06da02fc4b90516078c116900d00da15d421293631f8a017a036c11f00ea049a02fcb251cfe2c1c02f801480b7001c00584010b2a01442c7802b148a2444593874508da0cbc14581e3045a02ec8068a27270224b411a805b002a247c092807b00bd00d600389fd00161004773846d006a2ec43b28eb513820d1425e829100da013403f843719860c8c9aa8cf100a2417c25180ca80ff001c07489110f5e0cbc661406d800e1b845184035800e328c4fe402b800e29144fe800b0802244432286fd149e28344b484a101d23b9c236802b00a2330c1978035086e1ebc5188bad009a233c46688d70cce2c7c0f08d26809b35b412387b8806b001c488832f26c60d143b28aab119e234c3338bcd1a4e37ec2e583ef08be08f2015c4a10016100432286fd174a35b40158899173d00ae003800b08023b9c2368ba5176227041488765068a3d3c3638eb509ae289c27a85e90d361d1403f8b5c8017191401a80d500560274026800b00a201b465d404d800e293c3ae8a9d0016014437e8911148a289c5188a0d12d227f406580e91172033c89b83af193e21ac4348bab163e20842d18f35009a02da067c84515ea199c5c588691182168c2e58f35047902b62a9855902a240aa04ec02b015a035401a86e9013a17bc25a866f0822033c29b800b00a203cc30e8a070b220392079c537001601446f78a0501cb12a46838553225200da067c0070bde19bc2148411003a002c0288a45144e28c450680b7019e175c254885f0ff201fc68a87df118a09ec7b2409d8016014437480d5006a02b4015809f01fa039404e87ca81cb001c05c8e23148a28344b480f304f203944e08cc301020ba488040fd800e002c028809f1bda1eac51340e98662330a065c69319b6311443484390b95027e0038a31140e02762c88cba805702b406a80350dd2027c065802b01fa04048c6402b8dd202b406580e5097a0b2404f80d5013a00ac2f792e10e7102761458aa31a2a00543be81c90b1e0414074809d1d2a217a015c0070dd202b406580e5097a16f4015849508e21524284402b8dd202b40658115001603542c285bd01ca12f401a802b0c86142c1f0847724b20f3c22c814c805716f400580d50b0a0454065936d0dd202b407284bd006a279c01580691c2605367e2828b23aa0abc0e987188057107c22c848307f200aa080c0cb006a1ba405680d501fa453c04f40fd9546039429d8c1f0b4e1e9400a40cb806a035408a809f019603f46a988ab163e187465640fd966e28a2065c00b00a203f492380cb1d464782065c0e105d2257c58f8cad164e175c5548e511391027e003800b01aa291401a8a27022a014437e809f13ae2c9c46088c70cce1ea406589eb18d227f412780fd8962366c00582e90512365c07683b3017e0b2c157815f224d032e0038a4513ae2c9c46387a9019612c429d8d9b0b4e401c596907f13820ba4144927104ca0aba065c00707da275c59388c5179a230433388bb1462175c48889fd09462e843198de5098e3e5464f83af019203140a985d30b2620f411e87b90f1e079c141818f035a1efa04fc007022a02b406a86e900160394551936d097a027c2c7877d21da345406589eb07c24c2424a81930a221614241809924b249ec20f80691f8a0522065c007006a402a04fc0070dd202b414582c901aa291407490ed00ba001c37480d5006a02b4522800b05920a2c07490ed138203943be8d15097a28c4513891100a21bf40a687450e823cd419183310d261ecc3e2815d098a307c2608d970766040468b8631013e21ac33980cb0f9a0c543ce80fc82bb001c48887b308b6175c4fe84a30c3e27ac11e83e1152a172c498886a829b001c4628bcd0202327c4fe4101800e307c08040e98016014468680e9040e07241918673020a1d1420888a50aad045600380ad01aa00d4374800b00a204540a6877d0b1e05741038b790ce219cc191872b0822072408285570ff223146f6874514890576003814d0dd200d406a877d0b1e02b46f68a4513ae26a45938329118a231c5e687a90b9e244c46c414d822a022c05686e900160db48be824d239e17bc21784450e3104563748d0d0efa04540a6801502c602b4005815d208e019c2228bee82bb1ba43be8d15015a19bc33990530e52134410f83fd0e31053605686e908ee11c43398719043e302208ac0070dd234343be80ad006a045407290ed1a2a12f4288814d0e5617bc92c9256829b02b4374866f25f2053208acd0d0dd21df406a8035022905362378c08822b0d146f680f1800e26a417080f0819f001c52289d7016e229459340ad815a19e406a8035019e))) (q (q (ReplayFast.packedGroup 6 0x128c887403f81e6051c007806d0802328c6ad40278802001c14182f3037a0a14392827b01e6176408a8ceb007e233c4698667179a327c0e982d50e5e13140708c5300da17d408a87af004e1e3c2658621071203040988c030be500fe392803e82131c9408a87571e161d54178803f8b2a36c40ff88cc801f17d40c78075028e0e7433c800f058a0c043ad803f021213a478583c3005d0426200846d069a03cc036891b119a202c19182c501de01dc2718109062611e408b853b026b187c04e41178b1e144c200834d01e601b448d88d50f5232fc37d838312262df2084c14308da0c8c0829175201234e417f815f01ca09ec15382ca81df0c54912805080ef391c64d92a1062500fe1808b96805f027430f806c801f17d40c7807501e6051c20086870d0a19ec08a86790b2a00bc2368117001e08d403b83550ed2233c46688d311aa20044108bcd0f5200fc00a85cf0b9a144c0a88535017208f4258824121621d6c117810901de4484285403f880216541aa8769119a208446a87a911a62f34467880108da01d403b81150b9e1734242851302a214d405c8241047a0f84858875b045e00fc084c0e500ba0e041c281350fb208e201fc4b10bf61434076839b0809003e08b85f5031e01d40178147080203cc2ec800f08da03cc20a845b0b2a1d845bf88cd090e2084443809d0aa6155c32c849f095204140f2807f048242c419d831f0e560a641ef803e801f045c017846d028e10042ca80f30d0e1a1433d811500da356c46988d5179a17345bf861f047a123c41e87b90212003c1ab815701ba0392007c5951ab62334410811516fe187c11e848f107a1ee40848555095201fc24f809d0a262354148800f068a06140ab80d71791003e2ca8d5b119a2084467887b11aa04545bf861f047a123c41e882b0f720d5c08481570aae155406b841709520f6c0078b5a822f051c0038400805f051c20081c1028e100408a80f30d0a1a1c01788210b2a045a017c8871042051c200859501e61a1c34285d9022a00bc0a380f30d0e176432584010b2a0d34405820510420bcc2aa8047204508163928551060900be32c855303e212b401741178dba1b7c3238557021a042c08b41c1919a31420a3c5f5073a063c3c0814721aa01d20a3c4c501c202142fa84a301e6063c1ce87810bb2051c102807f072a0b240de85f71de5051e04284c50f0219e46268c4f028e07041b742058a2a17d4079839d0d0e1a142ec84ed03a61bc43778015066608121b8c62102610cce04284a901e6045457a882110ae07fc62b84c703ea09ec23680a50abe04140b786a0840b145427681d31795011e2368283008d07fe41081ff082e154a0ffc82110ae07d41418924830f0314013408b86e243d4043808b0512021437a923b040a1cbc2f780ed01a20b441288cd30ce60ccc0328449025a1d6c15380be8303032411e406385d20a243ad9271055e06cc0c8819b097a34944c040199a1a0a24042850f003212c46cb8eaf076603b405f898d0a22057c20e836b0ede11dc0968063131500662878289010a07fc3798e9f0ede2eec07782cb05d223e40df854f003a17c40c08675066601940b68019030d07fe68682890efa43b420e839f0e52119c25e866f10b607fc20f806923da4d621cfc77d083a0a24757872f0bde03b4288850b07c201ea1cec0f301aa19ec02f439781e619f406a43958f0211940088d0c86970d2c1c04391897a185c68a8d5886f7343407780ed0a120f8c00a437989463d0a158c2e9056102b639280ac86ef02e42e640bd8a7602f214bcda1052d0dd62a5858a86e7152c2e3436f8a96161a00cc54b00310db62a5894286cb152c261435b8a9610d219dc54b08650cce2a5842e825b152c09643178a961702028c57300a10c562b68050862715bc0284127824e0142188c57700a10c362bd8050861715fc02843098ac2014208fc11f00a104960928050860f159402843018af2014217dc42100a10bc62be805085df16dc02842ed88560142175c5b300a10b7e216805085bb109402842d795c2014216ac4b900a10b162598050857f1bf402d42bd8946278214ec78105390ad61488bfa85470b5460a42a18ace01d214fd14b00d90a6e16e807e852f065c199428f887e20920e6c4a303990a1e227874684ef0ce45e94027804e24f2135c06716cd09960138934829f13b40a74261852e25e212cc5e909dd095e2588c7284a70a443d6424f85d23182126c3551271092e29b80ba848f12c427b42418b023c0a117c2970b05038e35380e2825f04bc095422d977e0352115caa908d908a6a1280f284470b9407942158a6e017a109ca5d00e9083e2ba80508417144423883fd07c9080e312809c83fb17ac2f680ec83cf03540f1c06d03c3189c09841df81a603da003c0070f45075e003822883a7001c4b441cf800e25c20e5c007154d07260039256838b001c69441bd800e13e2020c007008106de0038472836b001c75841ad800e084a0d4c007180d063e0038e6c8317001c6a84185800e4d9a0c1c00727d505fe0038e5282f7001c9664179800e4c1a0b4c00714a1059e0038a5482cb001c715415d800e42920a8c0071a2d053600382f08263001c4d44115800e2442080c0070f1503f6003854481e7001c51c40e5800e270206ac007147d033e00387868177001c522409d800e) (ReplayFast.packedGroup 6 0x86392805f022a026c1a6835306aa0d5c2368277004202ec33e868b014a01144348b1f0e8a24b4198815e808b02942e985cd1cc6118c2cd892d0f7a011446087c70f9a039a052c8cd11a62c7c5e6892d0b99026e26282e10e4a017c08a809b08da09dc01080bb0cfa1a2c5ac83310f661ebc02a87c5007e210c46788d30f9a2f346c2804502a5026e08a808711a623545e687a91fd6010e170821b219a2f5c1c0832702e5008633c8437088210f434480bb21621d6c18085950b9e3aec2a9400980ea011c2008723001e017c079867900120e5c06a810101761a0433f802080131bf40708075011a04c4170804708021c9400780f3022a01b40048acd1236087446788cd11a623543338b1f179a1ea47f5838504c6010c6298172808724b464f4009808e1004003806d001e017c16181a10332038403a808d02621c9413d80f3022a19e41a2834d08da010c05d80cf01fa00241d48045013a3f943038485092e17ac6e78fc5024e08fa021cb97166a041409f802d05dd00261a9834d05c21c9434480fd01360324052896d00861f0441380090c5a0eda161c00f00be0384023872501e601b403a8401022a19e430783a901fa02ec1618c9312350b0e2008345069a153c23640fd8d161a24161408d808e1004392800f00be03cc08a8679011a1a2c34480fd00ea03840cf806d0c1e0ea4161c4c7108a2bd43338aeb10d2230473188e1123503f6007805f0cf203f4121c19f165e180c30740fd831a06f2046c00f00be19e405d808d04ee06f40cf8da1032e49c412190f31e1502b618582ee811b038403a800f0176011c200872500be03cc0cf806d000e023423681bd19d650a446780c10cce1322046c4010672243c93880c102f61324549891a808f09ec007805f0cf2011c0de808d033e02b405d8277172e0ce448791ed1c3a52ac9c78067275502b602380e5001e017c046819f050209fc13e81bd010a1c9407981150cf22cbc30783a90c0601d407080ad098d0236007804701ca06f4140827f04fa03f4042827b00be03cc33c8131029a03c405d806d05861a24345867d0e4a1c8c08a807501c202b493f8f95011a21a4064869102a503c613b83390571011e19d8085008e164c2cb80fd0e4a03cc1b6873f003603c4236828505062c9c1a482f7008222ec20b880f0ab10db60f380ba867703f4007805f031a0cce02f8071833e0ba4038404781fa011c007805f00da06340428679060f04c4161c1ed022f12c429d83c71d9a3edc4a58197080e019c1ba4047810a1c94007805f00ea038408b8c9f018221a443888210f5250a40fa855302620414170821b008e006c1b58b3481fb0214392800f00be01fc0e980b9058601d407e8117193e030413c886b01ca199c5d594291a4e13c4024806d07520f4c1ea840b01390b0e03f81d301720b0413b81bd1b42065c2048d068583021405d827919860394194801b08d90aa65aa8add20c908d61e491d5034223ea0f9c5eb1aa904260f290b106310086010810908d907b6316809c815b1a2c4228667101e230466e896d07e21f4c05641e7872a079a0c7c6810cfe1eba026caeb0b5a01320b9c05511221a620a3c62700d9025e04b80d080d7144c07081511dd202e2016c7250b2a39843b04027824e0c1c2f5872e801f19e407986850d0e17d40c78147001e009c016817308da100433d8683172e0b04035890f01821c940f988cf010d064e3b186df03d901ae169846d0672131413d85f501e6100408a82a900d608fc09f833303260ba40d180e10206019c161836f06120c1c093872f074201b4288891b159a01fc4678813026e22da0c9c333027e041420080e5032601a417885951f763a0a0c9c4012546066c1be823503250cce09f836d032a0bbe178806883270394140827f026204fc2fa84c5022a068c033836f0612049c1c480010f2621040f688d3179a18e404e81530326454a160c02708da17d40c78339001e00b4262827b05730ab415794ab047f35c473f802883e7199c2fb84cc83db35b45a187d0810f246c036406b810e00a4035417382e605ea0bbc1310c4201b20b9c345098a09ec23685f502070ce46698b3529560abc15982e9188d00b62fa818f004e11b400784c5028e19e408184a100fe00b41a2817b0672334c0318c470a9d00b601680e500da0dc40078103094201fc2fa818f004e11b433c833900c500b60078103028e1004003806d004e03cc34382b7005a167c3b588cf119a2004443817300ba0ae20b9c4010b3e1294253800700da03cc08a81af0f2e1fbc11f8abd08ba2dfa016c4a5094e17641028687022a05cc2d0876b119a221c0bb81af0f2e00b20bbc5a10ed6233c40080dd058105ce1028115117e325425084a50d0a17645ad861f0bf20f6c4168831106a21643cf841903da2af40bb888c8207051c200806d004e003c07986870bb21f7c467891b080203cc03680071c12167c2d0859b0bb2215c43c87df111208141a983550fa21ef43f6882f020607cc0b9800916b6187c1ed41038fa220d42ec8abd184e00241c9810316b508162ca84a31c11057e4b38760807f35b44838762804f003c07981470d0e1a1401f84010b3e16842ca802701e6176408a834d00da001c48d88cf119a1f7c72c880b110e129c0af81ef038307c4020415f85fa309c1938c2e82af0bbc1758014822f)) (q (ReplayFast.packedGroup 6 0xce4149813b01ae01b407d8289069e37f416681bb037202046cb83a1074a03cc0778459090a373c200841d1baa12440bc434f85a60174170813105120b3c39742fb80ba0b0c149c2e1026250a40cf94e109c2034c6e18f0a827704ec170813082770b4c02e82c3067610041568d2505120b3c19980d300d2090403f82930172020409d82fb15f203bc080924c8677448c02d4333855e13a41e18f0a860f448c7b142cf896204ac149c1b905250ab619f941282770a2416788a7068a0d342368339167e0abc156813b0442140c00342c3805e017a160c5970fa10ade1a784d282e70d343b58173119a07ac4439204853339e4200423186020b143ae858f020208c213bcb0f06020b143ae8101173608c63aa875904620c541898ab7283509be176831484c7388c865808084b71cac2f885ef0715095e16e867484ab047c11a8dbd024d08d616f85ef0cdd087e39585ef024e0c7a10dd0a100a1085e2c78314840b0814337420d8cde4be4102c2dd00d107fe001820283f30b7418a41e3823e01420d6c6270c4604c2001c3c70006298a0d4c1010eb1000e0d48003187a10220d4cc3d078e2644531872b09c213a44bf86c0833b091c2708256830b127c25183148303049c189417f82ee017a0b9c4a3069a1dac4668821039a07fa07ec2d50bf501ae206847f1fa5011610f826f1a6d00860e2806c801f177ca4840098cf2003c02f804501aa0024010806b0139033613c807e80d726440f14021808a0082030c62500d90086036862501a900260108401001e002404280f300da011406a80750cf203842ef84a31de60ea40d6805e808b03cc03685df004210040428009001e017c33c8017224602ec022807f03a612a43ee87e111761f8c3fc8b270e8a340c2aa846d06460274082828b047e39f2022c0210802003c00b867900be01840729123017604a4022846d09760394094846d09623f7c164805d053201ac040809b0646033204dc2af0566067c0a6406b8de21bbc3b7898500290186042805f031a0c1c03640178dfa03cc03685df004210040428009001e017c33c80750946005c05d878100c20e5416480e508da5244002813080c301d4251806d00fe074c0bf915300d612ac4358c6718c60f541ec828e802f0084200873f002e01fc0e991530581005e37e80f30d121a2c39f80210802021403a84a30012003c02f811500c2006c2368b27118223143338bcd0666005c0708c9f0992174c2c9818080c31a2c03a84a300da177c08a86790fc2215c1bc87f90ffe0cc44b68061033e183c07083a91de501860728075094604540988a99035601840d883510f72250473a401780ea14a409884ed0e7e021415b801b08da2c9c46088c5118e1f345e687a90c66114400b8461193d01ae8a98ef28087055c1894021804201d43ae8009001e017c079867900da001c021809b01fa02940b980bb019e0e5c0ce82710e3e061424283230e8a01ac462419d80ea1d7400380f300da029402f809b02e602ec0d480cf1b1a09cc106819d064630c41a2817b05224c44a5594288353015402f419d8eba017c145819f24e234da0c2c71f1b1a1c5c12d8255063a0c6408f872b17ea23fa0b9c2d50bbe1d74064810100aa04242c781571ab609c4466888702be05cc18582f10ea201a40ce81f9046505ce3ad80512162104434684450cb20a6438c81e504b60c820afc309024e1d6c2f583bf2161042602a8107023e049c2f5868d0c0e23fc2298314820f0c4c107830b05e21a34218943300d211bc139843a81fb003c00480210086026c003806d00ea03cc084846d01ca071c2ef875d00be045433c81a919d61cfc46788cd11aa39643ef880b110e1e543d480fd06460874193875b0eae0c2c1788101033e01a437e823302e6079472740fd86ba34e417e80fd03de085c0f8867f0f2e041c2cf848916fd0426236800f00be00240108043038e03cc03685df000e01d408a8ceb069a233c46688d50fbe202c3d48a8501fa1c141c140fd85fa07bc10b81f110aa1fc443040d18f3e010441d94e6813703cc036820500e9010e003806d004201d40798009001e017c021846d014a026c10282d5052217ec7ef85eb03fa034409380fd06260bac0ab8185223503f616a8fdf0bf617ac093829103fa02fc15380e6813704c43ae80e502f6026a073c2d5052217ec7ef80271cfe26240ab9301041e0f8474c40c9a15e1d5c17890b0814b01fc0e992ba813706ac0728a991885010e0108007001e33ac02188d3088201ae5e680e10ba5010e098811519d60d3446a87a9008501562f68d228043008405d800f00be1d7400480f30cf209dc0cb90d108da01ac080806d00be011c1a68acd12360c9c4698055179a3faa046c4370212393a02ac6fd022a015410e817280ab0d3402f81150dfa011c0b98edb042e3a82010c75d0e7e03cc344868b0cfa0e5c007805f022a19e4022806d000e011c0108323066206a402a8843011a18b40988b2f033e138435791d4811b0a2c079809d02a60f1c5c78e7d10ce3edc2f5823f15d639e4093404780ba0b840c68130804301b456683a30eba1cfc06780210b9a219c5758d5b00d900863ae817b031a0d34236829103a616547638247046a321c60881cb0bd607f401380be8013003c02f80f30cf2011c200808d02620024010804582a202e412384e1171d) (ReplayFast.packedGroup 6 0x4be90f861d24f103ee0e9837681ef4ed4467406f8bde108c337405785ba0144010c255024a1bb200ec021003a448c785858100de016a00ec12f00423c2c02b824101720fb42c0806f086e0ce4191801d01f61ccc45588a911662d3c4108aeb17162f340a086450ef603dc08089db14221bf41a48f89095200bc69589550ba105065758241028228ac4ed8a11147a0fcc2ec84a915f200bc3ee841105ee156a097c0211e16015c12083c30b0201bc19c8323003a03ec16284e901de0b7405c873311522d3c575812b145618741bf412b869a49cc90c40dba40e486202bc02106723c2c07d801d0b0201bc0a8873306462d3c02b80da81ef2d941a680f708d635ac4e540f786ae0d541a687d1139620d4671404f94860d344ea4021803a013c0cb81770041021e44189ca8043013c0cb833b0042013c3bd81970602007407d810102fa29ec0438215167628aa043cd2d0295013e010875b0d3a3a6c02d4021810e008201dc34519a629ea010c02101ee00ec02783011a4a0764095853b09ce0ee471182b3012206540768ad50a1602fc1f0816106e504ae02780b90602007407d873311662f340a4404f804203dc01d801d025e013c1448237055d013e02784e90772388c15982af029a064440f404f8e5a04ac02790b482770144723831281ef008401d80f702760c040bc801d034607ec04581a99d2a233a0d1c71d01a60904034853b051608bc1108b6901020f7c6118495002a35dc67741798076016a09dc0d3025f1d6409d875a81ef007401d812f01ee05de69294131bd905260178376825f034c00e812f14a5050690c9275161d03de05c801d191602e44598bcd01ee0c0401785cc81ef22a457580d3008a29ec07b812f95961d6a07bc27707e501160bc8b96804300840cb8307004234940cb801d008a504c38540458042065c180801d01f6011409780f681230acc0ca8090825f065c2c08d25045e04ba022c0fb003a0084180819701ee008400e81971ec61c740258d25051601141108bcf2762226a048c091056504be14591d50123066c0e4402f8b221654508402180423a6c3ad869d1ec5008601791230041022e2ca921880af487c31a927c805f022c14487590eb6015c258865d005d022e045805780761d6c3ac81011596034c048805681ef054439988a915d602f406dcb6b145502f653d8b0e8117007401d8151096203ec3ac875b020200bc5658edd16ee022c53d873311522bac90c8b0f042d022e0f1859515f638da01dc03b03720402017c4b109d2034c09d401d81f600bc144801d0ef6022c19183391e161d44037846d058609041e1807f01ee02148918d9703a602e4097812b02de02f403680d5095204540988e2101b6206c2e88bab090a13c41e98a4c825f0ecc27440f79e16090403f833908da0c8c200834d244e2e0a045c02f003a1dec144811501ee02140dd805f02823494097874d282602640988c4700da237c236801900fe074c05c84a9113e173200cc08b0031050614491230a06034c15782e919ed03de017801d0ef6040434e81b90eb6017c07b8d24803b00bc00e8d25067e065c02f80f7a82605da037cf0b1b421adc1e48475166613a200ec0fb003a03dc19c806f03bd03de00e8087035102f617482ce80df11b419180831db6205c5758c010b2a08c2010c1bb1ec5007607d91230802008400e832306723c2c2368241069a3b6c687807e803b06e48918401005e0a243ad86b515961acc06982b3055e0ba40d18c47003a01bc03f81d3017238642368fa304ba1c441298d7119a6047c1a2835b062e2a7c0a0406f896203da02bc1cb09ca0e643a94021858600bc0c68020809f0abc0c8814c805f013c017877b0202021407280fb00ae349409787510e9a09e403f806f017a3fe404c825b03360532037c0e5010a035413c807f00de11b41a3809d009633ec43887a9219a0e14098825f03362f3c9d881dc8133365c1d982b280df0a2c03792cf04022dbc74f80150c6219ca02bc04f005e1dec08080850376039402b846d1ec60264258853b1b36169a04cc07f017212a40e98c8280af0ce41458b9700de140c35586a907ce0264069814d029247540c8812b00ae046c2c484e91ff20ee4048404fa24605ec200802f0d3a1bf40dd80e5022a03ec14983011a4a3a0c2ca8211119e233446a88010f520e14036817d037a06dc53b85e104720a8c25781af009d05f634e817d0ef61d44692828b26da057411081c88527039459c807f09622e5c9ac875b037a11b41918edb1032205c4058aeb05fe3a0c08282dd00a100be01781df8802021e89181bb00b500be0dd816701ca00bc1808e8311aa1ea446688871a4a1c741a981bb00be03ec1c2825f067e03cc004806d000e481431081e50262066c5e7402f81ca077c0dd80fb01ca0d4c079802f010d077e59c807e805f432446a87a900be12c41c083230eb62b2c38881df184600ba0ddc1971b420a5c20480d316464d643ad83c9166506e635681971b424d6414b84090eb6019403382ab1b7d05e63ac813b9596040207dc2e500ba0a2416982e102620ab407d8f0b00d2034c15740fb85a601741708131059e0ab4692828901f60ccc17d40fb80ba0b8409882ad1a4a0a4c07d875b00ca2b2c02d40fb827603ec1e182fa827701741498c7f00b503ee02e82e102620ab469282d3059e)))) (q (q (ReplayFast.packedGroup 6 0x1bf495a89bd0452326445488b515d62a043d4803b13a622845a18d6d04fa09143dc80790c561fc40cb403b804e020c51e801d13f24ad44de8c9911522bac5c18a0905aa0114356803f0122055a013c0270baa014401d82d51a0d00ee01385df007628d2028c0270bbe28d4028802700c6011453d85e70bbe1c8c2ea80830d5a2cbc54c8733115622a457a880b15d62a044508b430dbe19344dd89051b4a27446b680d92105014602280830d5a018c013872105160ce45cb8a6106160bc40648b00804f011401380510106007489d807a80a302bc0138045010628d4028891900ef05ac3568b2f29c250a42f287290ea201da028c0af00c6009c51a8a1101060114172873311522e2c04692c713de2464356805500960b5c890815f0b86379c24a84790e32014413980ac81af32c448c40c9832a01a2057c027014a00ea055c2d5190e0a442fd85eb03fa049c055818102ae0d9c88d40ab81921d4407340a581060114356801d014a01ec2c780f7243101ee16a8d0703fa321c35685110a1601ec00283f9012e183c15281a1015a1d6a052c33901ce2e5a01dc0630076029455d88ce80ef01dc07740a58256036a01dc06301060114356801d172e0c2c178806905ca0684399890f0a9e22ac45480c1068a2bd45758f53216d009e031803b004d02362c7891900971ab4084805505ad009e4e28c9911522a044558af505b2020c02286ad003a009c16a808d05aa271404186ad02ae02444ed8ce7160a2f940cf85e504e2069406b81dd0096100c1fd850c81230a2c19c8b97061239fa046c9c5193222a454088ab1016020c02286ad007e276c6738a7b04fa2cbc0cf8055020e17ac08280af11ba0bfa01fc083008a1ab41458339172e042418582f100d206840ae4027938a284401f81f707520a2c5cb8fb706160bc40138f5300d20304135403f953a131a01dcc8b11522bac71b8c8b0b3e011403180830d5a17d437e873f1156221c01f89bb0dae246c4508345049a00ec1458b97011a223c0f2830b05e2194c03482110d3100fe45a87a911522a041a982d9184a1d8c01f8193120a1b7c3f8809110b2069c0cb40918dbe2414455879505b222d43d488b3179a2bd42d0859f0f22215c3c9827d26822e5c18582f11602131c1d68069075604dc1088e3880c7018c00e8a01008a3e844fb809103521d82048c58f0b3627c416a8d0703fa142c03d800500b1018e00e8a0113660d4c16c87331bae22a2022c01d01c2040c00e8075008a100402f8083002e1bf4251859501e6045403680071cf2382430f802d119e233446982bd0156199c4438bcd1bca131c55a92050c66172c1d7823d02ea07a40204045803a0384081840101e6020c00e8017036a001c0368075008a1c940528091119a221c328841111a62f340b5805f01fe327c036805f0b1e06143a8874d00c60dc207fc01d00ea100404186fd02f608e431088cf11aa20043d480a981ca1c9408a805d188606c40cb81af10b21fca022c103080203cc041801d002e06d4003807500be01b40508091119a221c3288411119e1f7c902817503ca199c6f2804505aa045437e8c5301520c542c782eb16fa117407f846d03d6187c11e40ff8672094a054c30b05e2131c26480690422061a048c40119d61d8c0dd846c808b100400e8239119e23343ef888704f606f4902833903ca0c7c08f94ab008a024417740a1822a01fc0e980a501fe2d545d680a9119e23343338bab110e379476092050ca20f5c0ba80a0847721040a94137826e054c1c38381107a08ec3dc410382062dda0efc4a303be233c46688d30cce20845e684c704ab154c2e5838d082a0fd414741df89461d842d58db10dba264c2e687d510d621a433381119042132408881f4820700742b38c8d003a040c0ef8566848332644dc4155a59605544dc41dfa2a222ca081c0830dfa00742b381df048209546a988a915d633ac3b189cf068a040a12ac01d0ace020c37e81df048209541a2834d0206336212ac1a90ec509061208353115a4aca120c241137205543b1424195de07e630e8c991375077e2d08dff0ebe4d1436f890705ca1fc464488b50f5218dc0cb416ba1923e74056410185e207e2041c083020219a402d40d1993225ea041c16b01aa01b402d80830c4a077c04e408382d601b400483f301060404079805b04822334443920511a62f34467801d00ea177c072879501a203842e640d18b2a167c2d080c908da06f40f78e5901a1090614c8ceb019211b211cc17b0ec505ae6a988a915d6016c1f99213020233ac11c82db019205aa11cca37145e275473c80c8846f0ce43ab40c9a15e03241858b22808b0ce4022417381e6177c004811502e508c600e8566845f097c38f422195d62a041108e9d114108865758a810b56085e1b18928840b29ec45588a915d647bc45084a327ce4d020fbd1d913b5077e00281ac83b3484c3b188cf16a61ccc0e5c53104250016a14819f29c2050ca7a8b23000907260c18130832f0e147f4838080cf29f40cb806726b106ee00e834502f6040e145810283730b6458241b7894637920d1c2d91375065e53e820480f301e43724195834207da0c0c2d7030105f63ff86c71016433a0bcc17900061fda0bcc003150505de4598bcd10c6281a0b0c115001203cc364822482970d247784149872a016a0a0c00b00b5) (q (ReplayFast.packedGroup 6 0xebc1418797108206dc31a88b3179a054a000c4a30c6a176447689af193222ac00088b2807f432419c828b046e2b2c8f6813f047d00ee00e8d8a8063007400b8781010a0b2444189f0805b005c042801d005a240451289f5144626e406884a305b222ac45488b3116a2c0457a880b1042221c3c88a81179a1ea426386330fca00c41ff89cf006a376403e827d113a38c401387930f1e0c943e8818f07e21b3c0f786548063021416c84a31602030451183390516243c11f81050ab207d420984170b1e419c0148cd3068a01f431d8264805b005c042801d0c5e24344fd8a37137e326425185d9115622cc31a800195ea215c5e681b7000208ea013c27d0296346417f810f0161005e013801d002e01d42008595005a11b46518c50805b009c00e801700ea128c200859500760a2419c80311941005e00b8083007e00b41738b1516ed00b6013801d007e280425189210106005c34e8c8911562bd426383a91a3600b201fcd2d004d00ee013801d007e020c00b8045162a2a64013801d0076280449084a3191222ac57a8aa5098d00ee01d8017008a0bcc12c403b803a03840418017008a2c5454c80270c8a1bf400e873311522bac01d85ab09461654031889880971ccc4548aeb00764b2c251861d03862262022c027003a00b401fc40100ea2abc072402d997607ec2ca8027802e020c013802d00960962016c017004e00fc12c4027805a017c0418017004e011401684010106005c013804b08da0d343b288d3179a007464f8074808b01b434e80771e164d64185806928260dc201fc083002e1a74028801701061a7401090b118fa0b5c022803f168a081c10f917c807f42c418e8201007e1d6a022c69d004242c4022820f04020b7c4794027805a03940bd805f0802020c00b869d004e01b423685d700ca0b4c54c806705e20b743ad832300ee1d9419588cd093e086a03bc58f03a60b5408040678d3a3c2c9ac830b00d209cc0cd81db0465019600e80e1005a10040bd8d69005a10040418017004e11b402f806d0bae06f4072817b003a01d408a869d0c8a163c0e9859f0b420b540809359061601a41088065101a206c43588cf006a0d7c2eb87b90fa21f543f687af076a3bcc25388bf0226023c18287ff02e221d47f585fc80cb20043ef88bf122900b60fd8083002e00b4025812f00ce08c40418017005a0b94295804b0d3a1ccc4548aeb044e36c46758b830b1e1b1c032823506160bc4034861d140a0b546cd80ed0416459c6f64067846214ac0418017005a012c37e89d105ca191439988a9116a2bac3d48ceb16860d841ee807880cb4d6403281010e52019a025c69d0042012c028c2f105ba015c47582d680970a5414890b118fa0c6c18f82d706d2080400a806905da0c2c0f1404582020c4c01fc30b00d100b6016852b003a0a82016c02d03f500d61938380805b020c00b8027003a1bf41508a7b0c8a00b401f88ab11522bac01a8da8807f18741204035803a020c37e8017004e0a8453d8645005a089c45086110d3a163c63880350d8e08d4711859f0b421ee43f88857093e04047859359061601a4108803f137207e445a87a90c4226540cd8a59038e065a01fc5a10b3e31c43dc87f105b2326431588b504da4d4a01ac27d115900063928f99000100b651089bb13a207e416c827d124e22a42d08aeb1502085a013c69d00420ce45cb8d7106160bc49a74017803a03840138083003a005c03a8035007e01d425184010b2a03cc144806d000e177c73c81731c1200b4466846d020a221c19c89630ca500fe25184010b2a03cc08a817b01ca1d9466388cf119a234c3338821110e1e445e684c903ea07342a9863300da001c051855f082a105c2ef86530f2607a43e84035804e020c00e8045006a00fc200846d069a03cc03a806d1236234c5e68c9f0b1e01ec0e9403f806a009c07984010106007400b8075008a17d403680070156177c03f81d316aa128446788cd05522eb433388870ca2208c6934035804e100400e8075006a233c01f81bd08da011404188d50f522004466817b0d5a072437e81c7165e01b400385d50152215a01fc0450106009c01a88d3179a007403a828b01e2327c0a6858f009500d60138401000e08e2013c01d01c200d40138045003a00fc5008c8d094622ac57a84c9018228d4a148918807f00fc0138083008a1bf400e807701161ccc2fa80510445022e4548aeb011501de4e481a918a100fe01f8a35006a035c022403f85e6009c04180450bea1bf401f8051145a03dc031c59509be16ac3ea8bcb09462bd408840518b2a077a01fc027003a16547d080f70ec100d600e80e1004e020c022801d007e00d45008a3d138a276c2518c9904fa1c34455403594f617d437e8035017a233c46688d316a620845e687330452128c2ca82550946324c5874035936627242ca8034807f009c64588a915d600fc51e8e83137900fe0228c8b1156208457a802701061ab42fa801d007e28044e284a305b21e4451a84c71602177c44e83a901821e5413d8339172e1794487823f027e26b4082836f0ab210dc20b862d04c900fe0138c8b11522bac2ca8e3680773a0c4d94027803a03840228083004e28f401d803f00a202949154051919e2d4c399807705c6269201fc03b008a02ac0138a3d1412166c65d403b804e00744fc8a3d0106) (ReplayFast.packedGroup 6 0xd40138013009e26bc82d8b1513a6177c10280f4809f004c53d8035009e02ec06fc0f1130502ee2f4869b162a2e3c063404f804e00d4027940d033a02ea027c035162a416a009c013009e40e4048c0e10e65013e01a801313922a2c82d4013804e00d40c6801320b5009e01383f3004e00d402780f713a228bc04892170a261fdc7d684bf01bd03de013804f0c46275430c89be809f03b4013803501ee013c6c981d8809f188c02740f7804e00d42f4862b0c46093c4d340f5991a2722078caeb1502228448d8615268206e44de40b5a13a1cca013c0b5004e276c07b8a00804f01ec05a803501da03d416a80f10c56009c4cd899701ef0ca42958c1c804f29ec076807b006a038439988ab11522c7c57587411142246c33c86c7162a2cbc2f289bd26821c542f59149004d03d629b8733115622a458f8aeb0e8247f433c86c70dae48ac2f48b15004103c607680b5006a18ac744822b132e2a1460e40b5806a02d451a89db01de18644e240ef831a246205ac03501da02d453d80ef033a0f1c29b8c210e6622a4575891b245503be0768629138e16bc1949253186102d601a818d00f602d429b873311522bac8fe86c70dae086491540b5806a067405a40db85aa533201ac0a916ee036c077803511562c7c8f040ef8c3a03b674489d081bf14c44fb40db8152036c070873311562c7c9bb861d23c1036e05480db19c2037c30e8e891469037e30c89b881b7036c054c0a900c9036e6f68ce10652014429280d98a6e1f3a028c2e9051212c46cb872f1d5e0ecc12d80ed056202fc09e805081af0194068c62300cd000629d8247078e053c0a2840f092e000202cc5df06f20162067c6bd1afa01a2064c1f10606154432b40c7816a1902062c3691e5d02f6221832f0d2d02ee4e5934115d902d63158629133102ce4b6874081630c3403440af8c560112056c62900ad02ae09080be800300041ba402b800200aa054c00110ed02960008cac81470004125401b8002006a00fc001003d0246000829e811f000486c408d8002392a045c00102c9020e000919480fb000451d407b8002033a03cc001138501de00080ba80e700044ff406780022902032c0011465018e0008a4880af00044f640538002283a028c0010685011600089aa807f00044ec403b842a1f3a01ac1690e6500b6188869f00ad00a63638ac4804f2a04575835d11ca1d92010c67102461c5c1248274803b16ac4a289071b2900668a980010176074c6614017823e30dc0104011862a0b7c0c0400f895a12bc3c987eb07e200442ab400585aa055c1378313024a0052000c0190002007400b80050052003c03881e6801f00a40138259000201b400b8085004e11b40de80e5003a01d401485f50946002407985df001e075c3ee8ef30fb604c443488450752222c31984c9005a035436481610c4a36b43298053018e105c0f88264805b1ab42f24027800200a400b800506720a2c03680270d460e445c440278002005c002802701aa002407985df0d92078400b80850672007400080750052128c0cf890f018252ac2648d71110a2112014c005002e052400b81410002017c03685d7002e021400e807509460024079802908da06f40e787db1de62114433888b075e13243198ab501ca045402e80c50f922c32014c001002e01b402f8005004e186c06a40278f020b22008c59305810036145814d057100160138029000201b400e807500fe074c00b800502620a2431380d50f02119400886ad1f3a003401f4005a8520014060809d0a2e01b2014c00100be01b41b88001003a01d402f807f03a601b445c809d004e016c1748289002e021400e878108ca43240d9836f1596125c38a86ef083a1c3a013c00100fe005c042801d00ea128c07281d309f500060008019803a0382000c017010a00740008027051200a435185e9171200641b2802d16a2096419c82b4805b50a40cf80df016500a664580170002009c01a839500520a2404288ab15ea00b425184c9098e03041d4803b097a341c2f581fd017e2dcc0968341027e0acc300875a806b00d4645403f9f6e09d40df829d05761b4a01ac01d002e0214013875d153a00b40bb800111562bd426480c1285200c671f8072805b009c000801d13ee18ac314899b000a2772014c289002e007419c836b11be2e1405a854f0052419c1288cbf08d20b42013c001004e00fc12c4027991600fc00b8085005a128c00088ab115222cc45a8af515022f343d484c70752009c3c08cd711261ab42f282871e15009e2518af50992131c56b8027146e26f411489d30b7228b431987e5160a09f403e838f0f91009e2518af515ae056c16c8031145e274494a81b9006a009a01fc017010a00b4251800106720a2c5308b010182026a01dc28d1c4e3eda018c89d04fa3572016c017000200744d982d90e6622a45408b8b13ee084c3c086ad006200344e485e5277d009e13e8e31110e2084405879110ae009c192802d021e043449282f507e219fc366402d8ab2193c1824001802e050400b800100b644ec2324001802e021400e802d0f0200fc00089cf13ea26e4251827d00763262000c017005a1e0401f8085003a00044fc89bd13a60144251827d00772fac45540018076005c04286fd0002014402288aa80a31ccc30e81a2808b02142518af501ea176442b8285098e))) (q (q (ReplayFast.packedGroup 6 0x3841458048804b004c04284a300460004005801b00ba01f4070819f051600fc00fd4190565007600080130016006c011807d01c2067c1458d7f136600fc53382b3115652ac58f8b3f1a2a1bbc24a87410cf2015438c827325e9004e01180010026019403186230c5618a4033804500ae01f458a893300e6023400f8aef1919005e0008d9105ca50648ea40138046004c437819f005e084c000828b01c20b943998c1d1fe622ac191867915ea0acc09985e4802700bc01185f50dfa005c17280c71c8a00d425180131c5a00cc3998b01183a22ac454802506622bd458f8aeb003900ce2988e44802700042f480e30d363de46aa89030c1209d47e280690332004c08d8033002a2cfc1b4814c806b005c01782e5004600d40008e45018e008c14580e1191222ac57a8b1f0e8a1d04191867903e600ec000828b018252ac267823f075200e201ac0350001005e017802300020a2c00b803d1a2635fc251804300ba01266458b011156030458f8c790135010e00b802f007a35fc25180231a2650a406082e5160100f60118001126600f200bc023005e005c01e403f80020cd419b80ce802f000412794290e5217aca558016807b00bc0708023162a067c000828b191622ac4548af5163e2bac041874506460acc099803880770a34159812703424eaa017c023006200bc0bc8fac805f008c000807d018e06741e380eb006e00bc65d4037858a0122018c02300020a2c2f48c05066e034c04d818d10de3adc063402380b602a417285370046002c01f40238a6e0b94054873311662d8c01188ab163e2bd401d8567057e046460e87410c8a00c410e85c9176e31947a485f70d2d00c65bb82e5015200ec2b38ded057e4b8c02d807b01c21ccc4558b1f0e8219e401e8037006100f6000828b05d203146ce86ed123a005201dc05b0076002c01e403b807600f6172808880774b8c6f6805b00a6010c01d85371916027c454861d15d6012c515403b80b6014c6f692e300861724254800126da0a2c174803b059e01ec29b8317007a49c415780d3010230dc03483b900de108c24b84590e3e13740ea806a807b00041458fc5066e0f0c34f849702da1c543768369012a021c040803d0155021e0008fc50646108c1d3867507a60c3c77c8744808700049b684b100b229bc29d84b100020a2c16380431f8a01a409f894b1cfe2cfc1dc837d02c63802021c53b09620f0c24b84e71846020200bd4e1066e1af458a8016803b007402189f8803b007405940438e8a1d0405e8ed080430a2c16a80fd1fbe17ac0fe8127017e384c35e8017012e0a9c0738e7f0085005e49985e517e204ea002c69b0bd2240c58a8017004200140ab820f08923f12041ca01023a47ba03ec19f04861abc35e80d323a9012602484e880a70004029828b058a00b400b8fc51ae2311c04c407989620a2c01680171f8a39fc6b88005040202c2008c2c505160ba401d9413055e096c00880d304c635dc03483bd1b72170a02cc4b105160ba401d85fb03a217bc12d82cb07660cf2029c2c500020a2c9b6802d002e3f14034831b01a60c340ac404b940a1694965404986220c34053402185aa01ec14585e9002e240c01083eb02ae19ac1074035806a0b5c6784037806e16540aa40378c3a14ac4dd80370b2a0b64322804a807f1ccc5908118806b005c01a403b8322098201bc11911822d4c01b40318002005c01a8001002e0a2c16b80311ae239fc59f8b4506fa083c0b1866b0cda0b7c3328e01041900d61048c7d0be23f1434f8256806300041918fc5092e000400b869f05ba1c5410786c70b1e3332013c2cf0512307c20e8c1721ea0dec165400185ca0002009c4950dd61c62000c00101ae0004013801301c21ccc4558b1f0e824a1c33c85e9165e0244009c0011f5a009c00083c7199222ac58f80130e824a1c144867914e62e22009c013010a000458f87410e8a19e410e8991022e14dc39988a911662a045c58b63179a00d4011832d00621a3c3f287b11c7e26d41ac829a80631afc5058977137d009e02d800180020194057800100ca004c0518027015a002c03e803f010a022c03c827d0062067402984a91b5d00c60398d530946242a013c0a900030004a068151228d0006009800b000200ec0138085033a00c402c80868077004c04285370e6622ac4548b1f17162c9c01a4031833a038439988ab15ea2c7c3a08679007500060138001018e067c0c6824f29c2023c2f5808307961792000c0270026021404580490122000429b873311562c7c01880a48123038404387330c5622ac746899681170a240cf818d049e50a4a7082e909fe020c0a18dfd00d2107413986ef092a10ea043c9f71ece029202cc62b132e26944ca832904fa0162027c18d00e100ee04280710bca0ea401d8ed10c3226ca01dced1139100d604389ae804f004c0058525004e18744e8832901b1009e4e783290075004e009806501a2004c01f8035004e018c03280af162a038404680b4804f004c031803f00ca00d4013807901162c5404688a1119e18a44008057250a0674029402780ca0634057401380260fcc0768013006a357419486231b2608b460e4013806a004c51a89db004e04a44e24027865203bc3a288c116a60242009c0ed002629ec0138035009e037c19486fd0c8a2c54315899504fa1d1411088ba809f) (ReplayFast.packedGroup 6 0x133406080f923aa2f94236400f800e000c000800900da10040bd86d1263500360038001000a01b4006800b001e07fc098400f8002051c003400d8002001c03681ad001617a40068001013a00040308006801b0f1c53140098002001c005806d001a0024236801b0bd2093c0f040098002001c006800900ea002c036800f00e206b2007c001000601fc0e98e84801b001c000800300da1004368800b051206b417494e1001a0c8c61d82ca801b0a240cf818d09fd002e002805a80130004002800702ce01b40c681ac800f001400080d4800b00040018005001600240038cdb10d2000407d4007800600040098005010a01b400580f300121bf400a80750e82128c46088c3118a231c333888b179a1ea455a8011001e001c0988a990c5a03840068c5306463f142e98387086e099c11e40078002000c0028085001603cc00480150022003c3a088c10cce01d4003819f01c23b447ca83a9018216642f240118002000c002800b0012021403680f3002a1d04461888b156a231c3d488c5179a22ec407880900ea128c00385df0036013c236813101c20ca4170858d11b218cc5ac8267002100560008005000e002c004806d09620054072801708da01f45b7813109c2091c0f64017917a000a00ac0010006004c0038047000a0214036800b01e6177c004801b031a11b40988c190652230c45d88c71116202440787a9156a2f5c2c688d906961ef413380110e4a03244394011802600040088015082e250408581390606030c0e040158ab20be432b401180020a1414182f70082105c2ac40078002000c009801101ca0014005800900da017c00380750c3e02142518741118a2f34460866701e6177c37e80e11bca24c411d401180020014005801b08da00040018013000a002c004806d00be001c03a861f010a128c07987411186222c55a88c5179a230433385df0dfa03846298de50c66054c112883d0db61ee2003c001000a021400380e5019a0004036805f026a00040018007000a021400580f30012003c02e80e50e822304400806d0dfa004439281b1095a12bc461888b00be307c68a80150b1e1534014877c802b000c0098001183e34541458ff90012021403680f30e82230c4458ab5118a2f3445d85cf090a308c2f9816f03121e4c0208321056e037408287b68023000c0008085001e01b43a088c311162ad4460805f0bbe1f7c09a8003000212c414580e5010a1d04461888b07da14ec60f8d150022163c285877d109e1b1c6a340118006004c3a088c5179a31142e78413082e024c247400f8002000c00980e500da1d04461888b156a22ec40788090bbe11b40de81cf06520d1c3fd82fd021607ac0f881ef001d001e0018013000200140058009010a01b407987411186222c55a88bb101e017c2ef801b08da001c03f81d3016e12a45c0887d082e1774086810f0db60102003c00100da017c1b88001000a017c036813505d214ec01340058002000c0088005080200ac00340118006000400284010022001e004800719a100460008011002a01b2002c001000a007c010801701e60024200800700da177c000840100320c8c00e40218002007c008806d00fa04c40f683c701d600da00fc00300020014236832900320004236801100da007c00ac0010bd21a6c58a8b8f0389001600180010022100416a8023000a00240038015004200960bd931a802b0004008802300da01f400a813080470004236801f00060004200846d069a0ca4008806d0bd21a6c58a80db0262039454c81bd030606ac0be8c42803b000c14587412636230c1a2888b20520c6200ac62d033a0272008c001002a0044036800100be000420086fd0002000c009807f0b4a12a405c80cb175a03a400e83550dc62ffc6188baf11a60cbc11e943e803b000c25485a50196007466d885110d223346818f6108c63daa00ec00300261a542e687af009a219a008c00100da100402f80150022005c0798009000e000403f80750942175c8a980a0802f00040154011800201b402f83710002100400e801500fe0b1402f81d316720394174937f002e00b405882c5005a3f140084015800205fc00080030026007402f84010dfa071c00a8595002e00ac02c80e500ba05ec7418eeb16b2234c46a86950d260cc45e687a90f6217342e783850fe620fc29a94b4802b000400e801502f6008c03c802a8047000400184010012001c98d40158002000c00e828b00da017c2eb84010dfa0ba40628d9d002a055c011802b01c203cc00480070232005c30f931b19b6230c2d0835510d2233444585d30ca210e42314023800201b402f930902690076000846d003e01b402f802b003a0dc200fc00100061004004800720490076000800308da100403d834d06520074028807f03a602e45c1902111a6235433c8bcd0f5217441c18485045d0076000800308da017474440178002000c20080f3000e333a009c0010229000e03b80018002008c00180650c4618ac3148067008a015c03e802500e5000e0008013000621bc005801b003a00cc0068017191500760018001002621bc005801b14be008c14580eb0136332400bc3231639000e009808500460004145819f003a000c10981cb09464ed400b88c100361d1402e8323003d000e7d680230062000a00ec013010a007425180230002002c00d805d00fa)) (q (ReplayFast.packedGroup 2 0x22bc3a0828104fe230446188c70cce222c3d48ab51b5a105c209879304ca0adc26682690ad20e02008c005000e000c000806d01e61b241cb8009004a1002007c001000e01b40d680030002002c2f4800d00ea0024072819f03162cbc1698a631b2219e41d483bb1c46003c0428ce50e82230433388011da2) (ReplayFast.packedGroup 1 0x2001c0368203000a000400180070026003403a800b0bea0024072806d07da003c1cb80f30bbe017400880850946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h32 h46 h48 h52 h58 h59 h61 h64 h76 h90 h115 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1039,Z4122,Z1039,Z1039⟩,Z1836,Z2574⟩,⟨⟨(R u71 Z308 71),Z3792,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),(R u71 Z2004 71),Z2757⟩,⟨⟨(R (R u12 Z552 12) u16 16),Z3925,(R (R u12 Z552 12) u16 16),(R (R u12 Z552 12) u16 16)⟩,(R Z1452 u61 61),Z2203,(R u52 Z2865 52)⟩,⟨⟨(R u65 Z830 65),Z4005,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1610 u16 16) 32) u64 64),Z2372,Z3292⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u70 Z1089 70),(R Z4147 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1883,(R u52 Z2651 52)⟩,⟨⟨(R u1 Z370 1),Z3839,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1301 90),(R u57 Z2067 57),Z2783⟩,⟨⟨Z618,Z3941,Z618,Z618⟩,(R Z1480 u125 125),(R u48 (R u12 Z2230 12) 48),(R u57 Z2926 57)⟩,⟨⟨(R u90 Z889 90),Z4041,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u65 Z1682 65),(R u48 Z2392 48),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1126 7),Z4163,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),(R u52 Z2667 52)⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,(R Z1348 u59 59),(R u121 Z2109 121),Z2803⟩,⟨⟨(R u70 Z670 70),Z3965,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1526 90),Z2263,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z948 u115 115),Z4074,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1727,(R Z2429 u112 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3739,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1165 32),(R u7 Z1967 7),Z2732⟩,⟨⟨(R u12 Z484 12),Z3901,(R u12 Z484 12),(R u12 Z484 12)⟩,(R u32 (R u12 Z1392 12) 32),Z2161,Z2823⟩,⟨⟨(R u71 Z727 71),Z3985,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,Z2306,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z1002 u116 116),Z4104,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1777,(R u57 Z2502 57),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1048,Z4127,Z1048,Z1048⟩,(R Z1848 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3805,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u90 Z1246 90) 121),(R u48 Z2019 48),Z2761⟩,⟨⟨Z584,Z3929,Z584,Z584⟩,Z1456,(R Z2217 u123 123),Z2887⟩,⟨⟨(R u65 Z837 65),Z4009,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,(R Z2378 u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1097 70),Z4151,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,(R u52 Z2655 52)⟩,⟨⟨(R u1 Z382 1),Z3858,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u90 Z1309 90),(R u57 Z2076 57),Z2787⟩,⟨⟨(R Z627 u69 69),Z3949,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),(R u48 Z2234 48),(R u121 Z2942 121)⟩,⟨⟨Z903,Z4045,Z903,Z903⟩,Z1693,Z2396,Z3339⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3710,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1139 71),Z4167,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R u12 Z434 12),Z3880,(R u12 Z434 12),(R u12 Z434 12)⟩,(R Z1370 u123 123),(R (R Z2140 u46 46) u58 58),Z2807⟩,⟨⟨Z682,Z3969,Z682,Z682⟩,(R u32 Z1536 32),(R (R Z2275 u76 76) u112 112),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u52 Z958 52),Z4079,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1736,(R Z2433 u112 112),Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1178 32),(R u7 Z1974 7),Z2739⟩,⟨⟨Z512,Z3909,Z512,Z512⟩,(R u90 Z1403 90),(R Z2168 u122 122),Z2834⟩,⟨⟨Z735,Z3991,Z735,Z735⟩,Z1572,Z2315,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1008,Z4109,Z1008,Z1008⟩,(R Z1797 u115 115),(R u121 Z2519 121),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1852,(R u52 Z2595 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3817,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1255 121),Z2038,Z2768⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1465,(R Z2222 u123 123),Z2899⟩,⟨⟨(R u90 Z873 90),Z4013,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u1 Z1650 1),(R u48 Z2383 48),Z3318⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨(R u70 Z1103 70),(R Z4155 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),(R u52 Z2659 52)⟩,⟨⟨(R u65 Z402 65),Z3862,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u90 Z1319 90) u122 122),(R u121 Z2093 121),Z2792⟩,⟨⟨Z633,Z3955,Z633,Z633⟩,(R u32 Z1497 32),(R u12 Z2239 12),Z3052⟩,⟨⟨Z916,Z4065,Z916,Z916⟩,Z1704,Z2408,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3718,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u90 Z457 90),Z3884,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1374 u123 123),Z2144,Z2811⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1540 32),Z2294,Z3200⟩,⟨⟨Z980,(R Z4084 u115 115),Z980,Z980⟩,Z1744,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3439⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3764,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1196,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R Z521 u76 76),Z3915,(R Z521 u76 76),(R Z521 u76 76)⟩,(R (R Z1426 u76 76) u96 96),(R Z2191 u59 59),Z2841⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,(R Z2326 u125 125),Z3247⟩,⟨⟨Z1022,Z4113,Z1022,Z1022⟩,(R u52 Z1802 52),(R u121 Z2532 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1071 6),Z4136,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1874 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3830,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),(R Z2059 u112 112),Z2779⟩,⟨⟨Z610,Z3937,Z610,Z610⟩,(R Z1476 u125 125),Z2226,(R Z2908 u116 116)⟩,⟨⟨(R u90 Z880 90),Z4036,(R u90 Z880 90),(R u90 Z880 90)⟩,(R u65 Z1675 65),(R u48 Z2387 48),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),(R u52 Z2663 52)⟩,⟨⟨(R u65 Z409 65),Z3868,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1344 u59 59),(R u121 Z2102 121),Z2797⟩,⟨⟨(R (R Z656 u16 16) u46 46),Z3959,(R (R Z656 u16 16) u46 46),(R (R Z656 u16 16) u46 46)⟩,(R u90 Z1514 90),(R u12 Z2243 12),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z926,Z4070,Z926,Z926⟩,Z1721,Z2422,Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3724,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),Z1952,(R Z2726 u61 61)⟩,⟨⟨(R u12 Z477 12),Z3896,(R u12 Z477 12),(R u12 Z477 12)⟩,(R u32 Z1382 32),Z2152,Z2818⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1545,(R (R Z2301 u46 46) u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z998,Z4088,Z998,Z998⟩,Z1763,(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3786,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1214 u96 96),(R u71 Z1999 71),Z2753⟩,⟨⟨(R u12 Z531 12),Z3919,(R u12 Z531 12),(R u12 Z531 12)⟩,Z1442,(R Z2196 u59 59),(R Z2857 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u96 96),Z2361,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z1032,Z4118,Z1032,Z1032⟩,Z1827,(R u52 Z2554 52),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,Z1840,Z2577⟩,⟨⟨(R u71 Z309 71),Z3794,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),Z2005,Z2758⟩,⟨⟨(R (R u12 Z553 12) u16 16),Z3926,(R (R u12 Z553 12) u16 16),(R (R u12 Z553 12) u16 16)⟩,(R Z1453 u61 61),Z2205,Z2869⟩,⟨⟨(R u65 Z832 65),Z4006,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1611 u16 16) 32) u64 64),Z2374,Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1091 70),Z4148,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1884,(R u52 Z2652 52)⟩,⟨⟨(R u1 Z373 1),Z3840,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u90 Z1303 90),(R u57 Z2070 57),Z2784⟩,⟨⟨Z619,Z3942,Z619,Z619⟩,Z1481,Z2231,(R u57 Z2927 57)⟩,⟨⟨Z894,(R Z4042 u115 115),Z894,Z894⟩,(R u65 Z1684 65),Z2393,Z3333⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u7 Z1127 7),Z4164,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R u52 Z2673 52)⟩,⟨⟨(R u12 Z422 12),Z3877,(R u12 Z422 12),(R u12 Z422 12)⟩,Z1354,Z2112,Z2804⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u96 96),(R (R Z2271 u76 76) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z949 u115 115),Z4075,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1730,(R Z2430 u112 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1168 32),(R u7 Z1968 7),Z2733⟩,⟨⟨Z490,Z3902,Z490,Z490⟩,(R u32 Z1393 32),(R Z2164 u122 122),Z2824⟩,⟨⟨(R u71 Z729 71),Z3986,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1552,Z2307,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z1003 u116 116),Z4106,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1783,(R u57 Z2503 57),Z3486⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1051 u69 69),Z4128,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1849 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3806,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u90 Z1249 90) 121),(R u48 Z2025 48),Z2762⟩,⟨⟨Z590,Z3930,Z590,Z590⟩,Z1457,(R Z2219 u123 123),Z2888⟩,⟨⟨Z840,Z4010,Z840,Z840⟩,(R u1 Z1644 1),(R Z2379 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1099 70),Z4152,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,(R u52 Z2656 52)⟩,⟨⟨(R u1 Z385 1),Z3859,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1312 90),(R u57 Z2078 57),Z2788⟩,⟨⟨(R Z628 u69 69),Z3950,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1490,(R u48 Z2235 48),(R u121 Z2943 121)⟩,⟨⟨Z907,Z4046,Z907,Z907⟩,Z1695,Z2398,Z3341⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3713,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2710⟩,⟨⟨(R Z446 u26 26),Z3881,(R Z446 u26 26),(R Z446 u26 26)⟩,(R Z1371 u123 123),(R Z2141 u58 58),Z2808⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,(R u32 Z1537 32),Z2276,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z972,Z4080,Z972,Z972⟩,Z1741,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3760,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1181 32),(R u7 Z1977 7),Z2742⟩,⟨⟨Z513,Z3910,Z513,Z513⟩,(R u90 Z1405 90),(R Z2169 u122 122),Z2835⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3992,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,Z1573,Z2317,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1013,Z4110,Z1013,Z1013⟩,(R Z1798 u115 115),(R u121 Z2522 121),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1060 6),Z4133,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1860,(R u52 Z2600 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3823,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1257 121),Z2040,Z2770⟩,⟨⟨(R Z602 u5 5),Z3934,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1466,Z2223,Z2900⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,(R u1 Z1653 1),(R u48 Z2384 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z4156 u115 115),Z1105,Z1105⟩,(R Z1902 u69 69),(R u52 Z2660 52)⟩,⟨⟨(R u65 Z403 65),Z3863,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R u90 Z1320 90) u122 122),(R u121 Z2096 121),Z2793⟩,⟨⟨(R u6 Z638 6),Z3956,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1506 u26 26),(R u48 Z2240 48),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z919,Z4066,Z919,Z919⟩,Z1707,Z2419,Z3375⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3719,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R u90 Z466 90),Z3885,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1375,Z2145,Z2812⟩,⟨⟨(R u7 Z704 7),Z3974,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1541 32),(R (R Z2297 u46 46) u61 61),Z3204⟩,⟨⟨Z988,Z4085,Z988,Z988⟩,Z1746,(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),Z3441⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3775,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R Z522 u76 76),Z3916,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1428,(R Z2193 u59 59),Z2846⟩,⟨⟨(R u1 Z804 1),Z3996,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,(R Z2327 u125 125),Z3257⟩,⟨⟨(R Z1025 u5 5),Z4114,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u52 Z1805 52),(R Z2537 u115 115),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1875 u5 5),(R u52 Z2648 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3833,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1296 90),(R Z2061 u112 112),Z2780⟩,⟨⟨Z612,Z3938,Z612,Z612⟩,(R Z1477 u125 125),(R u12 Z2227 12),Z2909⟩,⟨⟨(R u90 Z882 90),Z4037,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u65 Z1676 65),(R u48 Z2388 48),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),(R u52 Z2664 52)⟩,⟨⟨(R u65 Z411 65),Z3873,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1345 u59 59),(R u121 Z2104 121),Z2800⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2251,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z929,(R Z4071 u115 115),Z929,Z929⟩,Z1722,Z2424,Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3733,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),Z1958,Z2727⟩,⟨⟨(R u12 Z478 12),Z3897,(R u12 Z478 12),(R u12 Z478 12)⟩,(R u12 Z1383 12),Z2154,Z2819⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,(R Z2302 u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z999 u116 116),Z4089,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1768,(R u57 Z2496 57),Z3458⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3787,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1216,(R u71 Z2000 71),Z2754⟩,⟨⟨(R u12 Z537 12),Z3920,(R u12 Z537 12),(R u12 Z537 12)⟩,Z1449,Z2198,(R Z2858 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u96 96),Z2362,(R Z3261 u125 125)⟩,⟨⟨Z1034,Z4119,Z1034,Z1034⟩,Z1829,(R u52 Z2557 52),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1043,Z4125,Z1043,Z1043⟩,(R Z1846 u116 116),Z2586⟩,⟨⟨(R u71 Z310 71),Z3801,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),Z2011,Z2759⟩,⟨⟨Z580,(R Z3927 u115 115),Z580,Z580⟩,(R Z1454 u61 61),Z2209,(R u52 Z2872 52)⟩,⟨⟨(R u65 Z834 65),Z4007,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 (R Z1612 u16 16) 32) u64 64),(R Z2376 u112 112),Z3301⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1093 70),Z4149,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1886,(R u52 Z2653 52)⟩,⟨⟨(R u1 Z376 1),Z3841,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u90 Z1306 90),(R u57 Z2072 57),Z2785⟩,⟨⟨Z622,Z3945,Z622,Z622⟩,(R u32 Z1483 32),(R u12 Z2232 12),(R u57 Z2928 57)⟩,⟨⟨Z898,Z4043,Z898,Z898⟩,(R u65 Z1685 65),Z2394,Z3335⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3707,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1129 7),Z4165,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨(R u12 Z425 12),Z3878,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1360,Z2117,Z2805⟩,⟨⟨(R u70 Z677 70),(R Z3967 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R (R Z2272 u76 76) u112 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z950 u115 115),Z4076,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1731,(R Z2431 u112 112),Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1172 32),(R u7 Z1971 7),Z2736⟩,⟨⟨Z493,Z3905,Z493,Z493⟩,(R u32 (R u12 Z1394 12) 32),(R Z2166 u122 122),Z2829⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1553,Z2309,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1004,(R Z4107 u115 115),Z1004,Z1004⟩,(R Z1795 u115 115),(R u57 Z2505 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1850 u116 116),(R Z2592 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3809,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u90 Z1251 90) 121),(R u48 Z2028 48),Z2764⟩,⟨⟨Z596,Z3931,Z596,Z596⟩,Z1460,(R Z2220 u123 123),Z2893⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R u1 Z1647 1),(R Z2381 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1100 70),(R Z4153 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,(R u52 Z2657 52)⟩,⟨⟨(R u65 Z396 65),Z3860,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 Z1317 90) u122 122),(R u57 Z2081 57),Z2790⟩,⟨⟨(R Z630 u69 69),Z3951,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1491,(R u48 (R u12 Z2236 12) 48),(R u121 Z2944 121)⟩,⟨⟨Z911,Z4047,Z911,Z911⟩,Z1698,Z2399,Z3353⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3715,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2713⟩,⟨⟨(R u90 Z453 90),Z3882,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1372 u123 123),(R (R Z2142 u46 46) u58 58),Z2809⟩,⟨⟨(R u7 Z697 7),Z3971,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1538 32),Z2287,Z3198⟩,⟨⟨Z978,Z4081,Z978,Z978⟩,Z1742,(R (R u48 (R (R Z2458 u16 16) u46 46) 48) u64 64),Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3762,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1186,(R u7 Z1978 7),Z2745⟩,⟨⟨Z516,Z3911,Z516,Z516⟩,Z1410,Z2170,Z2836⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3993,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,Z1575,(R Z2323 u125 125),Z3245⟩,⟨⟨Z1017,Z4111,Z1017,Z1017⟩,Z1799,(R u121 Z2523 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1063 6),(R Z4134 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1866,(R u52 Z2601 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3824,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),Z2043,Z2771⟩,⟨⟨Z607,Z3935,Z607,Z607⟩,Z1468,(R u48 Z2224 48),(R Z2906 u116 116)⟩,⟨⟨(R u90 Z876 90),Z4033,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u65 Z1670 65),(R u48 Z2385 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R Z4157 u115 115),Z1110,Z1110⟩,(R Z1903 u69 69),(R u52 Z2661 52)⟩,⟨⟨(R u65 Z405 65),Z3864,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 Z1321 90) u122 122),(R u121 Z2098 121),Z2794⟩,⟨⟨(R u6 Z641 6),Z3957,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1512 90),(R u48 (R u12 Z2241 12) 48),Z3097⟩,⟨⟨Z921,Z4067,Z921,Z921⟩,Z1710,Z2420,Z3376⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3721,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨(R Z469 u76 76),Z3886,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u32 Z1380 32),Z2147,Z2813⟩,⟨⟨(R u7 Z706 7),Z3975,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1543 32),(R (R Z2299 u46 46) u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z989,Z4086,Z989,Z989⟩,Z1754,Z2488,Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3776,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1210 u96 96),(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R Z524 u76 76),Z3917,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1436,(R Z2194 u59 59),Z2847⟩,⟨⟨(R u1 Z809 1),Z3997,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1581 u96 96),(R Z2328 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z1027 u5 5),Z4116,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u52 Z1811 52),Z2541,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1880,(R u52 Z2649 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1297 90),(R Z2063 u112 112),Z2781⟩,⟨⟨Z613,Z3939,Z613,Z613⟩,(R Z1478 u125 125),(R u48 Z2228 48),(R Z2910 u116 116)⟩,⟨⟨Z884,Z4038,Z884,Z884⟩,(R u65 Z1679 65),(R u48 Z2389 48),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),(R u52 Z2665 52)⟩,⟨⟨(R u65 Z412 65),Z3874,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1346 u59 59),(R u121 Z2106 121),Z2801⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2252,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z935,Z4072,Z935,Z935⟩,Z1724,Z2425,Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3735,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,(R u7 Z1962 7),Z2729⟩,⟨⟨(R u12 Z480 12),Z3898,(R u12 Z480 12),(R u12 Z480 12)⟩,Z1384,Z2156,Z2820⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2303,Z3211⟩,⟨⟨(R Z1000 u116 116),Z4102,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1773,(R u57 Z2497 57),Z3460⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3789,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1229 57),(R u71 Z2002 71),Z2755⟩,⟨⟨(R (R u12 Z550 12) u16 16),Z3921,(R (R u12 Z550 12) u16 16),(R (R u12 Z550 12) u16 16)⟩,(R Z1450 u61 61),Z2200,Z2859⟩,⟨⟨(R u65 Z826 65),(R Z4003 u115 115),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1585 u96 96),Z2363,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z1035,Z4120,Z1035,Z1035⟩,Z1830,(R Z2566 u58 58),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1045,(R Z4126 u115 115),Z1045,Z1045⟩,Z1847,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1237 u26 26),(R u48 Z2016 48),Z2760⟩,⟨⟨Z583,(R Z3928 u115 115),Z583,Z583⟩,Z1455,Z2214,(R u52 Z2878 52)⟩,⟨⟨(R u65 Z835 65),Z4008,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1613 u16 16) 32) u64 64),(R Z2377 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3635,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1095 70),Z4150,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,(R u52 Z2654 52)⟩,⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 Z1307 90),(R u57 Z2074 57),Z2786⟩,⟨⟨Z625,Z3946,Z625,Z625⟩,(R u32 Z1484 32),(R u12 Z2233 12),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z900,Z4044,Z900,Z900⟩,Z1687,Z2395,Z3337⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨(R u7 Z1130 7),Z4166,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨Z428,Z3879,Z428,Z428⟩,Z1365,(R (R Z2138 u46 46) u58 58),Z2806⟩,⟨⟨(R u70 Z679 70),(R Z3968 u115 115),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1535 32),(R (R Z2274 u76 76) u112 112),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z951,Z4078,Z951,Z951⟩,Z1733,(R Z2432 u112 112),Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1174 32),(R u7 Z1973 7),Z2738⟩,⟨⟨Z500,Z3906,Z500,Z500⟩,(R u12 Z1395 12),(R Z2167 u122 122),Z2831⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2311,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1006,Z4108,Z1006,Z1006⟩,(R Z1796 u115 115),(R u57 Z2506 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1054 u69 69),Z4130,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1851 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z315,Z3816,Z315,Z315⟩,(R u121 (R u90 Z1252 90) 121),Z2034,Z2767⟩,⟨⟨Z599,Z3932,Z599,Z599⟩,Z1462,(R Z2221 u123 123),Z2894⟩,⟨⟨Z852,Z4012,Z852,Z852⟩,(R u1 Z1649 1),Z2382,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1102 70),(R Z4154 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),(R u52 Z2658 52)⟩,⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 Z1318 90) u122 122),(R u57 Z2083 57),Z2791⟩,⟨⟨(R Z631 u69 69),Z3952,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1496 32),(R u12 Z2238 12),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z913,Z4063,Z913,Z913⟩,Z1701,Z2401,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3716,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2719⟩,⟨⟨Z454,Z3883,Z454,Z454⟩,(R Z1373 u123 123),(R (R Z2143 u46 46) u58 58),Z2810⟩,⟨⟨(R u7 Z700 7),Z3972,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1539 32),Z2289,Z3199⟩,⟨⟨Z979,Z4083,Z979,Z979⟩,Z1743,(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64),Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3763,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨Z519,Z3912,Z519,Z519⟩,(R u90 Z1416 90),Z2188,Z2840⟩,⟨⟨Z792,Z3994,Z792,Z792⟩,Z1576,(R Z2325 u125 125),Z3246⟩,⟨⟨Z1019,Z4112,Z1019,Z1019⟩,Z1800,(R u121 Z2531 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1067 6),Z4135,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1869,(R u52 Z2604 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3825,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),Z2049,Z2776⟩,⟨⟨Z609,Z3936,Z609,Z609⟩,Z1471,Z2225,(R Z2907 u116 116)⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,(R u65 Z1673 65),(R u48 Z2386 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,(R u52 Z2662 52)⟩,⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1322,(R u121 Z2100 121),Z2796⟩,⟨⟨(R u6 Z650 6),Z3958,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1513 90),(R u48 (R u12 Z2242 12) 48),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z925,Z4068,Z925,Z925⟩,Z1716,Z2421,Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3722,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u70 Z1951 70),(R Z2725 u61 61)⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,(R u32 (R u12 Z1381 12) 32),Z2150,Z2817⟩,⟨⟨(R Z709 u16 16),Z3976,(R Z709 u16 16),(R Z709 u16 16)⟩,(R u32 Z1544 32),(R (R Z2300 u46 46) u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z991,Z4087,Z991,Z991⟩,Z1760,(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3778,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1213 u96 96),(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R Z525 u76 76),Z3918,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1440,(R Z2195 u59 59),(R Z2855 u115 115)⟩,⟨⟨Z814,Z3998,Z814,Z814⟩,(R Z1582 u96 96),Z2360,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z1031,(R Z4117 u115 115),Z1031,Z1031⟩,Z1826,(R u52 Z2553 52),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1881,(R u52 Z2650 52)⟩,⟨⟨Z368,Z3837,Z368,Z368⟩,(R u90 Z1298 90),Z2064,Z2782⟩,⟨⟨Z616,Z3940,Z616,Z616⟩,(R Z1479 u125 125),(R u48 Z2229 48),(R Z2911 u116 116)⟩,⟨⟨(R u90 Z886 90),Z4039,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u65 Z1681 65),(R u48 Z2390 48),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1122 7),Z4162,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),(R u52 Z2666 52)⟩,⟨⟨Z417,Z3875,Z417,Z417⟩,(R Z1347 u59 59),(R u121 Z2107 121),Z2802⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1525 90),Z2257,Z3158⟩,⟨⟨(R Z947 u115 115),Z4073,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1725,Z2427,Z3386⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3737,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,(R u7 Z1965 7),Z2730⟩,⟨⟨(R u12 Z481 12),Z3900,(R u12 Z481 12),(R u12 Z481 12)⟩,(R u12 Z1385 12),Z2158,Z2821⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,Z2304,Z3231⟩,⟨⟨(R Z1001 u116 116),Z4103,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1774,(R u57 Z2499 57),Z3467⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3791,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),(R u71 Z2003 71),Z2756⟩,⟨⟨(R u12 Z551 12),Z3922,(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1451 u61 61),Z2201,Z2862⟩,⟨⟨(R u65 Z828 65),(R Z4004 u115 115),(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R u32 Z1609 32) u64 64),Z2365,Z3291⟩,⟨⟨Z1037,Z4121,Z1037,Z1037⟩,Z1834,Z2573,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
