import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 25233924152) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (lf 516127) (lf 68725987057749)) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 12483354682) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 53332689952801)) (node (node (lf 84023517438318590189256710) (lf 3244331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 136349643374616) (lf 3288703017) (lf 3288703017)) (lf 1679437) (lf 130857454854342)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (node (lf 8120639513) (lf 138552827412566) (lf 8120639513) (lf 8120639513)) (lf 981902380739608722) (lf 139104127639757))) (node (node (node (lf 172037) (lf 208915598639164) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 3506559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196232862) (lf 139103053766813)) (node (node (lf 663569) (lf 3162383) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 15704580202) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 119309428007063) (lf 3408183) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638579221) (lf 102266661453876) (lf 31339638579221) (lf 31339638579221)) (lf 15906513101) (lf 16712016101)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (node (lf 11584825526706189451290) (lf 128658162139236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 210015244632126) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 13422362629) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 69825498701911)) (node (node (lf 1237139) (lf 3408153) (lf 1237139) (lf 1237139)) (node (lf 15906218155) (lf 13422960712) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 1876069)) (node (node (lf 1270046982769172498) (lf 3506497) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 101167217803412) (lf 123157785346106) (lf 101167217803412) (lf 101167217803412)) (lf 14027448519) (lf 13355938164705535475786)) (node (node (lf 87046200935750735069642768) (lf 3408231) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 136904298930391) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 141304358969569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 16643981317) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 99516339658901) (lf 3326241) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 16644186232) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3408201) (lf 2214830101) (lf 2214830101)) (node (lf 3825639449) (lf 139651399532616) (lf 3825639449) (lf 3825639449)) (lf 14027448521) (lf 59930565189709)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 8265118743802991411352) (lf 17248919729)))) (node (node (node (node (lf 1204357) (lf 141303956054201) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3375485) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 68725718556749)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 14228185172) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 12986944728738600452128)) (node (node (lf 963853893275631750) (lf 3178801) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879686313) (lf 102265856147496) (lf 11879686313) (lf 11879686313)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 15436824678) (lf 136901614280857) (lf 136901614280857)) (lf 186923151433748) (lf 15906676909))) (node (node (node (lf 1220741) (lf 141304224653533) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 1106053) (lf 3154452519) (lf 3154452519)) (lf 4228325409) (lf 139103322218701)) (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 16912539772) (lf 4094009387) (lf 4094009387)) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 3522871) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661720085) (lf 14631206964) (lf 33538661720085) (lf 33538661720085)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 188022797295638) (lf 16040943847))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884026638398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 14362001413) (lf 22542605918217) (lf 22542605918217)) (lf 11880144576919061954627) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3391811) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228276263) (lf 136351925076026) (lf 4228276263) (lf 4228276263)) (lf 14966972619) (lf 13355938164155175485482)) (node (node (lf 123705863938201) (lf 3539303) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 1286277) (lf 17249050849) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 17046683653) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 17046839422) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 61029808365639)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (node (lf 991289) (lf 125358553464916) (lf 991289) (lf 991289)) (lf 15101206733) (lf 68726792429645)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 122610379350219) (lf 1153052362330144976)))) (node (node (node (node (lf 1335431) (lf 140754200232120) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3473789) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 123709890978005)) (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 1785991) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 141302345490649)) (node (node (lf 18143619768329) (lf 3309873) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 14631108648) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 4228112411) (lf 3178845) (lf 4228112411) (lf 4228112411)) (node (lf 136351858458776) (lf 17047437438) (lf 136351858458776) (lf 136351858458776)) (lf 14832836821) (lf 139104127590573))) (node (node (node (lf 73735) (lf 140754468831452) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 10200743941) (lf 6912598055) (lf 6912598055)) (lf 11806195463340117327904) (lf 9298167940976811344076)) (node (node (lf 3422724115) (lf 3195157) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 10201735192) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 128654940913716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 15638012073)) (node (node (lf 8191210140627843104918) (lf 3309923) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637210) (lf 136355146301546) (lf 104466222637210) (lf 104466222637210)) (lf 14564384967) (lf 17114718439))) (node (node (node (lf 7379454313395251101828) (lf 140754603065534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 15033171973) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 12913288357382309134366)) (node (node (lf 46732801155093) (lf 3391773) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 15033573472) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103820838) (lf 117661166649416) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040845519) (lf 130857723322570)) (node (node (lf 1008894837687255184) (lf 3457387) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107765) (lf 136903762026697) (lf 16040960177))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 9371954918371161194702)) (node (node (lf 1677910035) (lf 3309863) (lf 1677910035) (lf 1677910035)) (node (lf 12819226795) (lf 109961363914776) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 1612349146651181094)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 138552693194836) (lf 3825639465) (lf 3825639465)) (lf 1794261) (lf 13429788191944442740780)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 121510733373595) (lf 1153052362061512880)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 121510733455565)) (node (node (lf 1187857) (lf 3244301) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 15301927012) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 141302345474265)) (node (node (lf 10330428900450345598984) (lf 3473717) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 128654135607336) (lf 417811) (lf 417811)) (lf 14832738507) (lf 15638257833)) (node (node (lf 6375858207) (lf 3162463) (lf 6375858207) (lf 6375858207)) (node (lf 94902964506261946789871642) (lf 136354475212896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14295802005) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12080021509) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 9298154428528259072156)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 12080783412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101424440460528091144) (lf 6913024035)) (node (node (lf 1269787) (lf 3375425) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 109963645616186) (lf 101716973625493) (lf 101716973625493)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 6509830175) (lf 3457381) (lf 6509830175) (lf 6509830175)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 119311441764553) (lf 17114718383))) (node (node (node (lf 630789) (lf 141304359002361) (lf 630789) (lf 630789)) (node (lf 10920724719606218129416) (lf 15435874309) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 83418980840616371454885892) (lf 3178785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 15436226662) (lf 7449485359) (lf 7449485359)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3211591) (lf 2214830107) (lf 2214830107)) (node (lf 1396149972701069334) (lf 126457259802696) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 53331750395977) (lf 129758144315562)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 123709622395033) (lf 17248936113))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 5838675991) (lf 3457321) (lf 5838675991) (lf 5838675991)) (node (lf 16040583343) (lf 123155503644696) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 1761475) (lf 15906726061)) (node (node (lf 55528357404707) (lf 3408249) (lf 55528357404707) (lf 55528357404707)) (lf 4228341807) (lf 14698504347) (lf 2039929))))) (node (node (node (node (node (lf 286739) (lf 25233924152) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3539321) (lf 55528894341157) (lf 55528894341157)) (lf 1040447) (lf 53332555767837)) (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 13422362631) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 53332555735073)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 138548666662936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 139652339056726) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (lf 4228358201) (lf 123709890928845)) (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 16643981319) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 101715631349909) (lf 3424567) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661834789) (lf 109963242962996) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 15638241481)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 13422862408) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 1269907) (lf 3424537) (lf 1269907) (lf 1269907)) (node (lf 11879686309) (lf 14227767313) (lf 11879686309) (lf 11879686309)) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3522881) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366241058964) (lf 125356808634426) (lf 103366241058964) (lf 103366241058964)) (lf 14966989007) (lf 13355938164705535475754)) (node (node (lf 88521357631641) (lf 3424615) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 123709622509721) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 17249067233) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 16644087928) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 140202833862815)) (node (node (lf 117108525703317) (lf 3391779) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 16912449553) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 129757741613220)) (node (node (lf 4093911069) (lf 3424585) (lf 4093911069) (lf 4093911069)) (node (lf 8120639541) (lf 117661971955796) (lf 8120639541) (lf 8120639541)) (lf 15101206735) (lf 59930565189677)) (node (node (lf 3422904355) (lf 3309935) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 9150593986187843240088) (lf 17248886993)))) (node (node (node (node (lf 1335429) (lf 136904835801273) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3391869) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 68725718556701)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 14362001415) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 1585320401457250336)) (node (node (lf 963857191810515078) (lf 3211569) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 797232803100295312) (lf 109962437656616) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (node (lf 136901614182553) (lf 15705260138) (lf 136901614182553) (lf 136901614182553)) (lf 186922681532436) (lf 16980484301))) (node (node (node (lf 1351813) (lf 141304224653501) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 4228259873) (lf 139103322218653)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 17046683655) (lf 7315234859) (lf 7315234859)) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 101715631349897) (lf 3359035) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782372) (lf 123157382692916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 128108474212521)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (lf 188022327394326) (lf 17114718443))) (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 14362386518) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 1785873) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 1603340847750594628)) (node (node (lf 120409073885339) (lf 3457347) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228276247) (lf 138550948364346) (lf 4228276247) (lf 4228276247)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 725166411895472272) (lf 3359083) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860061) (lf 123709622493385) (lf 16040960233))) (node (node (node (lf 1417349) (lf 17249018081) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 17046741118) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 140202699612319)) (node (node (lf 7822230218758660702340) (lf 3162407) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 92369177608216) (lf 12819243183) (lf 12819243183)) (lf 58829174300739) (lf 61029808365607)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 3825541145) (lf 126458065109076) (lf 3825541145) (lf 3825541145)) (lf 15101206729) (lf 68726792429613)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 122610379350171) (lf 1153052362330144944)))) (node (node (node (node (lf 1597575) (lf 136904768684216) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3506557) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 123709890977997)) (node (node (lf 1695903) (lf 3260681) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 15033171975) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 123156577386536) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 6375596059) (lf 3195229) (lf 6375596059) (lf 6375596059)) (node (lf 136351858360472) (lf 125359358771296) (lf 136351858360472) (lf 136351858360472)) (lf 14564368581) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 140754468831420) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 10201636888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969646010416) (lf 8265136760400524181660)) (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 11274616849) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 136351522422836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881991) (lf 16040911055))) (node (node (node (lf 237585) (lf 140754602934462) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 15033475168) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630403) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3490077) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 15301640209) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149973103820822) (lf 14631370824) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 119311307448473) (lf 17248936169))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 116558433779736) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 3825639449) (lf 139652204838996) (lf 3825639449) (lf 3825639449)) (lf 1745091) (lf 15906726117)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 14967070923) (lf 1153051262549885104)))) (node (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 139650796044462) (lf 139103053766869)) (node (node (lf 139273) (lf 3260685) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 15435874311) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821735768159698950) (lf 123709890961569)) (node (node (lf 10330428900450345582600) (lf 3506485) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 86441664369572614550798358) (lf 3211615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455804051498) (lf 138553498501216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510599237829) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 2089087) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 9298167940976408625308)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12482723857) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 7181459523)) (node (node (lf 1270031589472165906) (lf 3408193) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 61030211084331)) (node (node (lf 2214830105) (lf 3506533) (lf 2214830105) (lf 2214830105)) (node (lf 4094124085) (lf 139654889193596) (lf 4094124085) (lf 4094124085)) (lf 136903762043093) (lf 140203773485287))) (node (node (node (lf 368669) (lf 17249067261) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 15436128358) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 123710025162959)) (node (node (lf 99516071190675) (lf 3211553) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 15704342545) (lf 3154468903) (lf 3154468903)) (lf 119311039013001) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 128656283091016) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 130857655943338)) (node (node (lf 6644080675) (lf 3162479) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 136904298930329) (lf 17248919785))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 12080021511) (lf 25841543503907) (lf 25841543503907)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 47830836371475) (lf 3522857) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 125354526933016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (lf 1761427) (lf 139104127639781)) (node (node (lf 55528894275619) (lf 3424633) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 999920078253801626) (lf 3080313))))) (node (node (node (node (node (lf 548899) (lf 141303956185305) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3187075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 68725987057741)) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 13422878792) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 1585320401457348688)) (node (node (lf 118208171548823) (lf 3309867) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702701) (lf 139648178307096) (lf 11879702701) (lf 11879702701)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 15034171488) (lf 101716973658265) (lf 101716973658265)) (lf 51132995510293) (lf 16980484325))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 1105925) (lf 2751782947) (lf 2751782947)) (lf 4228358193) (lf 139103322218709)) (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 16644104312) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 119307817394325) (lf 3473719) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 15638241449)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183) (lf 13503516619794991923246))) (node (node (node (lf 79790579942186610048679940) (lf 1720444884026638398) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 14227767301) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 14228267092) (lf 12685025453) (lf 12685025453)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 13355938164705535279146)) (node (node (lf 123705863954589) (lf 3457383) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 136903762043081) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 17249050873) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 16912449541) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 16912621692) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3457353) (lf 6241394717) (lf 6241394717)) (node (lf 466985) (lf 14631469140) (lf 466985) (lf 466985)) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3342703) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 9150562459341049888920) (lf 17248886961)))) (node (node (node (node (lf 1597573) (lf 140754200363224) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3416479) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 12839366271999003951132)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 14362402902) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 1585320401323032608)) (node (node (lf 1253401) (lf 3244337) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 116559507521576) (lf 434227) (lf 434227)) (lf 7315529805) (lf 15638257893)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (node (lf 101716906541208) (lf 16644784248) (lf 101716906541208) (lf 101716906541208)) (lf 1531274456545656852) (lf 16980484269))) (node (node (node (lf 1613957) (lf 141304224522429) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 1089553) (lf 6912548903) (lf 6912548903)) (lf 4094107681) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3522835) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 17046757502) (lf 3288703013) (lf 3288703013)) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 119309428072601) (lf 3391803) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 16712016073)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755446259734) (lf 16040943823))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 1785861) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 12913153249393488019486)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 1786001) (lf 15906349229) (lf 15906349229)) (lf 128107668906183) (lf 1603340847750594596)) (node (node (lf 120407194820755) (lf 3490115) (lf 120407194820755) (lf 120407194820755)) (node (lf 3422871575) (lf 139650460008506) (lf 3422871575) (lf 3422871575)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 1008894837821505680) (lf 3391851) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094074925) (lf 136904298930389) (lf 17248936173))) (node (node (node (lf 1679493) (lf 1157564759124410592) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 140202699579599)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 98966247473176) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 85837127663781805736280084) (lf 3244363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639529) (lf 128657088397396) (lf 8120639529) (lf 8120639529)) (lf 8265082710607389065360) (lf 13429720636300764741676)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 14832853195) (lf 1071986469257216176)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 1695919) (lf 3178765) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 15033491552) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 10330428900450345598996) (lf 3391797) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 125355600674856) (lf 483379) (lf 483379)) (lf 14027432139) (lf 16712016103)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 14564368533) (lf 1957999))) (node (node (node (lf 319495) (lf 140754468700348) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 11274616837) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 9298167940976811344028)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 11275477032) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 9150634525732254580904)) (node (node (lf 2214846489) (lf 3391845) (lf 2214846489) (lf 2214846489)) (node (lf 103366643761306) (lf 139653681234026) (lf 103366643761306) (lf 103366643761306)) (lf 999917878962077846) (lf 16040911023))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 15301640197) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1663171) (lf 123710025195727)) (node (node (lf 83417800140907063963435012) (lf 3522845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396146674166186006) (lf 123158724870216) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 136903762026649) (lf 16040927441))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377215173) (lf 9371954918371161194654)) (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (node (lf 12819226791) (lf 117657945423896) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 1612345298024710182)) (node (node (lf 14832345243) (lf 3244369) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 14631485526) (lf 8120639541) (lf 8120639541)) (lf 1745043) (lf 16980484331)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 14967070875) (lf 811059)))) (node (node (node (node (lf 1089541) (lf 208915598770268) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3441023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650796044446) (lf 121510733455517)) (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 15436144742) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 123709622460577)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3244383) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051482) (lf 139653010145376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237781) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 12482723845) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 1826911)) (node (node (lf 1220755) (lf 3277079) (lf 1220755) (lf 1220755)) (node (lf 11611234469) (lf 12483436602) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 7181459491)) (node (node (lf 1270046982769180699) (lf 3440961) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103366442524836) (lf 117660227125306) (lf 103366442524836) (lf 103366442524836)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 6509830173) (lf 3539301) (lf 6509830173) (lf 6509830173)) (lf 4094124077) (lf 119311441764505) (lf 131407411994831))) (node (node (node (lf 630813) (lf 141304359002337) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 15704342533) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 15704662122) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769540) (lf 129757943210180)) (node (node (lf 4093878299) (lf 3342663) (lf 4093878299) (lf 4093878299)) (node (lf 466997) (lf 136352864600136) (lf 466997) (lf 466997)) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 2886000675) (lf 3211631) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 136903761928345) (lf 15906709713))) (node (node (node (lf 385055) (lf 3326211) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 12080701492) (lf 58827026571307) (lf 58827026571307)) (lf 8412670170696942895236) (lf 53332690051153)) (node (node (lf 5838659603) (lf 3162411) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (node (lf 3825541145) (lf 128657222615126) (lf 3825541145) (lf 3825541145)) (lf 1794243) (lf 130307900350669)) (node (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 8523341883) (lf 1810525) (lf 25233924152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956185273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3219847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 68725987057693)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 1585320401457348640)) (node (node (lf 711652314142883974) (lf 3457325) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702697) (lf 98967321215016) (lf 11879702697) (lf 11879702697)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 15302606948) (lf 136901614280873) (lf 136901614280873)) (lf 186923151433796) (lf 15906676941))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 1089543) (lf 56627600613411) (lf 56627600613411)) (lf 4228358177) (lf 123709890928797)) (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 101715094446217) (lf 3506487) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 188022797295686) (lf 13503584176538449985582))) (node (node (node (lf 79791760533807327459983364) (lf 1720444884026638398) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 14228168788) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 14362001425) (lf 15906250925) (lf 15906250925)) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3359043) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825623063) (lf 128655343566906) (lf 3825623063) (lf 3825623063)) (lf 13893198023) (lf 13355929156955920744490)) (node (node (lf 123705863954585) (lf 3506535) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 119311441666201) (lf 140203773452463))) (node (node (node (lf 1679505) (lf 141304224751841) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 16912523388) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 17046683665) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 4093878293) (lf 3490121) (lf 4093878293) (lf 4093878293)) (node (lf 466969) (lf 123159530176596) (lf 466969) (lf 466969)) (lf 14027432137) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 14967087323) (lf 15638077617)))) (node (node (node (node (lf 1204359) (lf 140754200363192) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3441021) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 12839492374438441746460)) (node (node (lf 1695879) (lf 3211529) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 1785863) (lf 102815948431523) (lf 102815948431523)) (lf 47834057990211) (lf 123710025179345)) (node (node (lf 18143619768341) (lf 3260721) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (node (lf 136351858458792) (lf 16913219708) (lf 136351858458792) (lf 136351858458792)) (lf 1531274456545656852) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 139104127525053) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 1187973) (lf 6912532515) (lf 6912532515)) (lf 4094042145) (lf 139103053717661)) (node (node (lf 1812111379) (lf 3178773) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 10200743953) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 16712016041)) (node (node (lf 14966841503) (lf 3539297) (lf 14966841503) (lf 14966841503)) (node (lf 104466222637226) (lf 139653412798566) (lf 104466222637226) (lf 104466222637226)) (lf 1540282755446259734) (lf 16040943791))) (node (node (node (lf 7379382255801213173892) (lf 140754603065566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 1785989) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1614019) (lf 12913288357932668928030)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 15033171985) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125705) (lf 1603336999258325028)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228177943) (lf 116561655005256) (lf 4228177943) (lf 4228177943)) (lf 16040714439) (lf 131407411765419)) (node (node (lf 1008894837821472912) (lf 3441003) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094074909) (lf 123709622493337) (lf 16040960209))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (lf 1486246156383649867) (lf 1612349146651181126)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 136353669906516) (lf 8120639513) (lf 8120639513)) (lf 1761493) (lf 13429788191944845393964)) (node (node (lf 93469629776035) (lf 3473779) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429913244) (lf 14832853147) (lf 1153052362329948336)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 927837191354318982) (lf 3195149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 15301640199) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 123709890961617)) (node (node (lf 10330428896601853558792) (lf 3424565) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417827) (lf 126455112319016) (lf 417827) (lf 417827)) (lf 13758980293) (lf 15638257865)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399019) (lf 128657893703776) (lf 34638710399019) (lf 34638710399019)) (lf 14832803989) (lf 69826438324327))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 9298167940976811278492)) (node (node (lf 10109040946669330530323) (lf 3162391) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315365933) (lf 12080021521) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (lf 7449731147) (lf 1925227)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466155389082) (lf 138555109113976) (lf 104466155389082) (lf 104466155389082)) (lf 123709622509781) (lf 17114718415))) (node (node (node (lf 630801) (lf 140203706269886) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 15301910628) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3522847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 15435874321) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 1396149973103722518) (lf 125357748158536) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 136904298930377) (lf 17248936145))) (node (node (node (lf 253969) (lf 3227907) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 14630977560) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 1794263) (lf 15906726093)) (node (node (lf 29140078338083) (lf 3375481) (lf 29140078338083) (lf 29140078338083)) (lf 516155) (lf 122610245001371) (lf 24831082546)))) (node (node (node (node (lf 73733) (lf 208915598770236) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3473791) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139650795946142) (lf 139103053766861)) (node (node (lf 401425) (lf 3326221) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 15704342535) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 141302345441441)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 10805829783) (lf 3277151) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455803985946) (lf 126459138850916) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307415701) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 210015244632158) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 12483338298) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 10403111059) (lf 3375385) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 13422362641) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 106993846205060452603936802)) (node (node (lf 1270046982634954770) (lf 3473729) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 103366442524820) (lf 14631256122) (lf 103366442524820) (lf 103366442524820)) (lf 14027448523) (lf 61030076801067)) (node (node (lf 6509830169) (lf 3359079) (lf 6509830169) (lf 6509830169)) (lf 4094124061) (lf 123709622509769) (lf 131407411994799))) (node (node (node (lf 630829) (lf 17249067257) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 15704563818) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 16643981329) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 129757943210148)) (node (node (lf 6241361947) (lf 3375433) (lf 6241361947) (lf 6241361947)) (node (lf 3825639465) (lf 138551887888456) (lf 3825639465) (lf 3825639465)) (lf 14027448525) (lf 68726792478821)) (node (node (lf 3422871587) (lf 3244399) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 9150593986187843240136) (lf 17248919761))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 58826892337187) (lf 12482723847) (lf 58826892337187) (lf 58826892337187)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 5838725143) (lf 3195179) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 128653061865496) (lf 3288719401) (lf 3288719401)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (node (lf 8120639529) (lf 136353804124246) (lf 8120639529) (lf 8120639529)) (lf 1794195) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 3473785) (lf 55528357437477) (lf 55528357437477)) (lf 516143) (lf 53332555767885) (lf 25233924152))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2962602cd791462204c2e48c051491340e5308d111af228c46898a391a06203c4088da39b4625fc44289b91b15340e0118021071628d4186832f122a246c440888711ea2604681880d1b4717546a54d8f8f563102681c023003e340a688ca611a22363c4358a509b1f344c51c802300420c3419789131116285c6c78da18c82366a6cfcd630da1367650c89b29b37100c4214d998c8235246cbcc730b4d36564fe89889b27303c2d34d9194322612689cd7914620e246c8880f102217545228cf712f622046894d919b1e3444602840310d629446a48a17111626cc6c54c05980a363e42f8a68980b35e451883890806204c2ea85db148a294467b8c051a91340e68182549b1b317c4d94d8b8e2a1c846ba4d898432361e39286de99d30fa41f38ce89b0b1ad46c1c48d0ddd360630d88369aff008c010830d199135f610c87251af71dcc36f4d318a5e34c2674c78b00e926665028998933f00940108ce89157020c43f88aa90f7229c43d899f0c9935e607c8d109aef0f1c1ce4d7594b2356452a4d739a72163a6b8c97b141a269a689c8f50046007c68982550e5e28d26b7c683097d35b6186832e9a2334445244d6b87c220da6b4c78700e923ee44488fa9acf1dcc3f64d658f4220fa47bc9fd11ed358e65289b29ac3354c4104d5f9a660cca6aeca17111626cc3674d5b9976316a6acc025004632526abc4750db935563c387f29a4f1e2c6934d539796245a6a8cbcb12f9353e35686ee9a9b1ab437a4d4b99ee29126a4c6411085351e69488f49a8b153c3f84d438cda35063e2884e9a7f12843804d3d994a2692668c85119a2214a69dc2f5012d34e64be868d1a6f220c4d44c05980a285a69ac715101934ce697893a9a6314c441f4d2f941a2452696c63d1a57324441f4d29941a26d2693c78d00e934964d688c498e331c44204d238cba214a690c72d1019347e25085b49a3b1e5c37c4d1b923e346650c89389a2f220c4fd48c9940a232268ac9fb13fa24f2689c7150e5e29641168a349a2315dc5264d0f927a343644189fb0ff9342e3998cae9a1306bc20f4d07908614f44204d05886a17f41dc88349197281c4654d03845a1c5452c4d0199f6244a67fc7ff194e210a67ec5a70a7620fa67dc88b142e210a67cc3e1076133de01280210b1533d63db85630fdd33ce61086f099e30f044104cef9232095447cc88511f133b63fb8913143227a2675c79100e933a6300858e99cf1ec44284ce593f2338e5068a0a99c32204505882089971704430865d0d5216d42bc8541101a132c2554cdf923e23ce44588f299bb17144064cdb91022702662c6ad198931fe63f82549927324c47c48f391e60952646cc8d123d33663ca870299af31a41954cd587760e6a48ec8891239334e2e08c6699a319bc3dc8096999b33344bd4ccf942e2102666c881199727e43ff4cc9900227e45068915065d331e4438980998b00940118cc38d9e33064d98cbf911632f64f487f69977162c65cc9b913ce25fa65bc32f196b2604659c9ad123532c6506897a995f0e1c4094cad98322462655c80319532104653c9f7194b286450b4c9b8d5a326a651c4bb09061c1a650c803193f1bbc64ecc5f13ed326e01280230d9e32666178800992f122c3774c958d5a1b3a649c9e713fd32466468a1691df27d44774c8f873624ae445892a98ff31fc47c4c8d9116322e4fb88009913008c010832e990f11d42734c85810631d44514c838e1e2032640ca010976259e443896698ff22144ff880298fb21c4464813a98f71dec4194c798ba2203263bc4950b4e14f43774c7590ea232c09d4c73931231c64fe8a1c98df197c354495b93ea256a636c48d097531ae3d887f098d32004616cc2d1229319e435880c98cb128438d870698c7233c481c9e11205318618783c70655317e50c89be98bb148c03a4c5b88ce1b3a62cc6ad0d99315e43085db102130e628c8c3898ab0c3450b8a1d1116220c489893912460cb421a810f06a5314e169828698a31b8436f85250f1201d2627c6e10dbe149423c4c438a9e310a626c29b0eb5312e11b871d0e0d31263d4875a988f07c41a14c458d5e1d7c3a049cb941228644e54c4385f2025a620c85f109d30fe28d82c100e930f614a83b6987716a407c8af89873146c4184c3785160eca61ac417082a025a619c7b71863216c4274c2f936a30b650689f898571ff45cc4c2981fe03f460f4c2795f203445954c2586a21bc4611c9251843279c4e24c1f845e08c45e8cbd1000d30760628588983707c43714c19910a26e260bc0f906a530562338586982708b41a84c1195f217745aa4c0f980a2612606c66b0cd2025a605c881122a0cb2604c873000d301e2c38c05911625e2601c00704062faa600c57f0afa006a5ffc61f00e92ff61f28bd897f71d4c3ad82cd0a3601d25fcc1f103dd2fde4518bf580c221d444b4bf390de001a5f8c4fb0eb12fbe0698bed800e2fae030886f140a22525f4c80106a22f9e4fb8be59432247a5f1c859109d2f6e5ed88a097c321644284bdf930a222c5eec9f70ff52f6e502897097b31e0c3c0807497af102c4204bd587a2207a5e9c46716a92f460418873140e228a5e7c8a301052f3640e8bcb9106283a5e4c9e9143227da5e3c44d0ea12f162bc857b00352f0e11b87069783012c1394bbf86d21ffa5dec2190dc1) (ReplayFast.packedGroup 6 0x247c50c88be9d332b7435786cb0eba1d7c5728e571d113a5e2c58e95818a0d02749cadd0d5e202440586cb1d2302a4053875d0fe53a3e5728e8d8ebe207a43fc6f3156a07d40ff89eb12f62b743578a6d1456026443f8ac10ba2175c2ee8ac515a22ac423484611ce216243018061112a21c44378e8b800e0c643fb4e7194da28ac04c80c9019e2fb243fce8315921b243798ab504022ae40fa8a0b13d627340f88add0d5e1b045368a2b0152029c233846508b62b142e685d515a22ac40218e7106b6202440587f11bd61e5407c81bf023222fc445891f130a3a2c18c87410b52001c29a887f10f93a2e1aa8353045a100c56c8c6b15d139c63608add0d5e019c0328e710f263a1c19e4e7186820cf42ce83b91ce23a2643288309d0f0f8455e8e85862a1fda73fc83115c91bce4f581f115ba1abc05380a30de62b6473f8ae10e3a09dc1c38ab9061a1fda741c5c50b762b042338ac49d030d4463889229cff1bcc56c81f1014e028c04380650e3209c41118237053e09dc36087191cd22ba41ad80a9014e021c042806700ca1ffc4fb888b123e285c20f840306a2210418a8795157a1fb43f8879310560eba73ec40306ad39ee2d584b5022d39e600388ed1813281c439487590ea11846044e77837a2fde5fb80829ceb0acc739c2ad086539c640f8ae49cdf120c2d54e6d890639ae07c85aa90ff13b443f896e9cd302a4053806700ca1ec463587930fd9399e15982ad0875391e18683528de707c43798e469cc31d243a1850709d939563af8bd48de72b74730880915c21fec4fb888b142e26fc4da86af0d8202a405380a300ce01947328ae910b62b943c9875f1caa1b2c56084570e62138413887ed0906088c3ca86f29ccb1e5c6d14e5590122b843fd8a01110e23144fd8883127a27dc44589bf06b6091450589b50d5e29b451580990ebe207440f86cb1c62143c1ea83d308b62b140308e55112a225c3cb879b0f3221c443a8ae91142242c431808306062b44731c1b9080210e2730c9b50d5e029c051826d04ee088c402873115c22b043fd89f7111626fc378879715d2216c572875f1cbf38c472ecacd1cb715c45624e51870e09da723cadd1c8e1d743af86c915ca20c44bd8e511caf186c5664e518bfa161c5624e4f81a2162a723c9b503e22b7435786cb08ae393c5608467158a3944570836915ba1abc0f884571c9e2b042338ac51ca22b8422d80a7014620044fb888b123e26fc723826d04461bc437a87950f2e1e6c3cc848d1cae2ba2723cadd0d5e07c422b8e4f1582119c5628e5115c220045008887118a27dc44589bf123e116c36080a9014e019c0328e550f2a1e5c3cd87990fde2ba43c98e470dea123472bcac90b7a2ac442883f51cad39661dd84349caf29b4515809906a20d5c0ec831901ea2f42723c79903e2395c3cb8e4715d1395e043808507ea106472b8ab907c220d42ce83429caf29b45158099063e0c341c883530b7a30a45644e558dde1bc424684b509162b242db85bd15a22ac472a81bf023139565368a2b013203c407a8c1e9ca7031c60f4e518152029c05185bb0baa1cbc5648ab10fe209c413b848d0f2a088c1ad83870de62ae44e2830d01f2221449283549c9f1b9c05480a7014602240438a710e621fc413884e104ee1e54111848306b61bcc4df888b13ee200457085c5048600642574e4d8c2a2b32725c3751c930c3c1dd832a9c8f1e54722c85b10a131ae05480a710b631aa721c6651599390644a80609c7f0d6c4004e3d8c7a1a9a71dce31158138e61e883751c6938de4c385aa9c6b34344104bcd979a27ea719c0d10b1138c623386ca9c5f119c6ea86ca9c5b0dec3ff4e2b85be0a1a714c31317e5389e65d86ca9c4b169c2c58e238906115c2704bf390e22fca710c6531599387e24685a69c3b2f344be4e199c32280270dca131c33331c2c44d0d9a1a283a70bc3d110413856068832c9c271b2c708cbcd136d383e40e8e0d9b9a282a705c4670d96382665c85869c0f020c3d288a91342278a702ccad0d9921161fe884492d328144b443ef889a145c23f43ed87de01bc1f64e03906a20cc3178d269c031ab43578bab0f522ec26ffca091116285c5eb4d558ad235526fec5210a3a1b726fdc7b504761c0a6fccc3909f937062538dc09bef149c03a862b0f2537d629184789be72e4c2e08b789be337c45aa85c116a137c62e285d716ed37be291847e9bdb1ed43f84deb80ca019c05487930fe537a61bb8de78086046a5ffc62117fd37962a5853f0fe1378e2ec86a89bc3127c3804ddf8e2e1c0a6eec3f70869376e2fe88349bb318f46cd4dd786ea1ffa6eacc2f0ff535fe1b18d7e9ba71fcc6e8c2ed0fd1373e2c5897b1b9b22046e5c9f90ff537264218dc7943a371668b87fa9b7b30141b48dbc92cb279c4b24dc399521fea6e0c7b30e0136fe3ae86dc9b7b30146de8daf9b5e29126dec571149936ee241870a9b730fdc6dbc22306a136d62058d489b6729743af8a5498db009400f8c6c9b630b6421c4daf8ffe33dc6d6ccb113f136ae16480749b53120c6d3c2230e11368e20188409a270e244084d038712203a602ca611a0630146bc8a311a26368c1ad88109b4b222c4c285a69a270d6c4074c059a060d746024d11903a33166528a08980b2984681835b147230141a38365146a1ca438e8a55198a)) (q (ReplayFast.packedGroup 6 0x20cc5724ec590b620ca758c0c515ba0ee47588ae11d8a1d743af8ae51d8e0f8455e8eb513ee27e44fd888b1102220c50b897b127a3b2c5748ec90bfa16742c48ac49d970e0405480a707fa210421a8795037e1fbc4348ad09d93216c4184ec79d622b841dc80c50b6e3b1a762ceb115c216dc7624ec795720dec63483329d8b2b7435786cd136a22044fc8eb587022002759ce3108ce32ea758c10d00c628bc7598ac90b763ac2759c3b9021a018c5178eb31d6a1d747448ec38b3a3ac2760ca23128710d4444c88912853ad61dc8eb310ca3ad275fca17111626cc3664eb58b6e2b743578eb50d9a26cc44589bf0e5a2b0475f871515b13afe24686f50e5e3af61168ab49d6b16dc56e86af0d9a26e444289191d6a203a75dc48d1d731e5c3774eb5877203141ad833706662ae2759c5b715ba1abc572875f1d1a283c44189b70d993a0e3ca8ae91b9b190441f4ca38c023ae42c44beb8bae17345608ac508ce32ec36845b795ba07c42db888111822fac5708ca31b9a2ad41008ab91d6a0d0419e80c507720f847418ae515921d7c75d8eb315613aee2ea85db0bba2b145688ac108ce18042c58eb99aa2209275ac6af03e2373455a820115722af472180c51d6a2ac42ea85dd158a2b04233858b12f232f64458cbc9d6b2ad472180c51d062b24759c37d01f23ae2741c5c10b8a17245688ac1156206fc021837d0235390e0f8834099472fac57085b711022584490835b1016390c55c838707122ad45588eb3157a0fdc18a835306a203e41118249045a2b2456c85c51d06328c5604eb397d62b842db88811242390c55c838915620e1c55a880b10120d6c46081f10d82029c75a8ac901f23acc75cc117022a010c0df8ac10bae2b4275bcbcb1d193ad62db888112422fac5708e4315720e245588387156a202c404835b118207c436080a70b8217145688ac1037e010c08d8eb3818a0d0c1f08dea9c87202c404835b03e2029c0518201156a0e2c1388ab104460c341aa835101f20fd42018ac915d2390c4294eaf81f22ac274bc31506a53a3e3f787951c7f08b43784dcd814e028c397827697972f2c4db4beb9b9a16da462c48d0de921fe3cb86f08de71e5437845b795ba27ac50586f3156a21fc5f585b707260ee41008ab90d5e3a3c0f88e3e90470d4412384328b6f1bcc55a882304022ae40f885b7156203941a145b78de62ad41008ab903e20d0c43f8ae10b6e1bcc55a8beb06b620045008887118a208c06280f91d2d3a9e23286ca9d33116c24284ba9d2f0d6c08b811500862b042e58ddd837e2b425f5c6f3156a080455c81f1067a208c2db887f15c21bcc55a8a0b15ba0ee45f58ddd15ca1d7c4124ddd83e2080455c8e9715620e0c4008a01110e23144fd8883127a377456885cb1582010c1a080c501f2045a749c0f91d170fdc1a94ddd87c22af41dc83831bb92fae1dc81f10de62ad41008ab910463a5c558887f15c2282c4f589b515ba1abc2fe8e8b07c22af41bf880113f628044418887127a23147498beb0d961d747518ad11bbb06fc6ee4e9781ca0d025f5c201157207c42878341018a03945f58ab09d270c743fb4e8b9d1e2b725f5c38303ea07fc5368a2b01323a6456885cb1582010c22d811b000e06ec5f5482390fe2b842db86f3156a080455c81f503fe282c4f589b512f607c456e8063145e2b14750882315a23a2c74b8341067a119c06283b9158216242ec8ab101d20e0c055880113f628044418887127a23147494e8b95ba25ec4f58a0b0de62ad40ff81f504022ae443f85b7136a2b1475088230d5e07c40318a2f1d162b9471f8ab11d5e3a9c1a18eb1817a03a2757cea10b0e16242308e709d4f2b740f8897b136a282c3798ab503fe07d41008ab910fe2b842db86af13d62b14750882306b63a2c57283e1157a1fdc18e83b91c7e2ac44008a01110e23144fd8883127a2b442fe8e930d961d74751c86910613a4e0fa81ff14da28ac04c84610b0a001c4378871112a01840dd8e929d172b445628ea10d5e29b4515809900c628bc3af86cb1c62118456085d9156239c42c4860b00c22254438886f000e02ac07483431d0f0ee474648238d5e2b142d181f10cf6178c74385870b121b240628341068638fc1dc882315c93a1e3578a6d14560264300860315ca018444a887110de38fc74b84611d1538fe0948e87068516de3798ab510fe2b841008ab9136a25ec56e86af159216dc75385bd1d462b143ae875f0d9238fc57289f71116161c2fe883707c22af465ec31519793ab65688eab8c022072754c86910713a9e43f86f315920e4c2db4ea5845a1bd22dbc6f3156a080455c8a0b136a07c456e86af0b6e2b943af856f158a0cf471883b9158220942df860115a13a8e2e385bd158238c456245b78de62ad41008ab912f607c42db8ab10b8e16f45608ac508ce3a5a74fc0c50b153a565f383528b6f1bcc55a887f15c2080455c897b03e20e0c74a85b715a20cf41dc83e1157a06fc40189fb11060fdc49e8434999f100c6674e9987723a6274ac201157207c4562833d07723a5474f4ea18d5e1d8423486ca9d3f02a40528e9915a221a42df8ac108ce163c2fe8e210d4d3a661c181bf100627ec5008883110e24f44628e938876093408d487f8de62ad41008ab9136a25ec0f8887f1d263a5c74c8ac49d3b1c54432880e9d37) (ReplayFast.packedGroup 6 0x19c0318f7e9f03137c5604f7f8ae218ea4e5c9cb0e853df637a8c290b553dee6868e169ebf3394413488191021d747af4f7986d238d27bbc06700c618ec31bc5710c6d3dd605280a3071217547a64f738ae22b327b8c1f10d993dbe6b0832a9edb283c4104f6b9b4a2822445c985111628244104f698eba1b7a7b3c5fd10413d961e388209ec73b9c1d84f619c2e2ae27afca0b10393d7656e87ab0fdd3d6e3d887ab15b21ad456e4f598e2e1c8c56c86ad15a93d5e3568ea49eab366c7a9c3d11e953d4641082011e9f285448e832a9e9b039409b4f4b998a20827a4c81d1e8f331441f4f45979a1ff27a1c6871e83208479fcce3134d3cf6186832a9e770fd44284f39923e26fc1a886f107ea1e544284f3787260d02213c4270d0d3cd61c780e507253cce1008c589b3b367448f4f318b92344a797c7750152029c79487950fe621945708f2d9b8e3cae20188469e5302a405387f110521fb2793c0a9014e2194792c7150fe13c8e3ae86ca9e433c043fd4f1f9dfe269278ec0a901463c6e250871b0b8a139278cc5c510253c5e3fe8ae09e2b3b8c5584f1381a20cba788c6f119b7336c4f54f0f943a248e4fe89229e1b2874785c9fd13853c26100832b195a316a783c7750f913c160688e189e071ffc780c9f71dff222c50b8d9a9dfb0eec1ce4efb8906369277cc98d135a249a5e4ce8506c62f2277bce8506a227ac50689209deb27dc1868cbe9de7261c50689ea9de33af437a4eef92f622044d386869ddb1234607c4670b4e303c2c34eeb9dba2ac2774c13515613b7e76f89f69c3338643ff4d37870206fc3ff86871a6e27ea773c3b91041364e6c985889dcb03e40df85a9130a222c4d286869dc706fc3434887924e221c4c685a89db336444fb45e78bce2b3275dc6dd15a93ace0318a2f017a03b2758c88b130a16a2711ce2306593ab61f084189d0f02a405387ab0eea1fba442cadd0d5e16dc2c88eb10d9a26cc44589bf11061b0405480a70146019c517885f1cd21fc456c87950dde120c2468ac10ba21384227847e910716f42ce85b715ba1abc05480a51d5a2b442ed85d70b9a2ac45608ac501a2119c62d8ab9136626dc4dc888b110622144c28a0f12fe161c2fe8edd0c7a1a9c4048867067e3a1c5724ead95d22b742c885b70d5e1b0405480a70c823ac436689b31116285c75687f10f2a3732756c0a9014e019c0328865107e1e4c748c7950fd926261dc832a8b2316dc56e86af0b222ba43968eb315821b346c68eba8b2316dc56e86af0b222b943af86cd136e220c5078989158217442eb8ead158926262c8898897d7195c3534989900a2b7435785b715ca1d7c36689b3111626fc76c4591900a16dc56e86af13121b343ae88310e5a2b0462d8591158926264d9888b0e5a1c545608edb15b116f62de872d15ba2624748885915ca1d7c5f54e91931216f42e88ac50b6e2b7435786c10152029c0518e910d9a26cc4dc888b110a26fc4bf858b08ae13842418e690fe22b643ca86ee9c47364448949898b7a175c5688ae90c8216dc56e86af0152028c758898912f225fc4458885130a26e42d38e230da126262e88ac515d2175c5688641131202a405385890c022b9443287f11c4b1e5441f49898152028c50b8a1d1116220c4bc89891c49395e2fe86848b7b2b0456e85b70b7a2b142e68ad10baa2ac42db8add0d5e395c57486411d661b34770c9b31dbf222c4c28edd81f216a2759cadd0152029c04480870eba3ac440287150f921fba72bc5cd15a23acc2db8add10be203c38a8ad91db6222c4d98c590eba1d7c5728e571d913b6e246885f15ba1abc4c289bf0b4e1bbc31e8ed78f2a213a759c6c10b6e2b7435780a9014e20244058e910fe21b343ca89b3111626fc50b8dcd15d239a476b4eb18ebe3a444328ae48b7b1abc759459d8b6e2b7435780c51d622ac42ce8ac50b7a177476d45bd95ba16dc7588ab10b3a2b1406286af0b7a2b442ec8edb95823ace2338d5a8b7b2b8456e85b71d622ac42ce8ac50d5e16f456485c7158221c66ea8c5a8b7b19ec5708add0b6e3ac4558859d0b46177c2588add0b6e3ac4558859d018a3acc5728ac50d5e29b451580990ff627dc4fc888b1102261450b897b136a16242c586cd1d4217f430184610eba1d8c03088951d9221c457489570c8220fc2d3879d0f2e12622cec0c51d662b9435780a9014e17542de85cf01ca16745708ac915a22ae43fd89f713f2222c4408a17122a26d4366875d1d922ba4320883f0f2a1e5c3f68ad90e322ad41bf83331dab0ee441b4eb38d5e1d7c7598ac50baa3b445704eb39daa2b442ec8eb315813b563008e1b10393b1e441897d0b113ac606285b71d8e3ac476a8beb15c13a0e1c3880e97d72b7435785b717d62b44572806700ca1b043c980a9014e1b344d989b71116220c4df8a17141e20743008ac50ba216ec5608ac91db220143f6885f1d0506de0db868a9db3019c03286c10f262b7435780a9014e37ac3f787150f2a3b5e6c18ad89dab2b74769c6af1da337543664ecd900630bc3664ec38fee2f265e488009d771c5475d8ad89d6304347588ecd00c628bc76188349d9f185441a4ecd9d9a21945704ecd9baa3b1c2db8add1d971abc3664ec79d62043456e806700c61d743af8ae51d8e219443488370b3a18cc2bb85e29d8f3ac43ae8add0ebe))) (q (q (ReplayFast.packedGroup 6 0x6143ae87cb1a4e203c40683e506b617242e28b3b15e62d3c18789e99d0a27bc4f489e7143226e44e289130d961bbc378832d08b6122c72945938f56301c3dc87b70b262a245238ec90f16349c0b98b65181b30347ebc5fb08aa13fa2c9c7b10f5639b42b885929cdb1ab43578ba88b271e543d88ec91cda164c2d08fd717113bce7428ef31db93f5e5278d2707ca2cfc76d830f19b712343fb8cdb0ddd164e3ca87b11d921f2c3ae897b08ae164c7eb8edb101a2e32450ca051141164e5d5859310193f76656832a9faf12347474f7f889a13fa76dcb8d0ba22d4a747c6ef1b1a1b2a736c02902fa349a603cc0716d133a63fb8ef30b4d301e2b88b8693f7295c6748b2c93b715c45c7497b90b6217c5db49159d9220d448a856f149633a45934915964a291c674489595b22254574827b0bce1ec47bf884e912b2b6413d8ae50b222b8456a8acd0bfa22545688611158a1fec6d689f908ce28345608a0b103a1c5c7d1489584f62b942c88ae115aa3f4c04c8a2b0bfa19043fd89f913f628344fe8a0b13522874410881d0d0a1a1c6e68d4902c60adc3af87691a620b9403087a5112a21ce50289da84f72b5413d859115c22b3430a8fd30c362b142d180a9014617f43fd8dad10e627dc22b84671562178c50c8ac109be2614736487395b23f4c566861b158a164430a8ad115c217f43fd8dad13f227ec4fb845708d2119c2308a0d13fa28644bd8915135226142c488730c82301c5744873818a2b040868ad914da02a405280a3013228ac2d385a90d0a1a1c24180ef015a14b40b084e1025e126438f835b12b22ad45038897116221cc03080d5000e07f41e683110655301e2f38fae936b17b43a8427b9fa62b3430d8ac50b222b8456a8a6d013228ac2fe86ad04f61fec6d689ff13ee11844f38a19180d09ee2c88ae117be3f4c2418acd0c3616442d186150bfa2b845688edb0bbe178c56a86ad158a02a405380a30ff636b44fc89ff08ae11a450689e709c226d44bd89c50b1209ec574885b1d0e1cc42db8ab50d9a1d74747427b95c22b543fd89fb13fa26a44fc8a0d11c6124c24a810d0c8216a43428687015a06e40de84b10d5a29b404c8a2b0e62156c55a897112e62814503886f1142225c45880070106018406a822703f60c4413d81e69efb0c3c1954f078b0e32e43674edb95aa2b143568a6d013228ac3fd8dad13fe27dc22b846113ce28647978c07938a261463b8f7c937f308c1a8469983e20cf22c8c9bf1fa63e5c4328ad50b223a1c44286988b232b344df861b158a3e5c56a88651fa61854568859115b217f45748f070c821cb47768ac08d332b344df861b158a3e5c56a8fd30b222b642fe86990e5a2b042338c071db53e0642f880c9eef1d7c40e4f619412285e50c8a171b413cbe05480a3090612347c04f15845a1bda4dfcf7315ca3f4c2c885e70152029403180670bfa2b1431d886b0d52176c2eb8ab1137e2b0270dc0d11c3526fe56c848d137e2b5405480a70e421fcc3f8875d0ee61e5456e86b51e2a28344e086ee9e2b25ec50589cd13d6161c2c488250e861fdc231845903c60aa473849bf8152029c35684670b0e25e44bd8a19141a26fc4b086ef09761e540218ab50e5e1fc2600c34f108116462c885e71ec23c542c88f6118022b447e9871515d219047974f6198023dda6b3c0a9014e1ea46b34c018e2a2b3405480a3145e019c2fe86150c222b945628f611582175c27284e7093a115c23f8fdb180125f64fe897d0b0d3d867e98591159a1c542d18a71011212c43d48fd6980328bc538881d0eba1b7c6008f609fb735442c34fd993fa25f27ebc7010afa12a27eace1d0b0d3f2e507881c9e2b2164441c7bb109d164638a85911fa6018c03385fd0d322b94406886b10be2b4431d8ae90c82220c50d8a17141a286450589a51c2e2ae47ba8f14910721ac568885f1b422ba234cc865101916467e9859111063f4c03180670bfa3f2c34c8ad10c761754558885f15d219040df8f1f0d0d3f2e4418fca936f27f44db4fcb95ca02a405385fd1f961fc43ca87b115d22074667ca091432333a441cfd30b223e5c734888315a930061098c008b231c3c2c88ad49fa72b347e8c5771591230e4fe88c29f7f3efc50f4fcf861a385c1ae8fc092c727f44b14fcd8f2a368a7e5c0a9014e1d743f787f30f521c3456e875f15a93f260b186869f8f1ad43cb8e3e9f8b0d0c55c4fc3991a0d5a7e0ca0f12460d4a74ac30d06c63a52494c94512513efe61086ee9f7b0fdc55e4fbb8f2a1d4a7dcc4670b1d3ede3fd8fb593f627f47d9ca1d1b453ec63fe8ee986b60dbc7744faf90b63eb63d8884e9f57169c3778fa99842262a7d3cca7107d3ca605480a70f2a1e5c3f7877515b93c1e05480a7010e02247948f070fe53af63978ebc9f4b3c3441f4fa38152029c3ae875f0fda1ea456e4fa1846e1c0a7cfc79510813e7638787029f373b644014c878152028c6434ebd9d7a1bc27ccc137156136b63fd8dad0b0d3e5e3c280a9014e219439087f29967086438986e093032604659832c9a9f12346a74f9581f20d9c76e84031df20d4a7c9c015003216027c8c3b910653e3e1a786f69f1b0d4c6148350914b22940414f8b81f23e2624685aa993f327c3fd4f878e1a1b727c2c7851d893e0e3ca87ee9a7b34f434349ab935a26aa7bfcacd10c6) (ReplayFast.packedGroup 6 0xf641eb860500c140c617282e306a140be209902d8c8e210a815c169065921ee43d8082913b01844d0889ca0531fac29087f0a04f0c3407c836106aa3be42d6502599c6261a811c605103940863568b6898133024003495393ea254a80fc2d705aa0d4280ec97312a3281c4a848158e66177440a501b809604ba80cc1ed075d405e02585dd0269405607c8af2a02731cc76e5011998a207a505ca0d1416207a807c5dd1025403615e83aea0171eec42b50098e0e088c1aa5007845e1ae437850058f2e20fa801c55b17b72f6c041500185360eba7ffc8bf02313ff60a781b09ff7155426f4ff98e52203a7fbc7331e313fd639988129fe31ddc3a84fed943a20fa7f5c4730db93fa61db83af02e62fea6b4c7891ad1255e50289569fcf0c54205839c883b127c383441b883a024420d4d1986ce06fc76e84351a3226127e4ca0f1352181c7e4882098e3104c3258842938731c44e14fe5895215042a787ec9fc30bcc14f4f398c5e18b403a4f118c5218ac03a4e538c7e1a2c29685a69c1701c403983ea9bf31ff464e86f499a30d0419e817d01d1313e1e08b46988f313c01686e0986b14842b649eb8d5a382a265c5771522132a4e2c365122b0c54479c3f706a1164e3978e8289973f9c606885f19a23f9c42f859b181a132c3dc82eb109e19747f6872f0aee37e45c4885f181a166c7f38df90b2615dc61a84cb0f720bac427865d1fda23cc7f087ef0eea245451f8b211a4e0fa441a8e030bfa3fa459d491590be30342cd8fe70aee132c3dc82eb109e19747f688f3062a2454588497b93d61fda48ac365045a37e426582eb0f72217c606884f0cba3f9c2cd8fed1fc21fbc3ba8e6d0eba18f41fa85770b26168c1a88f39124a28644f389b3134a271437a897b122a15bc523875d1a4e06042cd88351c0617f40bf8b25169e2d9c5e28c470da52f16259868492f73f9436548f38e422e1a265cc0d1fce30d41fa85931bf2217c2cd80970cde06840d5884f1b1e132c3ca8e530af212ac2da85c912f63c444798721173e2e845a18afb162a0df418a822d0d6a3092479cdf910be164c78882411fce303404b866f1b1e166c407835b071a3fac3c2878d14ae2e7c5ab8ba116862bec58a82a1178a0c5411680430d6a07bc79c81f111e53c46397880f070e28ec5968bc50f0a3a1610686de92f7217c2bb859312f626e6397880f070e2ca24bdcfe7181a025c3378d8f1bf239b40d5885f0b3615e425585b50b92213c3ca856f0342132c61a83f512f62cec5b58af3161a0df418a822d184925ee606885f0b3637e42bb8fe7012e19bc4278d8f12f626e41208e6d1ca61e547f887cb1d8a0604319806d00e62f1415081ef03e23c1c2338b5916722c2c1168f111d093fc642f880f071a3fa47f5cec50fe60f9c1854fe99cda1d74417878b0c6605fc1a181f11e0e1b3423389b3197a2ce24bdc85f12f526e642f85fd12f73b2441a87cb101e0e341f48a4f1a4d164e2bb831f1bf2217c2cd89b912f63fa4008801314522a643908785101e20344188ec50b7617040c08df50b260f8c3198ff10a3e087413087f29fd33f9c606885f19a237e44dc897b1fce217c2cd8c0d186a164c7628785170d37e67f38c0d10be1ec47d78d350e2a214433785b30e1234ee01e8d3a93733f9c606885f0eea1eac76288511fd20e9461a8757002637e24bdc56f1fce217c2cd8c0d12f61d7476289b90b2525ee7f3885f181a25ec4dcc9b913d31ee420a885093732a444f4497b90be166c4bd85930b9220d42fe89b89fcf19b461949b996ca39b44dc8fe588ce2d4a4dcc6cb1372279c4bf858f01a22bda690c3070f721fc24bdc85f0b36164c76287850eea1d7469a880d0e5e1f2c42786650ade0c344bd8fe507762cfa4bdcb4307760c3c7f3459b8b8a34822c9c5770b2620bc0c0897b10be30347f487b70f720c343d587b107723fd4039806b05923fdc0098a9d15421ad47f58a990e423fc4406859b1be93fde04b866f10a606840d584cb0ade18ca7f5ca851fd629e27fac59303020c7c1f54ff39522025a7f8c7210dc9164e42f8c0d1fd20c3476487850f9620342e4859292f7217c6068fe90f6e0c3418f872f101e20341c585c50b82394c7f7882f0f0a164e2bb87f91032164c5c387b112f62e227f7c8310fe6060416283ea9ca71f3c7294fe9981a217c42788510cba19b43378fe9101a171420c82eb1fdb1fac3f8878b0ad93fa642f8c0d10a2213c336866f0cba199438a87210e5a1cbc7f08fe89fd70dc4784856f15113fa61dc841905d61fbc3ae87750ade0c347f3cb871fcb39b4588835f1fba2dac7f1cf0916b13f863ee8e538ada147c4184c0d8b463f4a603c35d1fb927a604b8c350cde214a4bdc85b1d921f2c407835b0fa21d743d887ab1cda0ee44bd84671e121b2c4d989b91432279c48c832d065603440f88a7514662bac027827104463ce24bdcec90f161ee43db87ab14862a146938173181a2d4a2c9c97b0f62301c2c98e531d921f2c7f0880d0b762dec3d887b70f7225ec2c98c071ca63b247f087cb101a16ec5258d2707ca2cf41878a8d012e06142e88b510baa2bd43d58a4915162b1c407835b0eba39b41dc879513d13f761008fdd1e653f862b78b7e9fbf2a9404b4e538f621eac73683b90f721edc3ca8b6316de2a245238ac3150e29145b580971d92)) (q (ReplayFast.packedGroup 6 0x1c6c6098b7aa1731ab43578b890f762e2a85bc30f126142d643b88cca167118424c42b98ec60ae24a7c46d129e255c5f986b9093142c645d88a4a15f24c450d50ad8eba20c2854c6b30d621ab401b85870b12119c06690a8a15700dc29990a98932001c4ae50a794364192852c30f196234bc498832f1efa1ac435980d3019a0f0c5f98e41214717fc850c4690b0d33ce4ff822d19e534061fe8d0114dd427e4658bcea13b287468b909b8ffa42661b68363160d29be1dd8a6ea12f2e445c290958c822dd2849c31506a142461468756a11f150c2a684e4a11b0f04219508b85363fa2844c3f70739421e2d480f915fd16b607c85aca10b0dbc1b68aeaa10706a40aa508188ee1b8a83fc2f305ee07ba83ec23b0e1541ee14d903f0ea541e681f8750a0ef1c5c38050758a9a12ba43fc6b510fd41c68389073976a1d7c5d35071976a419c5d3506f9cda41b63af86caa0d70f04746506993c2264c833c6af0d9541962058842a0b7102c1cd4f57974e2c7c7ab8bae9d13024433b4675805600a41a046718cea024c3384aad8fa61f6c3a84aa9835a042a028c0a300a12a961b2836715d52a8607c8af6953b2cfc40f83c716512a6615d875294fb005453e4a959aa6207a548c07102a52a3601f803d0e152a263568930950b1d4c3718a0783d6281a540c20118c129f606f8a7986820cfc164821e94eb1744538c71b102529be187837114cf08041954a2987ee0d942194a258e4e204a50cc75105821d6a506c1bf06fa10ea503c2bd043928160ff8c5893fb0c3482d49f58b223a2200dca4b003527ce52389f293e3299c4f849ef94a627ba4f6ca6313d9279e53589e693c3297c4f049d5948627524d8ca3b136126b651989ac9343296c4d0499394ae264a4c6ca37131925ee51f897a92d7293c4b54097945e025a4a6ca2f1299252e516894a8073009c01c402f944e00ba49bc01d126d01460138050809b009c026404f804e013a023c09b008d011604d80448093026c02440478062011a022c031008901260188048812f28a404b40138026025a008c011012d003e007809680372a3400d49f39512006a4f8caa9003527be54a801a93db2a9400d49e7955a006a4f0caa100352756542801a936329f400d49ad94ea006a4d0ca9d0035264e54c801a931b29e400d497b9502006a4b5ca9100352536538801a929729bc00d408d811a006a045c08b003500fe01f801a807b00f400d40398072006a017c02f003524de512801a811f023c00d403b8076006a030c93700c1001e49b800691c324dc47040839342020a44dc9e1113521f64f0887c90f3278443c490f93c2243a449c9e1112521de4fa887691cf27d447348bb93ea22ea459c9f5116522464fa88909293281c4ea4947940e264a4a2ca0712d523fe50388fe9163281c45848fd940a23f2475ca0511d522de50288b691ab27f446a4931941a25ea468ca0d11a1079e50681e682db28340b6492d941a24b2454ca191151066e4a2819a914f251445340b7928a02da483c9451261231e4a288c6915b26b4456489f935a227a471c9ad131911264f384488573279c15c47f793e61fda46bc9f10fed23564f687f691a727bc3fb46bf93621afa224c94b089123464a48448915b253422448a9928e112215cc9070571079e47181e68337235c0cd416d91a205b2453c8d502d9227e469816c816f22b405b40839152020a44dc8a70105018644f806091332264030487d91360182003c87d000d21e643c800690ef21dc003491f86de247a62ac36118a93a3e3568e8e985300cc6144c1f806a307a7f2c03f1fc921be011886e9bf31ab46fc49fb8f0a27ea6f5c0a71bd5347635a8d1c902b0e2c40a50638e22107280bc38b202d040601981008607027c18141c1813a070206bc02101ad036601080d8840b008c10242078046081a119c0350465125e01b8496893700dc24d4499806e1262236c02508d911ae012846a808f007c0234045803e01122aec0a10ab9156e050855a8093007c02440d58042035261ac0a91869359e3868d669d0f216c7434df5805a37d26f7c02d1bdd12be01f84ae895300fc25444ad807e12b2255c03f095511f6016847c80a300e4028456d815215b2075c02901d503a601480e881db00a4076430b814e0c2a0e5c0a50395073e05281ce809b00e402641d1814a0742027c039009d314e1528c52988700fc62141078076041a084c03b0211090601e8240847b00f411e410b8076042a23cc02d08f108860158220839b02940e6423f807a08fa121c03d048511fe016847e88f700b423d4481805a120210fc02b043d0876015821c9eff145c7bf43ef805a0fba4c2c7291025247e07c87ff13ee286448f898520c30d5c82fc2231cde1c2282ec20b042a0a7a437c6ad0d6e1ae4003820710de2814472505b8fea0c5c10286cca0b306fc1b98434a0af060431d905580e60fca829c5510a861fc2828c7eb0a8a1fca827c70704463a02826c04b09c9412e27c8552a0930d8460b49d193ce2742821d0430ffd411e2088840a08b012c09b5033992237324e6c32b122f27f448b48a3941a273244bd0350f3a020c4518a07112e40cc3b3876500c1410e50589f8a08306a41d8503f8eee1de403a503d97b220ca81dc293075d40e60b4882091432284041503785820a7a81ac60707b22082819c81f103a) (q (ReplayFast.packedGroup 6 0x3343fd813b154623344678877120645bc144505b861e2acc53b8b1b07fa0eec82d87ff1082210c4fc86470c8a34bc496915b065a0e741cd80cd227939268b6835f1c9142ee066858aa13f16a45644e49a2da427c8be830f072a46048c28641107a45ec724917f127a461c41a83b91efa244c48d8be5198e15dc21a867f2175461e8bf875d061e18841dd90591fba349c5258a3314b6172469a517b872a1e54187883310620ee470586211efa0fac48982c5057e45ec8ba87eb0fde1c54396856d0a7e1d5c7368cbea30b45b48be8e49143a41928c1c4670da545f68b8820120ca19048bf917ca303018c032859107d620d28bfc78522e945f61ca8833106218841f5864110660b14100879522f645d2631c13b18c60a228bdc7210fd545d62bb8b78a13f427c8ba8bd6a2f31abc5be51778e4e20328baca1d1c93245c724509f97ae45b48ba86410c8a191c1fe8a1d122e456c1009177144622241dd8435013a427c3c28a96a2ef287448b915b143624b4491830f10660ee4196839d019a034409d88cd117604041a95175a2da20fc8b8ca1d144622248b851738bba430a8b8c91712460ff41dd84331efa091c849516f8d7623528b6d15f22d719048b4c577161d459e06890591a6734cc196516585221d4a8afc3fd10860d7482dca231112286c4968a1d122e0eec1fe8a7715663df48b1905b22bd458e1dd9161837210d282dc3c3061e0a9c82d515f943a245c8ad8a231112286c496830f07fa0eec84f8433073a0cb404080af0276233c4878302a2bb180c0de8686a2b70c3c1e2915981a60cb284fca231112286c4968a1d122e0c3c1fe83bb073a0e6c1968433015e04ec169909ea2af004c007803ca2ab0cb40ad839c8a0f1d0c2838748a22b1b8436e81e92229454e057813aa2a31dfc371514f8ab2453602184bea2971c3436f512b84021ab479987a32255434e357879f21a544ee3fe89f9140634bc4968889061e0ff41dd913aa29308046348f7ca28f08043695141a28232da8a2c0f91605439e5118889143624b450e8917061e0ff41dd90e6a28345048a1c57116e545062b88b0d21d244fe320857716c544f616f8c84a2770cb41ce843320b210d4057815905fe035c45988a4a1d30c3c1fe83bb06e243a44214cb7996e2ca289bc467164532de65b8b84a26b1e7c42051078f521c02866c907144542f622b858a996f32dc5c850a58e2a2eba65bc30f220e43345888cb706f242f4323864516ca29345478acb171e42945c387ff13f227dc6588d2f194a44d45e788a51262442c88885870b12110c066887703b6392a888c6030bfe2fd2885c37921fb0c3c88850bd96220de45b287ff13ee329441f90a5170e2e3c3ca910b17161e5c5c4870d1a7e37046fe9112a14b1fe485e4cb7971e0c3c87e90650c8e19145b28a4d151e2b2c5c690a5170e44d45e788a112a244e457b837701a244ec65b8e3303fa25fc4c18965123a0cb41e28e41226e17145a9804308c6156425f513b81a20ddc187867f0c0617fc72083c303fa0ccc489891b197e331c692858b1bd2110c23651398b9244de390880ca26b103442087950f3e442c5c550a595962a3c52686450c8e0c3c10090a5196e2bdc2e4881106b62f5c2058a6f0776244c5f2892b197e0d4c818839d0d621acc5e780b3181142961008acb151e293433f913515ee1724408835b214a102c49d8e58a26b08045658a8f149a0c3c1bb80d1214a0cbc46089131bd232fc5a986ad0b8a430c5c4513388ce25f265bc37701a232dc71950fd971a287487e8b6522662e1c39088c31fb220342e485c515ee2d4c0688de90cfe38ca899ca1d122e29ba87ecb651a022e1c8998b8b0e4243f2899ca1d122e3f6418791010b922bdc1bb80d1065e07c4871858b1712115c38786e0a26317fc88c5101a2022042897c3fd225b0dfc67f512b8d9e2f3c2888bf4a2531dbc03089d8a24f10fc24d51258b762032891cad715362fda890c79717ad447e115822717a144762aa87eea2371fec5c651198ab21a1288bc6e10dba4456165821ca2271e143f44dfd9bfa15b2888c3c3221f07f419551078ade433286cc9691c81433686c90cca17f28745108fd91b2a42fc46a50d997222ca484b910721b144366d289f6a2171dec3a88831221320cc61c90faa20f2e443908b29212e2c44880880ea20b115c881c1f10dc144061ad90ff861e366c20583bb143a288c48b89231112208c7be50fd8ef620c441986dd0a4643ee0c08632a1f308f487bc01903d2311a87ac889144543ce18a836506a143c635a90ef891a3eaa876c78521d71c8436f50e9943a286c5118917125a2224873c32d073a416421a8159015e061c09d80d711662332872c40b06a5438e35a87971262286c41f50e18a9e12a286fc70f0e0143768678b98a1b71e1436e50d996222e341bc90d78ffe43564fb8ca520c943368668b86a1a71b345e7876117e94346207840d17ed433e1bc87fca19b425c5c88b111a022ca2865c8791169432638a880e85730c54857428183fe0ef418082810571431e4598898a18b144c72050c38e362032860c0a1013a1a2a7f9cacd1fe542fe4d585a7129e1a1285eca4d151e2b2c5888b8d04020de43ff90a513f1001e236800712a9253e223852d0b12161c06684b30a12253a85dc5890b0e03442338af516a21774408880d06b6) (ReplayFast.packedGroup 6 0x24b41968a81073a03445c9818f15f216a489c8b76a38f0c3c1e381930c960e745bb892f122e0cb454080d1172644e457c51c1a3862c4c8e3835f159e294418783c7239a470442051cd861e0f1c3d182df172a0e6c38a892f120e245c50a8f7d1502207c0f88f691725471e5898a9314a22b3c1af91c6a3970c3c5078a09122e2354495839d0736079439f828900b607f409d91c9819a0cc28e3c30f078e471468391c1943a286c48b8ce3125a456c87e8f65073a18248e088c91c81471618783c71136228446791c51eca207c304860b1c82323e87e82ab191e244a8e2c30f141e282448b892b23820e728e1cb13061e0f1c5cc8379185627e44fb8ce3125a329440f839b10821d7439d82790f2a1d4c5cb51bf8e7e0a228c0c6011eca282465288430c8a191c42083c7061e24ac1cd82df073a284c4d58a0f1fb2267c8dd9181156629dc44d88cf237d46061af8fd92376210c323884105be352448b8f7d22b643f40f9857723014706187915b065a033409d51bf827646f60698588a37703342c451b79842234a8d9c6ad1e1133f63248cfca36314ec2d351ad8c92365c6b2518195162b1c88e517b8c0238347b2511d996e3416322917a996f22848c08bce878732dc1e18b371a0a3fbe2b88b249a0b2cd45958b07235a2ccc20591b3165a0d948d88843143a28845118923135622247f78b27236e2bb40df8d050d0d3fbe8d88843143a26dc5118889144226ac50d88a31fb20e548dd87951fde07d40ff8ab9147646f441988310bfa2ffc34282c5223946f64db8ab714f62ae451c8a3b0eba1dd46938b3102ae1abc75086cb11aa390423090eca37736542d38fd9136e2adc53d8a39072a3fbc0fa81ff237620cc41883b90bfa10d421986850b0e06e40de82ff0a5a11a45fb51bb936e2adc53d8ab9147228ec3ae87751a4e2cc40ab86af1d421d0472086cb11aa1104876c31d17e53fbe7f788310eba1dd487651b98d5e2cc27f7cab9147617f43108685182a349c2aa8b2310661cb47f751b78b920c541a8822d1a6a2cba8dac0cf023546ce1ca8ab9147646bc59591b1108628844d587850e423fbc72bc8310aaa395a8d8c641235146be41a88330f222ffa8d6cb2b07fa1fec4fb91ab994a35248d4c577164d469e4508bcf222238642c3846908c239040658c08a34b1c5c69f51a388ce36b28cfc0ad06a5465e4508bcf2222386406780c92303390422e8c08a2e31acc3588c08a1db3b2c5984e498c8216a21e1ccb707862e6c724857116cd39265ce8b13159e294454983bb06e239248a08a6f1efa2e4c0f890eca2931e5c5cb514186e20eec1fe830f1226246c697892b194a331c49d839d0736210442184350866064c16f853d02b20c0445088d91c82070406885890a1e162a724cb1306e22e646488b13173a2e641fe8371077645245c98acf1526210442187850a7a0eec3ff9181140606344a143c3996e45047248b1d177645c41e18b028d7f444471943c381a20c3c1bb86bf176e0f0c1968913194a102c8cb43c381a20f0c205919f1702468632090131a91467e1008ba50e4207c42c1880d0b8a467c4208a1d1fb2162c22b86e0a33f1e548ce8bad0f2e35ec5d9519da1be129462343c386ee0344187832f1236331c4898ca517ca0f0c1e28a6515c62a9c20588431082191c322835306a240c40788225233722845e788a510ee3904888845c8d7f03441bb8ae3154e0c3c71689f91a5e0cbc20586bea33307b414e519390ee063c466813aa2e32c741af8b1d23262edc1fe919914de2e9489c8b8122e235228ccc913194a465e6a491958aee2e028c9cae3154e1ffc4fc8d2f07fa463635f8e4a9c9345047248cb6a0b72244113804704a939267248b1f06e20c3c1fb905b160a42961dd9166a0b70fdc58f918d17722b9c5558a690b060eec8528b8320b63df40f8919314de2e9a8c9c72122ee46462be8c46a2ef17748bb505b87760c3c489891b1a5e2f944958cc712760d4c1a8839d22c610d421980fd044a0564180905b0275429618791390b9220345d38a6f12262f941a8822d2149463e4c08588a31b2b9c5558a69061e0de43ff89f9140632c4697892d1112456c87e83bb1c960cb40f980cd20b60fdc8b1813b0739416e46688cf10ee21f42ff845c9c93392482d918d21322c6a8c6c35f20b5462e04d809f04b1461e16c82e304a146163ff89f91962461235fc7ff13ee329442186450c8e21044fc8d2f22b624b465881f300460c3c8c3892d196207f40f9820100460c3c2ff9111113a2f3c498879f0f460b7c35f844307360ca42c55187a2fa461c2c39189888624c28c3c87910ee233c452813b05be0e8a8c2c8a1114a2f3c720911108ba45f443b51818ffe27e4697915b125a0c3c4198831077217f41ce839b227a45f60668e1888bb11742c3505b861e0ff41dd91671c92416c8b6884122fa19043228647230a3df448e8a0323014616724905b22fa191c322864107fa45b4420830f0776459c41191818ffe45fe1878aa315be45fc4898be512560d4c85880b3073945fe187915b065a03348bf482393ee280c5f28889104545fe5518adf216245fc49050b186a640c48588100a2ff24b41ce913d073545f68b69064a2f734c4342516d943a245c87e915b061e32245118889143624b468b83fd0776458c219839d07363df419682ff03ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c54e90e7152629445678b1310ca2e6c1e383fd06e2323c5b391c51086341c42091cd232a45045078a09142a245c495888922b60e7421a819323a348940e0514194a22b3c1b883c71526207c3ae914114de31845c981f121d547161b883c7061e287450d8a23122e338c496888922b63d941ce84350c12061c8e84c8f86e20ff46475195878e0c3c1bb9195122624ac1ce81932389472e0f291de991f160c64751c9922e0cb28b4c15f23f543fe10091c922e143a62ee8a24a1cf43fc87490e7161a18047b28a09194a102c6a49168a1cf43a420590e71a9215bc587513f99c62482874d0ff078e0c3c874840b227e18047b28a0f14122854491892b194a22241ce88431a0e21040c9921d2396027c51451cb861e2824495839b05be020c44d8905119e472a89fd13f16c948ee36f86e30e4e11e26a9cd531ec946561bb8e14a1d348ac2c190e89f7f1e842458fbf1ac93cfe7b28f3f0d0945fe6c8895ea2bf1c3c40950ffa1fe45fc586915f0c8245a68b48b10a14b0dcc852517fa1fe45fa873c58306ba439a87fca9d0786219487f8641232a2e3a87fc37121fd126e021849a94e3177453852298446424a24dd14d097a116424d520587fa48a4421516d8ee61b7286ec60124092a7654e8a1d1a2e45b486e8b12a2db2a746e38b1b06be45b291cca070eb148b630191bca2db2a749168dc7163645b45b7523783120d4a91ac70d0f0a1b7a919cbb10d5e2e8a918c3fd245f0eec82c522d8b062a746e38b1b06e2439a54eca9d20ca48ae2b892298ade425a913c0430975489644d88dea4471a2c2858686a44324b449d5213845a2eaa8bfc5711621449e25e9127097d2f9e11687fd17ce424a1e2c30f07892a7654e8b9922fe41928c6c7111a7d45fe589837916ce2b3c5499213219e27e4697892d0816210468383bb227544f635986b10a262fb289dc30f065a0e741cd80cd032644f254eca9d151e2b2c5888b65171a0ff48c64a9d953a4192815c77b106d0f161e2902a953b19048b486450c8e45fc1bb8a9d15862a1c89d8b6ea43f144c5fa4a9d86ee2a74852517f8c8a191c90f864122fe15dc563521f95862a1c5b78379227545fe32086450c8e487c205835f17ae0eec8bf521f861e433c4fb8be50816463490ec033006a0d628c6c379219e27e4697918ca43707cc19752198ef61b8a852c30f2149485e1cd921584f21d4a909c3790ffe30b48ad4a9d907a2f5a1e1ca9d07862ca2908c3c9103e0aac1cd520f8ed62812872c31521c93fbe1fe920887872a741e18fef166d48361cd839f063a04ea8aac56f164d3fbe8aa8feea41708b45f45155a2aa2ca28d5c365160d145628a856ca2ab2cac205915523562822904c3c123e306fc21a51ef88c612fa8f5cab9001e004c00889b0a2ab2cac3008cf0a2871ffc89cc9f919c633c254ed1431722450c54e8b10a23b338c7b24a9d86be2a72880c60116c92a768a18b1122862e148a183c3081645545268a8f159647ac3fe8b8d153a244c48e8ca5142a47bc4214a9d95962a3c5269155223a0c3c1e383951efa43f454081f3170e440457b91f11086287450d8ce3125a2a747b2839d0736144c44e91d111aa241403e91dea20344045048ca51a9244e45ba51018baa2b2c5478a4d22aa47bc880511d861e0f1c88e8a4d151e2b2c5b286011eca28244958ca5073621044218d0705be191c8e251c3941e345c8c0c7ff171944765b2830f078e18047b28a0f122e32247be915b21fa0cb40f980cd0c023d9450989ab141232945078fd9081a103c5478acb2239450e8c091c32285481e43e88cf06a6063e0c780b3027548166868f64a4070b5c12b52018aae122425e51ff833218fc5e751f594061ffa8e1d181078647d4589840b06be323e5678a5115260c3c1e391c31732323c5078a09122e24ac652832d073a21044218d0702b602bc8e681931909323e18783c71eca207c2898c8f23f6057c0b4839d065a47f648b892ea3f7183443e8994a38734341e38acf14a20c3c7b2881f238605a4634cc690659470e289860d132e470c03051f5a3020f0c20591f50ae22c328fcc011131947de00889eca3eb15c489f51f3925a0e728aac30f078e455289fc35f061e0f1c89f9155a06a283c50489171256455289fcac3148a0c3c1e3913f1086287450d89171246338c49683531eca0e740c7860523a147c63228647061e0f1c8f78a0f1412245c4958ca5065a0e741cd8841018e44f28f7c6450c8e0c3c1e38f65103e18146478bf5113a2f3c4eb91ef1082287450d8917125a47441ce51ef861e0f1c3cf82df07361db449789171501323e1878c8ea3db431c06b51eb861e0f1c4fc89f719c634bc4968ca51eca40d41ce88430c0a191c8e851e9942626ac34351198c0a44628f3cbcb103d479605685a8a3c71e5c5d551e18aae1a2a8efc73d051135e6010801f1af2045a8eec5711585476e25f8abea3b3246c6928116a3af3df487e91d583e62fb28e9c0b30b51474618790fd065a21f405791cf919e04ea8e1cc69221546061e19181173a2c7c1af91c2a38f062c34351c38c023d945078d17122e3f645738aab14d20c3c1e387ff1efa456c87e832d15022ee40f881f3019a2e9c2c388d508ae110c3708bf30e4e39048e0c46316c146061e1840b23022c4c8e191c106e20c3c1e391c71086287450d89171b2a) (ReplayFast.packedGroup 6 0x241dc83d113e2219c41a50ada15a1b2a9d2c00d001600249a753a387a20c341ae80d127430cb448b939f941e385a31bc06900da18dc94b539d83fa2fd27b3c3b91ecd4e6e3ce88a0a733104c1a99397832e210a9cac769228e4e4e287881ca723104c07a8352a71f1ffc76cced90b554e0e006800b0012294c9c1896aa71b00b401587250dc94bf6006800b00124bf29c5c87d12694e262428bd0a70f12343568ce8910f28fc20583150c82221a9c2c6af0d6a295c6418a5aa4df0034005800913e617349375383801a002c00486010ae227ca29bc53727031104276537f92520d529bed2e50d7224c29bdc70914b54c5698a8926a6f3387c4d051c78c86471a9bbc0ff0b514dd637786f70d6e30a29b9cee706854dc665f89f6a6df0ee48214c25845a30941ad835f0cea28ea9b6ccbf17b94dae1ad826ca2c70fec8b1502d881e40b29b4c37b251d4d9e42e884ea6cb14242858586a6c74d8421a816502c216229b0c16b26bf059c2c4535d801a002c00486af0d5a27843dd8a5aa6b7104c5e753598cae214a9abc3c1103d4d563e38096a6a70f1c82153519c1a207a9a7c57712d54d3610183cd06554d2e15a8bf6a69310449a3d03110814d1614c8752a687366c683887aa683100c1a8533f99c61b0c40e533d8b0a0cba99dc7a923491b0e65889310d86161a99cc7ff13d94cde308896a9d9b080476653358cc230ca97dd2f925f60732999c0ef036604ba998c8cb031d4cbe0df8435127a4cb668b8eb4a6571ee43db8096a6531c04993c7070f6a08f2992c6ad045a424c49089251a5223e44b28c210d96095c25f86f10eba0bf42aa8f82a6471ac43598bf2a4e708042339273065d4c862e4931f8716204298ec22d04a14c6e35886b317d94c6635388050d452a5654a832ca6131c849848a56a62f235c98ac8e31cd5388e0688e231db94c4e1c48a32a62304dc099819f03994c3e3ba87509ddf06fc7778e32a61b1dec91d530b88ce08047835309801a002c00487150e5e1cb44d0898d2366290a983c46908c22fb2982ce1713614c0e65f8a0894bf43c452f5301834e1062443c0f9110e0d4a97fc9f325fb15c44b5469383a2072c34992fb8342214a97bc859102200a4013800918ae4bdc2e48aa9025e4be60d181cca5ef2f8c42982f9083206ac0d0812e9d971dac1e988268eff080c765477d8efe1df403a52f5845a1adc1aa92f381fa21da978c0e5067d4bbe038806f0f254bb61dc8342a5d716ac7d4cfa90de910ae11680f9091a010c735898b131e23e4463892904ae04642158356a5d31cb427352e7891a010c735917f09794b96249849517a14b8e1f383e900e93176419883107ce0fa462e4dab906620c436f81811b554b861a992df92521fda96eca0f103d4b6e06889810b154b6622584aea5af15ac35552d5941e26dc36552d38a6a13ba968c7950fd54b3e0ba83b4a59b0d4c605cc0b12414b2e1fb8b4ca5930ec415f83b6a58f0c341e88fdca58b0b6c0ee8286a5870ec41da82f1206d4b0610c86de9f83100c1868fc117a94afe1a992a30802228295ec50b23f54aee4db89170d9a4ae63fa832aa56f1a8435581a303954ad6281846a9983330436552b395a2004400789eea5631acc18888d4980707ec60152af87ae1dac40f52ad8d660c4449852a9806e4aa2955c57715954aa65fa92a6820f069408352a78a724a960cc8bcea5470d4c1708354a54312142d5529f818e0c4c196529d8dae1b64294529b8022004c01d52998f521c0a94bc029005a168294ac4771f0d293e30a8acd149d476e050809b23b54a4e3c28830949f293c788529190d220d2947c0d11c5a30b4196528d83ae0a9c144528b83b6081a7cdcf9b0b5143fe87f8bcea51336542d54f6983e23da2943c2df179d4a1606691d68e7724bc50e873aa3b3008400f8c051912476451852838ae22dba39dc39b0e762102940d10d0ff949fe4838a14a4fb331c46b4e1586e6385293dcbcf22e232fa93cc615149d49de2288547095149d66ca8e1ea4e732d42c54de981a237a2675c78f19d549c68c5820115a549ae23184b68bcf179c935526f805200b452386250b41179e05280a90bce1aaa936c6af197d49ae05280a90d5149a601b80330b55499e4468046a4cb1ad4498525180c225da411ca6f170d0f0e4118b3716560f0c92883fd1656210c50d8ce319e21804931cb250ae22ca2930c7151025497e1be8feea4bb181c92dc3cb104149664d48fc92232390292bc2d905c6095a92ac2b5103d494e1e4881ea48f1d9c40f43c390460f0c59a8865248d49463209244a49f17f476a524d8e1e1b7a925c37d249306fc21c524790462ccc84c882316662cac59b87ff13ee32942058d49248b2c9c2bb8b28a48708b484952418d72089c378521d87fa47c28e0c7111aad208e54e8b1f10460d7c58f91c1174e487454051c1a382487648e8a151eca2e7430091dea3832c7c90e8bb9173a47345b986011eca283c1e38b1f18c207c47ec830f065a03348ad8ae7155629a42c388d508ae110c37091d70e4e470291fcbf503720bfc5e7523d8e4e11d4370521d973a0de486e91df96e647362b88b9090472a741e18bbb10ca208a8e2c891113146568bf84b690472a7458f8bb906f20c3c1dd87fd13f234bc72583f71045450624285a6a1cf06f40b48686991f02b40804a9d861e)) (q (ReplayFast.packedGroup 6 0x21844278795184a4e9a841c48913c629ac430831f00d601a4006800b001227c41f990ff00d20034005800907ea0fdc4bd88530762195c84150ff87a212244f18a6b10c200340058009118228cc2d185db277a0e2c4c69337061a0d7401480271bb610d40d9813101de2aa47e785fd0d49376e1e8800d00da00ac49e893b122e338c1958bd504021d7491d8a5693c7376c006800b0012230451984890b46176c9de838b131a4cdc523830d06ba0c7c0358069080648944f883f327a221046838c7121fe278c1a850ff945a289c5e7894907a200744908ce31a5e24c45ea882106561ce487f82b50c121db24f1c00d001600244608a330b464ef41c5898d045a08945168a2708064f446838c710106278c5e7884107a20c341ae8029004e00741a993c901fa04c460481b3086a24f48b787a4a7a30f44201830d06ba287451193cb922e248c444832b06a2091c46e5225801a002c004896b0912219c201800d001600244608a330b46176c9de838b131a0c341ae922506a208b49d3cd3514b54896433861510624e9c4908d2f065608043c28a569bb700340058009118228cc24485a30bb64ef41c5898d061a0d741ff82ff04520d44491893d11ba27c44b58615274e10ca46ec3d10865122699b8a470cf62304519830d06ba0034005800913da4f2c2ec8a43244a29ac40089f913ee280c6978be5111245648f7848907fe407c21c81c111b623744488ddaa3df0c341ae840101fe0d4a244c35d061a4cdc523800d001600244f688c114664f2c2ec880113f234bc8ac89f71b2227fc4b28a43063e28b45138029004e47bc4478bcf0912169c2d5852f01de03f425b84bd08c611640228245071e04bc34f869b273a0cac1dc83d1106a27c29ceca2d144e00748eac1fd23a947be1ae830d266e291c006800b001227b44608a33279617649128a6b100227e4697915913ee36444ff8965148628b4513801d1bb6223444888a10912169c2d5852f01fa12dc2318459113230241e681f7065545661e791589bb720044fc8cb1145a0034005801d001247bc1dc83d1079a27c45fa885d1bb547be40089f913fe34bc4b2832d065603345168a27003a4e7460481f303ee01148f7539d945a007422c84850b0e12dc25d850b273a01129e1ca27003a0d3c0ea93c2a6971ffc68a8434a44b230451993cb0bb2290c99b8a47001a002c00489ed0cf60c341ae8a2d144e100c3ff89f913ee280c6588be51b2222241a9936301fe4f449eb934b086a10cc0e0901f24494d2e1ae87ff13ee36449eb8009001600344fc8ce31a5e32945f28cb10806280c4449363061a0d4c07f934b13e228b4513801d07720f349e98bcf17ea376e2318ddb0b0d4f5e32493d58912169a9e9c35d0ffe27dc6528be5268f100c1869346a7a30024005800d266e291c4f6835d0ffe27e46718d2f13ee32945f28cb10806280c4449363061a0d4c07f934b10d227c29a5c403061a0d745168a27003a0f444208bd51c2e0cac68390310c124d2a8f7cbf526ca47ba9e5d337001a002c00489ed0b462304519830d06ba00a40138581279629ac20187ff13ee280c5f2888906a603bc09881b3086a0ee41e889f1279b21a476753cb863e01ac034800d0016002432b93cd07ea0fdc429885712f621741f983b1075e053c9e553cd918228cc1ae831f00d601a40148027001a002c00493cd10ba1ffc4f883f313ee280c1e88be5111210d49e493cf836604c29e6c8c114660c341ae8029004e003400580090ffe27dc5018be511120d4c0778131036610d41dc83d11d9e27c272cc35d07ee39629e5c2f3012e1f0414f53c98b460c341ae800d00160024077810b034a0d4c0d583f7278f0ec44bd513d945a289c00e85870da644f436753c590fa26543075337918228cc006800b0012173c99b9296a77b00a40138009026604dc947c19f021549e638e88129183230452993bd0bfa0024006800b06ba0c3493c89ed251e27c49dd89f30ade292c07c83d1145a289c00e8e2d13f227dc6978be51b224a7c195835325460d540ea92970b563b742e592a714864f0e9508c08a783118443b528f80120034005835d24f227b44608a53277a17f494783b925214a3e1868a2d144e0034005801d00124a3c4f992970ade172c5258e2d148603e44fc89f71a5e2f946c8929f06560d4c95183550b564a8476e81d5277f302495353bd8012002c006835d24f227b497e8f05148d4eee1e8928ea7730fcc1d853b79df23b72460c0090016003497e8a4711824ec29dac3d101a218049d053b38c7e478293cc009001a002c93c93b1a69e006a9d7d083012e4eb617983b6a4f349e4529800d0016002497f88c181f206fc186835d145a00740688115118222fc6588d2f17ca3644719832d06a64a8c2d485ab0bfe180c9d4c3cd255149e6186835d001a002c00493a5149603e49d4886724de034493c8e2313020cb473d863d0bfa246c4ea8d250bae04540d986a4a4f34ea493c93a6a7534e9452580f9061a0d74006800b001227c41e893a90b9a175c5238a431cf7034496d832d1226246c6c88d251cf54ea6004800b001a27c41e8830d06ba4ea42fe898125fd4eae397838c930303444c08e32a7530f449d28a4b01f20c341ae802d0052168452380d11c460cb431e891312362f946928353022a100c0d98a6b10c21a929d3c00d0016) (q (ReplayFast.packedGroup 6 0xa44608a33004e110c09781310bba0e2c4c68a430baa291c4058809274a292c8f7830d06ba28b4513806b00d200b400e802b07720fcc52f8e5387ea105420b835306a2025c07e82290a562f3c3708a5722e23c2252fc00d0016002442888530f2a154431e874b261a025c4d087c314bd1d2e0358069001601b4048866b035218cc1db88310e960a7a221c0b700124e94525831f00d601a40858aa903564f249c28852827b01ac03481cd034206749d792fa816f0024006800b25fe0024006800b03c2122452989ed274a292c1ae87ff13ee2f9450188890886376c8878d9113f234bc658830d145a289c00e9159027a0d542d485ab016e47fc7e792f7019a161c9e1846327520caa09ed3a514960024006800b03c225ec2448a5313da0d743ff89f717ca280c44484431bb60fd488791ef140226ac6c889f91a5e2304519830d145a289c0348029004e007407780fd069e04c409e81b3039a0674729868707622f3c1dc90fd2221376e24488c114660c341ae80690052009c1a980ef1bb604c2887c8c114660c341ae8029004e0ffc80f92a3087203bc9e74443a74a292c2448a53001a002c00489ed06ba1ffc50089ab13ee36445f288c114660c3418f92fd148e110c122838f221e4c241ff822906a14c261ae830d274a292c2448a530ffe27e46978e7922b227dc5f291ef140226ac6588009001a002c0f0897b145a289c00e8bcf230a44445fa8003044a4d941a88355027a1a12887c029004e18fc72993330b5139e61e6910e88874e9424492fd0bbe291c525800d001600244f6835d0ffe280c4448a01135627dc6c88be5061a28dc73c83ff203e0d442198231088539e651b835d061a4e94525848914a60034005800913da1ffc4fc8d2f25fa291c8ac85df13ee2f948f78a03111228044d58d9126120d4c1a880fd1ce639e40ea822f0656110e52d83d113e2110c31e8fae8887169c24184429cf31ffc4fb8d91145a289c00e91850c7e169c972848f1cf208ca739c3cd1ce60caa984d3a509124bf42ef84b106ba0c345258a53001a002c00489ed0ffe27e452389f717ca47bc50089ab1b2207844bd8a2d144e007405b80fd069e04f42d3848308864df44d0444394a600b4013800d0016002438f84e10aaa1a1430089f112d63ebc3358669261a025c11c8708827b0fd43ff8a03111227fc61089f91a5e32c45168a2700d6003400580090c7a16948ff896b25ee161c09e8a5b10ae4c343e387bb029e0a7c1db413d944e007437a86b90886302205bc35d061a4e94525848914a61ffc4fc8d2f22b227dc5f291ef140622246c88cb1145a289c00e83550b5216ac8ff863f1196229409e895b016e4bdc2c3843f183e126297bca2d003a19fc88883cd21fb399c1954fcf945a007419693d30b1102de06680b69bb706cc0e681a1112706749e341e1a74a292c2448a53118228cc186835d145a289c006800b00120fdc1dd81e113e6376c2ea85d313da290c3ff934b13f227fc4fb8a03037a06e4697896517ca22247be832d21260d4c21980ad048e407c06b88af116a228444980452401376e004800d001607844f9863721fa27b231bd3a50912230451980690052009c004863710b24bec098810b155206ac42941e187ee4e942448a53118228cc186835d0052009c006800b0012160c0f093bd21fa298c1c5898d25ee27c43008fcf1bb603bc9e78e58a5ef078487e8a6307760c341ae88592612203287ec31f00d601a41ca83eb07760fdc9d28a4b118228cc1ae8029004e1ffc9a589f703662f949e4813083c31224529831f00d601a41ca83eb07762304519830d06ba0034005800921fa375c53185dd148607844908cb119c634bc8ac8f7d065a03349f089f125ee21641c58835131a17f42c3846308b24e720f0c8c114664e94525848914a643f46eb8a630bba290c1dd83f7072a0c341ae8069005a003400580090056424c1a9822301fa07844f892f710160e2c4c6822d14b61b8452b8f0926ba1c0a0f0c3bb145a289c00e86011eca283c5048a151fb2245c46a892b11124d8c2c38f7d03c20e6c231845927bf0a9c5f650fd87ee4e94525848914a62304519835d001a002c00489f913fe27dc6588ce31a5e25945f291ef21264f7c2ee8a4321fa27c49f0c6011ec943f61ae83bb1efa0754186832d019a45642448a53274a292c18f806b00d20e541f588c1146628b4513800d0016007400492f710b20e2c41a898d0bfa43f41148249240232da9efc35d077627e46978f7d274a292c1fb89f717ca424c0ea822323de0c348ac8a03111236442448a530b0628b45138027001a002c00e8009005627b42ef843305fa0ab480f8247230a28dc31f82710b4e1c7c24a89a0a7bb01ac034800d001600241d883f310b24ce29e3c35d001a002c00484351cb20ee49e353db8c02385a9ecc7190e054f4e1e69110a75f0ec49c2c85907e54d564738206a66f14e437748b997ea22e2986c7c526a9420e6718e1689130024006800b09124ec2612c8ef0465278e17c841e89132304519830d001a002c03680090056168c99b84890bb64ef41c5898d13c629ac4309083274e4ebc4278c2526ba4e1452b930d13c14ebe00680090b46278c53593370cae16029d3c069001a002c00483f507ee214c428897b0cc2198c32b93aea44b0bcc04b50ff853210541db4c258bb6) (ReplayFast.packedGroup 6 0xac45fb40698012002c006806d1476110c18a897b1b6227c43fa867500d207842fe9297148e1804529896b0cae394c1dc8fcf13da1ff44ff8a03184222246ed83f50692218c67388550de626827e7c8611a26214c35284170395376e32b8dda9ca701b451d802900560d0a6edc675086a06cc43186a49b6300a40158aa987c20d0a52fc9ad0e9703e41ab41e180da28ec014802b14be4dcc529867500da28ec006800b0012283c4918d170ffa298c430874b1a2602dc4d681e106ad297e004800d001619d40368a3b005200ac5548a0f1426285468b89ab11121ff4531834106860e241dc89ad037e10d434383f514bd2aa60368a3b005200ac9b948c188c2161a221c06d147600a4006800b001200ac22183f712f623041a183b907c227c49c18821118201b451d8009001a002c22183f712f600a4015834307c227c49c18a530682100c53583f50cea283c5098d1713561ff45318389135a06fc3438a5f8c7a217c42948c18886100c53588630886100c9d38a6a912717f4350474b880629ac43093a68887110c33ac06d14760d6c33a444380da28ec014800d0016002401584431242249449189291a5232c4610893d14061ff4531834106860e1c1c483b9131a26b421a843305fe0c040da81bf0376294c05b886b1a6a26844498a570d5a1bd4460874b13e523065168a27003a1bd4378853b179e2fd423486cb0a26161a449c02d00561c84370474b801a00240058d35134215bc525848d101a1cb44ea4443801a002c0048443127a345c99c835300da28ec014800d001600240158341071226b407c93b08c6f219469a44899276338c9c1882088870d4c077806d147600a4013800d001600240158343077210d40d98131135a078607c8009001a002c9d840b780da28ec014800d001600240158341070e26341168a5b012f21ac69a406d812e29ac20180b700da078451188891bb507869d28a4b012e29ac2448da114a501b605b806d274a292c2448a53012e29ac3208403118228cc0348029004e249c49188e3127a16a407781e1026102de9d28a4b0912294c04b8a6b0c82100c4608a33061a0d745168a270052009c00e80b70886375c53185d50bba291c52186371242249c4918cb11a5e238c4d5893d143a4d8c2d493d7226239cc42380ef01fe2fd40978bcf036636c231bc30d0912230451980b7012e29ac036840306ba01a4014802706a603bc09781b3039a067431b8a2311124f1a31bc48900d202dc01488c11466009c18693a514960d7404b8a6b08060d4c077812f039a06740d980fd06a247bc52984431bae298c2ee8a4300da19045168a27001a002c00e80091b6a211c4bd903107624f1c1dc893d122e365419593d70b4e07549c4444380da025c535840309122304519830d06ba01a4014802713ee280c5f2888906a603bc09781e18366224c0e640b7a74a292c2448a53012e29ac1ae800d0016002405b81e1274a292c2448a53012e29ac3208403118228cc186835d005a00340058009005617542ee838b1016291c521898d08860d4c1a880fd045a296c3708a5708ce08043818795108e287451189b71fb2245c44493631cf244f2221c9271246238c50e8e1f0b4e211c52d84830f2a1c220f0d3a514961224529809714d6100c186835d04460d44491813d943a3682036c09714d6100c4608a33061a0d740148027001a002c00481e1012206ac0d0812f00da088c11e8351071624a48fa89ec80db07840d088c11466009c01481ab025e024424493a51496025c5358a5306ba01ac006800b001201b4185838b016f27b43ff8a1713ed01b60f081a1118228cc0138029035604c40978185012612249d28a4b012e29ac2018a530c820c341ae8a2d144e0034005801d001202dc521813d0baa0e2c4048a47131a01b43ca8847143a288448b89231b2a26ac73c915906a24f5c898822917ed078624493a5012e230451980690052009c00481cd0216107c4f18131025e025417582f5016e04f4404806d816e01b4521413da74a122409e40b7a74a292c2448a53012e29ac3208403118228cc186835d063e009c006800b001200ac2ee89ed071e1ffc13889f70e3e32945f28d911342211c1a886ed0b4d01b69d28489118228cc03684b10ada02dc51b838b027b4bf42ef40b7863e09141c7880b0fe1025e9d28a4b09122304519831f0052009c006800b001207844bd80b7027a110c49388e30c6e1d2c20a8417012e042c098812f0bba0e2c404880b148608f4995884f0c7a153470f937a8c6f02dc4608a330baa18da3a5ca5f063e1224004800d001607844bd80b7027a23045198029004e2aa4098874b025d2aa652f84431252280c004800d001607844bd93a506ba0c7c55481a527ba214a3a5c06b00d2202442888530e9606a49dc4a5f8886249c471831f09120024006800b03c225ec05b813d274a292c4608a330052009c0858131025e17744048a4310a2214c986863d26f1110e18f84890012003400581e112f602dc09e93a514962304519830d06ba00a401391ef088604c409785d50bba2024405838b148e290c4c68fcf14be27c41e88e5310a2214c1d883af0aa206a49124e53861a28b4513802d003a00ac7294a5f80d201b452f883507ea105420b863306a2025c334822d109e1f1452d4fcf863e1224004800d001607844bd80b7027a)))) (q (q (ReplayFast.packedGroup 6 0x296e006800b001201ac4f686750ffe280c44489f9196202dc9b14a3f863224c2486c00d0012002c12689d50cea02dc03589ed00d21ffc501888914c610cc17e89f91a521a0c1118465131a091c11686cd14b61abc38b89e10f52410c38289f109921dd43f648ef80d601a40368a3b005200ac2e98f3688cb009c015873104e1093633a80b7001a002c004806b13da1ffc501888914c610cc4fc8d29049a1a0c16a8c85147e119436986cb03aa091c3568233060623bc4864c85801a002c004806b13da298c1268683044619d405b87ff1406222421982fd13f234a4013802b055a0c0462c8a3714b61c641384a3f8cea02dc006800b001201ac4f687ff140622245318433049a1a0c16a843513fe25944fc8d29145a0074642816517ea242c71e8303148e091c8c14683801a002c004806b13da19d43ff89f717ca02dc0368a3b212625ec8218e52849b0034005800900d627b433a80b70ffe280c4448a63086a10cc4fb8be513fe25944fc8d2900da28b4513801d056228fc0b2851311323904473868306ae0d440c487f506320c5c43b845b0d9e081412682ff097e12ec29688a08d0728b451f8513003a19d405b800d0016002403589ed0ffe280c4448a6308660ac421a816517ea25cc48589ff12ca0b5471e8303148e092c23384bf09761a0c6d8c52d0ab928fe33a80b7001a002c004806b13da1ffc501888914c610cc158843513ee2f944ff896500da28ec014802b1d323214232850d0ed212fc4f8824b1b6228dc1a08a3f070a0c544d6811106a53216006800b001201ac4f68a631d3219d405b87ff1406222421a843313fe25946428e3d13e53a66006800b001201ac4f686750ffe27dc5f289f919c602dc0368a3b212625ec4108e539b6227c271eca2d003a394c5fa890b005200ac0368a3b068201ac03482d5060609141c985cf1c7a06e45294e5380d206f40dd8a530b9e28ca71ec029005601b451d834100d628b4513801d1c822fd445088db12160c0c122824b072604342b781c12402292a642c00d0016002403589ed0cea1ffc4fc8a6b99623052531c06d147600a401592ec948706fc69b88878d1a14bc2ad4709a6de0d0a379c0ad17d91226233858a816f01b451d802900564bb4006800b001201ac4f6806d14760fdc4bd8db113e22efc4fc8ce3080629ac410938310c64e9a035c00d0012002c0368a3b005200ac1a08389135a01a440483430cea28bc0358a6b080602dc4f883e1147e0c542448a4b01f2221c1a98a531242175c937896b1a52290c30a88310eba27ec3ba878508ce41a2244c06d147600a401583430012002c00680b713e20f8451f831508060d041c489ad070e26341dc80690cea28b4513856f0b8217145238a53148606fc021921d127a24ec49c88c3124624b465281190236424c9cc839d1a0e03c40678229190902de201800d0012002c0368a3b005200ac1a08389135a0d0c1dc80690cea02dc00d85c10912294a05bc0b708060034004800b00da28ec014802b06820e244d68387131a01a440588090cea28b4513802d003a03e432086490c96294c2e685d7148e290c02186e114ae119c6ed835706a608941148319114a21dc74c917f254102de201800d0012002c0368a3b005200ac1a08389135a0d0c1dc80690cea366c50e8a231b2a222421a81bf14a6170476e8a4a80d701a4014802b00da28ec1a0880900d600340058009016e0fd41fb897b10a227a4429932b0f560a7c0d483b6816f0034004800b00da28ec014802b06820e244d68343077201a433a80b7003617042658a5313e212260df8489086902de0068009001602dc4d0806d147600a40158341071226b41c3898d00d219d43798a530bae10ac52146f3801a002400580b7134201b451d802900560d041c3898d045a19d41c489ad01f20d5c49186f2816f0034004800b00da28ec014802b06820e244d68387131a01a440588090cea00b437087b114ae02dc52580f903c2298c52985cd0bae291c52184671bb60d5c1118709095219844274ddb8086248449289271962259469288e30b0e453408c85a90bfa15540d98e3c94c719d40348029005601b451d834110161ec405b8a4b001a00240058389135a03e440481e108861bce49e8343077247c2221c9231b2a41820f0c3f519cd02de0068009001601b451d802900560d041c489ad06860ee403488090cea17042658a5313e206fc2448ce707ea10d2034c009001600340368a3b08860c544bd8db113e219d4014802b00d229ac20180b714a60d041a19383077220845078a151a2e22243fe843514c606fc98940b780da28ec014802b06860ee40348a6b08060024005800d08860c544bd8db113e20c5c18c87f50cea28b4513801d03c220845078a09142a3c2c68b8ca511121ff46838841108610d42198a6305b218f40c681b310d634d405b8bcf0d522684604856b0dea121c52141e180da28ec014802b06860ee41a0806914d6100c004800b001a19d42fe896b03c2298c1c3838910d634d44c689ad134208b4379863d0ca6366c5258a1d01f2248c1ab46f3801a002400589ad0d4215542b58a4325ce15dc00d41e18012002c006806d1476110c18a897b1b6227c42fe9297148e1824305806914d6100c33a8a2d144e00743fe89f913ee280c6718ca51112207c4208d07108610d421982d9031a) (ReplayFast.packedGroup 6 0x2b427d8c0a5014602141ad836f15623e6609a81370172042a643c34915b202a405280a30e22321c27284e7158a120c22b8dd9130e238c6588a010b161ffc062835b06de3e626ecc0a9014a028c2d385ab0c7a19040778ad10d4617f42c38cb113f23ec21a4c0a9014637643fd89f71b220d247978ac10b4e120c39184e49e5f364470f4dd98ff627dc62f8ca50c822b44042808701123fcc052863d01521a8c3088ac50c2a2b942fe86490c9629b404c8a2b0ff636b44fc84571962338c7978589103a20840b38511056e2fd45e787a30dee0b84420434995aa0d2456886411bb10d261a485e69bb31fec4fb8d911ee637629fbc55b0d15376603385a71e5e113c23f43498ff602a405289f7194a21a457283491bb21a8a1a4c9f919c632c437385a30152028c04c8a2b011217f4566881d0c221d743af8ac515ba16242c3834908ae119c3ca8ac127ee137a9fcc4e525b2139a9fbc4af08a21d42702c2011c0a29ba9fac3e1075d48865a68fc7168d28a61fb8315145248841cd53f385361d629f5c341067a05f49f553f1867a4fbe1ee83df00e94fb61a0833d0dbe1b840be852527d70b3403a53e9915627929f3c4150f86215a9f2c71d195d4f8e1c3838900994f76293818100e93c469e7862b1e22349c9e9c3e310654f3e41a883107ca349a9e4cbd907d220d29e3c9b7122e4ae436753c38ad6172c35053bf8e3208e43814ea78ed23a9a88cd1190d0a1a1c2ab816317ed4ef66868821277319fc9a553b19082341c03582d9179d4ebe01280230da54ea651f831710ed4e9e03089d90ed94e9636292b8a73b034c8ae8d710b114e362ba93898ae626b29c2cab10022004c00789aca7070c341ae835081d702f4075537da6f60d441a9822d01f22bf29bdcb7b24862cf29bcc341017a3342136c0a7014609c4405826c97d721745f55373887e169a9b7c5711fe5317641b83b9087500260048c5ca5c70024971529b80124a6a675c00919d51df6004877ca07b002481e4dab801236aa8d7c009235d455e0049156a0f7002483d508b8012422a046c009011941e6004907881170024045403b801200ea047c009011d00f6004803c807f002401f4a8d80122a3279cc0091e7135a60048d689e2300247884fe980123fa281fc009207d33460048cd09c0700247014df7801237da693c0091a4d2ffe0048bfe987f002461f4c518012314203ac00900e92fee0048bfa97b300245ec4bfd80122ff29aec6ad197d1afe06881bf14b6046c35f888f00914ce67f98beb815202945f5533387a20d7482152c786be4b1a997c51709f94cae1ba8ccaa6270e04997530d857a0a72984c17502a94bfe1b1830d19ad4a9629792a4a5fb0da46488e64a5f70cfc1a18387043d4bde3208684a5cf2174418529787a2209a601c46908c2300a939c7f5016220fc42086ef0de210fc0ef82e1277d0d264fc89ff13ee32c46718c21194a2074410884102ce0adc2c38511113a275c3b6933f0fea0d24378526f83961a9a912c7a90e09480663b849309de22b28f8c6ad218a42b48a691f0a3eb16ac29c85a8a15b316450290aca3e3447c5e7825105622fd28a6c22b230e1bc289ec0f70b52063408a510f83661a9a87ecc71114143160ff90ad83ea2fb2830c58b04023f3c230832f06661fd418993610d9a21dc15b88989f9f07ec188832e9e6f03e408a4e998e5a297a729c0d11465354e6a98c609c7b1efc9a24cbb8f762142642c043229a36c425d4a638f9e1a9a519c467197628ca52fc5d71019296e1e682030665295e18081ff04a1294e08c824b0871292e2468467244d291e1dd830f1fb928ee3d58850946f19246b24a33840249cc3fa8c5a945f1e5c4204a2d8aaa0bf43f64a2788b61ac436749fb85fa10ca486c1bf022923be698855c8d072fcc0228487097519d63008e3288cb17f485642d5880e2fda126c467016f18042c3406d8f8219a442b406b83160634421402d90ae1f4c429402b903e00a6671893a804f0c4c498400b85c2002a00ed2c509da1d22006c1df03aa0caa005c2d5086500265178029001a002c004802b00da28ec33a806b13da009c52b83430772007451b938d0eba27ec82189f0803b0034004800b005a26840368a3b005200ac1a183b9016e01ac4f68675145a289c00e880313fe27dc5018c2117ca2224219843506020bfc11683510fea0d5c37a86f103123a64341853b02ca144c5fb402d804e295c016802b0e1a1b82034cef90b55009e006800b001201ac4f680b70cea01b451d802700561ffc4fb8a0317ca22245318433086a0bf412689d51c7a292c034873108ca09dc111838514bd01a633a80b7001a002c004806b13da01a43ff8a031112298c21a824d13aa38f452589f717ca3214219890d056228044d58d9113f232c45168a27003a263447782ff148e296c7298a330bb2294c0dc8f37114a226431f850d0a261a1279bc00d0016002403589ed0cea1ffc4fc8cb113ee2f946c880b7140622245318435121a10cc158824d13aa321471e8a4b131a0bfc4778a4714b6394c4ff88f900da289c00e88911166011c06a858b0d92118412a822510ed394e05b8675145a289c00e80f9036a3b741ab85ab0a72089445090c5196d38f6034800d001600242e385bf135a06fc5294c85816e0034005800900d219d418c835301e203f451985c70035)) (q (ReplayFast.packedGroup 6 0x1c3c4074dbf827e02a40528dbf0c7a1a9c2c8826d15ca04fc4fc8ce31b7e18f405480a50d4e17f47e98cb11562161c4fb8d9101f216ac21f8589019e179c2d18583013228ac2f284b11042207428882b700c239c44aa8317267e11b26dfc9f71b223bac7e94895827e179c7e98ab10152029c05288950d4e18f46df883f0f2a1fc47ac8edf28293d667e98ab10bae1c84397871515822b5455a8ad9149612346d2895e9b7f3f4c05480a5027e2254353863d20262ac244acab10b222b8444a932d143922562c1813f0bce3f4c2d185910bca09b457294150bfa29b405480a7013228ac4fc89ff1962338c61085890b0e207444a875d15b21fcc3f78f590f2a49cc49848958dce17f444a881d0b0e1c446df543d94a647aaa1dc3fd2873404c421413f827e21ac57054378afa2532529c36701a20f441868c0b0cf104fe558838104da2b9409f86090c163f4c558867b14da026451587ff13f227dc5008a03194a2f946c88d25111203e476e85ab23ea50dc1e980611c8222644d192bf0fea4ea42498a5300fa0ffc327835705c62102529c09914da28ac72092bf062e22744788bf525522f3c1ab81b514a608caa1bc7ff13ee364407c91f51dba09b4572867b20861ffc501888913ee329404c8a2b286e0ac40308bf5134650e432781b508024d2aa1cca6d0132100c9d88434a86f29b404c843307fe100c20094359156268c327535b81a20cca07bc0f70c9616a28d8c53d236133f66c88ca519f93aee5368099080a4d6a0cdc213068504fe7e98ab10b4609b45728583013228ac435886315c22ba41a483811d6a179470c89f913ee280c06480cf1962338c65285871042207467884570a220adc3ae887d17ea233c09f819b286a2b6438b8fa31d7550d65368099146e2f3ca19c40528631e8c420419b81ee192c0358407033550ae75a8ae0a82315f423c5339943a286c7ec8ce31f4e161a6dfc4571b7d486e35886b31ce2162a770c4891c62207c40e86b10d660f4c3048e709d5b50ac5644e4d84320cf25f5c3d3086509b6434826c8cf3100c60b426d9c9a02a405285e70d4e18f4a18826d15c219e41ad836f1562170c2ec85cf15922b0456287fb014a028c4fc89f7196236442d480ef025e0314244878515a919e605480a51c9a1a9c043808501122fac33c941097d71e14a1846798152029472686a717d620d41368ae115d218f433c8ab907c2435c55e467984da2b8456a80a9014a39343538beb011202142d186791916396c1368ae10ffe02a40528e4d0d4e18f42f38d910b5220d41dc94310eba27e46948ead08ce1b4c3ba85b69d5b280469289f91a5e32c4536809914562b042ec8ab101e60344719858b06663f3c2308c03040230240b2888f0092046a136d4310eba02a40528e4d0d4e18f42f385c10b9a175c2ed9433106a09b490d8ad91f2e4ce456a426d87722ac45608ac515921d74043808501121fd41368ad50ef62b7435a8ad90e1e203c1ad8ead1c4647aa756c3350dc2113c623426d958a2ac423386af0d5a2b7456c8cbb0f763b845588087010a1b4c0f8826d156a451c7568ab884db021c04280890e3a09b43808ead0446120c81391eaa867179c2e68ac50b822b242ed8ab10bae2b04a18875d0152029472686a70c7a2ba47cb8ad508ce3b8436587f51f292fae7268087010a02245f554319c9a20c2a17c087010a02247f94cab880632aaa16c8d9038150ae2bb8ff2a82350445645429856210caa13c85d10695096186832ca8471fec61786cea84344e43fd541f82a20ed2a0ec75f0d99506e45980d4a8330f1c19654178ed2207281ccd2f19c60f6481c8332a82b1fec57054138ff62f363008bcca823194c7f9540f82c24946928855aa81b25cc2ad4eaf810e021404486011d5e2b42a05c029086950267858e3e9d7b270c75e54078c02384a7aec0a9014e1d743af8f5ca80b1eac56e4e1388ce384aa01cc1914222f5299cc5cd0bae3f4c5628ac1091a4ce29fdc4cb15923e5c4428ad4a673119c2d386cb1a52261a90dc7b11e4d2fae5f58ff29f63164499c4ee9862a46da758c9311242305a757c6571fe53a4609880c1021536de3008e5c990f36dc3814acd8622486a1a4c34915b22b343868c869bb30c5c1129340990f0d247d84acd86923ac40778ee90ffe27dc6528acd112a4fec6cd4acd990e2b041a48ad91d6203bc77487ff13ee32946c889f919c629b404c8a2b1d5e2b9456693fb108620fc0ca879505ca3a443ae9043103a05ac6ec8ac50c124f5ca00cbcf07a62fd26ecc5730b4602246ec4e918152029c3f64dd989521c02566ceaf15ca3ac40778ee90ffe27dc65289f919c602a405385fd103a1d745668e91107d2b367578ae51d6203bc77487ff13ee27e467185fd103a1d745668d910c8216945688611158a37649ffc4570db93abe3c28eb101de3ba43ff89f919621b7422b80ef014a028c7b98ac50b1603140988eae9dd302940518ee89d633ac456293ff06921fec0438085011227e44fb8cb119c636442d48e4927f63fcc56885fd112a18542c38ae51f4f115c6df881c9d634ffc05480a71d6217f456686110c362b4457286410ff627e47d38ce30f2a20743ae87eca7ff0d2456c870d06922254758d3fb0ff63ac44fb53fd98e22f3a643c349190e3ec644a93fb0b463ec478153fb8152029431e86410d46) (q (ReplayFast.packedGroup 6 0x170e8a7813515d2225457083811006280469289ff11f227e46718cb1027e2b440df885b15ca1ec46ee804314ae046408d8255015a080490d8ac5289633c47bb85c31579512e09f8ad1013228ac302860710fa22d406c521b827e0934568514f826a2ba444a8ae10f6204fc5688ddd0152029c3f887ef0e321d7455a83830086326440089f913fe32c447c896504aa07fca238ac51c62119c8a7921aa88f04d4574813f010a02242b78571288b19cc427489590be22526eec367027e2b44a228ac10446511c385870309061c6438a8ab515c208941148043100227fc50089651a4a12f425d855708b6512c6ee8118a89729b404c8a2b01ea03c45e84ddd827e3772a24c6b303aa1b32a23c1350f622ba2a22c13515d2088c6ef5443890612842d58ac8a88304d45748ddf8f62377aa1fc7a3286f21041708eaea81327e43568d290d9511ee2d0857308f5337e66f8354a0930c34824532d9e96210296cc4e5089611fa8f0c5d524c1409632086010b4e409440e4fd1a5d24b642724f2988d236b2793c2b1056e10ea775c5130a1a1a3275fc2af06053af632291e09d5f1ab437846998ebe1abc74686cd07721a62756c1e9043d20161bf87fc826b3abc55a8365100a396c56c813519562b8272dc4030d5a08b44e186f0900f28746ca85a8826b201409a84030152029c793871510ca18dc3d487f30b6e2b743ae86af1d7e2102402c1351d5e2ad41b28805143a345c3fe8ae11cb6201c56c4e5b90ca3ca2403c1351d5e2ad41b28805143a345c3fe8ae10f2a3c9a402c085010e022409f8ead15a104d67578ab506ca100c09f8ad1107602a40538087010a02245728fd11cb61d7c56e8eeb0fda1fbc43688050e2a201c3968ad915821ab41168ebd0f421e8c09a8a1d1d5b36847564135880629b405280a3013228ac4918f0b26820d5c37a8317063203bc243813510ee2ac407a88a49d7b1c5475e8ad89cb73f445728403010e20ec042841f1cb62b74357932d1082286c67188a3103e1d0c1dc83c104f20ebc55e532d907604fc05480a70f2a1e5c3f687ef15b21c544364e5b810a021c044813f15a22b947f98eaf156a3f44201883b0152029c77587ed0fde396c4364fd195ca1b0403280671fa21e4a7e9c2ff11413f4604280871076107c7e84e5b8e2a1cb456c8ac10d5a501c72d4f4f86ca080418683d11e9e2f527e8c085010e022409f8ad10eba3fcca128fd3103e28246528da11fa13f4e1dc83c120022af2775c7950f52210456c8a1d0d5a5022757c0a9014e021c04280891dd61e547e98ae10e5e1fc43f688650eba2b947578ab9070e4cb4a15cff3284b15fca1b4eaf88063abc5078bd4a65b029c051827703d209d27e9c13f15a20da43fe89f7194a36847e94eeb9dd63edc5704eeb88063bac420527390ca427e3ba88309dd71cbc20180a70146021c50e8a211b2a26aca158eaf15720e1c13b82750416090c9398ac91dd64cb45624eaf9246427ca128eaea85704fc5688087010a02243208eaca84b029c051835d061a4e0c60b822315620e2c13a4eeb9eea3baa996cd950e5e0294051909f1dba169c2d48ab91562120c0778caf070e441c2ce812ea4e71cbc09f8ad10ade2b1484f8ab90b2632bc43285c915ca2ac43008ee2a13f248c48b80a701460d741869383044609c413a81f107163c4c55850139dba3d6e6ca813c9cbb059421a413f827e39722e1c5c315b93abe7578ac49d770f44a124de79bce0c0a757c56f159138864398e408b87022403385710aea15cc27e8c4d12990d2631e8f2084db210c0ca85a8827f09b4572813f06921764560909f13f2338c6b38cb108c6170a6b3c3d50bcf182c41045c3a13e280c444813f0692170c56485e715d209b45728e2115c227dc67e8ca51eb6043433d8a6d013228ac8098d6710fa2fd445088df1d76070442082d91d5d427e71094149acf0f4c536809913f227dc6718ca519fa207c450876b0ece101456a8add1082359c3d18ad8a02704fc7108ae11eb609b4572810d0cf6026451588d91c8207041b48fc587a61ffc8218a030562222421d44638c12118c2c343498bce2ba47108ae106923f4a710c5e715d2100c7104f5b8bce2ba42038e2115c23d6c6e44e21814a04fc2ed80a304da2b942c185e715d2164405486a30c7a3f141c4813501de210c50e8d951c42427a7e2c087010a02248f58fb107162ad49e88d9a9f6302940518063026e04d405c80ec9c4302942c880a9027e176c71086a29eb7179c574864b1fa5179e43185e69eb3088c792c36906ad3abe1b484389b7f088c9c145e79d5e04fc2f385db15c217645608dbf1e4a2b6438691a315a93c966df8eaf027e179c2ec8ac11fa609b457280a9014e3c943f7875d13d63d6456a86b50ee62b72757c26d15ca02a405285fd1d5e1a9a7acc0a701521fbc3ae848d13d62b543b987250dae2b7455a8f5913823a927acccb119c649942c48825018a0c941dc8fc49e4b04fc2f385d915823f4c24685db15c202a405280a30f2a3d6c7d586ef0c7a27044e38c210d4e32c447189ff0bfa16ac400858901de0d6c062812e9b7f3f4c09f85e70bb62b842ec8ac10152029c3f887950f621eac7ad8ad915ba123437789c1138e308493288e313fe16ac1a38800912b02a405387b11e4904fe5588dbf28562254574813f010e02140448fb09dbf) (ReplayFast.packedGroup 6 0x3dcc562860101522b541ad8add104e0ee419e82190b792b765078d17282a36dc2dec365156902960438085011247ac1ae80a51ee62b1409f8ad10c023872052cf73158a04fc56886011f9616f45708089010e02148f58f73158a04fc5688601122e2ba471985890b0e2ac40628457285e0224043808523d615fc56e80a915aa0294051808502160f4418681310656202c8814ae98112021c04291eb1ee62b1409f8ad10c0238cc48b85bd15c20224043808523d602a456a80a501462ac42e4830d07a20cb4062813101de3f045748e918e423e02743c6011e892b7603180ed014a028c0428adc9cff0d847894add9f622b740974e718e5232626dbc0a915aa1ca405380a31b6d39a63228d649cbf12dc33e8e1e9ca3039471dc385068136de10c8e509adb0f1c40f4cd98782410a64cc5d5112b0e2c409488588064e0a37dc2b3055e09422dece3b0ff916761118cd88b234dfc4e4424da456366a09acce317a902a609a8ae90152217c126447b8d5a501a126cc99015216f4558813515d204fc5688087010a02242ce8ae5110a47ac44a86fb0e5e1cb456c8ab515823ccc4dd8cc708f617541268ac488f704d457480a9112a2b64356859d0df61cb45608ae5193204fc568847b280e2b1223dcc990112021c042888523d6167437d80a90e5e2ad409a8ae9112a2b6479989bd123a080439685910d82019c23d8811018a0d6c6b64d6f87a22a52442c59d15ca326409a8ae9015216f4558813f15a23dd46898ac50bba180456089eb112a2b622cec13515d202a42de8ab11d0e16749fd8d128b3b02a409a8ae909962b2474385bd1562029405180850b3a2214748459d815204d457484cb1d0e1644418813f010a02242ce8eb3101a15c43e59444993302a42c8875d193236dc73f4c99815204d442f8ae895bb1724085427b83d6087a054c13515d209ec42d80a895734e2c1ed40a995c202a41bf8ab51cbe372a054cae11ade2b9440189f91cbe2ae413d8c990ebe2b740548ae1100627e47348ce30fa61f6c3a986c100ca208467883b9157a0a6c10f83429cd332c42de8ab1027e2b4406280e5158a18042c44e5f99c632c469485bd156235bc57280a90e321cc41c28ad915821ab455c882107724bc45628c5b08ce07c42c780c5068935be5728087010a02248f580a919322b841ba83d11cbe080455a873115821b244018a03111227fc4b289f919c61da43b585bd027e2b4404c8a2b104240d444e8bf51222223c4fa80451add397e570880313f234bc67187690ed616f409f8ad1013228ac81c832b0666208443e83130c0222d406b4deb85361d4a054cc99026a2ba405480a70eba1d7ca0287ec99332b8471d87fa84f72b8413d8ae5193237ac55a837f100636dc71dc9f919c637726f5c369100616f455883851b6e27e467185bd156204fc568881f103a0ee430092f1158932665728db7010e0214044933323d531ae2ba856f0215170e65885868b6f0fdc74b427b95c209ec56c813515d231ac38b8ac1014e02a43d887ef0eba1c6455a8e8715ba1abc40289f91a5238c4a238ac484f704d45748e8715ba1abc360827b0152028c3fd89f913fe34a461085c3158220c43ae86cb0d9a115c2db84df09ce120c3988ef08b8704d45748e870ff627e46948add0d5e1b0413d88310eba397a2decc990b7a2b946db85c3183228446eecab9103936de09a8f5d15d116f6360827b1932170c4de8889027e2b4441a83b906ce06fc21a85bd07c23ef22decc99026a2ba409f8ad10b8626f444481bf0d8209ec41a8367077210d41fa88530c7a10ec16b891d010e021404491eb1e7a170c4de891d253e26cc6c885bd15b229b404c8a2b03f60c34200832d01a22b142b78ac925ca16b264cc5c3183227fc09a8ae90ff6217c5704ab9827e36dc5684a4387ee48224fac43508760b5c18145c39ee61b042e1827b027e2b44562813515d2170c2de8ad90d5a27d4570836f1002280469289ff18423a1c56e8ea10152028c55c8ac11486316436585b708ae118427384df0e62120c55a86f5140a07d41248e71037e046a521c13514862ba255ccac5026a2ba42e185bd15b21ab47188a438eba3b224fac13515d23a1c4fa93fb0eba290c7c045c3958a16f456c86ad026a2ba457285c310be3d7437d8a438e5a38ea37dc13515d21b0405480a70fe21eac6f545c3958a04fc5688601013228ac57087fb13f228046588ce31356170c3b587691ace2fd44b98c151485170e09f941315a116f608685c315823dcc2de8ab91bba2b8464c871f156a0e0c3ff89f71b221bec73484a1159203e4a214e698e16021c1c9823d002a07a466846fb8df6510264ccddd1ee6170c560813515d2043436087b11931377609a889515d116f62e18ac11bba04d457485bd0f7639a45708f1d0e362b24380836701f20c341aa8ef9288539a609a8ae90b7a1eec7b985c31582043436087f90e2e326609f80a90146019c3808d3f093a178c23f84e68b7b3dcc56280d10b862b0409a8ae90d822b742de8ae119322ad438f8e688b7b1b0405480a300ce3c7438d8ac90b7a4b642734c9986ee170c5608c9904021abc09a8ae90152029c366875d0f621c5c3f64fa3861a0d52770c0f50231170e09a8ae9112a2b848a7885b15ca0e0440189f91a5232c467185c3156a1c647d18f731dc22b1290dc3d3103d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1072a4bc063010a003c0098011007e1c12a4ac7b11bbe1c0424f80868eab1dd43ab461d953e2a5c3b987548c33018c30e861900e9524e2b985750682082c01d52f182f24bc2a0ec6af2839524603192e31066523e1658342a3ef018c00991f69fbf018c334866b1fbd52366048bf506222b92a45c75f1c255226031821925821b8429293eaa90f317c5f28ea50fea0d52a42c22d17294fbe2018352a4a3018c9f750e78d0a439c92854838c023dda531c7cd14c547e6031801323f146562b7857b01d141060d790408aaf122c2ab84bc884b0d7c11686ad04021b3c4d989bd17ca23ec48e835104a210941954627a32a16aa311c0630c46189c03a54819eea2262a3fcf0d1d5d51f63208f94a8f71d643a882f3053951e60318011001e004c4bd547787ee51d61b48f8ca8e70bc414e547180c6187c31092e320794f2603193c9106151be03187851fd636aaa36c54708a213f2a35c7c710ad1f7e35287df0d4551a63868702a8cf119c25b546582ce2fd2a31c7110e0551860a583b4a8bf0a4c3a9545d8f2e2cc2865d0cb01a9516e02584e091d723ac4725459845a08bc102545788b23dd2a2ac66128a71edc427545184463aba9b8c31526e1513e3ae85550fd1513630086411dda287450d8a211fb2365467189ab0b0e16242d3881d10424bdc2348167092a1dac9284fd19fa209a603182690099512e29f8514a88f03e4576544588160c541ac41038206022aa21c3c31641510640e942f998a366aa15c7eb284b0aec18554158b86269aa09c2790e85501e5eb8cc526ad501611b82729d1f119c74753fb88164efe4988a1b10913d1e7a38f76a777078c14445af8c96210c0ca85aea76b4d5c9d4ccc520c94e2e3cb8e5aa0db1abc836537f89f612a2999c467261b123474752e5862a4ad296cc31516413a2e1ae8e8aa56b4c0c40e52a79686080458452a58356106294ac06f0c7548a65768b2114870d9c52151cb80c6003c94d519da2ae2daa8ccc6ad0d95455e5978b950cea2bf28a7d1011709448e2308f8c921b03441b9890ca23f33a43fb8495092624a47c651038cda1f0442750c586ba0c3407c80d1037e305c74d8114a1572c745af88151605302e6058c16a0df33b45374fcb80c60044009800f13e13f0627184e50a3a11fa7dec2f7010b018c0424fb18ebe1eac5be4a9d863e2a7233cc3670cf137861868de09ac31c3c6b04f978e6e41ba3bfc7630efd18d6031817100e918c631880710c693dd63fa93a89c271ab47094f7380464312601c023180510ae1b2842a9d9b00dc9724a9d90762a7275cc035223d39e61c093ba9c470de47664de186c2388a6b0d18d233934ee52c9122948f0dc45234ae986e64ed2572c3711cf12b863c3929495ab11148554ad18d6a3ae2562c7b5277d2b0605092a4957b00dc9534ab58f761c2a546c441256929b615591ca94570bbc8cc410783d64c3205fc0bf020d277e0318011001e004c4d0413f9bc20222054c37325b50226031800f00260044546408780c634ea042c01122ad019e3008e3480cb2eec7248b8080c7019c56080a915aa1c8c0318ae50112021c042806523d602a456a835d061a04fc57087ff13f232c46978f73158a29b422b85870bfa277c57486de93bf0224043808500ca47ac0548ad503e21b6c4ef413f80c63e5c57240a7918e260a031c089010e021403291eb01522b5409f8ad100c60f443ae80a70dbe2b140f886011ac23c724a6c4570dc9029e0338ac10152355c56a40a38c7e169a032cfb115c201944a6806506b6019c56080a915aa029c05182190e5609da4a6c36d15690266205909280cb01944a68ac480cb3ef40548ad500ca026437040659f622b843ff89f717ca27e46588f7515ca3ef40548ad5010e0214032808908ae162c0628ff3284a084c36f834314560f8455e82a107ee48a40f74fbd81522b54033872315813dd67d88ae101522b540338ac10ffe27e4658872300c61d740338ac101522b5436e8f7508ea2b127d8c0a915aa019c56087271f2e2b94031875d01321b7a7cbc0a91f2e2b524a6c0a915aa019c560847515d225343714f7581522b5409f8ad100c618043ae93ff0b0d3d7600a821319a13cf61e88f1d86ba3cf276ac23d0e0d277e76a832a8b7b16f441b406793be12c40338f731e3939de0dc8e769e3b113c23c4f1786560ccc18980d69de3092c1ab4eb383e24bfa74bc7671c3b1d945fb4ddd8b9230361c4881295b3340c2f04ac983d21c1a558ca07075d277e4ef8a6d81522b5457486dc93bf277c57080a90e422b524efc0a915aa1c344ef494d81522b5410985750ae62532515c0a915aa1d743bd8ab093bf30345648ad9091a02a456a872515d22ad41b68ddd0dc607c4401822d14da28ac4ff89f711f230845f28d910dea1bdc3fa86b50d7246c48c387a725ea277a6eec13f15a219046dbc80319df3cbc4fb4ae981522b543ae878515612b760218cef1e252ac60318ae48b7b0ee497f40a5a6723732031c5bd1bba283c68b8f17014a3dcc09f8ad1158a18042de8ddd141e3f6450989ab142a222403180a915aa02661098087010a0224a1540639b6e2ad4562813f15a229b404c8a2b00c60ee456e834107122ac40df8a0d0b12161c3468687086a0bfc18080cf0a122fd49524add983a2b12031c063067a0d0c1c480bd01d116f609f8ad1014a) (ReplayFast.packedGroup 6 0x1cc1f844c5898a112c23e558187a22cb2963cba7166e2c7c5d79073258d55be1e890428dfb15c437e4bf9a1ea497a37ec6fd003255bc5fc86d92afe00440a781af0bf63dfc27b872308f155fe17a9577852a07baaa6c415082e00425fcd56f0dfa006422b83ef08fa1314aa687170e5a06bc0088415052a021c39883f527e62fe4abb555597765554aba554da7e60fd4a9185fb029e0eac008808705f210540f7907d03e21cb4aa6557d962a2e7c5d08a2f1e1a3f1aabac805163d55be37e956f0e4655d2abdc2f905e21d4aabccb1f17722cdc1bc8b1f175e482c5dc55758dfa55bc269801908fe0fbcab880712aea106aaa6d5372af2508caa655799ac62ee2abbd5370c7a553436789b3183232944ff8843163e20145dc554daa9a2e9aabac01502a617ec00882eb05f2212c3f75573862a3302ab7c01908fa11e436c85172ade55c60d781a70bf555be008808705e207baab6c17102a555ae03782a0918b2e0c5d788c516c135de1878d768dfb1bf4ab4c09501261062ab3c6b50de155965b686b516d55216a428b12aa5354a45b455638cd217eaab0c9b71e16557caadd5372ab5557e5d08b79173e2d5caaec48d15a1556e3678f97166255661008b188dfb15c437e4d6397622e8c5d58bb7145e358c7cb55578ff655566179070aa9b54dcaa695532846478e8f18bb0aaa72e843cb8b9eaa3b218c35046fd812a024ca8e86fd083d55465dc8bbb16e654cc5ce554f8ff62eaa37ec7230cd21edc2bb86fcaa3b00641f7951d2a5d551eaa38b36aa9b210450e89b71a2e1b3c3fd8ba2aa8355045d6551d8cd21edca8e554ba8462e9aaa4cbab162e55145cf554797722c7c5d395458402508aaa1c30b10da1fbaaa0cb9517562dac2118b7aa9830e1ca60553f870e0cf2a9ecba5175a2c7459a8425861a1092a9dcbbb170219045cd552baa562de2a9ccb950c822deaa9bce6d17421ad45cf5535973a02dc5b955338c0236b2a98cb7f0c822e62a97c0952a5b024c20f552b8c822e4aa94c6011725549e19e8343070a03a2a92c6af2845548e2fd83a7106d54861ba951f861a482a37ec6d9003211e428b851d0bf6154c1d584ad0dfa07baa8ec57108fe11f428e84c50aa51346268951b8a3a11e2a8cc14b02fa0ed2a8bce6b01a9545660f8350aa2701d427b9078aa231d4c3bb903f28c34944a30550f835606941db550d85ea107aa85c6af1981542624684b712ce235aa83c20106e20952a7cd4f91d5d54163918d56881310245e7550384561e6c37854df8022537aa80c3e70f1a20caa7fc3e1169953f64c38edca9f71fbc3f482e705761c94185540584165012a7ccc9d1001378e2b58de2a9ef1c94a4454f5863a32faa79c20d188d53c63898702a9df216ca6454ed88ce3f6a93fd27f073953ae3dc8e44a9d324444fa54e783f62fca9ecc7b127b153960688a94a9c30f4421a54dda9ba5382a71c2eb0fdd4a4641894bd252153860d7855105f2537e007801313cd53762a881af05f200428dac1bb2369536e3f887e9058e0c2aa6cc8e71131535e27d947aa827504c1d754d58026003c008801a9b6312ec6d884be87070e0c0218c7ea9a7150425454d184260d0234fc051026604bc34f85dea7372ebc58f8b3719662e9a935c3070fd943c63cf939a9db34d949354d3d8f2e43c2417ced90ff510a64178428885b0f846b58429867e038469344238c821804214882108461ffc4fb8a01194a26ac213c4271a91108e3208423085a34f46a444298c0219045078a091426345c65289ab0ffe35242148686a99f1f943ed82ce91d70f440058433065639cc123823311d6081a379c4030dd61adc379521f87a224f45078a1d11ba10d45ea8e1705624ec40b2921ea99b248c46a86b71f1928663ad8a191455532e2be857f134140ee1f1903aa84f1894a1354c99c0652f4a6254c78ba21cb47c054c5906620c431692e28de70f441ae830d1082287450d8a23122e248c671888906a20d4c70b8bd51ce60cb400681690a261bcaa61c20d0dc13e963cb8fa510fd5306105833ca97f20d441894bd8f164b8a870c70321c21c1aa5dc2130dc552e65eb8b82a96f0fdc1cd54b5852e0042973c62525cd52ce35a8ec2a9631c2c38187110951420635a8bc88b2f165c1f383e92101165e1a194a90b2e33ac41b54af8ade15c45ba54ad8fc61a92a55c63d0a9a20fc385879716f552a60738342a94f0c3493254a591be0702a51c711027d52861f283e300e9420603a8ceb2101527e1f18f38a93b216c9e74f35867a3cd41a14f1190d23c424e5c6af1d1a1d7c4e54e079082341c7035429856e50a26ecc3651bb1526e1ad834121314f763a8875905e61eb48fc406380c64f729f1c06327c54fae03193eaa7e3018c9f84f1180c63c429e7c063279d4fb603193ec8013018c00452e380c64b8a94dc063253533ae0318cea8efb018c3be503d80c640f26d5c0631b5546be03191aea0f7018c83d508b80c6422a83cc06320f100460318010801f018c007401380c6004a79cc0631e7135a60318d689fd3018c7f4503f80c640fa701c0631c0537de0318df69a4f018c6934bff80c62ffa61fc063187d31460318c50809b018c026404f80c6013a621c063188501d6031807497f7018c5fd4bd980c62f625fec06317f94c261da83af034e4c22a4cc20318b20adc195441d8e2e)) (q (ReplayFast.packedGroup 6 0x15c42bb857f1bde11fc23e958707de01c4039850109aa1c5c3989537251e20c441b8869077247cc2fd863d242659046cd8a1d1a2e553c3fd822d1635484e5738aab174e2d345dc8b9d175e2c7c5b98b832aea552c6d689f913ee24c43018d91063a58647b951f38272054c048808b054247cc120964103de07c4ac2921316355616a9b9585284658dab20d64117622e645d58b7f0c823e92b20c7fb13fe27dc6108ca52c7e21fc58b8b452a7244bab1fcb7d172e56346a4528f80e601c4b1f863d251d58fe2fd8153012602440ce87c90d46550ab0cc4930b4d47ce5a68bb92aea0c541fb91f2a51f58fc9478ba317622c6c5db8bab2c323e5a947d28f2c7f54dc5d38b4d177641ccab95555aaaa2ee2947c7fb13f227dc6948ca52c76210c836c40b20d929f609b8a7d251e04caac4cba7176a2eecac48bcb1eed58f626a84d30d4158ee5a58bad22422eca836cb4320da2d1ab1ccb43168e4a9c35786ceac6f0ff45a1563587fa2d2aac6c3fd168d2a4621084570ae215dc0168def08fe11f433586571d9201c426a84d70e2e1cc40e68be72b1a0d6c548563384022cd2b18c61b1bdd57a6334866b2bd158be32b88630d4258ae3088dee97cf2d2c5db8b1d06da0fdc5f3558dac565634b16cba316d254a46d6562b9762313c5b68067172d56363af8f97183227fcac687fb169158a61009524ac4f57b44108f77189d589632a8552ac470bc417582ceac4310543348012ac3f0d8c596561d9c2e2cb2b0dc2930eb15616a9b95852a9558666c68fc6ac2f105420b80130cd21edc2a9561596fa19045cb5179a2f22de2b09cba92a3e2c62abccb37061a55e2b08d5c50ff627fc4fb8965194a33ec913960f945e54e2825c6690f82412ab06cbff07c646bab05c2930bda1d62b04d3f32b71581e6d689f2ac0b373459e56038bd221343a8560196923d9459955ff86da482aafec61700e910862be8420abef2db4afb8b72abf72dbc5a48bb117562ccc2c386b5061e49f2afccdad16e157de5178b6aabeb05fc0c08342884315c421055f3967a03e457755d385f2213a210d5d3084257c63918df4abdf36b459d4ccd999a161a5f3cb4b175a2edc5f38b1cabdb33c45a152439246345c3fe8b491636490c5d554e385f2538aae9c5712ba557ae098838cabd33f2c7ef80130022003c4f089930ebe375483355e58ff627e4671882117364c4c58155d3aba61082af0cb691b5a2e8aaeec9bb1832331c4ff87fb0b0e2dbaae9c57d1bdd56a618a8ec28dfb2dc46d68bb6884315c4af086fd07ea5794ad4857f08421c9c23795d2884356a40d784212bc255ecaf286fd07ea572c3a8855100261c84aee55a988425784ad495df2bcf1c8cae555e58842579442685f30ea15796ad4841708425784abd86d90dfa0fd422b857d0afe577c4f9808f007a00fc27b95cb156a48ec39589df23ee26341b4920b1b9e0c3406291eb2bc749441a155e18ae256a421086fd07ea0fbcab8857f2bbe57843a8884d0aa2004c31e847d0e5a5762af0c2f9178e0232aefc5fb07561d62aeec00f2ba5575e2bf808aab6b572c23c807328f5548e17c875088431bf4ada95a92b161084418883707c60f9403a85172a46212c20f44218ae21082ae9c9e70c7a575a210c4210e42574aaedcf0d145d574e37e84212b52562cae955d993da37244f355d79086371c4f655d38d821b64ae995b5083d57564f3801b13c2275469e89a0aba756d422b84152ba619a432b8fdf0026003ca99cfcb256654cc4f955d3882a56d41fa84570afe5694acb85fb00263f2c8fb83a706d227cc4f087fb13f227dc5018dcf1a5e2f9444480c5068647ac18683d127064994475c00d11d557465dc959f0ff932065dc8b61163e2cdc5d78b83160a123471680431901489e5ad8b1917522df49138afeab9f28bc5a2830f078e1cec6b655cd97662eb47e38b1ca1ab43543fd5221968a488458455cb8a2e113423c537ba6f62c3aae4cb4916660c3c1ce55c7a14a2c0a913c48d244d57165dc8bb116ba2dfc5d595c3945e12347868ad0ab8335e451855bf967a2ce45a28b092b7b10ac57755bb967a3b7457755b98afa15fcadbc9f113e627bca9989ecab6b024c7bf9570a3e747cc4fc4efd861e3bf2ad9cb4917622eac599830f2b631ad48578a2eab5f2d345da8baf166e42045dc55ad86ea52caad5c3c31699187601b861d15a22a6aad4c6fd0afa15fcac5808b083110862b88420ab4f1e5c42455a59efe113404752a7a54e2c82ad1c9b71e161b2caaf545da8ba2cbaad0cbb3166a2e045d68b030f2e41247878848ab3f0d8c59b559d8ebe410a5fccbf920c9566e22584a8ab232ecc3cb8baca0d30e1419f442188420fbc83495231062212cac89571083d56665d38bb50d5e551a834c6fd2b2241a2acac30b0fdd563e6178f96a0d30fbcab884572b2e004c0078fcb08fa27844c9875f20d230644ff87fb0e5a47da548cf99154910861f795710dfa5644aca842107de55c4acb8a912b1e17eaacac3ef2ae2131421083ef2b2e115c5489594ab2f15f42bf808eab2b558c2fd8013001e021c7e5884d0cae27cc95989e113261c2c3008e091f2d2a46009800f152211faac9c48d19d1564637e958aab1f212c418556d817655b2ac6ca1126ad562e2be857f011956268388bbaab0f134c28e8480ab0b508cabe558380e2) (ReplayFast.packedGroup 6 0x5b54b67863d0caa1964aea8011052a17d41db56cf8aee1a8c0d996db018a5b3cab696d92dbb1fec6e789ff16d62c346108fc6adb70d041a1835b077255b4b6b96d988065712b6bc40326955b562bf9513155a594c9f987950f5a1a84b4291f923ee279c31e96d386fe34aaadcc72308f21474a8e9675029a15fc21084572a6756e401686690bea30f4a99551d8cae5472b68c7ab2a255b3e5d88dcf16d9569628b83ef24a21b641d783b12bc6054431a8293051e5692b66cb43161210945a256cb943a3c2c9104e89812a3a22b28d5532ca15b2650e8d9aad8f248c74556c5a7a2368ab61c9c5160d5b062bf8a90ad7f2e7c58b8a6f165d05362b8814cad732f944e2414d829a5ae4b5ec72d08f95aee7ed9600ad731c840a65655a51e2daa9acd66117014a3eb2a8bac95230d0c19e838901d118464309358829b2a440a686110c3637d439587110bfa1b6422b928f16922eac58d8b6f138a170c490528f97fe186c2fe95ef0ff65ae484c91f31b5a2dac9478b0cad730f9c1a180c513f227dc6588be50b1e2dacb5bc9c516195ad65cc8b5d17722dfcb448d492d6731cc70f56b199e25abe50796ad924627129d4d3a919e15aae4fc8ce32c0137fe6ff8cf099c35084af74ca196aa2ddc5ca8b9716262cac35a8ca08c23053454886110ae233824e2c22d13895a965d68b812d0f2d7c6c28bb2ac032084afcc3c107a22c82670c5230bfa1b6422b863b19c22edc5b785871fb2283cafa960099c317f4af787fb2bf227e46588ce31eca57d4b3b4611829a2a4430895f08e9f1fec6d689f919c22dc20a6ca910e1a1d3cb528a910e460534b4356a98aee2dfab43cbb90aee5a1a0a6c74f2d4a2a440a688372d525aac23b92e30e4a5a3ab55c72308ae5aacb4fc5770ff627dc6528d912c7e5a7cb568b39168a2cf43208e1ead5b0ff4b079064ad572ebc5b08b9d1cbf15dc5b987fb13ee36444ff8965170636b42468e5ead533a8c0a656a78f2a2f5ab52ca91029a20c43918aad0ae2572ab51c40320b105362b8814cac775734786963aad1f0f0cb47909aad434484a5c55cf8816573aac2d585297159be07c90e4ab0b1fec4fb8ca5224155b65dc8bb5175e2c7c5b08b830d6a054e1b6848d02a505362bb814c9e5b1e5c79654b9968e591458c4153acde20020a6ca910e46572c3a7870d0e4a0534ac286d908ae0a841a481532d321fec31e89f913fe27dc2fd8cb118423294ab696972442526ca5c4153ab0a2a4438687250e9e1c8c150815306932d245d88b1b17560c547e386b5236d054e3a7958515221c8c386872505420534ae583490bf615fc0a942a1969a2ed45d78b1f062a08b435a82a111a55a7e5ca912116815a760ca8bce99430de42468ca0993b1e5c64e8d82ad370ff459c5699ad32553c3fd8bb116ba34f45bf569993f227dc6588ca5107e5a5c3cb8bad16d602dc5ca569797662e5c05b8b6cad2b210cac687972d155a4e0628342ad23338c5ea8b20829b56143a78a910db21c8c38687250ae20532a5cd4b92a72593aa5cc87f0f2e5214695864129715a3e64e9220918b2ee45da8baf0ff61ad44ff82a1984223120a6c0931efe15dc048845708f201cc150824103de022c0a685fb0c7a1964aa896870ff627fc4fb8c21194a4194910568d96962d043008b3aad170ff45a241a5835a0692b44d53117715a1e5a4840b2b8906960d285faab0b15c4ac25649a9f61d4ab02cbd72c0a2d02adac7d30faa1a9aac2ca910e4a1c34391874f0db2115cae584792b6a1d443ac8aad0a3a1e543d694b52d0a15dcaa8964907865a04ac256858cb217ec0ce86a6ac8b0c541b69644ad0752d40f756819682190459e567fa8f24194a6f567d87420e6c0c8813a8e9f3b243a7567b96f63b7457e5087a10e2df2b3ccb41172a2cac8408b9698772d9c5958e4f15f11d3eb3a8c3a85130e841ce82dd0511051e3a782910bf6051c03a5677964a02dc59556758cd610840164c3b8ae230ea8e7c87d239d59ce6448a38ace352345e7566f93fe59b66108ea4acd70e3c0975089925a0c548445669891a3a9261dc4211876134e32b802c82a7054c038816f08f2135426986a298772a4421084570afe30ec03695330f86590cac55533a3ee0044a994c3b8aee15fc01684570e461c34392847900e201442ef863d039a042c5f38c3b16922ec45ae8bab16fe123435a831519d130ee3fd89f71b22599c6e78dad018a598430081311875599e5b58b631c3e2d3ab32c0d11b9d598e8608aceacc32ddc3008b62acbf5364102565d9b9e05a46d6565b862a24c2b2ccedd1609511ea238b26817302e401d5657872629e2b2ac6011729594e3a882f30eb159465eb8b42ac9f41945a2564d96e22cd47278b02ac9708240f756318f860a343a94c2f8f8e08e43854a91952230bcb18963d8ae2427c1f78aac985f2a4422b85711bde11fc23e83ef00e61c5c39887510eb22ab4a3d87ab0f5a07aca5a8c2f0cb258f2617c795185e5544b24d58306860cf4062835b2c922d246e78b3aac932f5c205924314394336866839aac8f0f1c1d056458816482ab21d4b50ea559061488758a5b3051c0a692d900e9586611694f8ab0b0f0c5a48b4d213234aa617c3c316922d0c9538b4521321ff46178c94a5b34594045528f87ee482a909cb81175a387c5af51f3861a4b62548c4571522))) (q (q (ReplayFast.packedGroup 6 0x1a8a9bac513103d4be61fb8b42a5372e64913c601275141feb4a883e9fdb2c941008b0c994332845ad4d2d87a23c2266fc7fb2b1e2f7e5ad8bdf19432ea470f8b7c987b38fc58a4c3b90be27a251dcb7d1bc22bfa30ec85f147517d6780909a8a5f053c1db44d7aa4a419c3af8d3c89a72ec45d08b3109a62c6226ac35f008603e466f44c58a9a15443854323847600420a6c3230ae25af40a64421974e2c7c2128b3686471c840a641a5975e2c7c5b08b8308562c120a6c57f0aee15c40a6861d0842115c0d2847f08fa561c1f784c500e201cc26a84d70a5e0c8c418883707723b24b1e87311e221f4ca9b82212a8e30ec61e87fb0bea053c2fd863d1e0117d62b88577187a15fc07681cd0be930f6a9b954716362e8c5998bab17625a2410083710f2e4f1c7f645f5aa6e15dcaa387fb13ee32942fa8b2b164e51746e645f58ae215dc3fd89ff184227e465889f72a6e552461e85530bea0edc0f6907f01de04c43a796e125fe393c1008aea987b55dc111874f25fe21fcaac4c3b93da26c44c9898d2c522782191c571034a11f426a83ef2b0e15fc0a6861d0842115c61d832327e61d4455689ed136256dc4f387950d420d8c6964323884205340d2852f0ae211fc039861d08fa1cc411084d500e213141f7958708ae54dc61e8ca12a6e58b4aee8d3d2ab626cc4dd8cbf198e5a5cb3b83231d6d34f6b198b1c987b15c423e87310afe115c4f689b1132655144c64c3b8ae211f426a847f00e601c4ac3857f08ae58bc01696d12b6e17d461e95e88db30c34498452f8ae2069438b847c89a7080497f41a58e1a06921a7c83d243d06962b881a509aa572c2bb857f0c3a115c1a789ed1362275449b894b2996006c1b1848d100227e44ff89f7061a25946108d9124ca12dc70f8f8913c214bc3a8879526e90d3e0a6861d0db2069426a857109a2572c2bb85df1e2212b423c807300e210849f987250aee15c42ef84d32daa0fcc80c95772c4a1e54ab68fb72db1069638686d90afe15dc2b8861d08ae1c8c23c95cb00e203b40d28c3b1a7a27b401c89f31362275401d89f12996006c246836310020c344fc89ff13ee32c49328c211b22393c4f08f89135a1d44098879503661bdc1e8834f269534f60a685712b9611e428e807300e215dc256861d084232861f996d5076240642fa95770d421f4cb124c8191461d0a61dc1a50afe15c422b95b70aee15c430e81a50e46572c0a6845727e61c9461d95512a825a64b4487fb13f227dc6588ca52d2e1e5c6508dcd16c64d646d64c3b834a15c4adc41a5829a3c442b8861d0afe1c8c23c807101da115c0d289ed007227cc4d8803b0116373c06881cd026226b20d2c5770ae2053441b88310c3a15fc391847900e203b428e95cb0db2108422b93f31d921c943e98051187618f42fa92f9076e0a540f68c81026203bc0d2929b20fe27dc84d954f16ba2dfc5dc8d3d176141fe31e8ca51b2216a45be94ab1705320664084032c2130ee02885770ae20ee42bf80ed095a17ec2a9814f2aee0734111810b02622a942bb857119025b6484d96d713f227fc6588965184230ec913887f037e2bf2806c29b076d37be928900d2bc518762b8861c8e9f100cabe4691841638ea30ec61d2be237ba30ed53309aa11f4386953309aa11f42bb861d0e42177a30ed53309aa11f436c857f0c3a202c2ed8cd08c3b10840a695a50aee15fca9984d508fa11e403886d90a0201cc36084d108ae1c94aea84d30c3a27b44ea89a1003627843a789e68c3b15dc2f28c9d1ad62314b6a86910c3932761a18129067923165db8bbb175a2e045d98b5f0e9f1fec35a8c9c8d231954348907e8c3b0ee42bb96d50bf60ea40f7861d012a090230ec1ef044623140088fbd05a25b643fd874f13f227fc4fb8ce312ca30846528be51b22207c8ed861d2c125b7443f8767004205a45ac8b7b17ea4f5c9fe560996b62ea458c8b7d06fe4d0424687f51d495756b6a857f27e65b443ac89ed13e6023cb04863d1b9e17ec06283a9068554ceaea847d0e5a54cab69c60116d954ceaea847d0e2e54cab3ac1f10da554ceaea814d08fa1084ad296d30e6254cc2bb96749d6f3adc7cb56759ad6115c2bf847f0a0256dc6b593f308ae5b7cb16507f802255dc83f82e90fdd54ce210814d08ae35ac2bf96d32cea54caaeed62d0d9e508caee8b6f176e18045cc562dac5a2e92b69d5d508fe14040a68d6b2b0e11f421095a50afe115c2bb96d50e625474b6d96d32dbf5554a9b96df2dc25b8c3fd89f913fe27dca11965d1a5230846528d9119fa57340118f970d9649a456d8ba90ed631c4b72d43f17ed5b8e5bd8b0f27162df2b70cb6b161a4e2c5b656df8806358ab69d53714aa2b4c5d18b9f162a2e9c4c98b7917425b4caa981d30ff60dfc4ff8d2b1d86308432580b12a063b3456856db8e6e4fcc9ee89ed13e626844c9802f126e252c4f8801b0d5a36b43fd94230c1627e44ff89f7140207fc44c8061126230846c8896f24023dd2b6ac14f0cb217eab69cba31b9e2da2aeac7212ba95b3eac5829eabab1b648a595d4aaef55dc00856098ea2594c3ca91f923ee5b4ca6f55d5829a1084ad28d6b08ae1c8cadc95d52c1215dcaa896992d1254e43fd89f913ee32c46528e652d2d57560a684212b4a35ac2bf86d90e4611e403895b90a3a01cc39284570aee) (ReplayFast.packedGroup 6 0x1c8c39285af140e2ac410e80152a3e548443196ed029654641db83f5082e5bc42b8838f0aee042c34f8aa515ba0e0c3fd962913f227fc6588c21233a1ad49329617861a2c8cb348b06aa43087400a8a072a4210541d386190616558c3db853f0fdd5486b6f83b6aa3f0534b7583b50fc6052c03a85f90a512ac63928a070b5e0b24108941f2b2e0ebc30cc3f5082a105c4ef91f723f254848f545bd8cd2514a01dc7230e4a16bc0a686e30b7a1f4c558821b04261864b86833b066a5b3ca8f8415082e15f42bb857f2996565c4ea803b131a006c34f842b2709547e1db85eb10ad3f865af848d17010e0e1c18ba899eb27fc61089f919c620845d68b1d0d6a3a92558c8630e4a281c558861920ae17bc1da4ab190c615c494a45bd829a1b8c39285af0b7a2ac410d82132e1a494428f8fe119ea105420b830b2dfa1edc3f74cf5ae1e16ba558c7250b5e281c558821d0c3257f4b7a4ab18e4a281c2d782c30592547c67a8ab1283e105420b91f68b7b053437187250b5e16f410d82132e1a494428f85191fc21fec4ff8c212e1e105420b830b0fde1e5462187b72c2e277c00789e12d2a2632b87c3b70bd600b2b86c5ef1e0516f639285af140e16f4a8f821d0c325bd682b96eb876a0ebc0a584152a9a01d418587b70abe1fbaa8fc725140e0b241089295283e2ac41fa85732dd516f63928a072bfa0b0c164941f21320ebc1fa8415082e33d48fc89df2a3e47aa2d7c14d0b5e16f4371970b0fca583639287d3140e1d4a3f2d60d106116f62d7814d0dc607c4b8587e5166e2ee4b7a821117fe16f2b7ac5af0e4a0534371970b140e0874164941f0afa279a3f2c5af029a1b8cb8587250fca2eac5d88b1b16660dc41168fc7061a308c9a047e58e4a05342d786e32e16281c78896f5042207a45ff8831106e1f8c3e987e507ca01d429484f12e1a0fd42bb909b13ee58566528cfb2a7228bcb0a570d876e0bec0a78010adeb1c942d7814d0dc65c2c503821d0592507cb7a570b9ad6086c5ff56f5829a16bc3718f110e461c9410e82c9106e17f430d909b13f227fc4fb8a011962308465289ab0afa27844ea89a1129624dc4c689ef136227cc568887f145e101c68296f4ae1315fc4f35707aaf606bcb7e57038afe27b2aecc3f52bb134466888840adbf052cb76566babfa1362a87c14d0dc5136635384d90d4942768ce8bac9d2f0fd484e88408b5f05343928e970b5e543a677ccef0ff5543eb7f934529be59acb7f934529be053cb6f900d2a1d5b7e1fa9578aa1f1b8c50396df043916be74b93452dfe1c8c392814d0b5e5bf4a87966b8dc6084c477550fadfe4d14b7e86e3029e07c450387592e0613dc10e8075201a54642b8950f034259ac56e570385920ed2b7ec00f23ed16be74b87230e4a0534b7e86e30436084c2bb85af11df15f4aeb45afa68a5bfc4ef8013001e53544a5898d13aa00bc24687fb13f227fc4fb8cb112ca32946c88a370ae2387c2d7970313e619043ca87a31db24acc3a89513115657f42fc83df12ee23bc25e8043270a07240708182adfb5bf474b4ca987ea1e5465457058f2a4592b81c9ff18423c529a2c7af268957f630995fcadfb1c940a696fcae030c349a056fd8ff627dc65296fcadff13e43d68750adfb1b8c5038fcd0ea55bee3b3921aa48f0f5c92356f98ece2fb2b7bc7a311413a5e2b88e96adeb46ec2438eb8a52b01cc94a56c5803619044f74fe19fc253eab14d3592c5159b6b7b8bab16362edc5d88b330f2e5b12ab6ce39166d553e84c909b13ee345c65296f49e070ec41da82f1053d2b765d58b6f16362d745998b0106be0c341168adc87072c6411683829d2f15fc39187250aee3a5cab6814d1e061b8c2be821313d93c0e392872308063834b368bad162e2d645d48b6b16f6553c1bf8d6713f227dc5018f031962329467e88890c96118c420879f1a760f4ca149042acdb5b9c5ad8b7d163212341bf8801241627fc3fa966cadcf371c5174e97aada5bdc5308aa315be2eac5b78b5d176e2ec459995c516fe101c20296e7091a283c8d68d671d2e2f52b7bd09b13ee329484c8d1708065bd6420945d2de628bc56b8a9b14b2487c5d656f395b62a7c52e921f17655bc65d68b1d176e548459a56ef97562c6c5d88b3327a228bab76c2c907e55bae4d889a113da54844c656e984361b8ab73cd172dce426c5d5848d16b95b9e7858d1721365b745dc56df85920ecab6ecbab15a22ec2b6dcdad16d550465d58b1b084a2e8a0a6c14d0a4615c4a08857d08fd5b661e88b32adaf18fc61456d3857e20cab5ec40b25955ae65a38b4d1cca2d12b35c0512cd55a665878b7b16fa5a561169566ad0b208437e567799c21bf2b1ed2511521581e8fb80112c0d50462b8814d0a461c8ca085633845a2c32b17ce17166158a65bf8f7b164d58965d88dad16d95846ab386f7091a2d6ab04c5632c4957c658b8baf08064df2af4c3c1169954ce42f9532abbb2ce458589c516b157569d48b40ab732e8c9c58b1aab6f2d34ad2c7fb2b475ae44fb4c3787c630daac7ce0d2c01054e0a9801a829b15f40a6558790d65a12abec0e914f15566a9b95a2aa93195432c8012aa8b5b4c5cb5541aa82419c5985541a0ce451c58c55338cd219ac42887b9002552b63348c3b002552ae5ab8b792b262e7a1c1cb5b16320e0c57f53fda95a)) (q (ReplayFast.packedGroup 6 0x5712113c005044e125c37a55d988d21da436555c5845a3764895c6f506ae16940cb912aa25b2db452e8adb107a1bbc95484690c125892754c413026a4bf458b8ea9080644b2754cb9f2a6e1fec4fc95c5175a576475452918c2a21a49484ea9aa6e2e7c3fd89f913ee32945f28a031112100c5b58dd91d515766a6488690ade54e2754c8410f3e341c1bf8cb11a523a8451f95d90eba1d8c75493631a7557667508d0714b22a6c56b90670d9a11847b9887702ae22946938ea8ab8b1d7c52c8ad71a52338c451941d1f2e3ddc74682b303ea143c0b5889d00c224144b795a5188a1d1c3cf83c1050d569629a9380a1b320fc50d88a319c628744db8f47283a3e5c7468c450a1e0acc0b5853321b24e02869c9f913fe27dc6948ce318423294a0e8f971eee3a34568943f145e0acc287816b255138a6304846c882704d4a9b84131032434c56d8a9f14ba2e845d48b31163215c40138b6c93a70de43b789d313ae22740698acd1c520cba013c20106f21ff44fc8d290d9e1184711851113fe308447c914d140622244fb8ca51a5e009c3d095c5080e5692ae2c3791142274c3b7805b29320c4c8f855a5a8521dbc4e989d7114222740358eb9879e10d2013c20106f21ff44fc8d290d9e11841bc87fd13fe308437786f113ee32944fc8d2b108214e40cc80271d71434e09a84132a6e1cd4ad28b17165e2e7c711875d0ec61d842b88b6b165e2c5c1bc87fd13f234bc5cf82012d7e2d143fe89f7194a27e46978d2914b22a6c56b95c50f3a5764421840721a6583606983cf066557663ce87fd140622244fb8ca513f232c46948a5915362b5c41e8ea926c6434a754c06b0c8e10d45ca83b90c2a3aa2ae2c7fd13ee32944fc8d2f196234ac4208199080a57147889538833b0674ae7c16f0395571631e85a32b8a19145ca861510d215ac2df86a0ab8b296454d8ad710f634ec8d3831122b156de77a87fcab4b426c4dfc9f7194a3992209c13508262eb45d28b1d2b222cd41bc9618882704d44df841292ab01849b9895508d555e63fe89f7194a27fc6108d2b0dde210455e843f12a211aa895d1a710f5104e58c8b3106f21ff44ff8c2113f234a45d095371c461dac5d48a5d153e2b6c269961307b238fc2098e978f4244aa4dfd09b137e27e46948e97162e2cbc5cf94138402507274bd09b13fe30844fc88a319c654dc3cb8e97187a3a343af83b9282516be5978e55173d0d265a28797168d04d61a48bb9026a1e142d795a4a05755e481555a5975e1c94adb8b1ea057086c5ff902aab0b3b34377557985921dec10992e309ee51eaaa7cbd7167554861b48c9117ae5ae2897c0930cb23f5a462c9d1143d0d2609a86d50f0a16bc46283490dc6086c1098bff28f640ac27b92e2869344bc09a87850b5e1c941a45221ad5a2872897c1350f0a16bca5c87252442561458b912f299715dca9c5221a4423c34b5c48c5826a52e43c285af0e4a1b5446287850dc6583441891af05922ffa462d68f118952e63c286151d45490e35b86ee9f1f27e46718d17078e35b466bc75d1f752a162468f8f1f1104d609a86d529721dcc5428cd70dc6086c109947b09f65c2266bcbbb169a1c943b986d5166e0c3c1e386e317722c7c59b837903e2335a542d4b90ee604d436a8a850dc6086c109947b09f65c0c36a8a8529721dcc371821b026a084c392947b09f6490ca6596450afe2632921c57f12f52a1609a94b90ee61c945428bb716662d2418783c708163eec58d835f24853eee4978a1d0736210413c8fba950b04d4a5c87730e4a1b545425519878e0c3c1cd52038d724bd260dc22b24052a1684d89f7194a2a1460d8b44950b2a145eb4c1ba3e6426484d89f91a5e59cc4fb8be513fe308453f8abb16122c84116920b06aa104460d8a858f2a2a1260dcd2b0de2490437b8abd0d6e30240568c1b065d52e609a8725297254645a6551f83762fdaa8ccbaf163e56945dc54b9826a1c94b1d81350e4a52e21cbc3c907960e5c28390d0a9730d243fd89f913fe27dc68b8ce318423294910951929722ea418a840b07821cec40f54b99f8e52e236ac6d50299546658b912116314a768788e40937f426c4fc89ff13ee345c6718c21194a48844df909d96622cbc7e38b06937f5a84ae78ba8918b47cc5d58bb116362ccc5a4835f1f8e08b420589be8e9b15fc2be83b507620a6caec46d78bf61d341da41358b5e1b5c3b987250e461e1c6b488c5026a578c9f885f581c20e4a09ac63d0eba42747bd90990ffa17d44fc8bbb026a2cda7bdc403177123160a587dd0fb61d742b88f7b24a2578cafa83b102ee0fd435385772b8a23143fd8e0d13ee207465296152bee46763008b9ca13b55e4b78954f2ddd3dee3ae966d17722eecacf956f166d33d634f8b5e8c33105c20a800f0c312b7684c88011ef627fc5978b07164e3084b0b920a95632a943fd8bdf13f232c484e89f71b2227e46718ab119ea169c9ac4ab19fc258a4410848d0d3f2d3c3008b54870726c44f089a113da0d8c0a9c30d296500ee39187250b5e05343718383042600ec20a84170afe565c0a9403b829a1b8c1c18213043600ec34f92510b5e2ac4b6783b6956305440a783a92b2e1c8c392823f02a61ee404682fb09e61f9c94e41538026277c8fb91f913c2275435a857702a51a7eb6783ae8707053437181f10076) (q (ReplayFast.packedGroup 6 0x27fc610957913f234a46ac89f7194a18f44208e97164a4b8c41b85fd069e2bcc2e3963a869f28044d589f91a5206fc775868d0a124662128c64713fe308411586ad2af219145e7894912a227e46948d59140622243b78bf5233231640de846b087e1bbc37a883d048e10e2013ca03111228044d58cf30eea009c050809d013e2b3c34685fd18b9009e6798775096209444fc8d29140a1ab44ff8c212af23564501888911f232c440c8737004e50a4506834f1655094667987750962482c4ff8c210d5a55e44fc8d291ab2206439b8027165612c4905834f13ee32946838250869f0fd41fe8b411ad640ec5ff425193fe308411586ad2af227e46948d5913ee2f9447c8cb12c89058e1ac813508261cd4258834f162e2dac5d687fb13f227fc4fb8a011336338c47c8ca513562e549478eab0c8a191c41087690ed6058c98e836d230e210416b82e104a14c763648dac82c72a6c56b88a102c634ea4cdc37f133542ce3bb814d28c9266e4fb8be5194a27e46718d290cf62dac52c8a9b15ae1cdc2588d67243642cc2d184031082341cae2807d206219343fa931d133557164fb8be5194a27e4694887b0f4a4e644ee87f5263b57645fa50b393f2338c90d8b6b1ace280c44489f7194a27fc47c8cb114b22a6c56b8b7b0c92192c98e8bf52c32236c4ac82ff080a10e442081c105c6095c08981111b9e42cc417531d96d611a430496da869f0d641a78a3514ee2acc5868b1d263a2c4c3fd89f913fe27dc671939318423294755943f0ed644aa98ecb0d06d219ec5598a77146a06363fe89f7194a27fc610943f140622244fc939319c6359c90d8fc5113a2fd46838911179e0c0c0c68438a4371dac90d434f8ff60d3c1ac81350e6a0db498e416392e2058ca0bc55b0d194c764ff89f91a5223e4258941715c62dc45cd920b140a07fc158931ca82f28044d5969513f234a4907939313fe308411586ad2af2356450089ab19c612c4a0b8b670c8a191c5e788a117ea25c4303855b1042058c346541793f234a490789ff184208ac35695791ab227dc5f28ca5196212c4ae2920b93fe308411586ad2af227e46948d591962190432286472416505c4525695814202745618acf0c021a32ae2cfc52b8944ae3228647179e2fd430383d510410d3e3fd81350e6a15ac1ac86ad082627e44ff8d2911f23084791834f28ca5a54895822b2d9e0dfcb50422b84561e8c75756cf87ea58d492883af20020ec4149821f0c6a0d0ab50c6ad13fe3084abc89f91a5235645018889196218f4b3696a1170219245b88b812d5a192c9b18bf6acdb280c44489f91a5259b2b56cb7108d21bf49cac5130d9544ae8959394ad2b0dfc04f809b045a095a895c9f913ee32944ff8c21287e34a4907867b1f8a341c1b689f91a52483c35689ff184255e46ac89f717ca32c48955629852601d2a32c77709ee184c294539593f24e4c4fb8ca513fe3084a1f8d29241e3564356939506fe27dc6528d07158627fc610957928ca2d8c3258bcf17ea3976501888913f2338c1ea8e5d1041519631e96a0a72b1ab44ff8c212c514e4e6718d290ed24e4c8cc434f8d5a27fc610957913f234a46ac88f90e6e4e541a78b35004e2dc21a7c6ad13fe3084abc9465069d55e601b80350de951964fb8ca50cf627e4694920f1f8a341c35689ff184250fc6ac8be5196242648954fc58d5a27e469495d913ee32944ff8c21287e35646718cb1107a066475786ef006a14e47e25395956e0de49384fc5ac3221ea1a7c9f7194a27fc610943f13f234a46ac8ce31a2e1ab42588b25150e3fb45618379272a1b3c1a7957886b304d42098735173e2c541ac8f1599e638a62bb952a99e71854434909e86b31fec4fb8ca5174a2da454b8ad314aa27e44ff89f71962338c6108be519e650cc1ac8b932a5219143238eab1042161c2c48bcf056e1444a324359a8661ae435b83591c5214f478a43598fea06640cb88410dd60d62714c67b16d22a5c5698a55096221ec452889b2d2a254c43b88df00b6017c2368dcf019207041bf8fc499e727e46718b69152e2b4c39b8e29172654a432286471d56208415b8cf30f46020c4eb876d0a2236b2714c37f096229545698a9716d219ec71488410f46341c501888913f25ab45f59694ad7313dc2944beb86022faab56c63d16f25a862df963aad2b338c6588b69152e2b4c52a96190c125784b47c511103938a64ff8c2113f232c441e819924821bc4377822b0a722af443d89511d9a124c49880b10b1238a46e745e787b2179a78ac5391e29505e4ad82268827104c79051a78c0a505a791c4571e4605328b0cbf5157245845e7512d857a09ea754cd6705a9104e7548b19175204d45d08a5d153e2b6c20995370e6a12c43fd89ff13ee280450188f9184232948968c19198e22249488b970c822df42b78b6d06fe191c3228641141a21043d188a512b6089c8d3966da8522812b22c37f045a295c8954a0d86fe191c322883d080a490490588a5140a07fc15882b7112209645068046a25b1fec4fc89f7194a2ecc58c8571225958ee4fb8be513fe308411686f506ae120c07785b4ac5320f471f512d86da44b2b0cc64b179e584c5fa520b8c8e469a895d20b045a0c5c89556138c164d84410512d9a522db44ff8c21287e27dc5f2920f19c632c452e8a9f15b6359c89695c59a0e) (ReplayFast.packedGroup 6 0x32945a1857d0afe2f5cb828992831b15c40c64eaf904220743b493050c8a191c7578f6507962cbc55b8a3914f65b92757ca3d1d5d4c165a08f6516553abe5908a7f15764c145a2418d97e2063475785772a753abe3fd89f7194a27e4671857d004e0c242bf8eaf2d1a577cb5391649d5f3b9c10496a0831b2fc40c687fb13ee329475755c5966a4dae1878cbe9d5f2d2c2be857f17ae5c144f8418d97e2009c0c6857f0afa19ec184824507da0824ae289a08413082414882ce831b1fec4fb8ca513fe308410a857d0cf60c242bf818d05224594b25879504462104757968a831b091401c89a113e600bc4a58937007a4dac0c6570f808a12fab83ccf116895bd66788b38ad4333c44bd4bf18c7a04d4013873117e21d7481f857102961fec4fc8d2919c65a84b62d66b17495a863ae881d103e17f41dc86d6acd72eb45af8b7129f3119c8cc4e29829657f436b8ca982f21a9a5f8c571026a2fc45d28027029a1fec4fc8ce31c522cb465495291c2d514627b93f2995327dc652857d04d6514403a857f029632a44c95451852653e2714c2631c512fc62b88bf0a60b40d4b724bf197e21fec4fc8ce313ee32942be94510afe15dca9d94f905364c14aefc9f30c0227baa7cc7530eb21e542fc884107ea0eda982c5770afe4c14a9d5451804e1cc45f887fb13f232c467189ff184251442be857f0aee53e414d96c4aa2701c4a8954f9a8c213dc3ac5461a8c201d2a28c34f0afa15fca288b5916d64a3c60a5451852653e48b2964b0f2a5142a7cc9ef136227c49ed89f297e3053413594f90ff62fc403a857d0afe052c65489a097e31fec4fb8ca505262fc42bf89a11f9a4592a7cc14d04d6009c356826329f201d42be857f029615dc3fd89f913fe27dc6948cb119c630846528d592af232a44d8894b13e227cc00d92af272650fc67e961899530a6c8068ca90ea553e633d824505262fc42bf95c5041245940f7879504460da4a7c5465a68a00425e5cb5f23462dc2131c14d04c609ae2b4946484c72f2c131826b27e10d3e1ee8309069d57164d8802f126e252c4f889f306ea06325e5c25124a20d3c03a814b0afa0ed414d82f10e9b575c20f434f8526085416740278e9a0d3c3ba8027026a5a823a6c0272dea009c3a68b49176e04d41a7875d17462eac81f93b502ae2c6c2b88bb716de2d249ab95c51412182465295de8e9b009cb7a8027069e1f6c3bc903f0eee15c409a873517562e8c58d8bb72cd6052c3a68b3304022edc9dd96d906e22f2a3a6d2510e9959ae0ab875d0d5a2b7c5518a610c7a15c45b7966b173219143238eab2cda48845078bf51e1608ac5e7566b829657f4b3581790dad5bbe1be921cad432c6c5d196ef175556e68ae94118d0a2fd429691f792e61a221a7c135004e2eac1a795b917610d3e2b8802717560d3cb838b1b23ee009c1a781350e6a053462e96a116665c1c2588cf317322c6c1b88ba304022dbc5d58adf14c23deca08822d061a396c9c184690f4224844938d2f13560cbc572970d8b0a439ab50d2e312a220cc5ff87d3052645945f896a0ae0f33ccb4a434f804e0d3cb7ac5712de943665d58bb10f2e2b7c53090d9107e3c34b6e56f596de04d45d18bb7163629845518adf17562ec43af86ad1f8e27046948ce3147e3e5caec8f7708c2182c85656efa7162ec2b6dc0cf02295a1618688d4869f0d3c09a80272d092f2e5b78bb70d5a2b7c5518a6117961ab4b6d8a1d1aca5bb2b6dc917278e4ac446a833308c20c4c5f7568596362e8c5998201176e5b641b896da979711a430495d917965a12b76ca0f243e5bae2028ea8adb72b7c5518a611ef63c74b67c917243d0d3e2b8834e836f01845fa8977036d59163d084950ddd06de5e7855b036d0d3e013813517462eac1a78734ac77156c3425221a41e1dacb22434f96de2c6cb1d834f23ef2d247b1d22120c90d3e58d8bb727761ab425891f717321804b3696cf04a201cc27b8567069e1e543d687af107e5bf450d814f19c63d8a1a7c86d069d5b3e3008adf154629841fa8843143a286c5108f0b19c626ac1158d6700c22fd44bb86890f42396a344cbcf0ab606e434451f78ad642cc12891f70caa5c1ab50d41f13d958eeb1d856721665a52b1dcbb716de58ecb4ac5772d1159b63b495d92c8b2f2c755563b8c7a47dc5a495c50c16182491095df87820ff439b8adf1546298468388410f460e7c49089c4a777483c5e5921a873f34a4496920f113a2fd44828bcf03260e7c9dd839cab8b5ac45a451f7a4a20944ae2857f0afa577c4f684f905364d141da814f23ed5716afe829317e2507c1da89ed0be24fcaaa1cb211c462c22a65c9f913fe27dc67193931842329490d943f2255503e04e809f0871009e2b880271e41496e1e18b42a417003c8fc516b8d5a388c1bf880513f234a4697832b15ca32541e78511225140ee29686ee9d2f17f45ff85890d0e1a14151940e98bb1dd427b85670c3e14a2506c6870d0a01ac45089710ab611a428686ca933713dc2b3852892a34b8c41b446ba4ba4342209c9710ab50d66305925a869f550c3f782e70ead094692883b1075e052cb14416399c64e4c7544027826a104c39a835902c633cca658cf3004e45ac589402786da1ff4679802716ce2b0c3ba88190e6e12c4201966d04a201742808b670c822d8c3238ac30d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x28345b38b3b08d706342354a0d908634a43568a0d1c613e3e7578d63003a009c3988e3b1f8a01d40ab8dc70d5a3efc41f88430f463e3c8328b3a9f1f1ab423388710ff6008c4fc89ff1a524e4c4b28c211c62476cabc876b21a23e3a7e2cdc705461ab47df883f10861e8c8328f8f967628f453f8abb0ff6058c4fc4eaf9ac60074013873121aa2ce271dc5692165358e013834f003a1fec4fb8ca5107e210c3ca83f51987544c1284a0d8ed6058a131ccf5141a2d5200ec135004e1cc400e8b5d04c64a0c5d58bb10f2e2e8c5db875f15be2a8c233847b1d1e358c7cb930d0a7206644d9887b18be0b8443f42638ae200745db813517462eac35680270e622d745b7846704c638ec5998cc3255e1dac96a4cc396920c3c356930316920c3c1e384670d5a20843048cc315be179c5308e4111fa232418783c708ce1cdc3568aa31d5e07ec4bc88d5125e0a240c990bb027538ee00e826316922dbc5db80270e622d7409a8ba317562b7c5518a610c7a3e3c5cc8e3b003a009c09a8a6115462b7c5d58ba30e622d745db8b6f04c62d247c78b990c7a3f140e2d4d703893e3e23386ad2cda180423d876b286e3f6c7c7543788ce4b4e4be8a1c838b0534afe81c49f8b00741318bb705460c7c5a480270e622d7409a8ba316de119c5d586ad15be29841228d5d141e26dc7ec8ea718b6161c46a860b0636597a6aec2a3063e2d243988b5d16de119c56f8a61048a15f42bf93571ace27b43b4889d03a645944748795040a35745eb4263803a2dbc5db80270e622d7409a8ba317562b7c5518a610c7a098c59992d317323f1471dc7db0fba1de471d903e9f8b3f1492952d388ce1ab432286472cda18047ed92af0bce390445087a314d6270450d9436a4a715f40a6826b2bfa01d42bf814b13da403414d9305034256d43a94fc59666009c3988b5d026a2e8c2338fc521a73f6c70b4fc58afa17f4300857f173227b48b293050fa61f540a786a703424b22131c01d16de2edc013873116ba04d45d18bab0c7a0d3c131875d0fb61f7481f847b1c522e62131c027003a098a1a7c779069d3e3e322864724ba11ac72096f710810826149941f041227b20e2c26b00ea0714b814eaf88ce1ab42f381fb1c8225a465f831317e6121c96988a884c7098cb4a439793f227fc4fb8d2911463084652887f15a228bc1708539157a121c47f89451cc2102c9628763054e1b3200ec571003906363b59252803b063409a9537004e1cc47578a5515a62a5c5cf955316ae2e845d28b690ff627e44ff89f719c6228c6108ca510fe2b446c28a2f05c214e42438199157a21ec47f89450c023aac41087670eca0e5c00e4dd59baa59aa757c18d026a54dc01387310ff627e44ff89f71f1e34a46108ca514ca2b8c5d68bb316be2dc4b35887f15a228bc2338ea10ec63aba7c7c9f91f1e338c6588fc521a6520c4cf8adb153e532c5d450d3972a2e5c5288acf21a53f164fc8d291f8a1d7c9d78e31157e434c5ac4fc593f234a4aec867b13ee32944ff8c2119c632c456d8a9f14ba2ea45ad943f10e238c415a8fc51a0e58642bb8b7c9f1f2dac5b68ac3148a434a757c2e12cba4aa25f8c2152a4d2f3656191fa89031d7c3b48adb14ba2d6c5b684670c16393c5fa888f12e601146d8418d8c7a009c3988135031a1d743ed87dd0ef240fc2408571174a2da471d87fb179a2e4a240c18d0eee40fc3bc87dd0fb61d745f88135004e1cc42b881570c7a120471d87fb13f234a49d789f7194a27fc6108ce31f1e5a9c40f881d079233d47578b9529f22d9a757c6450c8e18043028b6b150e2b0cb724e3babfa1a8435381c90aee17920c6c57117e204d47578b43174a1fec0c69711165906367578bf1031a18f401381350ff627e46718ba529ae38eca9495ec9c77053413595fd00ea07142bf8992838b1cc41059305038a4ff42bb8e3a9d5f06340a680270e6215c47578f8f96e22d7c5d686ad10e21fec4fc8d292cd60ad4658846715c6299439b8f8f1736428c89cd65d22513e3e5b88b5f175a1ab443882b515c6299439b826b179601d4289815722513abe3fd8bf1031a535c0138731048a27e44ff89f719c6308465291392c863abcb46857f13ee32944ff8c2113f2338caef9305030a3e3c322925d0c0218145b58a8715862914592943f1142592e9578e409f1f27e46718b9516ce2b3cb82830f255e3f147c74eaf9042207415b8eaeac87535c0a6826b00ea15fc0ab867b13ee32944ff8c2113f2590c2bb964b2e230c3c2058f8eac97338c6588d29165e2c8c5928ab7147229ecb258b26ac8727dc65289ff184227e46718b3b164228f453f8abb168a25ec9579393287e4c147208fc5030a341c4505139831a2fc401396430afe1cc418f96a713f2535c1229705227218045b58a8715862914a655305adfe4c1400857059a522e545aa8a5116ce2b3c4f786ad2726119c0e98e3118b61dac10288e92cba2272132c17f2bea099419f54d78032535ab53cb41147a29fc55d94cb1689590e2bf863d2bfa15f40a6826b00ea1cc42bb96a72c861f4c3ea86a10d4e07242f25643adfe082c3989643038a4ff471dc5e501c238eab53c9f7194a27fc61089f919c632c469489f3134200bc4ea894b126e006cb25c4670d5a4e4ca1f86492846466415a9618a60b1ebcb21418d97e204d40c687fb13ee) (ReplayFast.packedGroup 6 0x2e7497f95510c021b2494b4f679ece2eea4e7c9cf1f8b15c409a801d174e2eec7518a0f169a4d5c3b58769078224bc5d786ad177229a45738b731ace390444c88c911ce33cc39a8b61048a119c43887fb13f227dc6588e2f1f8a0812717c0030636075cb3e4cf38e622c7cad19574939f00747968135003a33cc7518a0f177641cc40f816b07a6273c5d7857119e62eec1ca8ba70d5a29a45738b730c12390447e89691c5e2ed45d386ad17722c7caba909113fe3084a814e2f96e62eec8398ba717721cc47178b60a1232eec3048bb520e62e9c3568bb92aea55544fc846124ca3b440ec82870e861d1c3cc84ec9e5b15fc2be89e7053640041da81a7029640fc9824ea3803a383e6e28bb899e72eec5dc90731c1d32b630a93ce99530b9c3f74abd8fba32a46934a0d8d9e32b478e48e5861a1ab48db8fc68edf0bc41d8439792520d5a16ac0132565082681f87af2121009e00a80e8803b15c409a80270e6208241cb8b5d17462dbc2338bb117562a8c5309537048a00745a482d5143a286c4db8f0b18b6419cb6e887f03aa1d8c24390b7040a2394876893085ab44845a4401d804e1cc4104839716ba2ec45d5801d2d2a0b54802449791fa4b1200ecf1100390e5e10480270e6204d41cb87fb13fe30842bb955e872f04d40138731003a08245068397092e15c45d48b592a6e2dac3fd89f91a2e34a4718969f0eba2d14434929110722cbc1dc830f2d161cea24bc209072e125c3cb9520892f1dbc1048397026a009c398801d141a15c45a3953716da21c43fd89f913ee34a46528e31056a41943ae8b6d14ba2b6c40c8ea3092e2e5a3b7c0270e6208245ad83972d365b9a1cbc135004e1cc400e8209141a54dc122839717523c845ac857114b22b5c5b584670ff627e44ff8d2912ca38c43ae87631ad62cbc5358f11172a19f488884bf111e59940224397803a04d4013873104120e5c55e85711e5a54dc40c8adb14ba2db443887fb13f2280469489ab1c620ad47888b9722621dbc53589d70c06227255ecf2d16b50e5e00e8135004e1cc41048a0d2a6e15c43988abd1e221fec4ff896519e61e5c1cb8ac308ce476a679c9f91a52356440c8adb172e2db44388e31056a125e24b86030bfe44a255ecabd0aee358a55ec869279d2836a9b85fd17fe185430d82a30ff627dc6528abd141a594255ec7fb13ee32944ff8c2113f2228ca9b8395141a2b4c5cf955316ae2e845c988412ace1bbc802864505c2121c55e88ff128a4b147304a0d93ee32944fc8a0d092e40145ad8a6b16d928365ac8a6b16d5125e4fc8d2913fe30844fb8ca51ab255e424b91a316da2b0c3cb839692bb223cb874497957e2d6c5aa8b4f145e2b4443f86410c8a191c75082e111562284720895d092e1184b2e49ed8eea05344a893c90fc65ae2104c0270e6242ec5ae8bab19e600741048a0d05ab28746ca82d484131dd42be820917fe15fc85989eca2732ffc2f4961aa1b315fc4f950d1a94220e285dccf31e4142ce418829b0fa61d4a6aec3271b9d33ce00e8d5d0aee33cca984f15837e0352104c3090eea15f41f182089abb04d400e8d5d1e293aa61dd8375086535762bb8d5d19e654e26aec6ad19e61fec4fc87751aba20c441b89310fa62ab43a984f7057e254403a83e51baa190459e830f164d37565a0830f1655358e5a8864116a935763ba8bff0bda2ab4b69875884c72b3c43d416381420274346401d826a00740b18263174643645db416582ca27d25e5c2b3103d058e2b8816290e741945904263803a3c820e2c0a101362b1c24684bc82c71cdc00e8135004e1cc40b18a6115462b7c5d58ba316ba2edc5b786ad1f7e07145998263130e21ca506d065169121ce16a8b5c84c7119c3568d2919c6316caec92af0bce07ec720889912d213bc498831310ee121c46841c5976e2dbc1318b49214e2dbc3568b490e622d742338d2919c61b2c3ae9065143a365470f8b7f2536194c6ae81c484c72edc3988b5d04c6261c16ace1f2d51098e1a7873116ba1ab47df84671a5232c46718c5b2bb21b2c0f882b50eba098c50e8a211b2a26ac70f8b7f05aa2e6430088210d0e163c1dc80c5068a06fc1c28b0085ab194c929426395be2a8c530883f10861e8c75441638e6e007409a80270e6228340b18ad714b22d645cf8b6b175a2cbc3fd89f913fe27dc6588ce312ca329495785e7107e210c17284631c8221cc3d2853b0a62519a0b1c73102c62d5c3fd89f71b22387c8ba41638e6e1cc4356816314ca2b8c5af8b711baa2cd4233887104062f2c289913882c71ab43988d630ff627e44ff89f71402345c6948ce32726308465289ab1ab250fcabc8d651086598c131816316ce2c947e492af05a9058e65288431aca34a4356887102c638c2131c263169d358e3568731048a19ec3fd89f913fe27dc5018d2919c64e4c4b28c21194a2224a1f8d651086358c6ac957921662b0c59292af07a20dd470b840723f6020c0b294e8a16734a46ac86ad08ce21c471891db02c70ad40b14fc5997e3abe193858a9ac72d3c5918abf150629046719393255e179c16a4a0d803a358c50687fb13ee3294b1a8842941b358c00e81351d5e28343fd89f71f1f3294b274eafa1aa2d0a506cd63003a1ab47578fbf1f1e1fec4fc89ff13ee28046948ce32726308465289ab1ab250fcabc88432cc6)) (q (ReplayFast.packedGroup 6 0x577ca10499ba3b600744f687ab133601c40ab806f02960944a3090ff07ea105c3a8829b0afe13e427d89f113e6268401789371296264caef87fb0d5a15dc1b489f913fe27dc00d960719c630845f28d9108d211847658c7711323dd47c6499b803a5b441a78265029a1cd44cd8075003a1eac149951084cb007413289ed90b627b2929c4172a9a004c00789f284cb476c00e925304ca1cd2900cb771702482459e4265a402060413252538e62476c929801ca50733c45a05253a52a1eac900817f03021d4c13d8342a4034a54b684c9ba182326c9078c7721cd476e00e919d8f56195c431884ea2fb0334601517583120702760cec1145d43b63568c5918061b2a859c36908023e32822c30f1d8540ee590837b15dd3cb6149941e9e47187ca5088329d47187c4184e5f8d5a3b42679c3fd07760c3c7dd4cad8bb20e1407081c9208927b6a3893c8913f085403a4683a71e124c60f83548a63338c40f8d6712620f4c44c81d911ce0812204c3270d9d0a0614d81ee841305dc0bc833e826b2bbc6788b02803b15c400e82810e622d841228209081218f409a8ba7175e1ab45dc8aab14d22b9c5b984670a622e7443887fb13f227fc5008d2912ca26ac718915d22620ad472088991122227c59b81fb1b9e03340688682913f04d400e8ba7175e1ab4140873116c22ee45b98409041214c45ce87fb13f234a4718863d140226ac8988871056a29a4573915d1132239c72088c9125a091418f889f040a2d346798e2f07722b32298c63d2522194cacf8db717050a062b88135003a2e9c5d786ad17722c7c1bf82090e6a14c43fe89f91a523c8c6978b73195a2d34ad58a6f19e627b45668bb507724b8c75082810f16159c274852899e733cc1044cad803a04d45dc8b1f06fe1ff444f8e5f166d227e104840907c2255c5ff85e9113e1e34b0d4531963e2e9c9488b3706f220044fc9291166e21a46978a6f195a2d32104c01d026a08242988ea28a2b1fbc28a87569d472e9c3988b610ae22dcc23395508a63082400e84090e622d845d7865317062ee431e8cee841300741048b4d177604d439a84b108122e9c5d78bb91d4655d41e089a9141e27e44ff89f71402208440f8d29184236443b585310ca615c45c18b4d175e2aac5348ae717e22dca104c1350e6a12c400e8b1f177610245d38baf17723a8caba89a9141e27e44ff8d291842483c1048531973a15c431e86ad14d22b9c5b995d90c0245743428bf512e6156c298903a84132ee4aba89f71b2227e45dd85710caa1964a6f865317062c7c31e8ba70d5a2dcc2d485a709263cb471d90b324a20822859cba71a5257646978cb1163e2ee41bf8aab14d22b9c59b9547210616148304f2d974e1ab469495d9155629a457390731ace24c405a90ac841338ec14c83b528c217dc0a582089cbf2e9c5d786ad1de92fc6356893106360c7469495d90c1639044b490ed17e63e5c90049cfa9ea2fca344c77728a1102600e8135174e2ebc35686891772102459b959f0ffa27e485b8b4c881315c472f89cf25c6007409a8ba7175e1a24859878b029a20c43f1852909d214044f68bb525222e7418f8b4d07722ee45b98bf105032e745b987fb140622244ff8c2113f232c45d386ad155629a45738731163e0dfc14095031e5a180c8888e41113222cc876954b0b1624c418e8f7301aa23440df8491081210d2876c46112620c7418d8bf2a1672ee42fe861b0c3e4b8c85946899cbe273c00e8135175e15c4a50878b0afa15fc4f3945117720f84acf86891e222e7272fc9cf1cbe33cc566cacd106933ce00e81350c3633ca796c7fb1406222450089ab13fe30845558a6915ce12c43988b1f06fe540c84890bb037a0efc3468f2d086942ee7208bf5114225cc0dc9416a1672dcc3fd89f91a5e32c45a68aab15ce2cdcacf91bb1c96456c601858699e72ee45b985fd169a2e9c5d78cf323462d827b3c9c5163d3cb61fd90029cbf273c9e6801d173a2ee45d781351e5a227c4ab959f0d12380c566c7db106d1a2659b8ba7176a2ee43fe89f91a521dfc6978a6915ce2dcc75086890c062264566873117e32d842338e5e959b2cdc5d38aab14d22c7cacc820108c21614566832f062621da344cbb9176a1ff44fc8d29174e3a8459b877f140226ac4ff8c2111f234bc65886ad155629a45738a6b23761a224abcd6b0fb64f3a44fc01d176a04d45d38baf0d5a2ee45558a6915ce17f430d861f17fe188430a8b7305462e743fd89f913fe28046948d2f11f230844d58ea1113e2cdcacf917d14d61a265b08731163e5664100950308c24244b0682278d5a39045fa91f112ae2fcc4b986890c86089a44fc01d16e62ee43fd89f91962206444f83b5057a3074af1489f803a2ebc09a8ba7072a2dcc1518bb90ff627e46588d291d420c7c7b386ad0272054444f8bf10e69227e18f87fb1406222450089ab13fe30841518395155629a457384b10e622c7c1bf9503212242cc0de889f086a03141fa8deea16739045fa9161114225cc0cc8688a1231e6437785392b713f16147820f299d3d9e5348ae726be2ae24e7c01d026a2e9c7518a0f139e3f142b88bbb07723a345da8b731ece42443ae87db0fba0b3481f88271c524672848cbbb07723a345da857d0afe279c14d8b7317724c149f98753029e13dc3e987d5076e49440d08b370d4e) (q (ReplayFast.packedGroup 6 0x54dcb1385fd233242242fd857d109e16f427f87d52b06547435385e5024a41a2844c1c30ae21fec4fc81392a6e34a48ce83c12111476e18a839ca33b2d0c5a38b3916761d7c718519993ee47cc65f5165a3e624c25f8c1c32a6e15c43fd89f913fe27dc6948ce3184236448358b9b176615dc1328bf120e944e60e1801d10b6218ca9b85710ff627e44fb8ce320d6434665e8b4aa0eb2eb45b88c77174a3a845718aa714ca2d7cb629213091a360c23387630c861bd4171965d17ed41aeb13968d2a5241acaa2504b938a2c526decb9715fe31760df8f3697e31cc45f34691acb62d2a13dc279296d070e13d8779207e1f743ed801d0d22070c32b8e288387007413d87db0d2240fc0a590ff0f561dd43ae81c30ae21fec4fc8ce3109e19a4335857f00263f2c8f580112bbe4a5a348c27b003a1eac3ed85f50eea1d740e187fb13f2338c427863d0d221cc4533935717cd299e5a18b450d5a550a348c7fb13ee364490989f919c64d5cb4889f884f715c413d45f7936a19a42b645f380e201ccb68427b84f61cc400e87ab0d2217cc2fb85bd1d9227b65ff861f061226c62b687ee8bef185484f45f3803a1eac34885f704f61cc43fd89f919c626c44da86690cd64c142be929b001e0c1c3f785150ada0a342f949b58f56213a4d8c01d0f561864348c5f704f61cc40e1801d10b6218c3fd89f913fe27dc5008d1719c634bc6108d9113564a44348802d0c7a19ac3329663260a09948a085a9006636f42be929b01561b24b00968d2a520f0440f876b17e22c945b3837518c2539c92c46c99c3e2eb2348c1c304f61cc400e88630ff627e46978cb10bee216c1f687e3029a1eac36496b90afa1a44982916525b20684b68818306d247cc062929516e22c94a0c8b3a8d2300742fb885b10c61a42364c7ab136917de13d8731003a1eac2fb885b0d92215489c8ec88d93216c3d58415082e4c143fd89f71b2241d22fbc27b0e62070c00e87ab0bee1fec4fb8d9110a21eac20a8417260a41d230cc657109d17de3d588630ff627e430c908b0ea60a6401686690cd615fc00985f71f9518664318417260a15f42bf89f10bef577c84189b0868b58cc5b5427b8386007484d89f919c634bc13d834517fe3b221a2c1c3213627e46718d2f068a27dc5f290990e6a12c400e87ab0bee17d442788510cae0fd45f396012d1a5afc1e090930d9258ca2fbc01d03860d1484d89f919c634bc13d94d7125a1eac431857f25364c143358753005a09e41fa8be723e65804b4683c107350d160e1909b13f2338c697827b0e6a053400e834510b631745ff90d0868b070c84d89f919c634bc13d801d0f565b440a589ed068a19a42fb801d13da0d142bf866b0cd242643d5861907721d4c14c801323d647e44c9830d14cd27b698284172019186600e8863068a19a4335857f10960ebc14c80131f9647acaef8e168bef186442845f380e25b421a2c01d005a565c30c427b803a1eac8b2827b068a216c2de884f10a219ac2f985e91d9117cea9191eb0026003ca3c93dd14de264a1a2c01d233a4acc13dc01d0f56517a0e1c5710385099e00780130be5070e00e89ed23b61eac0e187db0bea1fec4fb8d9113f2338c69487770ef240fc3ee875d04f61cc42ef9199068a5b1440f83b904ce006410584ad20962144427866b010e5a0a133d2d50bea0994428884f28e618f433585a901de099c0e781830bee1d6a133c38504ce04ca96ac0dd0afa4a6a948cb5f19ea5bd21a2c7790fb61eac428884f0b7a19ac2f4875b296a51ca133c2670689466639887ab02960944a3090ff053641d620b85f5109e16f431e9621001e17cea6a89df053b387c4ea427b803a27b48ed87ab03861f6c2fa87fb13f2338c3bb8779207e1f743ae8735053a1a4400c847f17ce207c1dc827b009a178c26f9075109d09ee070834304f61d6c2f9884ea32f1a1c941499ba6ae5a32348c57d0afe4a422fac665109d0a763bb8779207e0f7ca30827b27d617d41a141c3a3b600744f687ab13364b543a981c30e621fec50188890d2215dc14e801504164c143358cd1005a0d6c1fa919716e22d9c59d920915e5465e3fd89f919c60994501888913fe30846588d29252a03141a183b92bca33d49478585091a58b48cc8d4d0d5a50a40059196a52b16242c58cf508ce209ea948ba48d230384348829c84cb51445c041c3803a1eac3a9899b25aa01bca6b91db13da09ec0e187fb13f2338c132801507263342132d4172535070e39a84b125aa01bc00e87ab0ea609ec4cd94d700e209948ed89ed01c20a74982866b03864b640c183b90aee526c01687fd07ea27dc5f294710d932f9c3fe89f919c651446d789f71b2227fc610892d14021b24b468bf1062a4842364cbe70ffa27e467194511406222450089ab13ee36444ff8c2111f232c469496772e0e57b441386c90d5a1dac94a429d80de562c14e547196d65adc59d5451a6b233c459e541781ba595a8cbc7fb140234941b495c113ee36444ff8c2112ca27e465895e5251e33d49ac81c52af212347c48d831c3e2fc437a81970a7a2c0c5cd822f232d4b564cd91db003a1fec4fc8ce32da227b4959c7ab22ca1d4427d857f253727c4aef96a097e349a4a94928f0c025a345678bf0a52b49a467b97072bda4a0c63b95d9281e33c49b190bb229a2c22948c9f112f6) (ReplayFast.packedGroup 6 0x2ea45988adb153e29745cb8b6d1632137c1008e231032527464a90a317fe118415189d2870715c400e8577024a070ca9b8735048a0e0c33d84810fc61fec2d789ff13ee308489c47e38c2a52722d7c7fb13f2338c2d78b5f1caa2c8a2d7c7fb13f2338c96c8d290b5e29945718b710df75b14b5684670ec659749e245af9d4e16bc7cb8e8d283a3564233816b05662f32240d53717422ea45988adb14ba2db45ad8b7d0ff621c4233848d13f227fc10196252cba34a465889651c623b6424093c48707007409283830d3352745ff878d07c63b1233ecba117522e5c5b68b5b16fa3284246846728ce19f4b1243838ae21fec4fb8d9113fe30844fc8d29003a049c2bb81c32a6e0e0c5358cf526b241d44ff8c2113f2338c2b88127003a1a642d78ed71a9d0e0e3fd8a03111227dc5f289ff184227e46718d2917422ea45d98b31172e2d6c5be8d4f06ea1e54957885507ea0e0c31f8a66824f04941ca81c32a6e007442d8863024e18f4332884b0df60c7c2b887fb13f227fc4fb8a01140634a467188a3184236444d588892cc61f8c258873117be326c5328aa7175a2e945b88b9b17025ab458e915d0b520dfca818c7719be2fd4b4e916099bf1d8c5024c9b8a6e295454b8b9f162a2da45c9962d16f254a4a818d670d0a208440e8c770a120adc85d45379eee3e5c746875f283a009428783b902d60acc1d78e4104f225a43a185370e8d2f7e3fd8a01135627dc6c889ff184227e46588d292a6e2e845d48bb3172e2db458c8b7d27ba57641bf8c9b0b111f8e3fd89f71b2227fc61089f919c634a4a9b8bdf14ae4b643f1907526b1295e94d8b568fc70c7c96c8cf527d64d6237dc01d024e199431e885b10c6070ca9b85710ff627e44ff89f7140234a46588d2f184236444d5966309a612c4398909909be1b245328aa7175a2e945b88b9b166a2e04b568b1d09ae41843bf8c772e191b263fd89f919c634a496a86998ff627e4a94919889bf2ecc59893dd2105134e3fd89f71b2227e46718bdf14d633d49ac929b0d92337c3af846717aa2c921c1c9f71b223282093c01d10b6218c09281c32a6e0e0c258873109a615c43fd89f913fe27dc5008ce311f230846c889ab0aee209c0938a5515a62a5c5cf8b15174a2da45c98b792a5230f41bf9503045a208440e91b10df6359c094c7652175049e00e8863140226ac4ff8c2111f227e4694873110b6049c5328aa715c62eb45b88b9b17025ab458e83692a0608b437a8a5709263b0c51f83171eea3b3444c864322b9049e6718d290e6200743ed814d0fc6218c746941d1eee0ee40f885fd0afe15f434c8343005a577c1c9812702523f14aa680e109be01d42a38528904f28044d589f71b222f944ff8c2113f2338c6588d292a6e2e845d48bb315b629745cb8b6d16322df49ee83692bb21624907822d19361bd42d283571ace0ffc95444d387061cc400e885b10c6070c26985711cee209c00e81c310b60e0c398857109a6426c4fc8ce31a52218c01683f52de24b563af941d17aa3fb4a418b2a9cef426c4fc8ce31cee338c7bb8bad166a0c3454444d397662cc41e884d28707007442d8863038654dc1c1831f0ae21fec4fc89ff13ee34a46588ce3184236442bb92d52272505e96c8cf526b24fac83ad07517354fae7cb8e8d283a3a9c012846702d60acc5b58ac31132123447394590de944e66c88b9f16ae2de42468f890aa71bd41a68cbe87070074092885b10c60e540e1953706d21ff44fc857114d64f742bb838309d244e44134383803a15fc3e987e30afa00b425685532a9a0e0a9eed545176544e63fe89ff184227e44518ce31a5244e4adb8b2f16462cd455b8a3916562c9c7538e8d0ebe181c24683d30e8e390424b86f4a5b33ddc5b88b5f08ce1bf296acba116da2d6c233969694d7466453592b39766420c5985199974a420c5964a6b99c63ddc5b88a6b16bd31765cd8b8118ba2c0a6decdbd16f944e64fc8ce31eee1b6636c8b349cef58745d24a67aa6e2e845d48bb316622b6c54f8a5d172e2d6ca708ea7270608c473b4125803a44e40928a670cae411630a869094cf007489c8125038646642588731256618f433287fb13ee2f944fc8d2f0ae254dc96a8acd2132411484c87fb140226acb3189f71b2227fc61089f91a5e32c46949537168628f453f8b45168e2d0459e8b3b14ce2c24590963922ba3a8463b87632a0641842c290baa5ab1fec4fb8be513f234bc2b895370bfa2ffc151950121324b54822d6bf208a5b0a96ad0990ff628044d5966313ee36444ff8c2111f227e46588d292a6e2d0c51e8a7f168a2d1c5a08b3d2bde2cec5848b2122ba11a423091bb18ee540c11352b3a3321cc400e9139024a070ca9b869117fe540484c9088a333007489c81250ff627fc61089f9038654dc39a8577233219a4335919d13da2b348b2529b973e387c5bc5295a6d62c8a566cec9297a2b328fccb45167a387c59c49ed97fe1e344f6519d8f2a1ee44ef8011001e004ca6a89d51a9e264a8ccc01d227204940e195370d222ffca808369211347cc7614bf1812602543db841910a91a4642787cb1d91049689c81c3003a2fc4092873109b217f45f38e0d2c4d13662b5865709b254742ec85bd0d2601c40b78fd6824b070ca9b87fb13f21a442b8801d22722fc42bb87fb13f2338c39a86570386)))) (q (q (ReplayFast.packedGroup 6 0x19f62bb826509ae12346c18c6d1c3e1bd43cc86430cfa58ca39ac6f50f361e6420c9633030a19f69b08bf6890355ec3a981070dc5049600e84810d320492113cbff0f1a4f4a092c125003a12041138fdf0a6e2ec420a82d10cca195c31e8bb717562e8c3568adf08f615c44d389870ebe2e645bf86ad15be29845b7860129063bb42d485a70d0e4ad45078b5d016a06244db87311d9a50740fa8b1a8a6f4d1481f814b21fd089e00e8227005911ee6948ce3114614da113c125003a120420a84172dfa16f400e81250902105420b96fd0a560fd45db8bab17461ab456f8aa314c21f6c4318b990ae22dbc30096ff17621d7ca41847b141e284c50a8b5d136e3f6447b89231e1626ac44487312bb250747cb8b1b03fe11841b2822d2a060d5c1a880b526c6089a240c125003a19f42bb8b7f16922eac5d186ad0e6a1204a758fde8903216c77484808e6b049400e867d10b615dc5bf857116de2d245d58ba30d5a2b7c5518a6107ea0c5439a863d0cae3f7c4268b990eaa2ec446a8cbf223e33a44d489b312f20d7424684951d422ccc74b8acc8eab0bc43aa85e9213d1cd600e885b07ea15dc2b886fd0d2217f45ff950116660d745d586ad16fe2dbc5a48315126227044c3892115be2a8c53095fb18ee448a37ec85b13691bee18a83c7180d19f60928bb716922eac5d186ad003a19f432b886307820c5446a8a0f1d1a26d45d8467d824a2e645a48bb707822eac5d186ad0ae219f45b746c996920f045cc867d8c022084298ccbd1411136630094ed1041120642a87951b061bc45ae822d0e622c6a1c1c31511a9070e1b3920882530f04671892d26ae0e6c3ae9214824f0de45404125838654dc00e8125024e15dc1c185710cfa04a4240853114aa2b4c54b8b9f16d22de45d283690ff63b0c4fc89ff13ee338c6108d6722721cc426c8b150bfa57f4116881d05461bd43b285af89265202298c481003a04940948657024e0e0c33e8571038654dc298873509b217f4afe82a30ff627e44ff8a031a5232c46718c2111123ddc5328aa715c62eb45b88b1d2d5a1bf41b48e3f08c21e5442a8a8907ea3dd49b188988a631204094867b024a049c1c1867d0ae20c7c2bb81c32a6e091439887fb13f2338c96c89ff12ca34a426b853114ca2dc437d8b5e8a63338c6948e8d0ebe50747cb93af09a5135e56b81c5157d134e28782b302d614c48fd4481803a04940948127070619f42b88577038654dc41d8ba117522b6c54f8a5d16da2df43fd8bb313f227fc4fb83691a52338c6108d912bb231dc2408b5b0e62136458c85fd241e58942308d6729023b0a240c48d1a9e119c71886f505c61e9cb2e876b1c4104a600e8125024e0e0c33e85710aee070ca9b87fb13f227fc4fb8a011a52338c4518c211b2226ac269873109ae04a431e96630902295454b8b9f162a2de461e962d2a0616a43cc937324ca03fc7ba88a4890318f4b3184810b5d19f6a808bff12ad16beb3184df14ca2a9c5d68b7117362c74b5685a922ba540c66f8c7701fe2fda240c66b0cd23ddc29b96212a9a15fcaef412989ae134c39884b10ae2007409387fb140226ac4ff8c2113f2338c1c1831f024a070ca9b84810b5e29545698a97173e2c545b48b93187a2e94a8186010f32208440e8d67056e04a22d7c01d0ff627e42bb83950b5e1fec501888913ee36444ff8c2113f2338c6588d2909be29945538ae3175a2dc45cd8b1d2d5a0dfca818cdf1c7e31dc3ca885507ea4d8c8b045af99c63ddc2bf857d0b7a00b4aa695de89bf2d8c5bb94831701135e2698731096215c400e81270ff60e0c2bb81250386120441344d38ff627dc4ff8c210aee070ca9b91390386007409385770ae21fec4ff896513ee364433e8c2113f2338c6948383063e0494a9b941709035274a808bfe870700742bb8125038654dc2b883830c7a195c3fd89f913fe27dc5008cb11a5e30846c889ab2cc61204258873109a6135c26f8b9f162a2e4c5bc8b2d2a0616a463b85a7092616bc36447e38022004c4c946c996d2457454b8a552bc246ec343868503121424b3844dfaa6e195c31e84d309ae19ac33484df0b5f17f4a4e44dfa1321fec50089ab2cc627dc6c889ff184227e469484df1b5e16bc54d8b2f16d62e544ef877f1d420b44adc85a68b5f42646d787fb140226acb3189f71b2227fc61088f913f232c469495790b5e3a842d485891b5a31dc8f284610d922cac956877f17dd1b26343868502c206242ad91f112e62c1c3bf8bf48b5f2d9c5928fed0d0e1a143bf8c95037a14244aa44df96f62d8c5bb8a4915162c3c750915d2a06337c84890ba89a742643fd8a011356598c4fb8d9113fe308447c89f91a5e32c4694953717422ea45988a9f14ba2e5c5b68b1916fa137c100915d103245ac64a914d18ee428c189846120c252342c291f68903007409385710706195c3fd89ff184219ac334863d0aee04940e1873509a646744f6949c87070074093812503860e0c398909b13f216bc24084d90bfa39dc9594481824a0e0c39885af096215c400e8577038654dc24084d78d92135c5d245af8d32007226bd09b140226ac4fb8d9113fe308447c89f91a5e32c469490990d92135c5328aa715c62eb45b88b9b166a2e0458e96ad08c21dfca81906118ee03342c280d3044d120684d89f91a5e32c469495371742) (ReplayFast.packedGroup 6 0x2a2c5b18467062a0a744e28cc1090e24843b48d2919c628fc62d8d671ee5292e356886b091a13545258aeb1a270c5498b4a4b891a1ab414e44d58bb6344a1cfc6ad0e5e123426a8467235a453465f839f12f2393c58344d5961a58cc5928fed09aa2bca1cfc4670d5a292c4b0895f1a5232c485b8c5f1b22362c75386cb0b0e29ec55b8d4f0456387c305881b107a0e7a8a6caed15d60c3c1008cbf1366316a89cc4671f2d356e233833f067a03140f88d5aa24707a401e5075aa564ea26b1c03b0e5a41d42bb90990d5a1cbc34f90ff21211a7e34f8d63275143fe1e083fd213613645b1509b891a366284ccb3d16762ce45a0968d1f894246589834516ed41d601d87210e5e54a458a8b432d5e57b2836d63f0f2e5812830c2b92c9d3e5e021840b06d64c9265cd53719722e9c5bc8e772a5643ba65cc46719723e5c5be8b9727ba3f163208eec9f2f1d7c3cb9559261a283c9ac881c997354d465c90709dd32dc459d8b6d16d22dcc72a875f280d2556233955a8543255401d872f0e421cb42bb857105422dec5a88b8116fa2d8c5bc8ed708ce42447cb42a198da54dc83a82a11f8a3ba4b1a8d8313823084694906d2132119c83088d2a133102c59d50919366317cb4c50758b4654dc1508fc520ea3ba65858b5b16723ba47e350759386360a830c31516853f1674783490f2e123414e8b189daf2e0c3cb8b7c943f54dc6c189c1184234a450f88412bee119c8384ea3a8ba2cda747cb5b0f2e2d8273bd553174d39565b6879716e525562b889549ab3248c7858d589c472d2c5af8345163925564aa803b10be213c2bb872f0e421cb43ca8e5526b2388a72acc6d2a6e388418a8b4716762d2c59c8b432d1a522a4aac5710076217c427857710a61c843ea87b90f2a217ca9b872f0e5a255420c85fd03421aa42ed8e2318da388418a8b092b7a2ce2636d537168a2ea46368bac9c471e545a88b6316f25a6423385c31381388646987f7184224a46accd832bb933865a78345161932f6246875f1d1d326e3c78ea298db2e7c5b58b590ebe318e2339572987b03e41b583548bdb2ffc2f687832c81308e069917c980f03f406692cc97df0c545ef45318a624d5a5efc60125692f3618a83c126ae0fdc93f4add962e2c6435a936b160d2b362a584fe95632ea44e28b1894d72df460b8afe94cf2e5c0df8afe936310cc21a82d3030e318a4c6c50f2729220659686ad165d1f963568ec28fa71ad49b547358d6e1ae46048ecd23fe169a2fbd2031131177e24a849304cf0c54a3b412596e238cc59a403b803a0494391826717562d742ef85f7176e1cd431e86650cae3f7c2b88b7f173214dc5b78e1f0c0200ec44089868e6b007409285df0bee099c39a87d3131a1eac3b989b08fa70494133801d0bbe16f439ac01d0bee1f6c3e987350fca26c69f3857d0ea65bf414d95d68e6b1f6c00e85f72dfe1f922efc267024a1c8c00e87350cd2195c7ef87b90bbe1e1442d8ec91d8a2ffc30f82c513611cd61338b49024a1c8c5ae872516362eac00e85df0dfa15dc5d88b7f0d6a0d122efc267169204943918b5d0e4a2c6c5d5801d176e15dc5bf848d062a2eac14e838f07ee1ad44908bb10f5604a21c7c9c517550d16246829d938a308c7524267824a1c943918051003a0d142fb87350c7a19a433586650cae15c42ef87fb13ee3644133803b0f0e35a40a5829d082a0ec41dc925102f205f4558838f026d099e39187730a6e519413345f78f0a17da39ac125068a007439187250e6a1f944c6c03b0f96213a3f2c7db00751cd63d5877327ce15f43a996ff053615dcaeb94d5001e277c3fd894b005e27544c68937091a08b41b689ff13ee20bc6108be51b22387c0cb8ea50dee1fd435c92f5206214f445245f790b61f921a2c1250e4600741a2863d0cd219ac33286570bee1e1442d8ec91d8a2ffc30f82c50ada1fec3f789f71b22299a2fbc01d068a195c09287230cca18f42b887fb13ee364439a92128be71eac3b985f30bee5922533c7b9053b535400789df0022004c14e47358ff627e44fb8ce31b224a441328e1f0dab2dac9479706868b049436a801d068a1e147648ec517fe0b243714345803a00b409286d5003a1cd41a289d3975a23de5a58bb30cfb255c3fd4345803a049433e88f70689255e35a937091ef23dc36a89d312ad27b60cb943493a757f43c496e891ef1c9436a85770e461fec4fc83f50e6a23dc2fe8957909e25563ea87b90d4e068420c48f799c65c1c56e86b525650d162b8801d068a0492413cb3b2c66424a1a2c6d50e6a15dc39187fb13fe259426b89f717ca27e467183f50e4a4a4413283450ff627dc6c889ff184227e4671881d104233849419707056e313c01285111b0a1ad43cd87992af20da470f8e5d0c862fda39ac7ab0ee6120233ec1250e4a2f9c00e81250daa1c943ed88630fa615c439184810ff627dc5f283f50e6a0b4433e8345ad1a0da418a8351290a18041a2467d8ff627e4671929113ee36444ff8c2112ca32c494197071042207415b8c4f0eca1ad4abc867c8e6b0fd42b8801d024a1b5439287db10c61f4c39184810ff627e4671929113ee2f944ff89650aee099426b87352d1a4f741b4831506a25214300926516d51cd63fd89ff184225944fc8ce319625c1c410881d091a31b415b8c4f0eca1ad46c295790e69)) (q (ReplayFast.packedGroup 6 0xc541b38c17124234a4671892d1d4e33c48b4d21122d20e72972d3031ec942ae5ac85dd15f90206040885f10a61a442bb880f06b60fd46c7953725ca2d2c5d68b71174a2e0418a88d30fee3084494944f182e271485552e58102217c6208691101e1e546c79417070e54dca218b45173e59545d4875f25c9510ea9b906b141e28247858cbf062a38fc58454178102363ca9b906b24bf47cc9814d6396d231145b641c3861e2f7a040c57701020d6c9ca81c3173629445498acf17262d045ce8b770d5a0ff46b18b2b1baa424646a921e9ac70e24a0b41c39ac6497c848860103860f0ca28944283870e2c0e1525f86b60e1c1c481c32d1a180492f40818aee0202a65d6c7243d52f61b980d12393472490f4cb988ce3ada040c081173a2e545c986ad0d2252f465c8812a97b2ddc5a0941795f2466618a8931124219e265cc08117362e4c5b38b95173a17745aa8cb9172a1ab45cd8b670bba2d542338b4107fa0f0418a9198a72b5954a0b52f5a72a4192848d09116762da45b18b25061e0ff435690af1a9142465a68b73174e2cdc18786011c2e1ab4981408181022eb45d796552d165c1c5048ca51a924bd2040c5770102358e5a58ba5177654ec1c1c6ad05730ae483240818d220e0cb4693592a521804303860516e619041e093b50ed6204c5228ac300c225dc44e891116e64d6432090651446222451089ab143a36541fe9667096217746b18af3048a06fc34584370ab6020418143838d22204c0e185dd21220e0c5a650918d3e4242a27c6ad11a630642338d4f2a121b2c3ca944ea93702ec0b880e8a91b172444a5481837e102c49e89a9143a487421c8d050d1a40b45eb83bd077e0b642ac8bf6a8ef307419f5451a8a228f455d8b3d169a2d2c5a18641289a580441f8d49141e1e8c2038fd91b2a4ac48dd93259d9a169a0e1d451264a070c1c150ffa1fe2eec5828b3728cf0c3c57450ffa0ea0c3ca329466a0eb2c9c84c8b348d3f1a7c87f9074a8a3514459d5473ac02354433a5471977658d4ae35467aa763bbc5815465a6065802a2ccb05214a2cda92fcb7116e60fdc5868af3104e346c92f438387062eea0e1c1c3170254eca1dd43b1605070e20593a919e2190450a8af51112070aa28cb7116e642645b15325947a2aec9928b3ca8332e4c5ce8b1327162e5aa0bcb45175a2ebca9c93a8a64b2d345a58b43254b51346d04383974e0e0c67850998c824ea26b1cb7116e62c345b18d6315e5424684c8b4289b30f0426c504596762da45b186ad19c123965c98b9d16562c4c4728b969a032e4c5a08b550d5a4242348c571054300ec1508d0110b2411401d872f0d2127ae5978b25165a27ac591498193022be2348d325054200ec6808be310b2214c17c872d09960144348862108324a940d0857f01da505c40595eaa82f204409785e0a7d705cc0bc8fd70bf614fc3534d0180761c846805371a35e326c9714d0180760a84680886726e134062bb803b0e5e34027d5c8891cb1340601d872d264a3eac5a28baf173e2c5c59795391a014f9e5a18b2d174e2da45c98afb27a70ff485253cda14a2bc29cad0b714354df693e8586a0df1ab48374fab854200ec4328fab26e34f3430a8abd10613eae01d82a110ca4c947d5925a9f8b2c2c5238b229f571ab4ad58fc5078617f459e8b391682427c246864106923eaa985cb3716c24c2c58f4fc5ab560f0c59e8b3b16723f145a0532580760a8498bc8652a022ffca5f530da97a20d297ac57716f54b660fd89b08df72cec59286fb161941be187906ea5ab003c4c952cd941e4a5a959c46719814a9e5a58b7117762e6c5818b35253758d48524125824a2c0a94acb7313022c126accf0b1ab25a62942c40b21353e3e2338b608fc70b0c1628342873f003c3f14383941e1ab41c142a18ae20e7c5d6803b0542363c7c7803b0e422ebc397927f965e2b5c54d8a59162e2d14b4596bf06e25b3a7c7c03b0e420e7c5cf872d16b22dac23382a11b1e2ebc3978b17168a3e3c4358577081613546ed51f18b0e3544b8351999982235466b4ddb968a0c545bd8afd06d603e46ed937c9f1f0e7c5d682a10aee2dac01d872d16b22e546c78baf0e422e7c2339539016e3e3c4bc439f80761c841508d8f073e2d343968b610e5e15dc5c1848d174e1ab414e8b1e873f0e7c01d8721174a1ab4396872f0aee45f67118b80873f15c41cf514d9a3627126b1c64117f129f607283890baa29f2525cf0f06ad0e7e01d872d1ac615dc390872f073e295454b8b5715a62da45a18b1514962cb418783c72c6e0dc490f8fd9122e2354231832d22b61adc9424a4b8e422de43968b57091a1cbc58a886b081608b41cb84d515f50e5e73580f906d60e5c4c7439f80761cb41508d630aee1c8439786ad14960e7c51e8abb167a2c2459d8a7f16722c84953848d08ce4eec1b883d11e0e46b49e386092dd90e7e356872f0e5a0e7c58592951646224e4898a6e873f1cbc8a683c10d5a21ac39b846722d647cc1cf88d52a12176c5078555112658028b5cb0f164e0dc41878f08a29b29145618a87161a2c94537837107fa5b3a525c03b1ac61ab439685770e5e01445258b3d16122cec59c822d0856123423392eb0dea2bbc07789c10712176c0998cb11d3d292e01d872f1ac61cb42bb86ad14965774b2d892094971ab45258b0f158e) (q (ReplayFast.packedGroup 6 0x2cc2836caed160a28c45398aaf15fe511490f4fd1948a2b0c5438b73164a0fdc57980f91fa13e364358a5e981b21ac34888258c2231047c0880f0f72175c2ed8419071a15fc2be94f3011503ae04080eb16962eb45cd8b81104a2eeca9d963520ca426c50e8b5f124636542d38493092a2b8c5538a65062a3e547c68b0306b643a2412c08101d6209462087b90f6e0fb47e5482581d62dc45c08bad17362a9c5328b4b01021b0459a830f104a2eeca9d963520ca287450d90bf1b2a2354496860300ca1adc35c8efd0166464a412c0810d2203ac5d68b9b16962cd41dd8b8116e2363c7c0885f1766214c40786b521a20fd41ad8913218a3df458181f10afa177462340eb904a59545b59395168a0204348885f01d6203c597835b25d12096aad8825181a020434895132ae62d0459e8b4d0c8241b463991f8aae71a440408c0d2ab62094a89928527fe0c54ab955138ee61b7436f95cb0436084ca3d53ff8c0233c450795131fb21dcc9ff80b6aab7303441280810d22556aab9cb9d20da2e5c9328a1aaab7556c5a08b3d169a2ce4ab5c4032135556e1e1928528a255563b986dd0dbe572c10b820d28f54a165b38b6316e64a145a74825981a1a444128ad99f02217c56c40eb8d22217c68180ea904b47cc412968d1642363caa8cb471c2e552e35a9302904b303404080eb078247cc3488d8f1882217c3dc87b710a6203c20c838b034e15fc2be8dfd0116311c108830b0fe61d743c38fd70bfa209450795479246235435a8ab0aa87084c62354f9aca6041c3ac54cb86ba0c3cb008f3f141e18fca664fdb8716203a606c0810d223f6ca6594f9181a2d04b468b4d2a632cf4a93c6412a474ce46cd4c0d8d22532c606869101023f6ca6594f927be548c5bb8b9d07820fdc8cc8ddb062a1ad44918b970ee63eeaa91d5230ee61b7436f846f042618042bf933913ce368400d55238c0233c4a89c315289d53e6a7c8c0d8bba3032a7ccc6d1675532e7ed94cb29cf2d04b468b3d169a3d84b0054cb9fb6020434883c321fe177444a5451a3e60f04a27881f2c021804aa28b9d07ee1ad446a873aa89f283c5048ca520da2ed4a22c6b511a943fe91893df21fe3754a2250ff8c0243fc3b986dd08ae5aeaa22c3c114a22a4c5678b2b29ce2e7287fc6012c0243fc50486b5194a58fc5da53df95f22bd458290998c024262918cb6716c62dcc5928af307fa48c487a8d48a62b0e2487452e99aa64414b5d52dbaad2215a93fc38b21d131b61fb8af306ce31b24bec5fd12f93f6e040869118823e0442f87b90f6e177442983f501d62cec5a08b3d28f22bbc1f690c5164103ae42f885307ea0204348880f06b631043dc84190342069c63680eb07db217c3488c410f72363c2c982410afe15f4045821318a255ac0f740eb87da0f041c6857f0afa03ac045820d18a21b7c37081830eba115c2fe8fdb104946de663858698db2d9c5b18af3241204ae68d8dda810315dc6368b7117022d2c040869124fe2e045d28bad10d604ac5af83151be31ab48db412b90d6175c40b812b1be149fe6368bad174a2d2c040869110c2203c40685db2a4e2c0a7e8c31506ba532a054c315078e02a27d8c923062a3f9c46a839b031e29b411894449d4f4d5c504892b07820fdc5e6839b015e4f7a749c3c1103e283c4918dda9cdb0f0418794bc9bb70c541b38e929a5b21844064d138906155426e4cd7965e2c5c57e8e5316b131b6040886b0d2231b42e0880c98db0204a288ea706b61a446368b4516861ab466b85db07120e2c0958b2123e62c246968b3899af2cf45a2886b0d222bbc66b8b390bae15ac6f886a90c2231042de81a10f7251e266bc467091a10ac7358b09130e0e1c6588e4f164131b604094511d4e0d6c43586911a262e7c5bd83c107ee0c546ed8cd7182e2bf41c4838b025649fc5d78d8f18d9335e1e089211246338c4988e6d1b1e2ebc66b881e9bb70d6c2eb85db16b22bf423392db165e0e1c6ed8b169a270204a28835b0d22344c52a8a9715a62de41fb83151f2e3ec41c4838b02562cb458a8b57138a1234491829d243e54dc6c78ba69f630d6c5bc8f9715f603e460b8921124e24c447195370b56363c2468df116ad3e5e2eb85db16ae2bec2469315182d344e04094511d4e1a443568d131fa20f047cb8389071604ac8b58b509f2f0c541fb83c115162b1c524886b0d222bd49748b5108ce3ec45c194bd1f2e2c9c1c38b0ea5d321ac2b58df10d52184462085bd03421ee4a6a4fd18d5a3a9c43586911fa20e241c591f3126224844e0812b289e5772095c86b0ad6378c350812b25d21394225962a9fa31ab41ad886b0d223e046f8952329f137c6435856b0d521a840bd95fd0396024c0488fd10fe61fc43bc87c89a271ab404094511d4e21ac33d86910bae176ca7c953114922b1c5458df107820c541fb8fb11a26544ca5e8387164d3ec618a84670d5a31047d88cc0aa6321ac2eb85db29f21ab41ad95272a47344c2059522aa4f0d6c30883f52a470c54a90c6ad1d613a9e59d886b0d22203433d85d70b82176c7534e5386ee394aa89cdf122722c3aa7cc315299d53d635692de9a272d845c18b05091a344aa73c3fd2979533e3568af115ea46de8db944ea8a302043489416a8874664593541790d6203a753cb6b148a2b0c5b48af307ee2d3c5b186ad0782) (ReplayFast.packedGroup 6 0xdd43ff89f91a2e34bc72581f1179233cc5d786ad0dbe2e9a4faca6115462eac5b78b9916fe2ccc5dc9689061e0eec1fe9065143a286c5108d9511aa24b44d58e490d6e1ae4ae4915d031e474c85a494d90de020434889f5147a2aec5a28b49167629fc5a08b3d168e2c846eb837513f227fc4fb8d29196234bc6108ca517ca36447178b4d10b647cc8ac91ef1e0a2d0c3c291af106217f45ff858705922532782c6b52146526463b8e41114239e63cd82312acd38be320900493eb21bc0408e2f288e02044fa8b2f16621ad48f9937a93eb27d41ba87ff13ee329473c83fd20ca583cb1f4e7981021a441878ec32b5e54dc601c85b214927d60408bab16662ec418786b51262286c4fa9121177127d60408b330d22216c1ae8bab17621ad4599830f16fe24c44c3936b122624e41dd8adf154629841968f7d22b2033460195fb0bfa27d49498ba293eb17fc18783bb065a03348ac8f7d14de080c0fd91111c82242c5f989f5092619fc2d34c0383e22b7c551845718062e8c3c286e49c5f02047824d7baaca2f22437c08128fa45ec39b8e79021a02047178d7b17322e6c5288a93159e2e545958dd506ea0f0461593531d8627e435b8ce31a5e385c6b38e4b065a182415a80cd23ae21ba86ec7732dfd35ee6bd8b33166a1804ac74d7b8e6e1a4418783bb2a960dd43ff90dd13f22eb45328aa715c634a46588d2f1c960cb48ac81f1019a55546bd8ba4aaab428ca4c912921d9552e187869117562edc30093e12d76283c22b88d50d5a45b45d14e2f96de2dc45228ac316ce2c941ba83c11bae0c3c82189f919c634bc4968e1724ba0cac1968605056a21f472088cf116a23f471780d7296702bc144517b810245eca3ecb4916965a3471c8b20a2f70204782917b288f59e45cc517ba2f62cbc59a8b310c021ad49f5d25f2c014f368f988d4a2f70c3c8bd837521ba2eb4a598bb2a2f70c3c5d58bb71762552c9f04f0596de2dac592908116d939e60408f051cf240ee6368b709e0b2d2459d903b2d1a2bbc7828b209cf345ec5cc8b9b1656375473c8af8a2f745ec9e68b33166a3ad430096aaa79b0c3c9e6517b96022c0c8bd8aeca79b2ba41dd9369176d4dee9b68b32a5c35a6c5aa93cd16454a563bd902b0dbd473ea9b8930a02b0864a9f4e0b96c6376c5794de597062d34582831525be376a075cb45168203ac59e4c07943a3f64a3b48e584361b7a29fc4672bb9020604086910a7e136e432909f0c2a40544728865213e1dd44198bff262e185480a82c50fd61ebc3f982c9101e20341c684db04e217b4121453f81024c5c432853f0c2a3b3c4188e0b27d6349a566c865214914fe04088650d22301c29f901511cb1774406478b902a2394a9b85dd102e0d6c8f98de5147a2aec5a28a7f167a2d343208403223d14fe4328831106a349c3c5857d02e6203c2fd8fd707162b3404a853f29b5405630f862117fe349c41982c51a31379640a83c291cb23945ca4c078aee301a68cc7f320a215b2603c081262e47cc60388650d224054b5e90a5262e21946f28d19078537964328831106a349c3c5857d02e6203c406847f0bf63f5c2f08de50a8e14fc13484e09a3354dc2fe862117fe349c18488330fd641441dc82c90f2a1f2417b826f06b6473c5938b2b15da2cdc3208d18a39f4a548578840a02b2d0459e8b4d28fa2bba710cb6716c62c94579922f1a364122603c08117c6216442982f90832301c0d0861514c63b22603c081262e1bf4265869110b22034407835b17c6214c17c83f50f2a1fe420c8185214a301c1ad838b0bba40547108b4516862c84584842508ce2ce2852cc9b0f0a36aa710d53723e642945978e21164d4296a9b91f326d61fdc489892926f63884b5f5015a08a2daa603d1f30bc251bca9b8c0516762d0459e8b21218a2bba602d2e1180a3fbca2383bb202a2bec57c8af5155e301c9b588d512f224e4489892f21464d8c73991cf1df940561dd90a507da2dda7f7d01516c502062bb8080805333c40148fee9fa33f445b95467938a2c4a9f6cb47169a2d14ad184032d9628ba7e8cb3717762d345ce946716093e3670a8af89817146c36e482584264fb21f6c0d106c2302a075cb470c82438a040c0810d2203ac1f6882517022eb44358f8d2b3e2d7c58195a308562c72412c0eb10d60fb459a8b8116e22eb40408691104a3e347e892e9aaaa48e27e8c35d16960eec5d98fd10d6a2c0c7118c0d8bb64ba2412c86b10490fb604080eb181a0fb4348886b1f1a544cacf95a32b7e3566ad181a5154a4b444918d59062a57c2ad1c219070e4fb26accaa525a2248caa38ab10fea1e5c6ac52d187fa0f0449e8a0f143a10cc9ab884105fa1d74968559f8bb60e2440b43ed8c22218442782f907da1062accc0d11fb2245c7279105066555ce36f81f11e39511635395cf0bf530360758c0d010148e63b986dd0dbe572c91c4fd1861e38544898917197e1ad45da958d2de530363488c0d1f1a21ac8f994451fa22d1452c8a9b15ae2dac5978baf07820fdca5e8afd2ab7176c4065445a3e62d8c59e8a49158e2a2c5938b8307820fdca5e835d243e2bd449185db26f64ba61c588169cdb0ff4736519386ba0d9c5764fd190d6203c406835b0bb60e34aaa91f31fa243a659d8b4d1642294c5774fd187823f441fb906d1bb6248469792651c2a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c58b4465801e004c2324da590be1ee442841ad8bba012c399908f0cee06b40d19016980b003c009801113a91e2e1fb911e8aaf0eec6f044af87163fe2232c01113e503ae24084af0c7a0c7c2ab8b3d16962cec5a08865159a2d0c60280eb15de1e2c8fc8b39130e119c7768d2908c903ae5a08b3b169a219418f8eef0bfa427c8f980ea980b2d0c5a586690cd651e4a7583f5218a2bbc8768fdb1672119cb66478b959a1cb426d878a93031dccabd4557890212bc31e831f0aae0f0c4c08fdb148f4bd45dd4981861e37948578d9a923751c45cd45578902369425786690cd6217c2ab8721159a3e044078b811c4217741c58e228aaf12042578da5061e18f418f891b21da26047ed855716f224665a883bb22d5155e31e84af061e3694334866b13020c3c1dd8919152e2e4c52b8b5714aa2b4c58a937b130e262c4c7848d06e232c46978965184222241958ae51db21bd48b18e41001609242ab88a09233217c52385fd0c3e18845ff8eed0ada349c5858ec514de0b1448c87ef18424672523c31f1062427c523875d13663f14233954093032e04ac98b5e9237217c33586690c7a388442f830f077630144c085e11f022044397835b23b2246c52b8afb130e34bc70a491b9822246c7978912980b2ddca6a8af529d60fd48b349818e5a301248dc3bb061e3044489891b1b22331c4d585a72cc6125452385fd1302428c74b4a47863e20c484f875d148e2b72608c3bb061e38545378aea980b217c407835b07760c3c602936b18213016187831f26d624e48b183f7180938861878b9b16063f2c1dd91670f723cea6d2c4af16e22b345b1863d1b4a38845b993031e1a4192981c865063e2da41e1872f102a2d3c26d8e551a9d36966d28acd8e422b326d2cb630c7a2da471090ed169e12347ed8b0d14de36944894fdb90ca1cbc7ed50ed8e5a17747c04e21863e0fdc7104fdda37643b2257c819063e12bc59e8b3b2d1a539c7c6cb410c7a3bbc57783d10cd219ac42f94790f722144175830d2aa20d747c685f316853e367768b390e5a20543f58b090eba3f72257c63d061e12bc7c688d522f628748328b9ca09b20649ac93a917053e36187863d16e61bee8579064895f12bc334866b063e1bec42f87ab10a23e342f9830f197e45ec504891305aa2e4c5ea8a6f05d61d745898fbb8e5e1faa7c6c3c1061e32fc8bd8c1192263e3237dc85f0f562144636841905d61bec2f9d1770be51bee5b486fb0e5e1cb482246fb8fd61fc43ae8c35102a1bea257c31f095e514440c830f289e0c7cb0093dd0c7a438c5b944af8c7a217c25787211f020c3c40c831f1f7630449ac946498230f041878cbf22f633a4489848d1c2a30427ddc721101e2d8c636917707163382437c49319d112be1878819260641aa240c86f01022eac24084af0d5a3eea257c86f090202042578fbba9722e8a257c86f090202045a48b7f16de2eac15084ae99e70ff45dc44af8c2a0eec18788691be232fc5ae89130ad6385435085d9160112060408fbb176e02045d586b517621ae435b86ad01022e8c5a4886f16fe2dbc5d58aa315be2984150877309022ee48d68cf31fb2245c257904d01a6182c2c4504d87760c3ca5e86091bfe46ec9d487a30c9632da257c77301022d24150886f09022ee4679891716de2b7c5308aa31cda2c0486e830f063e0a8c57294d7163612bc97485d90ad64132a5ece4111322fcc47380cd065a0cc41b8820689031dcc43187ab10aa1fa43a884810ad6572a7ddc081176e02045a483bb16de2dfc1878cbf1412207c3ae88d510de2eac18f94bd17720ff47dd95b2a97b0eec1878cbf141233c42fe89131c2a2c0449889870cf62a8c56f883b297a2d7470f8931130e12342d5819711a6308463b8cdb0dea0b8ca1a54bd8ad61764a8e486f863e21ba8decbf5222246f27d8c40b1f613a9e0118ea6a1cf0084873549987a252f244bc79f112d521e3b9964887db0c341f64abd8fb62af2a37c72328dd350e3ba8ec88beb1eec2fa8cbb1a86213c3379486a92b21a4a808a4f297d52463dd8861109e195c3308851035e521e043870b01120bc43ad957b0a3651b2a3ec35301fe03f4a8a4ea7862a3a9a35fc3730d7d4586a079160a27714f489d41b7a18206da340c09d0d01439e86090e6a233430488c50ada75e42b2379c0350de54ec604f93b0a2cf0dcc8b3494f806e253aa23c7f52c2d38a60378e28a35b12548d649fda75e27f2131ca9304c52af60318abca73b01cca485381845a521a9bdc603273937be0398deea6cf1ad4a8153538e2e5252745c30d1d154cbe1879646a64b168ca5752e5872a5af2927c65726cd140e28195a4a3af140c9c0484d909a5372226c44d265d018e1668062a2f70c3c30092e487f70fec0dc934aa243027404f843a97931dec36f468183721a04992494d8c8606e434348ad91c622b42d3863f09dd21be040869110de253437e8775179228f455d8b4516922cec5a08b3d16422d346eb864106ea27e44fb8a011a5232c46978ca51b2226ac72485a722ba1254782912106220c4c6a484071d99448653f8abb147a1cdc40c80fb16861b7c36e81f108ae0cac86ad24f0b0d03eeaaa9499000603ec8c24f05880a1e8c4234bc9810221bc4a686fd0eea1a444fa8bc916562e741ba87ff1a2e33ca5e4cbc9164e2cdc32090d49793) (ReplayFast.packedGroup 6 0x2ac46368b7d1c425352636c85f0e42340c6368e2110922bfa636c84927092ac635687f52a6e2e9458a92f90f562714094892093eb22045988e2123d50d162408345165e2d145bd8b6b172a020431e93170df62eb21a2c481068a17ce5908b3d16762d0455d8a3d010218f498b8b4b2d1a3b9457785f3169a366ca268b430e4254c22f9c63d0cd219ac42f94791b4a1ee417590ed1e762ce47768b42868b12041a285f2909b2bec424cedd1df2376a3c5ccb119c63b9ca3b46fb8c0233c45078a131fb2365446a89ab19ee02dc2c4926926e60c7418d915d0d0e2fcc0df869f915e0352298c94d1d9914560df91e8868b020431e83450a2a4c5c59b884910e5145620c863d0a2a14c41c485578e5a403a298d2e50a622e0434f8b9a8a63413418a85568a2b14545c0943b177514569ef8ef32099106659b8b2b166a180483a4345810218f4334866b068a4c5c51c8ab714f62c9c8f58da507ea47cc779911f15da0d947ed8b06868b217c040866b0cd218f437d85930a2a106442f859315b21c845bc8b15068a2d5a20cc08110be164c31e90ed0e5a203c1ad841917022c7458193b713891066334866b10be20ec31e84191b4a54cc007801107ee252c017893713ea535220cc84d08320bac298875d0fd5145642f878b22fa1b04680860115621eac428841905d60bc428a875d17dd2ac6360906b141e248c558948b2bb91e2e42f872d101e0d6c3c587ab10a20fd420c82eb0fd61d742988b8114ca2b8c55389f5862a447a3c5c9f5170229945718aa7062a1e2a4fac6c120d6283c18a95468df72cac59a860127d517ce2408b250be64c5c0d6c08116e22dcc31e9065143a248c63689c5161a06b494245f38be64c5c5b845f396c6217c2c98c6d21da3382240c0eb090217cc32b8b4916de2eac31e86fb0d5a1adc35c8ba329722ee41fe83bb061e2a8c56f8a61176e4ed49d490650a26182c50e8a1b122e338c496921129791bee97a8bb88be703ac5d586fb0d6a2ec43568ba316922dbc5bf84810c7a0c7c4fa8fdf0be61decb188bff1a8517ce5cc8b490be62eda3aacbe51b2247bc9c185a7045e3b3237dc0eb16fe2d242408bab061e2a8c56f8a610c7a0d743c541e58eaa53aa075c4810c7a03ac32c86550cae1bec0f28b4528f21ab435a8b43168e0c7c422c8451c45374e6f08b0483cb079430a8867159a427ca9b41e58fea195c32a86590cf618f40f28dd314b22b5c4ef8baf175a0b44b4593a9276a210c304860b1436338c49692112a3222744828a6c9ba718f432b831f0d5a1ad46e98e239c463cfc39092e92b1a2df474b8b5a9e7f58dc5bc8b571d2f5acc4214e23974e2ed439092e89ba718f432b86550cb2175c35a86ad063e21ac3968817148e374c711875d0ee64ed45d94e238bae21ac39688170ad6253c3f986df00220b0c130821c9ba70d6c35687f5174a2b4c52a92d112461bce3799340948f537c5d38bb5108b1dcc4a746fb890203ac32b863d0df6388c5a246fb890203ac32b86550cb218f437d8b3d108a51e2468d685143921165a68b3b063e211430a8867106220d416683eb02f2234459c875d16762b343ba8b4306924cca468c8671ba521161688abb147a29fc5a588451672123470f8ce9235a261c6ca8311062632c450e84631086401420388ab179e25bc60484ef08b22342424d3cd143921165a5831f129e1d7492f8bd48df7120407586570c7a1bec4338615106a0c7c41882cd07d605e43ae830f159a1dd45238dd3108a2e0c5a88b791dae0ff423388492ab22872422c8d71262238c50d8e1f16c23a3c422455791ae24c44718a1b1c3e155a6e9c5d725ad291e1878b731caa4fea37dc48101d6195c32a86590c7a0c3c52386fb17052a5670a8b04948f0c3c52388d7197e24c44718a091436387c9ab967f0eba155c4a7c86b0e5a15ac6e94557a0ca2d8226dce1515f5111e1838fba83cb0c3c5618a4516e62dc41dd93a907fa4ed483285131436338c496916881d7120431e80eb0fea136c54d8b9516d629645bd8b450aae0eec51d8baf2d1641949bd8a1d143636544968e490b4e0e741cd844723a6063c0f290b48aaf136c5bd8b6b0c7a2eb49478b95168a296470b8a0f1e7e17cc7ec8d950b4e14b485444db8aae1ab418f84db16862b34a738b4a9237041c3a9469f9776426c5af44db8aae1ad435687f5063e1a7c566953724b61cbc26d469f863e253c1e1872f123606b434f92e9289e2ecc9f08b968d3f2e945d395290d3e2e4a48dc31f27ce43fc48d494f96762d8c5b38b73078648c41fe81ad21362d3a2f9c31f0c025804b5d8f3f141e00947ec8d95129e169a2abce970cd619a431e8a3b0aae2d2cb468f8d1679155e42f86b50d5a1fd42ab85f30f7236941758f3b174a2e4c54a8b789e771c848bb8ea78fe230d661a87ea952b180418f83c107ea1ae435b86ad0fea54dc54b8a5515a655ec1ae94cb0eba4decb5d8a951aa6142475345f390be003c009801113c217cc4c94a3b90be2b34a9b87ab213e1dd4b0188508aaf3cbc51d8557170128ee1e08a3b1c422bec5748b928aaf155c5814f2f85aa4e145748fca9d2f19ac33486ad2aca2da42328e2193023692075c48101d62d1431e8e211c474bd45d74e2196f619ac33489df168a0eec1878b6b172a45ec5d68b6b1b4a0fd4862835d15fa2b347ed90ed173e)) (q (ReplayFast.packedGroup 6 0x2b3c5ce8acd17361bce186835d0de6388a6c2cacd1fb233dc6ca89231b0a3cbe5718bbb2a763cba6c2c7291e163f6430080b708ae49fc8b68e17141232946e68b611b0a2ed27fcce611ece1a045668ff917362e745298af89ff33f647748d95228a0192774c6010cea3ba45824f679cc21a043fc81ad10b23d9c7f1cc3b10be16f48f58fc58cd63eee20b88529ecf3d9c7d8c85f095d3d9e48b88c31f1a0f447b38af91f4f0c3470a4f8d960603441b98c5c9ecf1ca47ec8675016e115c8b68aff0d6a5a12730c6810ff206b47308b6a9ec72c341b896332e013d4e671929690b3216464dd1af19365282730cb2516ce3cec5b9813d1e762b345b883d10e42245c7308e551e7f1dccab94e6196ce2b345b88f3b16e6373450d8ce31c2e181481a8bd511463c2c48b864107a22b0c52286c1072a398415a8f1c9cc32274030890513ae25bc3b686b51f4a2b44b2292c50926398279dcc3b10be16f468084650cd6214a00dc57f00351a2e0dc868a9e5f169c24a84931e470c34201835d28f93c1601b8033006a4baa779cf2310613ba670b8cc51b993b9e20b88ee9d9338844778537073d23be0a7900d11dd388620a954d082e004c96a48958bba1ccc44a4d5989f21f0462695969a0310549294c2398463c72340c7f9035a1a04113c865044e4f3a422c4f90f5a15f4626808e8d0321143408ab714722cbc5938b2516562cb459a92a5166d1a064228681174a2eb43568d0117751a064228d590d0229245638a8b16f62de443ac6ad1c451a0671088451ab21a045c9952b2a523bbc70b8afb141e284c7ec8d95135602dc52b85a70d0a115c39685dd1a251a063408b952caa385c5078a091fb24ac46528cfd016e46ec6a48467080a21d2340c6ad0d0229445498acf1c453a6e421883f07ea1e548454e23861a100c1ae90908d0319043008e17141e28245098fd91b2a4ac465289ab133e46ec78286850d021a1a710c8451ab22dac5b486ad16c62d9c18690af1b4135665d78ba70d5a35626f2cb73173a18048c78ae715563f6448b95351bc3308c1954d5996e62e7430089939c2e5a1450748458ff206b461d885f0b7a211431e866b295a47ac7e5800f13be119400894d513260c34aef8eed1e5e43b4602484590be30ec429841723d621147e54d4396e62e745dd90730c020c3495a48758c82180470b8a0f14263f646ca89ab214602dc67b9269218221d48fb4a1f96c62dac5b48e55169e100c50f4d0197022eb45328aa715c654ec201835d061a447a670cfcb001e277c232801300220b54a6a8993126e252c9524a4789f60a6c045494f96c62d9c5b88b731ea63682422c85f1876214c6c7954d082e54dc0078013061a264c4f095df0ebe4ad22f9c5f31642020432b894f0caa1c84422951327d9253e04086571676195431e9317168a2d0c3568b4d157628f459e8a7f1696211459c8e1f1dda261c6ca86091f7e338c50e921b11935bac42148458e5a291a2f9c845119234042f980810cae2ebc31e8bad276a1d7432c865513be21ac3908ce1129e567c39b8d589a03219c9b845f38be61ad4670c0810cae195443587212b3e291ca898d59176517ce040863d057217ca5dec729195d291e43585d70ad6205c9f193f88be7020432b86550cb217cc35a8bb50d821c8452395128be7020432b8b830c7a17ca512c5d7144927d61c38729291117ce43587212b3e17ca464c8450102195c31e88c9175e27d45d6861510ce4f24a9b82b893eb2dac5cf80810cae2ebc32c865513be2b5c52c8a9b0c7a4ea49da86090c161d743af876b1c822ea4982857d011a02ac99189f49193211498b80810cae2ef431e8ce10fea1ab45d28ba715a629541e093a9276a0ff483286090c16287450d8ce3125a484472088c911fa3ec2670c0810cae18f415c886b1bca0c54acf89310e5e24847b34bbda62e020432c865508ca195c5b9863d16e23ba49da886b0f5e1d74223894f2089211604086570caa196431e8b2f23d62ef435686b5110221145984bbd8102195c59b863d05710a863008cb119c63e9c05b41ad835a12045a482a116662dfc5dc801d2d122eac8d683fd2d6a419450d8a1d124636542d3849307fa2eac56f8a61071e0c547ca947d16362c041ad804b0d922a245d146c98432209412142a1835a12045998bab16fe1b2435686b517462ec4150877b2056543c94a42a197561ab45d18b9916922dbc5db8601000e33c431e8a0f05423f6449180b7071e115c5de8b1a848709dc13982e9048531b60df83671bb63a6c79b46c9835a120459986c9176e2ac642d950117fe28ee9868ec88d9306b43648b6e93eb41845a245f39de62c1220cc5dd15f506b624081ad165e2dec5b58b95168a020431e9317251e2eb49ca8cf110be47c45078a13142a164c7ec8d951356222458b83f70b12169c342836517d62f149b283458a5a439a0d6c4810be60d1424081ac800f1ae435b86ad078218044108a0f14263f646ca89ab016e33dc2c48e1f24d216a434280ad26ca001a0d6c0810c7a27d420c9317035a28ec8268b8094771ab451d87210d6a1fd455892c118da2e747b18b1298db4b9439093ff14ca2b8c5538bbb163a41948d68365299a2872558c75d0ee62ecc9da8bb494772e945d39227172510665928419159a22024fac6b5010218f4334866b147627d442f85930d6a) (ReplayFast.packedGroup 6 0x254e5d38ba52a5633e457d44d1829a048498b88452a6e27bc2688b6b148a2b0c5b38b6916e639545b68b710c8237343af8f47143a286c3028607136e3c2c67188a31a9e207c90d8d6307722264a9f895303e22a3436849ef90be164a268c14d02424c5c42284d1173e2ebc5d48bad10b35954a9c875f288113460909317108a0e1c0a685af14a22a4c5678b93173a2e5c5cd84030f2e1d7c42095b114360c6418b8ce3103a207c6b3921b0c120ee444c857f298221dc21e84d08b5f54dc42c85af13de180440e8a0f136e3f642c480c51ee20d024f7ca65177654ec5538bb31b4256448d690e3143a286c7ec8d951146428c2d38741092613b47ba896c8b5f21642d790730c0227ba2d7ca65177654ec5718aa71766368487187630ec2287450d8a211b2a26ac2d3915d0b5d21665c98ba7174a39dc42c4531941e284c5ef8f0b13560c6418b93670a621bd2651cb9319462e924eac31910ed21160a687f9035a048498b8689108a14dc79d885f1b1e1eac2be85bd10a218f43358e21001e3f2c16a89df2bbe3bb477289d521da3cba344c29b15b254443d68011029e0ed4344925099c32eb45d28bbb1cb62c72422c57f0ff206b40909317029a211256cc7af05325442268c9e7011a023c26848458afa21144f3808d09a3022c670414d8ff206b4090814d0e4230ec42f8ad90b7a1344566857d134227c403a84ff04260044afa814b0cd617ea4d0c7871fd5134642f87211f0215f482687ab09a2521a3a6c213050105363fc81ad024205343a68721134133e63008ee493432b344d080190426314403895f507be052ca3083b1052a107c04984ff2ae1268656689a113e12b36037821b18a127c6928807502963c0a4d0c7870dba27c4566878713412b3623890d893e311c4b8449ef905236824d0c6dd08e215fc4f889ef2bbe549a42ccdcd0c0220a63c58a1a8e9b1fe40d681210e4241343b993450dbe084c41482510afa1d32414c47308e215fc4f789e713aa55ac4d0478f871249449f8833f0436038403a414da6e20f8442c812d029a20a4310970b2d8105361f08d6b19d61e3c3c8814b28c233e49618295083e06bc0498fd6825b1decb8586e3029a1b7a090c7f9035a048409686e99876217c2de8fc529a91a0634084171ab25352340c53700da23bca6a412d82422c9c5bd868117063ba49ac8b811c2e0f445078917025a3b5c3908f3e825b2e049ac8ccf1c2d048634087f9035a39843748b2f159a21645d6965507a220845078fd922ae1c847c08c3b10be203c2de8121025a277c33584171ff92b365ca8baf159a3d545d6490d887e161a374c6810ff206b448687950dd235e45ce8c3b10be31042de866b05a935e63ca8797172e1dcc86e93450ea21d4c6bc82d48dd31fe40d68681121a2b343ca8e611b0a3d9c7f186e90c7a3102374c30d07a218047b68d950b4e1ba446a4fb1a7d21e9a7b3c7951876217c62085bd0cd63f2a6c2ce610d0236147b38b3707a21c849ed8a0f1fb2245c05b91051e393d9e30086410e42548a7aac6410c023d526c2c7f9035a1a044868acd0f2a2eecac8877321ba4d143a887531f9635e62bf8a46921b361450e890d0ff206b46d18f6717392726964829e921b1fe40d68d791fc61fe40d686811af224346c28a0f1cc23ec41ae830d27b6123442c8b1d085608b458186f7138e27243908f811876217c47189290b7a203c70f83511f960484096863d07ea3ff27d8c7f9035a1a046bc8859121a36147308a0f27b62d7c393885f21da3cae1c6880e9af3361450e8d791cc2361450e8a0f1dd23caa7c6d3db17753ba65668680921b24343fc81ad1fc624346c28a1d1af3373459b490d8d021ca47308d85143a283c48684b11f6217847c08dcd0e523e347748d789f633ec48304f8d92f2317c7c65061959a3cae9ed8f2a9f1b2b9c534848d208a1bdc7c68e1f2dae16aa7c6c987054235e65668bba921b1fe40d686811cc236145078a1d121a35e46e6927f16c13cae5dd953b1e5535e642c927f16be33d470b490d848a3e3483080d106e606fc83a89791306317c6c888c7123a41149348d79121a046c0798049111a2fcc35c83110de2075478950759dd241847278457159a41345dd8e2f176541866e68b049f1b21648308983118e4f6c7c6506190b230ec42f8f2f0b7a19d47e28fcaa08b124c921500f911a390402381fd04b13d9e61d885f0b7a3f1416a4f2f9876217c2de8fc52709361673086811ece36145958b370e422b3459a8601014936167b389230d02403c7308f671b0a3f643408cf7208a2b346ca89231e5d41167ec8cf70c0246ec822504d8e4245b2822c3d11042282450a835d194a22248908dcd209a2c7a7b3c7f9035a3f8c3fc81ad0d0221646c28f0b1cc23d9c83090450e4243b491c94852c21418639090ed24725a1a822cfd9016e115c822504d9e164904491822d23de1bdc9c183ff1d994116390885f0b7a1b8436e9117140e35a4aa68ff982960eda7b3c7f9035a1a0442c8d851fb2398467b8f6715f22e6c390837307a256627b3c85911863e347858fd90c0219d405b91bb155e2bac22b87211876217c920916d0b7a2bfc9c286b526ce0614ac24d859b2a39843408f671b0a2cac59b8acd0c822cd470f86011b9a2c8c510927f13563b8c5764d859ece1a044918e611ff23614807ca511526))) (q (q (ReplayFast.packedGroup 6 0x1cbc606804f028e18f432a8659046a0c1c1308387102e09d434782f70fe10986090886b0e5e30340a3863d0caa196411a8307009e09844f187f10d1e2032130c3070e5e3c44435880d0d1e09843f84235a9aa30144ef94df08063a5a0a3c12110d61cbc606804f028e0c1c223838704ea08d4ac54447828e0c1c048812110d61cbc606804f09a23c4423e83f513c6543422387f1205209c413a855503e20b2c1ad95fd00ea1e4c0a586d7077220343138baf16e62d845d38b3708ce1ab4506447d828e048478885f3029611f466791f1075d11f6183812110d61cbc606804f08f917ce8f883b688fb111c130c091012a0bcc7de83b7075e5b7c1384147824221ac2c9812110d61cbc6068f11028e107c86e85632122185cafe830920a20b0466783ae828f1cbc090886b0126053c2f981a1028e1f24130826b0d4e1fa43f882c72bf909ae2b48697225d09863978c66828f04842f981a107ea053c435872f181a134478881470ef240fcafe8e290d4a1b5c2aa83b9101e0d6c56b4147824217cc2be812110d61cbc60684d11e222034407835b028e0c24130825f2bfa15fcb6a95d7148e07ba0a3c1210afa11f413583f5029e21ac3f587f30aaa1a5caeb8147076a0ee456bc62716e62e0c8ab8b368c4f35543138b6b148a2b0c5438b6910ea2c92313c62714922b1c5458b271e7e2bd2313cad7061a2bb45918b2f165a03e424684670c4d2b5e6e88a5915362b5c597949915f937464358f972a42533a6aacb8116e22cd41f68b028be7053c049886b0e5e30342bf88ef02121f240d8880d0d361a74ac3912f0a361fa2268c12110d61c842f986550cb213446e991af233a37444f182eb05e235543f5878928c137466fa814b293635a46f780750ad237446aa4df587620edc92882e71aa9374e8cb812098ab006488b44d1824217cc32c86550e423c444358c0d009e1b2486e83071aaa45ec0a5916b02423c442f986590caa21ac3908c0d009e1b2486e8df5060e18f46e98c5513c6543422382750eba134262ac1211e2217cc4358721181a013c36486590caa43741838d5522f6052c7ca44d186b631541868aed165e2c9c2688b309f2b21ac6068f1121ba0c1c406868f275a1fc26e9cb731706374c59b4c55a28a31547ca8b2729ca2bd27cac4031f2a41b457e5145880656826fac773268917ce390812110d617cc6fa80950ac6107c2bf91ab232e424430986172bfa451479551ab8ac61c844358c0d2122185cafe8d6906124142848c6a7033a072c0bc83b09beb04842f98f111bea465c8d591af2122476630986172bfa15fc8a2509190d615fc8ec9091042647a28f8c57f052a47a62be808ca3b349441ef856924dd46bea6a8c0513be4e14215920aa357465c8cec72110d63caa8cbc72122fb21acaad4df5824237d4390886b181a013c36490dd060e35548bd861702963f5a8bdc3070e4235a403a8447042e3ef413850dd9f96535423294df287a4e126fac86b209a572c2be8df508f215a435085db288917ce390812110d6024c048880d0be643743e486170d2e35a43f445f3a09a15f447795cb1bea55c2075c0eb0be545a66ca9168a2d70ee43b751699752387c5ad515787da2c128a2c21b2c79447e0358434a20b1b8416586dca1ff0c341ae93a0a1bb053cb6a912f2b96302a4c2c38b13093bce43386151d9e3bcc1f294a10a4230e435386a12daa176c0e550d99caa2daa860ca5d153e2b6c5fb50b594aa2a5c5698bf68dab1b545d650ad8c0242b409a50afa8ce2d02856c1bf232d13665a68b73173a2d845dd84d9174d42a6397948ca1232a440a5876ea0eb5b845b44f6d8c023db23b7c76f076941863f987e905da0c2a82ecb5716b23a3c72d8b0a9e1b2104786887ea02b2dc45d28b5f08ce54f262acd9b080631527fec75f16613fae410881f27ba1d7ca944fe399c63db27b8c9770ab536365d28b5f1766316c6c6887e9edb207470b962f0ebe2cb262acaf316e22c941e88c549ecf088c0f882709e7f0c34a4c4ae9861a2ba2797c841145e58bcac84d79890635e2774cb4116ce2be459583bb1c293986590921d15d91b2639483870d91391e9708b389b0b2d34965945916e504862bb81209af3576c5684d6386ba46aa6adc35d1c8d33867a58d9a999f0b341f94a8d8b8a250e399880c921b49f47194859a25a0eba422d05d2259201e3568d5a89a303e40a6c807200904863fc81ad029a1ba40a68b7716f62d8c5c184d116fa3b5c4228b8102422de46679482824305345b1884517024d645c184d116fa2dec35a8b7715162b1c5248121080628bc50e8a1b1fb2248c7858ce3147e3aac4108d670eca1d9c1dc8899202a2c3c1168dd91a3a243443b4845a62e04822d7c403205e366c5e7912b17ea28540de83d5128514c67ec88d50b0e0c6418b93c089a305343fc81ad02421a2400dc57d003505363fc81ad029a2114268853116d23cecb708b728a6313440909317029a2114a9b87f9035a16bc61d885f0b7a3f1400780111f96277c009839f24160b544f0894b126e1d7c11686010a623dda2d7c4d1029a048498b8845151a16bc5cf8baf10b22ea22d7ca8d2a6e50642d7838912a618046708bdf103a283c50489b71fb2365465280b7214616249348461016236845738b1f160a033c8564ce18ebe41cc52e8adb25492a365dd959119c1) (ReplayFast.packedGroup 6 0x189e5bc8ba72a56169a308c7071f7a1c02075c71d0952312c07544ad895212b462345458a96151c38044d18e06153c38344ada2461c1a076c5fb1fae145c60540eb895200f4383408181d604844308e99024203ac32b80811de6218442787950c22105c20a857701da3cec2de8d8f0dd23014aa68013073e003c4ef8fcb197a2782076c12101d6195c0408ef30c2221842bb84ad0b7a1c8407685db1f0112b607581210cae02043088417082a2184427857708fa013c36491af0a9615148ec944488fb0e2462b40ed882e10541fa91eb1a023f2ca6a80ed2709111e7478b58851721ac3978c0c81d715dc075426183421aa2075c12101d608d62eb872d18cd088635a8742834b26dc83340ed87a20fb2075c1210ff203b4075414796f22d5c5cf9669162903b60908f1110d613440a380ed012208840d287af05e60be4a9b83af077249442b486130dae18f422341a5824221ac2688147044203b41688f11046a0fd417582f104c22b6414585690fba4944a3082a32c4607c423e81a52a6e1d3c82e8a1f18b626cc4dd8c19194a364466389671422210cb718d070c96359c9348cf709ae118c5fb447daa6e2dc45d68bbb163a08b46c6428b82423c44076822109a2051c435823515b2538c3ae92ef051611f431e84ad0c4e0ee40d2cbaf16e62d845d381a50712201a313c74f20ba287c23395592d9111f617883b3283e1dbc54882cb2bfa1a84353819d8bb606721d9d251074e018c28d85fa85172eecac8847c84c340a43f5925128c2507c03783b2846b048411a83b924a215a4145863d04c254dc223c447095b12b45b98b61174e32e45da44ad8e9e417450f84672dc6366c75b91691439111e5c08bad17762d7cac890ee846b0ec41d7814b02a244b4548422181da051c0908f1109a208843ca87af202a232482e8a1f088e3eca110c0ed028e048478884d1046a18f425683f505ea0bc480a88c91086287450d89b71246338c11086270ea6111c82e462796d63d8c592422191921d7440f83b92b02507c110905d12aa287a2f9d011108512b611a863d01da051c0908f1109a2098480a88c920ba287c6cd84471439098614c87531ff240fa11ac0ed028e048478884d110d608d413083f505e2405446485f30fba1d4c82e8a1f0e9e111c256893d143a1dac3af87691ac6503c6838a5d153e5bb459845f391920fd4a71875d0d4a189a130c23501da051c0908f1109a215fc14587e704c24054464905d143e1d3c2238955141e26ccb718c5f2a6e47c417d823f20320ee465f8e8d288e2ea2223c9b71e162554aaf428b812221ac36b95fd05160c143f782fb00c6111a11ac0ed028e048478884d110d64054464823507ea0bac17a87eb0eba17cc313d05d095a287a2f9c57f044112b6a9b869d08ce558450e8a0f17aa3a8c4204221812202542be8779011a0884abb4235824208d42b48f1110d647c42f9814b00ea0c143f582fb199e111e80c823e84c3422c8f44235812221ac3f882eb060a57f436b40ed828e13440908f1110d6189c22380ed04c21f5411a841f0afe1b5c309861724a22164b1e42358faa024c11a87c903421a2471d857d263249440458f2d2bf9098609084d1028e03b47888627088e09842b485630fba12b420f800f00260044a6a8c0513be537c12884032b862782256d251029e12b41da8617225a5b02130c86b04c2107c2bf82750dae1fbc30986172bfa0ece165963c84c321ac13081a126321aa430986172bfa176c405857f2c7a083cabe4261829e09d41d892c9076e1fbc1ef95fd187e5b52076c1211e2213440a38627088e098407687d50f96107c04981a10f924c64b0595fc81db09840908f1109a2051c3138447202a107c0a781a101da4c641d995fd058a0aec1da40ed828e13440908f110c4e111c80a88c904c2107c0d081ab07ea01442b487dd095a17f430b95fd0d2e517c2bf905d143e1d3c07684670262558466b8a0f143a3cba34eca55152e2b4c7118b2c895b053c2bf96d5225e291c3a943b39192048443593190d521fbc2fe85db0eba1a9482e8a1f0e9e384c66b426182423c4426881470c4e111c43583b30f2a1f5411a86d70bfa405446482610f5a417450f874f08ce38244aa43b382423c442688147076609d425643b3828e053c34e830b058a0aec1d948c9975e2dcc5b08ba7166e2c7c1e88d63061a46ca256c121095a15542b1839f29aa301423289df23d61ab4233830d2a1112b6090862710d61fbc35292ef199e12b41d746d7a122176c35044ada06e30fc00c8011095a5822352ce29207d1a760a384d102423c44313857f088e21ac0a788ef0d4a0e3408481b110221a7434d95870fde146c89746a58242053c2ed81c727fa4b24afe46278c7a195432c9549001e3f2c9058011073e5354602846513be537c9dd8937005e252c3568eed1c3e3efc30489871b2a338c50e88c8888f051c26881211e2221ac2238627083e024c0a786a50f9215f434495d68d4b536c2b49251076a50ac16095fd0dae1e4a313c12110d6111cacf814709a23c442bf82750c4e08d48d7856320a21eb484892ef2bfa03a46f74627a0521fac92882510f264bbc1658a90888f051c090886b088e3caa23ecb8116e22eb45d2933316bd111e8be812084eb0c2c15d82c5075d0986905839f1cb6277a11ac09311de1f220a3c12110d6)) (q (ReplayFast.packedGroup 6 0xfcc8054ef38fc20b9c3a94ee785861fb2138c04b04e13ade38b803a95b32b647464e97956e49c455945678ace2cb21c8c063291d09be1c8826e9d270d741b48b329d1f1caca614e3b8e22441271bc1bf06ce3cda14ad251052938a6357936a9c4f143c28486849c1357145a54e0597661abc5d24567a5f2159a6fac2451e69379677396fc92371dcc48d86de9ba7086c8a8486f8d6e21ba13bc309042a09da6e8d58f175a2ecc59a90811695373602782709b2f2ea47bb8b9e8db30da43ff86d906d21ffc7f189f88db354dc36c89f89b1b0144097421184221b7a6aacbad17022d7c59a8d43891a44346eb4d1ba8121fea66bcbab197212345db8b331ed62f52668c7fb08f627e214ac011052a55341d74ccf870a5222403c7bb100e13ec2548ab5010e0bbc65d87db0ea5201e4038aad05e232ea65ece8d168d32e65d88ba30ebe2eda26ec49d09b9328e0de843498f3578c1ee82bd0769315e3e292da9887217c8644c3f8f623102611c6af1c093036334866b0025302e1e890fe95b3338ca7e4ad796ee2d047498af8948f1744685412b8256290a50fc80d101e17541c649c9861a2722506c5d5263d27261a98d1b29c126ee60b8d1b2411259eb5f8b44928717444a149558e4e31e22c8c48d045a0dac07c85911d491bfe38a86fe918b12a43084479988e445c10e807308f12166433880c90172cec59c8b43168e119ca8548078f7e1d6a3eec2270fba217c7e242f3829e105c17947dd844e020438a885f187616f437fc7b1292d1ba600c801109521f1c83e43b387662cb236bc38914e11a963e3808d093a1c020e6c20903991a7620a946a8d2b1f1425187008d1f23143a442f381220bca344cdfb0021199e7a5883e8a5f44b41da422780ca18f40408715044e17cc40580191bf6004432c8667029e06bc82083b7201a14bc1dc827903d607b43ca8707090612a4347925113421a2434e8bb513962eea347c68916e62e0c5ce8bbb12ce0a844c385a68d1320fc50d8ce311de3fac40f875d229517ce2a685510e01158e5b986d717690bce4e483b685d30bb41748702833b1a3c34a880c81d70bbc179870280cb019404080eb0e2a21ac3d985630a8a1fc43f482c72bfa1a9c350819d0bf5159e5bc904915f5136e5c18b3720922c12263c9b70da20c9c46a43b396d21f2c26d426b92aa565a075c06501021c5443583b31016005400c8dfb0022053c2bb880f101a175c2ed826b01d612a438381ed076a0edc0d0838d0d4e184c92843b390d61c54883857d0aee0eca256c2930ef21d4a1d9c80d0bae12a209fd41d0fb901960408715027e202c6fd952d0be6020438a880b1bf60064113813f07ea0e541f9814f0aee12b4263848309521a2431d86a5074a49441ee83b30a02159c18580650dfe1fb2032c3b9063e074c381879503de0cd40328a7116e62e0c5ce8bbb160a180407c878b1c6d1a9600a83b503d62a4403895f51fad18ee4d080ed042618ec0bf95e28d1300541c3820b10b1131e18f81d30e2a0e543808c4b0e0e1e540f481ed076a0ee492883df0a0231440328b73173a29a45558bb5163e2eec5d390730c020d9440f86af1396283c50a853111122404629843280cb210450e8a1b1442288c6ca8ce3135622247f5953b17362e045328ae3154e2dc458e806522ba169c1b2843301fa0bfc18091611c82123c5f944ad901604fc11380810e2a0fcc2bb81a10356053c2f98dfb00320fd434483b504f20a3c0f581ed0e0e1c0c24184a90f2a131c18584ad12ce26ec4208a1b19c6259c4778f6d0d4912b600c8715134248ec3e684ac898f1c5438187950e0e120c80b84c712ce1a74420880711de286c3af86af1901131e38a87030e0e2684370923b098e1f441384689a0ae3f5c03890548be7202c11380810e2a04fc1fa86890f52441c14d907b0e06120c3a9814b044608dc3ae8773076a0ee42bb85f316e62e7459b8bbb174e358c18686011bca4b322f9ca470dd2283440e85f3141e54ac7ec8917124616242c38a1f0c822b1c5458c23164d28365068b80948f4d64506881f0be6283c4918641143f4e0c5954a0daa762cd42d38ef9270526ee5898b9b16564f44420469d8d3a2e4a4b3cb37176a2e9c3578d4292ab13e43de8c4c929f119c3578e26899f0a3c1da44ad901e203400c8015095a45dc1c68c4b046e083426782708c4f15f42bf803c87e718440438c430e0509d63a088c5108104fe2bb82270afe020438a83f3012602543d984d1027e1c04251808f2246422c11b81ed20320edc0a583b909061c5413a8fe50eba35a4667862716e62e745b08bbb174e180423395888c4f23bc7f58a0f14123f646ca8ca50c4e254c4a780c506820e244aa8b771cd62be24aac601204a161c2338b5092a72d8c6d08b66929f328c2c4858b08ce33d2477d53b17362e047ad85a687e7089c2bf80810e2a202c00c8dfb0a5e00443d4814f25920ec41db81eb03da1c1c25483f300e206047eb43f387e621641c488c9821207440d848598aae3342405c57f01021c542be803d807a00fc383445188a200fa403cb6d172e2df42018b31218a2bfa3f3cb6912a62e4a3eed18316b51f2e1868b2c8f932dcc5b08b37163e2c147298ba68dd3253c59246d7974e1abc985452f8e0608ec0f6852f292d1a765bc869d174d1a965b18b6716e61a763208d971b99) (q (ReplayFast.packedGroup 6 0x38e45df8e1913f227dc5008d171962338c6c889ab1f9202dc41091e50d0a035428483d3218d079633586690f620222003c00703ca36942b880810f8619ac334866505ea0bc41f98ab50eb61c6c9bf41e58ae218f433280070a6e0a540d681e50dab1cdc2ef86d905a21a2c35285eb006e125424987fb13f227dc5008cb117ca26ac67b966304cd1a9670686d48d172d0453f8abb168a2d2cb468bbf13f228047b18cb11356125424680b7129a1a144558e271ee1177e5b18b7116760f041fb8369177e0c5472e89f913ee280c671892d17ca3644444921107360e7484981dd23a626c20f2c1e5000d0d1601b85df17290a562b88665000e14dc31e81e5068a2e645b78b49176e1804678829514110d1600383450906079429b86650c7a15c42f5cf630ff50d163e1866b0cd219948839077100d07963e1885b03c90a566c88be516fe169c1fb8483156a30bc11190f31635079e1fb818986d2424a003c6690ae21ee400380811b4a217c38a82f505d634d43828ea7099237b2003c6650ae21a9401d8345031206b400386d90ae22d8c59e8b7b15622c9c1b491f307761ffc1fb936913f227dcaff8af51a5e2f9456e804b1c964e0c1838f66800f1a943328571031206b431e81e7052a17ac3fd831f13f227dc5008f6319c636444d586d50b52598c3458b97168e2ecc00386fa8d17124c24a8cb119ee00dc67182d10d6a24c405a868b21a2180405b88211c4e18048ae894d28011a2e5a08b9b25064d5c18d8d670c125be22f5ca4515862a1c5b38b6d2aca2dac59d8b71177e11ee4fc89f71a2e338c6c88fc926ae1d9c3b28e411262169c18e831b11150a562b881e70d4a19940c481ad0c7a2f145df89f913ee338c36a8295172e2d1c59893e117650a5635a8e09052a1804b0041e78d4a19942b88189035a0b4431e8ab106d21ffc4fb81e71b22297456d8ba9168e2cc42d483f701fa1d520f3c5710c7a1ee433286a5007606240d6885b156235ec1a284b113f227dc50089ab2cc607e435a829503ce36442d38493092a49a46588cf717ca34a4168847b04ce2c8223dd15d0d6a4dac3458b42852b2cac9b58b4083f327e45978b45061e42948e741e7a2261e1472b4189868a12c433286a5007615c4168863d0bd606245518adf17622e645bf8bab16de2edc35a860103f22ccc0f38ba32906283c5098fd91b2a26ac85185a70d0a253424a900283f318045d58b7f15be2a8c5308e17141e284c6ca88d51356335c2d341898ae217ac20a83450d4a00ec332818916f62b1c5be935917021ad471c8b2703ce33445bc41898ae217ac1a284b10d4a00ec31e818903ce1fec20a82952a6e0b444fc89f7140234a46588ce31b2226ac67b85a70b5249a4b3181f91852125423d8b9717424f748ae95d91d96504223dd66319c632c423d8b932a52359c05b8821129a389c1e990b498534a3c6cb41f9aa6e0b445d98bad17362e948ae8ea1092a03f407f8bcf1d9a2fd43b181f8852b2b0c5b6956516e233445b441e78cd619a44d08acd052a27c20c4cbbf0ae218f435285eb178a0d1425882d113f227dc5008cb11b2226ac67b85a70b5249a4b318ca103ce180405b86850d0e389c296855b03122f6a0f3c6a50bd615c431e8bc513f232c467b89f71b22169c9348a011356598c65085a917ca0d1425882d117662cd45d686b526f612542498cd701fa03fc61481e699af124c24a831306223b345f9894d037225c42ff93f68d173a843bf806117ea25dc5e7855b0d1532866718b95172e2cac5cd849317aa49942f387670eca0c4c1888bec978b29145618a8716ce2db4ab28b6b164a2dc41e883751bae410c4fb8d170ece1d946c88fc91c8232fc2d383130622222e2498bf28db3383413243458db22ac4352866505a218f4445834514c22a8c5cc8b7f17562d745db86011c3e261c6ca8ce3135220844a683d322310d162b886d915621994168863d068a29245458b7716a24d645c087fb13f2280467189ab10421a1c1e981b922310d1644586d915621994352863d177e27e44fb8a011962338c6c889ab19423cbc2d392130c0202dc40e86850b12389c5e287670689222e2b886650d4a18f45b78b6316d633bc5a746d98cca1a942b8863d0db206b46a1888b1aaa374466b8cf527ba4a3c300848d0d6a3754674488b8d4a00ec3dc866910b63a9c1758e448db31a94332863d0ae23db42f586d917322dfc5d58b5d176e5b6470f86011115335e5938db726551b665df86d90ae217ac31e86650d4a3db401d89f913ee364466b8f2e9b6f2c9c9ac90831701335e332863d0542484a36cc5eb0cca1a9431e86d916fe335c5ae46d98ae217ac352863d0cca3db436c836919ea4d646db928e8bd710542f5949c9edb2dbc6a1cb6316d62d3c6a18b249ed740ec59d4f6393f227dc6718d910b4e09927adc7fb1e9727e44fb8ce320d638148684c3796de2db45b4959d16e11a9661b8eb71bf61a9248cc919164d3cfe4248aea95af2b5c5cd4dbb924636546dd835083f307e4768427f922a2d020fbd4a713f1079e0f38ecd179e09fc79f41e7892a32c49bd91ef01fa3b345e781e703ee3cfe8888bf526ca1a126bdcb251af62cea6ddc2231b76169a79dc4830e091a962bf86a49e6f11847b94c378cd2199433586e92b1517ae5ff85eb186d3cbe5ca8b551c3e2dda796c091012a) (ReplayFast.packedGroup 6 0x15c407d8039000e1ec442b8417040a2d8c5bb935917022df4a6a8bbf13f238e46718b2729062de4194c70d29460ca2102c57101f61a6400387b110ae105c1fa80390ff630a44fc89f7140632c45f2888919ee081456d8b9727ba2ecc1b496970b12420c9b18b3105a62e8438694a3292e0ca634a832885a7338c65890a31d96118443e8899116a3dd41a98c1701fa0352102c5710ff627dc5f289f90d32001c3d88857082e0fd401c82050e1a528ca3494970d2a088c169832927060a8459543298ae22fba169c223123e4e0c5818b35199e550c11e42058ff627e46588cf71406222450089ab13ee2f9467180070f62215c20b83f5072a00e426982050c0202dc6b39483104216244a6881d1c72388456983d30eca0da4295806110fa226485a896f116a475c19482d30fea1aec35e92f325450b4e501888913f2228c51f874901aa0b4c924432986d2328416c83191e2a10e2102c7fb13f232c467b8a03111227dc6c88be51a520fd45718e05174a3f2c1b4869d1d4214ac9b18c031b5a508c8338dcf056a444443e8bcf126a081480f843306520f6a102c89d11d20c5c1868bdf0409300e233935316bd134e6718d29159e2e6c5c98d670ebe3ddc746941d0d5e3a848338bd509a628fc79b4699800e1ec442b841707ea15c401c8b6716e234041b48bbf1cba27e44fb8d2919c6228c5f28d910d321ec42b8870d294651a434a822327062c945f7cc470426189a34cc52b0ae22db45b88a87158629145b48c370ebe3ddc357906707a618145fa806112de475c34e8c45250e1d1a14fc43f1b9d07e615e829e81f72fbc2b880fb0d3206b207dcbef103215c40fc8b6d14ba2a7c56d8b9716fa0da45d48ab100761ffc59889f913ee0c346948cb11a5e2f946c8922d01461a645a38c0311e63a2c5d0823101f507e65f78699000e1a440fc83690d6a2ac484441f990b62ac41b481f90ffd19f65ca867d16811be637c835109263dd2051c4950145334659e867d16f5328639c8ec282a72e540a98b2a986300dc01985ab151530be4508bf301fa47d2614c037006620bc545439f801e004c0089479073e47ac71489e0981b3e843134bef800e3eba5efd16115720bfc2194bd3850e1d1a438c46710e2373c0f88bc5818a2aa256ec23709a127c62338dce915b38dc57947c786d21cd635795b68dd32d742338ba28d172d9c5e98b92807315dc003857100720204a3582f50ae202043e38091012a562c381871b0dd118466108d4c8073184401c96a88cd729145618b7116762db41e08bbf062a0da44fc89f71cba410c4968be50eca1d9c903839c8c2315c44568611007215dc36c447b87ee2d0201cc0070ae2168c33580390e6a06b214ac21313e1099e5db8bb10d6a180456f8aa314c22e8c65c948317be283c18c83171b2a14c434e88a51d9a028a01cc66b0ae2184400388ad0d22099c23d87b90d4a00e42f5860128421a942d182d1147a29fc55d868b177e18fc32189f9114a32c405b8457052a45b45a34295977e27e465880b70c021ad414a945724c917ae5a08315177e0fdc4fc926502522e5a01cc5a305a22b8c5328aa717362d2c18a836907ee1ffc4fc89f7140632c44968be51b2222246ed88f306a61a749b1822f01fa3b342f5863f1142226c01c88cf1c820e660c783988dab0a846e5447b8b4629145618a8716ce2dac5b88b3b07ee2efc1e08369277a177c35a847a84cf19ac45685a30ae21844168883b15ba3d6c39b86d50d4a099c341c7fb13f2338c5e286012bda1fec4fc8cb1016e118423484670c0216244fb8d9124d2190c31f8cf7140226ac5f289ff1842338c6788ecb157642ec45588a506d2032c4b786659eea1994341426795c629945538b9b169618fc3218fb104cd2f165a08b930d5a596a56ec66b115a168c2b8861116ce2dc459d87fb13f2338c83583f707821b544f6c369277922b60038735882a1cd214acbbf140226ac4fc8ce319620da414a8ec30c7e190c18c8317179e30244108d6708ba0f4c85d47559c1a1d52445cea10efe46f2403c7fb13f232c467b93611c820adc1598ed08eab30a45d647358f72215a37fcbbf13ee36444ff8c2113f20da45618a4512620c5c18c869d1d9a1bee9c7834d0de91a7632193768cd715c430885a3012a001ca35869d0f8e0bd42be94b10cd63d2c3fd8b9916de2d245d88ba3176e32e43578bee8cd751ac17a8091012a3cb46ef88068cd32dc459d83c106d22efc18a8c37025227e2308c0070c21199632186ad0b4a03f437a8c1f08c222b21a2c7fb13ee364493489f9196233dc5f289ff18422e545678b4117260d1435685a7105e31dc4f646118f7230c2133c369100627fc4fb8c2117ca41141334537a0362c6a1ccc3bd08660a941cc4039913622d43ff89f91a5e32c402f85ff1c3232dc06a81d51c95001e2b886690cd6001c01c86ff010107963878610807319ac33480070022303400782d50cca53542b8863d1fbe079429b8fcb2bbe15c423289df0022003c01f8039177e27e44fb8a01196236444d580b71c3e1a1422b8c050aaa00ec2704537800e19a433581e513be3f7c16a86690cd61994a6a8011181a003c4a58937005e18f455891eb06c61ffc4fb8d910b52169c24a8493156247ac1b187ff13ee2f94186947d01fe03f44fc8d9107fe1cd449841e5800e079214ac3691a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x574c691420590c6001a03fcec30d6e1ae407d807f216500e67ea8f6a800f15c401c8081000e30fa0d6c71d1d0506aeafa8a9083132ddc5cb8af917260c546ed86af25bd01a65b18b3b1fde01a4705412991c616aa065c70d0e0101b68578b94807315dc00380cb040a0a140658205000e15c403681ad201615f41fa87bb109e2d245bf8b6f173200e4b7e81ab03420c5437e8bb702521804169892119e21c0c3808ddb141e088c2548b011fb223cc2c4835b06ca031429b40a3996234bc6f0858680db028c06582052ad201b2051c0cb031215c413382050e6e001c36c832904fa1a4435282f31736028c5a542f38daa1eac2f5427d819608140c480390f761c3448d41898ae2099c10280cb0e6e00e441d81890db21a94194827d06520bcc051c3690ffe27e44fb8a03196224b45f28d91111233dc61880a30d3a0c541fb88f3281e4d8c1a98231045e2f3c07e88cb0732466a179cb41147a29fc55d8b4b2d1a51e45a18bbf030a27e44fb8a011b5a338c6c889ab08d23b2c05182f3068a0ffc5e78bf50d064572194cb6716e2177c59d83f7078227b20c4c57104ce08140658039000e402c3dd884f07ea15f433486d905a61c0c1118329063e0d145df89f717ca06221a2cb41147a29fc55d8b4b2d1a2d0c5df836913f227dc5018e1919622f944448665016d0ca68f9836917d10b4e3dd87170e321f6c2548753156a0a560f6823c850b1f0496d427d8ff627dc5f28b95168211ec1a2831506d208c41a84205819600e41028d591bc9081606580390d02032c6ac827d082e15c413380070072032c1028fcb001e004c00882d52bbe105c7e585711a022efc4fc8cb1016e115c1b483f5140622249b189f717ca386400780110026252c017893700760bcc169916d1d9109f600380cb04d71eac42b42678196001c37e4205a0161eec20b826b0111054e1b195b681f722647208877185e03f495140cb8ae208140658b6f007203ec5cc8b7f02a6261c5d580a317621ad40d689c1134e2edc3008adf154629844c98b3304ce09f45078fd90b0e115c01d8acd0dba1b843c3829484fb18046b38e790d31099e5d886b5176e18045518a611746099ca41879b141e28447ec853113a2161c4b691d71889081600380390ae203ec0658b9902a624845db8bb116de180426983f5040a0c7c13e8b49078233c45078a091fb224ac2c48b7f154629846ed8315073a0e6c8b7815b015e0a14865427d840a001c07d84d307ea15c40658b7f17322dbc5db86010072054c4d3894d130e24ec5d884172dfa14ac1948ba304fa520c357836706ca283c5048cbf16022c6c7ec83470e32161c2d584570dd2120c2b0945a86531ec4194427d976e2ec43008adf154629845d18cb929061abc5078a110a623f644e8896d114a161c9b190a323ae226413e874689a71ec442b42058ae2032c5b780fb176e2e643008b331c2e283c7ec91bb16fe48b448b96d9000e00e40a989a7129a24ec4908adf154629843d8885706ba0fd418693831b7639cc006800b0c7e466a0a9cbb70ae22dbc3008cb119c6162470b8821103a33c40628b33077232e45a4834302a6084cacb96fc819715c407d82050076032c35288f709a64f74a108b4689a70ab47ad86a511ee1b5433e42ad96760fdc33540cb840a15c407d803b007220ec0658a49158e2a2c5b18b7726b22e045be8b7b177e0da435a89f913ee28045018ce3147e2f944d588891042359c40e83b907a61d743b2889900c2390445d89a302a6535429587b7055a228432883ff046234dc0808356855b06e47318a2d0d19054e0a784170761032e07d820500761a540658369055a1b540a942f38c02420a0a9c7ff13f232c42b88b9702a60bcc2be95970426311c37089a108ae3a7caf142f38072001c2b882d505e6053c00c82130c76311a156cbb3175a0ab435a83690ffe27dc6c88b9b0d3a028c5718c3113f232c467b8a03111227fc61088a3072a001c73c8bcf11fe251426983f50dfe16246e7911123ae565ca1481d30e8e314c15484328dff0da43ff89f91962280c444936313ee3644051869d13fe308473c8bcf11621ad43ff89f9196233dc4fb8d911d8628fc18b830d1d9a545a269c7b710ad0ab601c80071f960bcc0a78417076e0ec407681eb03023142065c7552a6e0da43ff89f71b2230c415683690ffe27e46588cf71406222450089ab13ee36445f289ff1842338c63b84d30c021a7405b8e190dfe2b6c5d0908321463b2c23390e7019619969b182d281970da43ff89f9196202dc2308ce30c023b2c8518adb1c3227dc6c8869d17ca27fc6108a0107fe47fc86088a5128a032c33246ff8c02338c65892651cf2520c4108a3f1ace0c5c56983d3196d134e2698b96855b0da43ff89f71b2230c44fc8cb119ee280c44489ff184234a43aa9537072a001c5718b9b17662e94051869d1d4239e45e788a11116201c59a86ff0f6e215c1fa93630866458415687631da11bfea9b8039000e3f2c179814f082e00541d883b707be21140f688c910ae214c3ca87d91c7e5a941388b1c8d2b15c45b595650d291a66410881d129a0f4c70e46958ae22db45df89ff184239e437f8b66840b15c407d8039000e081462b87b110ae0fd4980866b0d2a1fec4fc8f4b19c61c3415080ed0bfa4a0a34acb4b06d20c543ff89f71e962f946dc9468840b) (ReplayFast.packedGroup 6 0x30e38a80cb0df2030a085c6d910d61c5405e88070eaa1784404885f10ca005c65986dd018601443ae8d690f0e1f34070878f28d208f4048810b025e06cc2be863b212e110434389a7134a338c6528d9b17764d5c5a6480788de127465980c28eab15cc05e46d9817a1c5474184530185147657a8ee316ed0e5e5c88b7516222bdc2018396866b4e6c5c18b0525960e5a126cb03163a58d41cb41cf924636540a18aef1cd62cf20a1d2e5212502f638a89f50eaa02f440680c3039e17442eb84c321b6050a0e7d4d30952073411e84d082871c5401e89f5017a030c241880f101a340c3aa8acd0bc2268403a84c3093e132482686e1066a0734007823d0286377c2bf8f03212e18ec40341cd85d237b205ec7550e2a27d456680bd1ad201d436e84730a3a1b643d987b509523b5205ec71513ea02f4061d327019503065818b1d2dde2d2a05ec86b10ca1c5401e85750afe18ec318875510be425c06180c1017a27d4241824d039a073c0c183df100d07361c486d7039a3632403cf6b1722548c477424d8e2a00f42ba857f0eaa030c05e89f501260244254823d04991e6e59e8b3b204a2d2a126c86b262a219431d863110be425c38a8acd0e061ea43e6914b0dba115c261824d24c20cd40c18f0303663daca0a86868ef3025418547558e2a15ec01e43ad87be0eb237fc0a702351bf64208a1d1fb2163c5b246fb96ee032c3d88b9d0e2a1be4589870704461ed43ca840306ca08f4412838915f203e452588408df3164c3e692c08883088c5bb87150032112c24e84a319661b746fe8b13047a1e146b4878706ca0b441748b9b1bda217c5ce840308820d5c13f80f90f1e2be2220cb9d0806055c1b28b5516ee2b3c5498a511242248c658893d143a2fac6cd8d0718e2425c5e7857117ea118c5b3424d901a21ac409838915f22ddc07c8f81173a100c1ad8795108228744918d9506ae088c7378706834b203443586371736204c1c48af916ee3e045ce8403195e2c4c5678a9314a20d6c5c9824d0f2a1ea40d28841172e287450d875f0d5e248c6718d1104ea376460b921b1d1a05ac287844106322fb2126c80d10d618dc5cd8813195e2c4c7c0838906b60934374caf916ee03e45ce8403159e2a4c5288b67088624f45078a1d17d6366c6838c71212e1f745a0928307821824335424d95f22ddc07c8b9d08061c0c11183571246287412641a58f2a1ea44208b97143a1d7c0d246d98e061fb4174823c8dab0c341dd8d331cb11af6397886522491a6670784b104fa2dcc5d38fd90d322e7435e82010daa2c7a35ecfd9174e2dcc258827d0d322e7435e89b718b51b562c5858701a218045828fdb17751af63578587176a17f4300927317751a962958b908d331a64258827d16e62e9c48b89b70d4a0a2c58f837104024ae462d46a59fb2393c582469d81022e4234cc3d107762eec7888b4c8d2b07a48704691922e2dcc70a830f0d0712545a64681a6461aec3b6467d8d7a24c233bc3d1239119ce03194c489ff151427f466b886610d417f951e8cd327e450d88472ba1138624e846f09c1195e33980070ced18ce29386328ca3162431dd14f171d1866058816717d917ae2b9857513cd177e0958b4c826f039c1c485d525e204da2dec30b05ce0bac1d7453784023c1c51980cd01a64c6a295c4d324f20202269cb91044e4b2c1c38b3716e60e2c5828b4d07760fb42bb8b82892b1f745c84481846623b44788c09010618fc24785a688f7366c662960088cb0f442018e17243e4f2c50a43a786e6100c33c839f9246487a1a6c77d0dc6086c109947b0a3201d21a2c86927850b4e0c59236850b1aec498427d96e63e3c5d3407f8dd22dba003c00700fe195c2b88c3f010108161b38b00830f1de454c87ea80ff001c32b807f040a26d20acc713258101fe10285bd00fd03b60c3815923a101fe2bb807f04fa5bf41028fc516920c542b88b6f16fe2ec41698bab24ca24842408b33000e195c34889c51bb62c6c58081c71bc62d746f88ba30432464203fc345000e195c1028bf10aee0a141a2820501da2df45a383150ae22db456d8a9f14ba001c32b836907ee2efc72e89f913ee338c4968be51b2233c4908884f0c1201fc3d88ba8855b2bbc7d38b2081db0a141a2820504fa0b4c66880070cae214c2b88819055a0e9c3ca83f526020da45df89f913fe27dc5018cb119c630845f28d91111233dc934940f073e03b435a834d24c903b667180070cae1a445a29707062a17f407691ce874f186400342d3840a0b4a1a2c577068a081413e8fc50b7a0d1a1a2c27d050a08141698fc50b7a15c44ef94d508ca004c00780110d6a0da44a58937005e2efc76189f913fe338c610839f068a3dd21cfcd670732410c40e83d30c1222621ccc7650ece22621a6cf750df2124c1a6938e868f004c007801113c10d1624986fa8653070421c4285840a0a1416989d304fa08141428fc50b7a3f2a169c0070cae3eb2142c57705a609f40038285266a52e4558839f17b90a1614282d3000e195c42983f5249e1e5413e8c9b0afe54dc19489df29aa004c0088ab1129624dc01787fb23d6327c4fb830d092a124c5f294748653001c32b88530c2a493c2a59563074e3b3a179c5d90d410b4e003865710a618540d39571187244ba142c0070cae3eba13ec0070cae08143dc884e84cf)) (q (ReplayFast.packedGroup 6 0x100c297458185d20c2a297cedb17222dd457b8b111542010c67d81bf1ffd13662fe8065097e030c261c865297d12fe2fe800710be28ec31d4441800e2e1205ec0bd018618dc2e28e9d06b600e422993170e2a37740328b8515ee2d94131cb91151e29345c38acb167e2d4c8999480818702f40618263171e2e4438a8ddd15ee1c546ee8aa500ca18ec01c804d16ca100c0df827f1b36341c4208a8f149a2e1c5658b1108821a344d389af19c6222440e8ecb08721da416c85ae88832b2c5268a8f037e155478d8b5308ce15648db8a1312823b2c89582ff087109fe50e8a1b1442288c7ec8ce3135622244cf8d67103a1a1c34681630872143479386450c8e39045478fd31621098e2bb80bc81871c540328039017a37742d18a5115262b3c5ce8b1315f22d9c5c98b9b06ce100c22087dd16820c541e080c30c12098c497893d143a0e745f58d9b1a0e064c335426396820c5457c8367159e2a4c491896304fe4e44111822918ca2d543458043097612fc6d8852d17b5030e18a836701864ea46ff8a0f0a7a248c9c8903104c511060328b84825f2d9c345858681874a0c40e8f770eba2e5c3d48e3d0e060a543a940bd80ca00e405e87dd212e114c31d844101862e7457c8b670dae366c34592d28187110405e87dd0072114c032863b212e030c5bc8b6315ea2e0c36b8d9b286e2d42061c039017a1f74032909708a6110431d80c30e2a00e45dd8b73160a1b5c13e80b72b1225e477d91068187019431d8039063e36842018a1d1436288c7ec89231112030c5398aaf14622bcc57d8b03154a161c3328588818728844d58a1d1b2a019431d80390e2a0e2436b80510b52169c34380ef090606cc88380c3025d12965b48f7716d9110605e87dd0072114c032863b212e11040df8687134a32947728d9b1705114e43293cf07c220cc69395f502ea14ba220c065017a06263ee8b84817b019401c8715017a1b5c0c493171d3a0d6c0e7caf707ce2cfc84b884917060c5415c8d9b22f228743d48923190d062601c8065017a1b5c7b58189039e2c145778af521322c0a0c4c7150072019405e86d716262e6c5a08189154a1ea437441cf9ed60f9c0e787e723422eec5a6860114860c5499f893a839f2e04b308b83167a2a9401440bd80ca00e438a80bd021a0e2474e84d901820f9c0e78a93159e2c4c5aa8b9b16ce2e4c3458b4107820d9418a8441125e24f450e839b073a10d4b028d0705be03b2220cb41062a0d945678a9314a23f644918d9511aa162c13f8dd921ca4f5c35880ad045221dc07f88a4839f0f9c3208d49143a286c6ca8ce30b4e120c883906b1c0a0ae45a540c197022de4b308b6316a253b413240bd80ca00e438a85e10c6e0694930835b017a2e04b308af5170600a459e40bd87ce1f9c0e78483220e02f43208d49143a3654add90870d5e03020e7cf6b07ce073c3008d9907e309f45a695351aa233c21d6cb7916a245e463140658e2a21ac7418065072f00642299328866b39ac57b41cf96be2c0c58e8b711702042c0218e6b22fe12ea032c71510d620342eb8e8319a603a40328ac90e2a21ac7418cd3101a175c074932882730ed41d781a713c503a625494d3012a073a032c71510d63a0c032932881830f9c18a87f711aa24a450e833704463f3438240bd84fa2ed45a68ba7059a0c54a8540658e2a441c435880f06b620342e68e8319a6567c01c801502121c0438387b10f663ef411180bd01820cd432c8065083603a41a183b92b0613fc1cb8139075a0f9e20192ca875b0cdc4908ce3125a476c5a18cbd16950e5e32c85fb0d3606c219bd0932be60d5a074d49b01d205dc0d843358e2a21ac40685cd002a334c2c040c3818a093406142cda0e62eea126cb87171e1d7c5c5423d95422dd2085cb5f08ce2e92061cb8716ca2e2c4a78b52818303041a183e725c615a483040c1866e03a40bf8838817b1ec438a886b101a17346698039292a00549778a91059a0fc4113858080731c5405e80190426452c06180cb0f9a203401c85d70b9a311a01cc0c301961ec438a80bd104a0064109914b0f9a08f440687850ee61e543c384ff18a21d741c4835b2bea1b844fa86fb021600e406080c52936093419a863d0bf6425219ac83f143a286c4618ce31d5622b45b1424d880654ec62e8cfb117d03061a195e307723dac6d18a1b1446338c4448eab018108f6892859b188d042e2cf91cd0686578c6d183b91436288c67188890215030e241823d10d6030a11ec715017a084c37089f51bf6006440684c3188e4494a6984a9039f1ecca6d40c3817a084c8a587870f0a1d7438a882507120d6c6288dfb0032217c3e69469044607b4061856f1ac1030e4fa80c301ce47341a195e324560ee46cd8a1d1436288c4918ce3111209fc085c81f0181030e370845713ea311ca51803901862c4c3748b9a8187030c11395e3028a18ec84b80c5075a0fd44218a1d14423f6446189ab0b1e22b428e40c39ed61e6c97290931242248c6718a1d1d5654ec6cd403988ae2eec5ce8b73092a180401c40bd817a030c25280bd0186112c65986d90e2a1b743e69469047a088c3ae886510be120c3aa886b0d820c7c373810b24c20d6c1c48e89072e01942208335039e0932220c6d90e2a02f4061844b0dba1f34a34886b088109361268b80839f3dac75581cf141d) (q (ReplayFast.packedGroup 6 0x19401c883b018603040c48135007a2de48098afa831320ec915403d9076006c09a80c1070e2064061803d07120d6c07480650e2a50bc4108f770772366c50e8a211186248c4d581a50f521c0c111818907ce0cda0c4c5d11a6a006c9f1838906b6019438a857503110696533868683131c0c297849d22460d0c06280e708a236f209ac01b070e206441d856f0185030600d8387103220ec061803d0ba2069201ec71501d2006c1c388191076030c060857100ca15d401e8dfb003220ec2b7922b21c207b409a809309521c043ca81390772199a09ac1ed083e40641db83df02a900f638a801b070e206441d80c30ae600f2060c01b070e206441d80c30ae20302097c9230db1030641d801b0e2a0e1c40c80c307120d6c0748065007215bc41d83e71032425c6cd8a1d1436288c67188892c4e04d490087a901f2110a00dc0650e2a310c74e818904ca030484b8b8f1bba2bdc00d8b3e818315dc060401b80723a7400d80e919e22854444826500ca4984521812e8183310c1328e9d00ca0624a9d803901d2498400d812f05861b5c1f8864101810b0e74e8c4300ca0624a9d803901d2498400d8265025e0b243208b4d19e2338c49082c285930194930801b1d3a310c0c4953b007203a4132812f17062cf457a836700510b0e01c806501d249846218e9d00360624132812f0c822c146ed8b4c825f2e6c5b39283141e3f64491812f16ee161c34586d70db104be7ec85c5025d09960c4801b1d3a310c93080e900ca00e43ee90970b8a14741268b8f103a283c4db8fd916ca2d4c5c38b8b1f72119c35780c51c861b420c4c0391d3a006c38a926101d20194161818916ce2dc45b18ddd15e606fc34389a719c61474252418985863a7400d8715188603a403282c904ca2e74aea806500360622132c71500ca03a46218e9d00360b0c16482651706377458281bf0d0e269c6718cf10d05099638a806501d2310c74e801b05860b2426c8cb11fb2269c507881d09be09946ee90ac89bf1c5401c806501d249846218e9d00360b0c1648fd9141e20841dc87dd067e137c126851d8e2a16c488344df9fb2283c65889a716f2147426f80e101b611445be44d98e2a00e403280e918863a7400d82c3059213645bc859d0fba161c3288467018a2d4419f86d707723d0428e459da7522cf226cc71500720194074926118863a7400d82c3059237742e284d90b1e366c0628a1b19c61bec41044d989b21f745a98467170d136626c846715e2145494844d995f61454af642c997362eec5c08ddd160606fc34384d913490b0e01c8e9d0036310c07482c30dae0b245b88bbb0216161c4bc84d9994a41945a587dd171d0b2616186d70072006c62180e900ca0b2424a83f0859301940748c4300360b247b08715007203a400d82c30dae1364b13910709064ea45a18b39181e2cea26cc71501d200e474e801b10420ee4161881d0fba0cfc07080db049a114688387a920f6114483c42c9973a4ea40c48b4085873a7400d8c4301d201942d1866b05860b245828cf916e50b268098da110522bca161cb9d0cca2be200dc71524c23a7462180e900ca00e48f085bb00362e4c5ce8af917362ddc20180f906ce0b0ca208d9b0ebe28745cb87a908850b0e5cd8b7715f22e7484b82c309b2167489f92828037478453a804f0e2a0b24a0292610b76310c03286e9212e006c32085ea8dd349842dd91e11d3a310c07480650dd219ac37c8b05037e1a1c4d489a71186338c71b8821018a1bee1dc833e8cd719ac58146f98e2a03a48f08a75009e0b24a028f1f0d0e366c50d8ce310420ee40df833f01be4e22374cb831e3e1472164c7f900ca498462191e10b7615c41648b848db32be46ed8b408bbf0f9c5ce8bbb17062c145a68aa5137503a6032871501d20e1c6578e9d0bbe16ec2bb863a8bbf03a41c38e9d0e2a32bc03285df0dae175431d86378afa15fc01e823721c1177e38a803900ca03a44f783871d3a18dc2ef86d90fba18ea36cc387148e013ca0286e90db22bdc2be857f13591ba600d8b748db31a6c2f5466b977654ec33245df8e2a00e403280e913de0e1c74e86370cd6291c2ef804f280919ae9ac8f6b2d1a1804581953b1091177e1c38e9d13de19ac5dd8b830bbe2c12335d38d0cd62cf434dc641202519aea578da11e1e376a31bcb9d15f22ddc1618af916ee2e745c2840317362e4c2ce8921124624b450e88411b361e5426c8ad716821d7440d875f062a0e6c90a8b968b3b2e146ed8edd1682136691587dc858703e41b38403131e36544948a1d06ae167442040e980ca1c5426c80e9000e310c42f8f810f620d6c1c49125170a001c3fc8edb15ee2c445ba8043037e03e408c88bf1b22310431e8edc81d303a4930838900ca0b0c31b909717222dd457b8665880650e231bc57109b114be38087d709c90b0e2b784d8834b1c5401c856f034903a626c80e9058616541a144c3943a230cb49811a858713642dd85d10e2a00e42b982c28593425c26142c3a1c23ab40f482c305963f9499440e989b217442dd80390e2a03a4404852f06760b2453c8ead0b370064870452f89b203a440485950681130e5c88af708060d9c29740e987721c54407835b09b217442dd85d500ca17f426180390ae215cc91580e9220e166c5c98b9715f22ddc56c8b9a8b3716ec2ea87f91722) (ReplayFast.packedGroup 6 0x3bda404c7530a961d6205fc0bf012a0a641d782f90a3715e42bb81a78ea61d6c28d84fc817f02fc19e833f225a24d41da40bf817e0a6c2bd40bf875e0ed437e81a7017e004433687c1220620242da85470eb524d60b891948af715ec2bc808a9237213c42889e9035e004247fc3d126b523dea5088650c5a4f3a45cc5d5071203940994733a39a1a72269d1df0b06134c2c18733117223dc5ce8b910102089c5388d8491731ccc1c3880f1172291c5b948b990ce0e1c7fb88b9262e425a45cc3870b0622e434e48f790ce297a45cca711fee02ec22146fd876a0ebc0d3841e8c631f7437e88650c611bf647b86fd11fe1f747ed86308a2b2d94397880f06b6132c9908a8d0b462e1428a8b910806366c50e8a2114463f644618917124626ac44495c122ba44c4b318687037e06e4576830d1ab646ec73988b90201028e658891b0146162247fc7dd0c6202ec2fe88fe81471d747c880a2923734a46588fdc91ff2ca45c28eef15ed23de3ee8b648cdf19bc00846fd8fba2d9431e87dd0c621bf4427885305f2105c61980108dfb1f745c887dd0c6202ec2fe83cda12e2ca45c28a8d16a6191c5478acb149a100c1868fdb15ee03440df916707720f3c1e688330eea1e145c58b8708ce35cc37e8559253923ce5918e1f164d23c61868e7e91932ebc58f89c5169922ee5b48c5916d522c614d83b4881b1e8c2068840915b218ca2a47bf8aea15cc04584751d1d0bee008823b296a1efc17d42cb8596087a445d3af14a902364fb8ca51b220234421457f8afe15f4045408d881656ea045c08b0119023e6c88334811b023c046801090af27e4671881d171d213640e8bba90931c6494c82370c4e2e42422d13f26ad20e62ed809690531ed43d980109047127c83b4807800e2dd20e7c6af0d5a2bfca488afc835720ec84b8347061a0c7c6cd8a1d11aa1ab40d591930e2a073a3f3cb451bb62bf23cdcaf5161e2d445b18e5316f11e3e0038b8c84df09c41374755862a2cf2395c795209d1ba62ec804b0dd11bee0e386a28df307ec0018fcf0656059c8f646f7981210fc2c546f18e56333a341c66f0cda003a335c83f05ca210a2dcc8310dba148e2918daa8aa30e344084487906a18ac81e434f90462c421a3cb79109a2d0a180d56910a2154442942d5970a2e4434d8af683572bf45d78b7b0d362e5205dc86507c220d405d81ab000e186c11340bb87c220cc41a852704ce0054160903d00ea4b0c05d939c858301bc0bf92fa83570f8441988350a4e099c98482c11e7201d40d5817f03d64bea133c3e1106620d463d8ceb0f2205d4afa82131e05065659c8b5110922bc2044cbaf007f001c5c4402f8cba099a008c0110cd5007630480138eca2072008c00f13be177cb7e801d24160dfc00889f7194a368c3ca80888023177c3ff96fc801f177cb7e801d24160dfc2f594df1006280c44489f717ca32944ff8c2113f232c40088013001e00fc4a58937005e472c11684031bb20d5c9a087f50632366c0ca88410dea18f42d281970f4653545e7889b0b6a302445e8487087e040460285b90b7e27cc16a858724960c0488841959aca1e8429c86f681db27dc5f2822d06da27fc61086f10fea0d541a881950d6e1bdc9208d9111f22a1407c80fd1d9a2fcc9338c1a803b19ac201883b083e0072042c375243d00762ef96fd003a3f2c37c808513be1e8c34189f7194a341c4218a0311122f944fc892d0df6004c008800f129624dc0178369068e25ec18a83c1273210d41ce887b0f1e03b21a3c5df2dfa1a0c68b80130022003c4a58937005e00747e58369243e47ac37c87950eaa0d1c1a78cc312d51e3e6c88be5182e03e418c83171d9a16aa3aac68313ee32942018a2f010a277a00ec683140622244fb8ca50df60b542ef96fd10760da4201875513be28bc1a387750f1e1e547f988690c2a007441c87eb077227ea3c7c0130022003c5eb8f1112f51d5620180858d0627dc65280110026003c01f80850e323e7c38246fb8bbe5bf43fd80130022003c7808641269e535237cc5df1b865bf2374c56b0e621392345c71924491a0e2ef87fb2df919ae2f594de8bbf4dbc2ef4667861a0e9a2efc6670e2a177a333cff30022004c007803f010a1c1c0404665845a0d7c07c8f8b1df23e8a2fac40306ba0c3433b45eb800e3fca2efc0811fe516c61dd91b28b5b1c44382401b870e006a061c5ad171e020411392a727ca16b45c78227254e030c04045ad973615bc33d859d8cd62e02297c5bf1a3d1476250844f1f810ba65b9860117750996753826529b507360e682e90f6a30d228acb610b0619ec723822716a5137e067858881d303a405e44d9807a2e3a252d32721bd114602684e688872e0c58288491699072e9fc8093211e05ee35086a902f6072a220cf5f0ff50fc672092bf07fe0c3418b83570452597a164cacb000e2b9a0c4d2bb25b900f6032803d031211045ce41899032006c1c38065031218f461f922b01850b0e5a683150bbd09962b680730615062601e881900360e1c0c48265018615bc5c1426583120b0c0748039000e217c28a8b75170e17d47bb8b8a831300f400d838903120992161c01b071200f4132cb05034b001c57b4189807a03a401c8715037e1a1c4d38ce31352365440c85ad090620748838135859a0306003824c807b206400d8389070e)))) (q (q (ReplayFast.packedGroup 6 0x2dd45888af708562e22156c86511ee380a119cb91170e2d4c5888af7167e2d9489c8b8883571abc5c541818f362c9a084c10910ca06aca5f880f101a189c1568865101a203c1ad8109030206aca5f93cf0eea1d742dc8233071a176c2e482c5166e2e9c5da8b4d18462c7a162d1f30b72219418083ad088e1e543d89537197e234c498880b1226308449083f712ce5a640a395dd2666209a119c2ad10ca203c1ad880d021206040d58835077252fc9e787750eba16e441d82c505b6170426485c9072e4f9c28f8233164a2db46118b3a8467119caa089bd123a2224119905918222bba1cbce47169d0b6e43281ab297e04240c087750b720ab441d880d279e1d7416d85db24b647cc1d98397197e2c8c59c889316150ece22186af153a2d1a1cbc93114364acc4a942db90ca04240d594bf1e550b1641d886503564f3c1f342c187fa2cfa156c10910ca06aca5f8a1e84673984595419d96322c2caae8b0e821306046938865035620d49e7819d07ce1dd4406880f06b63f6ca5f83b902ae16e408485c11d321734156823312250ab61f391f30eba59cc1d98263058223543fb88d711a624bc49488e318320e6c7058c31055a07c40eb82a711aa24bc1ce87f7125224f43ae893506a6088c05982c505fa10c404e9307198104260c08865035620d49e7819d07ce1dd4407835b1fb62034a5f91f3077216e408485c50ba2134c119893912263ba413182c1243a0ae43208af4846747cc5f28cbf072e159a084c1811a4e21940d58835279e06741f3841b0eea2034407835b1fb652fc8f9824502f205cc1dc81570eba16e408485e1046654dc6e08ac500220b044898be506a60d440778223036216cc38342c188860ecc3578aff1c2a2db2119d1f30fee24741d982c10dce0f9c8f988d50fee24bc48e892904c60d4c1a8839d0736077416d8233266223b2160d1f301021fdc46b88c7123a331cae08ee916ca4acc5918af1157e1afa156c6d11efa44da084c1811a4e21940d58835279e06741f3841b0eea203c1ad8fdb297e47cc0bc81730b7215c435e90970ce215cc2ba808b021206c41609537055a2cfa160cadd11890ab646a87f711ae24d450e892911c6088c26d8a6b0b360facb3d419d90ca203c1ad8fdb035652fc9e781811a4e20d40bc87750b72001c2658301033a0eb422387b12a6e2cfc8f987f7125214fa0cec19d14c631020cec4a3033a3482131c2ad167506ae0c0878d0eea16e44328df71e720b043e881ab09962144427844705d6195c1858631060106ae0c0878d1e722ffc2dc87751bee0f3420c863104c63f6c0d544198b7206043ba878d1bee2ffc1e68f390582018c3ae88650a2a098c2fe8563101a425c5c895371262270484e8931130e16045b48a57121a10622c0c8d3183216047f688ba8b03235c66388d3183238cc9be84670b023ccc855458195d6177458545638b7a47ca28ac1810f1a16041604443a3722cb21e6c86504c606043c68f3917fe16e43ba8df70bfa2e4422183cd0a29110e432880d0b92098c79543cd8bfa0f32160c1810f1a3ce45ff85b90eea37dc2fe886504c60b047ed86310ac606ac28a8b91079b21941e68b648357425c59481ab0885158e0c087750f1a2ffc79c85b91bee0b04318826310ca203c8f98fdb06b6132c34b83ad088e1ec4a9b89311242261c2b1863d10a60fd411e83528ac756ec29fc23d0b6d111e42881af109d0b061318865101e111c16090ed07190eb600886570f723102160c865088e1a5c160826303021e342dc87751bee018c693875d1d4e1ee400884cb0b723ce42fe89eb17fe21941868629075a2dac5b4894b16190eb6a9b85fd075a214c20b893126fa2e1c490853e875b18f40d7856307591a5e8298c32875b54dc49887f7101624844c3891d075a577470f89668c533ce41fa83f71016158e0ba83b0888f06043ba85b90582098c432880d0f1a3ce45ff8df70bfa1d743148f2b0b92425c2b189eb20ea0c342019537277e52ac9be8467088d18a6432880d101e189e2ee838c8a3f2c1c5848aeb27a62c32264c5a3172e2cac5898df318462d02160c26310ca203c0c0878d1e722ffc160838c872f1abc53542c1901a17248b9839712d63e4c994426390ca2034407835b03021e3479c8bff0b721dd46fb80631a4e02ec2c98d0304c6132c16042638bfa03a416085c5172241d45c2826315ed0b067c982c087d7102cad342c5851637320c0c865106220cc0c0880f101a0fac03a92e3058a1fcc34b8d190bba1744264834d0242189c625838c87d721940c080730c5218b428f90610c62164c1f545b98f0a1c8443285b88a47148c41849a18e4626824ddc00716211ae658c875f1629077e35c893103be1bd2319c8350c6620ca4dac007170d26be5938b290c82001c59b49ad800e2ca24c9c0192a8523961fb8b3e8f2311c403a4663835e195a1a6c83121f620ca004c2670ef64f2463d800903020d3206ec0dd011519863c888e4894b1304a8d44a38cc2198a23cd117101e0e348b984a508f2128cacd497b8ee643aa331c663002125ae25494d31a8904a609488d6929f173463347af8e5a204a06cc119023602b406c44d189a21c1c870959b18a91eb63d687af0021253644c905b260d252e1af894088bf302422f8bf484df1cc41374941861a3ccc6ce8c12926f304c5884935862a) (ReplayFast.packedGroup 6 0xb6a0e1c5db24f102a62bb83cd000e089c01681c323e602a45228ac3150e2dc45b98b6315e60e9c59240a981522cdc5908aed0886510a054c3e707d62d345828bbb04fa02a21f5d1f307d610645228ac3150e2d8c1d38af2883347cc8c9841914e62abc5188aff15e22bec90f86770d5e1d7c23384c688330f440688e1514a635bc48b8b7d0e762cf20e1c02d079a10640408007044e070c210c5d7012d0fae1f58b0284bf1c0c12f87f083874f9c953906b141e2824652963f0d5e1d7c0e1842124622cea210c42116ee2ba45934421994a3f6446a8dd50cea190443941c395e62bbc57c81c315d9106600382270a56175c7e843eb9c0a2d2c8cc8b80879b006c04042db8e3a18da0a3c6af057104762b887dc8213105c00840ef85ea0902017c2bf215200b408482bf0b9215bc2bb83cd0dce0afc2e48cd310d61c84408802f01de2c7c51a8a77160e2acc58e8875162903be11685770dce00bc1ad85790af603bc59b8b2d1102100c72d89350f2a5174590907b21163134038952f09f903be373802f06b615bc186811d01de1eb43ea81c718dd03be2b7835b0dce00bc186811d0af203bc2558147020a197c2da40ef8ade0d6c373802f061a04742bd865b2a5e03bc84582da823b08b43739537126224849a092c7202903be373802f0ade15dc2bc80ef0b6a12ac2a080950a9e1aa435081c90c7201cc293959481df08b41ad80ef023a3e8c9fe83470bfa2e9c5d28a55152e2b4c1cb402f8af222b432e802f0956004408285b4879b29445678a9316ce2d54595863b17362c4c186835d072e0f448d98b9d1d222e4a084c109057e15dc41c8b88872f0c341b8846486031ca4a7942bf857e15bc2bb8b8516ca00b41808b8e869b2c1470d8f8c86032ca45748af6857f170415f838d058b21ac40842bf8e5e334a156c80d2756204212ac66d28a5051e2bd94b50a3504262bb8b84817702045b240a3891a3ea470f402d858a04243968b530b720b145c3802d02121cbc2dc872d00a202ec2b78a7d014618f438a82ad04aa0b1443282bf028e353c3ca8be30699051e01681090e5e16e43968051017615bc53e82ad058a051a12ac1090e2a0b145c440bb817600b443294c8805b00b41628b64817700b416280bb055a2d9205dc2c502121c545c4802d058a2d9408482c50e5e2c44084872d058a2d4c2b780bb0d5a47cc12a8aed0b222c9a12ac0bb0d5a47cc162820106be2bdc116804304aa23ec3fb40bb805a042439687150e5e16e45968b1516ae2e7c5b48afb0ade19945bc402d8b060b1408487150b72219405d84cb079a00b41f58301072e525425f8419075a2e1c22384670f2a161c4bc937d18be2f943aa8d4f0fcd0fae01680bb0996160c084872d0e5e16e44328f1108a617842a8402d8176132c084872f0b720fac7888453014618f40168c33082e0eb21f5c3cd01760fac1cb4419858a042438a85b910ca54dc84f87750f5644243a843978996042438a872f0b72028c8f9863d1882363c3ca9537197e0e5c4898cdb12cd0fae1e680bb0996160c16281090e2a16e4432847d097e0c041d684470f2a1eaca9b8b8708ce161c9be875512f2317c6a78b88879b0b14084872d16a50ece1fb893481770b14084872d16a60b14084871510ca0ecc05d8b8917220b041e68f31292a2dd484d8b84879b0b1405d81090e2a1cbc2c1872d0b72219411943b3858a042438a872f0b720d365c38b1117122e44594830d045a0d941a39340857f2de45a88b0f16f62cf44e2834729922c9a051c2c50b72028c5c34181857e2fea051c1090e2a0b145c48181069a0424397835d0e2a028c265872d0b720ecc46482ad04fa10821d9c30d058a04243978403126d0d361628b2883030b1459488650b72042439787150e5a028c2658181058a04243978b11068f249461088f9124234a4356822d1d4a0804a8384b5192906065ab8b2316162d645b0830d04020d7c116840326822504490875d1a5e262441940a3858a04243968b53058a16e45c380a3055a042438a872f068e042438a82c5171216e4084872f058a028c1568147091a1ab47528b10828f27046978b29069e2cfa051c1090e2a1cb439785b901462d8c5b48b4f161a2dacb33822d091a18444c540a390ca0ecc9e785fd02121cb41628181021a1c5439785b9028e2a0c5208b5716462c2c55f8b59061a0d7c21286ad19da11a41008ae522b20cbc05180cd11ea25320a3c86507664f3c2fe81090e5a1c5439785b9069a295454b8ad3165a1f2c58a8b79173e295c1af848d130e262c4c78d93196234bc4b28c211252034c76c8ae50bee051a1a6c86507664f3c2fe81090e5a3c4438a872f08ce161c4bc897f1306364460c8965123a30c426b834d1c3e23cc2128b0e869b04246c58467058a1c543978865165e2c5c186914715ca358c3ae85370a020d321d9c2c502121c54396872f0b7247cc1d983cd167a2ce49c38b44879b2d945a983b323e62e24356938712310ece5a18b7916ae2e7c8258ef91c3d0e5e5bc8347967a2c9c587906f16f50b6e5ab8b2316722c2c8378b58858b042438a81958ae202020c0c1090e5e0e34432881102121cb438a872f0b720b142f08f11032a0d1c8f9818105b62bb45798aef15d62bf41ae85b085b747cc1a38edd130e34bc4b386ad0b223cfc58442c582121c5439787f91db6)) (q (ReplayFast.packedGroup 6 0x54dc6d987af0d7e1fec2468f0513f227fc4fb936d235a25946108ca51b2207140ef86ef2abe2b446388f89179e02d44a28c0909de116c45446ef8dea0b8c377480b880e447a404d40b1041146e42f8c3b04aa146a3c6c8190f07093434081948cdf19b4337473b8ece401451792a915a11ae631193c28d071e34340c819049a206409a8cb90e2a1e0c39d886b0daa030416686830d021a6c35f85bb10260f3401e838c8d07206409a8cb90f061cec43580c1059a100c38a83a70c561ae41c4868327a21e2691588428f07206409a8cb90e7621ac3c1473b903204d465c873b0f121e0c2ea8d348f13206409a8cb91012206409a8cb9063e09341e6838d21911cee40c813519721e24131865f0e751e2640c813519720304166840b0f121b5440588390d01202e40c81351972019434183c70cbe1af438a83ed19a61afa3c4c819026a32e43c48809807a1a0a09ac8190f8604d23f3c8630fa327a4251884e8f870da420187c31cba2efa3e1cdc70f851f2e18184388f87100c3d78d070f8601dc03c871a8f87100c1b48bbf0f86280c44494288f871ebc3e18db317ea236c72089991b36100c683884106d22efc4fb8a0317ca22243e5807d05c60b647928439038203e432647cb9032100c68387af0e3631c43e547c390321f0c3e5c6bf0aee09323e1cbbf13ee329440c8da102691ebe3b4876517411e6e41480870e091e2640c824d0f120c7c33d800707851e365cf875f17511e2640c83cd0499030640c80c08f070934003808101d21f7405483c304c51cee3ee824c8cfb0c5c33e472b978615ea36ac6d517251c6e37f8ba10ed6430237fc7670ebe42d236ac75f172d09b6325826c8d7f2df43af8b788d7b2db43af8b688d2f2d6c3af8b568d073ff4596468195fe1d7c57d467589462152339c7892a09142e6b287a1266d07ee02f85130a1607ec8a3895c80771c4c01d46658ff633942f346638f42325a318c403010918be363933c8c53152433144aba5ee285c4d242638c6218a451e8abb14fe1c540168b4b04c612ac01c863716423e043328b4d15de26141cb8b08895700b45a58629095600f459044ab8c5218bc5778b4304c600b45a5863109560b6c584462f84c618a404b866484c7098c2ee8aef0bae1992131c02d169618a438a862f167618c459c82630bb617245a08b3d0ce62d0c23c885f267236845a64673968200b45a5862f1676119c05b8fd9141e00b45a586310c5200f4b004263805a2d2c3178b3b0c6218a4577867300ca2c847198983123a57e4131467395de19965a0802d169618bc59d86310c5200f4a398b208cbf173404b465b83e248f232bc6d7033d19462e890c28c7307a410e46318c6218bc59d46318b0618c433d802d2d1918c63148b4100ca18c2079c9930af5032607980c9014f162c05381168c6318a438a8b410c622cf42bb8b3e8c6318c42ed8aef0c722ce459083730ca22d2c43391f301f239ec1dc8ecf167d19462c18b3f000e43a2318c6390b462c843148a3d157629fc42c8b4b0c16182459f8007169a0f9c8f9863106ba487c23e822303aa245c4918d950e0643848f78795087a03ec42090f51ce518e62eb885916962cfc0038b4d164218a451e8abb14fe0f9c8f9835d073e11f4a4c822303e22bbc381879510824f44584838b178118de3908c668c632d3451e8abb14fe0f9c1cf44bf897e19cc9e4462f8ae22cfa20cc641143a1062315c5d5102518a60ca8b3e890f1cc469041818f56427c3158a4f0302121a313c98d1e51147629e82d91141138e2e28d0b009a1c6c25084e30ade1472236c46d203a156a2cbc5970a5f084c26441058cbe041429746198c16033c70c46118ffe27e467185f78c125a3c66645ed9ace007472096eb21e221022efd3932dc916f6323806b0d0d16e60b3858e88bf0c4c066832e83f745c436686cb03f6117a2d9c4b30b0d16c637f85888b23456c89d439f86ba0e7a2c0c83b11dd15d640c899a8003000434045738b0619422b3c81920d5158e01086188aa31a6c5c8454186ba1b52220c601088102f600d80bc86030064180453f803253ca29dc37311fd132e2bb863685db0bb4779415582aa132a29bc7a920f10d16312834481d3006c07441558bda15fa06fc0072171022e06f808a81b7036c045415182a2022a055c0ab0115005e00b8154802b00540aa452b8ee620220bcc1b30d4505be0bc816f1161147e2018bba8a371a0c7dd85de8a2b051480641ef842607ba26ec86110a621443e184a2899315d426441218ae2048226dc2e9173905260a4808a81bb209406e833e89af11bc26e40ed86da27fc4fb80ed18422f946c893811d4a03fc3fa9203236240c445244cb8ae618b479c87832c820a4440484fc833f014445c83890baa3d340cf8c6a899315cc04544ab86ca12aa263c6ad045a0d944108a0f142a26dc7858889241e38fc6a68435086614ec0de923e873f0e7c9c144b586ca0c3425a43e3897e0f8c5fe8f39106112fe41a862f20790fa61f4833e896b080423e4479990612bc38791770baa340c23c90f709a112ae1e8830d1ea111f690f83d11399119638d84a10e5634fa1f9c1af07e5114e0729310888f17443d74425972a45245ce4419a1fa49621f5c403166d0f362b880a8874f175416dc38b24f102a604080a9071629c411341c38716070a113c0810aee) (q (ReplayFast.packedGroup 6 0x1b7c0f88f3c869f18ec7b24207925a338c5ea83fd0eba546413c82070d8204d435f82f9017615c410386f50d8234bc1a746f58e5e15bc4a7872f1076425c5ba820719c62f541878d2f078e1bd41ad93a512611bd68328a23111228746ca88c319c62f543ae892d07fa546413c82070d8204d435f83c71d1a385c6bb815f0a260c3c908803b1a5e18ac1ae95c11dba474c37c89b08d7f34bc67183c7061e160c9f08e150d7e0be404046bf9a5e0d3c5c2869185162bda103cce31c2e24b41fe8d7702be2f54289875d061e484401d8d2f06ba3224630889d03e2275c3b68737026a452c1038583010256c45c4420799c62f54187892d07fa484470b8513007635dc0af8d2f06ba322444e8c612a3223a40eb8207048a01844cb8ce31c2e24b41fe8d7702be2f542898a9d0cf618322a0c07d027500ee56591dd19c63d942c18601159e2b2c01d8adf010215040688aaf0bb61a4431b8ad28d2334bc0e18ab306be2a022a0c09d0a8100ee3488ab3061e0f1c6718d6d0eba1fe45658d2f196224c435f80cd066207c43628ad3007642f437246bf861e24c46718d6d00f201dc029892d0d7e2334480813b14da4cba35fc30f1262015469783c711ce1a6435bc3631ef91a66362928a8d23338c1648d6d00f201dc029892d1a5e0f1c187837908160cb4a8c8d77019a04ec49888cf120629b2340c007151d15960538b1f06f22ee22a5c6b3063632fa271c01909f912563b2873a845708ac3d18405138511ce3b48e112bb111be2b2847309cd0b0e2c384570d0a344c2d341fd8e4e3372083cbc90ef653e436e844d08e611bc04a810709f9029e8e682c3014e2cdc01c869c814f00b45dd82c303fa029c1e891cd09b6385c5078691160a0c3435f44539bd61322161c2c3014e473424a95aa858707f439982c30dae138a161c733014e07f436b8b91023a4c5c16143778e2a4a620fed1cd014e00b434e871501d22eec26d8b37273e2cdc3408b61014e3f6434c953508ae4454268419f86ca302c70b83d1061a3dbc0698a0f03e607f47ec891711aa118c35b94bc814f2c7c2a58b61014e197c5d78377033e2c142b7845286ef152c5b08b1f014e197c5d7802d17762cdc4a78721174e08041bb8b83091a3d5c4e08d2f1e790dde2b780a790d6029c69a869c814f1a7458f854b16c2176c58280430b822e0c5b9871501d22cdc3e480d106ee134488a845701f2029a36ac6811705114e5c180f9091a08b473592eb131e1fd449484528a97108439944fd8ea61d642a584fc8d9f175c31b46bf8bba18dc2ee87271f021afc98a8b368d7f1c9c7c083d106ba2e740168727239a0ba44108f6f141e07c47ec86e108ae54d2341c5d70d491a062bb8b908a5f14bc37044dd89ba518a2a6cbe307e62f8226ec475099207a437044a78a9a2f8a22dc9bb163d114e61e8b82864715ec3808703094e0c8a07bcc7118e603da221c407036a538209bc3890baa04dc22943b388ce419a1a3c5bb0b8215dc8a742f98f521d4a166c4610d9d08ee1eb92552571035e06b8003296501a65948069165e08ec5998d63160e001c1f5822d15da2efc4fb8be506ae03e48d4426189460422034c23b1666358c5838b29248a323457680f91666001c59b80690f2a0fac55b8a3914f619e46ec83570632088c1718bbf13ee32946c88cfd18e216ac5e7848318121c149508eb7164508ee6b1823b04c20afc593426195da498c07c8583135a2cdc1f58b290fba098c2db89271246238c50e85ab1082120c3ca87150e0108ee11d8081165108ee1c68447160e2cbc5768b2308564552034c83b07d6370a01fc03f00d218da01fc03f00d22184696823b10a60be43db87d504c2004211dc03f039f1ee4251403f90c201a43e881cf136a20441c3800706b608ec032803e8477098c58886ad0765073e00381cf1712001c59480691a5a1cbc4da823b10c21f44131800716a62c441a389c4847701a43968d2c839f025c034c4dd00ca1a0c26e845b04c608ec1fa85db0f621c54621870306b6088c0348afb039e24d2034c23b09ba1c543d887010906310c1ad868308b647cca48826307ea17042e685db00d2110c1dd83ed0599110e593844301f21a02341c4dd08b608ec2e085d70bb6218476f9569071a1c3c3d893d921be0974acd86e089bb17040038b75000e2e242eb800716a612342e085db000e13744c7892908b6098c2ed80070d05137611e85aa88b708ec20b84150022218425194528477116c26e41e589a21af404a8091047623140f2844b222d1af687c84d08d031fdc09489290906402226ec4dd000e2e2c35e80070d022e2235ec86119cd1a0616685db0d011a5e57b80d116c91a0635a80070d021fdc49482630d07376c57b4681862a098a1d9c22d0765116e4308c3b0946214a166c5c1100d09a63db81098212214a0e5c86b0b9a205a09ac819026a1e0c65c40c1903204d465c80c10d2e531c166810d0e5a1a043ae912503961afc34d86d483971cb42b585d70fe6205c13481ca838b01ac3e540c18182206416686810f1a32e43fd89f913ee280c6588ca511120714203806b108239dc126857106d21af421a84671036161a0e2c6831032030416689f7194a50cc340953713fe3084331957913f2338c0e285a30f5e1c6c02983d51042181c43d8d9a838b030440c82cd09621a043c68cb90d06) (ReplayFast.packedGroup 6 0x27638084a70a99026e30490a080f300ac00f91c5009100ee015801f00622fda015cacb0ae200ac03c803b15bd00ae03c8adf00562acc04d801b156d026e16492ab158e026c571807915be00ac559809d08060d74a70809f127603e41038aaf15760e9c1a6409f86ba272204dc079005a2b7a03dc8630fce27a43db826080f3058c1b48d0f281d01dea50942680af035c66540558bfa149c7c1932c80a7394410584c8805700ac12b8ade805700ac0ca8aca80770204565402b805604b456f402b8076015402b807700f201ec02980a5216a00ac0f8809b00aa01ec02b807900a601dc860809f2315026e38a805500ae01dc03c807b00a6029485a802b03e200ec860809b013f046c47a409b805607c404f809b04a6088c1ad805500ae01dc03c807b00a6029485a802b03e200ec860809b01421c1c2418191097a2afc538836b155d06464b0811b9a5250741a340a5825a2b7c387802d00722b8c55b8191014a20e432f8aaf15860f44acc893d224102960968adf032200ac0f882f900722adc05281e90235064601c819082370be401c8ab7005a2b8c3878abf048a027c04d809d049e088c7ce84d10e0e120c10e811b0b7617244d48ac3155e230c6f4421d80722adc0168ae30e1e026c050880d0f9a1b741e88457224224f44b184b883d32b9c0168ae311ea081c173412d805607c409640a5814a00ac388870703d20a22096c7fb13fe23e41b6918a814b1284563849d0e2200ac122812d15be10840168039159e2b8c1d08ac3014a1c0c88a81e90db61294773821c814b18043ca87b1014a2b9a1d0c7110ca213743e691c0825b00ac0968ab704260a262bf8aca825b12845638483005607c404f809b06f2433c4ff89f711f232946c8824f0b56088ca348ddf0f2a3004573402b80aa01ec02b807900a601dc01d90c105122adc0158adf025a2b8c1e283a115a50f161bc82012826351c8c543a1a2961d740158adf05122adc1bc812d2ade2b8a096c289156e00ac56f837900aa01ec02b807900a601dc91a90b5040204b2015c02b068f00b4571402b80760a2455b805500f6015c03c805300ee43041a3802a869b1f74565402b87a20dc40159120868f01ec03c807700ae014c3ae924d0dfd0a2612b8adf005a0d3212bc37f0ffe280c444940f02c7100c164411b959e2b9cb3181630c820d1c563403b813e00ec56f837f0136046c40289ff11f20cc412b403b851200ec1a6c03d15c50b9e1738aba85f320ec164403b8076046c122929901d60a52173c11d159500ee3d48ab705122b8c08d807b00f201dc02b805300aa0b0c85a82e700760be4198c223253100ee1dc809f013a23d447c803b127e2aec7f483f506e210c2173c05500ae01dc03c807b00a60b0c85a87a9156e0a2457182e704460be447a803b15760ed43a9903f02962b2a17cc201013e026c12942e782364a62161c77305f104b63fe8c932315041e5e4812d0cc21dec36e94f9020e145cae58f3912a104b6096902a8513046c122802d15be0a2442d8ae706fe027c04e87fd14062224201843885131ea43ba81878ea61fac0c382e70615046e1b2811a83230dc455b411b82361c5456f411b8ffa27fc47c870d048a3a5c8c581f102360d0c1dc87fd1a2a448208dc0c501361c341228e9700aa015c03b807900f6014c85a809d100227e45008cb11a4a046c55780e51586122438b8abe82bf221c34340a78322029c8e6868302bd089e84b82c282bf47340af86a5014d057e8e68b9d014e2dcc0af85dd09a6136c1a68b3701d21a720c8c0a70e661c742658b9082bf2e4411380a6824f12346c88e6a8003008c44e89d71c820334498800123a9035e37a831f0e36057c5dc8191078619ec69783c7061e159419680d7163e07cc88581271556008c01d8ce31ada2084289816910fa4e9c4ca90b70c1a1aeca5e419199c60f1c4108d2f048a06441ae83c482bf338c6b683c71042144c06b82b5004600ec496830f07fa54646bb815f113a275c49882b50d8a1cf43b64191861e00ec06b802319c60f1c4108d6d0a26150206bcd2f061e0f1c1988021007624b46718d6d1042144c0b480d70d82064443e93a7119e24c439e83a083230c3c671871b0dea24b49088cf31a5e0f1c35b40d79a5e0c3c1e3833119c620840b48d6d0a2600847be86f5007624c406b837b018e2a8c5d193232c95035e1878ce31ada04d439b8d2f078e0cc47be86f5063e035cb0f8ba281af338c1e3882102d235b42898021007624b418792af255a21f444e88cf116a241406b81910511150634c89308323338c2f38d6d125a0c3c066893102760644a8c8d770a8229b238dc0070dea2e3467183c7104235b4289803b125a34bc1878375126232241e2823b274a4e9c39e94b68df32a8c5308bd08deb1be437a8ce31ada04d4496834f0eba0eb234cc2b529b21a621d6c03f10be363c3d5885107ea06bca8c82790eae15242b783ac8df31be41038b90869f1be41038b910df2338c40c803f069d1be637a8207000e029c0ca871d079a4a6411b857e8deb1be400382070dea44741a38b831a5e0f1c40c830f0e3617342ea8b9d02562c1238dcb7309b6176c54a46f999c63d9410386f5172200fc5c288190c7616ec2ea8b750be704ac57b43f38be60fca37acd2f19c61c84409835b1ada3da463043a187360e840c891528d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e459481fd224a03ca23ccaf7149a199c2fa8b75224a1a5a173c19f15ee04a40538c8305ce2dd434d8b850b9a2d940168b8f007a2192173c7f9014a320c2e08b850e1e44945b2819f15ee2e3c574803d1651067e0cf82e71711067e2578b110252029c2018a4d045a00b45c7839f16521c846814129807e2e14094802d0e422e3c407835b033e2bdc0df8269078211e45ba91250c760fdc4044479805a2e3c0948269007e2e140cf85f284d3098c61d8269109d067e01f802d171e1c847c086c1149a12bc8bb8d030baa17245888b5316522d9431d8479033e2e22173cc830b9211e2094c1290e1e0fcc6734129971218f401f8721025207f4337866d0f7236941758ea6825300fc0168b8f05ce2e2c35a8b750aa62d4c24680a3162227bc2578b29047a0c3409446298a9a225a051cb75045a028a1f4cedb16c90b9e3b983e90f560b9a1f4cd8f0ee600fc3d583e88aa72dd45c2895522ee2d9467c8af687d32144314875082ff05fc1f4413198be36442a94103838e040c09846958d2a1b7a469c51d078923265d68b9515fa2fe458b461d845a304c9a083f50c3a029a3bcc3890ef1155e2ab8051026d231e4b483c48ef30394a6884c885f30be4593413381ca0e142e9804b292604ca2b6d0611a321de42b6478788ee1e1a364c08312220c0a31bc5cd0c6d167e2cf86c8818720344358f810185166e11b859a8b3f08649f283871966167c1a048c5a976132245dc439055e1b6a45ccb2927ea2cfa3c3c7870dc922b628788ab82d61982454cd9b014d229659a851f1776210c450cca71bad227609a881c91370e8c421489984c232fa44bc7670eca0f12449c78f2d110bc6008808705e207ba443c1bd037231f41e24881a436359c1e245538aa616aa2a8c551170921f62b2852690f72e2443cce1f16a521de36c8b7690eb0f3c6514873a0422daa379c35d0e4e248c37948678a9a0f12432ca5316510cd626e83c483971cbc1c381ca834b2d4c356848d1d4a271c471833482c703e41b58356806300c40d2402b8062058a000c0310056000237cc02b0df11a66015869890c300ac9d34631806200ac31841fb806200ac0fd485980564af224ac02b0929214e018802b2685067e018802b033d147601580310a39106601580310831177e01580310bbd12d6015803109690e7e018802b073d11f6015803108f90e5e018802b072d131e0158031098d03b6018802b01d917b6018802b0bd91bde01886f68ac700c40158562810b00ac018808487e300c401583f0904f00c40159306890300c401584808beb00c401585f48cef00c401586768ccf00ac0188666902f00acb2f40fb806200ac07d4807806200ac8cd47e7806200aca1a439980560e623eac031005652f23e8c02b22511f36015900e8f9700ac79145af806200ac2d74531806214c23e4c02b0062388a379c03100561bca3d7c031005639b23c6c031139d11ae015803108d51e0e01593c48eb700c401596ec836f00c40db473d805600c443d473b806200acb754733805600c4895472b805600c47034727805600c490f471f80624c8a380c031005643c237fc02b28991b6e0158ab88daf00c49d846c580622b0235bc02b00624afa352c02b1d991a7601592a88d0f00ac8884683806245c22c8c02b00621642340c03100564612330c02b23f5197e018802b21611946018802b23fd16ee01888788aeb00c46044565806221da2a6c03117e51506018802b179d149e018802b1149137601580311141134e018802b11551346018802b1135020e018802b010512ee015887c897300ac44e406180560182253c02b113110c60158bf4878b00ac72043a3806242fa1c1c02b0062225a1a6c02b183d0be634d8aec859315d440e42a987c24b3c3194261862a2d2212bd64f175d094e5dc8b4917560e0c5d1424f8eb615240d3421d805600c4496831517ae419420590e526924e6429e90b1010602cc48289311fce0e8c15491be83d338645b8415d8eaa4e6201bc39b074605740c740358bfa35aa018c26100620b2455140338e3e1284395403184ae00c46c88c30806322fc01b8a8304ae2a2c1298a9b006a00cc0f48a93006229cc36b8a7b061a0d741aa8923143a1a046d08aaa806300c401981bf05f107a61298a9b04ae00fc55581e900ca29ea0f4c035110a249c4718c30806f07a412b8a8b006200dc543821d049e2a5a10ec34d14f608745398a8704ae2a2c1298a9b08f200b442f886b154e2aac7aa8a92869b094c01c8a9a868f1c3c667421d8962095c1298a9b021a08741ad834722be3b7c43585e0868f0d1c54b421d84ae2a2c543825315360d1c54b821d007229ea10ec0310066034408b821d117d0d1e12b8a8b150e00c401b824f88ce093c25d40978b82025a17cc36702310b9e428884f2af619ba164c369006a00cc6468e7c851324a45018bbe84c31a04555425384a62a2c12bc577151d094e5478253154600cc01b882e84a71b9c0ca424f92be08766c8926883d315c454741a5862e27520c8c7171bda0bac6734163805636442d480fd194a33f4421866b069649ea096c9af1655046e04886fc814b00b45c6409d813a0e2c62140a18dc2112c623409d8e3a1eec04e8007171e069401f871d0f761c042418703044608dc2bd8007170a2dd411e80a100362ca2050c1bf204e027c31e83f52015) (ReplayFast.packedGroup 6 0xb45c7801510be00fc5c2801b162200a414e8af7091a3cc45ba40a380aa1cb45a980f3170e005c5c486ad002a217c00d8b11072a27a4134863d0cde028a02ac0f3170e005c5c486ad005a2e3c00a885f007e2e1400d8b110ff2340c4068af70052098c134851b0c7a2dd40518cf907d100a68a68a42802f00b426c4015802a098c053801b162203cc5c387f9149a02945c782c1002e2ca4100830f06e211f200bc029170a21ac26a805516ca15bc00b405580522e14032886b09aa006c11a801501e6160c1194015814e00b45c781ad027203cc00d80150712015405f801680ab029c00a80f3003600a45c2813908060e240168b8f170e2c441dc83dd07be49444358065002e40fc2b48b890b824adc72d80550a321e5418582990ead005e5ba8029170a006c58880f3170e019411a81a5171100560148b85002a1734162401581e6006c0148b85002a29e47c985c105890056079801b002a0cec9bc8029170a21ac26a4015867e0cf489683b50236526c0b88015002e036a09cc1e116522e2c0148b85014e04e40328b8883c300b4079824d17162e3c00d8b11170e500ca09412b9f8e2e22014c67b003604ac13183c3013a2d9433d801b00522bdc1c485568053029c0798b870ff202945c7803d171204ac131801b162229345fc93bb04560df401486450c8e181430383348257029c3fc80a5171e04ac0d6c1ad1651072e1268f4e835b03cc5c3801b1622293420184b48257029c04e8b650256111c1c4856f06022bda095c0a70ff202945c7803d171204e40958b8a8273006c58880f327162e1a095c7f9014a2e3c053803d013a2d9433d856f245613245ba8e9b18e621ea093c293027102f66528788813b1fe4052867b0b062e3c31d80a700362c44526809d072e2ca204ec09d16ea19ec84b8583014e2e3c31d80f3170e293405e8b890dfe366a04ec0a7171e160c33d863b01e62e1c00d8b11149a100c1cb8365165202f45c486ad244208ac72d966d0f2e1e842638b8b0b5e0ee41e083d5143a286c13184a71fb2248c51f80bf11663764413810d01aa163200dc7f9014a027400d863b007e029c5c78b65149a1cbc435828b1d062bdc59480d10be9027604e8af7013f1cbc64c409d8256164c59481ad17120d840798b870256250c5a9809d021a006c016872f171e4494302860716ea08f40df8127013e28244d288bf07fe100490d93b3007604620d6c12b013a04340d6871d165244945ba823d037e1a6c053802d171e078404f412b813a19ec2b78b7510be154204ecb8510d600fc05385cd01e62e1c408880d070e1c74594856f17120c345ba94f50cf1006e00d8b650396283457b809d165200b43978b8f224a20345ba85cd07a215445c281bf025609a431e8f4283970274594801b16ca00b4397885f10d62e3c0538b8507a2385c50a888919325a8c57b409d80362d942b7859300362d941c38b750e5e072c42f862b05a9006e00d89b9057e2bdc00d9321005a2e3c11380a701e62e1c15f8af7003620545a9846716ea161c4bc8fd91b22283c94b8f65049a09a404e863d10f5089e0798b87057e2bdc00d881516a6119c1738b85263e17245ba8587142e25e200dc02d171e0b9c5c282bf15ee1cbc42f84191712006c5948e17141e284c7ec8d95135611e45a985dd0066089a23cc02d171e10645c4801b1652385c5078fd901e630545c3441990be1cbc0168b8f05ce0afc57b80f3170e10645a98479165237745ba90971dd911e623390d288330afc44a8af6844f089c5ba42e78d220afe17382be86031a6c5ba42e785ce2ca44f782e716520c045a98d0b0b8a175c84b8b85070e1e2c4d38ee286030b9c59480f3170e29342c989ef003621ac0538b89170a1ab4709966d0ed60c044d489a7134a3c2c6718ca50a16220439d902f10821e8c26e43019c261dac356966d037e119c7718ebd0602161a1a3d47f10810c064bc8fd9194a283c399873b28610b9e9d182bf805a2e3a13fc56f047903ce079804f10be029a094c56f16c9013e526802d171e013c5888403025200e459493d1073e2104121c2230f2a51a2094c7210252013c588802d171e2e2415f827f1bba090a15fc129009e2c440168b8f0ef2090a13fc0f3107600b45c7812910d62e142018b751a92286c6718a1d1b2a425c31d8e1710f64c54594419f88060e7a094c0f310d604a40cf8af684872ca452681fd880608b41cf419f907615442b78b74825300b441d8af7170a06fc0278b1106fa2e3c5b2863b15d22ca40748b890252084c34d857b16e904a6027802d171e25ec2018b8b04fe28ba027c83b0e5204a40cf830103fa2ca41c38219057e013c0748242857f07f45948bbd0432067c5b2812916a61ca40168b8f10762934a4683470bb62dd45c48b85212e123470f909b235a25ec8128d95080a2e2c3b3841883fb067c5b28729005a2e3c0fe8985291a176c5ba8f55170907f60cf802d171e293434b85f4833f04a4738804f005a2e3c0cf859f1651067e57b8a4d063e199c15f8b74825300b45c78a4d112a2bdc0948b2906e6100c18685f508fa196c34b4129912a2bdc394802d171e20ec1c38a47144a3c647268b850c76425c1dc81bf1e8503ce3fc80a505ce2e240cf8af70252029c5c78721101e11e45948387162203cc5ba8551085608d45a940f38e4204a4053819f171e)) (q (ReplayFast.packedGroup 6 0x1a747cd41178ffe280469289f91a5e0c3406888f11c32045c12481da828b0a7c24c40e396e238e45b74063905251a2009c0e30f7e11d471d87110dc20b9c31c94630f2a418c503856f099207c46ab875d09621e143d48d690742377c34480630b42172c2e9922b0786004c0a283b5076e0ee41fa859d141619a2009cb49169a2c845a58b47167a2bbc5a08a3d0025018e3ae85fd0c46018c0ba922b07860ed45a68f491695038e3df84751c761c4437082e70c72518c6ab859508ea35a43e780e308a10b9e23a852e85b71ea43f642d58f52114a169c75d0efa410c07392ec858b1c341f942ada93e5272154c417082a00443db8775186615243ab83a510650a56a5f800704ce0f84762863308520aa4afa838522590a4e40e88211ace0adc2888860851708c41ff835084d329345b286090861097e501888913ee2f9420082d30869062e219818b087509765b2860b0c12338c52689310d32207a0edc60b0c1234bc658858b065e0cb431781db07ae4d54253425585ae10ea120ca03111227dc65289f919c61cec1e284311082147446d8328847f0dfc1168fc2803f007c0118258836f0da42018c912772366a05dc0bb0071004e716837b13f22804821903319c640e44d583d70f3e1e7400981b6846703846284201940226ac4fb8ca50b790796a148e751cbd004e3028012817702ec2b8801683a3100c37940bb805e02ea054c56512d900be0548583005e0196032804e835b1d4ca1287ee815306b42c1802f015221ac0e882ad0b82005c040871521921ea4883838d04be15f4a6941d183a200ba054c02f015207462c18839009d02a60e88583005e005c04080a9071a1c54a0b41d1802e00bc0d68583010207443878cd30e1e07920e8c02f0b061f7413180810e1e06b401f80a710d620e466990c904021e540e842018e1e53c486f825d014107466d18a1d1436248c1a78b271bb62bb20d6c235005d042610088f081df08fc12080ef05ee422a017c1ad005d03a606a85bb116902764f482550cde0422017c583005e02743ee82630102029c30080e9078611ecb0095f9081604745078a09142a4cb48548917125622248c98591245104ee09d817791961502017c02f0e5a05dc2e28f810b06074459580e9009d0746017872d02ee17147c080a708063c641ad8a51063e17d4186839f184e2254232948482ef05dc00b8583023a001c3ee80a701d2098c1198b2a805f06b4053826903a200ba134c1d11656160c08e80170fba098c119c34f214d07462c1804f035a160c07441778b06013a061c17703a100e6016801580720a542108039002a2c0c44a81ad1776276c14a80e9166a2a741494015835a2e6c4ed829501d22cd411980148073276c0d68017010203a44ed80170fba098c06180390bb609a40d683c28073276c5b88b0304d22c74061828b0b8200e45af8b8108562eb45d28e5305890a2e4ed80c30bc215dc00b4269852a1c742658b8e8187030c14a826905b62c72134c1ad13b60a2c134829504c600e45d2835f061a2d7c0d68bbb13b62dc41dd8a6f1e12244c7028be50132088c1bb4269858a0a52090c2690381030e4ed81ad0242030c162cb35035a276c07440c396062d7c4ed8b7100722e947298b1d0e3a030a15fc70107890a6669884dd082509a626888de849717447fa4039807218dc0d6851f052a00e441c8b0300ca2cd45b8824b170209a400b4295835a276c090429396960a2e3ee8014809f06b40904039835a1c84125953b17362eec5c0804f16be100c01c8b351b36160484d8a1d09062eb44918dbf0e0d00e60d68b9b04962e040278b5f177600e484d8bac846706b45dd823316e1092e2bb8b8e8243020400a404f835a04845dd8577009d048636781210072276c360828b035a54ec5cd8b35061a2dc45dd8b8114ca36841e1824b07450a2e0d6927f0b3909a61f687dd0776098a125c63b0fba2d2a119c7dd2536098a090c23502422e3a113c2ef0529047608e8016832b03340698866823b001c053811d04c6089c3978195007a04b437a8921143622145eb82230f2a4a64a7883cc844f04741318007078600f40ca41e1823a005a0e5c06d07161b620d6c007002d069673c86a482e318b479c861b0522138a05fc379017d04e625c891081e7127c2b084e4817f080466440a381462e4400b8b8d06fe1ffc501888913ee2f94652840700d602fc4218841087210d440d81970f2a0d5c1a98223045a091c3fa8b891da251a45c340bf802e2e341bf87ff140622242038beb149a27e46718d671a2e1c9c4fb8ca51086065c03580bf097622d41bf87ff1406222421c8a011a4a27dc5f2835706a6092c18c8e190232035205fc0170c222e32052c5110b0d028e00b8b8d06fe1ffc4fc8ce31ace19ec5c88a03111227dc65289ff12ca2dd452680a30c9a1cf44d1899d05fe50cc20288e112b62e245f58841087201843ca81c10c12469440e8b530a1a126a051c017171a0dfc3ff8f01172101561e98f27208500a638b87b10322536a00dd11b002f006c58880f3170e00b45c780171652072c00d8b11002e2ca41b880f3170e08040168b8f002a217c01f8b850f56363c014826313d2246c2a194db061a3cf438a891317122f9430e402986e208045408d531e9e244c880875d12560eb200bc0a304c601543968b5301e62e1c00b8b890d5a) (ReplayFast.packedGroup 6 0xa45a9836900de030418089f919c6100c72e8d2913fe25944fb8be5194a366c5268d17010a2ca4420879502de05ec40e875d07a60ee46838c2102562e1c0478769078a129c045856f06862dd40f88c71144e137401890308117188c073807520f615a404584f5178e14a2095c75d149a1b040d080e700ea36242808ae1162204ac43041a1833613220bdc3d307722d940148b530cf6005c5c68a4d103622ac42c85010a1e01d4073856f06862dd40f886d3096e2e1c241848d0b4a2e24792870d1b4d05be00b8b8d08060da433d8a4d02de049e4fc8a0302f6338c4449429103d030600b8b8d08060da433d8a4d167e030418a83c10ffa27e40bd8ce3125a4842037c127078201bc59f4127824e0a8c00b8b8d08060da433d8a4d0ffa05ee4fc8e5d19c64dd4330406f802e20ec0378b64824f005c41d8b65018205bc037c3b907a22ca4037808f024e12b2037c06f1ad2086c6c48f3482df005c7bc8b8c8183005c5c6836922862cfa014cb650302005c5c6802917120da41a28b8f01822e44201830113f227dc5018ce3194a2224732884117161e540b785fd0c4633c42568b3e82df06041a28b8f0ad6172c26486a3036610d41e08b3f02de41ea060c181068a2e3c00b856b0b962e3443193c30d721aa42fe817b0f721edc3d585eb038e2bdc33980c11e8905ee0c088630d5206cc2fe885507ea0684404817b07a22ca407287e307221fba11ecaf700a62c420bec63502fa039c458835e811f09fc00b8b8d170e19ec3fe89f91a52338c90d8017171a2e1c5268b8b0f86227474688ad20cd00a638b823d16ca06042b58345171e00a40478b9110c61ec43f486b9058e1fc2014c18116ca0d145c78013170e00a420d82eb0eba0b5409a423d802e2e341b48b6500262e1c2b78b750dce19ec526823d16220a745c787fd13f227fc4fb8a030ad6338c47c8ca517ca22240148b91080631c4420921b1cba341c3ca82eb0eba1da43af87ed09761cac17e88df230e495c21c81c102220fc2175c017171a0da45c787fd1a2e29345c88631165227e4671921b1a522d9433d8857103e22ac1dc850f2cea3cd2014c56b10c600a214ec181068908f62b58181047a0d145c7423d811e2e4443187b11a4219d2047c0170ade2dd45c68a4d0806006c4fb8d17194a2f94318884116521e54029823d1e4a088c79d808e844b09fc00b8b8d16ea29346b381da830306041128b908303005c5c683690ffe27dc6c88180832305a428982b50cc1060614e8b750322218c0c0863d19ce21ea0c8c017171a0da443184a30ad6121c0c88b11171208b400d89f717ca245403dc07b167d089613f8224853b09fc32e8b91044b18f42018360839f52545944181839e0fd400b8b8d06ee212c20a8b3f062a06045a9856b090e064458895ff1711060600b8b8d0302073c1bb884b0cba2dd414e8b87082a2cfc1b482eb05a20fd431e8a4d096220044fc89f71a522f946c885b7228203fc07e82f5044a2c4438c887a844b005c5c68369167e27dc5f285b701fa03fc6ed891513f234bc33d8a4d044a29bc2a68b2911b252545c783c11cba0de60e0934a85eb45043f5875d027615949ea8526853b005c5c68369082a2cfc17a82eb28d226045c48b8b0d6a0de45a9848d053a2c4439287eb0eba1e1466c8b8e86f315ac39187f086ef18f400b8b8d17220fd41b48361802e33fc5c641cf835e128c20f41818302073c5c8435f9652002c59f41818f2a18f42018847030228721aac3d1073e0c34475434dac5213f2078d0e5272203c41a6419983320b8439e42dd85ba0d3e3a187450d76141429a88c709d90cee7888b8e8653039411e430b8ed210c2160c6ad0a16177a13fc01706d22e3204ecb9110c60272123ce5104fd060668b801a82b710042a0413ba8920c5c1a84101815a16da057c3bb061e24f449d8917125a0cb41cd8efd05be064c057815b0275002e1dd830f072a005c5c6837503020fdc13789f913ee280c0b0825f1a5e2f944448e4b065a24542db8e730866002c12380ad021e0402137c0171bae2e320c0c017171a0dd43fe8fab1405058659f89f901ae2e3c501888913ee2f9469783bb002e2e341ba830f04de18f40b08faf03022e245c283f704be0a2caff863f1ce61b242194161802e2e341ba8b3f061e0eec4fc8d2f065a280c44489f7194a24b45c882c10c9610cc21a8efd02c21b5c0578c7483032cfc4fc80d7171e21a431e89f71f5e06045c487d3171509be59f89f901ae2e3c00b8b8d06ea0c3c1dd8d2f065a392c501888913ee2f946528a4d04de41945c28b9110d206045c58285122a16dc72c8ddb03aa03f40b091750b76237a137cb3f04de005c5c683750b461ff400b8b8d167e0eec1ba830f13f227dc5018d2f17ca2224725832d22c60fdc48a85b71ce610cc9178247001602b4080c1010606243c45e426f802e2e341dd831f07ee0c541b48a4d16ea375c1fd89f913ee280c6978be51b222224725832d122a10cc0f891e504460754123800b05fa2c44240826f10f10c0600b918085ef005c5c68e0d002e2e341b480170bee2e32177c60906ea33343ff85111ea627e2173c4610d8e00c465f429f81fe0d4c0cc8f9a8493162cb2e80d483b71ffc4fb8cfd0c220cd208bc30d0ffe27dc5f28ca5269227e46978ce3126208ec2f3835506a6045c57a8611271e))) (q (q (ReplayFast.packedGroup 6 0x1cdc1e88819002e2e341ba80a3049a410a051c70d014502f640c8017171a000431d8e3881470f4400b8b8d06ea1ffc82189f90eba34bc35f408f811e19142a0409d81ae429a047c9f913ee338c6528383107d003e00784c880f718143b28f4480df1d9c1e490428033003c5c581d300022e1400b8b8d149a52bc0378b8f04fe1ffc4fc89f719c6364404e86070c0a01ec2d485a70032207c1e983c50146023c5c340a39a5229343578931016a153421f9066811f005c5c680010ade01bc5c7827f0ffe27e4671800f00322f54594881f077252bc4fb8d91149a2e140e98b8b013a01ec2d48329033500665268017171a00045c281d3001e2e2ca57856f00de2e3c13f809d00f61ffc4fb8d9100321d74126950510f61c3434a407b8ffe27e4671863f0c8601ec047409d802e2e340378b8f04fe1ffc4fc8ce3001e227440e88211c2e1d741dc8b290336084c2cc86e2811f1ffc501888913f2228c30386050cfe01541e288fd09ba023c40d809d08721474629834e813b0b9416e408f84aa4ef203dd25d078233c49ab93bd0c0a1d9c1fc84310ca101be00b8b8d000201ec5c8922b1dfe27dc037407b803652bca77885b1652380c1568160801f005c5c6800f00df1ffc6eb809d1651003e4fb806f001e023c5c4807b1652002c59f829b2a9a14ac5c3830d26b901ee03d94ef00dd027600b8b8d06fe0e0411e407b802e2e3413f87ff171e005c5c6808f171202745c386ad00f64db418a8b3e813b2e3c037800f0146027459f40a3853614acaa6409d93ee2f944fc827f002e2e34037800f07ea023c5c4871b062a2ca4aff83530426091c588407b802e2e340478b89140622244fc8ce304fe01bc00783f503a600045c28a4d053655343e087531cba07943ae881d103e397c5ea8605077207c440b8df5165101be5c8800f07ea000400d80bd13ed003e007826b002e2e340378b87011e2e2403d8b8f04fe1ff44fb8ca513f2338c0008b85149a2e449c98e69295e48ac6a48e9b08d62cfa03dc00100f648ac00d809d00f62e444fb8ca50eea38943a9409d80f609e40f5829b167e0a4479c8b91002e2e340058b290eea20dc1dc809d06b60e041a080e515ed02761fe8017171a1ff44fc892d062a0e6a03dc85b07c612fc1af406f811e2e2400b8b8d00de2cfc0058b29042601ec5c7827f05a61ffc4fb8d8917ca2714588407b8ef601ea037c019002e2e34800900d077205cc3be834d08ee01bc3718eb3165101ee0b8821312a211dc90c400f801e00043d5809c801f006412781eb21162cfc00785490ea2028c428811517b220aca54807a822b1d7459f8017171a2e3c13f8cd88147000404e400f8002003c04ec56f0ce1003e8458b3f0032093c14b808f1712003c18a81a9034606140f5863d0cde21445ba809d0ea211340478b89002e2e3413f87ff13f21b8c5448b86813b2cfc18a808f1712074c0008b85002e2e34526875d013a2e3c13f87ff208621bc4fc89f707960f246718be51b22207430280fa813b0a440aa878117b220ac0be8182811f006408a87bb011e402c65d824f03da0a5c55a87030cde0274556408f822a1eec00c80a307ea04543dd88830ade023c04e8c4d14322ab4381409d822a1eec00c854728da069c254844d0a3207b4381809d099a1682047c115002e2e3455a8223046e2c441b6880313ee2f94849808f167d045608a83f5002e2e340008b85172209fc3ff89f7194a3524a57411597221b9c39b8115167e1ea48454115862a102c13f8017171a00045c290d70ffe03d632389f7194a2f94060d3490e55028e12781af03da1314a5a409d811e2cfc0628001170a002c59480e515ee31b4a57408f8f7600648458c4d0536553412787531a821f6c2a2408b90b6339a03ec1b501ea045203dc00b165101de203873c808b04d49ab40298b12296c2c5850f08c20f142b2831322b100060008b29005252545c7402980022ca40228403002e2e341b480290ffe280c44489f717ca32944fc8ce30b0619ec5268d671082366c683807707a601ec2d18c710c22089412082e30e9501ee00b8b8d0052160c1b4800116521ffc4fc8ce313ee32945018889008a100c6b3807707a6341c6cd883b0cf6293405182f7078a10c44cc890b0c9a01f40e24077886a207c2198821285209a436b4045802e2e341b480290ffe27dc5f289f9125a338c5268b91292a2e3c6b3807b16a601dc2aa804516ea027417b8b3f07820fdc18a85b724220e7412f83c5016631f2022c863002e2e341b480290ffe060452680451f5a2e22022c9f71b2227fc610896513f212347c480ed03be39ac25b84bd01fa11640228575111d01de5c89495171e218c00b8b8d06d21ffc501888913f2338c0c0807680f72e44a4a8b8f10c6005c5c683690ffe280c44489f919c606042b5807780f60f0467883f7086a17f4887400180162cfc19d83d1061a005c5c683690052160c3ff8e39208627e430586091a5e3aec78e82b500020972014c67b002e2e34526827f01162ca40148b8f07a24bfc1868e3920860644634402981162ca45b280291722060431292e7284e21740058b3f00ee0f9429086a10b9e1a4c353408b84fe005c5c687fd00522e4403d89f919c609fca4a8b8f0cf629341e08cf107ee049a037d25108ee2312014c029171e3c4459f800b039d00a600b8b8d16ca) (ReplayFast.packedGroup 6 0x24ec11a8b4f07fa0f041b8843305fe10d450d8987061e02ec5228443012e2d8c683847d0cee149c0f980c7021e4a842b24065801e01920b7cb2b01ae24820b0c1eb03f10556003805c82a300c4253412b892e3472003c007000104a60a88000801f15c4007411583e615d206fc02100460cca047c263169101760538bb880370dd49a6401788625032005d41b094d000e1e883751c721ffc82186070c0a27dc68b8767194a1c9c218902f080a023a000c00b0806005c5c6800b00022e1400d8b2904de27dc6528d07140622241ba902f17ca27e46978cb1149a0c349a38e730a82000c57b800f16ca1a1c71940038016005c5c6801b165209bc4fb8be5140622241ba89f91a5e00045c2830d1ce632949a38d4916ea21046838875205e2934086865f00061a04094401b802e2e3400d8af707020174645408b9f92488c1e2405d801632942018001170a002c817801b15ee022c42188411a0e037c02e8b8e81bf00045c281bf002e2e341c0800b149a1ffc9de91c31402280c1e989ab111210e416c8733015b3bac811405d80022e140df8017171a0e0418f88190ffe28045018d251356222421c843505b214741578909126625c41ed805d02ce05ac3468de70ab5006e18f800b021a100c00d8819001e005c5c683690116002c0008b85149a2d945df89f7140632945f28889205e366c6d088411a0e02b470c86030cfe17fc45d81b6815b02b445780b101aa059c65140b18162467a056c8b709ba323c17183568037005c5c683690016100c18f8001170a29345c7800f16ca18ec5df8e8723860bdc10089f71cba006c4108ca507a6341c2f6886080372e3c000863b00362082045c017171a0da40568017171a00045c2808b171e002c1fe87ff13f227dc5008a03040232945f289ab11122f5c8328d4901be0454080412787fa1b5c21788cb08620a9490641158f2a0ff40008b85149a06fc90e84390d1a0ef41df82fd0a3a15541e285590f0a2d4c39187ec81bf005c5c6800b00022e1406f87ff13ee32948328bd714062224056820113f22d941fe8a4d170e04540df921d08720ef41df851d078a11a42e141158016000400b8b8d170a1ffc4fb8ca507fa35245eb8be5015a08044fc81019a0e0c5410e80030cbd037e00b8b8d0002002c41d87ff13ee329490240ad802e2e3400583fd19fe005c5c68001170a02ac1de83fd1076293484b86470c8a19fc3ff89f7140632944448bd708720b642a08687025102ae1fe8c9127724192045c27f002e2e340008b85149a0f043ff90430166144ca10400b801e037c5c7827f002e2e340058b2901162e1c0008a4d16ca18ec3ff89f913ee32c46718be51b22359c410881d07720f4c08080c503360cfc1a18219072604342c38511078a129c45980d5016202ac05685790d6e47d45ba4101802e2e3413f80010ffe27e4658857281bf022c5c3800b1652005c5c68001170a293406f8b3f02020ee4971850106d22efc059c31507ee27e44fb8a03125a2f9444485b707360e7421a8433054a02cc44341019f0a2e4206fcb9100162ca40458b8710b6099a045c0df001e2d9400b8b8d00022e140458af71d6a280c4448a01135627e46718cb1037e0e040058b29172229345c7863b1ace015440e810100c225dc60a815e81bf005c5c68001170a022c57b8eb5140622240df838100162ca406f83b907c2239421a40df9722037c3ae8ec481bf003c0058b2901be2e42072c6c71b9d037e00b8b8d0002216c76294bf0c661dd4afa8b8b03e23b4a045c017171a00045c2800f16ca002c5948b910116037c2208b8f01ca2cfc42d829481cb022c0078b65002e2e3406f8001170a1fec501888913ee2f944fc892d1a5229341b4831507ee16dc21a8433073a0e6c09d81bd01660a944d88ea1110d037e5c8800b16521d740458017171a00040078b650ff627e449680e50fea1abc06f86c3171617f431d8d6b0ea609ec59f41018eba14043b48b8f25c63b12072c27f001e005c5c68001170a2d943fd8a03111228044d589f91962022c086800b16522e4452690a312620c5451f8317167e03941ff8101017a06f48ae86032cba1a3423085750d8904063ae876b171e0f8476240e5a14610d4a1481bd017b129c41388b30491022e00b8b8d06d2002c007801b171e0ee45c8808b0bfa216c41a408b80022e140078b65002e2e343ff89f9196202f4851808a817b27e4658935f16c9022e0078b65002e2e343ff89f717ca27e4005801b021a29342e1846716a6022c36d84a7116602f408080d4817b2d9400b8e191719022e0078b65002e2e343ff89f9196234a4005801b171e0ee45c883bd056e30745948b3f05461b045549069225a3ab4588821f11722814aa68b890f8a127c385401b802e2e340008b6504fe453c3ff89f91962161c086827f002e2e3400087ff13f2338c40e83d3149a0f543b484a7116632c440c84610036000c06a85728037338c40e8769267e158c70c4019982a057c023842f04b1003e00c84c880172e4400b8b8d00160dd459f800f171e0c34045801b03560392045cb91017a2e240078b8f170e3ebc162808a817b045405e40a9815213b208ac30d002e56b45c640e5802e3b0c5c640bd9716003c5c7800b167e2e4400dc7ab10b60aa4428400f803602f40078b8a81470c4c2b2401b8036028c0fb8b888147)) (q (ReplayFast.packedGroup 6 0xc4c0a082bf143a3f64916413d82aa078418680c7028e04740be813d026e07cc08e817d0eba073c6b581950bfa12aa0cacd950b4e14b47ec8d6b0bfa161c2d9937303290b4e28685130a22505497b42bf80c227643b841e183e604740be817102f61d9c3b2809f00c212ec2538977116a07841e880a702a90786300809f021a05ec18c803101aa16246c98cb1090a123c4d3963a82ff0c3406341758e1a0be20b6c43d0a99051e15f814705a605c40f0805d0ec61d840be81a902ea0c441898141143a3f640b68325064e0c840698025278d05b60be85890c0600942c54141863e05ec420902f1a0e0bac0bb879f03720f144658687058e034c1e7814102da24ea0bac75d02e21d843b186c1036e07841698147057e06a4047805d018e35ac0bf8175155203143ae8d6b0bfa05f47638a1d1a920c06028811c82ef21043cf82f682eb023c06383e102e21abc19c817706520cd40ba833300ba37bc20f82d106010cd60ba820f06650c0618c831703e217f40be817b025210f4018857512ea129c17b81bd143a28844db89ab18b6057a0bfc147011e1b040db875d1ad617f41f081e105a60afc0d48583067a0cfc0bf832929360c04199c26f00e90ca61da876f02c10c0618c8317067e0cf402e817d02f60af410786fd01b60b4421e8575180e0bda17ccfc7016d0bde81782f59a0e15020bbc09102c2046a01dc407080a3bbc01d864502ee050201dc0d106e606fc20384051dde38cc2d88645130600ec1e788a6857f0b4c0b881e100ba1d8c3b086af02fa05ec028811d03e623544d48a1d18e2457415f883e858f031c0bd88411a0e0bac3cf81b9078a0b1c75c42eba05e1c044204147828e0b9602881f2828f05c40f0814700b907e620581f91b350b7630184de85ab0e540e742d3801e033a0dcc1bd03720cd2163c35d018d0b162fe882d28ed0ab66b88ee285531ad43cc8c96854b0f4c218408786d20d940c04063810e018a0fdc1c904c61a8a02cc05903f5027e303809e82631fd409841498fea18ba076c48d01d900060a48000853b17a400042978c42000214ac5f10001052e0a58000829f053c00042938bf2000213fc5ef000109ee279800084df187c000426b8cb20002134c6550001099e329800084c7185c00042618c2a000212fc6130001097627c800084b313c4000425589f60002129c4f7000109462bf8000812f1fd404b41fb8a1e07ea00fc01f0f99093e1b19346839b02540e641e983d204da126cbbf019d0656284846c80fb0d9c03e402180420652012c025104d008e011881680e701cc63c424baaea0172079c71701e5091e38884d684831ecc411423d8e22138211ac007109108966d7817a843f35fc0bd421d88961292103c5fb000107760ee89b0840b05bc3f441f98776433200ac01523c5038e00a80e283ef005474941f3802a224a0f0c0150f1d077e00a889883a70054b2b41cf802a09820e5c0150df1071600a825283870054919407f802a01fa0dbc015197106be00a838e83570054b7841a9802a3dea0d3c0152db1068e00a8be6834300547004191802a0e4a0c0c015163505f600a8b9882f700545304173802a178a0b8c015176105be00a886c826f00545db412f802a2d7208ec01516fd043e00a85e481f7005461540cf802a2dba063c015166502ee00a8b00816f00545d54071802a2e8a00bc051002a2e645db8b6f0c02001c02e8a610e6e2dfc449809f2752023c00080a707a6005c038850109ee0f1429b8bab235a02ec50e8a1b0dfe3f646718293016d02ee817866b09b9029e3008ce0802f00543008a612db20f4c12883f51086366450e8a211fb226ac05b8e270d0a12cc2968016813f0f540de8f42813b124c82286ef0f4d025e35886b301f50206398804b0bb24fe2036c01506d20812027c015176e2ec44e58ba2807f134c4f2403d8b0e1624067882680732c845a58e39011d00be6c08000805b1ff402e4015800e0784131803d00720f0c01c80a7005a005401781e104c600f401f8b2501ae286c83280010aee047201fc0bb074e029c01680150ade00f401f803903c2098c08e809d05f100f601e80ba807f01b404b803f00da0204027810d071a00f6016803d0029025e01c802d002a047404b8a1d000e22a2040c06d009e043401c81e104c6001c053805116ee00b400a83c3005e047401e8b670102232204bc03903c22ddc027810d025d02068328447143a49d45aa406d80a20204016801500da00e45bb81e104c60e1c0b781ca810300e40168015005e2d9c08e81e104c61cbc5bb806d172a203c125885f16aa029cb59906480db001c01c8b77014e0784131871d009e043436c8923143a2f5c000879518190196265800080a315dc000404f805a00e457c8015005e2d9c028804f172a195c0178b670baa078413187151f020f0a028c03915f20054017809f16cd013e01c80150dce0784027892100d9013e01c8af9005e2d9c2ea81e104c6035c5958389026e204c3968050807f00b400a802f00720784131856f16ce2c340408b6b22025ac201cc039005e003c01f8b25007a013a01fc065007200bc0078a45017600fc0e18af2807f00e40f08263007e029c103893b12420f041fe8373086a0dcc872810f0be9019601c802f001e02ec032883915e5019601c802f001e07841318b0d00ca2c9401f80a7040e) (q (ReplayFast.packedGroup 6 0x1d62094c14b046e41ec094423784aa1d42118c4110f4608c41a3420d841a08dc140425d84ba09ee9f9825082eb1ef40ba41ef83de1d4210ec751095a07be129807483d7329467e8c710a81078636586d30d660acc01141cb81fe03f40e541b7916209420d3c63d03f5067e29f8250832b166c128417584ba1d420a3c25f04c601d2091c26b04d2004201dc72502e9009e01d802f004e3c440db4027804e07dc00381a902e2017401d800f019e00bc36081231e2204da091c0c7061a05ec3b38765034e1c9c0cf85f5122e45bc00680d30fa9009e01d802f0eba07840db80270bfa097c131925100ea086c1a180c50329009e3ae802f007607840db8123004e03141a1819b0436087419441238eba00bc01d81e1036e001c0d49251028e07ac09141ed91fa0b4414341eb800e06a402e81710a2e11c40f58129042607bc8a58223016e005478641eb800e0edc10382511a12084cabf4147a4a215a4003805d04f20ea40a38517040e09441358269042607b4abb414782e23e1c29480b7002a13a435a868f145d009e3ae802f0076078409b81b702e2003c067817b03d6182c1cc8027024752ec128402782e2001c13d844f004e1dbc1d8952f1a12051a013c3ab029604a40a782130336009c80c828f2aee0cf464e812300ea157c13486a284f7001c0d4805d02f60ebc08d83b52a5e0bc4094843d006256c405b870d1f0e112c3cd41eb8eba00bc01d81e1036e001c0ca81eb075e046c1da952f05e208760a5812900ea09ec2b484710a5107ae0ca875d005e00ec0f081b704f208748a58f8703d60ca40a58791025108760038137035205c402e800f019e05ec10e41958eba00bc01d81e1026e001c0db81a902e2017400780cf02f6065410d82cf229609e410ec0b7002a1ad4ad88a2f265a0c5c18c8a1d14360f547ec88a3112e16343a489690a9a13ac8eb41e184c235aa0cac2bb060a1bf20bac175030100ee01d81f7018e023c1fb8171032a06dc09b86c101ae24ec50d8007026e05ec02e8727145e245c1aa4195805e1d744348261106105566c38070807700bc01d9495036d00ee04781710eba05848a5815500750586109825082ab0fdc05b81af124628740038a2f00b9051e7bf820682830cfc1a18219032100be0aa814700e21d740ca8161018e00bc109914a805f051c0178171001e033c0ca8161018e087404780710eba1c3436e845703c201c40be817b0eba180409b83fd22960504109892d0af6286c6d0811c843b0584063800f019e05f43ae821d0bfa18046b58136843b051c0b08071032a1d7438686dd08ae031c8a58213001e033c017817103c3161c4bc857b03e60aaa0b0c14702e200bc0078161043903ae008868901d6078210ec18100a2033c0be817b023a07cc16982ab12f22694489922d055a161c10e83a30d0a471c41f866b053212cc39c8ce8855b05ec3008ae5057d0aae6528cbf0e7220fa11cc29700e908760be817b023a07cc44d4161832a051c038875d02b2031c389817b02c20874381822304b6067c91a8136843b0bf40388159018e1b9c41d817b0f2a1f640d481f710822874511891711120d542198f91026d05863ae814700e2003c0ca82390e2620ec017821d0f2a0aac3f9816f246a07c40b080710eba0564063883b035207dc4208a1d122e0cac1dc83bb0dfa023a155c0710fae1ecc0ac80c70e2620ec0bd86df1bfa07c40fb81a908fa51bc09b421d8e261fb436e821d019508e638987b504720c1c38287ed043a1b720cac02f02e202dc028813c828320643ae85fd0a26180c41b83b907360aac15f413d83e6438a06cc501032a141a01dcd89030100be0a38171027a02ec003805d0676060401d817f0282100c18f858306fa05f40df807102f60b540478597005e04dc3b3880907aa129c1e2806111660bac4bb8a1d1442230c4d580d90086057a0a0c14700e204f40bf803b01760cec0c0837d000e05f40b8875d0b2e04dc0b7881b028202dc009914b15c21c34190414180ba06fc0d48ec0805f1d742808765005e04da01dc13d01760cec0c0837d000e05f40df814702e2033c15680c7078603440a0803b0a1a144c2888d7282830ad415b8d5f1e4d00ee02e817d15d20c4c0bd82bf0c0600ec0a042ad828e01c409e80cf0676001c0be80bb037e1d741a0821304360b7438686dd08ae0ab409b816f0c0241842c385551a710ab60be8345055a17f46b581ce855b0ab42c343458af607ca16ec13d019e02ec19d818106fa001c02e817d037e051c0b8817b016e0d147608a2f056e287450d8a2114463f6467189ab11123bac21c82ff069a0b7415f434d8c021ccc7714345800e06a21a0c14700e204f405d833b03020df4003805d02fa06fc0b8875d229602dc1a08723025e010c0d48ec1145e0ee42614341816e033c05d818106fa01740df817b0eba1b9422b8341026e06a47608a2f077228744be883686831d9c3b286010b0e25e46588fd9194a269c5078d050e7628ba19dc14700e21d746c4817e805f52840174339852e0cca19ac59707c20be619f833d29360ca209ec13d019e051c03881710eba0c3418b8319018e165c09b87670eca5414097800700ba15bc17c4321843615b217cc17d02f604740f98da1013e28742538d95228215920f0c129076d04f6028813c832b09e4a5083ae828301740be817b061e) (ReplayFast.packedGroup 6 0x3e1c22b800d06d21ffc4fc811f02a62caa08fccb10b0e24c42fe83151ad62d0208dc7ff048627da05ac22328d100be0078b73001a2d9c1b487ff13ee32946d0805116c500a6014805d023600540e1802f018e01744688282805f0034014805d005e05c40e1811b016e005402e8071001e0a0c72d8a1d1436060446a88a3039e08841f0811f04f20ed40a5949b041e074c19940a982fa05ec08e81f3027a053471791ad016a287450d8fd91b2a228c85185a704421d0424981e30151046e014800d005e05c40e1815b00a201c400780cf001a05f40af811d00ba01c46cd8a1d143626dc6ca88d51146169c241805d001a05f400780cf1c9202d4373817b039e0c5c1f083b3025e2b5438b87470e8209e43ca93f502365434382415f818e01740d481f7061a24c465f893b143625e44898e7321460b1a0adc02900830034172402980521fea01ac1bd02ce057c21d843512e20b5c26e4029940226ac4fc800f00522dcc0068b9d174e2ed401a915d02b62cdc694877f19621abc956804082b70da401a800f005200345ce8051176a2e9c3578b831f360d9c5d386af13f224c405a831f16e629a440c83950cfa0d2c14c403580522e9c4fc8cb11a52003c5b9800d173a2ed43578035166e4ab4916877f008324c418980250b160c9ca92403586d200a45da804102b6003c00680351739047e1f0838520d210b419e80e104de227a01ec6db097253a201ac32116e62ed45d386af13f224c418f8d29175e3a8431e8a01135627fc6108cb114d228fc33e8e79062a2d344388b61006a2c1416785c71eae2c7c241853919be16d413080bd037235ac301965d058a1a3422b811f1ff500d6501888913f234a435781bf006a1d8c7338c58806b32c46948261006a00f20adcba7175e00345ce86af14d22e0c321811993f224c44ff8c2113ee04c451f867d034903ee357876301f50106028800f00522dcc5d38bb50d5e27e451f836913ee3644658800d173a29a440c8b83126219f40a9863f06ce0c5459b83e1064221c45b0871700820a641a5815b057616ac37b912d2d2501065b08b83140234944fb8d9113f232c45ce8b7314d209141678b0502e606fc07c81190b56010402484831f8205b444642cf870a0b14216429993f232c4501888926c6428c69486af01b21b6c98980bc851f153434f858a81f707fc36640299e420144014864116fa45e43208b79051e1ffc07d8fb4851f003414c40fb8c8a191c3cf87010a8220f43208a49001e2d8c3ff89f91402280c6948cb1135622244b88ea101b21a1c1e2828f0372156c21a84670b7103663b18e750d9900a6028800d172e00345c986af005203640fb8dd51d8503660068029059e2d045c98dc3001a2ddc3258649001e2d9c3cf87010a4e0a6407d80d913f2280c658888926c503664c8800d0d5e003c5b38a51103203ec7618a03063a0c6c444856505e611849718ccd0a02183a014c00d16ee192c324800f17261abc5b38a511032036419081f7165603ec76189f913ee280c1888cb11a5e228c652888900520c4432586490f3e1c0441e852711b20c92190d4bf2a020ce206cc00d17260c847db402990820fd420280d909a2149c26e8995014600a423080d30c1e3332190c00d16ee192c324800f0d5e2d9c528879f0e0220f429388d9064207dc59580fb1d8627e45018311196234bc444832580524d8c068832506f10c861908dc512790c861f0800d001e2d9c40c82f302ae083c3fd89f919624d8c1ad82c485e72d9c52889910d5e1fec4fc8d2919623a841e2860f0ec651dc19086cc843f087c51c428f83721a1c34642879b422d8a141c1a9108109863ae8d270d96055c012418f88ce3212006c36110d20984949835f02e201740e1800d016e00547888301039e023c130886923320a3c14380bb0c7a15ac179400d86be01c40e1805d02e206a400780cf0dce3c440e7808f126232fc3fb89211226241ca4a80c703ee0eec6ad888522b629bc77e839b001a063c1418c251199090e6528be51b46090c1a8435f86be0d864348261213d0d7e1b6835f1e220d845da8baf0d6a0d9a1b6d49503ed0d861af8f1107ce003c3ff89f913ee34bc4968ca52bee210c6d18349292a0d84751435f86be1e14434870d0a463e1a1afc35f174e2ed435783691e220d9ead48b4c86bf52540fb835f2a6e1ff44fc8f1122c90d965b686af16d10d861dd859086bf52540fb87ff13ee329478883e723e6368c6cd87950c7a09844fb8be503ee21a441a8831157a321a1aece8504a10d3e21c8ebf0869072e49181cf11aa4fbc35981ca869b01b4656808683971ac40e54347a2b232d49b143458d5a054a1a0c3bb1b9227e44fb8d2f125a32942c88bd68677118443e43299a5232c44988eaf18b50c861ad8e74860f19ec429415d82ba03fe32580ff1f3507be5ec81ee853f0a7c818803f807e1e92182d65d0f050bae10d8bc485bb24843ca892d242d028e18880a285ab4cec59741298252053c3d642d38f2a32aa167cb9d07fa2d0215fcb05169a376c5c142bb87ea4fd41f3420f9a4e35aa0e9c343041e074a10acb9d084a3eda0e9c343042a074a156cba71a362eba155c37f163d0a661b481f282b70ffc0ad428f811e073c9fd4287825e01c43cb8737004e1ad466d8cc1023a15bc03f41a183421d4a140c7470e861e74276425584a6))))) (q (q (q (ReplayFast.packedGroup 6 0x41c09a956e821300240838e0502a5041e0838b36820b041438b88290645041e3fd8051164e002459a8b31165a28e44fc89f719c6329407ecd9119fa09b490d85ec80d3001c03440d18ffe030e68b863080d301440048069026e031c06780bb00ba294c08e4069801201a4083800900d207dc0618a55174a045c5d340c380d2030c0fb80d1160a08d458f80fd1005034603481f70212087c3ff89f913ee338c6978be51b22179c957812d01a20c3447880e51d8504b657a861101fe046604b8152821300245c08b0301f2147c74a8bbe81fb30b40844069818607dc5768b2701f24e3c3ff848313ee2f9403483eb1eb21a2a061c00901fa030c083ca4516e62bcc5b8866716c5030e0fb810701862e9c39a8bb4818704d40fb9043043e1ffc1eb89f919c62274061811795f62de407c81168187030c3e38afe81871ffc4fc8d2f196203442c581490185041e0048e052b6d03f600481f70ffe280469295c113ee32944fc8ce3166a2cb45988b37164a2bb4593921b01ee03d667e85ec81873b0c30c831106260092046c64500e71e74695403b994a40bc0154035811a1ffa017cb43167638c459c4009800e0022014c19105f1003635a8118801300a40178775001a003c01d8009006a031c02e808f023e2a7201ac00f00521dd4017803b0012003401a811f078500d600681f723e60f9c014800f169a2cec5a08bbf13ee32945f2934106a635241118035168a57fc1458d9b00832efc501888902a900d63d4946880131dd400481070e462ab412995cb12a2374c11c402f806a01c400780cf00ba00a43ba8737035200bc06381f7061a010401d808f0776210c0fc8a1d1436288c13c8917125a22240d08f1d22b239cc7f38a3f25b100ee014877500e600a43ba8129294206da017c03500ba00a401d808f00e200bc05b86ad0572010601a804081671ab43ff89f7194a27fc61089f91a52142c956815b0a4e1a040518203059901ce129827a806b00a439b800d001e206401a8a6916e62e745d38369177e27e44fb8a0319622f944448073175e1ab405983e7169a07940a189c5045e03d477a90a3018503d60de83bf0869030e01187d11cbd02ce356803b02a62cda039c029001a08d4017813d2b5500d60148737001a003c07e814d025a0f9c01a81f700e647cc3ff89f7194a27e46d180b3018603d4498415b8d5a4db20aac6450c8e134404188bd12220d3c0df867f191e3862096c02901fa07dc3ff89f7194a100c3ba88410f2a04b20a6c00d01fa07dc3ff89f717ca32944fc892d00521dd439b86e70f521d4c13c813d07ce47cc0fb8da3029a40bc818872a829b2d0466a8b2a827b00a43ba87a9025b37ac12840fd8ff627e44fb8ca5001a003c0178029007600d41f380730e6e02cc0618da32cb603d6375828903cd030e5a18a3d06d22efc35689f913ee280c1188dc91962329444486450c8e0bdc0f285270d0e4db405cc8c1006102ce5a287fb06d20c5407a90d680e72e4c5a08b9506d20c543f2403596ce2dac126840306d227e44fb8a03194a2f944448b3b2a9e41944e28db5081a40b429e810109ba00d201dc77502520f846b583b5052e09bcb14402f80521dd400687a902ea4c3c11b875304a64b8c4a88297053a0a540f7821d05220af4146841b0686004406d80b9018606c2014c02f00521e14360800d0166287448b803b011e073c03980c703ee0f0c1dd832b03e20552039c02f02e2017400780cf0166287401d81cf22de023c0148a23111236544918fd9035200340bd8785063e36240c08087035e37642db8f8700a2115c08e81f326c63b7407e828e807700a4017805d0166287449189171fb2286c00780cf0076031c0fb8885061a04b40c0822d016e056c498403b805200bc0b8805d01662874785803b00e60cd40968190816700bc02e800d02fa368418040738f0a35ac14b826f00ea086c1198aa8806b06fc484834e805f00bc0068bb5172e100c5df89f7194a35240288b7c805f014401a86b5005e00a43c2800d00e629a45ce8baf06d22efc91a8f8713f207c422b8d2f199a17f42ff883707724ae405994ff166d01ce01a802f00521e14006813d1f0e115c0398bbf07ce1fd43c2800d13f227dc658892d194a161c6d18d9b0bfa1cfcb40883707720e6a039c785001a01cc0fb87ff13f227dc6588d2f194a05340adc785246a3e1c0f8845721aa4ae20a6cb2b135e366a039cd6b06d217f414b826f1c320bac03a4035805e00d45df80731dea2cda096c785023f1c941ae4073977e27e4658836900521e141b38d6b0bfa0a5c137827f0b1201d40628072806b003408f812d006a07dc3ff89f7194a366c3238645043e00bc09e85a30ffe280c44489f717ca32944fc8d2f1962100c51f8e6510822cbc3cf830d270621d4739865f100e075447840358ff627dc6528d9b0ff6003408f812d005200bc3c284031cca21040bb879f14b227e451f83691406222450089ab1962191c322867d126215d418a83491ad617f414b826f1c32161c22e807508b200d41518d3a827b3c8497e9538825b4bf45ca411f805e00a4006923503e2047c09e81f70ffe27e44fb8ca517ca01440fb8d9b205e34bc3208645025a100c51f830d11e2197c420413d823e1e147c3845702b2014404387ff13ee32944fc8d9b196219042c389310bfa35ac3aa411f8f0a) (ReplayFast.packedGroup 6 0x1740be80cf0c02005c013801503523442020c00f008207960b68b9d01c70794ab6404180820346595817314a20342020c01b001e1b0400180a502ea1ffc4fb8ca501c6091402040e39b420592020c7ff13ee3294a19818917ca168c0f788430082356a052c7ff140226ac4fb8ca513f2338c658801b0d821804743899f0402208468282b71ace17b4052886080071ffc501888913ee32944fc8d2f19c62c940bb8a4516d6038c5ea90351cd20f440019433205e181426e8861115e015415a81bf1e2d086e0fe8180841f18c4598420588065852101c11d0cce02ea0e8c05d018e04dc0bd81d1016d07fe380904709b900260048204802f002400b404f8012013a01cc0090071038e00480e283f300247f041e9801207a20f8c00909b507be004851e83cf0024426410b8012042a0f2c00905d1078e0048e04824b002409241d580124f720d5c0090355074e0049590837b0024ae641a38012068a0dcc0092b1106de004964c83630024b4b41ad801258d20d2c00914c906860048bb282df00240b74137801204da0c4c009166905fe0048b0282ef00245b8417580122eb20b9c009173505b60048bba82cf00245af416580122e020afc0090f25056e0048ba482ab002458e415380122d2a0a6d0051f4a286c9628c80827b1dac185405b99c6385c5ea851313ee329451b8c71286615044a389490eda016c30641398ed218147a2412d8ffa27dc65289ff184250fc4fc93930d5a34a4671812714062224096806b080e397409c834e825b1ab4285943f0582020c1ea891102ca38d2093c76b103e0acc3664117863a09b435284d30a8225bc2ba84ef0891041e3ff821f0185034e1f387ff043e345c04240c1ad02366a05fc405226901a6004806880bf00245328b4b2c6a0c3c1dd88a117ae419468380af1d52202c21a82d90a3a2424181805b00be39cc8fe81268167100c1aa40a78eba04d43d487530ea2061c38b944b195206b2034d53b114900863d487530e2e15ac01087ed05da509200dc00f003501662059399018100ee0b586cd131a0acc33040218ad61c5c3f4401b800e002400d8068803f002402e817d026e07cc053401b8012006c5928b710ff6345c522803a803707dc004805900362e94a948e391659006e02c801f016602fc00487ff13f234bc6588b5f02162e6c95689f121460ca43fa86b10036008205fc7ff13f232c46978ce3017d00ae0048b9b177632948178a652a7600ac5c040b380122cd45958b230c02468a00fc1f70012007c5b88b25148a1ffc68b803b800e18c45b9401f80120164096801f174a54a471c401f800e01643ff89f91a5e338c658812d003e02fc00487ff13ee32944fc8cb114ca2eec5d68b9b286640bc91680b2803f01643ff89f91a5e338c658812d017e002402c812d09622994186801f006600ea05fd2af01a602fc08340d38ffe27e43fa8116817f1acc05f403b80122e6c5dd87ff13ee54ec01d8b80817f1ac404d802101ca0cba00fc0090ffe27e4697967313fe23e46588b9b163a34f495680bf065624c4789845f01a61ac4851871f003e0abc010412d8012001c59a8a3916562cb459b8e870c021ffc10081350ed627e44ff89f71402338c6108ca51356208468283d50846177c16a8b26812f002409b91e70da1016600381f7012e0164067805d016e01c40bf8009018e04dc0968009026e031c0bd813c82931824239413d8d5a24c465f88d51382286c4d98a090e4e142caec873a825b1dac1eb8203031104a61ec860b01a6463a08ccad110fe28bc17086a4822f34a46588ce3255a24c495785e706260094204858a812f025c592805910e6054a04bc007012d04260a5903f0251025e0848ba7012e00245d28a5501861fea084c059012e045c1b1810906c601643fe89f91a2e34a46ba8630822f00241a28bac82132ebc3568107900227e495687fb13f2338c957866526da0c4c0128d5d2845025e5968b3700b22cbc0288009166a28e459387fb235a27e44ff89f71962338c6108ca51b22584c13685df0ed62f2c72f4059800e002402c8069819e01740638071026e05ec0fb830d035219dc39387c908fa3f6495886b10406026c0104059800e002402c8b7116e62c940fb8a4501a10166028809703ee01640348ba716f218440a980ff0ffe27e44fb8cb119c634bc6528be519fa584c11d824f216901a602c809703ee087c3ff89f913ee32c46718be51b224abc2f380d11706026c03440cd8ffe27dc6c88ca504da076a034d1ef02310166004809703ee01a40868b81174a0c340838b5f02161ffc66689f913fe34a46588d2f255a24c44b2858b0d62034c06680590042080c95c82b70da5041e0048107012e07dc5dd87a900d2043425887170bb215ac084804b0dd2139c24e83ef1fe211fa084c009061a2e945328b1d1a7a20044fc89f71a5e24c422f871f0d0622340238c7f045207aa04bcb2d020e01a43fd89f913ee01440048d9117ca329451c810d166a2cdc6718cb11a522c9cb09826d0136045c12281f7005618f40848b2308ce025c3b581e1103d045e58381f700122cd4658809b166e32946c88b2704da338cb098be514720434694802b0c7a04245918467012e1dac0ff86d2812f32c42538097116628fc1244109966e1ea439b86e70bb215ac0fd83eb207e0874420872b23e640c2083c1f70212)) (q (ReplayFast.packedGroup 6 0xdc03485a30ffa27e44ff89f71a52338c6108ca51aea0634024808280d30f9c5a28a3d00d21ff49dd823f13f227fc4fb8e5d184232949cb82c0806f168c0a9816d006e19ec3fe89f70107102c18a8ca517ca020c83240a38ffe27dc04ccb4508160c546528be504ae020e9a48d070105006e5b487fd228627e44fb8a031cba182400d409596d602461e087fd228627e44fb8a031cba18246718ca5111206348328bd71016234c219408b969a07c48a14083a7321cf201bc1a502ea054c0b6815b02e606b4356831504621ff44fc89f7125a32945f288411a0e28bc816809921ca020c268810101e224144679189006e4a34a1140858e6613740454069968a28f45a6812d1685018e18f800280bf01ac77040578c96103c421400383ee000a024cce324ba40b41604003800e000a01ccba914ba2df45ad8b1901da200200dcce3194a222403493568007000c00d8039009204dc0bd80c700ba017c02880570405017e0248137018e023c06b892100ba017c05d80512cde047202fc0490006031c02f8185026e023c06b8a1b12760c3c02e867b021a003c067812907fa2374832806317ad017e024805f011d018ea70851d2859017e01c8829009204dc06380d71242017400d80b50131012600d803900060124028805700c6017c0a7801b00261ffc4fc8cb119c601dc2fe8147024a20841dc84cf04a101de0a7826b0e1a081c1288455134213fc3b9820d0041018e028806300bf1c34128800f1bf6017a031c70d00b70904031405780a21c3400780570122016c02fc19f0d79016e0e3826b0e1a15ac2ec81fb0d4635a40a3821104a1015e007870d00ae016c02f80638d12094202fc0510e1a025435e405b8e1a067a02bc56b0bb2091c120870d00c603aa024c04900ae05b2024c0030cf6006c36080491472062459080512bf20ff402d85830ffe410c4fc8a031cba338c44496012852144c330405b87fa062451c8b250c221ffc82189f913ee280c72e8cb119c6222402d942910c1016e6c88ca5031201bc5938a39164a584c13681db081644d2024c0390dce000c02880d3034a05940a981ad00be0eec450906517ae31c41878d07015e3aa421a82ff0a3a1b5c39588d9009205fc3ff89f91a5e0a147be929f0229012633d810d001e07041a38176808309ac37d403983a200e400780030cf6006c0208baf16e605b45348b3707a201445c182ef0ffe38e482189f913fe27dc501860b184236444448049176a1ad41cc889724ca2664051849325024e3c0cb8c770c9d01263ae86c10e6e097413d934510c2094c00882a3285201d41fa851504a10106007804114722c940c48b2f00a22c9c3ff89f913ee280c6588ce3194a3644444961304da50cc0ed83d320860faca144041801e000c00d80490082016c52c817517522dac5bd83d10c221ffc82189f913ee345c3b38ce319fa1cec042405b80b606940b281a10ffe1ad44ff89f71d8630846528311062631c408c405b8cf61b0402d87fd07a227e44ff89f7140632c46718d2f184232944448cf70bce2f5470b94331016144c24a8b7d10c202cc67e8055021a048202dc67b148a2d8c5b687ff07a227e44ff89f719c634bc6108ca517aa385c9238c710a2619840b4832d06220c4c08c404180821ffc0ba8a59018501062d18049000619ec02081d303421ad402d81670ffe34ac64f89f709163294a198077145d016e0018267003615ac39185bf137e38b4402817f02aa07ec02581ef08de0c3403a80a51d010106001804900720e5400780410ffe168c33d805a81672bfc43082b50a75016e4fc8ce30bce280c44489f7194a27fc61088a31a5e345c6cd83d117aa50cc40580df10a61cf4107883d0a6a14e435a9247112e04ac3a440418b4619ec86c956516da0f440208b4f0ffa34ac4ff89f71406308465288890cc650cc405873c8083099c2b585bf080601049964049807204240248a5902ea1ffc68b808507ea403412840498006006c3b9803904ba4d14008818500a2003c33d805b034a05dc0b287ff235a27e44ff89f7140232c44b28ca517ca3494a1984d109a613744ca8977111a01240b381f91db2157425b84590f950126001801b0ee609740d584b102ee19ec1228081009205fc09281b7236a143c307405b8d821cdc059867b16c6016c3ff40b38ffa27e468b8cb119ee18c2040c56b0101016e02d89f8807300e40b6805d00af2cdc02b8b4c814b085c184822304e100e600780030cf600e406380b7019e023c09b80d7143624ec1e3830f02f604a43d783fd17ae202c21a8d070f46048201cc051001e000c01c818902ee054c0d683410ffd00e6afc803914722c945978b21164e0ff43ff8e5d208627dc5018ca511121034a1480cc807319ec02b95f9168a28f459e8b3b0c221ffc01c91ad208627e44fb8a031a2e182c3ad82b5056234bc652888900aa14ec0c59433024101a6a148a2f10c1010676085fd02f1000e020817d00ba031c0bd813700061b9c00d86c1001e033c3008e17141e285448b88890165007e00f80ce808301040688b9c8083003c02080e302d90106007804100a201a2020c051020e2c942118b2680070104001813702f6031c02e821b016d000e00781e50082000c5ca8b2b02e629440fe8b128007006c360800f0082000c05281ab83de06aa001c00316cd01060078041026e) (q (ReplayFast.packedGroup 6 0x2dcc1b4802d13f232c467181e71ace3b2c3b484a701724cfa019c00300c604cc12280330ff627e44fb8d2919c62f940328135113a54a4305860903aa486c1b484030276008ca0e406580060004084825100b30a6c45892510eee0952019c003026609145228b6916ce0da45df812d13ee2dac6528033050d015e12f826904b2081a008c0030e3232b4008903f010500061b48000805f0dfc586401b86fe0552005c36f02fd00260318d291aea338c6588baf174e07c413e8b730d5a049c51f858f2bb2002a000c0070002054c00d816d00120c540d6811a801300040b6815b02a6006c37387ff13ee32945f2831524da0022000c003005e0004007801b009b1c3401ac99304a100be00380350002013466581351a52338c40f8c4f07822d0c357802e809b160c01a81350ffa3d144fc89f71a52338c652888b103e313c02b8b43009a1abc33d803a80af00d409a8cd8809b2d345a18b411b46366c90d86050f3e1cca024c27d20e100d600180070002006c02487fd13f227dc6718be5001e013402880570eba40fc40f82630772016415f8191021e00d4104863d0fbd01660018263039203840c18343052644b4624405780a2006c02480010f521d443a99277044e1c2a026c00702de029c16440498036000438c806480271c640ca4009862a0162000c007001215ac00d804901161d74000804d0322410c1dc8013189e015c00187171ad208f406e4013803600043ff89f717ca0f9c38b933b06620cda000c003001215ac00780490036022c08285d9012a1d740098d69048e0724070826320860ee40c1819b00010256001903f01c207243b9875d0836006c0fd826304d609a435587e105f60b2c384408b8006006c007808b0092064400480210e2e0144009882504a1024656680028117000c004801b020a0124010800f002601be0b0914a802704d48218c4f002657a2024c00f0012006c38b80490eba01bc04187ff208627e44fb83b9189e338c6528be5103a015c00185fd07ce00cc6598337057e088c421841d0c7a05047bf949b040d020e001856b0bb21bc41c2804b04ee139c292815e80df000c02483e70012006c3738737267608d481f8cad19221ffc6d189f717ca0cdc171815d0e55012600180090036056402481350022410c6278057801e1ffc4fb8be500a2004c15f4011800615ac38b85d9070a012c374940501e6127400880db02050126004856b00361c5c022c2db06121ea43a98a2b25310046414926b0021004e3ff89f91962352c4fb8ce326ae329459d8b3d01fa2d0a004c0070006006c38b83e7002601143ff89f913ee280c6588ce3194a22246a582c900ae1d7402481591f0e2b344d0800908ae01d4a9a81b102ae341c1e08897101607fa024c7ff13f2338c164875d13ee329402b8a0311120f9c0b7801b0ace1ea43f582fd21190116009801b0e2e128499d8045231a1c1c3ca82230ffe27dc6528be51b46050c5a640459a1a159a009c01b002615bc3ff89f913ee338c6528057008a000c2b787ff13ee329402b8a011a4a2f9400d801307ce01bc099823510ee57046a4804880df1ffc4fb8ca500ae27e4671816f0036029c9ab405781822d32004c7170f520b0c3b9916d044e16b4260800880931ffc4fb8be5194a27e46718b8316ee2de43aa818d205a469c92e840b269210c417a401b800e006a01bd4f70005006e001803702da006c0d18d7d03a63eda01bc003003600dc5d78b4d07ce0c54aff8b1f1afa2ed44ab87fe806f003c0248b4516d6015c5d4803716f632ac5df861101fe1e743cf808300de34ea01bc049006e19ec2d180a280af000c0248b45062a003c5b583e7006e19ec00d86c10e6e35f458b8057194a2f9404c8da31a0e0a7a02bcb4514b2282449c970706b24d5c5f580568093022c00782250091022e007801b05a6000c3b9875104a2084ca5d95e70dbd01a626894a500a901263fe89f7194a27fc61089f91146338c65880370cf6003c00d86c100d2012483f8a370f2e1ad443f8a2f0c96553c82282e109a60074b09896f092a13b43a0406980361b043fe89ff13ee3084652907f00921ad443f8a2f0a160662024d58d168e29740344037801e022c00d800f02de00dc02880030ffe27e44fb8ce3194a0b24b02875d0f2a1e5cb1f8d7d0ea61d440c394fb0e46512a01bcb452d162e541e080ab277a4ea200dc01b009206940ba815302da056c0b286ad0ffa27e44ff89f71a5232946c8800f02ee00dc7614049803601245d78a6917062d345d386ad07821ff48a189f913fe27dc6948ce3184236444c693571d1a049c0078b730a96182c63b813d078a277404e878c809301245cf8b4314aa58dc034c7fd228627e44fb8a030106338c652888926ae28bca1480578a262182024c04914b22d14b4583c10ffa450c04889f9010602ac671818d26ae1da4330404980361ab43fe89f913fe27dc5018d2919c6308465288891aea049ca1f800f00922cf459d8d6718e2076a024c04900d2015c160808387fa3972034cb7707820ff44058306806f152c3568c212c8a0c741368627081a046419d811680374c9401b83e700d22e7c5d38b4314aa006a034c03707ce01a45d78b4d0d5a0f0418a87fd13f227dc5018e5d1a52338c4968a3f17ca22240938e8d07360e740ee909280d300dc1f3932500d2020c52c80948107) (ReplayFast.packedGroup 6 0x4d4004800f26a21fec4fc8ce3113a05ac694888b11460914002867b0066017c024805100da00ec1e98ba116f202ac7db405f80ca002400787fb13f2338c44e813526a234a44518245000a19ec019860902d612c4028806d07a601e402f8ba7176a1abc045405f826a4d443fd89f919c622740b58d29111618241e984a711ce0f145008d2513ee2f9465288a30012100c68380ad15f62e8402f81fe815b002401789fd14d500160b58135111607540f89529283a1abc159898d078a008c4b4800503ae0a0204dcb971b422df2029c00700ca54dc09a809b0012003c84288011e8a4d441e989f913fe27dc500816b1a5230846c88d251aea01440298b73163e2ebc58282ad176a2e0c30493670b0a31dc218913d0a81014e04d800f00a5021605680848137001c04d408b81162e9a04dc0652a6e04d40078245001201b45df8f4513f227dc6948cb119c632946ba881f016202bc0b5809b024e022e768808b26d902be0048af316e62da40578b6a81632e7c5d38e65174102be1c0812c81571e7c066408b83b2008a031c08b08b5000e1a68002807b018c01e40298052000a053c141000502966be800281471bc4001409f85e2000a04ec993000502660ac80028047018c01140958e9a000a044cdef000501beaf1800280d73d740014061a4a2000a02bc0e70005013619e8002808f0d0c0014039867e000a01bc06301a900d610c80028057082c001401b870a000a004c00700060024000800f00361c3400c80348037006c0008009006e055440289ff184205b401b80468037000c015801b0012003c01c804d175d00e60048037003600ac15587fd16c22c7c53480ed0da900ae0018001001200ac03780030ee635a41ef814b01c2066c961402b803600040048037021a014402b867b001e1fec4fc89f71962338c6528d4b06d2016401c802b145e2dec07f806080d32dec136806080571fec4fc8cb11a9627fc6108ce313ee101c030819d06fe00aa030cca516f62dac5d48cfd2df617b2015c407080a1fec4fc8cb11a96280c44489ff1842338c4fb80611ace00ac5a88ed716fa34ac154873c80c32d3c5b18e552aca360a02bc05100021fec4fb8059040900de0018385006d00ae67e80690199006e004800100330164001872313422b349288075029603840cd8f0280130064007815b001205b401581ef00c6006c0aa87fd13ee2f946ec8177140622244fc8cb11a520694086936300ae07a42c380b108c203a202bc67b034a000402c81a11d4203ec3c1404780b206f2015c01902b6002400d802a8033000404483690ffa27e4694800f003209f402c90708033003c004808900320da43fe89f919c6000402b83690ffa280c44489f717ca32944ff896513f2338c694867b0002016409a881f111605ac019860900a61b9c0238b1516ae366c5d083d308063edc253806108620f14683879f12b625dc380855d03d601ac0cb91271de210e2023c06306d21ff44fc8d290002016409a867b19c6207c019860902d6222c4fb8be51962043401d813f243607d405e8051008e122420180b0811300640048001001e0da43ff89f919c6022458f8b731ace0164045cba71a522ed483886af01f619f451f802481130da43ff89f919c6003c2588053020a011c40e889d0eba0082023c3690ffe27e46588d4b00a61b9c4fb89ff11f2228c6718d290cf6000402c8135208605ac09a8ca506d200cc304804716f22e841e980ff01e9011e5f28ca506d2043490d84a700c222444f28047080600bc4208d071632495c3d2406799fa31c42f6405386d21ffc4fc8ce30002014c02bc0591139014e1b487ff13f234a46ba89f719c6000402c874f026a54dcb70898d1da21b2c093860b05ce129a016c75d004204d200cc009021a00b45d38b1f04960aac4fc89ff140232c467188f91356003c5ce813914d207c45b981e71c6a359c09e888f12e64c7400c402d82de00240078369005a029c82180650ffe27e44fb8d2919c6228c6528be5103a54a4aa2802f8d5e20740b58001072a4ebc833898d024e018425c896f120a100c6cd8fb70a0604ec3cf8bd2805b0da40168065026a3a1c10a402d8ff627e46948d7513ee32944ff8c2119c62c345b4802f16ce2dac817822b277604e404582c08013000c0008009034a056c016867b00a601640bb81a103c6015c0b3810b0ff627e46948ea10d961d8c18291a280af05b400886e903de35e40ba402d86d200ae3ff89f700a200aa004c00300020024029802d00b2015c13e955680af000c0008059026a014c33d824526a21fec4fc89f71a52338c6528d9111162274028803300762e845ab8b7918e20f4c9eb85ec8077018c304935102d6078409f84610b0a0394159815126d900ce4458b6906ca00ea016c003000200241c2804b0e6200443748483005a09441058273044600cc5d383691bf20222019c135002254dc398804b0bb215ac27384570dd2120c3fd89f91a521b2c5cf9553193d00b60018731070a012c13b8cad00ea0044028810900ae0202004c245021a00cc04a809904fa07c45b98b9d06d200b44fc81b900ce08d41ea80088133019403181350ff64d444fc89f71a52338c5f2889d07aa0f4ca9481d506d2100c09d86af283a2634011405984a2000c0848058812b014c001408b8e66027a019c003026600cc5348ba703e2)))) (q (q (ReplayFast.packedGroup 6 0x164010808f207e069c9da402b801600040be800f000e005c0678601113a28246528a131356014400fc00b0002033c0be860100ba04740f98427003d006e000800d0016003c067836b0086032404781cf081659bc7588921124a1c7c658896512e2118c6424015800e000402e80b70036003c02c8171004e0054000800b001a1ad4067839500ba06a41418d112b62286c304860b062e338c451881f0e860ee41e98279078a07b437e402980c20ec40a5949b011201d200dc001011e00bc005800100ba023c1fe83c1003602dc3b980a50302021c0e781af045a0b74740401b8002002c028811d00620e5405b80710d5a017400780cf00b205c40138015003606049dd822b029200ac014864b0c9200e42a0402b80160034305803d09722414019814c8037000400580b700ba01c4028800f006201640b88027002a00d408e86ad003602ec07b91ad007215041688405024628bc688827504a2286c2fe84e90056338c103881f29360ee402340398002002c06791ad004e05c403886ad128a00e401e889d141e28447ec89d10076161a01ec00b001a182430584308073002c000802702e201c4356921b07a62844504804f13a232941538741200a140c04b401b800202dc018800f00b2009c028811d00e2033c02e8015266604bc3988171006a15ac00d80810dd2012c2ec808303520a0c049854f0fda288c7cc825105fa22240d9802b086e0ee402640358002033c35680a88067192c324854080630004005800d001e033c02e808f07fa0f0405b80710d5a014408e81cf03be071446a8a090c9619244978a1d26ae359c1cd8da3027a0b7c2a0402f8002002c02e8027002a501a014c001001601740b880151e8d0036000817a8017000409b40098f2a36a2002cc710e0100060038005001a0004004817f001620044fb816d194a07bc42087950e1a014448f816480030024006817f001620044fb8be5194a05d40b68005000207bc732884103421e543b980a51bd6055411681630af60592006c00d001201b2006c0290ffa27e4671802f16e6359c006800500a22e0c0198bb500122c145008d252b82280c44489f71b222f94451870d05420154b2c80f9105e47d43f3864f25460ffc4ce89990fea00c47928897088a0b8c3a0402f800a00bc0064029801a00cc007800500a200243fe8a011a4a57043738a03111227dc6c88be5194a27e4671870d005219ec01a80bf007231c401e8d6719fa017a01ec00908063fbc7db8f250f2a417a01cc00915ea01542018852806b002457f8b7d080603e402a88411e4a0b8c395402980121ff45008d252b8227dc65289f919c6026c05f802916ee366c5b3864b0c92359c02f40298ffa27dc65280bf0012280469280052b8227e46718001205e023403d854109ba00d401483b926a23de43038896806b1c3401a809918a21d740ab82a5103d00be00480010e1a00bc57080910322018403a8057007100ce002800d001200040078033032201ac1284033841a0942006c7fd140622245008d2513f232c40028009007a00cc67b806500922ebc5828bb51706015400640498ffa27e46588cf70b0627dc6c88ca519c6014c03487fd13f232c467b89f717ca32940248b7d080619e407c884102621bb479240498ffa27dc65280bf13f2338c6b389ff18421ad4517850b080e017a019c03d0ffa280c4448a011a4a27fc61089f91146338c0028009009200cc5348baf160a2ed435a8d671cf228fc02a805f0f32327c8038533092218a43a0405f89ba150444b8f45208618241524055801206d4200807d00aa10d2019c5a30ffa280c4448a01135634944fb8ca513f2338c68b80050012014cae08033017e100c683805f017e3a1c81781bf0ece0212019c0092b82014c5d48403286600cc02fc853101601f402ac3b9018a029a029c00915fa399457f40498002029407780950af500f63fe89f7194a01940078b73080657da019d4331cd206fc8178055010900be01a8725023e1e1c6b4805700dd0016003800502b6003c0bb800902fe3ad44fc8d2900ca068475081a5005e055407d8033007a0f12019c033000a05b4004817f1d6a27dc652806503421c040f78840807b0024002800f02ee05fc75a8a03111227e4658838103de4d8a019c005001205fc75a89f7194a05b4638805102c900be002816d001e05dc004817f1d6a27dc6528065034202fc0ad89f91a523a840f18a03111228046928381034a00041ca824503de341c42180d9005e137448483c503760d3a017c1a5036a065cb6d803c800b001c03281350012003c9a887fb13f2338c44e816b1a52222c4fb8ca513fe25944518005210a017c33d80330c120f4c21883c512e623f44b48051005e0124033800900f2022c83391d70a0601ca017c05100ca04d4004800f0ff627e46948ce3113a4d4402f867b006605ac002908500c604d49a883d30ff627e4671889d0c1205ac694888b140622244fb8ca513fe23e44518053005e019e5d0806716f100be258935107a610c44ac8be5194a1b9c0178ca500122bfc58c8b7d019a33f420282ff108210e492b811102260514417408b801200041ca813f00f21abc3a38c4503ae38aa03ccaff1632063c5ad405f801200148428065026a003c9a887fb13f2338c44e8d2913ee2f9465288a303aa07c401795288077475c3a0400580ca) (ReplayFast.packedGroup 4 0x91438c800900450036000812f023a19ec003805d00b2004c00d8180800b00040068051023a004405d80f900da001c0d4805d001e005406780f700e21c5c016802f011e01640b881c31d620c6418b8009003a0014380854d143a09d42229288801300040d4805d141e28244918d95194a0d5c2d580090505008e000800b019e486c00e8023004a367c002402f80162114b37402d8002002c015856b002a1c5c3ae8027005a0164022401d8016003490d8d67003a0f12008c0010016001c02e8071001e0054373810d00a20474008807f035200bc39b87a900b2004c0478181010e00d413c87530eba2f349da94070326192416f803e806b002c000808f0782073c514839b05fe24bc49681cb1436341a017c001001606a4067805d00e205c401381c300661824305802f2436283c5048fd911aa32942c58319000a22bc01b402f8002003406784a7078a22cc0028a1d14363f6451f80370b15004e00980148023002c000800f00a20474003802b00ba005438b856b0bb2004401681a9005e00cc2fe804100b500ce000800b001a070c0b880cf00e222746889441141e1e7c3ce864b0a62149a002c00100ba001414140318002002c0d4811d00ba26cc4de8ca511120a0c6838c7117d61e7c01e8540805f00040058015002217642b5800700ba)) (q (ReplayFast.packedGroup 3 0x3400280150ee6029401040118016000400280150e1a02444d08075001a15ac02e85d90032028c0fd808f0c7a4ed43ae8021004d0036003800b0002003c00b8027019e05f4300881d1412329402e800d0016000400a80050e1a05bc0078017004e033c0be8601103a28246528a131356007c00881cd1b8237f4a3480cb0fe2099412d80a08023002c0008015001e005c01380cf02fa180440e8a09194a284c4d5801f00ba4694006c79505050016005800100e2003c067800700ba00ac00880bb00a204740d4806d01f20014097807f001a05c401381c300663ac4304860b06320c5c009818100620eca009c00f002a) (q (ReplayFast.packedGroup 1 0x60058001000a00543868091001a051c0078051023a268403a8003002202ec07c8013004e002440f93570772023c0a5802900ee3c0ca97809e8027) (ReplayFast.packedGroup 0 0x1c0078005002a1c34000809d04a1))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458773 : (runProg 6 (evenMask 217) (s2458773,get4 s2458773 0) p2458773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,Z3863,Z860,Z860⟩,(R u32 (R u27 Z1540 27) 32),Z2341⟩,⟨⟨(R u7 Z297 7),Z3331,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3952,Z1013,Z1013⟩,Z1745,Z2444⟩,⟨⟨Z496,Z3521,Z496,Z496⟩,⟨(R u32 Z1174 32),Z4029,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1394 32),Z4130,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u105 Z2112 105),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3885,Z897,Z897⟩,(R Z1586 u91 91),Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3382,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3970,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1780,Z2482⟩,⟨⟨Z563,Z3574,Z563,Z563⟩,⟨Z1272,Z4049,Z1272,Z1272⟩,(R u70 Z1947 70),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1453 u61 61),Z4148,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2169 u122 122),Z2823⟩⟩,⟨⟨⟨Z141,(R (R (R Z3233 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨(R Z949 u91 91),Z3915,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),Z2388⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3433,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1093 70),Z3992,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,Z2541⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3618,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4082,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1991 71),(R Z2721 u61 61)⟩,⟨⟨Z761,Z3786,Z761,Z761⟩,(R u32 Z1485 32),Z2255,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3296,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3933,Z988,Z988⟩,Z1701,Z2416⟩,⟨⟨Z459,Z3475,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4010,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3653,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1378 27),Z4112,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u120 Z2043 120),Z2759⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,Z2271,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3097,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3873,Z872,Z872⟩,(R u27 Z1546 27),Z2346⟩,⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3958,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,(R Z2459 u64 64)⟩,⟨⟨(R Z524 u91 91),Z3545,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1202 120),Z4034,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,(R Z4134 u45 45),Z1417,Z1417⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3198,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3898,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 Z1593 32),Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3976,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1794,Z2486⟩,⟨⟨Z569,Z3579,Z569,Z569⟩,⟨Z1286,(R Z4054 u45 45),Z1286,Z1286⟩,Z1952,Z2688⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z164,(R (R Z3237 u59 59) u61 61),Z164,Z164⟩,⟨Z954,Z3919,Z954,Z954⟩,(R Z1661 u41 41),Z2399⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1830,Z2560⟩,⟨⟨Z613,Z3623,Z613,Z613⟩,⟨(R u27 Z1333 27),Z4087,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1999 71),(R Z2726 u61 61)⟩,⟨⟨Z778,Z3792,Z778,Z778⟩,Z1490,Z2259,Z2858⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3304 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z3937,Z994,Z994⟩,Z1710,Z2422⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4014,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2606⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 (R u27 Z1382 27) 32),Z4116,(R u32 (R u27 Z1382 27) 32),(R u32 (R u27 Z1382 27) 32)⟩,(R u120 Z2051 120),Z2770⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2304,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3101 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3877,Z878,Z878⟩,(R u27 Z1552 27),Z2356⟩,⟨⟨(R u71 Z311 71),Z3353,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,(R Z3962 u45 45),Z1037,Z1037⟩,Z1758,Z2467⟩,⟨⟨Z532,Z3550,Z532,Z532⟩,⟨(R u57 Z1225 57),(R Z4039 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u7 Z700 7),Z3742,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1424 u91 91) u96 96),(R Z4139 u45 45),(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u105 Z2144 105),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3903,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u32 Z1608 32),Z2376⟩,⟨⟨(R u1 Z376 1),Z3413,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3980,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,⟨(R Z1294 u58 58),Z4058,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),(R u120 Z2692 120)⟩,⟨⟨Z735,Z3773,Z735,Z735⟩,⟨(R (R Z1477 u89 89) u125 125),Z4159,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u105 Z2198 105),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z190,(R (R Z3259 u123 123) u125 125),Z190,Z190⟩,⟨(R Z973 u52 52),Z3923,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),(R Z2408 u45 45)⟩,⟨⟨Z437,Z3452,Z437,Z437⟩,⟨Z1110,Z4000,Z1110,Z1110⟩,Z1836,(R Z2566 u58 58)⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R (R u27 Z1344 27) u59 59),Z4103,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z791 u96 96),Z3806,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1494 32),Z2263,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,Z1725,Z2429⟩,⟨⟨(R u27 Z477 27),Z3505,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1150 71),Z4020,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1386 32),Z4121,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u121 (R u105 Z2096 105) 121),(R Z2779 u56 56)⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,(R Z1531 u96 96),Z2311,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3881,Z886,Z886⟩,(R (R Z1581 u91 91) u96 96),Z2360⟩,⟨⟨Z315,Z3375,Z315,Z315⟩,⟨Z1045,Z3966,Z1045,Z1045⟩,Z1769,Z2473⟩,⟨⟨(R Z552 u44 44),Z3568,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4043,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1940 70),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z706 7),Z3750,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1449,Z4144,Z1449,Z1449⟩,(R u105 Z2152 105),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3907,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),Z2380⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3984,Z1079,Z1079⟩,(R Z1821 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3614,Z580,Z580⟩,⟨Z1309,Z4078,Z1309,Z1309⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u32 Z749 32),Z3780,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,Z2251,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3291,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u52 52),Z3927,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,Z2412⟩,⟨⟨Z446,Z3469,Z446,Z446⟩,⟨(R u7 Z1120 7),Z4004,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1842,Z2583⟩,⟨⟨(R u6 Z635 6),Z3644,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4107,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2022,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,Z2267,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,Z1741,Z2434⟩,⟨⟨(R u27 Z484 27),Z3512,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1156 71),Z4024,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,(R u121 (R u105 Z2104 105) 121),(R u120 Z2783 120)⟩,⟨⟨Z852,Z3859,Z852,Z852⟩,(R u32 Z1536 32),(R u105 Z2320 105),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3864,Z863,Z863⟩,(R u32 (R u27 Z1541 27) 32),Z2342⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3955,Z1019,Z1019⟩,Z1746,Z2450⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,⟨(R Z1186 u56 56),Z4030,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,⟨Z1395,Z4131,Z1395,Z1395⟩,Z2117,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3886,Z898,Z898⟩,(R u32 Z1588 32),Z2366⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3973,Z1057,Z1057⟩,Z1784,Z2483⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,⟨Z1274,Z4051,Z1274,Z1274⟩,(R u70 Z1949 70),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2170,Z2824⟩⟩,⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨(R Z950 u91 91),Z3916,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3434,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1095 70),Z3993,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1827,Z2547⟩,⟨⟨Z607,Z3619,Z607,Z607⟩,⟨(R (R Z1320 u89 89) u122 122),Z4083,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1993 71),(R Z2722 u61 61)⟩,⟨⟨Z766,Z3787,Z766,Z766⟩,Z1486,Z2256,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3298 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3934,Z990,Z990⟩,Z1704,Z2418⟩,⟨⟨Z460,Z3479,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4011,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3654,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1379 27),Z4113,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u120 Z2045 120),Z2760⟩,⟨⟨(R u1 Z809 1),Z3824,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2272,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3874,Z873,Z873⟩,(R u27 Z1547 27),Z2348⟩,⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3959,Z1032,Z1032⟩,Z1752,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3546,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1210 u96 96),Z4036,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1421,(R Z4135 u45 45),Z1421,Z1421⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3199,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3900,Z905,Z905⟩,(R u32 Z1595 32),Z2371⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u6 Z1067 6),Z3977,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1795,Z2487⟩,⟨⟨Z570,Z3589,Z570,Z570⟩,⟨(R Z1291 u58 58),Z4055,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2689⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1468,Z4155,Z1468,Z1468⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨Z957,Z3920,Z957,Z957⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z428,Z3443,Z428,Z428⟩,⟨(R u70 Z1102 70),(R Z3997 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z616,Z3627,Z616,Z616⟩,⟨(R u27 Z1334 27),Z4088,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨(R Z786 u96 96),Z3801,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1491,Z2260,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z3307 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z3938,Z995,Z995⟩,Z1715,Z2424⟩,⟨⟨Z471,Z3498,Z471,Z471⟩,⟨(R u71 Z1144 71),Z4015,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1864,Z2607⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1383 27),Z4117,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u120 Z2054 120),Z2771⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2306,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3102 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3878,Z880,Z880⟩,(R u27 Z1553 27),Z2357⟩,⟨⟨(R u71 Z312 71),Z3355,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3963,Z1039,Z1039⟩,Z1760,Z2468⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4040,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u7 Z701 7),Z3743,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4140,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u105 Z2145 105),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3904,Z921,Z921⟩,(R (R u32 Z1609 32) u64 64),Z2377⟩,⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3981,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,⟨(R Z1295 u58 58),Z4060,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨(R Z1478 u125 125),Z4160,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2201,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3260 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u52 52),Z3924,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),Z2409⟩,⟨⟨Z440,Z3456,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4001,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4104 u45 45),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,(R u32 Z1496 32),Z2264,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,Z1731,Z2430⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4021,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R Z2617 u52 52)⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1387 32),Z4122,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u121 (R u105 Z2098 105) 121),(R u120 Z2780 120)⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,(R Z1533 u96 96),(R u105 Z2313 105),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3882,Z889,Z889⟩,(R (R Z1582 u91 91) u96 96),Z2361⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3376,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3967,Z1048,Z1048⟩,Z1772,Z2474⟩,⟨⟨(R Z553 u44 44),Z3569,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨Z709,Z3752,Z709,Z709⟩,⟨(R Z1450 u61 61),Z4145,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2154,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3908,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),Z2381⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3987,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3615,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u7 Z1977 7),Z2704⟩,⟨⟨(R u32 Z751 32),Z3782,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R u32 Z1482 32),Z4167,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2252,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z3292 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3928,Z978,Z978⟩,Z1696,Z2413⟩,⟨⟨Z450,Z3470,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4005,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1843,Z2586⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4108,Z1375,Z1375⟩,(R Z2034 u56 56),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3818,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,Z2268,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1005,Z3947,Z1005,Z1005⟩,Z1742,Z2435⟩,⟨⟨Z487,Z3515,Z487,Z487⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,Z1895,Z2627⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4126,Z1391,Z1391⟩,(R u121 (R u105 Z2106 105) 121),Z2784⟩,⟨⟨Z854,Z3860,Z854,Z854⟩,(R u32 Z1537 32),(R Z2326 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3095,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3866,Z866,Z866⟩,(R u32 Z1543 32),Z2343⟩,⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3956,Z1022,Z1022⟩,Z1748,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z507,Z3524,Z507,Z507⟩,⟨(R u120 Z1193 120),Z4031,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,⟨Z1415,(R Z4132 u45 45),Z1415,Z1415⟩,Z2135,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),Z3896,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1589 32),Z2367⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3974,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2484⟩,⟨⟨Z566,Z3577,Z566,Z566⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,(R u70 Z1950 70),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1456,Z4151,Z1456,Z1456⟩,Z2188,(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z162,(R (R Z3235 u61 61) u64 64),Z162,Z162⟩,⟨Z951,Z3917,Z951,Z951⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3994,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1828,Z2548⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4084,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1994 71),(R Z2724 u61 61)⟩,⟨⟨Z769,Z3789,Z769,Z769⟩,Z1487,Z2257,Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3301 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z3935,Z992,Z992⟩,Z1705,Z2420⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4012,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3656,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 (R u27 Z1380 27) 32),(R Z4114 u45 45),(R u32 (R u27 Z1380 27) 32),(R u32 (R u27 Z1380 27) 32)⟩,Z2048,Z2761⟩,⟨⟨(R u1 Z811 1),Z3825,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2273,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3099 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3875,Z875,Z875⟩,Z1549,(R Z2351 u45 45)⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3960,Z1034,Z1034⟩,Z1754,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z527,Z3547,Z527,Z527⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4037,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1921 6),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1422 u91 91) u96 96),(R Z4137 u45 45),(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R (R Z2142 u41 41) u58 58),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3200,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3901,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u32 Z1599 32),Z2372⟩,⟨⟨(R u1 Z370 1),Z3410,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3978,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1796,(R u57 Z2490 57)⟩,⟨⟨Z572,Z3591,Z572,Z572⟩,⟨(R Z1292 u58 58),Z4056,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1475 u89 89),Z4156,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨Z963,(R Z3921 u45 45),Z963,Z963⟩,(R u65 Z1673 65),(R Z2404 u45 45)⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z3998 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1833,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z619,Z3629,Z619,Z619⟩,⟨(R u27 Z1336 27),Z4089,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨(R Z789 u96 96),Z3803,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1492 32),Z2261,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3313 u96 96),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1716,Z2425⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨(R u71 Z1146 71),Z4016,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u45 45),Z2613⟩,⟨⟨Z656,Z3665,Z656,Z656⟩,⟨(R u27 Z1384 27),Z4118,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2059,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),(R u105 Z2307 105),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3103 u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3879,Z882,Z882⟩,Z1575,Z2358⟩,⟨⟨(R u71 Z313 71),Z3372,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3964,Z1041,Z1041⟩,Z1763,Z2469⟩,⟨⟨(R Z550 u44 44),Z3564,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4041,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1935 70),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,(R u105 Z2147 105),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3905,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),Z2378⟩,⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z3982,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,(R u57 Z2499 57)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,⟨Z1306,Z4061,Z1306,Z1306⟩,(R u7 Z1973 7),Z2697⟩,⟨⟨(R u32 Z745 32),Z3776,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4161,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2221 u123 123),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3261 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),Z3925,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u105 (R u65 Z1684 65) 105),Z2410⟩,⟨⟨Z442,Z3458,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,Z2579⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4105,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2011,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),Z2265,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3320,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,Z1733,Z2431⟩,⟨⟨(R u27 Z480 27),Z3509,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1153 71),Z4022,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3691,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u32 Z1388 32),(R Z4123 u45 45),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u121 (R u105 Z2100 105) 121),(R u120 Z2781 120)⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,Z1534,(R u105 Z2315 105),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3179 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨Z892,Z3883,Z892,Z892⟩,(R (R Z1583 u91 91) u96 96),Z2362⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3378,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3968,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2479⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z3753,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1451 u61 61),Z4146,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2156,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3911,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,Z2382⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3427,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1089 70),Z3988,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3616,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4080,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨(R u32 Z755 32),Z3783,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1483 32),Z2253,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3293,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3929,Z979,Z979⟩,Z1698,Z2414⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4006,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1846,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3651,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u32 (R u27 Z1376 27) 32),Z4110,(R u32 (R u27 Z1376 27) 32),(R u32 (R u27 Z1376 27) 32)⟩,(R Z2035 u56 56),Z2753⟩,⟨⟨(R u1 Z804 1),Z3820,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2269,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3327,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1008,Z3948,Z1008,Z1008⟩,Z1743,Z2437⟩,⟨⟨(R u27 Z490 27),Z3517,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,Z4026,Z1163,Z1163⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1392 32),Z4127,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u121 (R u105 Z2107 105) 121),Z2785⟩,⟨⟨Z856,Z3861,Z856,Z856⟩,(R u32 Z1538 32),Z2329,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3868,Z868,Z868⟩,(R u32 Z1544 32),Z2345⟩,⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3531,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1196 120),Z4032,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,(R Z4133 u45 45),Z1416,Z1416⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3897,Z902,Z902⟩,(R u32 Z1590 32),Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2485⟩,⟨⟨Z567,Z3578,Z567,Z567⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z163,(R (R Z3236 u59 59) u64 64),Z163,Z163⟩,⟨Z952,Z3918,Z952,Z952⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨Z424,Z3439,Z424,Z424⟩,⟨(R u70 Z1099 70),Z3995,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1829,Z2551⟩,⟨⟨Z610,Z3621,Z610,Z610⟩,⟨(R u27 Z1325 27),Z4085,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u71 Z1997 71),(R Z2725 u61 61)⟩,⟨⟨Z772,Z3791,Z772,Z772⟩,Z1488,Z2258,Z2850⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3302,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z3936,Z993,Z993⟩,Z1707,Z2421⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4013,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2594⟩,⟨⟨(R u6 Z650 6),Z3658,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 (R u27 Z1381 27) 32),Z4115,(R u32 (R u27 Z1381 27) 32),(R u32 (R u27 Z1381 27) 32)⟩,(R u120 Z2049 120),Z2762⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1525,(R u105 Z2303 105),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3100 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3876,Z876,Z876⟩,Z1550,(R Z2353 u45 45)⟩,⟨⟨(R u71 Z310 71),Z3352,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,(R Z3961 u45 45),Z1035,Z1035⟩,Z1757,Z2466⟩,⟨⟨Z528,Z3548,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1423 u91 91) u96 96),(R Z4138 u45 45),(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R (R Z2143 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨Z88,Z3204,Z88,Z88⟩,⟨(R u27 Z913 27),Z3902,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u32 Z1601 32),Z2374⟩,⟨⟨(R u1 Z373 1),Z3412,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3979,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,(R u57 Z2493 57)⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4057,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z732 71),Z3764,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4157,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2196 u41 41) u59 59),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z189,(R (R Z3258 u123 123) u125 125),Z189,Z189⟩,⟨Z972,(R Z3922 u45 45),Z972,Z972⟩,(R u105 (R u65 Z1675 65) 105),(R Z2406 u45 45)⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,⟨Z1105,Z3999,Z1105,Z1105⟩,Z1834,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨(R u27 Z1339 27),Z4102,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2003 71),Z2742⟩,⟨⟨(R Z790 u96 96),Z3805,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1493 32),Z2262,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3941,Z999,Z999⟩,Z1722,Z2427⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4018,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1385 27),Z4120,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u121 (R u105 Z2093 105) 121),(R Z2777 u56 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3839,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1530 u96 96),(R u105 Z2309 105),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3104 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3880,Z884,Z884⟩,Z1576,Z2359⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3373,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3965,Z1043,Z1043⟩,Z1768,Z2472⟩,⟨⟨(R Z551 u44 44),Z3566,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4042,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1938 70),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1430,Z4142,Z1430,Z1430⟩,(R u105 Z2150 105),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3906,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2379⟩,⟨⟨(R Z391 u41 41),Z3422,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1077 6),Z3983,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z579,Z3613,Z579,Z579⟩,⟨Z1307,Z4062,Z1307,Z1307⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,⟨(R (R Z1480 u89 89) u125 125),Z4165,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2250,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3263 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),Z3926,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,Z2411⟩,⟨⟨Z443,Z3467,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4003,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,Z2580⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨(R (R u27 Z1347 27) u59 59),Z4106,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2016,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2266,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3321,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1736,Z2433⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨(R u71 Z1155 71),(R Z4023 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,(R u121 (R u105 Z2102 105) 121),(R u120 Z2782 120)⟩,⟨⟨Z850,Z3858,Z850,Z850⟩,(R u32 (R u27 Z1535 27) 32),Z2317,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3884,Z894,Z894⟩,(R (R Z1585 u91 91) u96 96),Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3380,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3969,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2480⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,⟨Z1269,Z4047,Z1269,Z1269⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u71 Z717 71),Z3754,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1452 u61 61),Z4147,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2158,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3912,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨(R u65 Z405 65),Z3432,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3991,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),Z2511⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3617,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4081 u45 45),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1988 71),Z2713⟩,⟨⟨(R u32 Z758 32),Z3784,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1484 32),Z2254,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z3295 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3930,Z982,Z982⟩,Z1699,Z2415⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4009,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1847,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3652,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1377 27),Z4111,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u120 Z2040 120),Z2758⟩,⟨⟨(R u1 Z806 1),Z3821,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,Z2270,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3328,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1011,Z3951,Z1011,Z1011⟩,Z1744,Z2439⟩,⟨⟨(R u27 Z493 27),Z3519,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1168 32),Z4027,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1393 32),Z4129,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 (R u105 Z2109 105) 121),Z2786⟩,⟨⟨Z858,Z3862,Z858,Z858⟩,(R u32 (R u27 Z1539 27) 32),Z2340,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
