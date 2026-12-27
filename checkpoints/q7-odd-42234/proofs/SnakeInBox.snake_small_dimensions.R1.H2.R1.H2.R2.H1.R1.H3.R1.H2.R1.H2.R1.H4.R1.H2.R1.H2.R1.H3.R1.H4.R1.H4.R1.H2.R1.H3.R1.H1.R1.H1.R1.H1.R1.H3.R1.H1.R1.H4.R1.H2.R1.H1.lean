import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2458773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 102266661453876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 122610245099727)) (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 15705309290) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 1062975421309026468)) (node (node (lf 963870385950048390) (lf 1105925) (lf 963870385950048390) (lf 963870385950048390)) (lf 12282388627) (lf 14027448519) (lf 130307900350637)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 999917878962077846) (lf 69826438225983))) (node (node (node (lf 73733) (lf 3244331) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 15033876534) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 141302345490641)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 114912455598217) (lf 1071983720075411622)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 15101206733) (lf 16040911055)) (node (node (lf 6644080675) (lf 13422362641) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 123709622509769) (lf 17249067233))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 116561655005256) (lf 101716168319113) (lf 101716168319113)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 105015777091751) (lf 51132995510293) (lf 17248936113)) (node (node (lf 29139809902627) (lf 16643981329) (lf 29139809902627) (lf 29139809902627)) (lf 4094124077) (lf 122060556427418) (lf 3482023))) (node (node (node (lf 1286277) (lf 3522881) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 1876069)) (node (node (lf 954862087519248516) (lf 3187075) (lf 954862087519248516) (lf 954862087519248516)) (lf 3691421747) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 3825655833) (lf 1761367) (lf 2039929)) (node (node (lf 125906229436579) (lf 16643981336) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 995415378645057692) (lf 3260687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 14631206964) (lf 127004935774371) (lf 127004935774371)) (lf 860289795624386718) (lf 140202699612319)) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 8486466157489772093574) (lf 7449927719)) (node (node (lf 84626873552489231146975240) (lf 1187845) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482805) (lf 14966972619) (lf 1957999)) (node (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (lf 136351858475188) (lf 66526426882133) (lf 1720444884026638398))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 3288670247) (lf 136351656640566) (lf 3288670247) (lf 3288670247)) (lf 13356277955) (lf 141302345474257)) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 936859236700815496) (lf 8121016393)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571364) (lf 5704933443) (lf 140203773485287)) (node (node (lf 6644129827) (lf 14362001425) (lf 6644129827) (lf 6644129827)) (lf 855787295844221098) (lf 136904298930389) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 3506487) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 125357748158536) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111478853827) (lf 7181459523)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 12544200348022960848916) (lf 140753462198480)) (node (node (lf 55528357437477) (lf 11274616856) (lf 55528357437477) (lf 55528357437477)) (lf 499765) (lf 1810525) (lf 3178761))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 14832738501) (lf 1941613)) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (lf 66524279136281) (lf 52232641372183) (lf 17181909208)) (node (node (lf 125906229502117) (lf 102265856147496) (lf 125906229502117) (lf 125906229502117)) (lf 4228309023) (lf 69825364418591) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 128654940913716) (lf 100617059360931) (lf 100617059360931)) (lf 1144019320927797406) (lf 9371954918371161129118)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 99135164195684672269221896) (lf 131407143526599)) (node (node (lf 84628054252200188107194376) (lf 1089560) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 16040845519) (lf 69826438291535)) (node (node (lf 123705863954589) (lf 11274616849) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051498) (lf 66526426882073) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 117660227125306) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 9445746397716005191840)) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 1663051) (lf 8120999977)) (node (node (lf 981871590655615122) (lf 1785989) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 1744981) (lf 140203773485231)) (node (node (lf 15235063971) (lf 1835025) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 1117012018962530504) (lf 3252619))) (node (node (node (lf 630801) (lf 3440955) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 15369789635)) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719401) (lf 5167996997) (lf 131407546245291)) (node (node (lf 14832378013) (lf 196615) (lf 14832378013) (lf 14832378013)) (lf 828762948696850582) (lf 119311307415701) (lf 140753461969072)) (node (node (lf 88255274378863047984037892) (lf 13422362648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074909) (lf 123709890978005) (lf 3195149))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1835226) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840787) (lf 1695823) (lf 7315742765)) (node (node (lf 86441664369572614550798358) (lf 1785863) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339638497305) (lf 12617996333166656798742) (lf 140754200232120)) (node (node (lf 8412526040113757855876) (lf 14631108648) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 123710025195727) (lf 3277079)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 109963377180726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441185969646010400) (lf 141302345490653)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 119311039013063) (lf 130857387704486)) (node (node (lf 1270046982634954770) (lf 12080685108) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 101716973740197) (lf 14027448521) (lf 17114718443)) (node (node (lf 1335331) (lf 12214255633) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 66526426767385) (lf 1153061708313116862))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 126456320278586) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 1859683)) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 120410416455883) (lf 1621361843262521384)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 11437233557518980268054) (lf 51132995624981) (lf 17248936173)) (node (node (lf 12013887651) (lf 15435874321) (lf 12013887651) (lf 12013887651)) (lf 499771) (lf 122610379350171) (lf 3326211))) (node (node (node (lf 9887797121271134814212) (lf 3408193) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 125358553464916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 15504007331)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 7315628109) (lf 131407411962027)) (node (node (lf 8117414157133615939732) (lf 12080021511) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655861) (lf 120960776315028) (lf 679987)) (node (node (lf 99517145063587) (lf 1835032) (lf 99517145063587) (lf 99517145063587)) (lf 103916332548252) (lf 121510733455517) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 16644784248) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (lf 12148170915) (lf 6375989319) (lf 15906726117)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 8120639529) (lf 122609976533143) (lf 25502122044)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 140202833862871) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 109963242962996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 140202699612375)) (node (node (lf 1433735) (lf 3408215) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 16644833400) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 129757741613220)) (node (node (lf 963870386419851398) (lf 1089543) (lf 963870386419851398) (lf 963870386419851398)) (lf 12550824099) (lf 14966989007) (lf 15906676941)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 136901614297257) (lf 122060220711062) (lf 210015244632158))) (node (node (node (lf 172037) (lf 3260715) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (lf 5033730115) (lf 123709890961617)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 119310502109321) (lf 8121016421)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 15101206729) (lf 16040911023)) (node (node (lf 2886000675) (lf 13422960712) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 136904298930391) (lf 17249018081))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 117661166649416) (lf 101716705222793) (lf 101716705222793)) (lf 97926090784102505085681668) (lf 7181492323)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 6241624093) (lf 16643981317) (lf 6241624093) (lf 6241624093)) (lf 105015777091735) (lf 12544200349672429731908) (lf 16040730801)) (node (node (lf 55528088969251) (lf 16644186232) (lf 55528088969251) (lf 55528088969251)) (lf 4094124061) (lf 999920078253801626) (lf 3514795))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 14631485526) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 6778806309)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 8120639543) (lf 52232775721043) (lf 8120901689)) (node (node (lf 99517413531813) (lf 17046683672) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 1008927826794610844) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 15033860148) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196298414) (lf 140202699579599)) (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486466157489704943750) (lf 61029808365639)) (node (node (lf 84628054252200188107210772) (lf 1089553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 29140480991253) (lf 16040714443) (lf 69826438324327)) (node (node (lf 2214846489) (lf 17046757502) (lf 2214846489) (lf 2214846489)) (lf 136351858475176) (lf 48934106603545) (lf 1720444884026638398))) (node (node (node (lf 1220741) (lf 3211569) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (lf 13624713411) (lf 141302345441489)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 972888033719779464) (lf 8121016361)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 5704933395) (lf 131407411994831)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 136903762026697) (lf 3195139))) (node (node (node (lf 900799099506311300) (lf 3522871) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 828755251310133384) (lf 126457259802696) (lf 828755251310133384) (lf 828755251310133384)) (lf 125907571876035) (lf 7181459491)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 12544200349672429617172) (lf 140753462198448)) (node (node (lf 55528894308389) (lf 12080021528) (lf 55528894308389) (lf 55528894308389)) (lf 499757) (lf 6241820749) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 7315693637)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 15906480325) (lf 7315742821)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 3825639465) (lf 12617996333166656897094) (lf 17181909176)) (node (node (lf 6641602578041397330052) (lf 109962437656616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341879) (lf 1576312102153994270) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 4228358177) (lf 9371954918370892693662)) (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 131407143526567)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 88521290514576) (lf 11275477032) (lf 88521290514576) (lf 88521290514576)) (lf 11584834534455804051482) (lf 66526426865737) (lf 140754603065566))) (node (node (node (lf 73735) (lf 3195187) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 14631256122) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 9445746397716005126304)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 58829174300739) (lf 6778593321)) (node (node (lf 1286173) (lf 1835013) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 51133264076883) (lf 140203773452495)) (node (node (lf 11476983971) (lf 1835153) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 1117015867454570696) (lf 3260675))) (node (node (node (lf 630789) (lf 3522875) (lf 630789) (lf 630789)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 117111747322053) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 6241755211) (lf 130307900334283)) (node (node (lf 12684861589) (lf 1105944) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 121510330671253) (lf 140753327751344)) (node (node (lf 88255274414894044026257412) (lf 14227767320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 123709890977997) (lf 3244301))) (node (node (node (lf 385055) (lf 3342667) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 15302606948) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 84023517546408279781031942) (lf 3359103) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 92484965266054652776169490) (lf 6376005711) (lf 7315693645)) (node (node (lf 10805829787) (lf 1785991) (lf 10805829787) (lf 10805829787)) (lf 66524279119913) (lf 12617996332616565440534) (lf 7315628093)) (node (node (lf 1368103) (lf 15033761832) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 140202833862875) (lf 3375385)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 116560447045686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441185969377509408) (lf 123710025179345)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 114912455614601) (lf 1071983720075411622)) (node (node (lf 87421711769747) (lf 12214255621) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995749) (lf 15101206735) (lf 16040943823)) (node (node (lf 2617548835) (lf 12215001142) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 123709622509781) (lf 140203706269886))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 128655343566906) (lf 101716168335497) (lf 101716168335497)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 12013756563) (lf 3195245) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 129206509478091) (lf 1925227)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835849238) (lf 51133264076869) (lf 16040960209)) (node (node (lf 15235113123) (lf 15436226662) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 121510733373595) (lf 3350935))) (node (node (node (lf 1286289) (lf 3440961) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 126458065109076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7822338331541218279556) (lf 15772442819)) (node (node (lf 810733704834072708) (lf 3473785) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879686313) (lf 14027432139) (lf 131407411765419)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 31339772813337) (lf 118761551593620) (lf 203416228479026)) (node (node (lf 125905424130211) (lf 15301640216) (lf 125905424130211) (lf 125905424130211)) (lf 103916332482716) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 17047437438) (lf 3020251173) (lf 3020251173)) (lf 127008023060679) (lf 129757741859012)) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 7449731143) (lf 15906726093)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 8120639513) (lf 122060287959238) (lf 208914457788476)) (node (node (lf 56628540153895) (lf 136350717116456) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 123710025162911) (lf 3522841))))) (node (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 116560312827956) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 122610245099679)) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 17047486590) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 18143619768341) (lf 1106053) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 16040730831) (lf 15906676909)) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 1777753) (lf 210015244632126))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 126456051843126) (lf 2751782949) (lf 2751782949)) (lf 5033746499) (lf 141302345474265)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 119311039013001) (lf 6913040457)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 8265082710607389065360) (lf 17114718415)) (node (node (lf 3422871587) (lf 14227767313) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 136903762043081) (lf 141304291852512))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 14631370824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 6913024067)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 101717107859607) (lf 12544200349672429731860) (lf 17248919729)) (node (node (lf 55528894275619) (lf 17046683665) (lf 55528894275619) (lf 55528894275619)) (lf 4094074925) (lf 120960977551514) (lf 3547567))) (node (node (node (lf 1417373) (lf 3391811) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 15034138710) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 52232775720983) (lf 206716306915384)) (node (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (lf 8523341883) (lf 1826911) (lf 3326223)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298398) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3178845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 61029808365607)) (node (node (lf 84628054252196339615170568) (lf 1187973) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363464596172608782372) (lf 14966972615) (lf 69826438324303)) (node (node (lf 2214830105) (lf 196625) (lf 2214830105) (lf 2214830105)) (lf 136351858458792) (lf 66526426882121) (lf 141304358887647))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 109963645616186) (lf 3288670245) (lf 3288670245)) (lf 15235326147) (lf 9445746397716005191888)) (node (node (lf 3422740499) (lf 3178857) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 972891882211819656) (lf 6912811049)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 5839151171) (lf 131407411994799)) (node (node (lf 11476967587) (lf 1785873) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 136904298930377) (lf 3219847))) (node (node (node (lf 237585) (lf 3359035) (lf 237585) (lf 237585)) (node (lf 828759099802173576) (lf 128656283091016) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747289283) (lf 15504023779)) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 10805813397) (lf 1105937) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 121510599237829) (lf 130857723101360)) (node (node (lf 55528894341157) (lf 12214255640) (lf 55528894341157) (lf 55528894341157)) (lf 499741) (lf 6241820701) (lf 3227913))) (node (node (node (lf 253969) (lf 3457353) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 136353804124246) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 7315693605)) (node (node (lf 47832446984211) (lf 3473789) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 15906611405) (lf 59930565189677)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 3825639449) (lf 12617996333166656897046) (lf 140754200232120)) (node (node (lf 8412490009117514285188) (lf 116559507521576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341871) (lf 1576329145188204574) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 139650057355316) (lf 127005875298467) (lf 127005875298467)) (lf 4094042145) (lf 9371950412022486253726)) (node (node (lf 401425) (lf 3162463) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 32437673631771) (lf 11275378728) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608667668) (lf 1712209) (lf 13503516619794991923246)) (node (node (lf 123156108132496) (lf 12080021521) (lf 123156108132496) (lf 123156108132496)) (lf 11584834534455803985946) (lf 48933972287513) (lf 140754603065534))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 15033909306) (lf 101716168335525) (lf 101716168335525)) (lf 1017924579749298371) (lf 9445746397715736690848)) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1486230763086635074) (lf 8120770601)) (node (node (lf 2214830107) (lf 1835141) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947558) (lf 48933972369429) (lf 140203773452463)) (node (node (lf 12013854883) (lf 15301640209) (lf 12013854883) (lf 12013854883)) (lf 4094124085) (lf 1117015867454554312) (lf 3285391))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 14631469140) (lf 58827831894059) (lf 58827831894059)) (lf 125907840344261) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 11215841098488869093392) (lf 6241755205) (lf 130307900334251)) (node (node (lf 14832345237) (lf 11274616839) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 120960776315076) (lf 811091)) (node (node (lf 88255274414894044227608580) (lf 14362001432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 103916399665309) (lf 123709890977949) (lf 3260685))) (node (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 15436824678) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 130307497681093)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 7449747535) (lf 7315693613)) (node (node (lf 10805829783) (lf 1835015) (lf 10805829783) (lf 10805829783)) (lf 66524279119897) (lf 122610110881991) (lf 25502253148)) (node (node (lf 30239321546787) (lf 125355600674856) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 123710025195679) (lf 3408153)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441184869865881632) (lf 141302345490649)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 119310502125705) (lf 127008761233574)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 123709085556937) (lf 16040943791)) (node (node (lf 2885984291) (lf 12482723857) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 119311441764553) (lf 17249067257))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 136351925076026) (lf 101716705222821) (lf 101716705222821)) (lf 46734412161093) (lf 7181475939)) (node (node (lf 801725406134829203) (lf 3309933) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 120410282221763) (lf 61030211084387)) (node (node (lf 6241394717) (lf 15436128358) (lf 6241394717) (lf 6241394717)) (lf 105015777091763) (lf 51133264076821) (lf 16040960177)) (node (node (lf 8338730055520019054755) (lf 15704342545) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 122610245001371) (lf 3416479))) (node (node (node (lf 1417361) (lf 3473729) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 128657088397396) (lf 96218878664867) (lf 96218878664867)) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 954848892909928580) (lf 3506553) (lf 954848892909928580) (lf 954848892909928580)) (lf 797232803100295312) (lf 13758980293) (lf 129207851638955)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 66524279136309) (lf 120960574849172) (lf 1859763)) (node (node (lf 99517413499043) (lf 15435874328) (lf 99517413499043) (lf 99517413499043)) (lf 103915929829532) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 15302656100) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 129757741858980)) (node (node (lf 819742003734659206) (lf 3539327) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550856883) (lf 7449862223) (lf 15906726061)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 122060287959190) (lf 208914457788476)) (node (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 140202833862863) (lf 3162395))))) (node (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 117659824472116) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 140202699612367)) (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 8486430125394151096454) (lf 6913024071)) (node (node (lf 48930482233365) (lf 139269) (lf 48930482233365) (lf 48930482233365)) (lf 6863008549520194945170) (lf 13893198023) (lf 1067481769849749676)) (node (node (lf 8191210140627843104918) (lf 16644104312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717040857256) (lf 48934106603593) (lf 210015244501054))) (node (node (node (lf 565253) (lf 3457325) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 128655075131446) (lf 26940786663433) (lf 26940786663433)) (lf 97322144410151951708749891) (lf 123709890961569)) (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 972891882211819716) (lf 6913040425)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 5839167571) (lf 17114718383)) (node (node (lf 3422904355) (lf 14228267092) (lf 3422904355) (lf 3422904355)) (lf 7010609527555859234970) (lf 123709622493385) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3473719) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828759099802173604) (lf 15034024008) (lf 828759099802173604) (lf 828759099802173604)) (lf 112713432342723) (lf 6913024035)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 105015642841255) (lf 12544182333624451366932) (lf 15906513073)) (node (node (lf 29140078370853) (lf 17046839422) (lf 29140078370853) (lf 29140078370853)) (lf 4094074909) (lf 122060489179290) (lf 3383707))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 13422878792) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 52232641470487) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 100066832859176) (lf 125906229469349) (lf 125906229469349)) (lf 4228309039) (lf 69825364418639) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196232862) (lf 8265145767599913156766)) (node (node (lf 1187857) (lf 3195229) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 13208364209366475784230)) (node (node (lf 84628054252200188107210760) (lf 196613) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464596172608782356) (lf 16040714439) (lf 69826438324271)) (node (node (lf 10625473221738958618640) (lf 1187864) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1531963) (lf 48934106505241) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 3288670217) (lf 116560715481146) (lf 3288670217) (lf 3288670217)) (lf 13624729795) (lf 8302034753247350751392)) (node (node (lf 5570256915) (lf 3228009) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 972891882211803272) (lf 8121000009)) (node (node (lf 837756402579759250) (lf 1785861) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 5839151123) (lf 140203773485263)) (node (node (lf 12013838499) (lf 1786001) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 1008925627905638600) (lf 3227907))) (node (node (node (lf 368657) (lf 3391803) (lf 368657) (lf 368657)) (node (lf 828759099802157192) (lf 136352864600136) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 1679437) (lf 131407546245323)) (node (node (lf 12684894365) (lf 1187975) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 121510599237781) (lf 1153052362329948336)) (node (node (lf 88253503491431971867082756) (lf 12482723864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094074925) (lf 1567303803253391388) (lf 3178765))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 6778560549)) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 8707854109071898132676) (lf 7315742797)) (node (node (lf 6375858207) (lf 14362402902) (lf 6375858207) (lf 6375858207)) (lf 8120639541) (lf 12617969311018801217558) (lf 16711876792)) (node (node (lf 8412526040113556504708) (lf 117659019165736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 123710025195735) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010416) (lf 123710025212121)) (node (node (lf 663569) (lf 3277151) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 130857387704518)) (node (node (lf 1270031589472165906) (lf 12080021509) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916265447603) (lf 1513254010252525584) (lf 16040943847)) (node (node (lf 123156108116112) (lf 12080783412) (lf 123156108116112) (lf 123156108116112)) (lf 11584825526706189451290) (lf 66526426865689) (lf 140754602934462))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 1486246156383649867) (lf 1621351947657871400)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947542) (lf 51132995625029) (lf 9372022478413690945710)) (node (node (lf 15235080355) (lf 15302008932) (lf 15235080355) (lf 15235080355)) (lf 4094124077) (lf 122610379350219) (lf 3293443))) (node (node (node (lf 630813) (lf 3375425) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 15034122324) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 7315497029) (lf 130307900137643)) (node (node (lf 14832607389) (lf 11275395112) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 990910679573102740) (lf 811059)) (node (node (lf 95119098552483) (lf 1785880) (lf 95119098552483) (lf 95119098552483)) (lf 103916332548268) (lf 121510733455565) (lf 3293453))) (node (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 15705260138) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 125909316706469)) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (lf 12550840499) (lf 6375989323) (lf 13429720636300764741676)) (node (node (lf 12819112095) (lf 1835143) (lf 12819112095) (lf 12819112095)) (lf 3825541145) (lf 122610110881943) (lf 25502253116)) (node (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 123710025162959) (lf 3424537)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 14631223350) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123710025179297)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 119311039013061) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 14027432137) (lf 17114718439)) (node (node (lf 3422855203) (lf 12483436602) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 136903762043093) (lf 141304358969569))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 139650460008506) (lf 97318121808009) (lf 97318121808009)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 101717107957927) (lf 48933972254741) (lf 17248936145)) (node (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 4094124085) (lf 122060556427466) (lf 3449251))) (node (node (node (lf 1679505) (lf 3506497) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 954862087049461892) (lf 3539321) (lf 954862087049461892) (lf 954862087049461892)) (lf 1466419) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (lf 3825655849) (lf 990910679573102740) (lf 1851570)) (node (node (lf 125905692565667) (lf 15704342552) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1008927827197264028) (lf 3244303))) (node (node (node (lf 1695889) (lf 3539285) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 15436873830) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 125909249589412)) (node (node (lf 963857191810515078) (lf 57349) (lf 963857191810515078) (lf 963857191810515078)) (lf 12282388643) (lf 14027448523) (lf 130307900350669)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 118761685827734) (lf 2089087)) (node (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 140202833862815) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2458773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c31c875e8a2f0bd444b4003922e246c17a800300020bcc35183e5126e1e14385893f0827193c3af405381c62f0c5c889431256014c1ba8025004600843b288d511ba1ef43e188370ff20c54188811108261d645b089328a2b009401182e116a913d60f384f38c9e03ce37c867c80a72e444a1837b12562f0c07180230042014c0798947176a04440c48bc881e7014c5c8894306f6245c3f2891b05ea24ac5e180e3004e008c010800111fe1d9446988d511b623743e387bd0f821f0c479887910da1fe4088818902be03cc49987ef0f621f7c5ac893b16d2249c2a58b430b92168449789230bde1452029c053128e1e8449940539722250c1bd87e512562f0c0718053120e009c0118021000223fc3b288d311b623743e387c10f8623cc43687f90222057c07989330fda1ea443a8b430b421874491858308c2124428b84f309e92da64998b690b360f7c2be83550bee2dca5acc2f516b20f7c44bc34f06fe2f723f2c0e317862e444a180e7112e1f925e4c9330eca2d9449385f9004e008c01088d511b61ef43e0887910da2f245a1489591c222523f2c3691256009c01180210eca235446d88dd0f7a1f043e1887910da1fe4088818912661f944a385f916ca2d0c4938bc98b42152c49185c90a2b160c31984610a2a12423f2c3690eca24cc46987c711e6210449583eb16c21d643f248979722039c5e180e312860da4495802700461d9446988d50f8e1ef442088f310f224cc44b859b124e151c3ac87e50f42251a3f2c90711fe0fac3c28787066a13f42f582b511361eee03c87bb0fc9225e5ef892a8f6b1f843da88970bd52e465f58b9117912fce1df839297d72fac075891b17862e443b48025004624cc2d489271716245c5c68bf190fa1f0c41e8bd497df1d642a34bed8852121a5f5c92b17d6168c4994beb9256038c5ef4be187021dba5e1cbc317c12fa609683b097cf1c0c0354be58f8e23cc5f1c7830e121d425f0c92b01c616145efcb4312652f76355891297b71be43a64bd98e221e0a5b9c9091202085c5b94bd7967a227a5b9cb7301192f561e4831497a70e0c3b74bd188ae19ea5e7c7030ea52f36557883897972abc43d4bc986ae1daa5e3c20f0d312f1617e83ff07552f0e2c2859112862c5c4994bc18c162efe3998792977b19345ddc47b0d2d2ee61078b4e976f0b1c04648ef90fa1de43e188ee976b1fe43e188dd0ec913d627a8782976723a441b4bb18bde15f2450c8e911412ebe44e87f896472c8c3c24bad88f616025d5c70b0d1d2ea62298554974f210447a8856974b1efc46b4ba38d121e123fec8e10ff92e8646b88d910b52e7e0c28410973b1e1c27e878497370bdc1d547ff91c61ffa5ccc5ab0edd2e5e59f8786972b15ac27d878297271f1c479878697231e8c4994b8f8b521dba5c6c02700462e1a5c5c3810ed52e260f3867c970f149c2a34b8585ea0e041a74b8387721de240dc7c110352e0630084c70b8d2dfe226855496fb1c7c3ca4b7b91aa2de647488e696ef2cf441a4b758b3e1dba5b9c5fb0af92dc62d2876896df2b1c41a4b6d8b462dae3cf876896d324cc3c3859b16cf17942be4b658b3617e42be4b638c0a160a5acc90711fe1d9446987c711e61e1c3c284fd16b12d86013802311a623543e387bd11e621e42a389270b3615f42f285f90f0e251a5afc7090d312d7626485c696b717442e04b598e2601e241fc7c5107d2d5e3e388f30f092d561888b53906e1ef45a8c8d50ec92d3e17a837f06a12d363e1887c969721f45a4c89d10792d1e4748878968b0e143b74b438afa17bc4974b418f0a2cfe4698b3d91ea23ca59dc6030b052ce62d48768966f23cc3e388d30ec92cd618082ff0039205e468881696670e44426c7c710992cc61718b2f804a008c1884b2d88f62c7a595c457095d2c9e03c8b270fb92ca62d58768964f1eb43ff8116964b2214591c8d911f12c8623d869c963f16742bf4b1d8c9a1a72576caed106d2c6e17a838106a12c662d18b178f461da258ac47b0b4a15fa411c8031182208a589c2e3077e0c32588c59f0af92c3e17088f311f21f1c3df883510ae21141878419020a0cda586c86f11c2219a585c67f0cfa13ac382806a961319fc33e84eb08b52bf62878afc960f1cd4287808c960b09bc3734b038e2e1b9a580c63d0dd61b1257fc63d0dd62af436288b391ca23d44594afd8596023257dc79d0f252be6219865900392bde1ce85c095eb097c1d64af38cb21d7a578c6530ebd2bbe392879295db23a446a41ff81de03b40ff48ab918a22aa0ffc1fd03fe2ad655a800895d702fc2a24ae9861a06fc3404ae7886e19ea572c4030c1a1e6a571c15707552b8609685c0914b1f044524adf81d60cda56ec1fb06692b6e3de8837061d2b6632a875e959700240e68aca95af0c0c182801c95ab1b84373829f09c201aa569c7dd0fa301643d687d095a31e9c0044acf8cb613243724acd80122b2e02c87a711c21f3a564c8d3158f23d44204ac5898e2b0e30385be95831d745534abf87e21e1255ec3c90eed2aee23d857a957310fc5234ab7898610d255ac0790f56238c3ee4ab38fba01e2558c775155f1efc4754aad885a10ac36f4aab88f62aa6104869c954f083c34e4aa586c61d92551c1e70cfd2a861bc89e6953f29942c68a46953b0d8c1b789fe95372a0c52b858914c9) (q (ReplayFast.packedGroup 6 0x178a67bc90d129e007459a8af0996f33cc65b89ba99eb308c4db4cf38d461aa44db89a30b3a334a65bc5e10e3e32dc3c94cf18dba0ec2677c3eb133533b603d805b19d702ec0974b35921a253c59a4ce98032120407e858299cf0bd43af4ce585fa1d7a671c43f0a9533564748cd499c301ec4a780fd1806337e05b83aa99bb1c7c3c94307860e1d7a66dc09f013a1ba4375874d0e2e26fa66cc2090d31334e3548cd299af0bdc2094cd591ce1dd2669cb2b134533461a4875e9657027c04c8b2a95af2b5c1384897912e150a5a4c2fb0ebd21f643e8b49061d333e1f28784999b1ec43c14ccb81d60d8463b83eb192a0cda0ffc33703fe0cd23efc7df00f133261be8c1d1325331e35489ba995f32bc4dd4cc5803204b462e4cc38e321e6a459c8b30d8d3306195832f03ce0e2a65fc4c9159e0e942e34cbb88a219ea65bc7a1136532be32689b699531ba43a64c298dd219f25ebc591131d1ef61df87788bc332a465785e10b9230a44cd87bd1386027c04e87690ed61d442d583830e3e268c4c986ad13751ef604f809d19761c7c38c89bb0ea62f5c374877511ce1ef446a8cb7197b1aa44d14cb7813e026422b84af0b0a32243b24c298b92178461489ab195e027c04e8cbd13861d4438c8363013e027404c875317ae1ba43ba88e70f7a23543b285850b1a32da65ec7690b5226ca65dc09f013a1d4265cc5d1135d32de59589a2996b167c3b44cb391e220fc1864cb18fca1de2614cc29195f271c2f285c9013e027465487530ea21ba43848cad8eea32ae3f28782995318644d94c7d813e02643578c7c994f0b841864ca581ae0cba651cc930ebd1b6636c83b09943027c04c84ac993f0da44c74c9d8b4a1dba64dc0cb062132661f587c1066a325e47c8c7f91b22112454c8d911511f1e2cb8c5e8bc31f1c02f805b0bc617bc2f047c7934e17942e4807f00f626ac64b89c70c26185430b85b918fe270c2c48c890eca234c46a87c70f7a23cc47387c10f0e30343bc899b07be0f944cb83b3133e0bd41d54c9780be016c2f185f30bc13256444889d1091324e00b80190cbd30d63268c349923220c47488c8991f027c04c807f129e017c486848b08be12a2646c2f5191719343af4c8986f6263a643c9bb190b1a8c4db4c8387661de263fcc7f190318643b44c7f80be016c2f14c7d895e268a63dc05311a531e633d89b698ef03ac2b64c6d98da0c3a63ac7090e9931ce2f9863298e3149c2a14c6f87063002636c053106931ae1c1835098d30e143b54c678a4e151260ec09d01320d5c1b48c1c98cb08543504c63842a1a72630c09f01321acc6044c5f86f61d9262ec4cd0b8d316e5a9831498b323f4430c4190f8b1f144304c57899a171262ac09d17ad314e1748336955f2abc4514c518b921572627c52d0f5131360758c4b87c20cda624c5290a562b32623c05b121a0ca419882fb01b9311642088f50fe5310e04f809d18831ba43a94c3f8dd61dda61ec94b1212023c06180c915992c8e19a8b231089123e2b7848f021930ee0c680c702151eae47187aa9873027c04c847b09512b4e5698078986f11842b74c35813e027402f805d0e3e30ce383874c98630b8419b4c2f8dd62af2616c70b11092e1e0658b8698570dbc5894c298c0626ba3e7c7cf00b1309e04f809d0ea53096337854698471abc4d14c2187920dbc60fcc0f0ef12ac655888d6983b0934107899a9837149c065854498330dd43b24c1787be0ea2568c9c70be626ba3d4c7a915a130562f789ae982711ac2b54c1191ba2d342a24c0f91d61efe3df88d70ec930361e487789817032c1874c098952268a603c0790e2a1f8c44c88c290df238443743d98856137422f43d787b201941eb4c058ef223943e388f3157d2f3e2908bce980702e407e4c01841e09325ffc4e709c619ea5fec72317f7084c34c4af989062be25fcc4e908b52fde2408bf50d2e160c391872101f602325fac01b09021a5c34e872304312fae5f58a470b46290a5f5c5a50b5a29925efc4e908bd2f76391875097af017402f809f0e0e1d4a5eac02d005e249435686b3127a24e45e4c64d0cfd2f0e1b8804502212ed6537859f14c12e465b98a4b0d6627da5b9c6a50d4e27aa5b4c4790d2d2d862c48b8c96b31d4c5aac2bf0e912a8e3268aa290db23144364b4388f22be6390869692471ba433d49138e3e1a62483c1f3066923fe49f86eb126d225e5a388d4910b0fac3c248758caa1a5a41bc1f306a120ce3e388810ad51fe63ba87e5967a23923eec71915f51f0e5eb86728f830fac3c347b1964a15aa28bc8d91109014e47a888080072e444a1837b00a603ac48d8b9112862f0c0718003128e009401180210eca235446e87bd0f8620dc43c88e70ff22e340888927031224cc3d8851717aa245a3d8c9091202101c1ff8405123e02342fe87a10f26141431987ad8b922e0a001cb9112862f0c01280230eca23543de883717aa2f0c5c8894300a61d9449988d50f7a21e45c6892711a61f1c47980eb1236038c480801f122e0bd4001893b0a2e0f7c3c385e5125e17443af85bf0c9a2be449b80d70d5e15642d389228a2f0bd44848901003e0d3c1bf891300921ad43588923126e169c2918b2a80072f0c0298b9112861d9448b80eb12360bd446987c711e6231c07480e316b21f743d688330006145c1ef87870ace) (ReplayFast.packedGroup 6 0x1ede3db80088f671ecc00447af8f5e0022582c65d160921061b48840961f0d6c5874d9b8cae32ea6b4c6570cf52fde00a8bf697eb00545fa4d3f808234fa651c0bb194533a600a8ce88f4f00943d34c3b86da30ea5d5c643175534f60208d3c9a8f0bfc6a34bfd8cb22ff228ac35d0a292c1e0208b069607195458142d5812a0b520c7c093031d033e01180ce81a3008c06841d3804a074a0e7c025039d075601281d483a300940e840f1806a03c2101c0370405080601b820088e300e42384445804e1112221c0270885011e01080469a670a3c6b44d0b813e34ca5f6c04117d92fe60178bf897bf00bc5ef4c03807a300a245c0410915121602084848913010424444878082121a292c09f0a49036e01580da81bf00ac06f40dd8056037216ec09d05b9064e04d8192832b026c0ca4049807601220cbc09b032d012e01d804a95fb010457e40fd807a03f207fc03d01fd040e01e8102820300f40804219807e086222dc02f08b5038601580e083e300b40f8421d807e087210dc03f0435117e017845e88bb00bc22e41ef805a07ba0f6c02d03d907ae01681ea9103137468543d9805e0f62420c59101d61d9446988f51082220461bc33b066e07cc3ac8c370d3d1e9e31d86450c8e00240e887a711c220326ccc1570bc6365e03483dc9b2b144428187508a0b1d2c28287529b271abc5204d91898e195439586de9b1f19543504d8d86b62b7a45cc8c5117136166c287649b1708dc2544d89861a20e646c8838916b23a445a4d8788aa1a0a6c2c8e711a9360e24085ae9b0305fc1d54d7f8df61bf40354d7d82821de23edc7db00f135ee14982729af317e43cb4d77856e0ad419a4d75818e0f441874d7382820c3a3dac7b500f11f5e02c88990fad139e3a584e70ea135c65bc88828f571eac0044d6f84da0ea26b6c0bf061d35ae3ac8c769ad306b40f74d6788c21a5a6b2c0eb13a5358e23a869691cf23a447387769ac31a740f983389abf1c2c3c14d5d88e615fa6adc44b0cf5337e1828cde9ab311cc2bd4d578c061e6a6aac3b30eed354e529859113a535463548a409a9f148c3a848d791ae236447c87829a9b115433d4ad587620ea40a48ad497cf1c145f34d4b841e0d326a4c2e907e20e4a6a3c21506a910360c081851621102e2068087081535161fc8d438bd21e1a631c65918c53506075858f0add34fe24285010a1e1d3269ec3fd15f9090612084ae9a7706142074d39865a0ca40a980dc9a6f0ee451d4b09961234d6017867e9a67139c2924d3186be34be17483e106692326464875a9a5b076c33e4d2b97222a1c52486ad13e92ede01f8bb69a531c9c693c4010f29349616c87270ea1348e015802f0ab534864b9808c9a3f101c3cb4d1d85c60b8450b4d1b8b3e156268cc9870119345e3528a429a2b06042c14d138d4a2902688c01900360c1a687c63b0c7a2a3a3edc8e10fb534363528a749a1710ac2664d0994f216ac5224c918eb632442b54d07805600bc2ae4c1d937609f44e189b7108a26bc2e489b30ba2269c2c486b11326336c3ba88eb11b2235c3b28c1d131d321664289c28fe301e407887e111821fc2682c2e306192b5e1ff835484fb26bc56b827c9a071e743b448f38e6e1d3243cc6eb0ee909f642288f30bc2027c04d805b00be17244d385e30f4618d42c285ad131e268c4dd852708d61a944db809f013a1d4c3a886e90df21c244df86430ed609f447488830ade03ac356899b0706264a13ec87911ce22d446485430a8a1dec363875b087a10e40d3827d1879340638b869697b7027c04e871717b521ee46c887a91e723cc677c7690f4626ca479c8f30c4a26ca451c8d9114523ce3b58585108a26bc04f809d0b92310c3a887090e3e271c4d985d1134e263c293877511d6239446c88f510f623cc2a287850196265c1c08cee99f70c643af47f791b21fda422ccfb108a270c4d5805b00be167c2d185e299ff0fac67a4cfb935e2b5c67d4cfd8dba171a67dc5e1108a270c04f809b00b6017c2f187a30c6933d61708c0d06b233e2422c845135533ce2ce8aba996f1f1c4c74845991231044228764988326bc4c78597136617444d34845996e310442287610f4a172446a88e911ce1784312857d0af603e4606899719e611ec6468cf499ef1abc4db4cf393761aa435189a3136e11cc67b4c418bc217246208765193f235447488e718861dd2620c09f0136161431a89b2908b211464f899a908b26bc56b88450bc2027c04e809b00b6017c2e485e30c6a16143b288d511d2239c6208774908b266c65b89c70bc2027c04e805b00be172464f884519c2269c2f186250af611ec1f589a30b261d9446a88d711d2236447388f90eea1e143748c7499c326bc56bc5d1136521164cd8c9f196e271c1f5884501c62b5a5d1ccf313752b5e4dd8cb7138e26bc2f0807d00ba016c486894f00fe017c2e485830afa161431287650bc6235446b859d11d2236424388e711f210c43ba87850dd21c243858ad7137d21164dd899b196e271c3b085e100fa01ec2e484110f4a0d8c312857d108a266c1b18cfb133e1de41d98ce0908b23ac47288d911ea21144798ba3067533ee5c182e919f323ac63f8336998f035c195484b90c6212a56bc75f0dbe1b8426481b915ad32de65b85e1013e026c3d086350f26168438f8cc7134532de02d805f196e))) (q (ReplayFast.packedGroup 6 0x2e0a739c64d17a12cce729867c82cb1f943c340ab82ca02ac08b4b27936224cc4ba82e3077e2ccc47588e51072213459e830f07261e143c38b9d026e02946148169164d2cce17183bf0f7a1ddc26c8b331ce204e40a08393061e20e44284e718b9e1ee44484e6f802622ba736c013119d145628a891a96670b8c5994aaf955e1dda735c70b152139a62cf89d49ccf1b0412d4e6580460084001810c9cc7115c3414e6188ae155272fc1c11599397629780ab0ad9396e228855487770b8c1dd830f0f720294401811698530b8c1df870f0e260ac45408a7f072219544288827107223c4682895b0eee06fc6148a7c9cb30b8c1df87d50fb6200c72c87bd0eee172c2e687cf16670eec13f8b331069396617188eb11ca20e4426839305c6389c18780c5022d2e562f38b9489f713ec2b547b18bce1ec45ec4e578c7a284272ac0c90221394e326864f14fe39463858a809c9f0dac1da83e505c620d441e8bb3109a2cf45a6885907260e443c287870832105c0b482b109fa04d416987db15661eec40387cf0ffe226c0c781170bd6032c2c5852f18ce13542a34e4d886e19fa725c64d1bda12045844e49836609c2723c84311ee0cdc3c38b6781c62d9a722c52714dd390e1f08a2a9c830bfc18088cc9c7f38f410a85830c02230a71ec2150906230a71dc6a7152138e608985c09c6f19543704e358e121d2a411c1171046096a719c63d14d538c606589109c5f16942574e2d8a5219243f042658cba09943704e2b8a4e15b2416c0a5022e200c41682d49c53149c3f04e2785c60ef4712c0cd061d230e00a8011007d1c5646187149bfb19fc33d81ab1bf9388e052811681e719340794e218c9e1c043404e1f8c9a19f270ec5091101304660887649c37209c47e4e1986e60eee17183ba9c2f0c043af4e158a5214ac3d44e138d662912708c0cb1391383e2f280e3162138364dc897d15a5382e35a8a489c131aac53a4e078d6a2912702c3b5061d380e3558a7e9c0337743b24dff8cfe19ec6fec29d03d537ee5ff852487770eec0e3830c906720cc4694df98432006c0d58b089bef295c2c38a469beb1f1447e4df387e20cda6f8c6430e16213c47b87829bdf143c2424ded8c9a1a5a6b3cd670ad537ae326867a9bd314042924de794da379635889ee9bc30fd41f98ad2876f1d741a7428b85d23782129c1c9076e0b4c129828a9a4326bc6904009888a002443446ed85c6213a145c6ed0515378e6d18de1909e23da6efc4410a8537761bc8ddb86de27924a6c3b51299376617483349baf09843714dd58ab610a42bf4dd38a0614342564dd19b6210c42bf4dcf87c237361dc841695ab09bc56a4dcb893e1d326e4c8cf117623644658aa516f630fa6e3c0eb0ae13716550836906ce27226e1ca270dd6288a6e0c17f026136fe5468dbd8d6227f26ddc2c5059206f26dcc2130d4136de1378d7f0dc136d66bf86de9b671b9c48682709b63010401e857e9b5f060c0814dad8a1a122a6d2cda51b570f943c34da9952e1bac5464da7877230fa6d2c7c1142d34d60168d349b470fc43c34da1810e184a6cfc02d00560cb26cec65d1a670be43af4bf7810a02043094bf58cb61d7a4c5c18301fd261e5418a470b3227624c1c973150525fe32b869692f725ec4f38361139125ee1bb835f139925de4eb80eb143d25ce532859113b125be2ad81550aa9255e2f085d712ad25ae07c834e92cf0a343704953802e0bec4a94963805a00ac198495f808200fc3504905835a24124adc1cb1625255e2db85d9121a01aa4a9c0d7129f0cb4195829b03d92536171836b03960c32498c4c90869243636f82930dcd241614781ea92030ba41f0835f03f60cd45d3841691eb195c5fb48e98cae2fd200ec92d0039238649488e091b3247446c48d1926a2342467c945119d23364a488cc9197250446548c9924a2322463c919118d231648888c4918324f446048bb927222ea457c915115d2276490889c913324c444c408d921a0232447c90d111d22264858888807700a401d4031920600c242ac01f10a9238e0168d32809300a4024404b8052012a023c0910066011a046c9050119005600a808c8027004c04640118022023200ec96f003923864b5801c91b3257c00e48d192ee0072467c987003923364c5801c9197260c00e48c992ce0072463c95b003923164a9801c918325fc00e48bb92f60072457c957003922764b1801c913325cc00e488f929e0072444c94d0039020e041801c8103020400e40418082007201fc03f003900ee01d801c806300c400e485592020072042c085003900f601e801c80b3215402c400990aa002203cc89900f11ede44c87b68fab23043ea47b991821ee23d9c8c10f6520b6460882c8f5f23443d7487191a222ba408c8d110211fbe46887ee8fd323443f447cd91a21f32432c8e31175218e471888e90a7238c438481f91c6207a407c8e3101d0bce47082f2903b238440e481591c220523f6c8e10fd91f8646c87e0909f23a4464442791d2109a418c8e9109d1f6647a87d882e3218c0b8482790c6214a3fdc8630ff5201644e888885172314145475b919e1d6a3f1c8cd0eb51f86465875a8fb3231c3ad442790ca109a179c83105e50a2e413828a82e320140b840798fc601e23eac7e100f101663ec80588fa71f4c02c47b98faa0162004c7b90011) (q (ReplayFast.packedGroup 6 0x3c006800b1e86002c006800f11a13d0e2f98898924338c47a183571ec6234c56389209a6b2e743da4921801e00340058921119e0b7c3ae8d3512721a8c358893d122a1a645e381f3123a3dae1f583349ec738c47a18357001e00340058921119e1d74017802b1ec6161469a855b127224a435186af0b1224f44648bbb003938c67a18357001e00340058921119e1d747188f631ed634d449c86af11923db629189349c63003c006800b1c62252438488d3167a333c44e82fd110a2472718c00f0016003438f88c11242233c3ae8e309ed7003c006800b1242233c017802b005216142ad84af1252164c492466596f219943ba4f698a820c427b3c6b1115d3d9638b8bba8ccb2d1c42786650a853d8e007800d001624847b0c765119d3d2635188c09e87003c006800b1e86231c7a488e1001e00340058921119e00bc015855d0b92348c2c28c209ebf148c2574f49801e00340058f43118e0f247a44f5d830a3d6e0bf83ac9e930034005800f1e86231c49088cf06de0b7c57688c49e87018c0308f489c6334d4351893892c71c9c7a149219c62246417b892112c6018c03083da9eb32c545ea49219c622464490800f001a002c1c288af1ea616945ea4f578d2e3d5634e872304313d4e3b487a312693d3e31f86410f5138c6007800d001638c479ec36d118938c63ae8d35127224847998929005e00a4007800d00163d3c2d284ab0ede11ec4608e31001e00340058f3d1ea31a9c4574f3d92420b7c007800d00160e0c1e4830f107223ac79e85c9113224d42f785c11e062ec27a7c75d1a6a24e44908f331252249421f8f4f107a2d347a88bd5122a3d4c3b785a312693d4e4908f331252003c006800b070623142ca854b0b92226449a85ef0b82168c781857c9ea324847998e3112513d3e4908f33125238c416f8f3f87920c3a490c2df001e0034005892d126a3d1c7a789291242231c4628f3f12721e8c3b485ad124a10fc1e48f229243244449a8f4f12521e8c4904f4f8b52348a490c2df125a0bd448e80eb1e8e0bdc490876b07c20cdc424880510960e14293858b0eb615bc2308769001e003400588af126a1d742d68d35124a24e4356863d127a232c34b869d0e5a08627a6c7e31e9720146a04f4780c601841ab8f4712323d2617b83db12c53d1e1b6891098db149c2c580cb18da31da665c58b19953d1619f869c9e871c940464f41888210ec5664f3f8eba34d279ec00f001a002c5c1889d05ee3cee60688c69e731f644724f378a12171279ac17d08113cce2cf8d229e63166c2ac4f2f8e021bfc0354f2d80ce01943834f2b87660cba794c46d08de2ad2793c84b0eb53b06293858b1d813c9609285c49e47149c2c580cb10fa151a790c52309593c7e214848a9e3b2a4c35389fc9e3703ac4f14f198b16306a56dcadb10853c5e1d5829107613c5615681a304b133e61f582e119f22af2789c3370a5a0fa43ed4f118eae0c32787c38116360d340588f0d87fa03fa221c4d108853c2e4d9801300222342565c1c51595340632a8d009e130f3c37a87769e0f1904172884e9e0b0e041a64eff80721f4477f4f0382f603f2780c6570cb2232a77fc4f902de2aca296c33705660ce2231c52d08c615ba77ec20f0706092a77dc0c105ce0c3a6d9c75d1b653be62298b269def004c00a803c9deb10dc3414ef38e2e1a62778c02b005e157a777c5990ec93bb62bf850d17d93bae2cc858f14d93ba622c867a95db165c0658c1915da0c3a773c5891c553b960ce827b04b533362338ccc9dc706840e84ee18b12149c2b68c7b0ec92d5e5ab88e49dbf145c2b74edd8196043276dc16905622aca76bc85111f23b5a76cc0bf1da53b5e1c886bf0f093b563fe80aa904f209c4784c0b86da302a769c5d10ab13b46217850709093b3e2d687689d9b17ec2fb88c29d9702fc2a34ec99d92026c04f85e10c6d3b2604d809f0c693b1e01c80350add3b16321884e9d8713545664ec18196151a75fc5a70ba2398255dc5a11575389e7138a0a87870f0c3bc4ebd850e1dda75dc6f10eed3ae60fd8dd89d0f1554733c42b09ba117272ccd730ab9389e1dd8a849853194c0ef867c8f9b1f343e94b3388ae2c9e2ce855487770b8c4ba8933136227cc1df83e506d62c9c52b83bb0f0e2e743c28c291cb22ccc47588e511e220e442687c51c4e0e4c20c81691c9f3a1c0c74b3387ca24cc4d883bb0f0a0dac1df89750eee1ba4727894d162629f40df8b3287770dac1df82e311f223dc47e883916f220c43e28e270f7a0e4c20c85cb02ba0eea593c36b07ca2c9a72cc3bf05c60dc47588835109a0e4c0b48e58835306a47334b278a622c9a75bc839061d3ad609c8e709d672de44214eb186e2302a757cbcd061d3ab622b855a9d5714b42b54ea98a2e15ca753c5270ad53a962d28aba9d4735cc68d4ea18b56398274fcd1b1ae6170274ec50709993a2e74585be9d371be433d4e99920a1b9274bc0cd18cd3a5654a863d15153a4e17f8e918cba1d7a578c2ff15e13a3e240897e9d1b05fc05e4e8b82fe1712744c2170d313a1e3ea880a9d0b085c3504d73828e02cc06d43bd85c60ef46b94e8389b21f42740c2510dc139fe1e0877704fe0e4273ec3f507e62aca6f9c2e91be539ee06a8158872b0e441ca82f1022d39e626d85249cef265c00880150026231a73ac8d516f2) (ReplayFast.packedGroup 6 0x3c006800b0eda23242d687708edb252460b8929126a0034005800f1242231c1e4802b127210fc3b68f810eb2231479ec0cb0a8e21fc43d883f11d60c543368abc982f305c5c789349b3f1e843c94c17801e003400588cf12921d9446a8b79182d341e3d08796982f0034005800f1242231c6838c0c92c70fbc5694949801a002c007835712423cf446349258d662492490c9211b3d25160858029005a3bf24a0c5270add24b62df85110dbd20f639786070f3502360b081630f0d0186163821a805702344a4800b001a003c41e89450056231c490806300c200bc016868307ba1ba437c867f17922af44a08639118223b4472870b11722cf466786c70f0a305c44e408d821620f44a28063005e00b43ce876b17920e0c4968405080e0b7404689631b2a2bea015c10b124200ac016838106593cae3bb8ef196f2216241ec00f001a002c41e8f7d115d24b60858921001a1e543cb89630e4e060c10d8354907b0034005800f125a231c1b7883d0b0a23142cb8fa0925b042c490802b005a0dfc196483d801e002c0068921005600b449683b3065e0f2446342a785660a9a0d2c1a503360c32153c2a7082d042e490802b001e0034005802d021624647ac8ef10b0a3d4c467883d12720cbc1d9892d9ef23dda48ecc950add20f6007800d00163d4c467883d123a3bc42c28f590eca234c46f8ac70f8a3cac20b82cf1f0a23247da892d1f6e3eac0f98fb09f6f003c006800b1ea63d9e7b388ce9f6b3bc47d9c5a112693eb6176852b109d3eae014802d04913cae0858919124200ac0168f2a9f0b002c006800f1ea61abc46740a381462b327bcc6e91b0920f648e83eb129220f449a4f53801e002c006810b12322484015802d065a0e144578ef1126a16b45ea4c3798fe145c61b4ef1926a042c48c8921005600b419783b31f56042c48c8921005600b419783b3065a002c006800f1de225141c28f85115d3bc648e85c91de224a42e585cd1ea625241f58f591216240c00f8fad11aa234c46f8b79167a1f143bb8785173a1e1c20c84170556058c1418ad29ea7002c006800f123a3d4c174889d00c23de42e48935113217cc7da83b31f6e233c7d688df0f8a3ecc41ec7a110793ede3cf87970c62100c0c94fb38be63eca7dac10b12322484015802d065d3ece7ac841903121e843184fab9f561de27d8c8c51f5f03ac19d4f7982162464490802b005a3de449a8fab91d62e947d68b1712893d4e49a891d1ea60fac4a487a11ea624741f5883d12913d4e7a98f598216246449083571b3d3d4e7ac884b11be3eb47a94f59801e00340058fab10b62e947ac88cf1f5b2444007800d00161f1c7d04f59923a0cd419b80e302162464490802b001e0034005802d065a0e1445788c503f603ac49e8f5900393eae7d58f539ea625127d5c761123a0cd40f9810b123224840158029005a0cb419783b3082e0b3c124838a9f530f1418682818502105a7d3c20d0d3d3e9613683b09f4720440e84fa19a4623827cfc5930ec93e7616584108217042c488483d923a2484030800f001a002c1ef83e10f2e1e5444e85fd0bfe17cc41e4f9b84da10041d84f9987920fac170835911f223f441c8c7f0f8a0c3419a82211f2f0f2420b4f9584e60eba72fc1c71cbd38961e38e2497431d945d0841888cf179c233856a9f2310ec3d74d359a6a1e1a085c00b001a003c48e835905c2042c4678f9112523e4e1e48aec9f2324d4007800d001600bc01588990ba21572085c10b126937061878839183723ac606485f975e217a41ecdc1011a0b141d8448f8a4e162c065848e821724747c9892d01d60b841ac83c9021616142d485ad125224940658527091f3c8c1878835107a014c5d7848e8217002c006800f079224747c9892d05c20d64015810b0b9221f47c888e090fb032c2c5887d1835042e1e4891d1f2624b407582e106b200bc015855f1252032c2c58c6d061e179441a883d158e2ebc19b810b07d606244a4879f0c613e4e2d18d231252032c48e82e106b20f241878bb30ed21e7c4a483eb1c8d338e2ca8ce29f233b4c44c4f899f1224b42c589109f13003c005800d1f2223247c489349f2316544884f8f821a311419c4eaf9d5e1dda7c6c70d0fb53df6017802d0d563df260bc251182d0fe61fc833702da1e1a7c5c3f901ce0cda63dc76518f615ba7c4c02f0052148c2d084ae9f0f1aa44604b4d8fc61d6c5a6883f0a8e19bc1884f85805e00a47af8bd49f0716243b24f81801e003400585a30b5a24b44628925087e3c8a7bfc42309693d2e7a588489a0f17246834f7d979224f27bdc04702193de6641832e9eef00bc01686829eeb1f644694f738b7e22627b8c37515d93d8e2c48c669e8f04fc20c813d0276319a09fc143027e319a76dc5f30f2d38c61df8d8492432484017802b001e003400589351c62238469186250ab938c67b88f6311be1f144698ac7167a23544188bb316f23d1c7188949001e003400582df1216240c00f8edb113a0bdc17e88c7123a0f246068abd07d60cdc19a830d083204f42e58785173a057c15a828715a53b6e4858903003e0f941dc8ccf170639fc5ce83930722106409e85cb0fa23b6a7b8cf6311a62cf47188949001e003400587c10f0e23641f282fd11393dbe1fb8d770f093d0e13686e09c6324843d08934924338c449089490f26)))) (q (q (ReplayFast.packedGroup 6 0x268c5eb86a5165626ea619c66119de027c04c805f1ace2cac4dd86a5134616946474b2b8cc233bc04e80990caa196461986930d2231844c98b2b0ece0932619c09f013a017402f8c32991f323c21884a89acf10b422f4cf78b7e3482670c12d0b89332610e824897af10b422e4b35885a24e2595c05d18d207bc7124ae784fa2b2a46bc84f10862b7a34dcbd71656268c7e789bb0d36193467b469b9656268c67b8b2b1f9e26ec664876511a62cf4029869b1faa1e0c38488d71cb6158403f8923890a1a5a46bc9a70a4e359a34dcfcf137633243b288d3167a23545bc809f013a17243ba86e90d3631d43c1469b9f9e26ec34d8cc90eca234c46a8b790b921dd437489af00a615a44d985d1134e2b9c7e9469b8d36269c7e789bb11ae33247c148d78a4e26ec46a88d3168e2de4029856d1faa172460e85430c9a10dc49187748d37338459589a31f9e26ec7ea8b350ada15c43ac84611fa2234c46b8ac70e121abc35a89b7132619345e3869b133607cc66483389fa33f3c7e889ba966b2cac4d18fcf1376145c40288f911ba1abc35a89b7132619343c18709178e2a944cd4b2b9f9e2cac60e8fd5136e26ec04f8099095a12bc230842919921d944698b3d00a615c4071878707be263c6e3899b166a0d5410786b113253f5604f809b0bca18bc4d94b2b9f9e26ec04f8099165612b425789a708c210dc7e9880511ba3f427e9c5271f9e26ec04f809b0ad617944d9862f0b92150c5a388d51fa31d94664ccc9131d3f3e2b08685013e026403f86a913463c7e2568f1f095d3f3617b82f51f970ee450b4fc987061daa7e3c8fd0f8a105a030c35100c20d3a7e2c15517f2006406e4fc384de1b927ddc32d0652054c7dd4fc185ee0ca47dfc3d307aa01aa7dec2f90ca60cb4194867d0cfe054c2758fbb853e01aa7dcc303060a23627dbc3850091067e21c8541062a0c3c143819f05ce2b327dac5af1f6701242544fb18ca61a027d5c59f0aa93e86276815700d53e2639085f70a253e1615d874c9f03148c2d3862c9efb083434c4f7b9336004c008801511b13db66798b2d030603f27b3c785173a02341558ab29ec30bec32a82f912be0bdc6d9842f0d2d3d7e34c869708ea08540204f379f5a0bac3d748bf80b222fc37b4f338cce3c42797cf370b8123164c78013002a00444624ef785c23b361ac83349d73054c06d4eab93160d5271fce3d066a0cdc0fd80eb13b938f65348eb91461389604e8099049137462108eaa8017002c7664db780163bda6dac00b1e5d36c60058e3c9187002c4614d7f801638fa69cc00b1b6d2b560058ad48107002c0414bf780162fda691c00b1b69255e00589568103002c040403d801600f2042c00b010900fe005803e98e7002c6d84041801601024afc00b12bd305e0058dd097cf002c5f34bf1801635fa5eac00b1a712c2e0058b0a80d7002c0354acb9a42027c04d8c729293036c2ae494582ae052c1d6493d91761a94464493989d6117249ac00b0b3e36c2492c149025d2486147827092330cac197838503d924562f483ef0f111df61e4877c9223110421d8aca9207002c01f80410d46240a485c1930c65240e46087cb8caa1c5c34d47c98a4612a23b6c56f09f215b2085c1890c65018e0e481c31599007e005803f007a0b7c17082e311b22b5c44e400f838a0b94188400d81f60d3a005c00b1f12007a005c01f001e003400588e10b0a348a00fc01f122100ae32a872d1e85007e085876d005624e4007800d0016007c48c838106fe3d9a014c7290f29007e005800f001a007c01488e0805f05ec07f402d8e7618ca014c309124224f43b68029005a23ac55e402d924224f44a4800f001a002c5d28f61001e00340058945115e2f542d58d22805300ac49c810b001e003400586e90dd6232c38b8655178e195438b810b00c6003c1c68f331a021a6410b82dd0e9a34fc24c8d22803f032c015893906121db44a4802f0052003c006800b003e0f145d988d5005a22bc1c686b3126a23242d68f5e803f032c01589391292007c0e58bf1124224f4065801f0eda0c2410f838d0f921f2c2a347c9805624e4007800d0016149c00e87c912491f2e0158939003e1db4184821f071a003c006800b087e23243e585ad12691f2e0158939001e002c006843f119200bc0148f6d095d1f26017802908f61694255401f924224f43b689490216003c006800b122a0e0c467802d11aa23745d7801e805b003c006800b02161db41c188cf12921d9200fc915019600ac49c802f0052003c006800b168e2ecc00f83111c4a07140168441087e10ec46487cb003a11ec7d984aa805b2d1c085820f005624e40178029001e0034005802d0a8e149c357801d119211ec12484a90e861a7a00fc0cb005624e4485801f0eb2151c220843f0876305c3e487cf008e063408847cb9216240c00f87cf0fa21ea43e580e51ef50f161e281cd06293d462438582924300ac49c800f001a002c085876d1ea20e0c4904f778ade07cc0718354844f043c113841a9ea300ac49c800f001a002c7a84f5987be1e5a7a9c0fb06a9031e1e880c706292f662f38bd89e931c2c3c24c179206007c17382e50f5124a61678416906f038c41b49218d46233a3b6c00d0016003c01589390eda233c0858029005a1ac448a824b041e3d22463c7090dc11db649a87a3126a) (q (ReplayFast.packedGroup 6 0x27c04d859b0c5e17944c78dab0b322cda422c13d08311a6e3d0809c887b1e8c04e40c38b1a2e846c28765131e063446a88df16f21f145c1841709b20a0c738405f83c219f202ec09d044e108404f809b087a18bc2f280c300ba32244e3805f0eca16644c7405f80be234c59e87c119ca266a061c09d0d36030a21ec09d0186016c4d3898f06f616142cd89ab0eca234c563805f0ebe0b7c17e8c38813b027c04d84210c6630742f989c700b6269c76485a91386263c2f28585013a0dec3b28be511a5108602d8cb9134d05ae3c3816b0ad90f9e1e6837d8b9a1de213ec5cb087a150a03ec3630675017604f809b135621142fc862e80b7263c02d805d0f8e270a02ec37d138e017403e807b00fe2b9a02dc05d013e026c1f385e50c6609f402e837d138e23545bc83e70bca027c04d86330b92252c4cd805b0a4e2d1c4c7858b0a86234c02989930ade10842a280c91d921584298808f121216c424687790eea135c1448059187a21a417586650889264e075894b13350f9e469805311aa2de41be89c700ba016c293898f0b16027c04d8c7713360f9c31985c912971e5c1ff8c6087cf2b441bec05d013e027404d83e70c6617945f1805d11ee2de4621837d0eed0f9e02e827d07ce32dc4e143e78b92327a1bec05f07920ee44cb8c8f133d017602e82278f46270a0cfc36101960f241708adb186901764c7837b00ba172c2e6805b0a4e263c2c5894b011e24243b288d511a6237446f8b3d158e014c5d787c5033e266c0758c770ade1db41be83cb00b21f3c3e9889b1e261d5c79b846d044e01cc1f385ed06760ad43c24227811e252c48487cf1e260bac3eb88190fa23bfc559833b0316089c101437d8eca234c02980eb0eda31dc6c2876511be1f144698b3d011e24241be828300b21f4444d89930bda062c1f48ba09327252c04783eb1ece10621bec94b011e105c1f383eb07d21eec44d85ec833f016c4c7858b0eca234c2938acb0f42016c4c7858b0eca237c3e288d300a62cf43b0807b00fa01fc02e8d210b92149c2b0853100be252c04789c70d362e5430e85b113260df40cf8ab30f0a26ec1558709082e3d7c1dc8ae1133d264e02d898f0b161d9446a8bb300ba172c2e6805f011e01f403d890900fe1f441e58d851ef21bd43788287136e26fc5ed89bb0d56264c5c48e77182b032c18a4b9581d217a42b64acb935e030a27dc4fd09f526be0298b3d17290df64a5808f07da0fbc559411983c20cba061c7a1138d017602d8527131e162c02f808f12121e8c3d089c3138e0dec3e38c1111aa234c46f80c301922d1c5bc8b3d0a861de43ba8b83086e135c14486e90f721f44401811900ba067c4dd8cdb18f1067e4a5808f17b22acc0b8c3ed0e261e1202ec0e90bd202341f7817080b7027c04d807d00f601fc4d5884500b6270c2d18aca80b7016c4db88451356027c04d807d00f601fc69085ef135e18ba02dc8451356027c04d807d00f601fc63e89a3131e14c402d837d00f601f403f89ab182a3484422805d132e017c2e0875f05ee33b202ec5970eca23545d98b79168e252c04789090792223c6068abd087a17340cf405b8766263c2cb88451356017c04f809b00fa01ec02e805b00fe3224642876511aa2d1c5bc8bb30ef234842e685cb0bde18bc2d089a3190e265c1ed8c8f85ee1d7a643c5971296023c484819f111d32161d98d8498fb16845654c5587721dda623c0dd065d0df64c7835706ea0df44cb899303ce311a620c3cb082d30e64cd8c3587d62b7a611c4c90b7d307603e807b00fe3482604c4b10b7d2fbe403818e95db027c04d862f0bde1a6c4d54acb9fa218ba4d7c5a1184523ce19680b117a9223e1ba8aed01962fba2f0c431090d122e218848a81330a0c20b405f9596270c04f809900fe23cc2e488450ac2310460e89bb186a269c61c86510916017c475887b18e210dc3548c0880bf30e43298651111e23cc2f089af00be01fc3278cc50f5a267a61cc8f3183a32144dd4c1d8d0a193460e4c359596270c4dd8cbd11e621142b0807f137630d44db86510916027c04c8457095130d656586a313852cae09683ae91e72cac56589c300be23cc4d38555186a26dc5eb86a3137633bc7e74c359596270c3268cd3137523ce479807d00f601fc02f8c35165614c456589c300be26dc6b38c7c965723cc03e807b00fe017c5958c358c9e19442668cf6984f2ecc5bc83d11afa0c52595c9b71596270c04f809d0132017c35786a3134626ec32a8c3519de31543a686910952359c2d387a491e72b2c4e1807b00fe017c59588f3191e26dc6438cef0d5e309c4d1861d0c2616746b38c38990f2b2c4e18b2b190e323e56589c3013e027403e807f0c9a193c4dd87370d52268c712874c91e72b2c4e188f313461aa43578cae91e7323c595809f013a01f403f8fd3136e193471288f29fa7323c02e805f0cc21c1c7e74fd18bde34827e7cacb1386027c04e80990d461d3425686911375323e56589c30caa193c6434b2b965633bc4dd8c8f13463894642cacb1909389604f80990ca219d425484af0aea36b2677c05d00be19543268706991f2b2c35489c2986b195461a4c619706267a595c09f013a1d343c6875295972cac4db864f0c9a09f404f809d00fa01ec03f89b30f461d4456587369867035c2ae4b2b8cc233bc02f8c330b56) (ReplayFast.packedGroup 6 0x61416580129cab063472a508381f2160a840c7210e463ba283fc7510e920a6416e507d90221f4a83dc4c904e141e617a837f1a9541de2408483002201020a7c14f0325007600a80110026007283ac2171b62160a71ccb830726172471c50738e4e1c946db5071809212b2837c2f506fe392a836c06b08b21552835c6590cae00f2834c699042e31e2833c5010909419610b84050699418e1ff879a9fff17d47ff50618e3a417e16c874ca0bb06d40d78248a0b7149c6484f8d8e1e3e3282ccd290f2a1c947745057841e0d4282ac59718313f9668d8fab02a613ac035468d8b8216fc09284c100d508861e482a7082e0c347d4822104063f940e840a387d61a3432280a29d070f2442d88eb11f23e5c20c8abd181a0a0c7b3813d1d05414e1c18048a0a3167c2bd504f8b562f4a826c37f05ea3eea825c37b06c62732824c5ab1a05028e1e4835905c21e1447c88f711fa20e463f8b790f8a0cd419b8c0d157a3ea418781a5028213640515047880a3fd2822c1db0cfd410e0ec83289bdf1a646f7869c84d709ac00950418e6a1e52755c3ff1d561e6a603c38b065122ce31e8c3f0dd622ca144c785173a301a04cc28901310a06142828083eb0d7c17581f51ed52cfe59f8ccea07f1c6c38e80109f433e844fa86ab150d3e8635186b113ed016e02d8fa09f6f016c7db4fbb80b63eea7e0c05b1f813ed602d8fb49f7b016c7de400b80b6002a6dbc05b1b6d36d602d8db49b63016c6d84d7f80b635fa69cc05b1a712b5602d8ad49a47016c691401380b6004a008c05b0021005602d801497cf016c5f34d3d80b634f25f8c05b17e123d602d88f4960f016c5834b0b80b62c2a024c05b0091012e02d804a95fb016c57e406b80b601aa7bac5271eea3e0a81ec721207711e434f503980b6230c00880150026010434f50378e3e244c34b8479176d40d602d85d90bae01aa08ac7d3022a1f7a819c29b03dd40c61b68efaa05f0a741974e6d80b600547364d1980b6181c3048d18a05b1e546c68354a05713ac276855ca053016c0f38b890cfe13ac7dd50278af236ba812ca2103f629fa7dfc05b1f7d408e14d902182ae0f6a80fc29f053a0cc2778cef118a93ece02d8fb2805b1ce40164e6f80b600547374d8f80b60d4434e8d8f0d3140761bd89dca037142c80cc5c7167616fc80bc14b1e0540562be9013816203f26c0c1851b0140463ae869d12fe0b2410c45db80b6176c2ee806aa01f175c2e242718dca1b7c1628270a01b1aac4f4500b80b6004c00880151139401636f90050dc540261f0836303fd401e02d87191a461b8c3ca90058cba0b0c138500382aa0caa800c05b08ae398433d867f12de13b414e806a9d1b1d740c18e8c8997141c21784ca898b006c26282729fff016c260806b0baa047c2e04ffd81f20d526ddc1db1b753fee043808b1ff312147fbc01901fd3fd639a879a9e0705ec7814f898906146c7c44ff3829a064a7f8c125075d3fbe3518a0e9fdb0af43a64feb88ee15ea7f4c70b14213f9e291862e9fcb20544064fe3880e101473b4ed59daa1f3a7f0c0f701013f7e0c080bc9fbb3c7c121c05b0486012273cc4ff1cf126ee4dd87749fb70a3416e4fd9999e3f5e3f28c549fab08241254fd38b4615ea655ccab10f13f4662a8fcf8fca36aa7e1cb7918a93e4e26384c909093cde50082e913fd3ca626f84cc98970d646254f13946e072c4f44f0f8b8e16fc0a5812e9e0b01942f14f03816e04ba780c05b0f2e363c3c94ee980b600446db4ec987b2171c2df814b09d2178a725c20b069939260a983dc9c1b10147064e258e5e1e4a706c7310f292b6e56d8ade9b7312ac25684e308bd363e0c08afc9b1b0b244614d7d81f615f2461c05b118530d61b08c3498db0b84636496b860225aa67cc05b028e01aa67bc7571e6d223e2cb888e80c700940314911804a2442677c0391e5133b61bd8f9299b70d6467c4cd385fa3c3a636c35b18d932f65de8e4a997324ec7064cb78e063ba2657c7231ef9329e32c8db8994319747e14c9f8e52363a221c423088506a613f81a8966b0b04724407b8a0e01ea33ac675166924860d68920991302dc7814c878caa3c02642c4ab0a0212ba63ec05b0026004400a88c098f32da4630402f816e00ba630c05b00220054009895e9887060c1aa4bb780b62eda461c01311851fee3fd887e987b115c2ae4c3987e2376260ec01703c22f525f2c3c906b2329a5f1c3030ebd2f6e0d5869c97470bf41ff834c95db005c06d4ae791aa2de43be4ad1877e3aba565c0cb06b60c3a554cb791579271e2d9855a938716cc2aa49bf890a2aa24ddc8e5136f2cf43e049b3877e1dda4d5c3050ebd269e1f58ef6934706d410c499f817e15624cdc42f1b65265e0da821c932706b40f6498f84de1b824a5c20706990aa620c841d05520b52484c2e106711a6e073810e887b07cc48944218de62b4a113c2e11b19030e00c80da813f32c43c2409d85060a2420e409b85ea3c12047c1ab03d901fe47c85171c5501ee217848680b7016c4d9405d816a1d7a02dc09d044e016c4d3805d1346169c210809b013e18bc34d807f00f6271c5768615011e11ec5d1408f80b6269c02e89a30b4e328202ec05d0d36271a02ec43d1386322402e899f0772016c047890907ca252c06189aa9297016c4d3805d133e10f44e18c890842))) (q (ReplayFast.packedGroup 6 0x1606020803d0b0148861dc8a3ea43f28b44f58a4b1a62286290ecfcf1469486e18182630761457e2cf915ea433161c2c589d0a42f1e0c38592029e6f249479b5215871a0d3a909c4d90eed48461f08a36a38b47143c1520f940a072c4f6520d9f7e0ea2905c3eb1451482610582cca40f164c52352058a4e304a901c7c1144d24b6745892d233a0052900c79d1a5147fe5138a6b18da277a8fecc7317ed47ee1d286e499e31d742de8cf0a3f3054c05e51e78606479a8fbc609060a04b47cd912ca3eb081416651f393ee1c2c4fc51f18b7e170426e812500d547be1f58a26a3db19645f150fb8606196487d8213002547ae54989fd0d5a29428f4c3eb1449479e13783b0a3cb116489951e3952a1ac44fc50fba1f6004a8f0ca4b0b1a29a28efd1bd01fd36860458da0a3bb0a6c19551db842e0d328ecd18121aa22048ebc08921dd475617a8381222e1d7c0d8894ea3a737dc5324edb8f3e3b6a7e7cfcf170547465c187e5199d34c60fd8d30a39f1de41dc8c0d140147361dc83c91401472e0758df2a2d729fc8b58a34a2f345e47758591148547261f28a2ca38b1e1c8e29168a38f230c7748352a38b1c2c8df51c38a1a121a8e0c0b70079390e7218a3ea37f0f9451c51bd830605ec2e14e459c8a29828ddcccf146924b6263892ca373402c6d59086a36f0bd41bf8328a36b131c2f885bea367012c1c48244a36329a463b89dca35f295c5328a0b170e27628a2cd5314da297c2c589e09aa745146a9425b872e0e4c157825aa35b464403551ab965e245a71eca31143a0f8471e51a99432304c51241cfa0fa073a8d3c3e1143546961748a28a3473184653895ea34302c401e519f8716253a8cec6df058a1b928cdca391b4628928ccc2050379465e5118a0d06ba0c3a8cac01118fa004c35188baa327075c0de51918e620984370510b82520202853c301214d36de6db820b22160d528c7c79b231216fa8c6c5ef0af5462e4d98a0aa313142c440429185220cba8c3c3eb142d46162bf80b118e5460e32e826b0dc145fe08f812922fe01aa8c0c5bf22f617128bfc26501013cde877832e9a3b347479b517d87e2286a8bdc17f21dd45e64ea858d13a145de10b83549b6f00446db88c306a945d65459173949e1acc4fd51718b362ec28b7c3e5146d45b6733845d09d216fa8b5c70b199d45a61f28a3aa2cf00440975165a27e1de443c8d36a2bf41448af857ea2870b0c15e82a09f2b0fec17e8f94955b10b421586e521ee2ab41d185c7030a450a8b1ca2306ba28328b0c2670dc9457e3008ee8a26f061489b4e339c66299a8aecc890b01434677490d1098e1b8a8adc0eb19e94566301857aa2670bdc899482783023ba23dec3b9104e1ef28abca3d0f7a284a8aac75f1b3a0bec04051358032132489a51538baa01aa8a8c2f905f631ca8a7ca5d14c23d2452d514d82aa055c197514b86fe445a8a4ca3101d6273a8a3cceb0b8d45162cb858913a9450e2888014a28306040be8081060202f2413c827072144fe5c18a36a27b18e435090e4a277328c097513985fe0c040425135a26a171a89bc08902fa22042e35135829605f409751339f7e0cba898c17d0b8144be57091190b7d44b6008850919c108860d28220a25729443548a92994b0bec65250ab85c642aa894cc890b05449e2c685891481449626e842b08b538f650e8e3d13dd448e17a88f306a13996732890ea24328b451c911f8d5a27a2598cb31123d44765308a3f142a278c54c82e319d9446e0458408a23322042158084a22f0bd41964f139e262802888d1110b853fa67f48a0ea22b1bac6c251138c0200540088c72a22343bc2ac510f8c3618743a7510d88521212885c0b701fd44261b78359145143be05990eea20f2a3452886a515254416526859314b9440e033806907b544061e48a0c9e3b3c7454650ff8792361287ec575090943ee13481bca1f310042018012a1ef0b2c16186e0a1eb06140be85c2a1e7101c2028012a1e327a43588a36a1df051c0974a9f953e2a0a5f9c2e317e506d635081b50ebd43b652e864314b5409681289f2a1d728c42938a2e9cd739ac54a50e995121c2c5435043870a410a873c385065143966878a890c862a1a871ca6514ae162c4ec50e185c20cd286fc49f21bb138c22d4d2380d6130469150db85ee1b8437d8bf11fe33efc7f850d9858e1042843c013210d435e27184e90c6d435679790d3910217125a9c55d0aaa02fc2c28b53061d434638d871d1dd1433e6388a629fab07647ea50cd8b4e42d2865c2f10fb14326394879aa18f1d7c17c82fb008143163ae832ca1871934860c1db161142fe21b8aa2a17b193434c50bb88f61a7a85cc6590cae236285bc64d18f142d63269000a1670e341a650b182fe0bf41d88d81052209ca857c3010022085c7fe50ad807e0d52855c3bf136642a64138392a14f0bfc04050a58b3a3faa851c20b06a9428620284070029427e2ad896f01b5427630e909c958311d4560509d8c32155284ad0830c1a42527a9c2ff040e3d4a81dc7332075426e26486dea133032c75750978902010284ad0830c160042849c5970b2627427a9c4071ea542261e484189a7b120c69e83fb07fa40e2842d085211142466c6869c954f1934553508f89021a82846cb2d211703e48355089830a144416590878022005446650858a22) (q (ReplayFast.packedGroup 6 0x307617c8c1ca6f7040c05e5379a342253a9bbc43f14a14dd614a8297065d4c660089318a6e7325c19d52df9a8203ac1b292df11153d361748f4ca6e320143f1536f8b0e163c4e9536d835600fa9b5c6ad13e54d869b0857ca6d30e046ce82f523aa1d7c030865b23414d9e5178a5d14b229849ab93658dd63f629b1c01901f945f68be8a2ea6c315ec03d9016a6bf29bc3858a6aa6bb3fa450a535b949a1c2c5285359a1d22a329abca5d0e1629829aaca410d5a27b249ecc7d0026004400a893ca02f16fc80b85c6a5430bbc95050a985d20ee462a83e1215138a67148a6ca6a730ac50853518a1613329a7cceb2272019c266534d94d62b7c4ef534b83ce452a9a4c01b0ca20c1a9a3c363144d446e044911aa68b10143cd534381120064261812f0b8d4d0614d814900d5208e20b8419054a0574411533f941a18ec507533d87c23dea99dca390d5228b299cd1531ffe16fa99bc64325c1406e287901aa4fb308c78284c9184649f483d4e218bb240d46da8e21051e1b8299ac4c7121940261749008a63f4c7c548533388064aac04053018e0a2f9c092926aa48b193c92250078e321be480393010e914cc60f4903513854cbe0a483daa65b137c2e35225945e48946ec8a1aa65739dc1df900aa6531c6437c91f6a64f2dec8e753258b8215740be90eea3ef193c87b86e112421a0284dcd190e4e100484d91f726470c1491f5279898e4c8493c8ac4a5db131c976532197e2491298fcd3114514c761dc8b79106231541c886e91d0140b617e902ca0b30dcc4ad502d87fe4164816531b853a44ca98cc013002a22ea91fc5b9247d4c5e23687aea62b15744a7832d03ba40d2989c879181a2832988c019003610cc1834c5da2ce005462e530f85d20e4a986c4050f294c2e51a8a7d1b4e2a02984c3b506de0b8c5a9530788022b54041530591aa2de462a88d516f22af45004e6f802239bc35888baa6071704877855ca6034bfc3038524a00f019c0349006a5ff1c643c9492d8cb613244964cfd825a33f4595525780ca495a97ec6030f25401e803806aa5f7100c87c801500222382803c4c1200d4be65c18a34a5ef46042ae4c5998b23d220ffc36307d207fa97acd7321a94bce2cb8a56a5e304b404252ef86de283a976c90d25494bae52c92e98b2e276a973c65d037945461b789ca9ab335648a850cb9c2a432c3d44ca18df632821f1c39707c6045a927c5c702aa493a972c303075d4b8e16183aaa5c30b8c3ec52df90960cea96ec25f07514b6e86a855ca5b3149c50d52d7802a3c2a96acbf10e3a375a969c01701b926ae64989aaa5a3207478a52cf876a0dbc20b52cd946a0b8c50552cb93621ed24a5c2ff1295426e56a909b119e1bf45f884c9206a3c92964cdab140131262a58543019a3122958c6fd25614b1e1e981e305ee0ca2962c08509994b0e78487cea583197492292bfa57e004a83dc01b0cb641ea95fc71d23054af638e8012a577196c264890ca4a32e0c51c4ca1898232827efc30524a23f7c00852b98cb613249228f43245d4ade0358fbf02aa0cc295ad00300d54ace09285c69fe30bdc7f8806aa5630f4c16d826703c60a82957c12b255b3c5c935509b95aa233c32d909a95ab19741818ad4a5570c1492852a991d63a0c4b1c3ed12c54a9e1fe83fb24994a9681a868ca5330bdc7df9298a5471bec260851f08a6175c27752a185e233ba94fc093012a106a94ec0111cdd4a661d583a9024a4a6294dc6f507961dda498c65b12614a66133806a908b237c3e288d516f20f344228778a52f13042774c4185a631021bec3d106f9264e147899292c70f9c4b1413f8b9a04fc3bc529589ee3dfa0b9c173252705140c952919e2a1b32947c5d11f01302645a8b7910f230245804c2f941e30bc543528d81f211cc0205093a126274c2cc8a40a51728b42c98a2ea09b413488191b6a5130de41bd89c8a50f28e43858a3aa50b2d3c32891a0a507333c50052818bea170293fc8b911f549f62e3814b1b6949ee2998ec4a01b403451c52798296171a93bc6e9118d49d693590351cb1495e06c9256918f214447c83910f0a0944463416382da058a939c3bf05c60e420b1c163021d49c60c68ad2a4df1b5c1d7526da06a3cba905d20b153149ae81a85c09cdb100c20080111cd949a62668ce0a4cf280c35689e49cdb10042018e6ca47b48f45614e6d98fa39b43558e6ea4cb31fc77b52638c0e2bba930c4b10d99497e1fe83fb0025497659e8a7f24b73d245404b2b860a2caa92cc7f90f09495e81a855ca46f0bdc096923715c149568d0855aa4a717042df8125097a01aa604c5c9181149460968ae11e2e0eac2e3903522a6055c927c4df0bc549360088e6ca497004c00a8011003a1634464524986aa23627dcc2fd1f713d0e38e8f429adf43dc6b751538ba6454a923c07b0b053d4600a8ee91ea14916263871b0dbd490e3788acca483175c8995239a10648e291fcf17206948f62618084a477130c00a4f0580d23c12903d20714ad48e69188582a46f171c26f8fbf246b2e6c1d782c304e548ce4de8981127e3a0a460c29b07b922be46088cf0d5622ba918c6510ca600f2917c0150256171a916c3c9142548ae1f28e42a4532a648e88a3ca44f3efc17b8c46a44b27b40fd8a1aa4473034508520da2660bdc147920c9c7f27dc54991e91c7d) (ReplayFast.packedGroup 6 0x4cde52b9121243f4e9451a51eb98162762890c79d0ed5313e0f391b68a5f14bc6274fbd83c23ef256dc0cb06b62b6a726c70b1d8a23dc3c248c7a7623a6200fc421118e007c72687a31e962e2c025932b224238fe5c5804b265647ac4bd8e3518fe38f490f8a2505d238fa995c1e7070a4a4e7de9267849e092c16c821ca43f25ec9338e3518fe212490f86ad13cd38d61f283b910b623ac47c841718aa1e1416786e91c69499e4e886ad1391393676d879f0f262e2c1658f4d08112e1e065858b10f620e45c38e4d0629246e31992930b85007e46384210f46007c7a5891b1f921dac1ab8e992656499c51c893b12fa26e452d8a0f15262e444ee532b94a628c449589a912da281c5378b9113a9499e933911f1459499e93393549d33193c37c867b0cfa449474c52678a4e0ee4995926705c6302c41a88390fb2190c54b916924654cae4e589e305c60f947f1491b803e3d2c68e932b123628e449d897d1372296c5078a93144a0ee41f091d513b94cae68e8a53146224ac4d4896d143a281c53783b907c247544ea4b9187ca2e42923c35906c2272a48dc7a30ed60d5c1c393b11a3a246c5178a3f1402344e50b819f139d246e1dc8d132656246c4cc895d145627fc92389cca6570f842938fe31092210c5d98ec5181628427f1c9cb13c6243c4a8898d13be4ea47414d13924e26944b48a61140a286c8d389d301d6344a7a5c7a31d9d007e3d18edb0fba2bec93187271e96101c8798fe321424cac462900b003a0044470801f1196302c2938835266e31f27a5c40902fa3d2a463c8c714fd4ece512884913b909c632786f90cf619f489281e903c209c29d8c64f0df219ec33e912503ca076c13853afa24a19ea9d6c1e116113f76892919d12421b92463ca352756231c1c0854185ea4cbc2a085c0918f10847ee8a5713b229945428a210a4e0ee41f093a110920ba431c864318fe2a0437c88c6a75728d47ee93a6a753190c3f053a794ae4e964ec92cd077224cc4ba89b11416491c54253958c9e339a726c1bf1c994d2688d879aa4ef05640bb8194a0071d7c0d7867c9fbb1e743cb8afb0e4a1c9c7ee8f0ba142101c7854fdd8f3a1e5c2108afb0e4a1c9c3ee840902fa3d2c7a6c79d0f2e1dac57d87250fba05f489b85c10b8e137c26686510ebe0c6433f4f4b8b82171c26f84cd27164d2268bc5a30afa3f4c3cf8f009a270ba41ac9394989b0ba41df835b1e452e461dc82e323a92126174836118991bb62d6876e884310843d186ed0b461da2376c42120061e8c3768383109228dc4f486b31d9e28b2424d0030dda0e041dc83830842344c424893712f226d44ed8a67141a27d429382e31d6220d43ec90e50fba2a348b791d4909310843d1876920061bb41c184210b5a2e42376c4212006344c3768a3721d6212450b4d0f93d21acc5164849946228e43d189cf109228b42d685231e9a18d476d8afb24c605dc393900a9093162c21f846b0d5a35044f48883070a2d1c5c38a008ddb10848018d1306ae1bb45438a2514d20f84174852710922b7c4ee48498772210c63f8b79109e18e468787dd152649dc3bb46ed8842400c68986ed14460f84174835714ce149c5b989db0b1603ac56f88431092213c40290e50ade1f742358f4d14912dce2d68a4913b611ac7a58ade8ddb108480186ed16e6345c3d185231e9a18d476d8afb24c605dc393801c96e7344c31d83571a063d345b993909e9b1e8c29186350c5a05448a981930112021c7ee87530ea21bf439b46ed8842400c68986ed0b5a4e4431d8357274a2dce7a683e516e54e961ab8edb07be2dce9d18d1d070a2dca9d1c5270c76213c4218adf0d4a2862689cb170b5a344a7a6ce4514a229bc4f18a2b08d63d32923c3e523a9400e21087a30ed5344e6898a5a9d6b39fc75a83928a83171c78284df2042400c2f1442188421e743cb926315f61c9c6818f510ed61f74872854107020e1452b8a3514fe299451089f30a4e0ba47938d308a8310843ce879724c62bec3938d031ea216143b583570fba439453e8a57146a2a049668a6514160ee437585270fb221dc4728835235e1dec2a0830e9ea316947a8817d0302491c2e34421884229fc49989751362295c51a8a8507ca0ee49d18a0b259a47544ec53a3870a4e1a5f5c7e11d0510865f58420a72b3a0c63f8c4aa3ab0db40658eb79d6e3a0a5f5c56114fe29f43b786ed8d4a2faa210ca7f150a29f431d8a3514ae26c44ba893314ca149c8ea8a0b259a1bb43f088f711d646ec5ec8dab157a0f9c94d87130bd210828ead395150a29fc53e863b14ae29942938a3513b24e848ea8a20a7430ba4427884318694e7e3528a46a73b0d64723539b8a4e4d066d586ed11ed4cbe9cb832b065a440c9a051d585ea17043af9397218a0cac8ea81e3265d4e6615f8736a72f02cc0a380dca72b3c1481085c914fe25d44d88a7d14ae28d4542921d25f218ec1dc83e523a213f447588e50e2621ec4269393259a0ba451083810ede1614575539387261f840b485270f692bae16f875915d60caa689cd1314b14e4635289d0a71f28dc35389e8a71b13b42728752a6d74dac523538b80324d442e3538994a21acc4fe538794fa1a9c4f94c9985d207ec1af8c98a70b004445d53838d4a28b29c0c2c7043934ce3298d32a6ff0204042808318b94df62e885a90aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x18e48428b89150a288464c89f2a10b1ba437c8fd1152d31de321801f0bca181c304908521da1e7463486430c7245a463b8a6b21ee007263bcd030b0a1d5431c91b921ee289c63b89dea3733dec63b88c4a2d318ec3ab863921ca288c4fa92110e3234c498e8842a10b18e499f8a1121ee39da654cca914692bae5758882995321cc6548a56992b10148374c7798ee32544244c83a72a4da2575cb4716f2213c6418aea9c7b1e3c8e3820b06a60d3418080fe9953007c71e8da11a7617945059085170a060c77485030a222e1404d82f50702299429380e30ede16142b688f3110606ac5bc821b18aa08cc65450858bca438c4ec8a650a4e2884174937118ed38f6505801f0f3a1dac1ab86070c1243b43ce8c690efe38f49e392d69c7b421420482bd277638f2876d05b1dd2230c58d505b880a4f1a71ecc5511d6416c63f85271c79416e47587e105d2288275ac21b03ce23ca463d06f26d121ce25b91f710e617cc51e8a5f14da149c54885e5118e18ec322864715320f941da82e3130a27044a18fd11f9e36ac26c85cd11f223dc41c8b79106239fc9dc48c7a6822a62439ca83096f47dc2f290ed0bea17c42f984b710e628e4805863b0c8628dc51d8a2f06121eae3d588c690e71d5c2f985f10bea179475a8873127626e463e8a93054646fc7e78fd10f0e172c2e688f716f220c473f92730fae20940d448738bca17cc75a83090c76190c43988c7a0b64714463916914d646e452651c5a2de299c52491b98f0e2c94902505b951a231c54b48738bca17cc75a85f10bea190c31d8639061221cc82d91b90dd23f428dcc5ad0f461dc42918b590ea619f40098295047a07aa82dc63b136a25e449b8b9113b5028e0518f6a90e7421c5468a970f571be45ac44b7a3ee43b42f985e5096e296c5348a3927362a4a25bd1f721da17cc2f885f50bca46e451890eb201628fc51782a3133a247c4b091c5145a11ac2c3920520b61ec4441851705ca0b9c5a388f904fa1e1c6af83ef0f762acc43987ab096e10e421351c58b5a0c243d18b590dd21dc455e88eb11ca1f8459e8d1d238a0e0c37c938ea37347dc87685f30be217d42f282e31d6a46e44d48a6f125625b47e783e5076a172c2e68dab11f223dc41c87e116f220c429585290a7239fc1c883130fa606743d751b98a4e0b8c3f187d9109e201447288f7240a31548dc86e916b24e9a9e6cc0b13c52d663d1852316b14e9e6d58a50a3ff302c4ed51eb85b21d2a75ac2e3134a249c53083b51f9e0f947e88dab09b223dc5bc88311d6943b68fb91eb14fe28d48768309274d43b687686090c0e179451a86430c7618e48ff53cb8ea2342e685874aa3ff4b5c9e38405077247fc87b8a7ca1db1824303863b0c7243b452c93c121ef43dc9e353c99f92389a9e0c011002a4f029e3c79d0e4e1e529e2c011002a004c46453c386da27329e0c01311c14efe32790f78df243da9deca190d4a288a3a7c2970e9d47ae8f58a34a7771ba43a551eb94ae29941dc82e30a4e1f6441a91eaa69f0a6c341530791ee333a8fbd34f003e2a443218a950c7618e400f8a8b003e28f498391f71532297c4e08943130a2e444f053b98f9e1f4c3d48811018a0c3c189836b03a147de37c87a10e321e643a486df23ee148c89240ab900602aa9a7c01f147a297c53683b50a4e0b8c3ec883518162782983c01f150547561e491d495b70b8456d51138c0a444a858c18521614bf685393069fcb016c7f24ffd86023ff25e0c72925fa19540148bc10f2618349a753b78e521e7c3c985f30caa17f43ca8185269f2edc3508c6105861b9c87b84e10995465600a91949fbf04b47ef40a3806e028a7b3c0951ecd1ef617187bca35f438c8d747b188de1ec2965c975259548d617b9234836b19640da4ccb8a4e332a858c08721614c1e17e934e9c43193c71052798c0e49e2906c069241947662a991d8a263061489850c38036430a808c01b20214066301901895a30b8c5684c4b85c2312a6bfc2171afd4b5603292d4a40b161c90252958e624c1a8c6c59b231944b68968ae0a26b44d4611504385f2410a7f2c29f1fc9319632c8c649b77194c6dd4db1842e36c269cc65d1a7148ae1c7922a9a2f17bc68b44d189a24a528bcc76122f143f628690fc898b022c2624f7f89a23dfa7e2c5531f8932de3268cb6a10b1e44842405b853e016a9dac093012a1072345c7830d163dd29d8ca930d462a329d5c40718b9491637c9244a753029412d53899e72473a99bcb7718153f767ee867c9c370f946678e1b17e546c68d88a24a51b294c4e98849143549f65378a3f13c6391451582e91e4e212290fc5a50afa4a342bd516ba7122a327a8d38714fd38d63a985050a49359651189e70d662862138cd6514a5007e00f8b1904e1150607c92310ebd10862a0876884e3108400f82711c6a1d9c8b5879d0afa038c9d58fb7070a0e041ab8f5114fd45ae93e80b89ea33d4451f8a3b142e27a41f581fb26e63d227a8ca8515024ea464b916a9c6b10849d5827107023edc00f87690b4a15047a883571c693d4688f8a2c9c6b2a149d48c7f1c69160690f8a568a831e4c3cb92630e4e3d4205cc57d0c9e1be43af867d017206bc2c042718842007c64e9337224209c40258a35150a2a048b588f918fe15049d4ca7f26564e965108d3113e5447e51c932b223d) (q (ReplayFast.packedGroup 6 0x2ab498b8399257a04b41c2876f0b0a1b54208912d25560eac2e485e50766295c46390c5017e23ba463c639064e02f4071852715d638aa36ac76110e6071c17b8aad262e0e6495e812d070a1dbc2c292b101123ed497d85af21ce499c7e080bf0a3e128c1d980430df6130494b85c70b9217944778a61143609c44e983eb06c22e4c3f9810c8733196c3b0887305ee4ad41cc83fb118d0e66990903f070a196c17b8011225a131c36a90e7218a016c8d086e307322e1236ad321002204b426385c70a0640fc1c2865b05ee4344595832b0daa46843a68233163543469908011025a131c2e38503225a40fc17b832700b602f4868874d073208cc04d532187fa03d45c25317838e1d84647887291df23bc6334fb585ee022497d8327165636047da52fb825a02f46d78fdea5931c7413690daa57b2fd495ad1c50106020496b5143932607b414d8b2aa23f13047df4fb5825a0bdc34692ab0b8e0e6426092b4955b1d8443981c7155a48043ce9263191e19443298fb500224b227dac609266535363748ef4970f1c0c6a64aad8ec221cc0e382f7155a447c7da8b870ca64b2409692bd1e2e1c140f48f0507a644c48a1912ca593194c32888d0a57b0bdc91b812d1b5e48d419180bc970f0bdc94c8b87003607845858067229a0f540928ff1173609a42088089099a43d25c3d299170e47e294cc06503d22c2a8fccfbf00d6049491a4fb5838e2ab43b088731f7a47e40348b870ca21dbc2d78e5308aa147c0f38fb51b5a48dc02051f985ee3efc7e0832b03d24e5c91a4b878e062e1a8d7d36b14fd2e1e33d84dd170d447e3b0887305ee0e047de876f19ca19442d78e5303ce07a433b804900c200bc9189235246e3efc6d690858a3e12a2729cfc11bc71c0c6c34aad8ec221cc0e382f70c9e4e549228c990df23d0c33e81e103d2378c94c8fbf00d62ab42088d810102034c7ef4de389822e1e22784e919c2234248ac3852051071e5328a7f210a1d8443981c70e12245454292010f3a2bec56bd26321ed2456384870b1ca62a0437c92450cfa3d0c36f86e125ae0a3c0958de31a460c1471f8d81030647e23d5c8c3002a3ba47bd8fb915ad071e0e388f911d6295c8428a0b0ec221cc48a87ab150924564d8897512661d8443989150f0a2f641f583ed14422acc17e8c0d157a0f9c26c87d10de2104c54048ad9e2e09ca0e3ca0b223e295c84288ad115220e443d83c9126625d44d88a8513e60dac4ec80cb1e323bec5c38c0b062a172c2e6864f05ca071c1128a810fa64c5c5d548ada23e295c842876110e631fc293893312ea26c454280a314420e0c3b7858512ea24cc1e4821f0a2e20e443d86610ec227648d785af19ca0db478c8efb1816123432886530b920b9435c88d1115a2b843d485e51ba14ace95092d681470b841ac80a317d54a8630484030f2d31ae17e8c6aa52b324c70b529388064a4a8dcd29525264c647cdd1b9060a04b47cd52938256479c9495295880243e4201801527094a4e0438609266649f6264922ea3731cc413692950cb645a626486e6a1db100497d50859416299488f8a8522d2295c53e8527011602243b0887314fe24cc4ba89b10c762fac51082fd2372172489691c521da179484251c5898e1c6c5fa8b05010945a6505876110e6447c8b48da10c2605fc0c181850bca47128fbc3051b023c5c72480bca38b2a145328a5714fa29fc293863b21da479c499897513622fac51082fd069e0d541c1821aa2d3282c5328a57223e2a1453e876110e629fc293863b126625d44d883c917d6288417e916915022fd48dc85c915c22344137925f07622b5409592bca3733034475887b1e3227628b4c2fd0e1630fc45988e504a22cf4353878513e60f7c1d8812b1b6d2fae17083eb06b22faa88fc76110e61eae900879d24c61eac87bc60925ad43b61e48a811abe1f9461f50858b922a042df870b09622bfa74dc4c725664c8271fc087025617042e384df1b323c142f183af02aa3f7c6f184cd003609ca6f1c4c904de02023d5c79d24021e5c87c840300220054468428b8516280400f87ab0be21e8c6f18b8b145a012c88f47ab803e17c451c8a371bc64e0a145c7ab0516007c2f985f10f4638fc6f1c7a30b5a148c3b88fb71e3d0a2e3d58de314b62a1c00f85f3152629a429385f50be231f44dc893b12fa17947e78fd10b92172c2e686e90dd61bd43e78a8f0f461c74960892d23d6020c9b480a11e9e0a2a6f1c7ab003e17cc2f885f50bca378c5378a67003a3f446d586e90dd623e43d18a6b18fe1c748f5936913de34c450e4de3803e17cc74d85e51bc61d5c31d8643151a26d449b8fcf1fa20f946d585cb0b9a23dc5bc88311cfe22fa6f1ce9b003e17cc2f885f50bca1e8c5c5922b24fa149c3c38de311f23dec28b8fd1240a1ba45ac8a189d37007c2fa85f1278217cc53085e526ce3f443d1871d0dd247ac5ac93548f57007c2f985f10bea17945078a051cee3a6c31d8643267e1eac5084e9b803e17cc50a85f50be239dc1518a07141e17945028527132a245c96488f91396162c28b87e10ad62e549504de385d2378a654c1e7252521ce4398a829933193c74d4c778dc2248433e428b94722894145919a90e729fc51a8ca910e618ec31c801f0bca31dc6d08d3b141629f464c838105ea026c7de90290435326631d8a7d0c86) (ReplayFast.packedGroup 6 0x4cac48d82d9179e337c2ea812500fe0ecc7c883050ed2037c30f815880ff071c07084210bea17c43d1804b2656246c2c082d9179e337c09285d50bca31b45f58f9d21b247ac12682490dd20d5c0df8b770eae1d642e284b100fd2fae0e380e108421e8c025932b0bea17c448d858105b22f3c66f8125204e1ba4665407f80fe249c4d2896914362fac502407f8eae3f8c17089cb141e281c50880eb0b1601fa7f1ca1d144a286451392050e161b1445a8882999717943d18c6d12360b643b4876b0c360d5c3a882c51b1a0ec412482df037e2dda636ca6114de28ac50a8c6d13c52dde5bb8a1b07d6444c3e04b7796ee332c503909913a9332e29383eb19963f8c4ee502785b21e8c3a98e998c361da22c0c6f90c9e3d0a210c0e1038e1e8c21085810116146c20892ab1d32242c2e985d522a64dc45754e998a361e8c48585d522a62f9c16d8504921718cc0b985c08b03071c210858101c23a64856939b1216174c2ea9153198a4dc2485c7a315c2242c81381e103d2471a95ccae104d2097c8e3d2530105242e7df83d50a42242a856c7a315d53a660e387a300964cac48d82d9179e337c2ea81250b81337e16c8be700d647ac0f28d8d0491246e00e93c1210e3dec462819f1ced16063d18c990df2449495c8bf908b6148448d4421838e1e8c04480870ed210848e387370baa188c5f38748884332648fe921f224a2fe487a40e1838e1e8c7e48b8b0ed23a642c085f10bea185c9cd83fb215a108466f80e088430bf467290ad0ca204b42108ce08b03071c3d18fc90b024e94045851b20fe142c48d85d30baa454c5f38753052a1a0c585842d08b54e960e385810f463f249d283fb27354e9695590aca7374f1463e93958d5a4a726dac64f04ce36d4372538f85fa0e0c6358bb7069d10862668f1708414e168929383a67e19ec270806aa5b34b6450e4acb85c22b2a9b8c1e9244d4dae8a9868ca4630f2450a50ada1ce0bf46728651246242b29b4c08d08314cfe33f829d0cf54b8e17083591b81487e8fe812b2556479c04051fd810e022493e51c7825617022c0c12b05fa0ff478b91532501108603383dc838f071c2c086030f3a10828d7d3c5253a1acc98c50d1a6ae296a070c305025a004405e80e11f212b4e49f8981137a2b4a78ec93712f226d45694e2f808200f42c14de386b6326a56bc40f238d1b5616c820b0499160636a801f0bca378c2c08a8514fe369447c8c7f274a28d22c0cde30b02071c5a283850b4a2b5a654cb7926152b5e0258ca915ae29fa6f1c581038e1b5400f86050c020e0458d85770edd160636a858099271d741aa46d5a35e071c2d28c930ede38bc90f82f71f6e1d7c6f190d108ee11cc36a8cfd1356197c2f28605002606c481383b3267e3c72813c2f7188e04947c846d585ee1d7c7488041025a1b543029027002202f41918f909bc70bdc2d2864f1a66194467e91fd0c02181409680111f223efc1908de2a43f38bc8d781c70b4a1dbc6498386a1cf194c5f1504391021a0a7c8d2e3075d38be0e391af0b4a1dbc17e8ce50702414c8218f9121a226ac23b84730082497c0dd83a921ce36642bc85bf1d92133426d8e2e9f230bf42d286510ca631cc7c8921ea0870bf40e385a51d222fd490f91fd1f233e4482152b58ea61d2415f82dca35f46bc649ca85038e324c2d28b4517a64ad29b3c6eb14214d0607d8ee89abb31cc07e8d5ca67f4c5c4728b3d242d4c5e3bb92fb95024b263758a7ca57b0b641264e9186063a42649ca7f15ae2a140e38c93257a16945a292b4a42f485c8f48786a227274c50283c9161d33f62bd857d19fa11dc88952bd838e324c025932b256b295c4998975136228844ec8a0b07d60b848ea524f85820b1c1d44c9385fa0e0c6728e4b0ca2194c5c9812d01f225ac05e83fd192644b4300924ea52f0fac19b5267946a295c4ec8a0b076a302a58dcb1b176e2e1288fc2730759444e6448f298b8e3ca42e050e7982e436e0db8354a1a312ac2168db8a087180430280132225392e17e83fb1c9540fe1ac835f13c930c61ac8c309f6b07943414f91825a03e41fd80bd075603860a980e096ef27fc5138a25139a357c5bb8c9a9e1b10a46ff4cfd8af615f42178ca19912171a649c30501f20fec1fe88c306a12f5614f83dc972700f401f835095d70e1c3b54ad7a73e29f2556c0eb13b101fe03f8d5e838f071c532439990f61f842a182ed05d63e420e3c1c7155a3d420e3c1c7088e0e6452b44478f3a31a21ccca7f038e0e642238527155a43943b08873126625d44d88a7d150a2a0451083eb0e161bac3c28e4d11ee0bb41758b79116a1dd43bb83e725361b142e485cb07661f4c2588ce120861ebc20f88d0888f29fc0e38aad07320e1453e876110e60bdc3528a4719ca324c5ea81d903c623448fc84470862147c254823701363c3458d48ef85da1eba1ccc76110e6071c46383991f361e7456b87dc918f0bdc32e826f2592436c38d801302560ebc6508fbe8733071c3b0887305ee4c5c95e86d51b421d8443981c705ee2ab498b839926d24af4463903f0daa04b42088011225a3c5c1d5850300b60b743a648c78daa0bdc6c081851d1a438c1d98cf1017e33842e488ef14ad1b560968cfd223e171a1ccc1c70ec221cc17b92b1257a04b41cc8da104da171c2608ff087331d8443981c705ee))) (q (ReplayFast.packedGroup 6 0x1a7490f8709043217142588e1d1fbe2a143c188f716f24c5c8808a0b15fe2a0257ac68d26ae2bd48ea801119020a2a57ac68d003200549dd872324921e8c57a53bb8c26425c49e51f7830606148fb48ad915a0ec29d3c72d04da1b9c14584c900814e9600891d4a4930afc15d86988c37186c310876899030b0416286988c2f185c640468d8a1a144434b4665803e199434687a30ed216b42d1876b0caa193432c86570eba4e945f1848520d6321c01f88cd11761a7c3848c0911ee1e141ef83eb24914e963d1808901160214390851b255641fc2088341068631aa346c665003e1a343d187210a36143c3a887490532454c31981730b854e8e506822794ce288c11389daa57329bc50a8a2b044e278a90cc4831fa5331690c8c708617228c339830b0fc11a36332801f27461a3400d8bfd00262fa60958f288d1b199400f93a317c6475434692b9198a48bc2178be8998b1e8c16b93a517b92fa600f866527462f8c95c85c9198a323c3d18697127a1a74384812b03e61d7c16f82fd0ed61da41ab86270202061c1ef8be9274e2c8c4ff53a78792027a9d2c6230ed14e8e38b936b1c7f099c37e86e0998b425c7e94b5587662d52332c01f0cca196432a9371025a2b845f185c71e0a022c25c93a297c704b46628ae08ccb007c5f1866517fa38fc044807f042a104271fc01f0cca0c0c5f18e3f26ad40465c385c103c2178c0aa91329d3736642e04d9780ce365a57bca211dee282a332c01f0cca1c8428786970b8e11fc978466597c6007c9ab818107fa04ac74d83df191e38fc89b85c70b820b7c18284b10b920204217869720221a745b1870914ae3f7c54290e30f0a2bdc53e88f70a4e19927efcbc90cf608d439c876a9d373a6c00f8fdf26ad4e8e2f1827302ae2caa9c8c50b0a0e3192996c263075d33169968cc4a71f12741244e3f991e38fa7efc12b1fbd4d5e49e8bb715fa1a627efc01f191e17042e38d9909be13242f191d502aa0c147c88fdea1331b1493f878497c7007c9558be323462be48f6909897c74aac00f937126ae1c8434b847f17c602129b8c65726b719644685357a556007c84c830317fa004c0958f1707560ec40d9935702ae17029abc3dd01364ce60808197030d4266955801f2132475495c921f085e48bc2e38723024a1a642f182bb09da13943a652b98b7e1704095893d085e010284cd2ab21321c5c5f8895f024a2d7290fcf05003e1a7434b87231b1a09cc0958c8f1b320eb255bc47f156d475601f80410d39471e00a80131c5d468e32b86591c5d444e0458089247616fa883ca0d05c2288a84cd2ab243e00ac00a80130082424684891a2979f11d4808493d8d3a363434b450f8a16141c34b407f8d32143c34e401f80fe071c3cf8ecf038e01fc2f9801f0f3e3b6c2018401179e498c49e4d17a48e4f0a5e7c1c700fe17cc00f8edb0f3e345c84c9263179d426603f81c70be6007c76d840307fe10043cf879300964cac9cd850b204f171c09683a1096e1d7a5e7c40308020f7c73b90ed0f5600745e788c49fc73a647f14ff1a6b6292a7f1cee9271d3a661c18e4a99bf141c253407f838e2c640e38f4b00fd16067ce85810821332e1498b2a98db190c3634beb897a13ba5f4ca6114de28ac50a89e3179f0f2456d4b779f222cac181808296e719443298082896f1944329808485170c145f4407f838e1d8403f84b7051503862f885f5235d01fe03f80e11a552d5617b8b9b075204940968993188d242e3c387e50eed10861f58dc281c3071c3d18fc9009603842f285f10bea108416c890b070a1dc4126861b05921d42485c1c70f463f2407085e50be217d421082d9009601fc4858f9d15eb3a643a8490b85b217d42f887a30ed2186c3a887531b1a242c1248303132f0a740f74421803a4f149e08c7d210e3dec1f592190a4e304c592878681c3071c3d1804b1f92038404382d908420e14126824f21b208140f192ab01061a368a992528843038416c8087038e1e8c0258fc900fe10847ce90d923d6139c124829d22a61a34383442181c20b64043808b038e1e8c0258fc900fe1da43b58357132e04940b98af517e22f542108d8d005a092414e915288431d4431192b907520b3416f81f30b7e12c42108a5b14ba4d5c5aa44218842441c8728b7314d24d7c57b4b738a4e213c4218f6a95eb0b640e387a3009647ac3a987090e3a242c31182df0b7e12c48838af715ea29745aaca5915fe281257bca6b140e2bfc5334af58842149c1f58b54932f265c2e0915300b62bd24cbc2d90f4647ac3a982c51216188c57b83ac9217021c04582c51b1a0ec41d48249024a2302070c1c70f4631a40e387a300963f2407084111236146c48585d522a60b6c2828293053a2f541248997075103860e387a3011204ac070817716e61cdc58b8b770c661d243a8829922a52dde311928096e7071c5b986fd26712dce0e387a30ed22dcc16d933896e7071c09587a30ea6188c2e04b5596aa24ec4be89b9141e47544ee4b5596e64e8c9c84421a77a2892070c12b0f463f249558101030e1da4313928080ff071c3d180e1084217c42fa807f273642b45aa8f9d057a0b0c5e7874b0e0a3fc25aacb77024a4e5c5f3920d00d614845aa8bce96ef0bdc5cd83b11f7e0ae45e74581857a1d4206fc01b1bfd01fe0e384210bea17c407087a30096) (q (ReplayFast.packedGroup 6 0x349c2ab84850d3e0aec4e1845d1272138c3a645578cae4e9c4bf9181085216cc2ab540591aa500e5bc9164a7ff315487853f18e6a4eae106869927561a7a653c6070c12329c32693f108a24fb28c5d18b14694ce6303860918c12ade32b8ab700294c8e20093230105349e69393fd1cce4ce430386091962443438f893d207225fc5eb8083025a403a9fec64d08a2439c9fe875ea673246c8b68e672671349e693891b255e1c7c3cd840320721fe49ff94018b7e2b849fd53ffa07240d48f68ccb810a04b42e384ff0a0e1a7c10c82db0e9a0a7c66547f98cae1fe2957c91b0666418c1ff82fd0e664abc3d553fd860a47529fdc50f0cb248f2693c7910c0e18242f9871f1a4e40e43c7861713854fe6292874ca7ef2a543758a8aa32f44048cb53f58d5e1ac44f553f39452284c81f922d1d5d185e81a85d70b72097c16b85250c2e0eb29f8c5f30c12181c3c8864d267e19fc9f6893d266207ac9ee8b07041a42f26e4ce77079237229f7ca831e8b1ac44f94791a0921e42639d0d50aa91e463c88f450c062c448288483090231cc93e8655219210349ab527da02e133479480671e0531ce3c8860320a21204241859f23da49f45f18c72a4fb1e4456c87290caa3a447cd830525e2257c9ee927ca7db181c30493bca673195c3fc922e9e8b3d143c893ed0f3a1c7c99c8d02a7874c943cb5339a7861e4c3ca860908120b1c99c9356a7db1e443ce92630e3e4a84693cd2720714fae17b913307a60a3c1d753e98f3605f479485c727cf10bc4bf53498e664d229d5c65709094ce634f865721f94cce38f8afaa0b70064182812d2666040c570854f01793df6201812b26713d163c893e51e8a19543948ad91c2e33944af84c920b636ca7a2c79127ca44841c183811e8a193470b8f7d23a93d1689087912756399c9f38f450c0e182488693e900ce175c80793d322ce1d9c82053e988ba2f5c9ee87351d093d169ed916d0cae3d143af53e79cce1e449f2833319ca195c5eb916d0bae181c3048ce101061eaa9d5c38107061e449f393e90ece4f0c82093ab0c1246ba9d5c79120824f0c93a879700d201949d553e98f2215542ad909f0bae35cc18080b127d2181c304801122ef10148bb53e9a7162bea9f3c38106661e441ff82fd27ce1d9c9e192a120821eaa9f3c555213e48fc9555041880a41029f2c2ff15e54f8e787923b27224b123c8c79d0f214f861b589c8a7bf49d40f2824f05321a0a71ec6070c1238f29eec6070c120052971c3c925c54f6e214916ca7b3172443c52f18c0e1cbc26392ed0b8e196c97853d78022005401d53d58c9e400299ed33d20154f4e8c08558a7a329945108a3513b22124473c3b911ce210a9cdc5ab16894ace68e88eb10724f445054f3f9e7e282a803ce6725661b8a498c9311866020a3c8c79124c6412438c87dd0c1217cc8039311a7960b6496b50078f221f74304904924c6401c900939aa00f1e443ee85f32092401c69552b39cce19d43734791a4c61e4287bc385258d1e4682493d527a61e447e48f0b27b51e469ea93d325661e427a6c337174e42223c8d3d527a64f5c7a684470f2243dc3cb479188121e440be85c726223ca27a6d3d527ae41249ec876b070e3d349edc7970c124e6a7a6c4090f223d329ecd0491a554f5e57d87950c1210229ead3d320921c9c9e382bd27954f4e2e8937d0be622042df53d187920c329e7ceb907594f0e3038bbe9efb11446ff472d8e5a3df29dec4851279116e5848dff03d601a422d53bb841e0e0c6c78d4a9a2728046898a2ea74f143c217893ca62f171c2df814b26853b6e00f80e1262e182420190c91db647b488fc12b0806182404388ad05ee170474d8f05223d4c5e070801f0f3a480493190af8e3e40e2653c01b0026121439a8ca69f2b1cd4041847512fd246e2008ff48ff31ccc23f869681c3007c33287f90cae196432a80e1025606146b840e181c2246c00f87f90caa196432b875d0cca3e54300937100220fec8574f958c2636845fb850d0a061444096912d0d3e22b4782820f05ba3e5430bc05b0e99038648d801f0ff2193432b86650bde17c47f1861701c212143918fdf842e1a7a48dc91b003e1fe432a86590cae1d743329371025a474c04587231b423e4493493170d3e2edc7ef53178af215d405e83230edd49a66cb8d9924d12d5632b88d09237007c332861b0f4617c42c0891b00220a2c15c8bdc9237007c33287f90c361e8c2c0876b0bde17c432686590cae179464390b9119a020c45d83eb12361bac485838516a949fe63f8c30a3ef49fc36651d3882222b27efc2c10515185e00f86650ff2186c30b85f10c9a195432c86570eba16b43b78fdf0d22010481c812d19c23e4470e84cd095e3edc6cb4fdf895a129c01d83d919c135c60438081060a22b2658cbfd00252bd665887828ff3199400f868d0ff2006c1818bfd002617d409581851b02479c57a4c578dd2387a57acc8f1b32365c62b47f9803e199434685e5191e2bd438b8d011c7e118469181251fbe17d430291f723aa132423a8e8b0dbe474c2e48d990dd2360417e87f914de391450a856b1ae21df23fcc7f9243f1f045104fdfa6ae4e9c81c4af5803e323c3328af5010e17d409591f723aa3f7c2178e8b1e0a36641398f5c9fbf007c3328af5010e04ac0c290b1191e17d434685e50d2e) (ReplayFast.packedGroup 6 0x9221a3c347138617442df83670f42463428d888127850d9e1a389c316b604ac2e885bf0f424634290851b099a0d9c91d518d8f422d6c2e881730c6545d60f48f3b8e0a1a0a4e1c79113862a0a6e4ca29160f21244f049c3960e02e41a38dc926c2270c2a7858522ea40d479d88eb174a1d949ed835705ea477488b4d27a266349c195517593862c1c2e48347017237249b085850a9a012c8e788eb174a1d941ab8ddd25de4f7c5724dc993862c1c2eb9035068e02e46e48e2f95ca29fa6e4d30121ce400c717865108a24cfa664c3ff1b912c1e66480b9068e2c1c3c88a9f138640d42ec8f3b11d62e943b2835727b60bd402590731f422f9c0f4868323b20cb2839c2db03c6093a79dc5d7206a17642e491650ef24a640f486530ca20ecc652937e9993270c58380b90f222a7c2e491cf11d62e943b292ef0d520dbc5014b079386175c81a87911992154c58382f71f7e4834899832b07fe349e0f1838a960f270c6648791153e175c81a85c9068e02e469383ff153a2c1c3b2930108a223546148b791e76400e0968be32716171c27f874d051a0a5c5954d2781720d1c9558dc9153a2c1c3b2930108a223545bc8c291e7533263c88a9f1386175c81a85d90b920d1c05c8cc907fe349c801930126621a0a801ca9f27b623545bc8ae5151e21e45434d2781721e441a38b0726024cfc3418651118207941478b2b0ca622ba583ca9d160e1d92664c0b90f220d1c9558dc91a4e0bdc7df83a904be0a3c1468263009633246034dc986660bf48318f170e4e1c9409587aa9a4f2a743b288d516f22c1c99f90e70ca23cea583c8d516f230bc9898a4d0d4a2a224e1c347017216fc2e0807b13862c1c2c180b702f63ba46449073247a418c9818af11ccd2c1e6e48791160e349a554caa90ee6105a7c3c6a9140537261a385c10b7e04946938e67225e47c45f38c2895cb1a8c7c349c7802637224e1c3470b7e022c44080872606232639384010f35185e16b93f886cf10043cb43478be6181c1a385d70a4a40d42ec8791017218241b3924d149e2a4439382d70e9a2f9c464436781721e442f98607068e175c29290350bb217243018a9f138e1c9c16b836727961d343c78be705260b34a028fa104164f6a1b3c5f30c0e1c9c2008616868f0d9c2f986090c0e180c05c8791068e493451e8ae51386435422884590226149480186e917ce048c4678af1280d0d1e05c879106ce180c2f98a9f22ea270c8ec90d508a211643048607068e17cc303852520061ba45f386790246020c8c6814905f20cba8c6d3050eca0d5c6ee820505b2091a801c7270e9a0b5c035812316e6400c0415175817236da8b8c6a3263136de6db8a871f0f1aa45244db78d461abc525436781721e441b38ae50c121e443038367249a17cc30190e7138638742288ce101052b965278a9111931a94545436781722b9470e90d519c20d9c22890e71f0d0d9e05c88c905ee1d7c1b38bd70cea1c9c271874d05b234aa464c1250172180c304860711920ffc17e8db71a55232605c87910c0617cc54f86090c0e2a743b288d516f245c4464852500d611749ee82d70e9a1ba461786a3157a2832617cc2f151d23262268d97178222ec35788c89f0f3e1c46451718e4e465287cc6a318f9420e303812502a617147c893dd0999349e3c889c29a0f0b6c127829d0e992f06181801304d243e41d44b07a3b216cc2ac4ae58c061e442f989c2938f18243038347868e31f21b3c6090c0e4f74009865e868f1aa49e240b9868e180c1b390c9138e44d45838ae52652153405c4b07868e0d9c5e0865524f21e8430190c9138e44d4394916d160e176481a85d717e214943708ce9851a1d32583d32521912b968648655158a17040be9356938f1ca432a860312364bb4572903886cf0d1c30183670c9a1c7c6ab8af9281e4d5a1b3c3470c061c7ca0783470c06271c38f8d57160e175c81a85c906ce1e446759039176e14946748405057a195c8d1874d24fa0a7414f857d194a46cc2c2917499d7180c04584832692420c9f14ce99aae2edc2ec86030d4212047948ceb0ebd2c1e4e383470e3e355c30185bf1cce4c924e3c3470e3e180c48d92af15ca40e4241858319d2322407e926b002e332a2abc1291e510d9e301917116b6463405b817b09061204583804124fa43e46ab4347868e0d9c2e885f316b62b1461190c902fa12145db8c9e86cf0d1c39486551a4e0d9c864913524f2248a1b3c3470e52195469387910c12255c2ab93ec868f349c1b389c70c9a1d7c38f879b281e1a641a39410938f0d9c69389c70ba216fc73393251a0d501e8548a28a7b7412c3b249c786ce271c9ed916d0e3e25fa4e3c71f2816175c2e48791153e0d9c693879b281e271c8ba9407282210149f19038a8231e6c9a494110cae4d5a8bad17528062d466ee8b50a8231e6c2049349058e121434f49c786ce503c693940d138d503e04493e8a81b1e6ca068405041e40e4283869e938f0d9c3cd8d270f22171c0be90ef138d5036204934927e1502e1b387910b7e399c4e14e599cb217024dfd409137e0202a04c6570cb20202a03c0d7138d329e61f8a3a86cf329c38f87910be62a7c30486071a4e40e49f894070b9240d42eb82d70a4a50149e5874d0f1e0a4c166821722ea4fd43b289f506ce288aa03c6090c0e1c7c81c87910be6)))) (q (q (ReplayFast.packedGroup 6 0x2e422b8727080a4a5410b869f059a124c149874c8177181c3048147002202e405a845321aa048c03582d7016e02ec08982110f22115c70e87270c064f4c4c1849f1b961d4437482930f1e0b346518617041a09745098a3d14520f84855425da7b6367c46a40b5828e02d412e82fb1866035c81a902f27f109763c88603028e02d44c186070c12004400c801704ba17242ec903526462f9c34181e5150636be9938e0084bb02e43938019002e08442ae80d523022f9c266868300d2147c82f81ea816b181c304814700221c9c30180b9016a0bec61980d7206a16e42ad80bd205e0b5c6d79295042e09749f940b58c0e18240a38011016a40d416b801700324c8c2e487270c0602e43c889831b924a5418084050c2e419410b93f323420e34166855b11c64e3a05ac607028e182400882110169185e202920884bb12643a640b58f22180c0a389830c0e1824008855d016202d46d391772529084600c812d19c20c1420083ab1b2e13320a3c6090c0e02e43c8861708ae11240a38d191186004c98c80410d464fcc63e41478172185c229844908ae051c30486070c061e44393808326523ae42e4903505ae097410892109d73181c30480b908a61124041932923b20be4301879121aa262c75c89251e6e0cac0ec838a8c2f051c30486070172495c30b93dd1186004c02093d727e612a428f806b22ea45c29fcc1e90d0545c6303860918fa1e448b88d18a7e71c7c34f4617828e495c05c861716e62f9c5e84617828e180c4c587911306185c2e493091b920bd4202834f06ae50143b28a82a62f50149ed530988024c5a30bc1470aba180c4c587911306185c8c08da719ce3ae421980829b4f29f454193db11aa2de45408da71469185e17b861724372a0c8cbca7d17831a8c53f41478c12181c05c8791028e115c5e08d1926321a8c8578c7c978302e40a3844908ae1e44301872701062f042e490350b720b5c12e8211232e484290acfa11c772a2c71d89faa423260c6e4d403108623549ed8a3d1b9229b28cbc40124350846202821105992f060a390d5022602e422480830e4e115c3c886031316260c5e08bfb1d72465c841ca3d27ee501a75cc40504220bfc1aa4bc1a1aa35cc39380b90c12181c5e0812517aa0f7416b83079b9615620a3c6090c0e4b5c30380b9028e2dcc8008bd10cfe2e1c99f85850dd22f9c81a855d1ae63ae42e284cd003607ac30390350aba35cc2e284cd003602fc3c8830704ea484468e908327f1484639384052279420e54e8d85077228d2183c2d91ae602fc3c8860308022f1484183ad07120b7c160921127f1051e05c81470b6e1e443019035242a2a0c18382d70e4e3e849848405041644f44c588e304ba0a4ca05824901061d343ae849b08694c264c19196860f0d1c1835215828e40d416b85b70b721c9c05c840104be48fc98483ad0eba10d402d874d0932427a904d40b2429129639382d9049a2524252878f1a49465e9ed88d511a62b1c1138b79161b1a8c6174949848e238c16647bda20e465a183d1571226084c04141478e4e181c05c879112921ef42ae8065017e3ae40a385c5099a006c219842f03de2c34183900b142628f49fb89e106da2b4289ec2d92411402e80586a314f92c362e284b10aba02fc2aa85850e4e1e442008f91161a2f1416f825105720b0489e8389048e504c9fb93f2a8274f6c46a8bb3116a465c54086eb0d95504614f829d1949255e303860900221cc405c865515b2255c05a8559092a1a5a113c22714194ce630486070cba004c398895692bf1954394933917f6257a817c05b205d503e04484c71e1d44268848a9d1425502e20290a29c0b347454e8a0b1c0a28d29fcca13245a442475753eda31e44dc20453e38c9a4cfa9efc507085e3ca29e7c067097a02040974fb183c23ec296ec40125b9416e05c859d002e416a9e1c40302563c5a9c5c5bb025648bc00988d0a4234f6c46e8baf11aa2ecc54e8247049a06fc0218a210622281c4e580eb02192c3614592108887110c5868f7ea6533efc5e0531785ee48fa984c5b9206a486c99152118aba35cc9e74bfb868e2fea8d1c42f1b59455e23a8434844f288c90882269b3f2de49ff43079d0a0c1a3dec06708a6252230bc75f068f195c32c80828173185c1a387190172367a30bc3470e324e2c30b864f0df249146fd86e10cfa1d3415c89208c2f1e448d1834701721c649c58a3d1516185c0449313265217242ec90350bae284c8ab8bf10a4a23ac3a6883905b625344fd46178f22468c1a380b90e324e2c51e93090b92176481a85d717e2185c26393170dc6284c128883d07be1ef230bc61724994c261a380b926124e2e8d183470f223e6c97692932499468e05c834723461c646cf53319c7e4a92994c0892626176481a85d717e20994292874d051a0a5c14a8acf194a020298bc2650116131c98b80850dc636cc06b829192420a42989cc230b7e1704260811f17e245fa984cc2322da4c0a982c6af150d4bc6327933ea5db1cbc2638b0525e117862f08bed0cf546ce3ac839281731e441a386070be61c6405c91b31a322a4452786ad0d4a27ec54582d90c9e1be46fd874ca55f2b9435486ab0c9e1be45c489eaa3bb28e48548a24a36717cc8d1c0b9231b29fc3548a4699d333a4371500b941e4c2451c49c3a0164c2473b436783c6) (q (ReplayFast.packedGroup 6 0x2fc48d642118e8a0ae437041df8f222a0c30480b9016a00a4224819501760f5c0ef878f08ae180c3c887190422185c4af80830cba3a4c2de4211817202d4014845725462fc403591910caa465a0efd2a30e8a0b5c960806b0106065430b40bb817200a422b86090c0e1e4405a871921363e6c8dc903921f100a630486070f2202d438c80bb0052176481a93391c4216dc5f892bb25aa1b8c68c88c327ae248414682491cdd00a605d87910c12181c32f81df01761e4405c80b50e32383401482c7057a1d443a586f9071215542528499193e0842014c02919320c1a0efc0bb0f22182430381df0cbf270c68c41df817602e405a92a30f22077c5f8806b232219543278307a0162a0a0efc609016a02e495181df0f1e0c1a2dec38913060f5c82d88d516f22ecc70280bf02b216f4373919d05821ba44a493fe8c2f048c73d4307816a02ec30486070f221c6464c855d23020354264808304d62fec8fa8211a01638ea0efc74505ae4b04496806b0106051e06a855c8177182430380b51f364b5a05ac0bb016a02e40a385d9206a175c0ef84570892154c108830705ea339c81793750c2e1c7c8c487250cbe405c87990da8c2f02e49a2879b0e9a44dc28c8c5c860f02d405d8147206a175c05c81df0aa608443c884570b92271a108c79105ee3efc6648d2683bf051c81a85d90176077c5f393f883bf077c05c80bb028e175c81a85d9016a0c1c67382110e3e1c9c3928c5d080e1e5c39f861722ea122a30bc4a70952153c02481e32295084617a85d70bb202e49a2879b080e3174108929501ae40ec7be8341262908462ec93430a32175c81a8f0f025e4dfc9ef821103ba12a42a7914b00910c1e3c881df028e172473941df817202ec0a385d7206a172405a879105ee3efc66493c325ba372430b89831252077c392830692534c049fc430793060bdc7df92dd0b92077c28c8307226640bc14a874c860f260c2e4854f095e012416d874d0dd22ac4131d3db1505077e99487ab002a493498c88cb154a2dec43c4147817602d405c85bf0b82051c22b88810112022c0ef91d904c6463c65184092232249417a8ce703620cba131d1d90b8202e42df8881214a00bc283808b2312115c9f68c65177240ec8c782f50682253a0efc791017202d42df81471102115c0ef4147817602e405a85c10b7e1e4461992570aaa2c9c2c2802f028e1c7c393872504c64c9418393830ca619449e792c4860f369c17a8ce706aa10cc0db865e84c704ac96b4147816a051c992879a828f02ec05c8b2724ae30cc05a85c10b7e0bdc0958147270612dc64586530ca22dcc24593d7210a4b120a3c0b50f22051c0efd4012435051e2e0812b0f221e6c2009039263243e492640bb817202ec229844908ae02d43c8814703be1c7c8c487270e4a16fc2e390170b9217648b3921522e244dc9bf8f37214e081c1aa41df828e02e405d845308ae1e4405a81df0b92176479b93450f3644dc82f41df8176051c8ec80b90892115c3c880b50b7e17044408089011614648528983005e077c97e918f07be2a0c131905b11aa237ca028b790f8a30bc18380651e5a048c3a68085059e0b74103835106ae2aa4801430788ae44ea131c4571efa15646ee8e0111aa237ca028b790f8a4ffc37487731252372a0efc0b5017616fc44081472236463a0a3c0bb016a051c8c487270e4a16fc2e38be30256367a0a3c0b90176112422b8791016a418c0a385c9206a337c30b89830f360f7c200826303be3ae45094263a0c602e463c90390cb2332a0a3c0b520c602e405d84570f2216fc2e08ae111024fec85289831ae6051c1ef8a8303bf4f6c46a88d316f22b1c58693a2828f47c48978263060602e41d4829f052e0c1a05dc1df028e02d405c80bb0bb240d42eb908317ce30a499f86830ca20a549bf91710e4a14643a651718aae3172841c0bb0bae17642e481df028e02d405c87911e6e420c3cd871f0e4a31748b891758b3a35f28b8c9831506456ea02905ba0b61d92841c1df0176172479b85d70bb2051c3c880b50172101c82fcc5d214a260ca028a830eca38047be905ba5de144c801c6a314193df6107903a9e6f1e44739c0b5138f185c90848afa7be171a289c6a31832276a0efc0b50a261e4405c93011cb239cc3418bd1206a175c0f281df0ca2400c4574513828e02d43c880bb0bb240d466486171306372428987251efa271a289c791017202d405d90351992372430b814719be144a6e4c0b920b63722289c983071240d42ec89c70a323cdc289909e9e6f012425484792429144e28c82db1a0e1d3424e8bd5053a0a4c28982470b7648ec972803e9d7329b44f0915b145137265f1812d0422171a6cfc01527163ca266fc4030f35271e00a89c68423146466f41478f2202d40458727017617242ec9035028e4d1410880191e52044c30b89831b3e2f9c34181bf03ca25ec95991ce9b3f4c5c84146178172167467e4211828e02ec2eb85d9010e022c05a8f0f099a10cc9c187910e4e02ec04380b5028e3c3c2ec812f27be4d142e480fd167648420a3c0b5119102ee72c80b58f2202e40a386070c12004405a87271c3a02ec6cf82112612185a6cfc45321aa33849e9812300d60b5ca088dca81771e4405c81470c0e182400880b50176084400b80192646185e2e484570c064842108d03505ae) (ReplayFast.packedGroup 6 0x2e401485610da624c44648872926315843698029153602e44118a570e4e4d1448d8a7e925339d49ed491b8a4e28d451082e9154a0d8c1f088d51eea3b1431c931d1501241e82a89dc920743bc2e04823817223223c8c88127051cb658581e500d51b4e0148561153602e47fa891b0e6a101416390bd032a369a303c843160d180e326893c8173182430380b925ad16f673b8b4f253902e605c85bd0c064f1a343c0350fe1197e32a872c8c0700a400f86550c12181c9ab45bd8c06299401486030b7a02e47cd88730f7e197c01485e50c0602e47cd8a9b0b7a21cc36987bf14fe149c46a88d30f22014c77380e30d561a1c4f9884f05be502a3dfc02914ad1b4e35d87bf14ca28d453f8823007211bc236865f11aa234c5a38ac7171a26c436948238f221d941b18a208f7f294c5178a1b0772469c1b18aa505d2211446a88d311be2de44188ac700a61f1473f8391072637640d18e5d10451b4e8048a208b7b00a43018a9b150602e468084610caa32bc39886030bca16f43c8876506c61a6410b8aa08b7b195465787311f3600a451789ed07720de46c286e90dc20b0448940bb86c6376205cc60700521c9c05c801f278e1e7416382bd0ed21a7c9e5849917b902e63018a650176180c01480b910e62a6c2f28a570b7a197e3e389d88c2f1f1c4ee45bd91aa234c3c8805314fe3b9c4d88a8108da2d1c5c6803916f2149c321884f015a16e651a92f918aa0bbc1f385cb248509764698a7f1502190c12e428b8d4628da12eca0b25c228d205cca830c0602e453241df8d46299a05cc0b90176077c12e919684c7296c3518a5884bb197c304860716e62e1c94c932923f1077e0148603153618243038a5703be38047c18357153a38f481641df805217943018a9b0176295c29388d511a62d1c0298b8d1d4e3b1c4d88b790a4e29fc5408a0b08da2af4762837d0de21bbc17382e5159902e60148603017602e48c6887281732a0c05d86030c2e09740ef82f7080200a430180bb0c0e17946db80b91f060d5c7de826305160ea41d88b7301063efc2dc8dfb0e06113c5f5426395360b045d193da84bb00a405d825c83bf180c05d802915361794131887303be185c5238a8114fe149c2358643259a3242131ca830c0602ec30386170b7a00a430180bb04ba2a6c39386d31c023e0c1318a9c8da700a42f28603017602e646980530171185e53486a91485098e17e820b1d55097652f81df9aa2296a05dc60301761c9c3268699042e00a43038609127a118454d85e514ae1e4413140bb8052180c54d85e5017609745fe8f9505f6197c36986171516299c293930b03be23ac1bc87be8c2f2a6c3698a830e4e185c7a2479191a6014c7538a648c2f3e9c2308c950f2229ac5188a1d06c6185a3c8cea71952220a369ca5f145e0ee413a835706c6419450d465f8e4e1004096828b17360ae47df851f0e9a016c2708ce084bb181c30193f104ba4fd48b946178772445213aca5f14ba445452c425d9516081670589f48177181c30185e5005209745fe8f950b7a02ec1028217080a0c04859420584ea2a6c3938d1d0c2e29f46f391e30c7a149c102884f16a228a230bd0f1147902ee5fe872705b208347d386170492091c1c4849b080a44f405d874c8c2f1c9c47181ef059a0a743c7874a8b7b0064014812d060a49a47c8425d8c06181c9f8825c8b7732a446a44a5946e1abc516427594be099652c86b113d909769f78a7c840b0f8481f8c910eb6118442589070d3d077e39a89f5146e08347d3869908c218e464882e91446101483c40f788c21a7a05dc29304e902e653f8a57148e481453240b594ae319c5324029817200a42f987a1251d00a60ef9035016a1c642ec8bf104ca4aec01480b9254602ec12e808122fe0bec06b80bd03021e6a05dc1df206a02d438c85d917e2099495d85c9017600a43c880b9040a09740408a83094a167407b857c894b1e6c2038983060f4c9c9ed425d816a02e405d81df0e3240d42ec8bf125ae14642638ce8840b40d438c85d917e209943c892ed26624a4c13390390eba230c9eb86e30f3616ec73683af05b6230412441df816a00a438c931301762b1496b40bb80521e4405c80b525461c640438f9b268a02ec2ec903517e20c1c95d92d505ae4b043ae85bb0e9a020c10281df01ae4dea102c59d0af615f4249925483bf2a0c081898327b602f446a80bf1766381205dc029016a1c647cd808701724a8c61185c121de02ec981855903be048c6ce8082817702d47cd80870052170487780b9040a02ec2ce8558840b1e4454140bb817202ec3c880290b8202d46118719268a06547cd8457010e43bc08992a30ab2260c9ed81df11a6048c5638083044e4b0437486a323b90656043808b219219549ab40bb816a3e6c04393030053182430392d7016a065401480b90f2202d495187191b3a02ec22b84490106035c5a489570ab2127c0ef81230b8a1b4c830921483bf2fc403582d71b9502ee6ce8f9b0c0602e42ae8c33126246047ca91a2805302d401480bb032b40d42db92d4805302e4014844908ae1e443048607016a3464008801312064c6205dc0b50e3202e4951879103be129470680bb07ae00a422484570c12180c4c181950712185c4af808325821ba412e8d2505b20814250824c84bb097471d44a597e201ac16b874a860f))) (q (ReplayFast.packedGroup 6 0xcc42dd905a8517406c6ab891b0b720224283828a8b7302242418ceb09724062183c0b90176097418381b584ba02e40da872520c506d612e81b5248a02ec0da825d0b721c946ab45b98172409c87384c30b7106d612e80bb036a1cbc2638b81107a2c14092812d074602145f88ace836b02ec2f08b3b04ba02240da89ab01f917860da825d017611dc71741b5805202ec05c8ec904ba02240ca84830e662adc0da85b9832a02e4014808515c23c1413992371b322caa183d01b2236355a145d2951e1d097605d8195017221cc12e828b080e330a145c25d0516193c05c8195017621cc9498cc3226a06040be8b3b0afa170486385850b920c1a21ed2f313b10a2e05d80b9032a21cc12e9293087a29fc14580bb01720654439825d198606042be858527b605f42e085c91ce910f612e80b9032a02ec439929300524324394865515420f7c89a8bbb240e455421e45b58412244a21ec43d1585097605c8195017621cc54d8d570f2e16e439c825d01f62cec2be85b50bc211cc24a8f29214e1a0c094936d06a916d605d80b9032a21cc12e80fb167615f42dc80290b6a11cc794812900823d4c7d0425d817602e40ca88731536355c3cb873f0e72097401488c9157240645b1857b231205ec93e85b527b6170421984a911aa17240248b7922ca2e248e74ab9805202e405d819510e62a6c3cb8d570b7209744648739232e2ae42398f29025201049ed8d3311aa34745d99266957317848cb45b9817602e40ca88730b722a6e0c0817d115e2cea4e3ca2112620cda439c011238d097605d8195017200a45f191c70256447c00d8f28817700a412e89c7017621cc39486551536131c55c4a9b84ba271c05c8029017621cc86483df0e52195451e8a6d032a2a8451482e9263a181a05dc9c704ba02e405d883d1237131c3978029281e2b142e38f0502462fc480240bb8172065412e80bb1e16330a05dc25d0052271c54d8a6514ae02ec53f8719123502ee12e89c70176193c0ca87290df231da05dc0b9032a097405d8aa11986101c8ca40bba32e00a44e3825d153602e486487290caa0f7c34c81f3146a4f6c4698ac701762882561ca9d0eca234c5638af6836706cc10c4ab9a66a1b9c59a8698954343243948655080e31824e3c25d0172271c26392790b8e1d7409691c4938f271c201819525ad271e05c8cc304b9240e35589ee8ff31aac4f647bf8c7a1e6e1ae8ab88a5b07cc85e40ed8fa61f3c3d78aa101da14b230bc117072d097612e8a828b731c7c3cd425d84ba299225bc7c713a909764e387f90f7e12dc0148a9b032a09742dc861714fe1a8c3e386ab011202e44ed89c90052240c0f38f05204246da2dcca9b0eca0d5c2dc861705ea3ef4561834d1d6a0d3a561c407214200445c946178eca1f1c8a845b98c2e1a8c3e389da84bb1efc29389c701721fe425b80291536235446d88d304ba2de4455805305ea29fc98589410b72022456185c912061aac4f945b9968e2e345bc8527032a02e45408a351d8a190c4d892d705e2101c2dc879b08da1c247bb868e95872de497c490392064d2a3fcca650f7e271c25b80291536065405c871f0f360f7c20390390ff22c1c2e48a81146a2b0c4f983b906f21d946c288df0dd21bac3e28a7d082e193485b82cf1a7e1a5a583c71f160e2aa46468dae960f065438f80b90f36101c81c87f922724c2c475887b174a3d8c3b280bf06ae2c1c7008b0d206e4fd41bc89f4961b19644a74b078ff244e43cd84071efa415ca06901695871e6c2038f7d281a2b0a4e3c4b7066600a40ca80b920c60ffc17e871f0e4a1eac88f812b160e0ec474d83d5035a06cc0dd8b0b17460dfc7d044b78052271c25b8a8114ca2a6c586895696a3079c3414b0d961a28824abca2f234e255a25bc4b714c92c1e0958403075512de51080291536271c3df919706c63e0c46a8b79168e149c05c802915022c1c5a88b730b922b84889923d096e0784584867f170e10dc765913296e70bdc05c8029016a31c43bc8775017e10dc1d986e9065e19ec0f081e9246e12da5a8c195017200a496b911f0256006c32981e120222c224e3c1950172271c9a4871f0f364fa420449c794ca02e438f879b00522a6c5a889c7217a2dcc0f98a9d1f06234c56383df1416438451049c78e3e02e43cd83df138e289c42089de938f1c7c510819501721e6c2019039154a23545bc80b914fa21e435885c913e62b844e3923c96e719346474b5181721c7c3cd83df0052297450d90ed154a23544698b79158e2d4452c88790d621abc2e489ed14822b8491e820920752d4638f80290c9a42f40f98ef7191e2812147c28f04e52c9e1b089e0961b29fc51a864305d20d8c7ba4b0794fe2884505864315730b847ba4aa9841e42f24a0c039006a25044b64aa18fb61ea4076876c938f1964104807e9047293c21f8a8a8da7295c55c8a7c832b00a40ca801f0e6a02e457d419595061b4c05c88230e6229946ab8195277e465a4e1cb791062257a411c8230da6022c05c8a6511921c9c9a293db01721c9c9a28a21104602e439386d314ca355c1ef8a3511aa2de441882e912bf0ee471c4957924e26945178a5d14360ee455282e906c6235446988451b0a20c456386ef0de20e4c76a8336929300a42da9360926328d41f08a20919300a42c2920722b215f4239927c8da7) (q (ReplayFast.packedGroup 6 0x13544f9869d03e61c241f5835f13b203ac9b9878489ab31a439c8b88884707cc3268a650666006c214847508fe2a8c33d8dfb13e608645f3835f054649245ee879d150a0fac2118aad0675108e54283eb02660d7c5238a65136225d4499884318fe2d1c42d88f918822e746a28a711566495c3e88a571bee149c13e422583ea1da43d18be114421dbc4ec8a6501d6340c54283eb168a27cc1ab84230cae25fc5f6869908c210a423a81f3148e156c02292df0b1e02fc3ac8f8e83eb1da43d18be114421dbc4ec8a6501d6340c54283eb168a27cc4d8897512660d5c38487390e821c5c3c28a8111f223dc47e8c7f0a2e2de43e281f515be0cec620875905da07cc26a8a7d0846089443c8c3f083e050c76144d58c9a19ec34e8461085234fc2b7845721c5108e3b487a317c228843b789d914ca03ac6818a8507d62d144f989b112ea24cc1ab8a7d0d221c2438b82250f0a2a0447c88f70dd618f463f8b7924b242640fa8adf253630fc0a184d508460bb456646918ed21e8c3b78b4513e62f845108d031f6e0d5c5f68bb50cb2234406b85590ab613a422e869117192fb64ec8a6501d62a141f589b112ea24cc8718a57186e216c47588f918822e746a28a711db628d497c83b90b961fc2348c49308a62ed432a86590d220104374870701ae4c6c9e84bb596921d7c17c88d0844b1c2438b8785150223e4375863d114631fc339822506751a4653e875d0caa19643488a8100821d3437580d726ea4f440f69132971b29f46808db9095a12ac54084530e7e1bac34b869f27a21d7432c82191f7e493a5c0c3c91d5d2dbe78b8e4907552cee5c685e51622038c59d91cf0b92346c05f8b0516de2e0259dcb3b11d52e362cf8b8d017e15642e4882281b7167c06d85590ab613a422e80190852375407e8ba3830615ea06dc59f174617948288b110162427c06d842900ce11725d1cba3106a2cf490f8a849747167c3b78357017e282c1e4830f05c228825c6cda511f220e45c0cd1d1e7d2dce42b8b3d10b631fc6d28e0f252d2ae655c9012967731fc5824b07999e461c3c24b05941628841f58c3095ef0fac50f4ac586064cb2561c59f1dda2c4255cc08903062fb48284aa18ab6427c05880191622470c2bf4a9b8d5e2a624d5c01f14f5259e2988f1b1769255e523859513b10f1e3d483c70f9d192e325884e92930f2475b493f885e21ae28784cc8fe3105c20c82d124e11eee0c1860e88e31eec43585271c5615ac3f8800708e124a623a844b0951184e3ae843483bf077c534460f8c1e00a430949258a4e298a48ec5a91509246e22b896e9197233433d808b057e232c3a448cd8cf614143a988cb893e37ea464c76f070629ec0708e43070a28545158a6113c628fc1da8adb14de285451582e113c629840708a3f076a302c41a8ac71896038c5d88a8490e729ec07080d7191e47b432b88cc907b24442a348239b4a1f948e74805803e28ca304c36d07d630d4303cc7f1d0517ce51e8ad11425057e0b0815f066d17866a987648b7b23e45d28f82817329849bb8a8c80eb208c52f4029805201d400f80b90be64cca25cc6fd12ce1d2a03ac0b90be601d425c92fe896f07a433e43ff9dd2230c2de41359712265203ac4b924c601d205dc15d026a393a03ac0750bc202e42f9924d097202ec54d8d78817701d42f0924d09724a8451e80bb14520ba40148a5f14da149c54a860915223b1430340758972498c25c85e1017217cc03a8d79153621ca03ac3ff0972178425b8a6b0e5e28ec05d8a2705d200a452e8589137a260449f80b90be64d1c1f08aa5108a23544698b7910622b1c0298b831cfe1e4c2e580750e3e2a3a3d5c9cf1596280239ac1e5161512de1ff84b90bc202e42f98609096e02ec00a801304b912de014873514a628c450e82e907c21eac46a84b68f5702e42f989c28e6b02e42f9879700521eac1ef8f350e6a285c2c480b90be617042e489288e6b16242938363154a235446988df168e2de402987c516c23b1c94f873516f202e42f98f290b82107c2e48cf71d8a4942304c4b90c111eae6a9895687ff12e42f080b90be64a841ff87ab1af21e4c4398afd0a16328459d47ab8f5612e42f092a124c61cba3d5c5e1097218249509263005231f400e93c10f56005400880130c86149c2c48363111221540188aa51eea23545bc873519ee11b463d80eb11891cd61f387331b0a1dd41e585cb0fa51cce37786f10fa50ffe1ff87968e5f0054008801311951ca60c7841a8c1302e42f98cdc8bc302e42f984b90e4e1e4a2ddc3b91b0916e639a879289731e8405c447d8c9a431a0ffcf7113b901d629385891eea191432380ed00ea07fa05dc6091a3d02e605c80bb00524ccc00f4307885e121212ec0111e523c3c00893cf099906d65328a211502276453e82e9109218f4793419594a628bc50d8271123a4a32097c8050add02ee54180bb017209740da901b1aae0c1c0978195167648e4668428b8e0a1d320cac0b9203602240ca802908ee141c23e85011e1e16fc2e3901722723c145fc812317ce1d3434182dd047a08cc1a8412f836a02e405d825d2036355c183891b0b7200a404481951d920a2c59d857b203242541a18585097213fc4a484a9009204bc2e085c91e0a40842f1870702aa1d3411f833122b504be02490ef124a04bc796874d047e) (ReplayFast.packedGroup 6 0x2bca18bc06303ea27cc53e82251a36035c7b68b70811f018c58a81f50b3e0c5c0478ca5144229f454289d914ca0fac18d875d05be0bdc17c8c3527a228d47ab91d510861dcc375842f10620e44540825116050c6e652875f15e62d520f6cd6b1869023e58a859f0b56018c2e481f5011e006c32b8f570852157418f875e811f172404786550cb207b4034845d0aba035c5fb92c51ee5023e6f7808f03560a5414e8d3f1ead0c5e58a85ab0b3e07d418b8767063a0c9c18d829b129e2c34047801b1bdd0c7658a81f5062e1d9c4a9806326e2172458a83170ece07d44a984e3063a1d7a271c32d218a0be42ae8f570852475218bcb150b56018c0fa876b06460c5c5da84e3127219d400d8bdb88523d5a271c4e300d24dd471a4bb598a22c52271d2b509c638d45eb924905b92c5603181b5138f00a453846d39a0219546ce8b49008106d603181f5036a1584499897513622a144f989d91442295c53e836107d61b4c76d8a3505d20ee44ab85cb138e214442d88f9072631046d28b9d02d21fc24e3ca21146a0ba44ec836114fa31fc4e380e3162a2dc63598a4692af28841748361110a3f3c8e888eb09fa31fc7c58d7725951b4e0318a708a87295c36989570a85221697c877510f21ba454086550e2e00ac34c81b30dc106d603181b50dcf3b6c53841b583ea018c06e89f3144228d40da897b0e2e2fb206eca650a4e295a031c7a3171631a406e801b0cae3d5c21780630e2e1a6410c8c810dcd19964bb856e80c71e8c5c58c6901ba006c32b86650ed216b40fa806322d519963d1871f0d3208641638bfb0c361e62273ce45005231da031c1f50f461da42d68c69171635943d187690b522e2c63480dd0036195c7ab80631db62c640fa85ad0efe102c23f842f003204043b5835709ce1c24391801518ce044c648866489cf1dfc6508f5708c21a640f982191896317492488eb07721d2c190c6e90eed018e58c87a317161dfc0fa87690b522dc463480dd0036195c7ab846100321dac1ab85ad00c60c84384869903e6086492484e70e961ba47969227192235945da877680c707d43d18b19171631a43b485ad0b52037400d865718ee1dfc5b8841f00321dac1ab8d6500c61c2434c81f304324924273874b0e0e3cb414f9227188e328416f8f2718c1018e2c28c7714aa29cc522806311ee2212031c43f11422d1c7d6827d219e17344b889ad13e22ab4031867296e303743d1865719f61daa26ac6b313e10c861908a230c7a289a190ce330eae0fac3c288f918fe4d3461a863d13b50c6629393a081bb1e8c3b485ad18d22c6420480dd063219645ed431983ea1e8c5c58c6916321da42d6840901ba135438f876b064a0c6419089931a0207b40349375053a4d443a9861b0c4616fc64f8b71077228ca64fc3af075205f47ce455187be0ea465044d58d2e1a7c32c8219011e0aec14e874a88131214833808b0aa103763d187690b5216b463481f501ba3b6c26a40dd8f462e2c06e871f15f61e5434f85ff058e102206ec7a318d203743b485ad03ea2dc4648c3b908452dc60fa87a30ed216b4634842303ea2c643d18c690ed216b42d48d01171635948b5876b06ae2dc40898f570c72324464f869f0432022c15d8bdd0c363ca463b4c9f8e121c843918c9f14ba4d9452c4c9f8a4e249400e85f51e51324665082e90eb61f8442588f918c207cc34f8709160d2dc66b28ca1193e07cc34f870922d6199633288f7160d19965bc88311a92325206ecd010f461dac1ab87690b522e2c58c81f5002e0be432c81010d2e1a74384871f0e4236340f98b710bea199420580dd065e0ecc881886b18ce044c6488ca19c8648ac8c34c919922327c5158fd9142d327e630884316f220c49878c95994e28da648cda91b86318463f88f9160d319e2fa85c30c4e061a630cdd922920cea06ed39701ba05340c34b7183ea1e8c3b48c690b5a1352556ca730dd629da48ac97714c509c650d8271067513565398e1313e1125629092b48847343c51b41f58c9a108c00d81e11c3e12546f687390ed207d42d685a9161107d624a8ded0846193400d81e11c3e1ce40fa8cb516e22c2224ac4950f46135224ac64d0846078433f82f9122a2ff400d8769092a2c2465a9067090a1546390907e89ab108c0f08e1f1f7a0e041ab864d16160be48a6879d0ece1ce426a8cbd01b2346a26ad14d09aa03642ac44d58c9a24544f98bed1441108e3268aad003231843d18c6708462f8426a8ded1ebe360a26acc610f462ab439c855088472ab426a848118c2193455684d5085219ec39c90bd0f46108c5104bb5989623aa26ac64d1bda13545da4c77924a2952633cc610f462ab43269299196e1144035925714e13186556864d171631a43b58bb5085233ec5e44c5d939e28b451889e921d64b7a625cc7f0a2e30bc4e78a2d146243ac6a04c2fa45637625fdd24917b92ed63268f551bd92e3604582dc959b37b43908602955b19345a491d4874f0f541d346918bf6168c2be45518c9a19ec3918721171210a400a869d04322f8455688f501f606145c241f59bda1c84326869d1b1a1c7c3848d0114ca2a140fa869114422e2c10a87390cf64624556843705ea0e042c28a65172603d49908b85237623e443d855114ae31c42e490f514e115462a89140955b366c22585ae8d2337b438f8a850c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39da56bc25d11a62cf456b8f49008231f256bc0150026004477488c311b30f7c1f283eb11b22272020c25d11a62cf40098015002201044618acd8d3e1c243c24935851a092246cc8d91f720d52470c01d249a233c5a08b70918b004c00a93a484bb007492688cf16e100ee3c28df51f2d007600980150022010401d801d278a2e4c96b409b9746421a00ec8c500260054008804101364c645668c7d04ba24d400e88e12729026e56b8f7b0022004c00a825d126a007446288e1253a1ab463e80eb17460104680872f210e2b5c7bd809b0dd6336c73b48e19746421c12e8ad71ef6005400980111112215401892d70f4616a43b883851cee2346170860891770b6c71a425d80260054008825d0f46234212ec8bb1a42004c00a801111c22b5c7bd8041118600a400f80e1210e1a7c680889d267a31a438482e91cee09741da85e5118a4cdc3c548bb802a004c0088b8511761acc94e4b85802600540088041159a2e1256bcad725ae2ce63d18b3895af004c00a801117462b5c1c1804100762e1456691af21224dc45c9c5ad1e412b5e00a801300222e4c17e8ad6975b0fac1ac82e112912e8e0148d20970b007c69048cf8b0a004c00a8011008200ec4678c7d170a49343548ba2970b16145d648cf8b0a004c00a8011170a233c5d6c7690f464b5a5c2c0111186004c7748015008216145c28c170d392e8e9e284ad0a464b5a5c2c013002a0044020803b24963c844684b71802a004c0088765154a0de41b783ff11b12d56384869e96370e1401f4b158ab613a468d4b0d8b422eb2579c2f5205126de5fd92490e46342a4c5c579030624f24abc68d127a060c2bf4953807e0e040da494f85ea0be460190971745248e17a8bb921164eea442cef11b9d0cf61a0833d10622ecc1ef8c2b076a0b8c0df8391061e094405f91410cb206f2439caa70902083c326807f15523ff48ea82ff1a8e36ec9a046e79e3e02246e9862d0c6a05440c9468188a2157402d86808d2726b401489c48a8716a476944e380c6026c4e38a8489ab00a44eb43479b520c5e0148aac844b01942ef409b807e0e141c0877f036a026c2d5808f00c607d453e8a21044a221467988e50bca26da04dc03f070a0e043bf81b5011e018c0fa809b14e20bdc6478af30cae0d1c18b88f716f21de41d984d5190e21e445d44d5a28632921a3cc8f0cae0bdc57988d909c6035c8a19240862f323c17b8af307d6195c3c387850bca1c248b6834701ae450c9208c32813700fc1c28381011e018c0fa8a7d25f228d44ec88eb12ae31fc33a403f83ea026c047912109aa018c3b7803f0d2502d610a8698807f17942c28a8525f228d447588e5077221ec63f8b3d109a29c42a18a65016a02fc66787090cea0bd488b932f06560a6c81083170b86253c5868017007d150e43d83e514ae26c44ba85a50a861d543ac8ccf173a0e4415893928d2744840478063150a487426ac06301361b9a1b0cd010e2e0c7e26586de81371dbc2c29121011e018c0fa8b990b3e012c04d90730d26288453e8a8513b229941f580eb06c20c7c4dd87c10dd623e45408717186d0c7e53289d9144217945389035063e135475992f88d27026c5cc804b0ede167c3b5806305ea4eec10790570caa195c126802f0e821a7c87e88af14e1026e031809b14e119d651089d9109228d204dc76f2242023c03181f50cea026c38487170d26195c3af82f705ea32845428785280623da349c95326b6254c349409b92a6026c1a386938636475204dc59f0036195c4bf8699085211fc92b809b0c1e1d7c17b91468137254c2cf808704320bd404d854f262919d60fa89530ede167c5cc867527ce0d1c2878922868f1964a048347010a40e233ac1f509621dbc89080630e121c5c34986751732399c258895305ee4c542a788728ceb19d4542487385ee138c4398af3191e0fac31c8657190e426437588ba8d271c245cc8e670962167c17a93151316334c3498c8e931719d48b5403f8d321a5c10a842f007d19d68dd88f7116a2a045808a7c8137477c87a8b84811f023c1c081f5013619d44a9898b2812339a4c5c08f070207d404d867512a62f842cf82f501fe2c6c1a88721042a00fc23f897e8ceb023c1c0809b1732012c89082f50b92018c83c93bb20ae1b540c0906b081e44b4538409b80c6023c1c08a711db6448417a8be10b9207d499783170cea026c2bb86051afe0d4233ac0630b92023c1c082f514e23b6c99785c081370bd41c08da11a76026c5c2821526f200644c54317a0ae17042e285770a121eea047c06303ea023c1c28447168a0c5c2cf85a514e228840258edb1faa28d433a8b1526161b4e68084810da52c564728b3d1b462a1233aca711db617242f285c1265e44a417d9096862f023c223806303ea0c5a271c2f70ebe42e46198e6719c10c5e5a285850b92288454289d914ca0c5c27185e50f82325c0f644e3944227645328a8514e20fac53e85c909aa210c63f883111f21e14384831f27a228d437487730dd60ba41c88a8104a238da18fc2f7063d13565428a71109230d451a82df063f2b8487b925315e6234218bc0eb06c20fac4458517109623e4424833b0f0a1f0451a81f314e21c242f28ae10d321a7c32b86590081023e0fa8b15011e340c01487611a121354539408f8b922c540478316863b195c5ed431b85f2) (q (ReplayFast.packedGroup 6 0x19ea684c9f90dd627d21e3c00f078a0f1c18a447d890211f267dc01b0ca64eb267bc44f00d5232e4658ce9852a0b7217dc2f905f60202069c0d301012ffe5ff92b499bf124c86e4a9b8bfa2a6a5bbc5110c1d2a6e2ff801083732ddc7c881b9060b0c1404047e389ce127659c8a848323155444085c2816f14340c1801081632f6c1078a9b1c8233a450a8ceb06ae0e0c54c89e303220d543f1906b01f229bc2c880b1147e0ed466f40b1841e2a6c720819106aa2f6c6748ceb06ae0e0c4f187e320d603d4840869f08c22a6407c8a6f0b2202dc058865901c622b478b82d91ff607bc124849d092e156c2738c7a8fc739041aa869d0d322ed40bd818319ed04be09787e299bf337c54c4cf7915e29ea19ec3570679064654d8e4119d233ac1c18a9913c60d5c50a8bdb041e064481e8cf7176a004485d82d907f629bc51f8591150a148c3a686e91c6133de0be81851e5229ea0c8ca9b1c8233a46758383032133ae1078d4b20ae06046c7908120d6196434f80f919d6419c0258d0703de092a675c20f0d3e40f400882d90daa091c24d89970e9933a654d8e41041e2f6c1bf8bb920f200fc6c78a9920d603e40588a6f13c60cac1d9859106f6337e6d48d849537083c32b869d08ea29445468a9b041e195c34c869d08ea3f241c1874100963002669c01b0cb237ba668cfc90f462a12665c5ab27a9037e03f869d1bde443406f4cc98e361c740084cc382ee05d41aa425d811209724bbc97719b6287a309c2f7075d128e124804b093a128c3094ca985d23c9c6ec4ca79fae1e123c5c8eb11ca31fc59e878b257132963b3857c99471e4c3ca8d29192f06140084c1587923052648c3fb1f49321e044808b081d31f61d783a902fa1042633cedb14a93176306801098a3176400f40d581aa0202625c2e11bc52b866118ae10101311e13792e4986f1c4c1f98784926b115c82241d783ae24d48c94c3388ea2fde22484a696f7195c240857b0bee2d262bf898b0af51d168bc8a6d13c2163c52744cb8e8a27842c28237216a293c2658eea929f176c8364745846e161485a84cb22f1199633e867b03d2116403545dd81b217742ac44cb8c9a322c5a484ca846f451433285850afe15ec0c1823720d61d1221ec43d150508de00c8665228a16542c2857b0afe060c0588747176a1d146dc869f009208ec11b90c48e8f19343a2c68d1279132e4a784ca8ccb451423d8595a126278452f8595149d132e17c90970afd0d860c28d148107193481440818102020a042c0530cc9020e0428083002105460a88a8483232a345fd8a9882a31c5c0a8819106c21bec290874c86c32a640a8819117b628ac1b187170caa32bc1b086e90df21bf454684cb0bb61d1c53088eb174a3e0c3578a6f17762942265c1910caa32bc1b086fd17e21c5c34b84cb0e8a0042265c4cb16f52e9e4738c2e96f729ec3bec11f0b890d8638b874d0c52188428d8011262619541b04745a36a29ea0c8c74505b61c5c32a81911a4629ea0c8c2db0e2e1954033819117ee1b7a26dc1f31709064616c80111b2229ea0a8cbdb14561c5c32a8a9918660b3c16d82d906c6136c03581910022104457c851b14de1d243748885147e054431a88d511be2de43e2877d0c6614343e58abd047208cc7e08a148efb06240a78173083a2e6c918463590aa278a0a8c1510e8e2dec31a41918e2e19540c886988e8f17243ba46358eca3e0c2c28a610bb618da26dc6fb0a421d220c8cbdb18660b6416d8209047208cc54c82cf14560d8c0f986350e2e2e9c51f8aa511aa234c5bc8ac709b61ba437d8bf10e8e06446238a15186e1df453785c9001618ca623c19107aa3d8495b8d810c6530de5158a151e36242226dc7170caa136a31ac7170caa18d426dc6df0e92136c5fb46358b0a2fc43a381910c6a18dc00585db1aa52e9e6e78ba7185d30ce38b8a990e961d4437c8523182f2a345fdc6af14a12fde2658d0091c7238c12444cb9ffe132a5f6cb3517092f6e1078b84976b1c8c39080108c6318cc31885230b612e8e005858291c327fc5008d1d11c21f625c2c6551de52dc60148a6296cf18f431d89df276e277257ed3b314712b7e57a8a9895af28c41748a1c91c32cf45638da30ace37ca46ccb671be5231600c909e918713a40ab85de913b2aa4439820f154e2bf40c083510902429a44cd03525ed0ade3c182b70f0d223600885fd1c4922265158fcb19423f1c58348558b221d92275c40700210ffe275855484bb022c20840318aaa15642758cf8802300749268011253a1ac498c803118fa193446240e78de20f3c3bb409b8b961bbc3ba403180224a7400e86ab24990056073833a8027169c79040118136005400980111dd2230c46c80308083223426c87cf0b9e0a1c60a4031802a004c008803110aa222400e924d04ba2e94397877f00820ffc208472f86de3a0a1ffc21f07fd010600e924d11c2010463e871304ba234c59e8b9d0f0e237c3e28ac711aa20c4467801500260044444885500622dc47bd83630e5e227417483b907f210641c987b515be02ea397c01d249a09745d2801500260044444885500622dc47bd83631d0639dc4698b3d0f0e179456b872f25ae4ac49b5889895bf014c5638adf01d61d6417682eb19de15ba5b8c25d174a00540098011111221540188ee911860d4c1ab837f1d06) (ReplayFast.packedGroup 6 0x6409841018032040200bc017026103f600b80fc81ff005c07f4beb93ee1ad45254be38d5627c25eac1890c5d2e0606d89fe96af04748f34b49870e2e622b6d1b1235215b460980eb13a12236706840711191e560f081bc8e631e7c3cb87950e622a6a595cc55146926fe70b8e930101265e384852c92d725ac4a580808247048c04049679f7a034c19549099bba47346c241db83b6466244cc4c908a22262419c5270b1220cc7c148e1860a104a466c5270b1226ba462c5cb0792237c3e288d517662e9495487db013a201c020818e912f162429388971f050c161818304911300443958c7890471d741a881b700c11f8e75488f88c0f181c77b473f86be0b8439f478b8aca242a39fc1cb0aaf3a0c1e48d8889c306149ab430b837e3bf211dd0350aaa156486a845319f106460c88a7e844f2ce405c41919ca22a120a3c05d01721c2c49d89b912fa29fc2d485430f4602fc7e48771144a0e145d68fe880bb2c6c02e40e18eba331c6bf405d817201742d5804b0b52167c014819119a6089c070876704762a14025824905b2334c16d8273206a00a409484e10dd2051c6cb830b0eba31f468e85571cce49d42ae85e5017e369441188f90ee620e41878a0a8aaf195c2df8e8b21fa15465da869e828f40d40a344e18096092416d903509c2051e03581470d3237bc34e8bb5085e3a2a0a3cd7f17ae051a270c04b04920b6c81a82d90aa213848158d73201d15466cb82cf00520c2c3ae865718fa15442ab87090d3e419c3a4455782522224653914919b62802185c6991bde1d0c2268bea847708f44cb81ef00d238d2113c3830615064602e80b903e6083c2d48a0b0b5204a451085a9005206444218c7f16f20f242ab877707d64b24919419185c224247b589668253491c4e6836d13fd0386126824b19a60b6c0f740db87d6285202ec0b900ba036c39187210fc5036e02e870901721dbc1c18b4501c21c845da812901b6064434e88c51bdd064601481910bca05fc11d82270b9231ca2abca151b522af211dc8e5167a1e0c54242278eea1de49118da9195644020c8c2090322155c2e39119213d064609589be825301743b4876f0e7e04a411d8695095904a605c805d0ed21cfc6198b490e822ed45a2869d02521d7c2ab8081213e125c82e4129817201743b480290ede1cfc6198bb507061c245a285e5030a05fc63985c9025247b46b8412999421e2c8e740e180ba02e45a2854326fa17446b991890b89017605c876f07060d5c5a288e1044e2d5c00887e301c21a6434b81f3041208e423a8081025201742e885f503210176040802900ba124c3a686e91e5a2f546bd8b2b231632844758c7f11990176040805d0ab52d5e23c869f0476238e28c84ac8fc735fc0088d910fc5089e47080b90ede0e0c1ab8b450052022c1068fa721761a643ae8d7f16ae368416c8be30816089c166849711c52d5e2a1937d0ba235cc86948e18172036c470808b2755036e3b78383168a00a406d85ef0ba23a7a470c0b90ede0e0c1ab8b4500522d5c470875d0cae35fc3f18411044e399c22e85d719c24f4a113c5550ab6172405f8d7316de473c68e88eb18fe089c5408a0b0dd62e023f1cd7f0cb21d7431c80290ede0e0c5a281290aae17940c28d15115a34748ec85550b92208c3f1938891c30d5c34c8697041208e44708089090a231688688c491c300a400890d90d1a143c23f80811a7e4aac37489391a3a44442ad85c9017e473c5c088e5142a343c4708a0696af150c9be85d125e926fe04485571afe34444df40e196922eea05cc01f017231340708ea5217618145da40e18052038400f8d830172243c650804b1a2e0b3c5ab835716324c2c47887c51f2e282a68bc04b189a00a40708d83003e02e4487824d04920d5c0df8b1925664c2a626c02901c2007c6c180b9121e328468e8c4c96af00a4070801f1b0602e44878ca11a3a2d5c1258c4d83e62c6498588eb18fe28847668a0a96af0b6c01480e1003e360c05c890f194207bc11986590d321c243a087710b462a145ab930a921f0e0c64e93e500960c2e77e830b180102e66c1801f005203846cd804b017218261c1820f1dfa3004669830b852a07ba05ccd1d0172249c4d2896914c2294c4e98609140902e605c8a151402272c6878a07063227fa05ccca1061628fc4f180b914de3134515430b9a3a0c2c49389a512d2294c4e986098c12286a185cd1d1a2e0c2c0658da31b862e02185c951131a243c4ef89d113b6275474189490c7a1bac21f85270615368e1e480cb1816067c5c0883914d63b5c5184d9b9b0600a40708f4b1b35367e34c82390ea1366e53e930b11d62a0431e8a5714ca149c96687e0919323242d68a849b2318142abc0190112155a659cabd0792345c6594d839636007a6c0c5ad009535fe32b8659010116e63cb8bbf0b7235e620180109ad70ebc7c882729acb0f2c3bc4d5d9aba4f844e54d5d86da0ddc4f24d578c162bba6a9c01b003232742d28473070615ec2bf81831ab9350632990c09a7702fc9a54d33803e2952693c3e11951348e8be8a609a43022404387369a3f195c9d34d1987ca28ca05ec0bd0101345674694088f57285c3d58a2e9a1f395c50640f5947e0b8c50a403d81ea00f2466cc6114410b2616482bb0e95232e46688cb0cf92d262d2847b1d4a14445a44d0b8ca6))) (q (ReplayFast.packedGroup 6 0x36a49fb8c3b14d61c8c3848657127a0cf46ea885500922ab44698b3d0f064bec2f287c9110248bc5a040139bce05e40098bb51fbe0042009c33d0092372c61d8d090682374c5ac8bdf27ee4bec0098def0d6221f451b4bdf97264bea5accc6307b30ff462643419b96318c61d8a6b067a37546d193f707b221544698b3d068231345a0c15b187629ac19e8dd51a120d1c566c8d516f2459426c877311be1f144698b3d192a36ac1f285e7108a105c1688e0086830f7c2038341159a36a21ecc0d707b20d3c0c2817d1acd12a65da8bb70d3d117e5da8fed002105e66f392fb067a01246e580d70dd2148c2548b4127ee2d642d687a316720044257817921ae117a5a0c5e50a460f6461d8a6b067a37543748b410e921e8442a8da911a62cf43c383df06aa2ab410b85f5002112a6291833d0092372c23080d707b230ec5358dd50dd212a49fb8b410e921d343d082cf10aa36a446f87c517be37bc2d38e1707be351c1a78355071a085c040937505b9385e20d8aad031217443174bdf90aa237c3e285910a4e31ec41980c901d2179c6888e0107da106c20b81050ee630425a0c3d9187629ac19e8dd50e121c7c34a8da906aa0f7c5a088548953148c2d687a316722f7a1eccc3b14d60cf46ea86e907b2118423c84751b96012401784a927ee385c5ac85ad0a461e8c59c80b717bf12bc5ef862c9c2f1eec6b3cf29155912a6071859110aa31ec46980530ae2179497d85230a4e37bc55685a70ba218bc0ba8cb123423b4a1eccc3b067a3754254804914d64bec5c980130f924fdc6f783d9086e225c2e491bd155912a6631833d0dd22ed434b869f12fe085c8e080110092146425484ad0e9a0b740348d670a9a3cbc5564c3b88f6318c61d80fb1c2d30ee23d857f0b424bea19ec6e9041e04c471e833d14d603ec23d836106a90cf619e871f1b521c243748e3d02b6352c1c193f706fe374c6e583570b22215461088d311ba136459e8baf0f0a1e0c1ef83ed0bce350c70080e318750cf63748e3d1a960dfc6e983c907064fdc6e583570262083c5e390bb0cb2195c535803d10aa0d5446a83fd16f20cf464a4e3d9a960e0c107903d00222ed416c874d0e9642ec29187a50c1e411a6a5c20f207a04c46a59057030200445da82bd0daa3e9c24d874c9c7338e471dce0b0ec938e64698b3d0f0a1e0c1ef85e514e629f48b782fd02563c5c8a985c08c031814300801095cb2b949824e37950e1bac5474e338c9a34242b08e330f46018c59c8ecf1ba637bc6e58de70d6621f2719c6e90c9a38cc6e18da31c4e1e74820871f26662df43a484070a0642ba719c3330c9a38bc3b5838700c64bea717c7a325f538ae014801f12a63b6c05c8e270615389635a8d089c433b6c556487d9a12375453585270b162a2437786f1136a24dc4bc83bf05c62ab4758887d005220d441c85cd1b521f444d78e7d1dad385e5da8e8f01f1384e2408d9b8906366a325c2eb0c95383e5da874c9c170dec6e54e058d5e2a22700cdf715121bd45694df78de21bac78e416b8bd205aa535ca6b0dd6299a6f7ca5d0dd629626f3ca4d0dd629226f1c531003e2ab26eacd0906ee372a6e9d3671419372e4ef86eb13b51e6654d879882f714643a44019803205ec00b4019a38205ec00c4dc98b122a926a0c59b1a8136e6274845c9b5f363c1a64d9786ba0b841fc4a1787d61cba334c6691ed1248e2c88d84921f248c487480587062272185c30b162e28d2185c30b0b5a28d2185cd97145e285c40289cf009628d403185a3140228c478c887f107e36bc21191cd182a0c2c3d54daf900a28d40318a01142e273c6cb8a2f0b4628c478c887b11d621fc41f91cd182a1dec0df8c569b4f19544df4da3870200fa6d0c18101fd285e50b8d97145d344e6ce808096db030c2ae4a17900a28d40318a168ff7151c3fd810c942f280451a8805123e26744b08d131462168c5b68b7b147e28cc2f78bb12432038c6d08a1719420d6493f8e829b4320146cdc0f901f632c2689cf4b139e28041b6804b145a161c2938531100a247c4ce89610b9a172c5198029147e344c6cd88eb11f23a0c55e8ce11b42258c3eb87cf0bce26bc45e878310ee3e34760843f0ded368655e86e904ee4a6c0738a371476193483d89be9b37280440288391b360c2c60a4d9b940221ec41c8ec1182a10dc0df8bc91e2520164028d97967228d26c8c0f9158520de6af88f90a2e22a42b888371755360e579934b1f7a35fe32880809af72b0c2ad4b3b8b3e2d140948b19167535c606b875e9a87083c09883549a83120c2bd4d1789fa0aac3ed40c98b9a03246084d15817e02f2688cf8311aa2de42e5889709ae1dd267cc3e701361f3c4b18f8d0f0933861f78d4299a70b9c0628310998f2a6c3cb48199032080a65fc6570cb24682659c59d2001046e01e811b01791fc61bb87f096e70ccc5b9460786b2181a655c30919651a2e3458832994f0b847a6456d8ac215b2617c333185d0c7600d831c836b2c6c0da4c91a59a499a63cc2fb26f131ce00d8d40982b0db460a4211857e0842626c1271ae11e5617c8794874f0bdc1d349539636254a560ccbf06090c0617e8c9082632b0406bc2ff0261020606b808082430484040411b82360202093c127010103e607c8080825b04b404040b381660202098c3010101028605080808033) (q (ReplayFast.packedGroup 6 0x1cc66fc80de8c133a243cc412f8eb604bc42584611ac1111e398802914ee1824014844714e918263cf8b7c888f0c2c210877f0b4616a4273879f0052190c223860906ae0e0450482e325c20ed441a830f0ec7275c0658a548c131e7c3b544478c861dfc27380290c12111c3ad884b143e0c2c373c84913ad111e1858d1d05d2111c4f346098ed60c2c3bf84e700520d5c3218a1f03f6349a211c79f2402331a210c5a316e1102632b80f886c3368c30443479af21e5a121c01704074fdc10184091bdd089e29185ad0ea61dc412186e68407005c9fb80131bc5005e1a38203002e234c59e817111b622ac46a88b50026439447f83610d462a244da90e90de23d246af8ccf07de089c3e78e011dfe207427b92911755089e1138de704061a8c544801711a62cf446a8b791abe4bec29185e5079a0f9c3bc8def0b92169c3178aad02e62d6a1ecc08d0845005e00b8def0f8e372a00bce3b04061a8c53e87630b0a080c3518a890d56004c7d0877f044e379c37485231b961644535801710fa370c2108c2d11fa1f141ec8d210bf61d3416782db0836176c5ea43d9844e379c2c285231b9616445358b5905f60f64552801087b323fc10186a3136a0d8454486f1002643a43b1842105761f444158dc3185a23f43e286ab1f421dfc37482a305b20b543a684171b9e0b141d98c9f07b121f62918585127a2a9446782d920de0b2c3a64017844e379c2c285231b9616445358b5915121bc400990e9136a25e4298820311fe0d843748dd3220221f449e8aa5119e0b64105874d05960b145a0916f05fa0d5407c83a9076235cc0a48ed3002d2d662398bf696831cbc62c82bb1072041c3e9830f062a2044572c2e503a12a962fb90a4927b17ec6be487da2022a24378801321d226d447f83610842027c15d8e70844f004c246822715ca4fda430c4e917ad1bae1f793688d43167c5f08aa0844f1a8497d822715591a8624680131a55182e3058c5c8d2b176c7c046918a461d4a101ce370027080c9fb8e2f002518ae27183868b7304b405e4507825a22ba009c20327ee141c10193f700260c24556805d15d5141e2718dd28a071e742dc85031945080e1018346890b1e84694845f95361e4a101c2031b950aee1e68785013e23f409e88608407004c2108dc306c6080c422845f1bce4bec37482ba8407004c97d8dc306c61ba410188f9174a117c6f38dcb057721543e38a6b1bde0aec2fb8cf288bf004c6e18b4115490aee291847b157617ec5da80110e9a0aec34f442385aa106a101c01308420d845ce820300da01bc7004203802610846e1836308462a9410188df0f8a0262211c0131b861f042f292fb1682379c55d8a6b0b22372a101c36111fe1f4440487cf112a004c6e187c108422e743c28363154a234c46f8ac70f8a080c03982b5055601f420d818f01d617aa101c0131b862a944698ac70f8217942108b9d25f60d8c34288ff06c23804670816d07f229ac03e82eb04062aec6f342038f9e205435a820287b328ec3758a36862f04f45e14013802605e4684831708bd0d8637986ef15110cf628685070b7d0c5e0bc8317067a004c6d18dd306c20c2c7138b3908450d861b086950026123419e8a6b02f20f6432b8ce487b3121463286970d3e38cc10b830b07b200421b0c179067a29ac34a83610d2e38cc1858aad1db6102659c92fa86c3368c0bc833d062e004c246847f0a1a141c20487a31c4e0c2c55685c723da04b20bcc317067a29ac34a8013091a1ba45e38acd0eba195c69f848502f2368c1c18cea867b0cf41b0848101ae18ac6d88e1306a918ae07d869127ee0d8424080d7067a03ec1aa820f1279117e35a93f6867b0d84241845f002205f40c2833c88bf0d8424080d70d2a1ba40438217080a0af43508e130e96117c1a88ca50f49117e2418e1308be1d2c315857c8d430d842028da9042e0f7c24080d7002617942bc835106ae4bec58c93f716b21e1a1b0c6e90d2a21f4350836125f51a8663280f90696195c350436186c2160c2bf85f7221e0af4008487d8d2a4bec5b4858310fa2e4e2fb85fb00212da634a92fb18ca03ec07c86571d0a00447c484c315590d066328e8f01f20d02566c20f0d3d24f6712801290fb085c6498e848d2b24f443e8a6b0902035c34a493d976a21f453580fb15991a5638f8da9127a4fdc5da887d14d603ec38480130d2a0d441aa835707be1e145acc8f9174a1d945a0c5991b952b365b18aac927b2ed443e8a6b01f61a4634892fa90fb4bec43e8da31ba6158400987a316723f24211487d8e3e36a45da870900264fdc2c686af1c71108e6f78d09091a372c359887d1c42108a1a0c69f042e2e8a0bcd3f71c161c840458da9002616343b288d3167a33840bc8bc700fe1a5c684821508fe2b3406b893c82f3004c9fb858d1c161d9446f87c5059e022c3ae86590cae05e4684893d159905e632b86590eba1c84107869f0a1a05e48e0833d915e2ab20bcc20f17720d546e983df1f2d004e3748de7067a375461d8a6b0026022c390817b16d211e428c8c6512fe1d340bc93f706821e845ac88f9174a2d025accda90eba37546848ce1127a2b345a0c8551b9524f616e8297051a0ebc0968aac86830d1c3bf87a482f3004c6f38479067a0d02009cde7067a004c23a817906834bec0248b9282f3372c23a897f0e3e) (ReplayFast.packedGroup 6 0x3044c28a8b1e9e4b0a0d4c2e3109e2de44d982430d762ecc1df83130ef2050426c80231a0a1824058801710620c241f98a8b12f22a3445f837322c609fc73f8ddb17b60e5c54380a50c8e19143d987b7100620940d443f396f20efc3bc814113661364011801710620b8c7848f070f721f5c40187eb104a1d6c12d8b7906fa0efc3bc89b310620b8c29c80c5109e045c0b38aca83530fcc1fa81a90c2d2b2e9398bf3177e06a24e3cee524e5182601480b114f22b2c5bc83bf0ef226cc26c89c70f42005c4188bb305c60dbc615884f165e0c3c1de87931e66068431c87d3117e3b1432486c107220e5c1ef83e1014a1ebc4be895d0e3e1822565cb79077e1de44d984d9005202c400b8bb305c629e41b78c2b165e0c3c1de8287135714e4738491d850e41f44d540b1993e2c4c4498bb3077e00a4649891d14c200a419f80b114562b2c4f1491d912600a407a8bb3077e0b8c48e4c93912600a407a8bb3077e0b8c00f891d9926224c48e4b13993e00a44498b1317660efc171891d279a298264fc89314f632560318a7096272ecc5bc83bf05c61da43b7835713661de4589830f0dd217240df80bf0cfa19342ac801f18e71e8c5384c6587220e5c0b38e22906f11ac41b495b877e0b8c1878b130612256c708920e912720c45bc8abd07ca1ba49398251112619841218c6517ee34cc1f2883116f22af4449866104860b8c60685c90dd249cc1288bf717660efc64985a918e5324e3b7855906ae35b2639c5ab18e5324659c8a7098e74e7c53f4c6597660efc17185311816275c00f8bf78caa21f2449cb79181a20c41f28bf302722af426c86e905c639fc00b8bb3077e2fdc5978b13061e1f5c0df88bd0dee1aec1218e1f112614c429c801f1c9a29d2449cb79157a0b8c41883e51cfe303426c801717e604e45d98bf7165e01644498c3b96f2303441883e517e604e455e84d90b9d2fde1b6835917ee27344ec87a31f912fde1848d5c977f01cc08b4017977e269400b89c117660efc1718bf7017e0c3c1b6898c97ef26c42a189ac802f2de400b86e91365005e4d68051009a01bc038804f00da2fdc78e8bb316f20efc4d98779002e17244968c3b00e201bc0368051009a013c1ae89991b4e31763518cb8987719b45894bf7977e2694038806f00da0144026804f17662de41df82e3071e26b44d987790dd2172462e855d1876115c58989a1037e2fdc33e4c5d817e0c4c0df867d0d06193c8ec4c3b86ea26325fbc64d17c31aa465c4bbf976626341df82e3181526ae3338ee2836b00a44b840f580522efc51585c917c2007c0da8029142a3b6c07a8a6113c6032c1ad89aa97c300a42e88a8497bf40d491f8f1719122c425ebc4490186156a5e7c04b20e52f0e1c181f51b06007a5dfc02919a20cfa5d1c6a914a12e5609683ae96e31aac0ea4735a06a176439a4b6b8dd21dd25b4c33f13fa0dcc54c4b67a25e38742e2405f8ca6017a5adc37513c503f66798b2d030603f25a0ce8b0c1e16fa574c2ef0fb11df63ae82df15d1055e0ab81530efa132405e4b258ba204ac9404aef8a3a11542574adb860a1d7a55ac2f5179e0bea19fc33f150929ae76d86f91fba37aa4d5c30b077e3702201c59f20a215fc0c18402867f2ce43d18769135627f47a58a5113c601142d184e714de161453087a312a628548b580cb06e219343b580df1bfa10dc3fd80eb14560cfc3af49138e1225fa487c3a907fa23fe1fd801081d3022c043861481cb03a40728ab4919f19345c448618b3e346c430855a911733845928b94900b195c32c80808cbf0fbc0c590888b4b0bf45fa8ce51d262b8409683010b8a3cbc008913119e108ce2d18fd30afe17ec9b1408f8b3e168c53881c7011e16942038a711db60c2c0e38a850b922014510888b0cbe01743268c7315f237ec1198709157e23e441c8c908467197c02e864d195e2be40088601217a3a3c65e910b0466170c3a6870310d5197e32a865f0e2e2be430093130021222e58d81c690fb1c5c3704805900a243a413c0d301791e7e33087611b7e1a8c0a88a928f270f3c75e8f1080770dac16883ed0e1e00ea26acd7316dd0cc619684d506611d6e067800527511cc6235858f1b8d1b9e6408fdb0e9906ae6ff867f0cf606ac39c86988d030c1464544d58eba1a0417d44478ca635fa211c6ab13c9108654d8346880f389c76d830a8807404c9b1845d0ab506561658826825f1e4c9868a9a80c72dac2238063088e108c3cf812f080a101c54d8bbf002104be37384031a3a0c2c21183df0efe168c2d484e70b5a00a4097863909aa065450e8a1b143227fc511843f02520ed479141959a3a491c46b8a62825f1b9c22384030616108c1ef877f0b4616a4273871f22421a641ab81f3025e27344ed8b67195104be0148a1f0846111c38f869708c244841ab86e7080634749db830b07be1dfc2d185a909ce16140ca812f076a2b6c210412f940e343c075812e8dcf111c20184230b4616b43cf876b22360e1c326871f122637b411a8603a21a2f22223c5a30052298c2118447080a101c008879f1f92146c392907e888f00a450f802914ea16b40148a4508d6168c3bf85a909ce1614014844708060c2c014888b10961b9a223c9150add100e2118403080200443cf8a9b15dd108e21184468427037c398808b010e084c9de8f0d0c05)))) (q (q (ReplayFast.packedGroup 6 0x4244dc8135138a002c4cc90bb13520fac420898c826b148c3d0871f1a4a117a084c9b10a46123c0f889910212216c42c885718fe2e945bc8b3d0eca161409a89c50f4234941188a9b133a1eb431641358d4626d4005899903e226441f58c2d0f0a26f434486f90c9e3bdc09a42318f4212146948725084104260058999091e0254049841b1b9e0f7c1f5899d138a1e846948cc6802f123c3b288dd175e005c4c640ff824201aa00bc00b1332123c04880930461002e0058995091e0cb407f85851362002c4ca848f03e226440488093131a165c2cc89a513422a9449e80110416005c4ce82fd07f60d54071836510b621643fb8b79021202fc60685c91e610d961b28994802f002c4ca848f076a4ed400b8858865b1d9446f87c506c903fe1de89a8801726c44c6807100de01b4028804d009e0cb40058f1d0d5e26842d0837101f612dc2fb8fea80170cb407f82f503e226441bf807100de01b4028804d009e079c44e8c1d11e6448c65c820b001615f42d086a913410cb607f89a5131a0cb40f88991091e024404989a90c2e26d49a580bf0a72044230bc9a901fe26944c6832d091e0244049837101c6043c29ccbaf11ba3e0a1b8c1f1132201c4037806d00a20134027861681ff26340f8899100e201bc0368051009a013c29c80ff0c123c741b88617977231721b8c04f00a201b40378071009a07c44c886091e3a0dc462e460986fe360a1b8c5a705ea07c44c8837f041e41e46c78cbf1da626b207fc1f1132201c4037806d00a2013402789a10abe41e45dc81811fee03fc8d0934b06e1157e4d0807100de01b4028804d009e2f8229cc07100de01b4028804d009e166c49e84b70bee2a946a08be1134112de196848f03e226440488093002241bc10583df169e038c94f885f021d0cb617a81f113220dfc2478091012616144c685970b3216444d889a5134226a449e8aa50022392c837820b07be2d3c071929f10b61fdc08480bf0ab20cb4811832a891f0dec4c643e383e2264435786a9136a26e45f388ce86e31abc78e429d9336035a0f8c06d00de013c038804d00a207c465c829d0d5627021b2c3c927690a76036806f009e01c4026805103e232e435689a11e9626c20f8c07100de01b4028804d009e07c456983e305be0a741b289950792123c9da837110b606fc6c4449d889215521b2c4e313820f8c10f86b5156a268214ec3e3053a265417a899906ca26321f1c04f00e20144037804d00da322c78e83e303e2013c028806d00de01c40268c8b15a637dc2718995091f0f241b583f39e564ed21b8c07100de01b4028804d0dd2387c6fb423181d6043a0f8c65503e227041bc8231136a1be464c86b513420d6c2258bd1135226947c188df0d261f146d3929f07d62662118c3e303e3138c0f8823101e626d2118c995170a07cc11883c9103621741b593b48463072c04a809104620a761b8898c83e3195410f890507e607c414e887c87eb1be45fb43f3843e241464c867917ed0f8e35889c0877b16444c643978bce298a1b9c64f096d0d6e32a8f64867f059c3cf8a988627099c1d7425ba06a2d020d4c06b0bb62ea20b3c167067e12744644167950a1e8c3b5833f1f9228ac54289e3093a1da42d18a6f01d629845288357070a285417083c9091d02be32693fd1bd619fc37481bf195502a66b88739085235a2002c0b10c12059c54c800517660efc1718b69061e02a44fe81c11c3241644c48025002e2de44d9877909b205043dc88bf1122096c2e78649277100160d4821f0152009400b883116f20efc17189b30ef20a1c26c87b9123a200c427835b015e00140ce83e284ff10dc2af41a98c12059c0588a9917662de41df877916b60ef20b3c16706262de41df877917660c246ee81a904fd059e1898b79077e1de45d9821f02ce0dbc1de416796f226cc1df877909b202a41438025002e20c417187b9123a200c0b3435b815220c4939819d015d0c4e5bc80b113660efc3bc84d901520a1c012801710620b8c4c283e524e62fcc0ce81390fae1ee43e788bd11220c4c4278e1518750c4e14386670d821bda12dc0a9004a2de44d983bf0ef2136414380170f9e0b8c4278e151ce1059e42780af000a06741f98390815f02a45bc89b3050e0efc3bc84d9002e00943eb88250fa620443dc880310620b8c0e88c3f04b602bc08b807302ce271a13fc3bd05c6005c054802516f20efc3bc89b309b224744278287176626ac18741a981522de44d98287077e1de426c8025002e2ecc171905906e60c3c1de88bf135609fa067c9d71ee22952054cbb305c60efc1898023002e20c45bc89b30ef213640a081a90cc202a406787b9117e200c42786c118c909fe5bc89b310620b8c42783e50d8249ca067c2e316f2182405888311cfe033c5d98c2a819f0f9454c40a983522ecc17183bf06262de43bc814113663414058801710620e3c29c80a907ea09dc378827f1cfe0e5c0b3811710021fa4067837506b62a5452f8a791452193c44c89be87eb02a429c814109b2008c3dc87eb0c2d06a65d982e3077e0c4c5bc87790282008c68281a90a7202a41fa861786da033a1facb79077e1de44d984d90c12005c41882e30fce1fac3fe87b91e1209fc73f8a8d07e70e5c1fa811683532ecc17183bf06262de43bc8141136613640118d050162005c42781a906ea) (q (ReplayFast.packedGroup 6 0x28e019800b01451ebe019800b17211eb601990ca8f5300cc00592a88f4f002c01987b48f3f00cc00589628f33002c0198c488513002c01982888eb7002c0198e828e3300cc0058f8c822b002c01981148d8300cc7b346938066002c488467f801633ba33cc00b1dfd199e0198e148c6f002c0198de08c2f002c738456580661eba2afc0330f5114e6019800b15651386019800b0fbd12de00580330fb512b6019800b0fa901e6019800b00f1124600587b8891f002c3eb405980160162242c00b0fa5117e00587d0887f002c3e7442180661e9a204cbe70cc90fce4f283bd81624c1a102c5110c2907d69fa820483e30d446d0834c836b1c64706888d0f3104d62ed8f30823b469451e4111a3362a4a084cab50ebd025e32b86591fc1025600c857e8073380c4f940378a221d2201ac2fb12cd00ce4a88095130a00cc4ae8363007225f401b803512ea25c4014898907d601f463f884b11f2237c3e0876510aa17942cc896d15762592019c11d12ea02544c2803312aa04440848135012e259209ac0950d6a2612088c6b112f100ce4a88033012a26140888591026a042404a898511a630643048958826b00cc01c897d15521c243268b3d199e07c2088c03912fa1934107807f021225b444e8873068613842be859b12e900ce04a898512f200cc3578964806704444a8896d012a26140848033006a0dec2c889750eca169c46e8baf021a3b644b84111807225f41078109165a11ec1f98b20821302544c2803912fa00cc01a8969026a25544a8859706f61d9446988dd00a62ebc088810d021202fc4ac81b512ba083c9a58bb912f203ec0fa8965176a42ea0dac095130a06d44c4896912a2165c1bd876511a62b1c01b803507790fce631840887c717ec5da43bd87d601f20fac0950d5e261209ac095130a1ad44b2821f12d200e44be895100921f1c4ba88d30a46014c088847b0b4212b2088c095130a25b42c48940821f2ed48344109812a261401980350b2e3b7204ac09512e9025e75f8970812b02547a58964812b025459c8974812b2544246810f012a0d5c3b7876b0f4616ba04ac10f12da25a42c3803912fa025c4bc80950a4e00cc01a80cb021a1fcc0298ec6812f043c4b689690b0e149c01c897d006600d421f87fb019625643598b1b12a902560fa8958807304444c2811d021225744a88975026a1a8c4bc803700721aa44b2809513022eac45588fb1859025604a896d0b421be432793d5171225a44ac8597012d042609a8951012a25b408489590d46025c4bc85850b32165c4ba896512d2024422b894f03ca3cea04bc375006e00cc01a80390d4630644bc88db11ba22ac5d78bab021a2604065864f0df225a45e880968213042462f88dd175e0dec01980350d46043469d89788213165c4b4860902110dc633f86830eba194c3288be701a60cba1b2c65119cd0cb62ce8eac8593115c223855a83e333944b041358d56255208ec1b51311044604a896d021f2c644ba409592e202544ba40978d52259204ac095130a00a44c48561006e00d401c810f12d21624293894118f61aac351888712aa25e44558bab13021be43278b89012d043e04a89850d52259475f81098d4625e204bc36f12b1025634289751672007a049c2eb11dd01c65ee82bd16f901be17a820f20f20dfc5dc8d8f197e0caa036d1271486164c529405184de099c093811d097e01aa027c0870112243c63e404d957e2882023c67f08522c22010c5cb1bbd005e00580210f9a011a005c00b1382005c4d6801f136216a40058b171381005e0f889910016270400b8b1b1329005e0f889910016270400b899907061dac3d189b0802f1a4c02689a901260fac00b80eb1319013600589c11362013459c89a4809b1a4c00589c103e226444d885a317a626645a289950efe024c29889ad17623b6c0718ca1002f0d64653400b9362013c028806d00de01c402680971e3a1abc4d085230016266424780950212005c4e287a104621d244ce86e91109005e027805100da01bc038804d012e3c7435189b90d5e268400b81f300162664247832d07d6216c42b8c7f174a2cf419d87650f82038c2f28565161a26a2084c04f00a201b40378071009a025c78e86a313721c2438f8134812f002c4cc848f03e2264404a8097134a0424374870317ce0fcc44283c9133a26540f380d9226504264d8801703e6002c4cc848f012a024c08489c5021e0f7c20d885b18fe34bc1b2410983e22644005899900e201bc0368051009a013c084832d132a215c5c488cf167a193c65c8c2d15a5043e3d082c9198d00b6384873b005a18dc2f28585166e1e0a04bc48f012e1d942cb898c8213005c0f9800b13320cb41f5926510b5025e4d888df0f8a234c563801703e6002c4cc848f1a5e0cb41b840918b3a246a00bc017135226c408489a1131a166404b859b012230644ca85dd07c5024624780910126237446f8baf0f8a043c19680e316ca271204bc109134226342cc83bd0016123c0f889910122024c04b89a527b61abc46d88dd136a21b45d78b1d022211840658491217e26521dec1090abd0dc64e2836584622672196c00b1332123c04a809307d6106a00bc1091342163400b4109821226c209ac365138904260f88991021226e409a89c5065a1c241b2c00b1332123c1f5929f1bea1e12196c1f11322) (ReplayFast.packedGroup 6 0x237c3e285270b1226bc68885e504fa06240c7862f101217246b2845e84fb0f9c04e879f087e1e143eb841a813b0f2c04e8d84844f3e0c4698b3d19c223545bc83e70a4e16244d78ba518421cbc55e83ed0fb5023e3518a72807729c404789f1007629cc35987d2811f089c53a8c9104fa29c4031816714aa00ec58d8a0913ae0e5c04785ad14c6012c1b0819f143d0e5e1138a751636282453887a300c6059c5e98397143d089e648827d14e2018c0b38a55125e1e8c63489d71412032c1138a63011e1dc41c187f0844f29c403181670f4631a450486850ac2255452285ad044e1dc4374838312ed255601d86a514e51fde7d589551a351fc63e68a1e84fb09f46488a5484fb275c3f88a090fee09f452247f78fe2282401d8a73163634323f8c92f01961fc42c28a7100c6059c3e68bd3143d1fc6065803b14e61fdc52287f119c51fde06587f11e3215145318759193a0d5c1e48dc08fe321ec60d46ed8c9e339201dcc73007509f61c286ed14e100ee13e8a75007632540b3876b072e28241c289f114e21ab43e9cf4b14890e5e4eb892f0f6a1f345318cb50ec509f64eb803b192a059c3b4827d14c629c42d48a5509c61fc213ec7690b4629c201dca1f192a059c7e489f1125e1dac3b48b8b06ae16144eb8a09079229c47a58b391632291452a8c7714c6011444587af061600ec475887b0fee20e4760827d1caa3bec60a84390fa500ee64a816714c631dc52a8a090ed216144f8892f157a30341f384d912d200ec40d8967072e12da4b4c661125e29dc00584f304ee439c0f549678076206c38c8ccd096d259637c86df09fe1d224b1c08b010e183a4b0c4e112bb205c1004959977633cc59687211315255655c8ac290d3143480a42ff80b221a20f8c2ff03e1140606b80f900c1122e22b84ab095e1404245900092a306740e9494f90de10fa4a4cf5d0c211a864a484510d4125263508af11b2108960348224928302042ac407f81161d7c4d1807e925b1144182491d93b2299451080eb1609246e32b91568a4b4ad471a8b8d0a4921f622c887c89cb1394523491394861ab453444e58d5a29fa120c45709da13941208e6292231824995434581ae0d1405e48ef80ca0a2c14a8b0a835719340d548d188c237b2275c40509d523260718df2918f1aac4f548c595f22ed47448010917f060c6014899825a2d9a448c2fd11220042443c1e706fe394a43ec7030d05217e4ee859114d112264ed859114cd10d67df8f9086cf0d9c0fa41578286185a080c0870256055c00d889902020bdc45681850b8e10cc3af41019132055c00d885f0256021c44381010bca061485888ad0eba10d424488f716f221f45b3855490fb17240dd44898052059c90192170f06051c45f443582ae006c44c812b010e04040c288ad0eba00a4443889d216217940b3885f011216ac43e8e8b0b9215340dd843511ca122459e805d0f0622fe10c8b5e90fb22640ab80890b6e220443e4101810e04ac44c8887113a00a40b38b2510be055c2e085c7115e17242ec843319ca040412181bb11ca065c0c383df24b2244c92e489d8c0222bc82848879132217c0ab812b010e221c30085c10b8e22bc2e4843319ca021c300802916c615ec0718585113a4f6c45ec8d516f206ea44eca291426482c67a489982ae47f4264865b1d1640d41339161053e3d72443c157003604ac043888705fa22461fe88ac910f2c9442f8157003604ac04391091506221c45681850b8217240dd88eb174a260c3b2488780522c9442f8a832212055c095808905be221c2f28a210b82171c2e48881037623ac41c8ba523561d942c28a851416156c1f580bf0f71221e1218a832212221c54291090f06485c3c387091702224454f90fe91231d746b1488791f223dc5d28b790eca06ec2c28a9f0b92127243ec55d110e019406141bb84861dd20abc12b02ae17049358029060a3c5c0dd8267009e0f4c59283fd0302172474880bd017e28849718a0a82af06ec1828185030648fc0ab8e8a83770c140448be9030a04ac1d88c4d03761d7a42fc85f112221f20abc12b07563c5c26091e702ae01aa448c8910df22b3c49682672069224622886510036217c0958087115a0bdc99f926b110f006c043903504e615747248f5c90fb439c4708c4c90db114447090d490bf04ac0c2926b10da217c095818524d6060489b84510df20c1461480bc90db04ac0c285c124d6154c42fc089267e4bc43288be890bb19443298b94909709bc9734841825a171241ec8c71f7e099c096861290371bc4377843e8f2b00445db82c30f29200e94d83e7087d200653a8c1314891ff633a8a648ff72bf453447f386b21d6c63f80a28fe3067c50447eb896e10fa049c92b0f9a281a019c0330125002e00588be8fcf00cc0058a1681cb00cc00580e48fbf00cc0058d348fb7002c01988c48faf002c0198d168e7f002c019873e8c0f00cc00586068aaf002c01985568fab00cc0058cf8878f002c01983c68fa7002c0198e5e8e5f002c019872e88e300cc00584708fa300cc0058f408f9f002c019883c8f9b00cc0058bac8f7300cc00589488083002c02047b78066002c3f847b5801600cc46840bb8066002c05d41cf8016073a076c033001603b2399c00b0e651a1e00586868a5f00cc29747b38066002c9dc4009806600221ccc0330731))) (q (ReplayFast.packedGroup 6 0x14c448b8a031422281c4e583e5199e47447ec852726de222c47c88fd0b961bc428b87c508ce1eda27fcb1907b5084e1ed84ad0a62007c11a8b190c9a084a11ac3db0a623b6c185801f095a018c0b387a316323f243b582350e1213fc66742358c9a42f46f68235008d13fe47c88f718fe02c450389cb109227fa256cf4b07b511c617187af06da009c791892a88370b841f5939c868f1e746948d570c160d1a17fc2ff0889101e00f864d14d5045e08b87ff0a710f6e4998531032e282c4ec841b02ce00ec76d87af0615065e29881c7083614c44a9414d829a065a1ddc337188a04321d1cedb0075049e09383aa86bf081c42541f183e2063a17ccbf104ce04b43718301098e0042160c719087d07c6256880a838f007c01d41b3858206ca0d5c79d0e3e1da40d58afb1aae18342ba84a883571e745be41478ca210ac33d411985f20462057c75d0e9d02a640f853880c3013401d401982920062026c02902ce018418580a9144202bc0d584e3141602c442188f7134e01340f98709170a42f40a38a80835700a405480610616059c28380af003e02a4030830b0bca0e149cd8bcf009640d499581ab1b3a308c935916d22164c0a0d5c02902ce2a0412181471fb102be030830b01522884174802902ce27cc71384e314fe34c44218b7910620f942f2895e815300a40b38061061602a40d58a81015e00a46418e26835702a44f9802902ce018418583e50356007c53f8f4911ee0014505838117321a2a0d5c0a90052059c030830b015f368c1dd8a0a815300a40b3806106160f941af80af038e2f6c107805d03561a64054869c815f0e0c1af802902ce018418583e507721794827804b0daa02bc74981f10eba193c32d916d0746282c839925701020f6c48c43a380960c2c0148167061202c493a88f70dfa0b6c3c2824f0e1224846838e790dc507c6749830b0052059c2f2875f1ae20bd45ae84c91416044c6d987091c3502be827804b0052059c54081ab03e229fc7a488f716f2001461f80ae83e30e0c6008741178d06ae54081ab14fe193402e41ab8052059c2f2870b1e9223dc0028c09015f282c5e18a7c80c300a40b385e51db604042038a81015e0bf46728061176a06ac0f88c6b07063f8c0db834f0a160f7c2e385bf24ba04b42e488e50ca221e453e41f18bca0d7c76d840700c202bc0d58101176a33944f9804910461d9c1c083a303e106ae76d8101005e3fdc2e3850b1e5101861af8edb080e02bc0d589f30bca01240308767070207c411d806517ae0e8c8f68361086704b479443a394fe122c3538a7c83e316bc4f940619db602bc0148167080e06ac672876f00c206dc0f8406185fa179403088af0b82171c93585c909be153c2198f17017a4fac1ef834b14161a7c606925d11c9018617e802f025a195c03041ab9db6339417e8a81020200a40b385e50706413c7f1804b035600bc6359057069e06dc1ef839b074604b492e885d222623949ec8a7c8357171c93584ff1a0d02be0148edb080e28842388a7f09c6282c17081ab015e01720d5ca0b06be059c4f9873f27fa06aa39fc35905c20f241f58a7d04861cfc0118eae88e300a40b38a2107d63b6c2038a81020217943858f4911ee302453e90e70d0e0bdc64781030ca2111c2dc4407820217949528cc91d2201a437e826725762b8456086e3107a04b42e484c714163c5c606801107be23ac1808c7f144230c497180e31a290d7e2f28407150229c41af830b1db61da42d5847086bf101c54085e50fba29c40b3838f07ca1dc4510835f05d21c248dd89c311ed1dc62f287dd17164f221afc5e5080e2a043ee816706be27cc6348507941602c4421891c86bf17942038a810fba28841dc816706be1dc453f89011a620b3c42185070e951dc61c78655170a12e40f98b3518722fdc42185078dd23f0a203c03b0a0e27cc2038a0b0ed2138c53f801f0b561a2e3568a46880f101c283830915d5101e28389f31716101c3b485ab007616be523868b0b5d1d3e328812d25591a2e01489f31c4e0c2c17e875f0c9a13922d7c6b314f9101e5c58507007600a420345079f9200ec01481670a0e0c2c1f28c690d761a2c0e38e2b0c9a1da43b586870b5e1e143848ded0932367a345c03b0052059c283830b07ca31a435d8b290ed61a1c3c28f490e12051c53f8cb71bda19346f48d9e8a0f00ec014816718d21aec2f28edb02022ca47e48a2107d61a2c045874f0d0e1e147a4814714fe4ff46f690e7156e141a3a7c6bb0e42142c92e85bf11ca172481a85d716d622ea345ca2107d6004416c93cb0e121e14343c8f90b5b31fc48e447182024a947488cc90dfa099c95d8ac10dc62e5473c874e883700a401d43978b22275a1bcc51f095d0d8623c88e28497092c14a824c845f0d840b1c03b14f20de43b288df0f8a29ec1f788d3167a023420d878711ba2ebc4eb822f02c50d8601d8a7906f21d9453d88d3167a298c1b085e50f4e05c453a8abb1c0d0d8601d8a7906f21d9446a8b7914f6234c59e892f1b561e1c15b8a33096e0d845048397013629dc3588cd714e50e5e53d803b14f21d9446a8b79125e1e7c40183cb14e636143788cd714ed0d863b288d516f20f9c61087db157909f629385891f06234c59e8053135e338413e8ee7056e11c434380ad0d1509f67c188d3167a338446a8b7907ce) (q (ReplayFast.packedGroup 6 0x2f9c92c8abd0b9228240168145074d081601d8a790efe144438485e505fa04dc3c188f9174a1d942c2827d062229d469087370d461aa41028a73148a428c6dd85230af203e4253c44b094d0c461078c43176909f638e8b9302b9004e3c68a7b0c3a188438485e5007629e4497878311f223dc5d28b79116a04dc1888a730d464a6c3578a75176a1c5c00985fb14ee06ec3bb8a631602134c0ab8dc910aa09f2188c03b14f204dc3b2861902ba2e4c3918a750d522914599831114a90b2e1658c96898b29ec3938a9a872f0e5c3b244bb85c23dba07fc5230e910146136826700a2004425d84c501fd12d636386c90c92134c27b894f0969182e01d8a790d6a1aac3588a4514ea042453945af8de6117a2d6ccf3165a3cc42fd901286d328cc5638b3d007629e41b482e91edd16960478a748b4700ec35a8a7885ab2dfc4a042a58d5229d20e9c6af148906763518a7482bb00ec53c8a63050a04de01d85a314f1045e94c92b4819f067412c40a5871e074c01d8a79019e29ec1c78d1902ba333c1da836f1b562e740528417055610640468765054a1f7c35886ab0d6a3e0c5398a75148a042452a40a5876a0b8c42d8859107220c4187839117e60ac40b480a5026e045a152c03b14f2033c53d838f1a3205745ce8dab199e0ed41b7808d054a216420b87d70556201c41487df05aa164402a818e854b0ed41718bb310620c3c1c88bf3020e0ac405d415d876a0b8c1b788f911ee23f441c88310f8a30ac187839117e610647d48417045a04ec152815d105901c60388e0913e10e5e2cc89d6819f0ed4171838f007629e41cb80cf14c629c43d0859b0bf22d94780857a872f00ec53c836f03a60a161cb876483ab20a416a41d39466001446a41a1807629e435886a313e22f6c53a4163807629e44eb87c711aa2de45a381bf02c60f2455e8d4d111d058e33085750ac200ec53c89d70f8e23545bc83e711a62cf445a837b0a6206fc4978a090b4a0ecc14283b9087e123c519881305ee07540e9895106520cbc10f81a107164e5c5e2841314f608bc0b18a770e321e0c27b86cc8b4b19840df803b14f224bc6c286e9050e387c2478a7510262dc22bac03b14f2143c01d8a790b9615d46108a088b470dec4eb4575807629e42e58b8314660bdc2ba8775013629cc3748a770c9e2e244f88c8b1c11135e2c485cb06de225c3b284d715cd15d601d8a790de6172c3ba850f91d62e9419cc7c713ad0cde01d8a790623165c4eb416f81de0cdc0b78ee084471d9446989af1a221faa086c2e10eca234c5638b3d1ede23545d98b79109e1e4c1be8339066e04344ea8d1118f619e4770410d8eca23745d788d517660b840658c4b182204341118310821319345e886f90211096e47588e518fe2cf43c392b8821319345e8810917ce40042d58457154632dc2878585219a32cc9f186e90ebe15d4098847908ea24fc06a825b187a172453c8ab1153a1d922bac10908ae2f243268bd11bda2c7439d8d8a835f2ed485e41098c9a04243268457179237fc0d78c8a8a9f0d2c6c7450f8ca624d2283c7170e9912ae496877c859301245cc85ab08ae122c255838708e60b2486344859442107600f8b3914350bfe17a8ad884370dfc10d4001800e000417f43e9925e29542e5845e82bf237c3e288d3158e0fa40af841882c3105c0b0841c862317342e58bb3168e151c188830f0cd206841e78fa3090913fe3578a728943168425044e98c9a0fd438b86e6895b237c3e288d3167a23545bc879f087e117c3c287d710121ca2250c47b18c62dec07c857e86d3275c519836923960fc4174849b9f161f7a22dc1eb1cc51036329875d120a07ac42e822487e7115c2d38523029612bc0f280488297169c2ed8e608163059c1de8309003e2f4c69980b102961794030857b0afa2a843fb842901c613a42e48cff08ba0fcc50f414b803e0ef40b38d330612052c47c88f718fe2de460685c90fee24720a5c3bd243e059a058c3bd17a6059c184814b00c202c4185840d0b9230342d688ea881b0c242ac855508920c1426a83df0d0e1e1a0a5c3bd17a6059c1e483091676101c0b38bd31676354c182814b07be0974206845b047633f42f2890b0dd2090c24ac1e51cc5116e00886110afa404c64485590ab6230c7c844079aa60c145e98ccb1d22052c9c0825d081a004466482d904da101c8198fe504921d3424d84a1230a156a203cb951f2225248e0857c829713542ac855b17be13a42ef814b15c502c60b38309071e389c0588bd311ee369217cc2fd02023a4466485a517ea314417c903487e71144025816716761fdc561830511c21cd481a8c8917be19dc16d889d058e09221edc18b07de31621decb39038d0c1e2d485d126fa21b472d90e7025908d64cf87cc84270fac303419787d6286a06fc50f060d007e0cb801e817301a424a401f807602e41ed87a31f92037c2568531003e3b6c58b876b0616168c1ab8213239a090c62a88eb107208d450689e50d66280a11ac53105c6256c8ff42138caa1c5c5c28d0109722cd47c98b02817312b429883db01721e8c3b485a30076007c32a876b0e2e34041c384b91b3e454c30d8c2320cd02e606f853107b600ec05c90ac81bf00ec256853107b6018c0b3801f1db6101c326830b046a473410984ff01be08546fe845b085237b438483f3077a) (ReplayFast.packedGroup 6 0x117c44a882b0bd601cc1ec408f88321ddc20b877901320fa4360408594f6021452287a1007629e400986a919ba29d2042ca7b0f4200ec53c836300de1d9446f87c511aa2de4009852305760ee45c183e108321724085406f866e006609b8019148a00ec53c8397026e01bc53d82bb11aa2de409b806f14f61e84009892f07722e0c7ac808e80e31934672406f93ae29540388a7300de287c04289f10c12282401d8a7907920064522892f0b321d946108d8511aa237c26c8b7917661f1405b861701ce29dc5ed82a4816f0f2402a818d018e35d415482e51056203c0e84085807629e400c8e0680e30064522803b0d5e29e2037c3eb007629e41b18019148a2954497806f0bb6021405b88d5174a2de43978a0905ee01c407b87750dd21abc35480e914e6387c53a40f787960ecc52a8019148a24bc0ab84cf00d6036419780e9807629e4357860b14e6079c4f84071807629e41f5836300322914497808f00e102de01d8a790eca1abc354858514e629d4052ce5b0d01023e46a88df011e2de43e280990eed021601d8a7906c600645228a55146602941dc8a09007629e4357860b0d5229cc4f88a75119e132c7bc406f80de0ee40428a3280df01bc13b803b14f20fac1b18019148a24bc1cb808f91aa21145bc92130c2d021601d8a7906660064522808514a901be01d8a79066600645228a5500de01c4042c3b30792282427f82f700ca01a45f381e9180e44cc2238b8880e300ec53c83eb06c61de447588f10d5e1aa441c8ba50f8a29cc53a82210ec901be01d8a7906c628cc5c1836911c9006652a85a7003229cc73085db07e600b63828e62803300ec53c819d14aa004c01d8a79021233cc5398a63005a04dc0388bdb14ee2ab4037801911d501be61f8abd076601bc504407180e22952016ca550026148c0168a7b0f421c7c3a4869505321d42038c60b13e100b650f803b002633cc5318a7915ee00b44698b3d158e1e1438489d7122a164461a807d0eb207cc07b8084805b00ec53c8363002633cc1428a6280332e941424013807629e400c8a63026e0a142f28013003201c453d8179011e29d40da8a730a4600ec0748a63005a23544698b79167a4a6c6d587c119c20adc5198a1f05fa0c4452a85a7186609f428680b70022351c1aa834f1a8605fc1a2808107190c4609b803b14f2298c49789250b120f9c11141b5826e00ec53c8a63021229544688832811f00ec53c85e500e229ec00c81b50d56023a165c49d128106d650f87c111f22e940ae408f836a28240bc89f1026e00ec53c807114f6006453185e513ae21544698b3d1b5628cc443808e836b05e409b803b14f201c453d801914c61794497822714aa169c3518a7302ba4f544698a77167a357a0bcc03b14f22914152807114f600ec53c81370032298c522858d0eca23545bc81b514122af42f288d3167a1f0450f80130b4627c45ed8aa902f106d60388a7b0bca00ec53c81370032298c522858d0eca234c59e87c1143e00b40da90790d6a27c20daca4500760a9453c40718032298c01d8a79036a287c1b18071148a16343b288d300a600645318071148a06d450f87a1005a17945be8a750e62275a038c03b14f21e840388a9a857708c451941b58f4217fc54d85fd0032298c01680130bca00ec53c902d036a28cc09b83b9014a282483789f10c16295463b85891f0620cc6c288d308c21ba412180531bda03fc40042698caa339200cc03b14f217e453d8b930026179400c8a1f0f8223e447b8ba516f209a452289d70f8e295430589f105760b1e16c86e904090aee52a803b14f21dd42e48b330b5a1692134c03b14f21abc35486b514e629d44f8864d195d08163a586210e99006609b803b14f217e453d85e5125e00645198d191b560ee47e78fd111f223f426c8ba50f8a1d9420c809913ae165c0c6861680332e4c01682fd003200ec53c90a306aa27c410b8e08803317dc5c9802d002600ec53c85790aee0064102834104d229cc53a80f90d52291429184a680330bf44878019076101c62918d2500e100b6009802d05761e3c2fc8a63007629e42028a1f06c6100451982bd1a9e29142c6874b0dd216ea15dc02d058e022c0c280130bca00ec53c8a7b0c2a0b2c53982bb1466102c0528dab141223e485e8ba514ea275c35587c713e2182452a42cb807629e435186af14ea42ec52242bb807629e453d85e5005a0fec50f836307be1e1c47c8ba50eca23f43e2883905762914354822114e90aee01d8a7907be29ec2f2802d030a022c30a878711f22e941fd85230b021864599833914a900b61ef85e515362e4c0168a7a84fb29cc102c03b14f21ac435189f1159a29d2016cb9702b9004e28882cb098a004c4f8803b14f21c242f2878311f21aac5d28a7507c60572009c03b14f2004c38485e5125e00b451987831a3223e447b88fd174a2de43e2813705760ee45c18fd9082e1ba404c84d9059e185c7cf8691148900b61028af7005a1794384878911f22e9413e402d8026081450f85e50e1200ec53c8af70f1223e45d288fd0f8a23dc45a8b7910720d8c2888a77005a1d941108a73155a30fc31e86c7176a0ecc1288f5a844300ec53c868506c624bc3308145099628220a2c3c90c0e0b84110402d807629e41b1877f14ea1cdc15f82c5007629e438486a30d5229cc52286910dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x4045bb8ae0805300a4009412183721b3c04acf250025016e74881b9009a00741138bf505ee025436886cf075a0a7c02d8121089a114403581ef02a62c0c38e87390e7a156410e876b09460e1a090c55d02a6030a04ace91009a06e411380678026074c56740318372013400e8e910062019c090822680cf167c4b78067089211442148402806300c474881b9009a025403580af033a06dc113c3050db22b6a0dbce910062025403580af033a12fc8078012833b02cc5fa865b097e47ea04ac0311d22167c0268267012a155468d819d0eba0c142159160812b0134018826700d2007404a8f170eba0c148b08acf085e08cc2ef4095809a167c018809504ce01a4748839d036e2ce42ef409584ce0ea41d6875d060a4584567842f012900c62cf81b9009a1b447f283ad17e201944a280308373013456a81b903a6004a110c4ed07fd074e136826702024a9481a80110a123cbc42083a517e906e60268ad5002606dc3ae9169060906de5fa812d076106765fa80b30761013602683a11d222fd40b2c12d002501360268012815f167c58a404d803a00a40808411009a0b0c3098fbf0982403a026c10100520f7c00e825d08223e7405785c10b8a132456d865516720404014801d0c1e1fdc2cf804c815f00a40b3801d0b92174481a92bb15b606e432a83b300b61de46eb88e50b6e2cf43c380610b3e15ec03d804d880e2d2200ec2fd0746004c00e8bf51b4e0be200ec01307460bf40e9838102ca135400e8f17206a4b6a00ec01305fa0e8c3af801d015e074c1c0816509aa2184026802f06aa06dc09686571a5505960e98381002602bc00e804d05fa0e8c3af802902ce04041ef83fb002205940928d730a8621840308227033a0cf40968c631a5505960148167113a3cbc2e485d100c20592057c01d00260bf41d1875f060e193435082210ca2194c09688ad12c602ba110c01300520e8c18382fd0ebe193402681d307021944329812d02ce04041ef83fb0686497400880bd11ca3cbc2a980d50b922f9c3bc86830766103200ec1d320a60e0400982fd07461d7c2d5823b00ca2f5c00e86530c9a3ab409684d509160fec44e401d8026074c1d183810b5608ec032801d15da150c8f6804d1ea100760e98381074616ac009823b00ca2f5c82982fd020204b478b83fb0686007405e8f2f0aa632120e9c3a317320e8c5ba83a300260bf43af8b8f009a074c329864d0ca2208c3b791a10442153444c422180260bf41d1875f0ca61944096804d0aba175c2ec903527d62f9c34188c10819074e009806105fa0e8c3af802902ce04040e986590cae04b411083df07f6007479782278b9205960b281ba84430bf48ed88ac83a734ac026c0130052059c1d1810105fa413c1c18fe303a60f7c3b78b75009616142d4804d0442415c92e88e5044e172481a8a6521ee0b6c911824f10f207941188a48844f074c1ef83a3209e0e0c0098b750ede16a4014816705fa04047f1804b0442415c92e889f0ebe31ac0db804d0b0a13c431c85311e5e0494096839b0ca2067412191b7037e089c1178a6704632a1c41b8a88845f1a9453f42279fe229245269099088619ca110c34b005e092c93641d39d320e0c00982fd07461d7c080894b069e22b4096843122be00ba0dac2fd17ea3a4407c41a18112021c44840238046009418a419d8ebe10b45b6418d861628f20bfc167153105e66b786e50dc231f4285890e82c71be43278bd102bb1b7c73c8748826f19744c7410b85fa339456c86590cae313407c907506a9004e0098a70818f0f9436084150ffe117c13c8394811f111c33b91e4810b19642da407385ce1592037c52f101900ee37883c11b0900662418550802701bc50f807314f608c451983b90f4204dc01d8a790032004c4eb87c711aa237c5bc87c51706172404283df09d6106428d810a810b01cc53d87a100261e5a039c08500e629cc09b806f143e006401d8a79018e29d42508a451f3e1ad446a89f116f221cc5538d3d011d02160428a77007629e400c892f14c6057446a88d316f22cf44668ce101ef1f541e58eba818f01cc5398137007601bc50f801914f224bc35486ab148a27c406380f714c60574113808f110e282207bc07314e600ec0378a1f003229e44eb87c70b2e235404781631766221c60a8a08818f00ec00c850f14f1021601d8a790032143c0398a730df2193c35d8137007600642988a79125e0f9c0428b8914120f246068abd0b96002c14389d70ec6165c62d4085807601bc50f807314e6021453a8be314f1023e46f87c511a62cf400c83e7026e14c45198d190772023a042c6f90c9e1c5c5ed8ded09d2148418f4073826e00ec0378a1f14f2006449780730eca23544698b79167a02140638a7b2536233467087d5034229da063c03b14f201bc50f813700e61d9446a8b790cc2004c3d08231018e28cc074c24318a9031e4468796810b00ec53c806f143e298c0428a750942074a042c03b0d4629e2039c03b00de287c00c8a790b12164c5318a4509420672037c08507d600ec53c8363003201bc3b288df0f8a234c5638b3d11aa2de4298892f07ce1e143e08b9d011e0f2c03985611a8a344418884ad016f0ad47d74073807629e400c853106c601bc3b288d516f2234c59e88df0f8a02141f583e7011e0f2c5ce87c10efe24bc1178575087e) (q (ReplayFast.packedGroup 6 0x9b600e8e9484b70074914424f803a18c20a8c01d02a1090600e8ade847700743a24237803a08da11cc01d0b2908d600e84ca846700742f94075803a01d2118c01d04e908be00e92a6844f007498f4225803a38a210ec01d241507be00e922c83db00748a241d3803a44720e3c01d180d070600e8986837300741c541b7803a0e320d5c01d13f5067600e89428317007454a4167803a0e22098c01d145104b600e87a4824f00745274121803a16ca082c01d14d9040e00e85b08203007452f40f5803a284a076c01d13c1037e00e8a9081b7007454540c3803a2a0a060c081128236e42ad40b1803a10f2057c0df0d2d02a631f864101d9018e00e904b164e28a2030c01d152a22cc545405d860a049a028c6e100a21b7a02dc20f026219346d7404d940230840c6403f9d0e1b8a00fc2fb1ab211cc45f8b1e803b00fc031805d009a27cc1bb8933003a0c2c00f83b914ae0184054816707ca02bc53f805b1c4e0e0424282c9204a0ba44808b7314fa2c8c1698419174e1c440c586f30f6d02be00e830b00ba013400f8a5700c202a40b383e5007e27cc27192cd14160e1c00288f7015e1e242f288f520a2366c58840af803a0c2c3848e8f01ae02bc41c894d191629f2057c01d06160f941dc885111d60e4455e82510d7e1ba45fb8a80815341240d5805a80c3017403080af11f200a400e80a9061502be02e801d061600fc5328c7f0cea0e04505800511ee018401480a99b56059a01fc05d003e295c01f804d13e62e64272403f809a017400e830b007e4484713404d809a017400e830b0ec2007c52b859f16ea2f4c5a28357090a24c49668a0b000a391c681817e809b017400e830b0152007c0308a57009a1dac5cc80af0f3a012c4888167141636ac00288f6809b0174532801d06160e0c1c2804d0ce902be02e8a7d003e295c030801d06160ee453280a914fe24cc3b5876f17321e742c28a4702ce0f944858dab1f9e1bcc37a88f911ee185c28b8831027246cc60940a980520174532801d0616059c0308dab11f223dc63f80050cea368c505406380ba276202dc05d14fe018c00e830b0b3e340c5ba805d1c4e0e0402d4063803e4d5202dc05b0909017600f8b3900ba281427181c680bb017400f8b39124e0ef44e9801d0616018c0b3889310b2210c1dc83e506da105c20c82cf015210745e98d8118dd02a61b68df3020a1f3202ec01f1672274c00f8b39003a0c2c4f6805d140a018c0b3889310b23d2c52083e507720dac20b82d1083223dc44182e3124e197c58c8a53173a155c3dc858f09c20704060810508c6159202ec4e30779016e199897b02ce007418582e90b3e0fc47238b7906661fdc2e4801d17060c2a026ca0b000a210a018c1ad051d00761d1805d009a1a94054876100de016c59c8061006201743308243003a12141f58a4712164e6c1e48a0a81532ce402e8661270e0132051c0a904b1013659c804d14fd01763b0805d00df00a40bf405d803a12141f580af11f223dc47e883918fe2de43e283a300ba02c41708c0d06b20f247cc8ef7165e2f947d481450b922c3c0fe80a303a208d40378e6881632ce4505405d803a00c402e824307460bdc02d80c30161017600e848507d6017405740b1802604043af90e7020619442dc40af803e1dfc026801d00b600c48a792171672018202ec01f18ce23dc5bc877707961dd40a183b30b922af445a88f91152007424283eb00b602bc17b805d0b0a16a42d5806101620cac53e80c381b2111c20440b180b6013400e848506ae0e1405880b3922627ba058c51718fe0fac2b681ed0eb2272456e89dc80bb01743b440af8b921dfc026805b00620e3c9ae8a0f1422283450389170c8631b475090991406134c235843f00ff4b445d5405d80ba396c4a0865302320364204405d8f4629f202dc05b00ba013458c8f5080bb0174026805b074600c4121859f21ca00742428b45068e28449ae816701b6496484c80130b9212c475185c480bb0e8c2cf804d068e02c202dc3a30b3e016c228855b12de194464780c280b7439c2cf805d2342156402d80678bb2004a02dc05d234202bc035801300ba4684196804b0b3e15642ad80af00b60c140268031003a1dbc5ef889d0ebe4fac9c082bd0cee09241c3405d80b60c142cf804d00620074588857f017a143404080d5090e2ca45cc8457213a017411d82c90e0a125202ece61044a177c120822108b5016e2cf804d21ce02cc8e0832d1af5013602686e900b619341d18deb08a22b6a02dc04d0062090a026c01d009a019c02e83a30062004c08091ed00fe03d45ba860f08660e8c00e804d00260404033803100ba47b403f80f516ea183c0308bb509c6195c18e86991cb207cc2e4805b0ee903d600e805d0c5501fe045807f0eba195c09691d280cf2ce41d1405d874600c4009810100ba4ff43268caf0ebe2adc182405b91d631fc00e8129090a059c12d8f6b05c22e02026c71f26661e749008ca30a0641fc89087510a1a08e434f403187463a44018816500b500c60188e9100cd00c602d8bf5074a00c40dc8709009a00743748121128a13b40ce85c901ea018c2a1816715ee49620cec04d00b62fd41d28121128a13b4374803103721c242a980f526fa004a07ac5c900c2177c65680f482432fd417b8121033a030c2ac419d9d2200c40dc85a90026) (ReplayFast.packedGroup 6 0x62c0bf80d1008a040409880c3033a1ba417b8203006617241c683951f7e01ac0f48e1f065e0ca406f801d017e0d5c04f8255079a1d6440d827d164500ce37480c301a2080c01482f7043a062c0bf8045020206740198527020a0e5c64583b5077a037c7a488f716f20f9c40d86670332051c0b240338dd2030c068820305ee013c01980bf065e04640f482570061013e0c586e901860344378820300520bdc10e817f071e01140808131033a0ecc7df8521035a0a346f58fb109de013c06f801d0746393404f816505d617341d883b510362e7c150c81d05460962146c45509ba113c0098cfb02c906b67df8521005205fc128839f009e1374009404f831637ac27780df003a12c432191f71e9100ce37480d1040600a410e818b02fe01140808131033a06b42e68733009e09441468deb01be00743218e4d1e9200cc47b841f116a0a8436684b100250a360c58029009e0bdc10e828d05423e445cd825d173e12ea150c12508620592146c02902fe04c40ce841f0ca210ac21480331712004c72681b30256154406f404f85ee00a410e817f026206741d4804f075e09741ac8165083e00cc72680df1bd610a425441ad8dd2030c068820305ee00a412a81ad0752013c1d7825d06b2095e092816500d60e8c290844f09dd06b612a86e901a2080c17b825104ae387c6f581ad0062049467b816484af00a410e818b02fe01140808131033a095a12ac6e901a200a410182f7043a062c0bf8045020204c40ce825503d20a8470f825104af037c00e86431c9a3d2404f82eb05da23e447b83cd10f622d440d85490d9a21bc2af84b31efd095614682d718f907f608f82c283374a6407a413b835604d63568126822b4ebc1de4113885e3a72068c0d1025203d4098818d07c2062c1018661000a216447b8029026206740bf875b1e9220e40a240d1840604c40c6811d008a040406186e901a2387c01483b90316037c32183e102fe00747a48c0511f223dc2e4822510620e5c1c98113076903460f381ab031a062c08a80d105f6322a08ac13107c2037c1138c7f11f200a47a4817e81a31ba418e40458262030c0c5819d0dd214c42568127040604ec18481150c9a32dc70f88cf0906199494c81e1035625ec17d80810266028409a82790e66041411d8fbf01da1fa4075818d023a011406883e10775045609d8203095a049c37480df022a118c08e41158316037c321813b0dd2030c09882030dde1bc42568127033a07f40c683b907c211c45c481e7090621f4157844701da012c031819b014204540f9824905b601ac09a8133020a206c29788d6822b0f843218d2f1086211c41888ab07260e4435f82550d1e11a4232811483fb037c231812683370f840cc81fd04ae02041c8833110a20d5c63f8d2e8277062c10180f503de04a4037813105c21bc4330819d0dd20fac10987cd0aae1d6c0df819b18fe387c06f8c5915ba04ec0e888110e6512ee44082c2895b080c01680c2863b193418e867a894f0a941da84df10d510ce18280111962320421944a391d223d41d088c4893b1934391820d05b21a7c3a682d10cf5122e16d828a882b0bf467290e7082a3e4444882bb24720a9423b807a891307cc2a08354890b1ab40d542af8ca634b2051c2af0145120e3288cba88e306ac35680de88c71ab422681aa88b71e7c7a4444d83ce2e24047868288870594009443d8ca2356a219c165076110c6969811886cb32341b28500885b1b3420ec4b1077910560b286510ebd103606580ec8813100406f440786520cac9cb80318c263e440184405810e00c402744038e321e121a9c6b30355065683c8bb9041e321c07d819519620d4c07c44018d4e06aa08ac5650229052e0a5812687ff1a9409343f3877a45ec00941af9c3a22048eb83b482971a9406f402d87e600b40a5411b976e06ba02dc2f507fe0d441a6903d023606043268657197e004463c832b07f6440c02d43ff8cb208546d7405b86fe2f6c02d8d4b203e1c1a1f4c20d0aa10066107801881531d5405443d98eae19a21a4c7bd01b5007e2ce801e86871c6c1a44051826e014208dc34302350f060328db48027171400943bd8b7e004a1dac5c100250eb688580128247048c00943a78986004a1d2c5d70025047e08f8012824b0494009412b8256004a1d1c4bd00250e863028012873b17d4009439b8be2004a1cbc5ef00250e562ea8012871b174c009438b8ba2004a1c4c4c700250e1e2648012870b130400940a98eae02a2020c02300810e0e1f587f286bb0d7425d43818df213a21b9c3b508e10dbe04589b68693193c4b240c98b2e03220d4c5a70351046e1a4854e81cb035c08d4003800603920e7c6551111009e01387d0804b00940e7436b80d24faa004c02700110da69a9818a86bf3794082430386060d7a1acc6530f290d4e32b908e86970bf448743478b3a2d620bdc72102f5076e32981da868b0dfc57943418912036a19ec51503390ce642f80de866f1c041b9431f8cb22aaa0a8c02902a10c468c680c286174a2c0c64307a20a062a17cd1e101bd0b4e6df817e85a310a466f417782ee053a164cb6103390a661b782988587170c00942bb8c02004a152c5c700250a7e103835285330dec4e5428f8ca2194c07c4285825a1d2213ec1fd0ccd007600e8e6a84f300746604275803a467a08ec01d0239))) (q (ReplayFast.packedGroup 6 0x20440d58b8901ea30545728c0a80df067405688b90666021c1dc83e5199e1ebc47e80f50f8a01bc2309239171206ac1bb83db0f6d02b647688fb0f3e1e12043c3bd0962190c0ce80870d9a209441082ad0346123c40b807904020f341bb83da80cb062c019808b052a037c10186e90186001c378839701da05fc00e80371152190c0ce806511ee23f45bc88b50f8a0f9c40d881d015a2eac0378086815b1184234857b0b42049a043cf15085901be1dc83e5010e01bc0d540a180ee190c27c84f717561b3478a81a307720f94100806f86ee08a420b40658316333c3c28783031a0f7c27c82fd09122eaa01bc6ef0de2190c0ce88b711d623e412f83e7199e1e143c184f100ee13dc40d818d0cf21b3440e82511e2a09641da834b175606640d383b3114e05945d986511816323c07a40078dd2030c01982950406001c01b810100de041406f802d024e11ac2f2818b003a357c47c85170d5a06ac30482af010e120c11d818d01ae15c41cd816501c608bc02fcb6f017900de014817f020a1ba40618033052a080c00385e50316198406f819d0efe00746af88f911ee145c5bc920507ce049c399852300ca017c30e80ff0ea600dc9cc406590e21ae202fc10501be357c47c8517240a049c291866106660674081806508c23a9c2c5805e80cb087c6af88f90a2e4814838812680bf357c47b8b7907ce206c3f688f90a2e48142938df10ae6051c05683ef01e1001e14a818b018600cc045820301be0ccc03287a102fe007405c81ab00be001c080405f805a04d2003c1ab01be04d40bf81ab0206063408286ef0de2198406f8643033a1ba42468523000e1184236846f1f66097c225822502ee3d2447b8b7907ce1ccc0ba856505ce028402f80f482ef06340bf86f1033a0fb41f784b7103605dc0bac1990275001e0ce80df0de21bbc082817f035a149c3218bab03f207dc0ba825f044a051c1f78007032505d60bf819d0de21bbc0d68bab03ee149c2f381751be202b40c98146835b22ac45488fb17b2097a0c9c17f07de0fb429386f10c8606740bb881b05e612dc2af83c917b2179c3d884b311ee2bd429d842682ef05fc1f785cd079a0f9c12088ed0bce22e41de80a324c1001e29386ef0de2001c05680a702ea097c25b887b10ce206c22285cd0a9105d65ec85e70fc5051e37786f11e9223e447b88fd10f622a45bc87c517560f9c114822b03ee206c7cb841705e61dcc05380010a91040e08280df0c8606741dc83e5199e23e447b88fd11522de43e286ad024e00b4080822507ce0bc4177881b0abe11b45d582290456105a05cc17f020a06743748103005a040429380b9031a096c1f280870b9a3934236881b05e20bbc2af4103820a049c2358087031a02e6157813b028e0ef2043cccf11f223dc4548005175603d40f98b8926960abc9424065852a1ba406180330116080c04380b9031a01bc06f877f003a333c47b800501ea313c0d586ad024e148c07f8633256a348403281928173021c06f802901720bf40ba824f020605cc316851b045e0eaa05cc52301fe18cc3a98d21057e05cc0d68010810f021c0c683bd076a05240bb813b0ca6086c03583dd171202e210dc069052e14142664177874610ac9a7806a82eb00b424181270d5a06ac0a7c2af027705941da408781be0e3c1eb8087020200b4304813a825f1e5c097872509d5021e1c783d701be14c418e82f50ca6093c0a78177010e05d4661821b076d0c765c481ab026a045e5c48523022d0a5610182950c9a1ba4061803305360e7437480c30066022c10182950c9a0a6c0448deb11020ef2166c39d0586047c67b83ac85372ed45e38e890022146c674874c852b315c101419b8bca0ef2045c0c30336146c01986e904060a5404587210c9a2aa43a688ef05b90a56061838b0536049c0ce818b033613c4014817f0de21bbc06f810104be21ec2e4801d04b6080c01980c3071a095414a817f033a03d40f78241013e0fb41f787a7096e161c74b881a8537062c06f802902fe007437786f10406030c0cd84f10b9200cc0ce802d0202096c12f887b071a095414a80f503de090404f83ef07da1e9c78c80ec852b17240f483d3082a0dc48998105086e02fc2938548851b339412d425f91d623e422d419b818600cc0cd85e50b9200a412a82cd02fd066e0cd806e84af2ba43d6419b84ae0a54101810502021724019833301860e3412a819b181a1de45c180f51f9a06340f4822f22664e5c78b419b8066062c16685e70bd21dfc29388eb11ca21ec12f818d04b61af400e92e10c9a066a12fc527033a1ba417e822f1e2e04ac00882a304be12dc1a5881b05363efc07a80cd05190b363bf8fcf031a0bf41178f170256004412f82d706960ecc1208709003a085c1664295840600cc12b80c30dd209542e480ed063a03ec49e85830c4a188c2d0832909021d4c5fc82950d050ca60148d210e910c76014817f00d20404008827d003a096c17e822f04be0ea41d9829b1f7e1de407a88eb01960db443d8839061e1d64146cef50a9109f632688c484af0e2c0614255871a0e5403541ad8a160b0a068d0ef0769013e1ce839b002100de28d8036808b04ac1ce83b48067080c0988033025200a410e818b02fe0114080866101ea0b840ce86f10dde07bc3ad82130f9a20e471681a5019a1eca019c029043a) (q (ReplayFast.packedGroup 6 0x5fc0ce80a981961f32049ccb102c901f600780ed020203d402e836d01ea032c11983970215003e02e8093025201f40078a5901520d6c6c940a994b21ac44f6823107c608e2007c07d0126003c4ed910719d9003e02e80a906b608e403e809301ae1954065812909d61d9446a8b4716f22ecc784837d001e1d7c16f8c9b0cc615b429586670d2610fc2e5854a815301f40498129015224dc5448a8d13b6288c12185970eca38c46c288d511a60f3c1e88b79176622d459e8ac70376026c6258d9706ba123c21f8719104a1e0c06784b4815301f4049805d0152067e2c284c5047102a6094824309d61d946c288d5079e0f445bc81bb0b960e5c21f8abb039e035a03ec05d00fa131c501409380ba128411c8093015204366c98a58815312840548bdb03e902a625080a913b6090c1ba91011b0902a605480d78d5e2742054c24306ea30646c288d511ba0f3c1e88b79175e10bc04d81bb1cca073c21f409380ba1284216407d8d5e283202ec05d00fa03d408080ed02fe04140cf813080fb017403e834f00fa017409481ed012624dc0868a8c8127017406b809302a236f2049c07d00ba04a40f684eb0eca23544698b7917662b1c029837d1e1202a406581b705c2312c04986631ee906de3b288d516f20df45d98b4725b206da054c9d5139a344407780a90f3501f602e80d7025207b44e58a070a1e27fc0758c7b0eca11844698ac717021f2c0f9807c81af15dc06b834f924e29844e98a530f6a286a06bc12903da0d3c5468a9709ce278c515863d01ad0d3e12181291b0a13ac3b283cf07a223545bc81bb0b9610fc1a7810d93b6299c511852701d604321a7c1cf13be27543df89cc839f1d9446a8bb3168e032c00786670a8e0f642b940d785c215b202ec05d033a036c07a810101da05fc08287af031a035c134800681af032c1b683c9157a3abc47582e505ce21ec41c8f191d820f142e6802680bb162c5ed82650b1601740f682990eca23545d98b79168e0df406b8a8d09ce278c0dbc3c909c5035e0f682990eca2f6c0db88dd175e39945d281f50e2e195434b8b851d1211d410a81cf01ae00f41a783df0e5d017638b865517b607b414c876511ba2ebc73288df0f8a23545bc88d3141a285450289cb140e143c4f281f525360f9c44588cd1a22088c34b879f05462e1423a87b7039e08541d9805d2399162e2c0857684630f24118458183da0a642bfc76511aa2de42bcc243157915de0f682990eca23745d78e6511a62cf446a8b79141a284450a8a051396281c287929b111615d646687d48ae715b42b8c0c905ca0b9c013456d8b2e032c5a644af8b4e12ba000c001001115961ba8edc8aa71c246f6454f822602522a6c9e90d6a28b22a1c65702c9150615d821b84360ed409580108a773224152452f877a0ed403d915c8a3b07cc2308b548a2b358c182450f940a149c50341c5838a0c32203c2f70372101a285cc8923420dac91a45058ff2296a041c2f506fe020a281c71721790d46105835086c7288453f8363166e30b2280c6b3024d13fe5d98b471936032c61244ef9502357c53f44ed985a288a275c33d122d0b26164892a89d308743c244e5a37e28e450782890f0a0aac96744e3819640c43e78c5a89bb283435889e4866b2cf45638b07132e0cd21b4c63d0cc60da451d43e395760f8c25644d59fde2832265c357025240a44bd44c982e60ed20ffca5b03fe283a263c5a1098b11ec25e44c3872e3394147857c898312ec07a44b38a3a115425944bf94d247a42de8784897b0e5c2bd44bb86da03b2259c38509dd12b623d8fa717262aea244c5bd199d11c61b18d2e88df0c040084469873a0042232c123076901761fe805c88c703bc56b83f881df17a40778ee082df05bc6bb8448887310e4039445b8756497c1cd9391058501ce1728072889f3e1c5074229870e08a2224c0790e2911160b2896311590a76749829d0ebd042e6728659021510c653e86af148d042e672810b0cae0fec1fe80f920ee160a217ce05149910b650686af140510ae1c28013033306640958cc8884f082434f43f385aa15521f0c20b04910f6e501859913950f361a0876487831574733801287770e5c1d7ce87077905260a98149074f0b542ae439f876a0b5484e4331950a0f9451a431d93c60c745154329900a1d7a18eca3f109229ba16ac0131c3a0ed215fc80512b106be1f981af0aa90af67a28a7c810f0e9c04342ad85aa01aa14acbf51a260cba120c2f503b20902146c37b13a10966304824f86f6276c35189dc8483081c4a58351048a060415e840e8457022443442298892246a10dc389077907e609386b301b507de4ab857a835b0e143724199824a064c69c816483270e1c32d86de82ef196466c41158c9a047c08a4175a33a00441ce83bc829f0e241e080ac80df1954395806e828f3b4428683bc825f1b7c71f838500d5047e241814e8207047c1da40b9815e243412a83bc815b0954045c389010f0e6c1de406f87121b7a01bc46d0abd00ce157857f051e356c07c40078066030c04582950406001c1cb8065020200dc3d0812e80cb00b42cd8f31127a396c2bd8ff3090e146c3174037852a05fc00e86e9018600cc0458203000e062c378839701da1bbc33080df033a00dc41c88a900ca01bc5d58461247215ec14685a10ee6173409387330d5a) (ReplayFast.packedGroup 6 0x1ac3e6839b0eba3c5c47f8a2480a3166c0da805c801f00a4007402b958e2cf41f888d90f0d003e0078a85001e2a345fd800f098e29bc0158151020e090c4f191cd124500ae6df800f819e014453e9101001e00041c580bb149204dc3b28d8511aa1ba41218005005628da09bc59913b502ee0008107035d0146067800f000202ec0968051026e06dc32a8bdb0e2e05745f8806702960dbc2a0414b92e6052a0dbc00100a2073c0db81c1029506de10781b7176a006498841378002003c05d812d00a2473409b8bdb194207040bdc76509d62e943974137848607046c24051812e25cc3b288d5000a28d40e786550e2e145402886e917e236140338095024a0ecc937405184521c5c32a817b025e014409b8067076a03543dd80bc84d328841f5875a839f25cc2bf40bb8002003c05d810702b2073a126c0af0129073e000814b0b0a08ec1cb81ce82971d942758ba50d5e052a0acc38b008a2ed40a2859b0775041e000838b008a2ed42d3852301520e6c008820d05b23e9c5ee815902ce093424b909c8177000400791cd035e02ec5ed87171942347408385e5073a0e6c48582c7002108b616c8204820f0e2c1de8e6716a502ee12187771b0a23944788b3d0f8a1abc51691c9149a2b448558ccf21122e743878107017506be2d38523035e328405485e5073a0e6c48580110dd2418412140a9871602a20d7c5a707162f6c0d78558836f0bf409580fb07420ff4661818682b32f6c2d3852318660e2c0228bb502ee05941f94145978e2b340bb86571da2110a067c00f0d0a00040db893713ea44040ac8abd1b0a23ac478858510721f140fa822d019e288c53e80b58a4630cc13480b4819f0fac0a240b5871602d4067422d946e45bc967822d185505660ac812d04fd06de0db8f4484ff1ba4121865504671c5c118c6e109721d2c15c82dc836f06dc26381f4839f0e2c1d741b7801e00040ac86b103ea27bc0db83c913ce36141f5878b19b506de1c585230b4e30cc067807d036e02d616a812b02ca2ed432c80b4836f24248e6877711d6239441c8b3d0d620d7c1b489e925c2158c6d541598dd2090c0fa80ff8caa1c5c370852301fe1d341088fda80df056430f83b480571c5c0378193005604dc234813a819f0124067409792b233cc23d8b2d012e0fa415d414b8fce2862066c5a70a4630cc18f80cd095904a613b81cd078a176c78880bf04fe19ca067c523095d003e26e800f13fe2854506800117021abc50180cf141614c41c584c70a46169c5038c331396215446a8cd5122e2354469884516f22cf494d8c550f821e1430b8a010bca1c24267813b077a0ed421381251a72044a067c0010dd2090c50586550e2e1b7c1c2806f0716148c283906105b60044035839d020503365968fe11769003e50686b10d5e27945018a0b17b6090c6878a11041e40f448b80010a62128450389cb0b2221546c288d507660f2c8e68b79116a06ec1a5815704a2134c3654001801e0004061400f800210c414c800f0002295a007c00114fa0004058802900022f04000876511aa2de45058abd04861d9446a8b4706b60b245bc8f09174a234c19f807d019d000600780010981015e55786728087102406d400f8002036c007814b001e010c00080db01be18ec080805701ea07bc065830f1b8220d429987d8819714f429a8f391819015e0218001020203d406d819d05ce015c21d84410a7e19ac33781ef0eee2f341e340578002036c02180f50eb2015c08080f503da03b406581ef0eee23ac43d80c90a91015e3368759020207b407680c9019630545a585488087000406d800f01be0ffc014800101ea12ec007800101b6037c31d810101ea010c02b86f5079e0734186883b106a20e445287d911d619cc29b877a80af010c000800f01b6037c353810101ea015c0f7840d0192370202bc19902fe123406f863b033a041411285270f6223e442787d90fea220c453887702d6008422f80170a721c4c15b878505661a3c07685691db9010e00080db020203d402183cf039a3c244758839081a0c52021c00101ea0b9c172875901b604040ce8043004e07bc79e80ec80870b943ac805706fa17340668043025106661e885cd019a3702021c3d10b9a010c2a2412997961e62064c5c901c5010e43f887b107e23ac18a86710ef50006000800f04c50006014800f000236da004c12517e20662000c04325d2000409480e30b923082000c00f0252010c7d0848d150e299c2c4852713b6144c1ba80c911aa234c6888b4716f22ecc0298ec10012191432380008013001451b89db14ce2d1c760858906ea149c0658c110b922ecc688879b109e288c17282e70012107c6e885e50276160418181b1837e3052071c3970b42148c054c4c90c5d00063c980008087003c6db8129001e06dc02186a313ba2a4c49d80a91449010e2d08fa10d4627742cb905511aa23740028baf147212f402e893d19ca11cc23b80e301f200442b281b105b2010c1f041b783da1a8c4ee8a6906ea215429388d5168e2de427f8ec11e1215c2094c00f09a9042e3b288d300a62cf40b58222819f033c3f38a1c819f344446687a880fb1c5c32a869708ea369a02ec3970af9003e014805d001e067407a810101da05fc065807d019e1f3409840cf86b6049c06d8bdb06a501f600780ed0202001c03e813101ea)))) (q (q (ReplayFast.packedGroup 6 0x5840b881f0823f23542f040338066113c03280332676001403dc8d500e100ce02f85a10a460e5c03291cd00f628145078a0107ca00cc7f48a1123a2040e62c80b38b922f52019c05f084600045008561006634744ff80b301e71f1c4e540b387ca234c0af8b3d186e1f7a03dc07b0166017a06ac1730c5d02ce2d0839701c612f42be838d072a044c78182a480f7473403286bb00f602cc806800510b223dc06a86eb09c9035635589ed20aa2722059c06500f6000435d91cd00be158405980051086216447b8033194203545128d9709c9035600288f710b230dc063c6eb0fbd00ce29186f920c2193c2d08033127a332414e40b3945e41544e7407b80be23545bc80c9239d01c611c876480df0e5c04583bd00f60e1c2c180fb257e03e2032c05f000200b403280f502fe037c09381ef00de06dc03881050316001c00e846b0eee23ac47288f1107222a459e87c517561ab4375878517b20a9c0d283eb12c101be00080f5033a063417183e5000a155c47b81bf199e13cc00e406580be0004016912b00be00040168065089e01c4016806f036e02cc46e8baf11aa2de4298823b1cca031c067c6ab0d5227aa063ca4b151e27744fb80e7181a2af426c861702820c5a038c38b008a193c37c8cc903262b6a037c38b008a00b40db823b0eca234c59e812900de2f9c0928149076a17941cd921700220bf47c8406f8716011408f82af090617941cd81650f0600441cf870923d5019602f8001005a019403780b311aa234c46f8b7910622cf43e28071122e28045038a03239a473c3bb8ce107ca16345d084d9108a031c20b406f87ae0004016806f04761d944698b3d00e23fa4941406f8716193c37c8c99055e120c22c872d01aa048c037855880cb017c1c58001005a0e5c032838b0b360e5c29740c5835e04c2059c76501660be42c688c680e32354002933a80bf030c50583c9150a24cc02f800100e202c452b87651842361446a88d311be2e942e68bb3000a2cf43e282690eb628d437583ed018a299406e88cd044612dc04e88070082063a038ca85025a017c0008109148e01c435a89f280e3000465b8a0b1266193439680cf12e603cc3b28ba500e209a2067c067000204243268af906de033a062c64d018a09f41d0801a81e725cc3b288d51416001451a401b8256068400d84a6819f0aec081801081970fd448280f280bf030c02f8038818b002418080cf0195017e0618a85043e017c09680c514fe282c52b8933079202c43b28c211b0a235446d88d311be2e942e585cd16f222d44558b3d0f8a09a439787e702e21bac0c28191150213bc32180e710361f5433c881509ee2eac36681a30401061652b8a0b18421d94469805311aa2ecc5bc85cd0b9617241e48d851266000433086bb00120d0c005830101961e4c143821b14ca03747ba8cd30bca15ac172867e81970bf41808541002236641fe83aa818b087c53f8a0b14ae24cc1988a35259a1ee40028557018a216446a82810842032c3b24159800a28ba083cba501621d9202fc0c300be00e2048ca1123de1cba02fca0b012225cc3b288d517662de40008107000a0f246068abd147e1724374811f055e120c25581650026142430787bb030a017a083c09112e61d9446988d516f22e940008005146a041c19e826882531be420984830609041e17e86ed24ba0f7c6068abd0b921ba408f82af09061112048c001025a0c4422b859d166602445f384951cc601ac1bc823f271902d6092806705a9003e03383a500d500060148129001e05fc0cd80f501b6067400081ef036a06340ac810703561acc09385a7016905660ce817f0262087417081590eb6001c13687e1157a336c4858b790ace04142cd841a820f003c0ce80db01ea07bc0da818d020e066a094c00f01be05fc07a80db033a04a409882e1043a084c2ab86890cda1e143f28abc8253066c000800f01b6037c35281270b4e05fc07a81cf03de0734003818b003a018455e8aff11d6239447888a310722cf43e281290dd61e0c7a484f701460b940e241cd81ea05fc0e781cd0319073e0ce83bf036905660ce84db0425041e000810702b107361c581cb808a0024045846e836f166c1c58397097a0ef4071807a836b0b8c00283e510b223dc3c38f970f0a155c37587d70556072c0e681d4835f472c076419b801e030a0a5cbdb046102ee38c84b707ee1e12028c6f50b5d003e014800f01762a1c5068001151a052c028935921ca2a24121857911da239445c8b3d0d8a357c258838b0335014605d8051035e23541e641af8d7602ec0288a67151a003c5438a0d000214c41e6805596f2303455e84d911a62cf45ec8ce102e214e443188650dee01542e7405181764404546800f150e28342b0805126b2439454482430af223b447288f111722cf43e286c502e2357c375815d89ee1e9a028c001017644040a58a8d001e2a1c028885911ee05c4375856107160e5c3ef83b5001245ba028c6bb000202ec0a58a0d126e2de45d98005181a2af451b84d900a2288c1a48be502820a1c005414b94fa02ee05d800f178104de1d286fb0855033e15d8389054902ee01486a3001e000454980bb11aa1d946db838b01c60ce205dc00f141e0f2449d80010a622de40028c3f1e122af46068a39151e1ba437985c90c2e0114004842b0266050466483b5025e) (q (ReplayFast.packedGroup 6 0xef409287908123083495e407f8c9a146c1cd807f076a32dc09288ef00d501965da864d0a4602442918bb50c9a03c40248929170e032c477806b024a025403283b481e304245da80f1002212747d386f917ce1c0c2a740f1a07a0e6c04382090275039e1ca9384814b0b5c3a586290e99028e126864d17ce492410240a18c9a146c1cd807f012323bc12a407f8c9a0ed41de8125270901f65da804100fa0044106849d0aa22f9c7688395012901f628d839b00fa122c12a407d822a0ed40928be680cb0e6c26640418c9a0e5c57c8041094601940958045094e0e5438b86f9025d0196326811b08650106020864d15f20e5c2638caf002204ac02282a5072a09548928be71f6901061c5859b014900ce0198a15147e001446a80410c6a29ba020c033142a28fc00288d50046017c2638a511dde278a019c02300be00043308033122e280402091cd07ca0194298810904761d946c288d511be21145bc87c5239e026426c861680cb0f945038917140a34442c48f831b0a235446988df108a2d1c5bc87c500ca0264005406580a62cf401d8a07122e28142878d11119a04fc0b582230c6e01363878784808328040008561098e272c1ed876511a6237c59e8ac70f8a010413e815b239a4a0c1f2841705561f7a020ca011a3a27fc1f88f6f093500ce019802300024734026823b0eca361446a88d3174a1ba45bc8bb3000a2cf402991cf166228c451689cf0e5e387c67083ed037e309c18680410eb2119c25b404da39a000408481ed0eca23545d980050f5601f448f8a2f146201fc51d403380be008c0008397098e00cc650817b0b0a08e402e838b19120ed2019c64d072e131c13e893d01f616142cd85830eca00cc24088d5176600144e781b1161100ce0ac807a8047017c000806500660e3c011819d01ea05fc06f8101009a0414293838302620bf4039818b000e00743218abd11d623b4472822511722cf41728c6d19c22f643c280a304a20f7c13b83a9076204941ee407385fa193c37c8009029e3d0c11780111e2e0954022404d804607bc06f817f01ea00cc02f80010ac20e5c026818b000e00743218abd00e223b442c88f711721bac3c287830d8a0fb40ae407196f222d43ba86c50b921072011c03300ca017c000866100462a4c5308947142a0f240388a6f09ce135c2c48f831842361446a88df0b9217345d987c501222a5c32186f10e663b143cd87ef10220b94173807308da20cc63d816d01e2305435581d081231ba433086bb0c9e053c0ba8f4300160e141c3801104ee02641ce806b07be2d5c09d4071942a017c03888d520aa278a038ca1516f2303402ac0c91745008e019806500be008c48b8a05141e0154503850f0b123e0c46a88d311be2d1c5bc8b3d00a61f1409f816b02e2088c13b83cb04aa361437880991422072c5c040558046283c0328a050066017c000804d1fd2284407986430ac2245c46a88db11a62de445a88ab167a0f9c0b887850f0630b41f787a70d5613dc27c86c50d9a2eac39981a312b9008e032800100aa008c038893b151e296c53483c900ff34442c48f831b0a23544698ba50de22de4466879f0e5d01c633080710bc20f2446a88db11a6237c5d28b4716f22ecc45a88ab167a1f14164837d157a303437587e709b2024438580e71abe1ccc40d825f091e12443558817103a20bc40580a1031e0aa2038c92714a629742f083c911aa234c46f8b79167a1f1455e8c0d01ce2f640b88ce109b201e430b882f027a1aac154402380aa019402f802312762a3c52d83c900e2292c7cf859311aa30846c28b470b9a1ccc4ee81ff0872223a038c90711aa2de40648c0c8047017c02a8033071e019400086610206008c038839711aa236c46988dd174a2de45d988b511562cf45d7837d047239946108abd02e21cbc2e485cb077a12c404886430e16039c6af881b0d9a19e403f409193be002c1438c148047000402f80650066015408183970ac2148c2d0802320aa1aac1e480e313be27242e4839504aa1c2c04f8af517ce0b6c0f283df07d60fb41f787a70e9a1a0c4e684f11a42363439b82c508960bf41aa81db01f1008e02f85a1000201940198055020615841c784c311aa2de41be88df0f8a234c59e88db115622d45d98ba5242e0f2455e81710dd6008c3ef87a701221e0427b84f90c86039c40d807f0d99040e8688a5d079235441cb85230b42027c1f584c31435027e081809e80ab00cc032805f0002193c37c814f009a3d0c008805514d2296c2c48c210b92011202ac05f000200cc02680650df2193c7a1805500da047c3b240558cc21aec37c80550c9e3d0c094811f0281015652980550bc1047e0a78011073a047a0a0cf83120504a629186f9029e4184008839d03da1d9408fc8d516f230342e4821a80ab015446a404d8df200243278397076a0a942e4839504aa0e1c0978267060a1c240bc83b107660f7c04f403380ca074c032803301ea037c080804d031902762e4806e809b001447b8859077e0b8c0ce81990f5e0f9466786eb08322e7438981f0806700cc03291cd009a245c5028a0f1402281c28783e50b123e0c4228d8511a6237c59e87c5186e0264085404d809a001408f404da39a43ac51c891f146228bc68885891f0601343d88d8511aa234c46f8ba50b9a1ea4143828317662cf43e2809d182a) (ReplayFast.packedGroup 6 0x156096800b021200b44b9876511aa2de498580010caa1c5c5ed8b851a023a2410a847520fe020424c84930ab5014638b83f50df232640d9869f09260a12016d08d12b1002e014800a805740a4000401b939e1644518400b80020144016802b00162a4c4a38a3f14c2006c5158ca10d5627f427a8a9700aa1f1c4f140558c860ba41dc88d511a621145bc88311d8a2b1c62a83910a52376440d81a30f59006e1dc8a61128e2a4c199801b152e190c02a84e714de3e0c2c48f7511aa236c4698d8505de2de445580530192206c40a889504ae11b44198c7b02da17b403b84fb0d1e1aac100405593c61f1c46a8b7900aa2e0a00dc001152613d400d80ce801700b4039809f1472296c512800b151e028453484bf1b9234442c480ef0e1a1c3c078803b1971028604f8a39077200b452d8073194200ac2b08397014a239442b88d324a210647cf87650b92062452585851fcd002e000809f147201cc51282e9005a296c65080510cc21aec27a89f700162cf456380a5160e2e740b7400b947224ec472885724a2032462a8c410015027e0398ca1005a027c05080ad11a61782050c00100e6027c016805109ea02cc3848b0711f231fc5d28141014102ce00086f90c9e064c17d875e813f01cc650802b005a15841cb809f0d5202b4472885711a61d9406388f701660c2c1838ff1143229048e882e924f502ce65085a10a4603941dc80b31705039651787c7139d031e5838f490e2634dc06340ad967a2b1c5838f490d124a1c2388a26813f00040158073194200b4028864f0df213d404f88f918fe2e9405087650d56165c4e4409f872e15845838da5173a1c2438981930dc21b7c3d383850712056c008826b04c20954232806a80e700b40288073147246fc52d83b9127604544ee8a8f0b2e1f1c6c288d311be03c459e87c510361e14375871880e70004016809f0d5201cc036933b255e039a039c6ab013e00ac0168051003601cc4f789ed13d247cc24440738002006c0f38c4f2696413434181ed07664e5c60f85c905a9006e00085230c9e1be40398c99066e045c33e844b00d6078406980ad01ca0044108801a813f00ac0168051022a1aa4355809f04724cec073cff1167e1d9204fc001022a0e5c2d0852300ba0a3c1a289e913f247cc1dc83e5013d00ae542812d005a014453f811b01ce1aac4f98ca114fe04b402880b10eca23544698b79167a2cac5838f490dd2000438484f517122d4451392870e92194486f802a823700044b9876511aa234c5bc8b3d165646ec37487090e162a0432784f50461039e53f802d00a2045435589f3011b00040f38c4f26964134341910302a64e5c2f182d4805b014408d802d2256000408d8051005a023411d876511a62b1c59e80f30c1213d465087fb160e3d249af9287144e039c4ef411b950a014453f811b1942463407a845712e632643b288d3167a496a08dc00100a21824096811b12e61d944698b3d23761c2438581631501046e02880f5019d0456327809882232d4400041038cca000207cc2c9124d03d60008cb3088e0cb2079c0cf17d5028652d8d23244902362cd8397011a0e2c72d85590af608ac243409999ce0002028d3b10142014454383cd22de24dc51b88d511a6237c0788b79167a1f1489f8c551e920264005c4d90015014605086a3127628e48df8a69077203cc52d85891f062e846c288d311be03c40288b3d0f8a1b0420b40f3877229a449d853113ba0ce442a8c1f1b0a03c437a86f30c2d03c61f2884481cf215456491ca81a300042d382ca8197055c3bb40c98b9a0f0a059c0b30831031652d859713b9029651c8a2507e20ba459e8ac702223dbc5ce80a4815f02bc071839517e102868cb80a1019228dc52c83b91b6e03144ed40c9a32e02843518a3914b60ee46db89dd018b165c0648c1e815f168449e84bd00ba332423b8473230603e2046c59b071602342ac40a587f21e9a051c00103c607642ed82ac8143465c1c580e31b6d025627e82ab0f4d02361cb893d01a102261d28ef880ff0c240004073871a1bfc25940658bca01c202fcabb08f617ec3a34033811a1a6a011c04501160042000c0010532130200dc6f919921d32000c029000100365f38d8700d500161fe800c8003017c00080230c9a00cc0ce80f502fe00140208065020a03b41ce87b5026201cc00d4005804600cc07a818d000a05fc076805f00fe02840008095011223dc171819d0c9a0f9466785570e1206fc3018696814303d40c6800510860674050859b0f5e0402050c93d00ba23240984095831a042408084c702fe0dcc076407f806603d40c6800511ee21641df82e302fe0674000802300be01fc04a85c90716040412d819907ca1bac7cb8dab0f5e42243eb8bee812b008c5da803301ea0014421817f0002193402f80ed012a04c4744801101ea001442180010c9a146c57c839b020a472c0988699155202bc34b8215058611fc09188ef03d62c2a04ac52d187101fe5da818d000a210c0bf864d177a041483480c480670004011864d00be00cc032839d025601fc02282a50716039a03fc12b073a02240008523008a0e341ca825517ce0a9403f804901fe24a4266407f85b60794283904280cb2ed4032807f07160e5412a8be701420294008407f80ca012c5da80410c9a01fc0088e8902ce024406580a3076a))) (q (q (ReplayFast.packedGroup 6 0x247a1823102f20aec36d82a48213335c00040f7967a29a452d8a8f0a4e26bc07b401384aa004a077cb3d1b8a1ac44f389f913de4a6c0778574820f2cf45138a1d119a33843ea401380020bdc00940fd8dd203fc12140138012004a05dcb3d1432290c5268d45119a02ea011c00105ee4ac400482550027004c0118385086903c61cb83bc81cf01145da8144819f22f43b2402b8002002c00480cf0002002c00482f70056184c7c88b9b173e104415281810db61b741c386d7015a04ba067c26f188e19747df86fb035900ae000800b07663efc28f800b00121bec1c2842b0e920a942e487090bca2bd2005c029001600ac03140ad904e0002046cbb512fd00ae015800b011a4a2404fc00100a241e45dc8c8703023fe4254408d8056002c9448077832a0002015c00b00c6027c000808d05ea002c1ab8077203a1a8c354828d0a4602b40158c4f09ea079c9a5910311e6448c0a9806b076e082c16d828b190e1cda056c37b13b502ae00085a70596177410381d903520b6c123408d811a027e944800a811b01dc005824f000213d4046407780020964005406d813e02b2023c0010b4e148c61982fb057e033407e827480770284059401b887e18dc201400b805201dc00d80cf001600ec055806d0eca36144698ac7008e1d9446a8b79003631542a640c9800233ec6f5912501e1011e000805f0c9a020c4678aa303ce32845f391251612011c04b8bb50aa23f2c74781f318c102ae00d8b2b240e303a01dc00100ee006c067800b19f601ec02f864d0dd2233c6f5912501ce01b43b288d511a620c459e8ac701e232840838947147e2a5c5308a2b00760ee437782e918a60e4c0558b79019102ae24880aa820f00046f588cf0c9a1e143848f57217a0b447c2821881e3017c12a8e1f1bd61934166829a80db067c03640e7825a2ffc29240e5846a0002067c001001601dc326801b00be01ec65b806b01b2019c2ae855908a216143b288d516f2033c0f081191c3e0ecc19040cf80020bec09180bd10d60b0c346898b03064ef205cc001072e322c23e82fb0b060e1c29d40a98a4e042a052ce81072101ee02f83f5166a140a03bc0770036029403d824316f202a43bb40a580ee090c00d80a504763614054c3b90949029603b82430036002c25283b91b0a16140e08b7b07160e5c2aa80a90a42117203bc01b03ea002c38b80290caa006c5ed8151081600d402d806d00ee1d944698b3d1b4a179405c40738e2e195405c405b80021c5c32a88751d1e32bc0bb907705f60aec7f083ad0afa061c05e83b50c4e053201ac0010e2e00d45f886fd01b2019c2ae8939200e10a459a87ca806b000401a87170caa1b7c37081931da20bec21387cb010208341488b34806b1b4c000401f85fe000200dc0290002007c291800b00e6029400d805b0dd208dc02481b91b0a0ecc0678d3701ca00045f389290069033e000805b0dd2002c05282370eca234c56380731b0a3f2c650835b09b6318202dc0010016029411b876511a62b1c59e8073003606e4024801f01fe148c263805b063a19345c3805f12523ef46d2806b04aa048c2f2886b0585017e000864d2531016e1218d851a6e016c910401b80020294039801f0016033c374801b046e1d946c288d511a60ecc69b8fcb16f22cf4563877501ca00042e48ca100be2a8c630831d089607cc3c382fb207a179413c8881272e0b0a00dc001019e1ba405280731942002c34286bb06b6054411b801b0eca361458388d31f962b1c63082b5051235142318a52819f0004052800b119e033c12182371b0a34dc072c0010016029411b876511a62b1c039801f098e016c18e40cf803e148c00580c78a0e0b6c38b865517da1b82052c00b003e01cc05280b38002148c2d38c3305f60e2c2ee80d10aaa06a40ee81b90152114c0e38fbb073a0a5c70740ad8002169c2ee8bf101fd029600580a1003d006e47c88f7174a2de43b28c550035028600085230b4e30cc17d838b015215642ee80d1073a201405181a904122ed40de82db0526081204fc0010a46169c61982fb0e2e05dc06880810bb64dd4817850680e7000400f85230016014402480730c9a0e0494c8b871252043c5a1806b099a025e12a839d03f901ce000800b003e015411b876511aa2de4250803d0486361469b805b18aa28fa02dc76511aa2d1c07c88d316f2315459e8a2f146228dc670929b0ae900f60008b85042a19540878d0108ea00f402882f5073a0eb407f83b5017a05545f8405580a2169c02483610b4e148c1c580a901a20e7465840518002083c1bf805a803f00a4000800b00aa328400f807312e61d9446a88d311be2d1c5bc8b3d0f8a03e45958a350dd201dc32688cf25322e1c028806b150a2a040998b9d0772206c51086eb017501de4b9876511aa2de459586e9146a237c3e28ca1025a002c98587170e960b3c6e640738002007c02a800b08f60d6c039864d177a1a7438481f3046e28843b288d3167a2b1c5838c2f147d01ce985810711d5007e02a801f12e61d944698ac70ff9007e000800b0212015415f801f01fa025c13a4055800204b4005805512e61d9446a88d316f22cf459586e900e64c2c32680831bd64a6495a8a850926154c8dd40738caa1c5c0a5405580020154096800b08f60d6c11b876511aa2de49858b2b0c9a2a9c37488cb03ed) (ReplayFast.packedGroup 6 0x5dc732843f0062305c01187c711a62cf446a8b79020e02ec1f586af0f0a2a2402e8a668063002c002817701cd005e0158243000a003c0c3821f0d0a1234028806327b6033c6c288d511a623742e483b3028622845bc8b3d158e2ebc732803100a6172c1e58059087e005c44d88b10d6e00cc54b8a2b09ce18f43258fad004a009c33940339cca2b1c59e810707d61f043c28b9d00f200cc2f580b7096d01e64ef89d500bb338438c405380c6001434289d314c229745298197143601346708c3504e22e7403c82eb103100e60318005030e4f6c46e8baf1cca234c0298b3d11aa2de46c28a8514422a044ec8a6519c203ac1e58a5701ba1db43ea4031800a0144005831f08f60034095808d02c900ae002800b02a2004c5ed8431025a00aa011c0d713b5003e002800b0046000400780630062033c4b980a1047500c600580050046003c0318243000214c42e48031009608ec9ed8d8511ba0ecc0a183cb175e0034732812b024a00e430b84cf00d60b6c0d68209026d00e6002800b0046003c006812b176a00040a4812d02420ebc4b1860f0a1a365463e842705b609ca018c063000a002c0a480a1025a25cc6c283b3001a04ac5da80310ab2052c0a6855d093e08f43a84031800a002c0d281c0801b05247c88157173e0ed2002c029011e017428280f3251200140058149018a035401c800d037a02f40f6876511aa2d1c5bc80bf0eea053408c86e9006210f40b2400d801605841c6800c817f002c0a480bf272e152c018843703350356084800a818b002c07980050292172401c8013016200340a68119006204940b28be7087900362918049001605840a2800d0e062bbc097843d256a187409d40b180164e5c016813f0019023e002811f00ba002c058808f018a062406a838d02c205b47e2819a81ab047c005814901aa05349cb802c81ab002c0d7811f02c205043818b0b022219440b282d4818b001402e80b1011e002c0d7811f0292148c006814d03364e5c7c8815705aa097412a873709150036005814502820032058c00b014706440c18651272e042a047c005035e01740588a8106c62a12040c45701c201a606c819917ce040a02ec005011e002a002c02900ba093c00282631b6e4ec43b288d511a623745bc8b3d00a62ebc732919700ca090c0dd8d850b92038c0ef8527119a05ac03486a315120f2c3ea406980ba093c3b288d3167a4ec40028263232e23545bc8065037617246db80e303be149c029816b11ba2ebc73280f680cb004c005405d800a4bac35180c4800b00a41278db70016008c121800500ba465c29185a700ca4f6c6c288d511a60ecc5bc8b3d037607142e486a31526485c2f280d5005901961a086a3067101766db800b1f42045c0bc81490046090c127800502f625cc6c283b30296036403584cf0eca23545bc81bb028605bc08d808111a62cf40ef8405029e4ec403285e50c1e338415b86a309e24a6c65c4005804636dc7d0800b0b3a00148cb8523031e0d1c0d480a300d205b4040800b028a2b14644805c800b16740058149022e00140bc817b1c9600440968519214a14443a482210e0d042e0da814117ce06bc08541b98106193438b838119320b4434b41b38c9a06bc37c8013025a08ca0a7c3a507460ef205ec14919ca439c328828f02ca02f40698be7021606cc0a784148217067c0888bf905a9002637c864f1e8606bc00480130216150415d82a509be0582099c11f037221f45f380d902d9023e0e0808f03320386099855c809b0fb40264013802605140a480090626004a044c14908b500b60a48f91009e0ed2007c1170132339407083a502c10006005800f034207040168b2d0112195c0b08000837f3dfc3624177872e03c40228d1f176a05dc09d4099813206840d2865702ca0e9a060c59b16f6063c06080a3041219640bb8bfd03ae09245c985db0e821d0c316413782ca083404380108047002c0118136836f04ac81e855121f611d40b2400f829207040df81a10cae05940074065a1ca090c5438a8d151243a40328d5e830b038c1dd4137829204dc0048161030a264c0db41c5950e2a342768a8882f7176c055402380160524011817b026e00240b0806b07560364033927682670e94033816d026601aa007c181001e0f020e0c1490ebd00062858000837f0ca400041bd880e0002041c083000100c601880008373113400041b7852a00020dacc4f000106ce1b280008363090400040c1818200020d7c4f50001023e0478000835b0d9c00041a5900a00020d1c3590001068618d800082330464000419f910e00020cdc37100010666223800081a7034c0004081810200020cac2fb00010386070800083230d14000418f8bba00020c4ccfb0001061e11b8000830b184c000407f919e0002012c07f0049060e9a5800083030dac000417ba56200020bcd2c7000105d691a800082e748340004171a29a00020b7d1b7000105b6899800082cf2ee40004163a0f200020b0cfbf0001057e03f82f282bb36740004159991a00020abcb9b00010556551800081b30364000415385ea00020a7c32300010536197800082970cac000414985ee00020a2c3d3000105061ea8000827f0c9c000413d864a0002099c1e9000104be0f080008253078c000411f83ce000208dc1d90001045e1bf80008217000409682f70c9e)) (q (ReplayFast.packedGroup 6 0x4a6c3bb81bb01361e7c1d985c909e20d2c0ab8045132606dc10b80108037000400280070316040429380db01d20f947ec88eb11da2394478870d10f6094c59e87c51e8e008400d40198002003c00a800b0356002406d803d0a01002e014800900a2083c00581170096092c12a80e6802b0004004800f01b6131c0938353000200640318029043a04c40078009098e012c2b080ed02fe00ac0c58007005a06340bb85c904aa06ec92c812905b623ac472870f049231fc59e87df03e60052016c001005205fc85488851fa23f640b48094805700a400480130816016a00cc001001e002426381270052036c1a980010012059c0b1807701f600641174023800204c4014810502fe002434286bb0026063408e83b900461ba48548c551fa23f640b488e50bce112442682b10721008e004871700e608b4027401f80020014136818b0202149c06d81bb24b226ec475870f0e1a17a41cc84e0802f00040bf805d09d100360148001002e0874098817f0012003465b805f00d601a432680670aba11440ca84cb003e001c05a818d023a0cd44728c54803f0024006801d836601ea00bc00902b200360148001001e005c06d8009003a008c01d812700960d4c0008009003a00ec1c58045176a004c003802b001a046c213814721f50036000821d02fe007c0b2800c805700241c5808700220b6410680910492154409e84290ab9007e1d98161121617940a7813a803b007c0e081a10132069432b83a500ce05940c0806a802f0004002817f01da036c298818d001e005c0d583b906ee0074098811d00560414424884316f220c462a929b1706352437981390c2d00ae000813107ca0ee4004859b008e391c5bc883118aa03a45c183910dd21c5c2e48251007d007600080db002e06ac004800f00aa140200bc001001e06340768009001604c400b81051092210c5bc80e900da00d200bc009019a166c5bd804b032a0302005c00900ee027a004c0290002002c0bf80df0012041400b802d0202149c01b818b000e0074017802b024e028c242402f80020014321810102920e3c0bf8131043a13a492c8e4d11ee172c2e682eb16f222d43bb86c707660f2c128843f054231f2015c0010016002400b802d006e062c003817f003a037c321800f033e00bc01883df07f61e14027802a806305840ab8125272e05cc035402f8a461c0c1c68455087a342c7d98dad027500b600080170016037c09981ab010204d2004c001001605fc06f80170012062c321802d017a087401780c2805b0004005801701be04cc01681aa802f00040c68017000205fc0c683e50772002c06f864f0df206bc08a81ab026225ec08e822703f62c8c421870910620292016c6ad01ea049a005c00101be05fc06d80310066002c01b818b000e007400781050202149c31d80ed03da222c3d88039005a14e201cc0010202149c3d880070316036c31d88530072010c0dd88eb11da21ec45c81bf18e1010e00285cb0b9a117a01cc001000e062c06d863b25360f2c47688e500c222e459e827b0d8a357c2688056805b0a8c1f6804f005900de0008013018500ce00080df01b6100400080050a62002c06f80db0c7605fc00780130716062c003801d006608742749259213223dc2698b792536032a019c001022e02ac1ff40318002003c2b0800b0292037c06d863b02fe0e5c009802f0316001c00e83df043a0fbc1f68071114e23dc6af87a709f22eac35381f30356045c1a6402f8002037c1cb80130316001c00e802d9e9200ae03888f6801700040218001031a037c06d863b02fe002c08080ed005604c40168319020900b6000818d002e037c06d800f07fe0004291803701c500ae00080db00160404007818d002e00ac08281ed005a17940198075009600bc2e48b8317963312017c11701160ef41da8387005e00c436a8010806700042918033006f172412a825b0dfa0b6c63a4033822e054c04583bd076a0e1c017803106a20042018c11702fa0a7c1d6402d8002001408280df0c7605fc6d58fd11f9e23e437a86f30b9a145c112843f1d4e0bc417780368057000408b80df001e063400b817f0ac202bc02581b1005600b42e4825504b61bf409482db0e121c44389824503261e9c105896b02b6103a016c0af072e03c403783b5070e048c5f8402b8002003c0c68017015e05fc7e88fcf0dd20272005c001031a005c005800e80470e2c2cd8184802f00040bf8007003a3f62007c0010185002e1c580df01b6057406883fe800b0674000c0050002002c0a48c8a800300a400781f5000a0b4c00b82430002061c13292891b0a1d9406782bd0766235446985c90286131c5a38b79167a03e401180ef0796299c544804d0151008e002800b00461964044812b021d008e002800b008a00b42a1810e8003003c00b81f5000a002c000809901660af2000c005002e000400792890b920e2c4b980ce802f003c03282bc801f00140058149001e193402f811f00fe04cc0d78b0b0e0605040b69397002e02146b54017801e0014326811f1616002c03f870302da04cc9cb8141035e017c00b90c302e9005e005800f000a01fc3748083023e1c0c0b681490c9a2c2c0b88155035e04cc22580d3063e02c401c400f805200140078187001600ac1218017021a008c1bd87c7019e361446e85c90862172c2e683cb175e) (ReplayFast.packedGroup 5 0x5200040068101000a0414293800f0006002402f864d04aa002c0938587002204c40098007002a052402284cb01da01f407581bd0036355200ac0010026001c0c58011043a00340808005020a149c0bf818d023a0ee462a8fd911d623943f0884d0d860e42009c009003a000a008c00302b20022005c0010006002402f800f04aa00340808005020a149c3268b8700d6002c098806301da03940758011000e006c3bb8c55076606340928031008a05d412e81a28023003c00180090df206bc07f400b8006002402f864d170e01ac007800d010606e40878b43012e044c44080490f91001600280010262158400780090006010405c8063031a001c0164005801a002400180050312003c0a9808304fa03ec2fd88f501920eb40568be6800b003c26380088007000406d800d02020024014817f001e03b40c38015020a149c0018131043a018c0758005024e002c0c5800704da007c46b85cb0b9a0bb417583530002003408085270012087c00d801880170004093802306a500160008005002a04140768003026203ac0318029043a05fc0068009030e0404293888b001e036c0058011031a004c0c5826d11ae0bb4175801b0066005c38c855f11f242642128ede8037000410e813102fe23ac4728c7f0a2e2cf419d856f0a3a13a200cc00102024a6c0198025004e1f0c00b401191ce472a005c001001e148c00486e9040603f400980c68007000400a800f001606ac0fc8001000a00640c580ed001e005400581ab06ee00a40bf800d0012061c08081050a4e222c06d80210882000c00888eb11ca23c443d8b3d0f8a3d1c3c28c4105810046000800d005205fc0048187002a041407681010a4e222c007800b03560ddc00c801b031a148c01084371f6611e41178475000e1ddc0dd83b30b92055c02280928007000400780150016148c0048021086e3ecc23080db001a040421d801904da001c0c581050a4e00a40c380ed02fe0fb400888eb11da239428b87e1117226bc2b5856f0f02000c0d386c680430004002800d005205fc0048187002a041407681010a4e222c007800b03560ddc00c801b04da001c0c5833301b600ac017803311d623c443d87c51e8e0084620843e8067001494d83e7013610fa017c00102021c643c288f9114621ec3f086730a8e029c0e1815e8057000400c826d000e003c00a800b035603b4014817f001a00240c38101020a149c44580db07da004447588e5114621ec4d7867318e214e40e480428023000400283df001a00a40bf8009030e005408280ed0202149c445800f001606ac1bb801900360634003818b01b6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h45 h48 h52 h58 h59 h61 h62 h64 h76 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z4049,Z919,Z919⟩,Z1575,Z2419⟩,⟨⟨(R u71 Z308 71),Z3716,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),(R Z4142 u48 48),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,(R Z2592 u122 122)⟩,⟨⟨(R Z524 u76 76),Z3896,(R Z524 u76 76),(R Z524 u76 76)⟩,(R u121 Z1258 121),(R u71 Z1991 71),Z2786⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R Z2221 u123 123),Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3521,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,(R Z4069 u48 48),Z952,Z952⟩,(R u1 Z1644 1),Z2469⟩,⟨⟨Z368,Z3776,Z368,Z368⟩,Z1105,Z1838,(R Z2646 u123 123)⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1306,(R u120 Z2051 120),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z802 1),Z3991,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2254,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z991,Z4102,Z991,Z991⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,(R u71 Z1148 71),Z1886,Z2707⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1353,Z2135,(R u120 Z2894 120)⟩,⟨⟨Z847,Z4009,Z847,Z847⟩,(R u62 Z1490 62),(R (R Z2325 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3619,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,Z1746,Z2541⟩,⟨⟨(R Z473 u76 76),Z3866,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u57 Z1220 57),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1381 32),Z2170,Z3052⟩,⟨⟨Z880,(R Z4029 u76 76),Z880,Z880⟩,(R u32 Z1535 32),(R Z2380 u126 126),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3470,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,(R Z4054 u45 45),Z928,Z928⟩,(R Z1581 u96 96),Z2424⟩,⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1797,(R u52 Z2601 52)⟩,⟨⟨Z548,Z3900,Z548,Z548⟩,Z1269,(R u71 Z1999 71),Z2806⟩,⟨⟨Z739,Z3977,Z739,Z739⟩,(R (R Z1424 u76 76) u96 96),Z2226,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z958 52),Z4074,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u65 Z1670 65),Z2475⟩,⟨⟨(R u1 Z377 1),Z3787,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),(R Z1848 u116 116),(R u52 Z2655 52)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,(R Z1317 u122 122),(R u57 Z2072 57),Z2843⟩,⟨⟨(R u1 Z811 1),Z3995,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1476 u125 125),Z2261,Z3318⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3578,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1000 u116 116),Z4106,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1721,(R u57 Z2505 57)⟩,⟨⟨Z434,Z3835,Z434,Z434⟩,(R u71 Z1155 71),Z1895,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,(R Z2142 u58 58),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z858,(R Z4015 u76 76),Z858,Z858⟩,(R u62 (R u32 Z1494 32) 62),Z2329,Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,Z1752,Z2551⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u7 Z701 7),Z3957,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1385,Z2188,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z889,Z4034,Z889,Z889⟩,(R u32 Z1540 32),Z2401,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z4058,Z935,Z935⟩,(R Z1585 u96 96),Z2432⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1821,Z2632⟩,⟨⟨Z553,(R Z3904 u76 76),Z553,Z553⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2823⟩,⟨⟨Z769,Z3981,Z769,Z769⟩,(R Z1450 u61 61),Z2233,Z3257⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨Z972,Z4080,Z972,Z972⟩,(R u65 Z1682 65),Z2484⟩,⟨⟨(R u65 Z396 65),Z3800,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),Z1852,(R u52 Z2662 52)⟩,⟨⟨(R Z628 u69 69),(R Z3922 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),Z2117,Z2847⟩,⟨⟨(R u65 Z828 65),(R Z3999 u48 48),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R Z2273 u76 76),Z3322⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3593,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4112,Z1004,Z1004⟩,Z1727,(R u121 Z2522 121)⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,(R u32 Z1168 32),(R u6 Z1912 6),Z2730⟩,⟨⟨(R u70 Z674 70),(R Z3943 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1372 u123 123),Z2158,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z868,(R Z4020 u76 76),Z868,Z868⟩,(R u62 Z1500 62),Z2356,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),(R (R Z4132 u45 45) u48 48),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,Z2560⟩,⟨⟨Z495,Z3879,Z495,Z495⟩,(R u57 Z1235 57),Z1958,(R u62 Z2762 62)⟩,⟨⟨Z709,(R Z3961 u45 45),Z709,Z709⟩,Z1389,(R Z2195 u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z897,(R Z4039 u45 45),Z897,Z897⟩,Z1547,Z2410,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z4065,Z945,Z945⟩,(R (R u32 Z1610 32) u64 64),Z2464⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1830,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3908,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,Z1297,(R u120 Z2043 120),(R u120 Z2834 120)⟩,⟨⟨Z792,Z3985,Z792,Z792⟩,Z1456,Z2243,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4084,Z982,Z982⟩,Z1695,Z2488⟩,⟨⟨(R u65 Z408 65),Z3806,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),Z1880,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1346 u59 59),Z2124,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z835 65),Z4003,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u62 (R u32 Z1485 32) 62),Z2306,Z3327⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3615,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4116,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,(R u121 Z2529 121)⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,(R u120 Z1196 120),(R u6 Z1925 6),Z2739⟩,⟨⟨Z682,Z3947,Z682,Z682⟩,(R u32 Z1376 32),(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z873,(R (R Z4024 u48 48) u76 76),Z873,Z873⟩,(R (R Z1530 u96 96) u126 126),Z2362,Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3708,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),(R Z4137 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,Z2586⟩,⟨⟨Z516,Z3883,Z516,Z516⟩,(R u121 Z1251 121),(R u7 Z1976 7),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1393 32),Z2214,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,Z1553,Z2414,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z4051,Z921,Z921⟩,Z1576,Z2420⟩,⟨⟨(R u71 Z309 71),Z3718,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),(R Z4144 u48 48),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z525 u76 76),Z3897,(R Z525 u76 76),(R Z525 u76 76)⟩,(R u121 Z1260 121),(R u71 Z1993 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1410,(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3522,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4070,Z954,Z954⟩,(R u1 Z1647 1),Z2472⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1840,(R u52 Z2649 52)⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,Z1307,(R u120 Z2054 120),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z804 1),Z3992,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2255,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z994,Z4103,Z994,Z994⟩,Z1715,(R u57 Z2499 57)⟩,⟨⟨Z425,Z3824,Z425,Z425⟩,(R u71 Z1150 71),Z1889,Z2713⟩,⟨⟨(R u6 Z653 6),Z3933,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1354,(R Z2138 u58 58),(R u120 Z2895 120)⟩,⟨⟨Z849,Z4010,Z849,Z849⟩,(R u62 Z1491 62),(R Z2326 u125 125),Z3337⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3620,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,(R Z4123 u45 45),Z1035,Z1035⟩,Z1748,(R u52 Z2545 52)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1382 32),Z2171,(R u52 Z3072 52)⟩,⟨⟨Z882,(R Z4031 u76 76),Z882,Z882⟩,(R u32 Z1537 32),(R Z2381 u126 126),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z4055 u48 48),Z929,Z929⟩,(R Z1582 u96 96),Z2425⟩,⟨⟨(R u71 Z313 71),Z3724,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z4150,Z1079,Z1079⟩,Z1798,Z2606⟩,⟨⟨Z550,Z3901,Z550,Z550⟩,Z1277,(R u71 Z2000 71),Z2817⟩,⟨⟨(R u32 Z745 32),Z3978,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1426 u76 76) u96 96),Z2227,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3546,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z960 52),Z4076,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u65 Z1673 65),Z2478⟩,⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R Z1849 u116 116),(R u52 Z2656 52)⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,(R Z1318 u122 122),(R u57 Z2074 57),Z2844⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2263,Z3319⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3579,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1001 u116 116),Z4107,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1722,(R u57 Z2506 57)⟩,⟨⟨Z437,Z3837,Z437,Z437⟩,(R u71 Z1156 71),(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R Z2143 u58 58),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z860,(R Z4016 u76 76),Z860,Z860⟩,(R u62 (R u32 Z1496 32) 62),(R u62 Z2346 62),Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,Z1754,(R u52 Z2553 52)⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,(R u57 Z1231 57),(R u70 Z1950 70),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1386 32),(R Z2191 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z892,Z4036,Z892,Z892⟩,(R u32 Z1541 32),(R (R Z2404 u45 45) u48 48),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z4060,Z937,Z937⟩,(R u32 Z1590 32),Z2433⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,Z2633⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,(R Z1294 u58 58),Z2005,Z2824⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3982,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R Z1451 u61 61),Z2237,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3555,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z4081 u45 45),Z978,Z978⟩,(R u65 Z1685 65),Z2485⟩,⟨⟨(R u65 Z399 65),Z3801,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),Z1864,(R u52 Z2663 52)⟩,⟨⟨Z633,(R Z3923 u48 48),Z633,Z633⟩,Z1322,Z2118,Z2849⟩,⟨⟨(R u65 Z830 65),(R Z4000 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R Z2274 u76 76),Z3323⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3596,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,Z1730,(R u121 Z2523 121)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,(R u32 Z1174 32),(R u6 Z1914 6),Z2732⟩,⟨⟨(R u70 Z676 70),(R Z3944 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),Z2161,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z870,(R Z4021 u76 76),Z870,Z870⟩,Z1512,Z2357,Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3670,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),(R Z4133 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,Z1237,(R u7 Z1967 7),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z714 71),(R Z3962 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1390,(R Z2196 u59 59),(R u62 Z3178 62)⟩,⟨⟨Z898,(R Z4040 u48 48),Z898,Z898⟩,Z1549,Z2411,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4066,Z947,Z947⟩,(R (R u32 Z1612 32) u64 64),Z2466⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),Z1832,(R Z2643 u116 116)⟩,⟨⟨Z607,Z3909,Z607,Z607⟩,Z1300,(R u120 Z2045 120),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z795 1),Z3986,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2250,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,Z4085,Z985,Z985⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z411 65),Z3811,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),Z1881,Z2700⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1347 u59 59),Z2128,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z837 65),Z4004,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,Z2311,Z3328⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3616,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4117,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1741,(R u121 Z2531 121)⟩,⟨⟨(R Z468 u76 76),Z3862,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u120 Z1202 120),(R u70 Z1935 70),Z2742⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,Z1378,(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z875,(R Z4025 u76 76),Z875,Z875⟩,(R (R Z1531 u96 96) u126 126),Z2366,Z3382⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3710,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),(R Z4139 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1780,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,(R u121 Z1252 121),(R u7 Z1977 7),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1394 32),(R (R Z2217 u105 105) u123 123),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z907,Z4045,Z907,Z907⟩,Z1571,Z2415,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z4052,Z925,Z925⟩,Z1578,Z2421⟩,⟨⟨(R u71 Z310 71),Z3719,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),(R Z4146 u48 48),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,Z2594⟩,⟨⟨Z528,Z3898,Z528,Z528⟩,(R u121 Z1261 121),(R u71 Z1994 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z732 71),Z3973,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2223,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z955 52),Z4071,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1653 1),Z2473⟩,⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),Z1843,(R u52 Z2650 52)⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,Z1309,Z2059,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z806 1),Z3993,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,Z2257,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨Z998,(R Z4104 u45 45),Z998,Z998⟩,Z1716,(R u57 Z2502 57)⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,(R u71 Z1152 71),Z1890,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1356,(R Z2140 u58 58),(R u120 Z2900 120)⟩,⟨⟨Z854,Z4013,Z854,Z854⟩,(R u32 Z1492 32),(R (R Z2327 u105 105) u125 125),Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3623,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,(R Z4124 u48 48),Z1037,Z1037⟩,Z1749,Z2547⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,Z2177,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z884,Z4032,Z884,Z884⟩,(R u32 Z1538 32),Z2382,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4056,Z931,Z931⟩,(R Z1583 u96 96),Z2427⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3742,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,Z2607⟩,⟨⟨Z551,Z3902,Z551,Z551⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2820⟩,⟨⟨(R u32 Z751 32),(R Z3979 u76 76),(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1427 u76 76) u96 96),Z2231,Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3548,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z964 52),Z4078,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1676 65),Z2482⟩,⟨⟨(R u1 Z382 1),Z3793,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),(R Z1850 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,(R Z1319 u122 122),(R u57 Z2078 57),Z2845⟩,⟨⟨(R u65 Z824 65),(R Z3997 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),Z2266,Z3320⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3589,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1002 u116 116),Z4108,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1724,(R u121 Z2516 121)⟩,⟨⟨Z440,Z3840,Z440,Z440⟩,Z1158,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3941,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),Z2154,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z863,(R Z4017 u76 76),Z863,Z863⟩,(R u62 (R u32 Z1497 32) 62),(R u62 Z2348 62),Z3353⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3656,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4129,Z1045,Z1045⟩,Z1760,(R u52 Z2554 52)⟩,⟨⟨Z490,Z3877,Z490,Z490⟩,(R u57 Z1232 57),(R u70 Z1951 70),Z2760⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1387 32),(R Z2193 u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z894,Z4037,Z894,Z894⟩,(R u32 Z1543 32),(R (R Z2406 u45 45) u48 48),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z4062,Z939,Z939⟩,(R u32 Z1601 32),Z2434⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3750,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1827,Z2639⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,(R Z1295 u58 58),Z2011,(R Z2829 u56 56)⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3983,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,(R Z1452 u61 61),Z2238,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,(R Z4082 u48 48),Z979,Z979⟩,(R Z1687 u105 105),Z2486⟩,⟨⟨(R u65 Z402 65),Z3803,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R (R Z1874 u5 5) u45 45),(R u52 Z2667 52)⟩,⟨⟨(R u6 Z635 6),(R Z3924 u48 48),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1344 u59 59),Z2121,Z2850⟩,⟨⟨(R u65 Z832 65),Z4001,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1482 32),(R Z2275 u76 76),Z3324⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,(R Z4114 u45 45),Z1019,Z1019⟩,Z1731,(R u121 Z2525 121)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,(R Z1186 u56 56),(R u6 Z1923 6),Z2733⟩,⟨⟨(R u70 Z677 70),Z3945,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1374 u123 123),(R (R Z2164 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z871,(R Z4022 u76 76),Z871,Z871⟩,Z1513,Z2359,Z3376⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3689,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),(R Z4134 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,Z2573⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R u121 Z1246 121),(R u7 Z1968 7),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z717 71),(R Z3963 u48 48),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1391,Z2201,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z900,Z4041,Z900,Z900⟩,Z1550,Z2412,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z4067,Z950,Z950⟩,(R (R u32 Z1613 32) u64 64),Z2467⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1834,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1301,Z2048,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z798 1),Z3987,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,Z2251,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,Z4087,Z988,Z988⟩,Z1704,(R u57 Z2493 57)⟩,⟨⟨(R Z417 u105 105),Z3816,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),Z1883,Z2701⟩,⟨⟨(R u6 Z648 6),Z3928,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1349,Z2130,(R u120 Z2889 120)⟩,⟨⟨Z840,Z4005,Z840,Z840⟩,Z1487,Z2317,Z3331⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3617,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4118,Z1031,Z1031⟩,Z1742,(R u121 Z2532 121)⟩,⟨⟨(R Z469 u76 76),Z3863,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1210 u96 96),(R u70 Z1938 70),Z2745⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1379,(R (R Z2168 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z876,(R Z4026 u76 76),Z876,Z876⟩,(R (R Z1533 u96 96) u126 126),Z2368,Z3384⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3713,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),(R Z4140 u48 48),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z521 u76 76),Z3886,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u121 Z1255 121),(R u7 Z1978 7),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,(R (R Z2219 u105 105) u123 123),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z913,Z4047,Z913,Z913⟩,Z1572,Z2416,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z4053,Z926,Z926⟩,Z1579,Z2422⟩,⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1795,(R u52 Z2597 52)⟩,⟨⟨Z540,Z3899,Z540,Z540⟩,Z1263,(R u71 Z1997 71),(R Z2804 u126 126)⟩,⟨⟨Z735,Z3974,Z735,Z735⟩,(R (R Z1422 u76 76) u96 96),Z2225,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3531,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4072,Z957,Z957⟩,Z1661,Z2474⟩,⟨⟨(R u1 Z376 1),Z3786,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R Z1846 u116 116),(R u52 Z2651 52)⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1312,(R u57 Z2067 57),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z809 1),Z3994,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1475,Z2260,Z3317⟩⟩,⟨⟨⟨Z164,Z3577,Z164,Z164⟩,⟨(R Z999 u116 116),(R Z4105 u48 48),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1720,(R u57 Z2503 57)⟩,⟨⟨Z433,Z3833,Z433,Z433⟩,(R u71 Z1153 71),Z1892,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1359,(R Z2141 u58 58),(R u120 Z2901 120)⟩,⟨⟨Z856,Z4014,Z856,Z856⟩,(R u32 Z1493 32),(R (R Z2328 u105 105) u125 125),Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,Z1751,Z2548⟩,⟨⟨Z480,Z3874,Z480,Z480⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3956,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,Z2183,Z3097⟩,⟨⟨Z886,Z4033,Z886,Z886⟩,(R u32 Z1539 32),Z2399,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4057,Z933,Z933⟩,(R Z1584 u96 96),Z2430⟩,⟨⟨Z315,Z3743,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,(R Z2620 u59 59)⟩,⟨⟨Z552,(R Z3903 u76 76),Z552,Z552⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2821⟩,⟨⟨(R Z761 u48 48),(R Z3980 u76 76),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1428,Z2232,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z970 52),Z4079,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u65 Z1679 65),Z2483⟩,⟨⟨(R u1 Z386 1),Z3795,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),(R Z1851 u116 116),(R u52 Z2661 52)⟩,⟨⟨(R Z627 u69 69),(R Z3921 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R u57 Z2080 57),Z2846⟩,⟨⟨(R u65 Z826 65),(R Z3998 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R Z2271 u76 76),Z3321⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3591,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1003 u116 116),Z4110,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨Z443,Z3841,Z443,Z443⟩,Z1163,Z1905,Z2729⟩,⟨⟨(R u70 Z673 70),Z3942,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),Z2156,(R u120 Z2909 120)⟩,⟨⟨Z866,(R Z4018 u76 76),Z866,Z866⟩,(R u62 Z1499 62),(R (R Z2351 u45 45) u48 48),Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,Z1763,(R u52 Z2557 52)⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,(R u57 Z1234 57),Z1952,(R u62 Z2761 62)⟩,⟨⟨(R u7 Z706 7),Z3960,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1388 32),(R Z2194 u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z896,Z4038,Z896,Z896⟩,(R u32 Z1544 32),Z2409,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4063,Z942,Z942⟩,(R (R u32 Z1609 32) u64 64),Z2462⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3754,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3907,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1296,(R (R Z2035 u48 48) u56 56),(R u120 Z2833 120)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3984,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,(R Z1453 u61 61),Z2239,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4083,Z980,Z980⟩,Z1693,Z2487⟩,⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R (R Z1876 u5 5) u45 45),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1345 u59 59),Z2122,Z2858⟩,⟨⟨(R u65 Z834 65),Z4002,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1483 32),Z2304,Z3325⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3614,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,(R Z4115 u48 48),Z1022,Z1022⟩,Z1733,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,(R u120 Z1193 120),(R u6 Z1924 6),Z2736⟩,⟨⟨(R u70 Z679 70),Z3946,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R Z2165 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z872,(R (R Z4023 u45 45) u76 76),Z872,Z872⟩,(R (R Z1529 u96 96) u126 126),Z2360,Z3378⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3707,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,(R Z4135 u45 45),Z1057,Z1057⟩,Z1777,Z2577⟩,⟨⟨Z513,Z3882,Z513,Z513⟩,(R u121 Z1249 121),(R u7 Z1973 7),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z720 71),(R Z3964 u48 48),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1392 32),Z2203,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z902,Z4042,Z902,Z902⟩,Z1552,Z2413,Z3434⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z951,(R Z4068 u45 45),Z951,Z951⟩,Z1640,Z2468⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),Z1836,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1303,(R u120 Z2049 120),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z800 1),Z3988,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,Z2252,Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,Z4089,Z989,Z989⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,(R u71 Z1146 71),Z1884,Z2704⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1350,Z2132,(R u120 Z2893 120)⟩,⟨⟨Z845,Z4006,Z845,Z845⟩,(R u62 Z1488 62),(R (R Z2323 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3618,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,Z1744,Z2537⟩,⟨⟨(R Z471 u76 76),Z3864,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1216,(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3950,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1380 32),(R Z2169 u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z878,(R Z4027 u76 76),Z878,Z878⟩,Z1534,(R Z2379 u126 126),Z3385⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3715,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),(R Z4141 u48 48),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z522 u76 76),Z3895,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u121 Z1257 121),(R u71 Z1988 71),Z2785⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨⟨Z916,Z4048,Z916,Z916⟩,Z1573,Z2418,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458773 ok2458773)
