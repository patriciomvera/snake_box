import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (lf 3020251173) (lf 13758980293) (lf 136905372803241)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 120960776315028) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 121510733455565) (lf 3129438))) (node (node (node (lf 73733) (lf 3506473) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (lf 40136939708425) (lf 131407277777095)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 122060287959238) (lf 62129722695729)) (node (node (lf 123705863954589) (lf 12080021521) (lf 123705863954589) (lf 123705863954589)) (lf 21475328032) (lf 6376087583) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 128657222615126) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 119310502109321) (lf 62129454243881)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 12396716465226540220432) (lf 13429734148748914294828)) (node (node (lf 120407194820755) (lf 14362386518) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 136904298930389) (lf 8892402629997261095088)) (node (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 15101321433) (lf 3178765))) (node (node (node (lf 1679493) (lf 3473729) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 128658162139236) (lf 58827831861283) (lf 58827831861283)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 84023517546408279781031942) (lf 3342703) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 797232803100295312) (lf 6107586627) (lf 9298240007368016167084)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 2072811)) (node (node (lf 125905424130211) (lf 109963242962996) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 7181459523) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195173) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118210990497987) (lf 127558718357668)) (node (node (lf 1712273) (lf 3178833) (lf 1712273) (lf 1712273)) (lf 7315267629) (lf 14832738501) (lf 8855486620552901755048)) (node (node (lf 1261025489527685140) (lf 3187075) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387137825643986964) (lf 1761367) (lf 132507192058063)) (node (node (lf 10671579287) (lf 1835143) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913260) (lf 139103322218709) (lf 16980582641))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 16913072200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12101532526851584983048) (lf 130857454854310)) (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (lf 3288719403) (lf 16040730831) (lf 15906726059)) (node (node (lf 50029859676187) (lf 10200743941) (lf 50029859676187) (lf 50029859676187)) (lf 1396146124410372118) (lf 122060220711062) (lf 13577312605488510795824)) (node (node (lf 1008894837821505680) (lf 1835153) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1597507) (lf 123710025195735) (lf 3293443))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 15034171482) (lf 101716168335497) (lf 101716168335497)) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 2214830107) (lf 1835141) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 136903762026649) (lf 203416228479026)) (node (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 55530505183301) (lf 15101305041) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 118208171548823) (lf 3457393) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 51132995510293) (lf 62129856929895)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 14832853195) (lf 1925307)) (node (node (lf 99517413531813) (lf 15033860148) (lf 99517413531813) (lf 99517413531813)) (lf 8412634141899923931268) (lf 57731139264549) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 128655343566906) (lf 100616656707747) (lf 100616656707747)) (lf 127008023060679) (lf 61029942616163)) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 5436465227) (lf 1925227)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 52232641372183) (lf 1080995317913796814)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 9298167940976811344076) (lf 138555110064352))) (node (node (node (lf 73735) (lf 3244337) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 125358553464916) (lf 26940786663433) (lf 26940786663433)) (lf 128106595147973) (lf 130857387475110)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468971) (lf 14966972615) (lf 62129722712141)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 119311441764505) (lf 132507192107217)) (node (node (lf 3422855203) (lf 16107315312) (lf 3422855203) (lf 3422855203)) (lf 97322144410151951708749891) (lf 123710025162911) (lf 3449251))) (node (node (node (lf 237573) (lf 3391803) (lf 237573) (lf 237573)) (node (lf 128105521160357) (lf 16913219674) (lf 128105521160357) (lf 128105521160357)) (lf 1663051) (lf 66527500738601)) (node (node (lf 47830433718291) (lf 3391851) (lf 47830433718291) (lf 47830433718291)) (lf 7583703087) (lf 8855446076609772716176) (lf 139104396091621)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 833265998702641304) (lf 136903761928345) (lf 3080313)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 8302034753247350751392) (lf 3244303))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 131957099724906) (lf 129205167022243) (lf 129205167022243)) (lf 7315497035) (lf 128108608430249)) (node (node (lf 118209782145171) (lf 3424627) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 1302559) (lf 12214919222) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 1810525) (lf 2072797)) (node (node (lf 6641602578041397330052) (lf 131953475846196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630279) (lf 57731139018789) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 116561655005256) (lf 127005875314855) (lf 127005875314855)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 5302214727) (lf 61030076801067)) (node (node (lf 119307280490633) (lf 3506559) (lf 119307280490633) (lf 119307280490633)) (lf 103366442524820) (lf 1540282755446259734) (lf 1076488969238724782)) (node (node (lf 2214846493) (lf 16643981319) (lf 2214846493) (lf 2214846493)) (lf 105015844126878) (lf 1826911) (lf 16644964576))) (node (node (node (lf 1122439) (lf 3391797) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929636) (lf 16913170516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 1712209) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 136903762043081) (lf 16175177961)) (node (node (lf 6644097059) (lf 2064529) (lf 6644097059) (lf 6644097059)) (lf 111063963566275) (lf 1008928926708973726) (lf 3383707))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 16107962480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12175256455500821782594) (lf 62129453998121)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (lf 7583703081) (lf 5704933395) (lf 139104396091565)) (node (node (lf 6241624093) (lf 16643981317) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 52233044189211) (lf 16712016057)) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111747289283) (lf 6778806307) (lf 3178773))) (node (node (node (lf 927837191354318982) (lf 3408201) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 16913399920) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3959840787) (lf 119311307415701) (lf 7449960527)) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (lf 4094074909) (lf 123709890978005) (lf 16980484285)) (node (node (lf 1368103) (lf 15033876534) (lf 1368103) (lf 1368103)) (lf 56630151028807) (lf 13134550210374361710628) (lf 3522845))))) (node (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 16912924726) (lf 56628540153895) (lf 56628540153895)) (lf 98531217785703672605851654) (lf 128108474179749)) (node (node (lf 1187977) (lf 3195211) (lf 1187977) (lf 1187977)) (lf 4094009387) (lf 14832738507) (lf 132506789159081)) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 139103053766869) (lf 25636487262))) (node (node (node (lf 172037) (lf 3522857) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 128656283091016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535120453641) (lf 131407277777063)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 14027448523) (lf 13355929156955920744490)) (node (node (lf 7969822190145161576584) (lf 139269) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170427993702438) (lf 122060287959190) (lf 62129722499121)) (node (node (lf 123705863954585) (lf 12215001142) (lf 123705863954585) (lf 123705863954585)) (lf 175925887369248) (lf 6376054863) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 131955757547606) (lf 101716168335525) (lf 101716168335525)) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 123709085573321) (lf 132507057873125)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 123709622493337) (lf 811091)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 55530505150531) (lf 15101321425) (lf 3195149))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 131956697071716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 87421443301523) (lf 3375473) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328720) (lf 6107586579) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 1414163272303001626) (lf 12765561280206010400794) (lf 2072795)) (node (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (lf 125908377215173) (lf 7181459491) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 15033909306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007083520195) (lf 129757741613220)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 15906480325) (lf 9150634525732254580904)) (node (node (lf 1261021641035644936) (lf 3219847) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136010772) (lf 52232641470535) (lf 132507192058031)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913244) (lf 123709890928797) (lf 16980582625))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 12101532530700077023240) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 10201636888) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 123709622509781) (lf 13577312605488242360368)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 4765294659) (lf 123710025195727) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 128657491050586) (lf 128105521160359) (lf 128105521160359)) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 132506252353737) (lf 139104127639781)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 136904298930377) (lf 2039929)) (node (node (lf 55528088969251) (lf 102265856147496) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 15101304993) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3227973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 131956831289446) (lf 129204227498147) (lf 129204227498147)) (lf 1679437) (lf 132506789404841)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 1531274456545771588) (lf 7584211051)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 14967070923) (lf 1794235)) (node (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 8412670170696942895236) (lf 59930162520101) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 131953878499386) (lf 127004935774371) (lf 127004935774371)) (lf 118211393151171) (lf 61029808365607)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 5436465223) (lf 61030211084363)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 1540282755446358086) (lf 1080995317913796782)) (node (node (lf 14966841503) (lf 15704580202) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 9298167940976811344028) (lf 16913465584))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 128657088397396) (lf 57727649128487) (lf 57727649128487)) (lf 110514274869385) (lf 1908841)) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468967) (lf 16040714439) (lf 62129722712109)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 123709622509769) (lf 16175194345)) (node (node (lf 6644080675) (lf 16643981329) (lf 6644080675) (lf 6644080675)) (lf 13356277955) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 630789) (lf 3440955) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 15302656100) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 3457387) (lf 30238650343447) (lf 30238650343447)) (lf 3288703017) (lf 5839167571) (lf 132507057823949)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 1116994424628740264) (lf 9150562459341049888920) (lf 25233924200)) (node (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342723) (lf 6913040483) (lf 3260687))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 136355146301546) (lf 837765199746654370) (lf 837765199746654370)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 118209782210711) (lf 3473779) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 1531274456545656852) (lf 7584210991)) (node (node (lf 2214846491) (lf 12482723847) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 51133398294605) (lf 2072765)) (node (node (lf 8412490009117514285188) (lf 136351522422836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 47833655337027) (lf 59930162274341) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 117661166649416) (lf 100617059360931) (lf 100617059360931)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 6375989323) (lf 61030076604459)) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (lf 101167217803412) (lf 12617996332616565440534) (lf 1974385)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 4094042145) (lf 6376087639) (lf 138555110064352))) (node (node (node (lf 1237127) (lf 3424565) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 119861129461846) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 102814874558611) (lf 14227767301) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 119311441666201) (lf 16175177937)) (node (node (lf 3422904355) (lf 98966247473176) (lf 3422904355) (lf 3422904355)) (lf 1613893) (lf 1008928926708908190) (lf 3178761))) (node (node (node (lf 9887797121271134814212) (lf 3375425) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 16644833400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (lf 91882494582086001678942224) (lf 6107619411) (lf 139104127590605)) (node (node (lf 85837127663781805736280084) (lf 16644087928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 52232909905947) (lf 16711884985)) (node (node (lf 88255274414894044026257412) (lf 16912810024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907840311491) (lf 7181492323) (lf 3227925))) (node (node (node (lf 139273) (lf 3457353) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 16913465464) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 7896026205551489900678) (lf 3375481) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 92484965266054652776169490) (lf 121510330671253) (lf 7449960495)) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (lf 11658617006051033448476) (lf 123709890977997) (lf 16980353213)) (node (node (lf 30239321546787) (lf 125356540198966) (lf 30239321546787) (lf 30239321546787)) (lf 56630687899719) (lf 13134568224772871192612) (lf 3490079))))) (node (node (node (node (node (lf 548883) (lf 3457315) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 109963645616186) (lf 56628540137507) (lf 56628540137507)) (lf 98531217821735768226848774) (lf 129757943210180)) (node (node (lf 1319057) (lf 3293515) (lf 1319057) (lf 1319057)) (lf 3288703013) (lf 14027432133) (lf 136904835670185)) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674136125476) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 121510733455517) (lf 25636487262))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 131954818023496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12101532530700077023300) (lf 128108608413863)) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 14027448519) (lf 13355938164155175485482)) (node (node (lf 7969822190145161560200) (lf 1089553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170427993702422) (lf 118761685827734) (lf 13577312605488510992464)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 21475229728) (lf 6376054815) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 136353804124246) (lf 92919941079177) (lf 92919941079177)) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 136903762026697) (lf 811059)) (node (node (lf 93469629776035) (lf 136349643374616) (lf 93469629776035) (lf 93469629776035)) (lf 55531042021443) (lf 15101321377) (lf 3244301))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 136354743648356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 3408241) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026295952) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 2072763)) (node (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 1876069) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 15906611405) (lf 9150666052579047833768)) (node (node (lf 1261025489527685128) (lf 3416479) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916265447589) (lf 52232641470487) (lf 131407411994831)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 1135011022429847708) (lf 139103053717709) (lf 16980517089))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (lf 12101532530700077006856) (lf 127558852591782)) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 14966972619) (lf 1941613)) (node (node (lf 50031738740763) (lf 11275378728) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 119311441764553) (lf 13577312604388730732592)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 5033730115) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 131956025983066) (lf 128104447402121) (lf 128104447402121)) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 1237015) (lf 3178857) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 8855378520966094717072) (lf 130307900350669)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 123709622395033) (lf 25233924200)) (node (node (lf 55528894275619) (lf 109962437656616) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 15101272273) (lf 3162383))) (node (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 136354877866086) (lf 102816082649251) (lf 102816082649251)) (lf 5436448843) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 1531274456545771540) (lf 7584211047)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 4094124085) (lf 14967070875) (lf 138554170359994)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172895966150788) (lf 55531981545509) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 136351925076026) (lf 100617059377319) (lf 100617059377319)) (lf 127008023044291) (lf 61029808136231)) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 6376005711) (lf 61030211084331)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 1540282755446358038) (lf 1080995317913600174)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015844192430) (lf 9298154428528259072156) (lf 16913465568))) (node (node (node (lf 319495) (lf 3227955) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 119311039013063) (lf 62129454243941)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 11142328842871013457958) (lf 16040845519) (lf 59930565189709)) (node (node (lf 87421711769747) (lf 12483338298) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168982) (lf 136904298930391) (lf 16175194321)) (node (node (lf 2886000675) (lf 16644186232) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 122610245099679) (lf 3514795))) (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 15436873830) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 47830836387863) (lf 3178861) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672361) (lf 6107603027) (lf 132507057823917)) (node (node (lf 4093878293) (lf 16107044869) (lf 4093878293) (lf 4093878293)) (lf 1116994424628740248) (lf 9150593986187708924056) (lf 25233924200)) (node (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853827) (lf 7181475939) (lf 3293455))) (node (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 16913350762) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6241787981) (lf 132506789388489)) (node (node (lf 6715326495144419672198) (lf 3506547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 121510599237829) (lf 7449960551)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 51133398294557) (lf 16980484285)) (node (node (lf 8412526040113556504708) (lf 16912908340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56629748359235) (lf 13134568226422340206660) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 15034024008) (lf 127005338427555) (lf 127005338427555)) (lf 8486466154191170060422) (lf 13208364209916567142438)) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 6375989319) (lf 58830516477995)) (node (node (lf 6789122479188201341064) (lf 57349) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366241058964) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 2214830105) (lf 2064391) (lf 2214830105) (lf 2214830105)) (lf 175925887369248) (lf 52232909938719) (lf 3162371))) (node (node (node (lf 1368199) (lf 3473717) (lf 1368199) (lf 1368199)) (node (lf 10920940888539839889416) (lf 15034138710) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 114912455598217) (lf 66528037642343)) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 62127843418185) (lf 13429734148749316948012)) (node (node (lf 120407060603027) (lf 14228168788) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 136903762043033) (lf 16175145169)) (node (node (lf 87650737709102135901454371) (lf 15033630744) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734143692867) (lf 1008928926440472734) (lf 3211529))) (node (node (node (lf 1286277) (lf 3408193) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 2064608) (lf 58827831877675) (lf 58827831877675)) (lf 12175328519692063703115) (lf 108807751456828358694338600)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849705) (lf 5839151171) (lf 139104127590573)) (node (node (lf 10805813403) (lf 2064389) (lf 10805813403) (lf 10805813403)) (lf 33539064487979) (lf 50033349713947) (lf 136904835801273)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182403) (lf 6913024067) (lf 3162391))) (node (node (node (lf 270353) (lf 3490121) (lf 270353) (lf 270353)) (lf 1417261) (lf 7315628109) (lf 128108474212521)) (node (node (lf 7896026205551422750854) (lf 3408249) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 120960776315076) (lf 7449927759)) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 139103322218715) (lf 25636487262)) (node (node (lf 56627600613411) (lf 128655075131446) (lf 56627600613411) (lf 56627600613411)) (lf 56630687883331) (lf 13134568226422339960868) (lf 3522847))))) (node (node (node (node (node (lf 548899) (lf 3178789) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 116560715481146) (lf 56628540203047) (lf 56628540203047)) (lf 98531217821735768159698950) (lf 129757943210148)) (node (node (lf 1450129) (lf 3342667) (lf 1450129) (lf 1450129)) (lf 4094042157) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136125460) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 14966595743) (lf 1835015) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 123709890928845) (lf 25636487262))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 136352864600136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12101424440460528091144) (lf 130857454854342)) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 14966989007) (lf 16040960235)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 170427993604118) (lf 999917878962077846) (lf 13577312605488510992432)) (node (node (lf 725166411895472272) (lf 1835025) (lf 725166411895472272) (lf 725166411895472272)) (lf 175925887369248) (lf 12913148743045081579550) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 16913186902) (lf 128104447402149) (lf 128104447402149)) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 1286173) (lf 1835013) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 119311307448473) (lf 679987)) (node (node (lf 1351717) (lf 16912678936) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 15101305049) (lf 3260685))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (node (lf 96218878664867) (lf 16913301604) (lf 96218878664867) (lf 96218878664867)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 1080961228892078224) (lf 46734814781461) (lf 1957999)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 1414162721943142426) (lf 14967087323) (lf 1925339)) (node (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 59930430972003) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 126456320278586) (lf 96218610196643) (lf 96218610196643)) (lf 127007486189767) (lf 1892455)) (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 1695823) (lf 9150666052578913616040)) (node (node (lf 1261025489527668744) (lf 3359103) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916265447573) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 1135011022027194524) (lf 139103053717661) (lf 16712081633))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 15034122324) (lf 22542605918217) (lf 22542605918217)) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 16040714443) (lf 62129722712165)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 136903762043093) (lf 16175194349)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 123710025162959) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 30238247673875) (lf 3359083) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 136904298930329) (lf 25233924200)) (node (node (lf 29140078370853) (lf 15033761832) (lf 29140078370853) (lf 29140078370853)) (lf 97926090784102505085681668) (lf 15101272225) (lf 3211535))) (node (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 16913317990) (lf 129204361715875) (lf 129204361715875)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 118208171532435) (lf 3391859) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 12214255623) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 999920078253801626) (lf 2072813)) (node (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172896167501956) (lf 59930430971941) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 16912957498) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 13208364209916567371846)) (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 7449747535) (lf 59930565173291)) (node (node (lf 101715094446217) (lf 3473791) (lf 101715094446217) (lf 101715094446217)) (lf 103366442524836) (lf 1540278906820018198) (lf 1080995317645164718)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 105015844192414) (lf 9298167940976408625308) (lf 16913400032))) (node (node (node (lf 581639) (lf 3375413) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (lf 128107668906183) (lf 66527500755045)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 102815008792731) (lf 13422362629) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 123709622509721) (lf 132507191877809)) (node (node (lf 3422871587) (lf 2064401) (lf 3422871587) (lf 3422871587)) (lf 13624729795) (lf 1008928926708973774) (lf 3547567))) (node (node (node (lf 630813) (lf 3277117) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 15705309290) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 47832447000599) (lf 3244397) (lf 47832447000599) (lf 47832447000599)) (lf 7583703085) (lf 5704933443) (lf 139104396091597)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 1116994424628641944) (lf 1794139) (lf 16712016089)) (node (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125907571876035) (lf 6778806339) (lf 3326223))) (node (node (node (lf 1695919) (lf 3375433) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 136355548954736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 6375612447) (lf 13422362631) (lf 6375612447) (lf 6375612447)) (lf 4094074925) (lf 1567303803656044572) (lf 16980484317)) (node (node (lf 8412526040113757855876) (lf 102266795671606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 47834058006599) (lf 13134568226422340206628) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 13208364209366475784230)) (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (lf 12684992677) (lf 7449731143) (lf 13355938164705535475786)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 122609976533143) (lf 62129856716849)) (node (node (lf 10625473221738958618640) (lf 2064519) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 21475328048) (lf 6376087631) (lf 3187075))) (node (node (node (lf 1630343) (lf 3506485) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929608) (lf 125358687682646) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 12396576851988690042896) (lf 13429720636300764741676)) (node (node (lf 102815008776339) (lf 14362001413) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 123709622493385) (lf 16175145137)) (node (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 55530236715075) (lf 15101321437) (lf 3227913))) (node (node (node (lf 1417349) (lf 3440961) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 5839151123) (lf 9298240007368016167116)) (node (node (lf 10537361557) (lf 2064517) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 12765570287955625001034) (lf 136904768684216)) (node (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 117111747322053) (lf 6913024035) (lf 3211543))) (node (node (node (lf 401425) (lf 3539273) (lf 401425) (lf 401425)) (lf 3288703019) (lf 14027432139) (lf 136905372803273)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 990910679573102740) (lf 7449927727)) (node (node (lf 10551960966121102983190) (lf 14362001415) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 103916399665309) (lf 123709890977949) (lf 3129454)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (lf 56630687948871) (lf 130307766132933) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fae1a0831697d318dc3a64be78ca21d325f2c0c306392f8e1df83f308512f8626b84d915352f7e3a98bdd952a0c925edc5d50d6a0f342fa4bd981420c6a5ebc6e70c4d2f562ea86af0c9217d2054c19d015204223d0c90b0f411f0e3e1806a97a70a2c5e8c285073d2f3e1f88516979b035c28b4bcb81b62f2617483248d4b1a94350847108b12f1e37a877e978b1bd430c4bc381520c1a5a9c0ad16a52f061b683a0977f03342944bbd83f218625ddc2eb06da0c123e0c7c100b52ee63278bb7879617d25dac2ef0f3d2a7658e85f48f3f1e7c54e4bb387f6144a5d8c905164213b25d7c0ad060d2c6e1e585f5163613aa46fc06b0e021f5445788de91032424440438b876a12041f643898716018c1c44bad843209625d5c487090a18125d4c70b043a18a25d3ca650e36192c53e8411144d24fe20b893e974b12241f34ba3882a2e8c31385290e161c2407980789747006c20a86270c5a1c2c1114a1b9746287429a8a1a974714e42a58a3c974312241f64b37966e2e844e6864d143d2e8632c864b13a12cde59b8a62969f18244a54b37944a194c4eb4b2d881e189a57dc5310a49253610883369287245447f874c90f723ac43d493f8e12189a49dc1f90c6124de2e281229247162448ec3e30a0d225e58a88fc8f6b225c3a787b5120922ee0fc8628913f07e419b489b85b20e7a448cae50a25210e480889e8fdb244444d47b985b209023d9c8c111691ebe45d877f0f66245a3d3c1ed0cee181a36bc38507061b5a24bc3fb0c2d000657d8959169e0002213c1ed0cee1b0c303400195f62564421893f019a014c491802700460084000891d0ea223ec47e8903120a1ee43d787b30f6a243c448887b0fda043c0ba80e1128e1f743f0879f0f4e22243e88b2d129a2cdc49d89430a66170449b852907e2109c24b8ba10981125e24a84968daf1b5c0344ba1804e00841f88411174a24da421cafb01a603344ac893f004e008c3a888fb11fa1ee43d78843121e22444a38ba10a5624ec2778b430e8e2e8a5d2c65508512e8e491891d0efe1e0419184a10b4e0acc3ebc8b10f5b01ac3d687d6974325643a888fd0f5e224447d87b9121e24fc4a38943166e24ea5cfc74709dd2e761d9841a97371bf43be4b9986821d7a5cbc6d300d12e56483823d10471edc411481d920220725c9c78117232c2445a4b8f83260b141cc4b8d87c6181236cc6d70db12e2e3768b898ba6185a5c3c5d30c352e162e986ed0c6a18625c1c2190c512e0645b881a96ff10443134b7d84322c8a5bdc2c500f12de641c885c892f125c3be4839921a20e24a1cb4312862dde2d48522916f243445b46d98db201a25baca9310312dce4828b7191661fb25b7ca870dda2b5a5b6c6ed0efd2dae20885268c3f1bd430f4b6987be13f25b3c8431222216a47fc7b111fd1fc641689090fe12d9647f890110bd2d8e3428b1296c31e04250877e8f9f01ac09987cf0fe7242c3f94b5f95ba1d425aec6f10ef92d6e47d8b598b362b6a5abc02700462d4a5aac3e500d12d4e26984ee96a30d0419a4b4f8ea223ec3dc890f0f02166c4a1876312b9207e3d9881e969b0f6427e4b4b8dba01a25a4cb09106d2d1e297875e95632ac44874b4584320cda5a1c02700462b4a5a0ca93106d2cfe3d788c2966f2cdc4a34b3d8b32148a59dc5990f0d2bbe577823c967316d42944b2d924624743a888fb0f72243c3c0877f09422cb259bc52b0a462cd62cc87809667210c3dc8b3191f61d42597c345066d2cb637f806a90831edc4204b2b90721ebc47e875096532c2c3a84b2795ae1d42592c75311fa243441c830896470cf419b4b218f6a225a58fc3f10a492c762778b1b917623ac44a4b19912e22cc41f4b1790f22c56486889096270d2c3af4b11955220f2587c5db0dea185a586c3f10a512c2e47d8b099222243a583c8c111f52c162fc8b03955e1d4a580c8ff1202239a57fc87b11d6240a57ec95915f7251c3c5895c95f320e43d7885d073d205647c881495ef0db41b0484f8f72213a57ac513093e1df2579c41115a12bbe577881e95e310a4410887d8f6a21f2577c7b312061d52576cad5106d2bae1ff85130942185a574c51315cf1e1c572c89f12022452571c4110c5921ce47c887295c30fc43164adf8eaa2b7647d8adb8f72243c3c04ad98eaa2b5e47d8ad58f72243c3bf4ad389aa13ba568c52d0a492b3e3a98aad955a20e2566c341066d2b2e208866d0c59230648888c095930f2c2fc4ac78ba617da562c4d50e912b0e297852295830ba448789150f721ec441b885b108e0c1c1d0810106492afe1548262957b1824303848b0daa01a255dc6090c0e122c1f34ab789662ada55cc5d50d5e1a82467c911119d2ade1648078956b17543524ab38dd22952558c91110312abe45b8aad921a23f2555c849118f23ac4634aa98f6622ea553c0d706492a96101832295471ebc44884ec953300240ea8a988f871f3c3d1c05b0f461f0a550c6e90c312a7e3cf80a7153b1e740044a9b80122a6602d879d12121f0254bc75306462a5647d8a939222210a548c6490bed2a3e2088520840f08141038a8d801201ac3d0890b0f9d2a2e3e7806a951303ac2924a878c7a1d3a542c2190c592a0e324874e9503030c2814a7f83da182253eca7d14ca29b431a8a7694fb29f452f863d14c529f631b864914d5) (ReplayFast.packedGroup 6 0x1bc00e406d80da007201fc03f003900f601e801c807300e400e407180e2007201dc03b0039016e42c805a80132164004480f90b2203a035c8af00d51ea645787a8910722bc44247c791ba1f1a3d5c8dd0f550bee47c82fa8f4b23e43d2480b91f2202a3f0c8f90fc11f6e47c87da8f7f23e43df4867921622a2432c90b1105209648588249013242c4044811921220423eec9090fb91fe648087f890ab24344774851921a229a41ac90d10a11f5648887d490572444452417f90ca05fa0adc86502b5201643288548fdf21943f743b191660ec23e5c8b30f951ff645988a2856b23ac15a41bd91d606f23a4c8f70e911fee47a87488ff323c43a447d591da1d223e9c8f30e910ec643383b085f720d417d42b590560ad20dec805037905fe3fe817e8f971fec0bf415b8ff2056a035c7d500d51f1e3e9806a80b71f2c02d47c58f8a016a3d5c7c700b500263d580088f531ea400447a58f4a0022608c65318211ece2e987b2963718e458d4ba3802a2e8a103c035040d31b600a8c6c8f3b00943ce4b078ba62c1a36bc6d10dad187e2ed861e993300fc64c4ca18cc63282613c34f19612e9631d8c2681bf00cc06f42db80fe0b6a0cfc07d033d02ce01180b283b700940ed41d7804a075a0ecc02503b1038601980e0841700d41054209806a0822106c0350419100601b8400880f00dc2034405806e1012201c03708050f4601383d0879f009c1e744bf810212fa022c0210089010e01080428983020426040478042011a058c02301612e8633c8c1e810f021c66c4b9d807e2e72268c02f1749133e0178ba0883300fc20c441d807e107220dc03f08350fae01783ea809f00e4027408981121342266c089099d0b9e04484cc818f00ac06340c980560322065c02b01950b8604382e085cb021c17241a7810e0b9a042c085034d012e01c804a809b00e40264abf84fe2afa55bc03f156d03d601d80f481ef00ec07b40fb807603ea07cc03b01f1088e01e822281fb00ec07e43e7805e0f9a171c08705c507de01681f6835302140d44227807a089a114c03d0451089601e822487db00bc1f643e9805e0fa21f7c02f07dd07d601681f483e700b40f941f1805a07c2659c02b196532162408c84871700bc1c54cdb8cf61d7a5e7cbcf0c5d1e762e985dd0bbe00240ec879d1212201a66cc29105c5335e033838e99ab243c3bf4cd38c5a07e4668c323199f305c3bf4ccd876618b2469c8eb11a5332e2088533088933261228448998f01240924ae183f22b8241dc9011075234648688d08d930f8430646c78d8e1b2403447cd8f9a01aa618c3fb1861331615983228f93016c45787c89987166c26d851299831d0c2fa4cbf8d5a182a65ec3f10a411e863d0800890d723e44354cbb85560c8a65cc0a1060d32de3a38bfe996b1abc5194cb38136057c0654cb1809215440914caf89921742656c4090a4932ae1eb8604945b136c5164b9787c21812370c6d5172d1b7e36f80670dc121be484886e995308641994ca78c9a2ff2652c2f106c5328e10f833a9943103c3164397831e064c5614395872e01cc1ca4c9f8b4a1e0261dcc3b0efd31be3a28c6f0efd31a630e88c598d2231264ec9cf1136296264dc10b139e010450e4c9987262ada64bc58f0b1a01a264ac19307312c1e31b874f160e186a649c31b062e05a40644abb957600bc3044b1b8ba62c6a648c2f1064523be4778748991f07843034b17962e10a263ec20318fa185a5bdc03d16f53236015802f0a05322e17582e913ed32262978500958b0f2c56285f5155223ca588c1d31622309a643c5d30baa29a25c0cb8104791f3648487cc96232c441824c85876a119a3d9c6170f6617d236bc94b0dae27aa641c02b005e141206ec06b01ba1f4c46e87e299030bac1824c7f819a145a63ecaab064531ee1748aa68e5b0b643964c798c6a17d2449c901112522e648088b898ef24543f4c9010fd131be637891698eb0b641d24c738a5a2a3a638c5db0dea306a426c865109931be4638616977f0fc45df4c6d8032105407a852898d70f2c2794c699202319e48a877e98cb0fec631c5130c2e318646388a098bf18d45c58c150f0131761098628935b26b462dc6eb0efd3166373877e98af19843144c558b361e02629c9170e5623a647588e898a31954627c74d112e13aa626c1ed189719943044c498d5e3112623c6ed07f62ba2605c0d717fe302c1924c458baa17da621c74506451f463e8806a9883197c3024c3f982e0c92310c6050c420ee261ec1c70bed30ee392890f921e24444714c398186049261bc9430ef930d61a3812298671ba4618c5db0c2d2c7e0668b1e985f0ba41824c2d86ae0c6a57dc0eb15f530ae1a980c306ad30a61dd8502984f074c5634c2583a617e23d8c8c50f6224543be4c238d5a17d2610c4110cda14e42264c1f8a721d7a60ec0ad0611306e1018618967f080c3a48619167e23ba60cc7810646305e48a88479202211a60ac915182724044624c1183a60c145888ac8981f02b45d88752981b0db41b14c0b914622cc4254c0983a60c2a603c04103a61ee2602c2d9047d300e3f688fa9803196c3a94bff81ae14525fec2d90e4d2fee26984ea97f31bac3be4bf78c9e2c0c5644bf589a613b25f9c755155e17da5f8c21f0c612fbe10f862c97db2cac185486392360e843dbc7b710c5)) (q (ReplayFast.packedGroup 6 0x19843af4dbd89a6144a6dcc0411b7136ee3368b7e922315444884c3581d614f461a4db99a6e10ac1de84069b6f14e45474db586da226a6d9c4a5099936c604783669b5f15146c14dad8a5e322427e8d9f018e0ecc2b780650ece354e25584669a1f1b0c30241bd837a245441d88ff14ba273c52d874f0c66194432b8a5314b21b446874d318cbe1b443034d0b94e617545324bdf86da342a0dec2eb1a6229744e78a5b0f0216640de89bd1afe2d9c68e853113f2354c6398523143a033432d8bde9b572a543a74d7f8ec629726a9cd8f14a906f63b18a490b42167c52d89a7128e261c6a98a550c8a1d3c47e8903037a366a6a9ca5b134e251c4c387511afe23f445b883906ea1d8452b877f1aa61bac5298a590da2197c6874da9808210a26a9c6f91aa5369e3e388029b4b08843184da3819a042a6d0c21b0665367e0af809b018d367641a885c9b3320e46af4d8f8c8a080c3a78a951921354e0e9865119d534c652e8a5b0f0228bc4e789a7128e261c1758d991492167c2d08d8f1afe1d4469888fd0ae6156441a87a31516354c3bf4d4f8cc62dfa698c4d5134e251c4c382eb0ea2353c47e88551a62366e3b08a569b3328bc4d389870aae363c3a888fd107220d43bf8b6106da1f3a6cbc5d90bae11f454d47cf85d60c1c1b18361014e05ec3e74d95815a2ec26c9c82504c936463db83a497871d4405688fd1072344a1bac2eb06ea2f0a30ec903118e18726c7c751155a34fa4b0c2f10649221e1b0836505f204ca22dc3c70859002622d888700b625840044d8d82f2024c0994d8b8ba618ec2fc48539076214a595cb2b060d362600988b29b0f1d444cc44df811a137c28a40218dea29b2000c023004200040854d8587c618326c1c3e309f936061ee84fc9aff2cac1b946998d3209926bec53d1a3535ee26c80a709d935e646387d295eb168c57a4d778b4622445cd4d678f9a359c5454d75879a1f0a6b9c9ef0dd627c26b8c0cd187d35be055810e9adb0f2c2144d6b8cd22dfa6b4c0ab014a359e3e083c10f4135962ec85d70f4122c652a86f514ad20fe1b682eb106e20fc41c884f16122c8442e836306c21dfc3c083a1073e05ec15884a102920b4c3e68a8b0f5a1ffc3e087f31162067c09985a7015a137c5fa847909dd358e52c86eb14ad358626b84d90f4109ce0e182729abf211448983250f022cf60668b3c9abb02bc05387c10f8a1e7c3df81fd008a08f26adc53b082214926acc21f082e34ea6abc3cb0ca613ac3a18ac89aab0ab415982389aa70ac41b34d518ea223f458a8bb109e6348c1e687c09a9f13640538bb08783135c1e084ea9a9b23fc4294ce1864a331467080de9a970f2c2fe4d4994c61bac5304d4789ae17843fc4d4596f20c1a6a1c4d30a29350626987f89a7f0bac1ba8d3d815e0c1a69dc015002200f269cc6c31a6934de020842c9a6b197c3034ceb8baa1bec6754acf83a619445678c809a67074c2fe47cf85621f3a5d8cbb10ea134c62d0859f1a32178c3d08a8b1a5f1bec3bf4cb18ae632c2696c7030c4d2016402891a9a5719843398d2994aa1bb452c4d27877613ba1b9c2eb06e5349618484e78e86139c2fc4d2389ae13643cf4d2189c61e9246dc6bd00b6236a68fc65b143d343e68786069a3b14c468dc0eb0a4534662f08d1789c221520dec8c705d6176c42a84e309c2345430c86f70fa21e9413081c90379345610081fd1519344e1b683069a2314c427e4d0f838e2eea686c6f5186d342e5dd8237073d34263048605054207c2683c9d9113629da682c0eb06690dce1b98d03839e0c12680c241047e06b41064cff85b21caa67ec3bb038e182267dc4d3188d33e63db891a99ef176c37a8cf590aa33ce489877c99e312cc20c4cef8cc2189a676c3dd077133ae2fb8a8b0d6a1e8a674c12f1535339e23e87c099cb0f44004886c99c70bac42a4ce18fc21f4266fc78119bb21544894cd9806e1264201800910e932c61e684ea978b2d243c04b8b8fe62a2a486c36d12192d9e5248b118b3628f2559c4a7096211324cfc0410481266e370806907ca182a4cbc2c3058e07124c9c21d0c61263e3348626931300fc01d8524930b176c5e249818dd21a7a4bec5d50be916e6016802b063516de2dc80750b6d25e65598a568107193432b8a64809f020c02749758a0605ac27e497181e20cd24afc01712bd25b6032814292d300fc01e86309203070448049658cae1d3a4afc0bd128b0c6c18c829f03e524862a289118cda1d7a486c2eb03a60c12485c545121319e43af4901852607c247ccb67073d23de0e88ac691eb18ec58848f38c6a2e2a00ec957003923c64a088f291df24f447848ed926623ba475c95f11d923764a488ea9167256c46e48af92a622ca454c939115d229e49888a8914b24ac45348a3929e2292442c92d1145216649a8884856f251442c4079924e01e201cc0290071021e15b8086809f00a4027404b8052012a026c0290099011603d8044808701ec021404780f6011a022c0310089010e0188042808f00c40234079924201e200ac01500f1004e00980788023004403c401d932e0072479c981003923c64be801c91df25c400e48ed933e0072475c989003923764cd801c9167264c00e48af92f20072454c96d0039229e4b2801c914b263c00e48a392d20072442c975003921664c2801c80df) (ReplayFast.packedGroup 6 0x24e43c6801d169e3a546fb8e8f124a247c00f8a8b0f9a1eec3ff8043033e0e841bb87a31d22116a765c00f001a002c4598ec3125600ac014875111f6241c54987b71d6e3b2c769811e9d97003c006800b032e2f047654ed392660ba4768c0cd0649365e492891f003e2fec2fe8d970bf13b3e761892b0a863232766c18301f93b16337875e9d87002c007800d1d8623aa27fc02f005614ac27f4ec38016003c00689331d7622cc76185711d8a0db4765c76510b13b26492891f1d8f1e045b085a69d8b0ba4007800d00162cac64188ee9d87003c006800b1d7622cc760893d015a3b0c15b84d517613b0e005800d001e1d8c4754ec192923af6007800d001600bc0158ebd056e3afe2bc85049d7b3af4007800d00163aec5af88b29d7b2524007800d0016166c478852b19193aee75a89489d7314bc6464eb7801e003400588ea9d6b003c006800b1d671e2c4754e0383a6194c7014eb18dd62ae2757c6f90f993ab6017802d0c661822755c8690f76011405683ce9d530c940be87809d4f023c0984ea58ea23a8e60185168ff700bc01484cb0a66113a3a4c02f005a19dc30645f18ff61d2442a8b21108223f427783090be21d4a750c02f00563a0a42bc7ab10ad3a7e58a84d509de17b442a4373801e00340058373114d37c6005800f001a23bc2a18df09097166c42587fd17fd3a76007800d001623bc2a08df096830c9422ccb41060d0eb61d68458969f18cc017802d0c922d3a74dc04702153a663a78e978faa23ea59fc6e90bb62cfa74ac6f10b461e12749c3a502a20e7a748c47308ea2fea747ce8d0742054c0a78bf49d1b05640aa8bf487ef168c1fb4e8b8b8a047a744c8eb1d0f1e344a44e8583aa0ddc1824cc5998a1dfa741c5830a093a063818d6a9cff1d444594e7d8822253a73dc65103a62fca73cc197023939de092812101d206a273ac5d70bb21e7a739c05f005200b4738c25704b60ae41714e6f962a357a701c3cb15920c243a18e029cdb1d0c2774e6b8f1e255a734c7570ba1399e3c589489ccb0fec6194e63824a04840c181a89b6700bc0148061089636cc2274e618d0a1d7a72fc0af1cbb0f341e28a9a830f061c0d44e5b8a561402622c1d51889396636786cd00d1395e1a68e5581860c62729c36b0639394628b8c610c35393e33f844e9c9b0ff41ff8a8c9c970e0c1c280689c9321343a44b018e4a2c043a74e47855e06d41314e4583da181a721c2d90cae1caa720c64d0baa1bac2fa8e3f994e22dc4724e3d8e8a0c123e9c7d30be923764d480130022237254cc1cd153138ee2ec82ed10a938e61a083329c6f13741f985169c6b08641a282569c67028c177830696ab1404281816d16a92a862ed8aa09c630f7c6e84e2f8026005401d4e2d8b3e2e6a715c5af173938a638186289c4f00ac0178506934b14942588b9c81030f94620407b810201ec21689a49c4b167c3be4e2389aa1582710c099018d1c6625a87189c3f1e345284e1d8b1215e45284e1b95d20d82595c0ad16552ab6556830695d306bc140826487ef1bc41fb8ae89c3319244e84e178caa1d3270ac4d30a2a300c3a84e13815a042a708c07501ed364e6f483731b261e2c4ed4e0f89de383659087fa9c0b17543fc4d9386e60bac6f48e050f1626744db8a7906da364a705c4311c130ecc1f44e078af214023ebc64d1891169e3eb85a69c0b0dcc6f4878b1bda29e2624c1d31891380e58c84ee86e70dcc4ed89d913ae2ca43bf86eb0ec22752700c889097d37fe2d885af1a75364e6c98db48fa72aa43e94dfd806200d44c58dfb83a608f26fcc08100fe1caa6fbc6f30efd2d2e36d8b4a8d3b0d9c34e85649beb0f1c2124df38d9600b4017860a9be300ac017893d0b12141a6f7c5890a01341e01b80330a2d2f7e2ed8854953f15942af812f025615cc54d49af953e1f02491c3cd0d7234ca3fbc5d50d5e17d21b9c2eb1246341c1b987f7133226cc6f747f797be25921b9c2eb14ee26544aa89af144a0db432d874f11fa23ec41c883516120dcc5dd830706c60d845b0877f039205ec047814b056201ac3e38a8b0f4220a43fb82651a3204ca683cd071bdb36d467c87809a0f29dc512865b15bd248e6f48ded0f26248c6f8877f122a246c47f87b712ca341a6f8c9230dd62f7c4b2876114e537be683836d1b27217c42e885b107620d4584837319020d8c6c9836097bf241c3db8db492470bac53b8995135e0db44918bdf0e9e23f447d8907107220d458487b7060e0d8c1b08b610efe0e840a7817b0562369a491ca7706da2b3c53182eb17be1d3c47e8839060e2ebc0508a350a7e248a5efca770ea223f448388390f6e2f7a547c533151d37b63c08915123620ec47f87b71a0e2f7c3a74d0786da341a6f5c2ad056608fa6f4c1bd13d1379e29d8d1a9bcb080c6484de38bbe07f430c4de189fa377e1da848107d1377633987969bb70fec2124dd989aa13aa6ebc3f31b8537561f18dd09ba702842824dd18a5a13f26e7c08d01bd37362988500993b160c28041bd837a327452e4da79b4e067a6e5c83b060d372625f87289b8f15444844c9d939e269c4c382eb0f1229641b68c9d10be217442d883b106a2c241b98c8106c60d843c08d9396c21dfc0e4817b05622a2c3758d929b8b181c305867907cd370e26e85129b5b2b0c64480991b5937063f688769b7f))) (q (q (ReplayFast.packedGroup 6 0x1b5a08ec00f001a002c017802d023a182a36bc9530dd21c9a362c33d06350dd6017802d197e0dd22e7c1b7035a0c12236c2ab073d0dd63a88903118e23a447e88d11072003c005800d0d8a228c115810506422494014801f005a173c00e8b4f11d637cc4a986e90bb62c04393869f0d42186416682d105ae06d40fc820904a620542368343067a209c3e288a5114e0dd472346c5805e00b462545cf801e00340058749023b1b444754105924e00ac007800d001600b408e89310e46255c082894b063a173c49687490dae23aa2e7c00f001600342e788a31266080c76745cf820a252c3918957005e00b4119c65f0c110416007800d00163b4c459872312ae24cc08e8931005200b43a888fb120e2a4c3db8ed9073e0b3408288a91dc6250411986831062096c0fc83491d8508ce007800d00163b4c45985cf0ea2241c3db8ed9074204144548ee3128223ec5498edb073e08cc14487ed11fa2c544428c2d059e24f43628bff125615344a44bff89a624cc492891f003e035c0cd8bff064e145c24e81fb0f9a339c6b34ee38b9e3b7629989489db724cc007800d0016173c17a8325019e0364495853b11e11b16007800d00163b4c45985cf0ea2241c3db88fd162a3a3c4a4853311e110d617a84d910a908ce007800b001a041445489331da622cc2e78751120e1edc76c839f059a23f445b872312ae3b3c0fc82331062221411682030bee253c2ea8669115e1c0c31588eb086a1b143a04c2d9da6173c08e8931005600b42a38c2c906300a4016868304a90416007800d00163b4c4598751120e1edc76c839f11fa22dc391864f020a3b3c1558edd1db60f242fe85f5035a08b42e9820b05b620544184edd801e00340058ed311663b640828ecf03f2193c3a889070f6e0e7c16688fd116e1c8c4ab8029005a0a141698ac7125a253c33582549db7003c006800b1da622cc3a889070f6e3b641cf81051d9e0aac32783a111fa22dc3918925003e3b6c0a987a3105e3b7416d893d045a352a082c00f001a002c76988b30c9e24cc3a889070f6e3b641d0839f11f62a4c481887b11fa22dc08e8925123e007c144810502a611f43e287c110163b8c193832302ea1d1417a82f30f4a0efc2fc81d7046a0b3c216842909261f32771c925020a11f400f800f001a002c76988b30ea2241c3db8ed9073e0a241d081530f46222c417864f120621ec39182ab1dba0b6c49e823107963b862168edf8852124c26041059266003c006800b1da622cc3a889070f6e3b641cf82890c9e0e8447d8a93120621ec08e8931005600b47678edb079211dc21688eb04623b2c496831b126a0d2417888a5020a0c9276dc00f001a002c76988b31db23b3c3a889070f6e0e841cf8edb1dba23ba767c933001e00340058ed311661d4447d8a93023a24c46488ece9dbb249400f8edd0f4620bc015802d023a24c418d87231da6173c15582db04560d5c2a189489dbb173c0ce89490a8624aa76dc00f001a002c76988b30c9e24cc3a889070f6e3b641d088fb152623f458a88b7124a247c00f83cb09e613ac0a7874709b2135c27387c5064606b43d24ed9823a39b64988e53805600b47294723801e003400588eb1292003c006800b1da622cc49985cf023a24c4017802b005a3b2c5a7831b063a24d43aa836b05e223f448188fb120e22dc58a887b15261edc192839f07420b644968349114a035c080810511e214ac299893d12723b644a78c4d12960f2c736872308593b662e7800f001a002c76988b3169e1d5447e8b15129224cc08e89311d9624d417888fb15260c94015802d06360c741b589070f6e0e7c16c892d0692229406b88f10a5624f41d081010a6624e4067819d05ae32441028ed909aa1d8c15b4ed9801e00340058ed31166249448f801f176213bc23c83bd153539b61e58e6d17713b5e0668ed583f20c9a769c5cf023a24c4015802d0eb60c6a2e7c00b001a003c08e89311266173c1788ecf90b223ac765c02b005a0e0418e4ec3914a39ae06b83268b9f0474498802b001e0034005802d0b9e211c426885f120e1d444ad831b063a0d2c1b58885073e0b644ab878f1291127e492891f003e186c30c849f15161e8c1e68d8b0bea072c23e8d6109d5173e007800d0016173c42f88ff1d7639fa2e7c5cf12b639ac4a445cf8e9624cc1928323019a0474498802b0052003c006800b005a0c6c18e836b07420e7c0cb8cbb0466047c3aa88a506ae035c11588f11292323449e800f001a002c5bb82b709aa173a735c11d126200ac007800d001600b418d831d06960dac442839f05b239aa681c3771a052f461bb8bd106093a5610b862e823b04744a44d718a62140a69ec78912ad2d9624e8616823b002c006800f11d63b0c495800b001e003408e88f10a6e24cc174802b00522d942cc85c50f0235c408f4b6592663b0c495800b001e003408e88f10a6e0ba43c5878d116600745a7874f11f62a4c309c325019a148a2e7c925123e23f447d885516122a4c3bf8b6106463aa430987d103722054105411d801e00340058eb30239116e1bc8d3c84670b340fc8029005a18cc119825512590d4e5b283a0823b002c006800f11d60bf449982e91d9e24f4007800d001622cc3a888fb15260c94066802b1d8624ac0148ecb0b9e04741a9822b01b6241c3db8b09120621ec47e8b150a9a) (ReplayFast.packedGroup 6 0x22a42a5882691ef18ec1fd83cb1b51209e007800d0016221445388a5015a111c472887900f20d6402e894100c2252c31d8827003a0b6447a84b90dda1caa47ac02f00521d642274827805e00a44138e4e913f15e4641483f888e1a1e23d83c518960c0c624444780c2252c0e988b710722e946c5830b06120a3c1bc8c8c80bb01743b5805d0aae041428480611296003c006800b110a01e449a844712620d0419f88b3114a2fa447d890716121edc1e0877f07421bfc0cd8ec8888f24d4030894b0c76243441c88fd0eaa256c75c893d0aae249448f801f107d01766ae893500ba0f061b68e6c80bb003c006800b110a0adc6ae893511ea01844a585d300f204146ed893106820174459828917d2241c0adc7b7073d0176007800d0016221415b8d5d02b624d447a8061129618ec3078079020a249448f802f0052007c1a0833f116622945f488fd1206241c45b8b1510f61edc6c581cb00ba24f426a84ef189e02ac052847d0f8225243cf805f115214cc1e083f1088e112c2658686878301844a58b07045a0e7a02fc0411a05017602f805d005e00ac01688f682b724d447a80611296174c03c8105001e003400585f31bb624c41a0815b11660bdc0fe8be911fa240c42a881f09aa0f04477889f1151376e030894b001e0034005890d05d62b3c41b87d512b6135475c88ee82b724d408280611296174c03c805f00ba00bc015800f001a002c0168341067e22cc4528be911f6241c0ad88ef11ef141418e877b071923d6030894b0c76174c03c8105001e003400588f512620d044598be911fa22dc56388f70bea072c72980611296003c006800b00f204141a088b317d2241c47d833f114a174c017802b005a23ac18e815b11de1dec282415b80c2252c492891f003e13541e683c50faa0be43d287c50aea04ac0ce80ab02b5359e3c688ea91eb0db417588f49abb003c006800b0eca23aa646c0611296249400f847b169f0f1418187c0926716843c0489f8a5a323242cc0d501a239323fdc5a317351c8e26d8b4e8b73074c701874515910f063278b07084208f21dfc3bf0bae17e2181c91f003e0bbc176879e80f300ac016807912720c0c39143a38ec223aa18acedd089501e6007800d00163aec45983c1062a0074739888500c2252c3248755120623a446383a307e201e44798e7d11e10e8e0178029089212e472186e70dda189c4a740799d8224f4269800f001a002c75d88b3062a0074030894b0c921d5448188c711f61fb408283f111e6145c4a780cd081e0cd403c83a2862b0c541d1c935001a002c00785b9114e0db41e08ebb116601844a58029005a1d445678907125a1edc12d838f859a0e7a18ac3c10056003c006800b005a0e3c18a88a7113e23c418188a90ff6252203cc10507260e4403c43038782003c006800b1d7622cc760893d00c2252c0828029005a193c1e5875511fa241c45b8b1510721edc42c892d04ae086412d88a3059a174c5dc8ac9039a075467380ad060624ac1d18932913f0e3c006800b001e00b40158315114e0f0475d88b300c2252c760893d020a00a4269875111fa23ec45b8b1510721fb46ae89390c9e216449682570432228c1fd889e9abb3b0449e800f001a002c75d88b30ea223ec3f684d3078204146ae83f10a2e227c066894f066a0cdc110840f072601e26aec02f0052112465fc4cb1291227e030894b020a145c58380cd113d209e030894b0972132c49c83cb1bb50e3e743802b005a017c02e831b071d0f06015802d0e46003c006800b1d7622cc3198755120621ec40f88fd10722c5445b806112963b0449e891f003e209c4ab8cbf125a1a0c335893911460f2c2e985f515920a340e68ce7014e02b40578d5d08ee11f41e0842d0f3e1eec0214d5d924a247c00f87a30f821ef43cf80431a070fd42144ce790722c54492891f003e13bc27987471a4611f422d87c0997f18cc030894b124a247c007800d003e002c0e98859115219a44518ba51b160f341e28c4905de0bb43cf87a518960c2c1bb83790f89312e030894b078a0f340e98925123e007c0568eab1aba0a241204c4980c2252c0e98925123e007c1848d03015a357242cc0611296074c492891f003e0f2c5648d571a661d0c3a285d90bae11f4277845b1a0626ba413c00f001a002c75d88b30c661d5447d87ed1206207c47e8839116e01844a58ec1127a041438d8c4b110a1a1c0e982d91892243411c88af10b207e41998393072201e4386882698971c6c007800d00163aec45986330eaa240c46381051896228c673833300c232fc4a54ce7801e002c006871b1896228c48188c700c2252c02f8029005a0dd41298cbf83f22e12625c10500be00a40168748985b245c3be4bff8b1223aa5a7c59b0a29259662a82b6926701844a586390ba6041419a8333019a03ac0fc894109a60fec72849278a96112a418c105005200b43378e34874704140158029066239e41d14827820a0cdc31880cd07e2105c4a0877589a6145a3a4c21919520dd41294723863624c236bc1770f010dd615d82e286e703ac29b8b76823b0b1411240619d6e0184733895a80c300bc016811d129e182c304865f06ea1d2c0158061126a3adc3ba831d06e5018602f80610ed21d94371411d805e00b465f800f001a002c1ba8885023a007416c8ead12ca23ac4818df311d2)) (q (ReplayFast.packedGroup 6 0x22cc030894b0ca21d5448387b71d9624d41e0839e8053002c007800d005201744a788eb005e207447f8e7f0016003c00688ef00c2252c4188e9d110a1e2400e864d180e22a42a2866d1b6500be01781078016003c00683a2805f254c48a800b001e003401488ef11d63a8415b802b005e00744a481071cb62504118c59b17f100be005800f001a3a22016c66b170500a6056806112960bf407f805d129e01e40178029001e0034005802d088e20f441c88e9103e23f4118888506b2117430a89491152152c336844f0972132c27f801c805b02b4030894b05fa03fc03c8925001e003400f800b005a08ac0e983590b3a225444c8aa910820c24185874506f223ac1818061129617e43268d3c8b3b01744a780ad005a01e417e80ff04560d6422e859d09dd185632983cb163a16e222ec0611296074c007800d00161d1c269830911e220f422e8aa91c0624e22cec02d00f20bf407f822b06b21d6c0568061129600b40e9805d129e01e417e80ff04560d64007800b001a0f2c454866d062a239440d802f0052113c25c84ff197e255a27fc0611296074c02e894f05b2193439582390dce22ea22ec66d005e00a4208853908950c56030894b124a007c58a883906120c2c3a3837909de0c0e1e68b4e805b01744a78079020a003c006800b125a0d14459823111fa24145b8802c8463003c006800b020a01e41a28e7e805b24b40568061129600bc014800f001a002c58a883906060c2422d81cd005a0f341e583c51152117433888f108220c52016cb15116e041410c8061129600bc014800f001a002c01684ef19ce1d0c26985f5177223c431986491152104412a844912ae1cdc317405d80f201844a58105001e0034005805d04560d141a1833d116622944538be911fa241458a883916e208c449e80ad088e0c0c184800b001e0034082807900ba0cf4453834511660d0c4528231127a01844a5822b17d223f458a890516e220e405684470606116c45b86370ba6249448f801f039a354427f8ce70be913fe030894b124a007c1e687ab11563a7c2bb4303815a01844a58925003e1d1c27783cd07960f1418187bb0f82011c0ce810e88bb249448f801f0f821e8c3cf87bd01a23a6a223c37703aa0c2a118c94900c2252c007800d0016041403c805d068a22cc5f488fb0fda041c27f8e27128214fc49c822f056e3a84475422f89b6166c5d94107801e00340058bfe820707e4066833a80bb2524007800d001608c415b805d1d7a23ba02ec0611296003c006800b110a18ec081805d1552240c3aa8eb512b5040e030894b0c7601e4082800f001a002c40d881f12061d544ad8341068e229c45280ad088d0176030894b00ba250426d800f001a002c442863b0ba601e40828925123e007c22e88a50206074c0e881cb12620d044598be911fa240c47d8905120e2c5441a88c70fda2dc43db8aeb093e08bc583861907fa041c5fa85750ae623ac3d187c11d962a2c3cf893505620f0417c8360820f01844a5863b124a247c00f80a51c9a0b3c11f8107074908be030894b03960744492891f003e08041178a8b0f9a21e40558d690ae61e8a081c00f0016003422e88a500c2252c02e894109b6221431d85d300f20414492891f003e362c56483c51152040c4ad83410a96229c47a80ad0972132c223801d113a230c47282d915d6127c11c872b1a2a18540688516820701844a5800f001a002c4428d8b078a0f3431d85d308ba229402e894109b6249448f801f17d223f448188fb162a231c3f68aeb093e167430c8c4b020635545fa8a8b0aea1e8a2cec05d128201844a58be911f61fb424f84db001e003400588850c76174c48188c715d6249448f801f1a2a0344391449f81aa127a0bfc12d02fd040e05280ab047a08e408188f7093f16746a1445d80c2252c007800d0016221431d85d300f204141a3833f1166229c5f48e7b03a623f46c58ac9107220fa118c0611296003c006800b110a18ec2e98079020a227c49e8231068e0cfc45988a717d239ec0e988fd120622dc41c8447103e362c5648686846301744a080611296155c007800d0016221431d85d300f204144528827068222cc5f48903103e231c22e82310c32127c37f8859039608e416c8d6712ad127e030894b001e003400588850c7601e40828827068222cc5f48903103e155c4528231189601744a085d3118e186426988fb0fda2bac48387b7120a2dc447e8b15116e350c2d28c49033a1bfc24f4c4b85a6074411c4c4980ba2504030894b001e003400588850c76042408680ab014a0e9447bc0611296249448f801f05a60b3c11a8d751b2d08c622e805d1282134c030894b001e003400588850c76174c5f48903118e23ec3f68aeb120e1edc4828b7111fa2c5410081fd10b223dc0cd810d04620e9247bc20103fa216426980611296249448f801f1516393443380a517ea13bc08483cd033a15da42cc925123e007c42c445d80ba250426980611296003c006800b110a18ec2e98be91206231c47d87ed15d623f445b8905124a247c00f8517160e185c06a80d10402345454583c5076221942fa84710d26117243cc0611296134c27783c50c76174c492891f003e042c08780d501a2067468a823d047e0744167849e904f003c005800d114a01744a0888500f201844a588a706b202b4223887911ee) (q (ReplayFast.packedGroup 6 0x390c3144edb83da0c6a76cc5231da7026407a4b819702362a767c2030c76174c0e985f9116a2a4c1914ecb858e088a764c9a90b0e162c03447858f0a30546494ec393520f8c6c186050c1225d424682a100d13b0610186470c3531861fd8e0318c2146275ec4ab076e119275dc66f0c512b8e3388ae29d7303c419d4eb783c2265a75ac07300ee1064756c01901ed393e0c48e4e8e771cec2e84eab82ca0212753c65f0c513a8632783cb08493a7e33186289d3b05942e84e9b881a1482744c6f513dd25a60248968897b204440343c9897a0f242124e879016076a73fc5630abe05ec7534e7d81de01b273cc8551abd39ce178832881c7038c0364b1780822c5a736c21304ad399e29a85209cb30f2c72c4e65844218a272cc6390f65394e4ef82f113b9394650681d31395393e04e81428f5726a400887aa9c9b174c7264c798ba631e2726c6170c7618d44eb4e4b81d2148a6bccd791865391e10a833291d726a40098015002223aa721c18f156d39061dd844a9c6b0b1c3634d9381e6148a363c9a90d8d21e61788878967f190459f4c458456364a389c6af1c811c4635b8c448b271c4403b87128b2316440328592953f135454f45b98ca616e2014c025005100be012802e9c5f00dc7264e2785fa364a68ac0351a29252e2ea894a81031b4c04049238c9a248a66cc3af19b1380e31f8e649537175454d48e58e1623926ffc52b1bdd09ce15f8272937312ac4dc48a39352004c008801511452cb65968df39352004400a80130b3937c64ec821914d92dee4d48b7a8d8f004c3634ddb8fde22626e1c3471b8d36ce1f185049b3b005c0f383c09b2f1dcc3cb40a381460c226bac53d069a1d7a6b4c0eb067e0cda6b3c017018d35761e08aeb002e25226acc67b10ad35560618d5186920c6a6a1cc8901322b0a42bc54905170d3c3af428785160a1c11c437b90ae0dea69ec1f3063934ee061850499832c5445b8cc09a43084419940cb802e032a660ccc109d5340e2ec81ad0bed2c1e32485d5160d26b600c80c6935326b44d44ce781ee2522665c813041932fe1e68c4e992f0a1c16d4c938ba61862646c1bf03e5320e35d87c09897174c31d8203118a1862624c6eb19aa329a4dcc3b7083526b64d689b8980f054c1d04bff8b362d7a5dbc04118092e7e2698c4e96bb0d1c3af483f85a220fa22cc459154d145606a85a50a292bd63f68b0915e92d560f3831c969f19643dcc0410f712d2e2cc8b5e936b07b418b49b1892a128439249ad8f161e344da89b10ea223ec584876113592c763328a84960f1abc5f94aeb863602641e04abd965602b45cf4aaf85120e7a349c55f0d261df254dc64b12552a6626d8cdd18a9268e17981fb0645266e5848b5c931310643134969824a048c04c80fc92b71bfc3bf4957818614024a9c5f90e8a0c224a7c8170411252e357869e82b7056c48d4949866e047419a49419b3a0d8249ac31b062e05a449a493d862e24ee1be837f00d124e618d83170c0e18240b4848b126b0a8c03449318cde2c4a496c34b069a012a495c6af176d249629784fc923f12340b6806891db138469048b38ade1dac0c0815d028500e62658669134610442998ccb0072249448f88ed07da0e2c245892b125a22cc2d885d10306149a496c7090b5e12da495c70b0c5e0ae43a048ed934619a42088533123e24945798c73032216bc4598ba911da026428049258072268c33484110a66132c665891f099e16fc6394039934619a420885330996247c2268d4f127e18b438588b30b62149c07480ef0096084c01c491f8036189c290862d0e16209a47bc4d51d3123d645c883b1c7a17e2477c52b0a41239633588e1842e18a2459c9a30026004400a88ec915731cc579819101e922a62bc8e5a914f1dfc5b086d7055a2a2a452c3231405227e01380250bf9225e2f58e3c910b2a0c5578bd490f31dfc19186e7127521661748322907f0b5c3e148318756370a005c00b1c95209e0058dfe8f57002c717473780162d2a380c00b1cb11b860058b548db3002c6ac46c7801634ea343c00b133501be005806e80db002c036403b801600ea038c00b00e100f6005803c8c57002c4c4403f801600fa2cec00b12d113fe0058c9689cf002c370445d80161b1a1e0c00b19250d4e00586d8862b002c55e4069801601a215bc59b0ef9072e2ea8e98820f0a6c171410582c2050a03cc6e70c61018618c831d069607ca02ec4d3181500be1e683c5153100ae381862a805307440e58a9a803f07341768308801f225c277400d815a1852005c06112960414007800d001601e400f892b068e0cfc1a188b3114e22140e986510eaa23f408389530baa39ec35b88eb005237c44a44029916e01844a585f9062a139c0578c8d10a9007e03c8105005224c41a9819d03363adc7658935078200bc007800d00160d04459806112960cf444286510eaa241c3db88fb161223f445b805d124a247c00f8b610efe0e7c15687ad05b22a2c47087010f462f6c03c8105005224c44a48eb7001e00340058341116601844a5833d110a194401588ef1d42162472d82b712820e8e2cd8ade86a701e4082802912623adc76589350782003c006800b068222cc030894b067a221432883530ea90c0e0208edf1a6d00be007800d001623ac007800d0016041403c802912620cf444282d30682) (ReplayFast.packedGroup 6 0x3ede3a78a7a925724ac7db818b07313ede495838b192a15ba7c8c09b1f212c8e17884d3167d24ae5918fb7072a3e0416282c90c62321c3b18d3d07160eec319892b087e3ee47dec5991f772e4c7d3cfa714cd3ee62b787970ba21d64459809d066d24ae31987631f020b141648631190e01cc1c5896d0ade16643cb85a917261e0448a8c131ef229d451c8a79125628a27dbcb230ec63df433f868107de1e3c3ac80671f3207cc18b8f8c96472c8c7dac7630f252c8e7c082c5059218c40398b231f6718cc3b18a7b07163dc4341896d1f3615ba7b8ca7b0e9e23f447d883916121dfc7b88a1713ea24344ed496d87d60fbc00c896c9a7b10ec24283ee96470e54162876300e60e2c7be8fb300ca019c7cc8b231f3e15ba591c1431c9e026c5918d3c9f671d8c1c583ed07de006421f843b0f2a3e7c7d6c8b30ba13e7e319876314f63e6e2cc8ade9f330194033838c9f0310c41d983ea9efb1dac7c08f9300260b045bd8f7d0c060712630ca2914ea29bc5238a79138e31845014f978b8216f2630c0d718c13e4e0c9818b1f3e15ba7bec76705820b140398f971f02005c1dd8633190a3eb47be843f1f2607140e387630b32321c7cd4f938ade3e442804f7d9f5a3e0464280730036005c1dd83e900ca050c2b78f93038e16643198f7d0b3216a47cc4fb18d021e5a7ccc1c70c66294c6438f989f5f16a43ca4fad85923eb421889929f5b3e0464282c900e6006c00b83bb0c660fa40328f930286071c2b787630b32264c20c85a91f5a199c7d78fa59f4a299a7d7cb930bfa294a7d6c7630f293e5e3b58f969f5709b40e24fa98b32321c7d18781122a22e47d3c5f51f4b29d43578a789f47274452f8a6113f63e865e38c1518e13dae7b58a6a9f2f3e047cb86031f263e7e3b38c849f3b34a43bf4f979f023e5c218801b07760fb41c58f9500ca3e4c00b81430ade1d9c00982c91326321c3b18599038e18cc7cdcb930bf2299a7cccb930bf13e5e00d83eb07ce180c2408f939f263e560c9818b0add3e4e0098b7b058207127c8c15f02853e3e33d8f8d9bd2282a7c5cde9142d36b66d68f049f132c245e34f87801e1d3276fca3509a6290a504cedf139d281e50484d3140d3e1600d80170ade050c03283e71f0710fc21885209f031dac7bfc07700ea0e627becf7b190e22e460985f91ef13dee48a87809ef3298451f8a5f143e0fec5874f7791f62c247baca751ee72f1c5374021804229ca7b8ca610dea297a767ca6714de276c50189f505d23b3a7b7c2e505493db65308eff14bd3dae3898a68990f321c53085db14bd3da653a8eff14dd3d9e52c8a5b0e9a23ec58489790efd3d9653889d714c629dc4f885d51cf52e465c885f4960f29d45838a669ec717545824f61948a28fc5218bd514813d7e1748a9692cb27cc4f889ef110a27aa478c48507cd22be037807100da1d4447d8b090efe1b9c6f988a3178e22bc01f803b0f021664294876712ca23c27aec5790a7e132c7038f5b9d5617427acc12519b6013a7abc67517193d5632187528def080437b86189af3176c6bc447f97f613ac26a8a3a87a70f4c224847f07713d4e0ef8e6c9ea319dc7714f4f8a7e3cfa7a6c6651e97078455d4f498a62255a7a3c5311e86030c280848909fe002c7a2c1e9063d3d0e0618d709e8319943144ce9825633a2788c4111e213cfe3318ec28faf1f5c3578e3e9d3714b474d4f3d8a0625d40634f3b8b8216fc27e4f398c9e1d5279bc415007d326620b8c9907220e4c6f94f359c6a18b2799c6650c593cc607885229b47368c19d4ced99da180c5754f2f97a60b4c1204d6f833a35ba796c70f0e1a1eaa795c7090e161eaa794c80b0f893c9e19e8ca89e4b105420b8011007d3c8e11086d90a513c8612c825705320b8a78fc33d1c8d3c7678e816b1d92032278ecf1701923c6e03483e509f93c5e03281651e2d3c661c6806502ce05b478bc2e70ba12dce020875516e6042a78ac04115dd3c4e314822116593c46338862e9e1f150c76485009e1b07bc49a860a9e1710342934f098e0e3c1e16e8740897b06b4157828109793abe37d8eae9beb3a446fa4ea389a63a8c3a647398e7e1ce415244bd841612f40ec4b79873e2de41824f058a5e148214ac6850a8a0d143af4277852a09da781c22106653c060f086089dff1bd43d8898499e318a4678862c84df09bc0094efd91fa20e45dd4efb8cc62cb277cc4530f853bde1dd850698570c5c615831c91bf1dfc5b088de955f0a3c55747af8dd61eba77acef513a2191452f4ef58c6e19444e949a994ce19444ed491f9352247a496c9a9125924d64d48934927b26a449e4939935224e2005c9a90015209e4d488268e6f26a439b470193521c02370c9a90dc11b664d486d88d0f26a434340139352004a008c9a9002100564d4801489ff26a427f44e79352139a64cc9a9193111764d4845c974726a45d1435393520d4a18ac9a90629012e4d4804a809b26a40264ab793522ada034c9a900d13bce2698e979d2e1d4254bc64504062a5a778c6690e12103c3174eef98aa2942776c5d30c6e17d22c8c5bf0b2116064d485850b0201a2775c1671ca93ba61a18d049dcf0a8418e4d89935200546c44ee5935213fc3714ee3935207b47228609091624d276fc9f90406295249dc9a912753b7615182a1063d390e4d483370c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2a39fcf9906391cce092895f1d9a0482345c3730f2a3df4319868b1f6610fc218843b0cd21a0c2e887330e7e35341f6838b00ce15bc45984b70302005c008822704f20b2a7d9cf7d077618cc6ef83e907d615bc2428f99024e3dc427c8543184a19ac7e44c2586ae0c64535ca6b11fa3eda535c8b714d629d44ed89f50baa3092728ca0d142239442ea85f89ee315bc2e881811fa53d762958b768d1718cc345843f087619a434185d11f6635367b88501017a255c4598d4d1eb93ece345866907da0e2c032856f1c9e060419a8085067e3eca345cddf07d215bc03284851c9e0cec19a824b0d16328c3128623044200f425b814100213e060e989f49efb15e42674d4d80ea3212535ca0d14ca27ac6068d4d0e990dce3b5837294d329ac37686eb14d129ae53586f514e13dae2d584b697ab19cc33f83e88fef3dac3fb8a31146e28d45ea8a328fef3dac7b08f81173e29cc3fb8a769617291c4fa8a0318f6271a28ec18f0f550dce3b3851d0ace0dca502c57f00d116f651c84d3148d0dce2de86030a3a18cc585801907660f5c1ee8763140a0dcc330867b1fce0e541a08d5d1afa35e653a8a391452291c5378a790dea0fec2698c6f1af10dce3b1860309120eec31983731fee1d8c7be4ff78cca3f9a1e0cb7b0c610dce2b88fd90b2e0e547f283730a520cb41e04ff5863a0c5c19f80c8940b2c2c28e87630b7a0f741eb83b30c0612241dd86330cee197c3398a050ae2171c2908ff1925228e45cf8a46940b165c5028fd982d605b418e4b0b8a3a3fc42bc85830f2e14747f885bd0ce63f62502cde91422283c50a89cb140a1bd43bf8b0b18013fce53a8a29148e29bc7018a789fe316f4301851d091213446e286750f263fbe2be87989fdb0cfc18d45bd8ece16f20c5c18f0316027c0364ce7942e280c5378a7b1b1e276a27ac4f5087e148227ac48907de13d429045bd8b7a159c28e45bd8a3a16f42c185791fda3fa47f68ce70a3a12242de85830af20fa400d87970d02199c08e8399072a063c5668f8a9fdb14742de8fd98b0615e43ca4ce78a3a122470585bd0b0a13d4290858309f615e403982c9058a3fb400c801b07aa18c43ca839503521e5c340804f0eb23f646734fed8a3a16f42bc84890b060fa43ca8fe98cfe1e5a7d7c631190d16f63b185bc9f0328c45cf8a649ed722f45548b2112061d3451b8bfb148916f628e848907de133c1dd8f81032616f400a85ab14b916f62cc86330b7a19fc3368fba93a7274c7b58a5e8b7b01dc0c98faf0b7e16f27c0c3bb0a3a12247c083ef087e3fb433f86851fd13fb629085711fd718cc7f24fe994ce29d453c871313b53f9651c8a47173e29ea7f1c8b71f4d14763b3851c9faf24ec18e451d8ed614727e2cc15178d237600a88dc98e315047c74b3f8dd62b5a591ca2313aa29a45208fd71381281e53a8a0314de31c44ed49df940e277c4f24a079916389c5088a0713ee283c4e58b3f1425277e4f889df13ba27bc4f189c9164627b27cbc7151be53e5624083b507cd3df65378a7b16de29e2209c5230826148267dce4f0add24ae50a856d9c4e27ca28ec7631f8a3e541cc80771efa0aec160892b0c0633ec1ee83e500de3f8c280856d013e14747cb4fe3817a02ec1c482a500d133ee7e2859912563f8c33986610cf23f9467d4fe7942e389c4fa4cfb9472291c53c8a2919f629ba7f2c5a90f2d3f8e7e2892b1f5e3e541cc82c9058a01dc7e886310c663f8433a87929fc3166456f89289faf0fec6d44fcd95d60cda7e2cf95073201dc64282c505920e5449586330ade1d8c7c88fd70a020f8c7e68fc51fa218c47edcf77125329cc5138a4514da2f1c1fd8c15161d000600089289f8b22a47e24f9580ea32147ca4fd7872a24ac7be839900ee0b241628c850ade049c7c88fd70032027409e83371fb63f4431887590c0618cc744831d067e3e6404283e7087e10ec33a85d11ecd3a267ee874f11fa23ec41a8b090efe3a247efca17181b0bac6064fdb8c0614a429184310eba0f9c20d8f990cca0c741ac83731f193f5e1cc8077190a15bc7c882bb058a0b24301806f1166050c1d983d707b60584318831d1fae3f6c3398f8f05ce39a27edcfdd142e29d451c8a4714de27d41758fda9fbb28dc50a8a73148a29b44f982eb09a6176c66e8bc69fb7176c7794fd9823e0cb40924fd7872a1484294832d01d601341298bc30ce614d47eac9e91c4e282a5e1ca17147229ec4e389f505d62f0a5a4cb49175d24ae3b587631255394672889de9f2714ac7c94f79922a22e460985f51ef13f4e7e9856e9d133a244f64fd39f2214027e5c3fb0f653e4e29185210f56104e0788413007d24ae7c983bb0c660e6403b82c9058a3f2c2cc892b0f2e16a47e886311f77321c7dd4fd188623f3a495c92b1f260e647e58077072a31dc3c78f9307323f2c7dcc5990c663ee263bc5bd1f8a1e54644867f0d02199c0508b9d0a4a03340758a7514de271c5e38c7719353e4e03a8f929f9701dc6428fcb0add3f3e1d984189f9b32242a4875d066e027407b4fcb925601cc7c88501087e0b1416486331f8a15042958fcd07663f2a7e6c07708323f2e3188fc994f63dde7bb874c9f8f29d437a8a6e9f8b1d5c3ca4fc39422283450a888514253f061a4831892571dac495401d802200727dfc20315413ee63c0891511fe) (ReplayFast.packedGroup 6 0x22a403981710272403c13d8b391896183c335807b07de154c0338f9903e615ac535407b8e7a1c6c1dd863307b213e42a180690e720dac53d874d11fa240c47d8907116e20d443d8b090f6e01ec4e0877f14ce17542fa869506ca285a4e0c99111be1dfc156839e8e7318cc39c8c25038e0cec0fc8a7b13823d8c53349c19446275478a89c098971d8c7ed473d8e7a1742454c56f024e1d8c3b583bb0c6604147c8814312da22a40318f0f099e3f6c33581f3184a0c741ac8334978716741da8f9f0ec61dac2b780190766180c1ee8c4b0a5214848078537020a3e4418e8bc298970dcc2ce801900360ed47cf87670ed6180c1ee865f0cee1d8c2b7863318963186039900f044a0cec4944c4b824e18cc0828f91063a3a225d9c4d317652f56534877c92bf09a40e245b59f02276a2d9c6eb14f116763b5838a8ad70c7408d83168aab004c10d84ad9f56004a1c5c7630aaa0e2c25686670f2d133e80780f6895b0e2c2aa841d06e612b43408f8d17aa1a040338f990ece18cc3ac8317191a38e449444ad87161e5a1f6ca6f14ce29e44ed8a0307d71bb4625438b8aaa0e2c20e83bb0c663df42a083eb0cda199c3378ddf07d212147b884ad0b3216ac7e883ed0863199c3b38fa50cde18cc3c09013122a22e4728897d1c4e27aa1f6c5411c0e1d9c7b885ab0b5a3e5c2cc8fa5017a167403786e7132e071c3c08915122e22e447485fd2002298a1f5c5550f1e15541c58541083a3df41dd863307d6377c1f484851ee216643b38fba87d70fac2aa868508760e2c2a08e07083a3df41b983ed017605942e887590b5616b4475806f1b4231821f6c41d0aaa1a1421d838b0a82381c7be8373077618cc3b385b50ad616cc2e8875902220cd449443eb8aaa0e2c2a08e07017a10747be89570d0a10ec2188373077618cc3ac87671f4a164c6438a690b663dac7b885990b5a1df44af8915117217d47d1438b8aaa10741f5866d0d0a19fc1f680650716133c1b983bb0ece16d631989290c661d643b38335190e393c7de856e883b1d8c2aa8dc50b6a1072630cc8b14de29e44ed8a03040626e63768cd08b6b15e46ee44ad8b523dc220ec4ad1b8a155433d86610c661d9c63889290aaa19cc33d8dc5095a180c1f2876707120dcc28089b9083a1e5c7ae80f3202d107633986610b2619e47c7841d0b6926e606080b7068e4074034803d1b42070c7b745b58a020f9433c86731b3e16cc253856f1ed616b43ac83350132257a2d9cc850ad601d42518f5a895b37142aa86790cc219cc3018373137212b43b38f890cf219842808957018a318467d85b50b663b4c20d852498c319cc33c83e5094e31843cb44a785ce01d42538fd298c3140405e89570cc219cc33c8fad0b323182256c5550c0619cc6e28767190a01d425684a31c223e2627c875d063538462808957018a02142e8879693732d441a0831b09f2030c05e87670f2e26e4807901701ed26e63b3856b137232142908e109b8b15543018dc51f1219cc33d8fe69f13180c7c44cfb99f6148a7d0c4d314793e267cc8759062d1a2e18e8317069a03222aac7630aaa1a2c3c986751a1a13427b9cae5176534362bc8a5c99f30fc4587473f81ce1eaa343ccf90efd15563b1868b0c661d9c80887930cea197c33b85550e7e1a1c7b94929940e30547ba46878d0e405c3a68903118e29546868a0913091a1e34389289f0b035c4b04c7d8e9a3e2447d473f8aaa1a2c3c986770cbe19d43b3863318fa1cfa7b9ca7313b229b47d08a0098fb3e541f3806518fa1e52686ca1113aa363c4fe4c7d8b5215bc727852907e21a1c50a8a7313b229b450086f50bb60bc463e46878ea6240c4638a068aab1a2c3b390110d0e0dcc30187930cea197c33b8555202e296c31987670d161e4c33a865f0cee1a1c1b986032022155480b874d0cbe2c8a2aac63307ce3dcc2cc85a90b66106c2aa8de9142a28446868a0e8aab01947c2833f0aaa3e6429280f11fe93e166828d5c9ee70f9c0328f951f0a15bc72785290676106c03b82248d0f1a2c3c9865f0cea1d9c1b986330e7e1a1c494874d164723ec58488af94ae3f843bf46878c6619d432f89290c660eec33a865f0cee3dcc33b865f0cea0eec31983891646180c2a18501018202dc34388af203a070c39c501d8666044c19d4f739252406c591c74d120623ec43d8b091ee62c8a80dc54312ad3f8637a8a548e7f1a2c3c9867507ce3e5432f90110ece180c319873f1f2a18cc494874f11f62c2459a86330ade049c744473f8e7e3e447f050198962106a69bca6915ad2bfe57f8d36a02f16a42958fd3190a12ac290501594d230da809ca111c4e27ba04ec09d0075404634587930cbe1d9c03a8c85201e19d420d8b391fb718cc7ed4fe19fc215ba807c191031215ba806c0c11e1d402e19e8316a0133c3c1ab500794ae2a8452a5005815a3e1a345c7630d153ca679481d6a0073e1c0ab8c4ea00317f439382d913a13ffe1788a00955b2ab43a74c0b85e2302a7fec09900753fee1ab89449ff3083c0e24ff7948e28e44fa8b53138d3f260ee81c49f7305040364fb783d20c5a7d9c5a90a411a2e3458792932712bc642459d8b3a264c7d685ad0b56004a345c7670d153b3629280990c55394e7c8831c9a9b291c5378bb31451322e6458e5292bf0cd4199803b04361eaa345c7631f72)) (q (ReplayFast.packedGroup 6 0x18cc2ab87671f4a055c73383f114ce28e451484a71cb1104e20986731fcd1d5e1e587d2894f1bb453c415792ba26dc53c8a67147228a452386ed02ad104e2ce8413155619cc25387569557167420989298ce61d9c36f80610eaf1e5c21bc5790a8213f200ec0130039104e2ce84370cf618cc3b389290ce6167421b867b0cf21d5c1a08d7d198e36740f7894901e229746be83410a6a104c78c8f1d06311d5e3b3859d086e19ec33c86730c6629e451c8a47145229d47f984d307f6176c46487fd0a2e03343ab8aaa909b210c6334757959a07e47e28aa0886f19cc2ce8cf314f2299c51c86ed086e1a1451487671f4a39641f88e6714b910de53385d30ce629e467986ed142e1674319868913b61d9c29c84371f4a148406683f11c9a230c46588b7109a17dc0e38cc70eae280a663c341198d343614c829b063933ce51c8a4714ce19cc53c89b712ba167431985570dda055c514868513b61d9c7d28c4914e9055e26983cb02863f2c46186bb0d72055a5ecc1c717b119ce3b386728e67030c1a685490e6533b60df803c8eaf080c73946738b3a1e3c52a859d0eae19cc643867f0c6629d45148fc70efe24546098b0f092e0fc42908a46998f35f46ae4157962a2fec0ab84ee9557285c51489db1556280a3dac7b517e9055e0ab88ac968303640538b40992735045224c8d895e119a362c1ed0d8931de14f816100d11a2e23c868a98e307a480549818bb62602631c185031e048a583cb0714f131866308a6c95570fec6f28aab1d8131866f28a008fe304cc3f882da8863018c2184c4b943a0f2c5294c3186ae0c62612c0e500750aae46388e90dde324c155872698471ae43e0801f0612348c2f984ee82eb05d40cf486390c62f1a5f0c4d319c633ca5e1c29f0536094a5dec54d069202fc0d28cc696db3b742c04b39860217e2456c05b115a15da138c27103892b5e0b28167063129ae2a38956940b0bac3ea4105916e04124efc8b71072349442a48b3802e03223dec7bd1165274e1b6839e9383282c17589e893630c04277496d89e613ac0578be086fb0df47db48b3808610b23aec16b00d1042605581088e7b1bf41ff86168d9b0e4c1c883b48d2b01f403f83a48403080437f8c928d1711f42fa41058c660eec6118104875b126c1d6418183020574042459d8ec6167453d460180ce3c322cec7630ece18cc7bb417985e2303419281790126081a2cbc8d3122d15f6537856b96da29e22b4c6010d9a24d218fc0bf063d159e2ee8616893b26c424e88e718262c3a21bc529086e148a218c0c5086113d63d6888d09e9154e0be8177021913d6214842b08e61302267c19d0f85129e2ff8104887f29a43bf443b94520fec52344318b0214121f7ca75186629e21dac0111b110e2e3738ad686e715ec50241f383de3f5a093c6f518c501ee53789db14f6280c7af89f480c30184244810500f6199c09385830af21e5a03dc10500c201ec2c1848903e60fbc3348fee83e7018403d857d020a197c3cc407b820a01ec03084890ae21d9c3b5856907160ecc1b984f503e50dce2b883bb0c660f747f283b30a4214a432f83dd0cca180c2448fe706e63f6429b859686e719941d9863319da0d5c19786310dce2b6453d41f39a1a0eec31983ef0cd21fda082c76303e601842448373076a04141dd86330ece321c5348fe3083b244c3bf43b587760dcc0f980610ae2122403d83ef1f063faa1b9c76306e6018424481f3020a1dac20e83d70766180c03d83b50ece18cc6bc43b59cce14842cb875d02d605b418f843e86e71d8c3b5841d076607cc03d80610ae20eec319876706e63f9429085c71ecd0dce3b381f30ed610741eb860300f601843198677077615c47f883b30a42171c2448f8d1fb2165a0f9c0610af2160c52e41438ba6125a093c6610cda0fba082c6730cfe0fba03dc56700c30dcc2ce801900360ed41d9807b0ece1d8c2188061020a29743b5856f116639a4733843b090a0b9c69e807500ee180c330867b024e08944ef833b06660d1c267410580c20ed43b5801911660f541ec87970a82129c2e84061876a006c3b5856f003219cc33f868100c225b41f7813900ce07cc3c78f990d163e32030c6670d020ed400d876b003222cc319855318c21a04339856f02863e44082806300c23e322a9c5410e7910c63b585530b3a1d9c03d837308621e5a21fc67b1fa910c621f8599003600641dd85a9138210c4342866d190e16643198fa913a629a45ea89150ad6304c5de8e3888633e941dd863307de10c433786948863019c34481f300ca3e64345843093830f5c2d485990cc22f5448a8c131fe510fe3cb83d507ba166431985a9115219bc21f48a99f4a29d44ed8a67189229e239cc4b50e2916ae2d585ad00291a566438f7917a915ae7d289151172299c2b5897d13dd15ae4be8d3313a9154e03d87890b3a1d9c3b5855300f619fc34086730b32006c00c83bb0c6615ac1f7806500ce3e640f9868b0f0237a448a88b91ca115ae03d83730b3a006c1da87670aa61dac33386810c6624a47c58e3916a20894807807718ed154e3c7807a887f29d45148a6f148e1bd43d88c3080f701ec7da427b9a6e1d3203dc07b1afd049e0828e5280f7167400c83b51f3e22cc39e843f1f3e167400c83b511661cf43b18bc30ade049c00d87670ed60ecc1b983bb0c66) (ReplayFast.packedGroup 6 0x3daa5b6c0b70a052a062a4895701860d345b68549069a2a04030875ea02715145b1437d86960df2808c3dd1a11238638788e0a01f10647e25001957634240f8806707cd3cc629a8f309feb08641a28e4319513fce5238f85138d3fc625583b71f892ade3378219068a3aec3168ab719512b5e5098c9113fd24461a6891083532b5c0d44fef908e2f227f5cba900253f9625884b50c4d0b0e15e82b90c510afe15f82c30c511f5e3eb8a669f973f2c51a4fe3882e399a7f0c8b90bf60c043fc4fdd885e174266bc06519ad3f6e7e28b7b156e18a27eac2c90e293f4e37586af0baa165e34f85970efd00f601e803f0c593e8600a80131f410b1e3168627058e1c527e8c66f042e18b27e5c6eb14653f163168e350c4d12ae25784ab0c4d2cbe31484b30c59125e24b87ab165d125e1a28e4682af27ec24b85a90ed6055a350c5db0d413efe3208bfc9b8f29bc53c89db140629d421f8c151b8d3ef608885d09f7729bc50189f513b6129c174820319a12e965378a6714f227d45d289da9f6b0ba466e4fad88b2271a4b4c01b1a11125e4fd874b0ed625a424b4b2f868a2cbc5bd83349f570ba45d74fa98d122d727d1c63f1ef526ae36b83a085431824150860493230d3c66d46e392a226444d587c2891b12343714fa1807e00ec29441f783ee265a7cfc9f514060ba44fa8c1d138d398629c8e609ecf03ac1a38f671a090b7616e821504b139467288a0a9bcb379450b4f9794de299c2e98f969f3303cc3d54cad8c5603d46564f978c722b227c7c2dd04b13e2e226844b090a13327c4ca0b145e26f44f48f8386da2eba78ac67b06963c527c0cacd16f62d42363c6c71e413df61a28e608faf29d44fa8a790fae276a494ca5314ae28bc4948a589c8f0e447234f7b9f8a2c3a5eacbd5122a211c7bcc9f9179227a27b8c1eb0c193dbe0f586069ed70af412c494d81d625327b3cb7b066d3d7e01d803d066d3d7617a87a49e9b1b4c5cb4e3f80c607bc18a493d927624f418c81ef017e01a2436c2d1074921a65018dc31451159e1fe8566879f1bb45d286bb0d720b6431a85d31172304c2fc88f31bc60eac1e7886910da1e7c02d82ef06f22de25d2ce3f17493c662a8828b8d0a0a2a24bcf191e8e3d343c58a6f092e176c50cc76714e9125e0ab85990f1e1e0448a884318263d741a08909092e28a45d98a46892f28ac51a849714313d760ab85991472291c2698cdf14053d6e33d8b129213152c4844f59869619ec7714f4d9e9a1e2c5374f4d9e8e1e2c5238f4d0ece321a7a6cf4d09a6055c2cc878f0f02245448b88430ff223a45d982f905ee25744ce8a67145229e42538d3d0c6a152c1ff83fd16c61e844ed888b05b2329c39586b9097d3d363c58a389e8f1e2c4fa4cdf85e2337a78ec67d1dc53c560f68c431dcb096c12b82b9045127ee3b18c770f2d26fe4df8c0b13f535f63ec80b098ef1e2452e49699dca35f463b8f190f1629bc2cc8a390bb625a43b38a411e2a288a4b4c59914721d142d6854b0f1e1e0471389151076171478e836d175e271c6e1834f12d13c762e98a6698ef35f463b8f198f16285a24bc6ed092d3c565d988431ef531de6be878b18ed125e31f849698ef3b942cc8a3918ee291a6becf151afa295278bc7630f2d3c5678a8ee4890f121c2664f15941616641758a2f147a134c66f4f0d8f821e7c05383069dcb055c17e87671fb93b7605784ec9d131aec0ea8ac688b30ba422c4e598cb63c520a1c6390285371e3208fbe9aef0d247a34c238d76308a3e7c4a10f9d33ae37c8cea914f01fc4534b818c762e024cdc5a3133531a61ff8d76855718d41554b738cb62dca622c16b1e2d2d066e38f5880bf191c02f4a0f85fa3112100c63b040127de00d8f4c8def176c37b43c98c960f2248fc48d1dc91b6611086d888df160c27e43ad88de0eb2151c2a3123d201636586068ddf1bbc236861882af1d8c0ab47798efe201460646c98ef21b2400549cb9f4228ba0abc15716822974733853507e21d7c291878f019a39641a0834b0ece29a44e5877f122a211c4b08a029397283c50989f71396080c3208c689cb32d040ab8a5d0a6a1d7c3c78e59068a3f9a72ccb4114ba14d40ab878f0ebe394c1a78fe69ca7285c53789f5138e280c624856a9bcb280c6f289da9ca327e46f289ce9c9f07b48054c4383ce24e222cc0ad08b12d060ab8a5d142e29bc5238b410f1e129c3bf8915108e304c6218a0306821d7c2a587671fe5310e7c28de5138e276c2a78b12968329bc5238a39142e29740ab89f505d60db46ee8b4116ba271c5d78837161215aa5a0ca1713ea0db41758a3909a629bc4ce8a03168215ac6228915123620ec3fc87b719022f443ce4c1b9886306a708c54b16c53836056889310762d4c67e830a96bb153c5ae4ddd8f1e29726e2cbdf122536260f38aba9afb176c3b38a569af30d346e34d41869e371a69eca79094e23144794d3783060212692c2f110aa21145534c7789a61e040afcce31225026e04d831906363e6463b40c9853e01a204dc09b02be0322679c53d05152a6e2e983cb1535331e43d842c82af1d8c0ab4c4986da2b02555c78b1f192a6e70684ea92532a6c50e48f98d5e3122339c78b14b10fae52989cf07d627e20abc15714dd104e47c885882af16740ab867b0825055e2ce892914ba167420986850ce6))) (q (q (ReplayFast.packedGroup 6 0x2c2462c8df285230a4412a400f9eaa02b4007402b89961a0c22640158cd600aa009c0110ea20ed2008c0130022005475988dc988f136c2cd8c469833166c60c50818a7e16246c144dd89ba42027d8cfb10ebd2dae2998b6a82db05b42ca4caf8b0e32ba6eccccd1bb22942452c8a5142e0bc4501508f81d203947f5803aa11b147c0c88fc4a0b73f947e281910a4926be16c81d30f020ba460c891516f207ec45c883b0ff20ddc1bc89230612175c4d74e77815613b261ac52f069a04940618e7683530d3461a8d05030a06a26ddc411184236ec25482c6a04733bc765cecb0c593cae6ad8d6b01d23caa7ccc747060d00f658e84150432199459790691d7200f46518eb71f31336e1a28cda9fdf408c21b4f798a82381a7b8c37120b52b6e5fd8adb111d1eae77887aa9edb087c7afce43066537064fc89bd1f0a282a4c4cf6b0956262264dcc9b137932de65b8aa69aef024c6704bcd945e312c2754a3b8b3636f2516ca29138e276c5018a39148e299c6668041179a194c6e08428909b21343914a2b945a28ec5154d4389de333651483cb14cd28b651d8a2c993b1414151831886ff0dfc1b44c778b6214d429148ab8f1e31da315c681162511be4d28b9d00ea3b4a121c2e908dd061e3c08fef1229031e52e803f8ee218ac01f8cf30a5e1d7c1a2878b030e22ac0268b130f122494644876304861dec1d9841707d2019403380c71a8616642dd807305c609540fc876519161e0448a8847192b0c8c4fc477b8a4a14840c88c9c8487090c3bb8ccd07d11dde0328067018e005c0fa462b807e14bc3bd83e507ba1ddc6448bd503d6078403480bb0c552f563b786068eef13fc3bb8f6e830f14bc01f875f068a33cc0c3877b07c626943b88c8917834234769477b807e249427f87771ee111be1b68d451781061e01f8cf30a5e2c4c3af8345030e1e2c3c4846f15a22b0c1f885990ec2321c3c08a69122a304c52a861714b218d4529446f819a00fc2978b130ebe0d143c5878917a9061e2978099211e269201fc78b0f1214bc33d86850eb219bc01f8d770ef603ac68e8afb134a12c44ba846f030e16ec61a8397049a0ce23bdc78b0ef613fc49289a5019a2f563b08f7914d2333a3bdc78b0a5e1dec2928521019a16643b08bd48ef7019c705877a807f00fc3bdc771124900fe33787590d0a19ec4d2908f1eda00fc27f877b1f6d00fe29786850eb219bc4d280f101e600fc290878b1912031464a800b1f6e01a264ac48b07b201843b28f5f0b76348403b8c94807f0ecc5ce803f00ee34843b283989edb1a1433789a50cf6423c0788f6d1e0a382c032858d018e32227b6c52f0cf61a143b1866f134a423c07987590c661e2c3c485990b7601dc7b687710a013db6078804d018e019403183e905c6006c0fa825303f21d847b68a690f0a29524d2c52f134a2b0a847c52f193a423603a8191173a3c1264eced301ea140400c858d07d102662818f3d0132006456190190a4922ae4558af318e602640778c9d0b762acc25a82491e212db62a48b6c99071ae4641508b83de01a2681c21915c52b1e3688f5688030fd41fc8a8c850b0eac200422d958e1c9c6818285045a3ca221cc439009d3c2e2d78f0a91ef0ba432788f6a113178c42a4e4187e2390272bce5701861dec00583df0a0d3fd63378ff497b32f642774cd599aa2ff2843c4ab08cd133e1cf83a1059e133a224c40b07ae11225cbc0690e6e2e5a550ca7714da2a845394a3b89aa134c51d508583be084412b43d388160f4a841cca90432390a051c2ef01453bae3318604824b03141a685491dd604927d0c52301d23e82840c5e110a941e616c8e9320f1203e25f81d7101e22325c8c5d50d5e2e445fc4757947218cc330866d1f4a40fc5338757145141fe0f78606803b005400e507d8cca39120a4c1730292369a83dc2eb175d41e60cf83a4a0ef0b640ff8da7074922ee45d83228653033419450758cbe189a728ce5114a941ce41c8f88a0e32e743024fa180223e8277ecefd0ea141be3e287a501b20c92836ca5517d2294a835c1ed0d92402a149c29304e937e616b86b30e4d25066fc8b570e4e1c94748883e84bf0db4175825f128236d2834c2191e81419e07390388eeb00dc019877512fd0b5635982d50e4d3a8e01b80331d4625fa832c6550cae2732831c213165d411e1748ef29c33020c53b904714c5020e0418e1913b141868148a772057298c3278a24a05340ac8148a26a0bf289c1e58a649897312c517502b8c9240aa82ec31503d601a234ac695107e1e8c1b7839ea0b70dbc3d140dd8066037282cc66f11c1415e52a86431439415650f8a2114bf193c52f50538baa3bca567c36d159d3a563388e94a0a328945dc8a62a09f3bd43a7504d809209522cec6690b39412e2738f56a0930d0c02482dca08f19444eb4ee785463b9a822ca67171229ba780c67d1e01410e33182a0a083079c305503f94ea1754533503d88160ee281dc9f10c9227aa81cc33f066940de16f81e904b540d67ef89f4a06707943034a1f8c6e190c50f503186923b8a817cf250c4d40b653389f51cf6276a815c655143d40a63258a64a04f29e43248a66a04b29e45fe89daa04717fc0305021992227e280fc64f0ca2273280bc2171e813dae1db86269c6b276c5338a1713ea0b640e9836d05d62de2363c6c71c6a) (ReplayFast.packedGroup 6 0x19bc03682130c521b9c07b8ca308331dfc1c3c915108e2c2a04dc4190ec622ac3cb834b02ae24c433788ab0ed61d8c2e0854b0b8e01347a9806d070e026c2b7438788c20e1a20cc34b02ae24c433788ab0ed61d8c00c89fb0b82152c2e38535013615bc2558419058d233e6b1877e907b316c52b47e7868a3b121c3c3871ed6421a257c4150c4d0e1e2578715191a01cc7f8431382d20a7c18983868ef70ba45bc469f8cf63d2a1dcc9c714720ee451444519ade15d455187e6877327d44ed800d14cd0a0633d8cf314360ee43b082808773006c00c8e610a7210241a285210a4a06446564281807e1e2c517803f0f161dec0ab90c905021e2433d878b19e61dec50d8f5914aa295c2ed8a59137a25e450e89e9015a18fc27783bb0c1218140e386ad18da20f446388d30d3e114467c83b885031e2401f867b0f1633cc3bd81571eb2295452b85db045617944478899119e210452c89bd128e269c524897918da071c30386ad0e6e1a8434f8281035e0764405814708a61f12636c9e9183a1d944e04a1b9b1607e43c4877b0f16142452c8a5518da336c50d863f0dda1d84462900698db19ec3c5803f0ef6362c0fc8cf318da32526c5c03f0f121dec33d8cf30f161d946c58c6d191629647c489e913f238e441b4d8b99e61e241a28e61009a096479082bb1b423ae40364c6d8cf633cc78a834b218d2bb61098ae28ef71d943bd47398e721c5403a8c6c8ef719ec679878b007e1e24576862d19de2c740fc8883009a39c43bd4aed9b1619ec20b8c5719e6104402687891e020d14373803f082a2aec0f6878b19162bb47c44d8b882200fc33d8415157607b4679878b03f2086464ac7650ef7322c83988451929115622a8ef888431484292877b03223b4c28140ed9092231c40f8845116e174c1018ec103a637ec2108d8a813f027c036403b81da00ea441c5390cda10446db84b52175126e3c58a0a84c7126c1318829110601ac2d083aca1cf1a3c3c58a669e9b19d47a650e593ae316c4ea50e3944a316c5114ecb9d96189a18fc349063d438633182c6a1b7035c4264e71869607b483e825b053a39c27c5d0db0ebd39c60f68e7091bb237429044a98a7219e461084111a9e12a47c54d8980363622478c29905c102fe05f833f063102e605c806c8dbb1b7483f442f885e23c286fc65917f943761a6854f1b7d436e29a8796a117422c18b44cd8892102c26684a919dd43663378cf2a1af19e45cb50d589fa32142b750d3843219ac7f4c33d19db390c7934c238a8a3b0a4b4cfe90ebd1c1e597862d19e23f3c4b446238036005c67686230c0d1c16382870700212e3e2238309003e0c2c17783791cb909361a38d051ad22e3c1264abd8ea223f441c8b15015a192435d90d31f0e2af43a38c22a1a702b400f85f301460c2c0ac8e5ca1a319c41a2875f219f152c3cb50cd81ae36ba1e1c7a107861e8a724c2f11c9232427dacfb50f01193616c864d0471432e2a4834d01860482862c4171fca3c12744cf7f16a11bbe0db86350ba615cc2ba822d0f8a397440a85f91e520bfc377422d8c6a3a2435d822c8ddf06dc79482e90dde08225dacec509aa192c1e5822b0bca1e2c4ae89b7133a271c53786ed0ba61dfc48a88b918261fe42fa85f9208a06c435d86b907ea43142ba8c83176a3ca2862c3cb218a27d445c88930bf213c40e380a11aa1432626a8a48a18f398402650c59172224c3fc8ac9060213c2861c6ed056d38e65848a930efe216437386ed03f23aec52a4d978a823c6c2808d81017702ec0364d2b85d2307260dc341129201cc0c782251c7106a6695866114aa19641158c13108e207438d82d9035227e45048c1a8353107c115804f03520d044de899f038e365c18b4d178ece3af435545dd8bba345a780cf2100e61b1a148c3e31e0107760ee82911f91111620583d508894306008821d04de1c3c1654997843a265c31450bf882a42f629085af217509a6033826912760da285dc525211a148278dcec91e3542e600890b78b62148c0c185d0a16b181c30281ef07ca01a2859c0c50b161402858c9970e721c542598520a15f3f947e250ad8cca3b8a855c70d0e1e0042631cc6316f540ae522884d149d40a63148b2f0e2922463758a7680df136c448406d80da01ba038c74d205240aa037c07100de0042854c9c5149e280450a8a450b36136c60550a79dde291a611c1591845429610c866b1c51428e3858709002142864138528a13f166c528509d8ae61f0284dca670c9a276a84cc9cf0c9a294a518ca310c9228d284bc33f1a09425627e850107be03140344cd38dce334a072c93f0a42148c07280e91fd63cda349c8fb161223f44288692a1272cf44b0402b8a9a01240154f3d88362e7400c8f3ca1231b443d34eb3837e088a6f9c0c30a8637ba6d7cc5515ca1c8a448c59b1122315265ac7a11ac20eac2774c658cfa40c2570c4d50b363192093c59b024d283632c881f10f630145708428925b19e448583e3125a113c2e48dae937f28fc4df8a0c95670d0418c48eb8a5e10443368c7311bb2acc7c5443999b63c52126cd750a7a06a46b480eb049a10e429348a3996a28c21dac04109e90b8e3a282ed05de1e9468a87d10dfe186200ec29d05c5004600888ea802706741d0401191ba004c45180110f1a0072008c01116de0ed2009c01311f6)) (q (ReplayFast.packedGroup 6 0x18cc5bc8959133202f42898509082a30d455d808b1402071c0f682f10efe27cc48a89131076211c6a3883510a234ac53d8763149e135467185e30f421f7c409862101be39cc0fc820b054e40a2310c5a1025a1a722e3c60f1176334438a82a70415144e53b8a730dd60fc4522877f122a210c51d8c26896718cc53b8513144e418431f865914da27642e386a9170637c45d99083096633c41a18fcf076e188435390291faa3ad419d46a994ee280435483f1187229cc375877f122a210c6118a451986293a646d033016d30e6522876700de293a354cb7905e218b431381f90dce33422e3ca770a26289c32c89d90c7e29b483086330b8e30d450086a91872416c2904c3994ee29cc3758b790efe24544238417082a30e47a08c6d83f2324261cc7151d6e01cc5bc82f114f61d8c76885230b7637fc05d87371ede3c6a61aca77144e19644ec863f14da41843198b83176600f42598fd48b8f171c354c52b14b5171e319863f14da19644ec86a911c2171c29285231e4a16c452d45c78b8e3cb481745c780ea171c73e46a983c2084c30386a9038900ee01d8c17826a027a289c513174f29cc441c76114f5144e3488883148a144c2cd8c26910718cc53b852d1d8629f45d38c731fca0b1a289ca770d2218cc5fc89151226210c60b8a01186a3b0c1f18b8d0a8e0a84304891f0a0a144c0f681e7018a0c44025806d00d2220c1e98a6c8a272de41ad89f314f60bac3b18a4f09b6144c1f8892b17be2c745364c358c662de453b8a6514fa020c2ea9083067a27cc53d82eb0ec62a645274c1794ee18cc5bc8c17184f293c611c76314f5305e1908bf9122a14241ad8557182e299476185472151305e26d82f11c09302e2a185011b0202da5d9ca6d0c6619646f8862c96f328543b2879296db0b9c25285af0a412cb61f885990a412b8e29b8d1a8f9f34fc3e7422d80b208b2516c5bd145911460558450824f176c09348838c7a220a076c65301d901c63a580708d3f27047c4414580361a7a05ec01b1e9501b605e806c827704ec0364135826a01b209fc13f00d903c6078806c816f02dc03640b5816a01b2045c08b00d9006600c8144802f005c0a240f5802e03d207bc01701ed03e600b80f8923b276c72c8a288f7329e44ed87b9145115a626a8573078e313a0c3c1870d961b0c3c942bd89aa15cc2398c4e834b03042c5891c830f1d9c38086cb0d8615a455b82bd15c629744fa8a6f14a228e452384a70b360adc48a8843176628a42a58cdb1406061c42580cd034a309a571c6cb0d861e5c55b867b0a6a336c36586c319e615a43b48e5288df27d45018a391f3e0ba46cc42bd956e19ec2b487010d862b8c5968cf30a5e026466d89a5057a162c72d846f1da616c47824b2d956e2b8c3b386cb0d8625e2571c67b18452ade36585690d862a8e3b48fe6909728ac5288a031616271c4258a46953b02840668120943719e461149fb8b16365a4c9ca0b13f226f46058a3c92e3079c0e245698ed215a23adc75b0ba115a636587670d863d644b885691eb225c47c58797121225e653c8a4714de29446238a2892e30d044694969942e280c5238c0b138d234e5378de5182e15f2441c6410c7e276478e8a26827b04f403647d383c23fe2399c4d315e91c36008870d165919ce2998f0a839719440e540fd824a01a2064c0c3069a013c09280fd0ce61ccc1f28e5501920c6a07ed0cb069a152461c818316da3d0c07e47b381863fb2113c1bf044d1ce661c85cb12ad19ce1a6853d12ae30d42e58c388b8f105485d45c18ce629e22d5c66d0822334c5bf4467868e14f468d8a890b5625c423345ab8a7a2a2420b8d1b03263d9a261cfdb165e3f941988f2288cf3cdc28f8ca2870f064c7ed40ef8cda03ba15ec03f0f2d09260618e62828315144b440c781361d8c36f80c700c21d8c21b8a5c818f1d8c04d80c7057a0d2c1a289f514060ba478b843702820eec1248a46857b1d8c3cb809b0a821d7a124cfa5190e29d45338a791f8e29bc31a8b910f66142c3e941418af215042d48cf3162636b2063c0c701361d8c2a08a5c818f1d8c52e80c701363b141a28763126211847bc84370af2367c4c9856f0b3216a41c38780818f026c76287630cde031c15e8249002218a43138213081601b40a08d7f0af216b486a4249881e18bc124844d098613143cb40c78136031c15e8466818f24c423080c70b5215e46d64467813619bc3b1893108c229747bc84370af2367c6ef856f0b563f942d6900e88c3152420cc34f1d890af610b8eba81371d8c6ee809b069e055c78b854f1d8903be4418b7e81371d8c6ee81570ed61d8c077809b21a2271c81f8a170b7a291c6928a02813703bc3b1809b1f4a299c81f8a39138e29e42de89f514523334056864b153903be15e8019002e1d8c7d2809b02ae19bc3b58f170a6a16a45478b771fc63cc402680ef1916004410b82c304aa07d4033806308ce33ec2b88a67147229e45018a29199a357c3258cc0857b1dac0ab85c1057a3aec0fc809b19161d8c53a8a7914061bac66842bd82ae0af423085c101361d8c37384188b83055c3378ab7170601d4039871488c3006c3378f37095e3f4431682190e710af60ab8763013619bc0369063042618a438a82bd1faa01cc52e815700da084c33784610a6a2b8c5bb804d01ea0d1412c446182ae) (q (ReplayFast.packedGroup 6 0x14d485f8b13166e2e643c590b3022615e42df85871d922b0c1f480cd002e140c0368ed9072e09a461a81f914f2271c50183271092207c5148bb713b500763c585352166044c026875902f23cec281843709fa2b0c7648017003a364c11486890f7a10543128011091a01b41c88c3484533edc5e1821504223e4a00ec4370b0e3af429a90b31586005c0668ec90f161d640268ed900ea01cc1cb848d0d12106c1be81e90036126c1148253092e1c5c00e80870d55125e5018a69199e2582246cec90f161054312806d04d230d20bcc6330f16044c1dd8e0b0766019c2c384850916396c030806d02f216642d785b10a3e106c7c0866f0c4a069c2468769095a3e940e390e7172617f2246c39521821db20bcc53521662b0c69b8e68822714d4089834d1aea05e44ab8f430186172c2df85871682382c7824179822614d43c5817913224374027848d11a60d340758b511ad23dfc631448da1ba14d44c8878b069a376c075893682f3044c6ba878b02f21234337811482f305e4246c1130f160d346ba86891472055c2e080ff14521e2c29a8a67176a29420bcc1131aea0d34337804f08ce19bc24d878b0b8214d40bc82d913b505e607f850902f2280c1b8899d136e1234423885f122a0e945b08df70dae369a246c961019a24da0bcc39f10be217442d8847106a2c244ce89b714060bc44b08ca51d5205e43bf41138f16044a0bccb611aed044e089848d09a219bc0bc8497140627d42e085350b22148c0668bc9108e245462d85c58ed229d22c8c5c10a6a16643c085911229125e29a8d9315c616bc24b45919826211c5338a6f11e60fc42928cd3019a2f24501417982261234268866f13ea170424d8a6712ba26dc5148a6f0afa34f448a891307e20fe41fa8847182620d46698b8502f2280a268cfe702260452246c1130f1633cc1b9cfe7022b1da445441138a6a26446ef8b5d1bca42f485f84171756044c08a85bf1d92148c07483731849045629a875f217e42f420b8c89022a030405b85b11e360dce00881e5132d044e6ef85350ebe26445ae8de5217e42f420b8bab02261e2c0279001157624040f281bf034e315c1b990b71fb643043b681150b8a147c08f80cb196605a41b441158a6a148c08a875a86e72aec0f2859109a2148c72586050a3a430424641138a6a16a45bb811502261d6c703837309a20a826f2c78b1f75377e29a8991009e1e2c3ac893701d619847dd4ddb8ed2371a49bc9370a451476164851c97572eac1734db797fa243e48782b69b5b1dac24d4d998b5e3a6a6c9c5b11b25362e30d82b30c2d35fe19f8e549a5714bc1a383410131018603084369a4b0cc43184cfb8b5e16c40084cf98cd608643174a5f943e297a5cdcde909352d96179908880330d0c00c4b058a4a148407490ae8313105420b908e813b428c3a0401981d62d1200bc0190312005a00cc09d031200623dec52b082e1482244c48907d11bf65cd86fd16c911d602c847d08ea0f0c69987bc885b0f2c3278743160a2ee40e981d5039a348c3dd87c108fa11dc279842d015a010a669c537151133061748ea8997f2fd42758d7b1cbd32b62cc8c72992b24440644c8d9d92141a4fdc607216a07bc0f389fa98db066c1d24c3986820ccc566818f1d59309e1a0821f184d30d621b8ec90eda078c13581c4984f0ccc5668c23831e03da5d9c6d906752e9e0df81f096f31d9c0634a0d8082207c5068cfd169d2d2606880a515e313bc6ed810a952310447d94a3b80822bc45a742e584d60a940e282b905c923361ee80f1134922ee2438b8c8937126c50b48838a921d7a2e3c1cd0b8e38ea435c68b197d20c625082ad0f99192e32586bb03a2352a354cd6915c60854413469d8a722d8c0258c210cda104446e85c31ccd197635d837703aa38f4548462185de029c18445c78e861d1c4ef4581902e082a1e1cd650bee17d40e683c28a27030439b860507ca0f7464680688967181c85a81ef018a14042c785810ed90f462968ec2817b18cc5bc8a77096628dc05e8a6520c229f404183d1148a144c5008b8321061b9c1a1833d138a27cc3bf836d05d62d22289c2f1184e2a642ea8ba687a315b452d40bd896628dc3198b7914ee02f44ec86410cb229b4513851314f61d843b186dd14e6293c5cb86eb09aa051c1e88a0105e21dfc48a8913108e1fe46a3883510a2178c31085c7148a1044636862c8b8f1bac3bf891b0f6e244c4288915108e25644cc89b30b36226c648836f03fe115454f43d1944e1b745cb8385028e1d8c52784d514ee1d8453986eb13b217945bc8959136602fc4e2877f05b2245448d889310861edc1cf83a506de171c52d85730f8a21ac2b68a452056166c08084ef10620f422e3c9c50ec6293c26a8a5b09da0404815856d882214cc85e45138ada2de205ec4b3146e29dc05e8a6d0c7e289c4418a7714da1bb45bc8a730bb6144c78e833d14021dfc178891514f61fe43b184d5149d144e5368a730bb629dc3768b7913e629ec1758763149e13543fc8c66817b18cc5bc80bd0c5a189c58e81f90dce28041788cd0817b220c307822b0bca12cc51b863316f229dc53986eb017a107c208865d148a233426985131402420c1a1833d138a27cc3bf836d1c1a2452289c811081e08ac178877f122a211c3fc85e30b8d02f653b8a730dd6183c11584b3146e) (ReplayFast.packedGroup 6 0x2944537909b208a0b645fe81310e561ae435d8493097e222444587cd0f4615d40948e228263080437f88c481f716640ab80b90a9601945378a67197a34f205cd09f148d019603280b91546019407d80b9026214e40258679083e092409a815713ea25744ce89b713b6294453c8a39138e29d453782d909aa02b432081cf0342304c0b783ef0dee15d42b983f10f82113422a84b918a5068653c89db0c820b644db899d11ce2454113902482df224c60984f11c820fba07dc1310172012c032867901f63f9c3b58a5114f2291c53a8231122a224c4218ff7198629741dd83f1124d03ee05c8065154502e6098804b00ca19e426680b9049203ec0ab876b026a126c3bf8915108e3fcc501416d938627fc7c28a4281f702e433c8065099a04c402580fb1b8e04d633c8dba81f702e4124867900ca13340988a511406291c86d89c6817301943cb867900ca133425487690172079c30389970e021c347ec81a105aa19e40f386070c12006c484842f0eb61a9c2cc8c570f0207e448a8847114902e633c8065099a1da424d81310096152c26484a912121d9c811840b0822103c0b680b9063a03ec0f78069026a00443878c5703f2291c5288a0305e2306205cc31101721c0430340fb8096132418e81ef00d2027c07d818300e605bc11185710b923a7c22786e707761dfc48a889308fd05b6515830d02da1824303842f0e02059c3ad859912d1132626483e1089d11fe23f8a38899b433c5cc44a98ed2019446941319af204c216ad0230c5a33bc353862282630194551813080cb1d9403242278e5638b46fb845508ee38020e7c2d506ee073c473883b0615069e3208915122e304c47486f705aa1f0a032caab0ec619e45ea86790dba435c0328d790096079c0d3878b099a089c5cc83411836252429c8eac844f1e2c33c87651af2012c4878539081223720d3c7650cf21b743b081e704f2435c1c28d7901722acc0d3878b072a243c02586790a722374254840d044e164c1658011125b39f460b490f94562d9c4c9484189362104486490b8cce38a2434c1e500d10d3e44684be8517243c3954131869e1394098855114a2055c3b5891105163f9a1a7cdc30aa21e5c51c892d12160d3c79f8fba826335e453a84d50492154433c841f10d225744ce89b713ea0ba43bf8cd1122a244c48d81f91076211c6a387f910a22f7c3db8bd108b62f242f18a6f0b5640a4523828b054e2f2c06c8e270f3e427409841178cf20f8c5a381171ae1035606a80d1151922ee5068848901b151479f4777868e220a38bc4d517bd092638b824914f11c5e375824914e91c4e64f8ae50a291b865ba8c048c5f0fc466145cb81e214922cec8b7162a2f642fc42498f16358a092c34d0a92049412440618a8201843af4591894e29ba2c7c3c50bf11476375894a8a2f19c45d644d18b5e004225ac41f00e1115649987cd1d5e3892098c4550ac6157c098859f1715026629786610cf2026224bc31b03de1b8418c448da18630545c2444b87c619e42a2844f0896129445d43d98de2167c61b439789fe0e0c27f81ef063a13fc0f7858f0e6e13ec305437d9ab614ec2088d4f0cc603a429084b51e6907d64e481f513e60df44f6864513ba26ec3a788fb1526080c1cb8e6b13c90e5e47d8b09166a27cc48188c711f62a4c1cb80cd0c8a080c1918745161a186a1cbc203064d0df64fa837d137627741cb90cd13c90e5e0fa89f3091a27c44e48657072e0df44dd89dd134225ac59389a30dce1bcc37889e907b2240c47d8907103e2c243db878112661664035880d092e27840208b4f1e5e30140ed81f90bca1a3c314449788222dac76b8630891b1e344f443d998022f9c4f08d4f13d50e5e0fa8b3313e50df60fa89f31392279c1be8b3313ba26ec06b89f3164e1b9c4d0892f12d62a9c4d183270e8a1d1c17a81f905661d4447e88fb120e22dc58487ed15ea1edc64f851715161f341f887a10c5e0eac71b863313c2167433189f113d60b642fa8e9319050df64f389e503ea27cc4e48b270dce26ec1be83971ad627821cbc9e7134225ac020865b0eaa23ec4828b0916e21d9c4f786fb0df21e042a985a686fb1d9c6b94269941a245a0facf4713d1077602680f500ea2e743308dbf06a2021e10981dc803b07ac12a4017822614d400b801d0b7e161c2c58ac31e0a38847048502803b005c3c58113009a14d44928e5b0142367c0fa83b307d20194033877719ae359c7fe8ac3134a31dc2cc8f25003a19bc3f3821704aa0dd404383690936322c3c089151076344c4fa401d924a07d41d98e5b0226005c1f480651ace3ff459b801c842b1da44f7401d958616643c58fe7124a0eec3b4801c83eb044c00b8e5b124a0eec3c585351cce149411485af0b62019403180111da60fa400d81f5042a1d7c1a28a6714f2276c7f387130b890856050804d0eb209a4723821504a627d424d82cd05d60db457c830684d31a246d286e70e1e1f5a114c9ad1ace3b320bcca791d6229d200eca6714f22e4453a40178a6a42cc089804d002e399c29285af0b6216fc79d80111cb63b4c1a08b99003a1a241108f030a3a18c200ec2151e3e0aec12981e903be01a41ec80f0802f1e2c29a801d17322c4c00b88d30ed214d43c58b131151005e29a801d0ebe42fc20b8017124a396c1f4831100da12144cb90b8802f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f446d43cf80fa00c41e7483f806201f441f48ad80fa22b22d3c07d0062169a27ac07d006213d2453c07d006225b23e8c07d0062237a3e7c03100fa33a23e6c0311ce91f26018807d1d5d0dee03e837a8f8f00c447647c58062229a014c03100fa00a2017c03100fa00ba3e1c03100fa2a7a3e0c07d1c5d1ed60188d608f5b00c469147a980fa00c467547a5806235923d1c07d00621f3a3d0c03100fa33823cfc0310f511e7601887a08eeb00c43d246c580621e7a34cc03100fa2a2a30ec03100fa1f422bcc07d00621f322b6c03100fa1eb228cc03100fa1f1a035c03100fa01aa283c07d0f91016e03e805a897301f43e244a180fa1e8a241c07d0f8110ae03e8d1486fb00c43ce420780fa081a186c36d1b950a0e80f8d1f13a108ce35584831a2d073e334856c829b0cdc611833282233b2429f9094812f3b2472d40799ffe285201bc07d006220d4178877f0f0225846628ea9094233840358097012620a442a8ca506ce0a0c34c4035948e1ed451c403386c20d9c0a68d8c806300c44d9896e80630df44d38999006200cc01b811112ce00d44bf89870a56073c4b1807912ee196c5b987550142240c43d8c29061901e61be852b1b2618744c689a7133210446398d991e7e1664008898b0442194403c8c36839f0df42958d9312ce18744c68afb136e073c07586d9002235a419d896b09860e4432f8e2712e500d64c389a7133204444b3837d006200cc01b80351316073c5f3865112c6240c48289a110f62dc426d810b130602842bc8e070a0a14fc1dd830d12ed00d61be842b12c600d44bb853f097100d630e898d134e266401a8031006e196c6008e591206071c40f887b180a0c344ca83bb046510ae1be861d131a269c4cc8035006200dc2a1842b12ee196c60085071206071c40f887b180a0c344ca83bb0cbe25d418a442b86fa150c2154507934e266401a80310cb62e5460044b986fa10ae30e8f3f1319073e1be89a7133200d4018898b17ce1944481881f1bfa08f44b581c70f65044608889a716622662088c1110c3a263483486e715a904461be842b022225fc57d84b912c504464d389991316073c4bb864f0c3a26342838963068604445a24507806e262c0e78977134e2664327874d11f61fb4661898306fa261c2bc80330062240c43d8429077624145b88dd3021510ae4c5861d131a10ac25c896306862d1225cc9a71332262c0e789770c9e1d3c4828b7111f61fb4481887b06fa00c40198037130e10a408583bb014212e44bf8cc313063a0c4ce44b986fa37fc4ce442b934e26640e789770c9e18744c6837d006200cc01b811112c61d544c3890311f6241443d87ed16e210a408583bb014210ac20b80f31bfe0044472879288570df401b897f19863afc4c1411186fa269c4cc8031006600dc075897f0e9a240c47d887b0fda10a4215851919860eec25c89870b32260c2a185790ba2044428341cf8c3a263410c86710d8a1dd420787c312c60d0c72181ce8f8725fc4d3899906fa00c40198037130e1d4429f88fb120a1fb45b88cc30216260c0508e068eeb18744c6867115091b1630e8d0313190df64d389990c3a2634018803312f60df44b389ad12c61d444c3890311f6241443d87ed16e21dd40858a87014225ac4d9896f04321b1419e8b7d1e4e262c07989eb12ee10445478f110f8616bc8518fd49367269c4d949ad94560df44b3897b0c3a263401a803311f62a4c3f68775003226b24f5c9a7133200c401b89ea9457269c6c3437d934e26645988a8d134e266451586511316196c4bb897b0c3a26343f6837d0ee92a364d38999145618cc32d89770cae2654115897b0c3a26340258751130e23ec26587ed0eea1044299844c945725ec4d389991d46269c4cc8a2b0e9d2a1e01880331c2528ae01880351206207c11e81c711f62c2443d861d131a25ec4d38999006e30144ca877f0dce35ac4bb830d0796262c83a865f125d14ee33884110a762c124f5c64f1ad9279e3309030939302b42dc49b78b5e2b8a4a6c343129926ce4cc803500662ccc19349ad864e25ba30ec9870c3a26543c6899c8c3b269c4cc8035006e18f4376861d150d232e46588231809269e4c3878b133926863a98c031a0d265e1798f5c932708647f445978dea3dec1d7859692d329644e78a09180924be30483b3157522964fa9013145101f64db807d114901fe1cb850507ca002c18e407d80fe01f4497875092970cf478e4937818635540f48f0e925f364448349278c8a1d3a092c04f0249243e1a0893891bb0f7411348c587aa13f2240c6c31a1e1c0c3b386ab09023af469648a593661e2c4d3488b81e63cb23e1c6311e5a0cda39fca511986291a386cfc720891a760348ec916d1188e2998a908ae3139c36a900c899b2bfc60044a98a6e392a23fc99912b22a321c3cfe5070d0c4665c8500861b196c214411d9ad2047468242d598e62bcc0c880f4844f0e5c69d42018bb20bdc3ea41a181d60cec11081a10021073e781873f0669068629b8d9282a305440aa810e82df1dfc5588b4e826b1e5c09a82490ece03ec488869d0cda13344e38a03148e4334528413581f6244434e866d099a04a64e38a03148e1dfc06b8915109a211c5288f851b5903ee032841f02ae28e407d8a790b221df448a8913122e304c42888e912ba26744db89db14ce) (ReplayFast.packedGroup 6 0x14d433090bf1576071c08689db008236fc51c89f520020d440568d93037e130c6d1410d99b63d6c23740f584b6044c4e3804d0a6a026451c8a6f02ae0ad426a80f50456336c21c8a030ad627d41748d5f158224543fc883906ee211c60e8bc9019e0df207ac0991472055c15a84d504b628a453785910226271c2f289db008203d417e84510ad6276c53c82d9145218fc4ae8915122e207460988e90d7e378c812872b051a11dc74384b882171fa440e810b021a3014052819b085503d612d8113138e28a44ed80410b22026451c89f5015a0614066810b0fca2c2407a83f11676399a07ac0991472096c08989c713ea02b44ed8a2900820614066810b0fd614d40ab82b509aa03d40ad418584b6026451c85350226271c5148157056a13544ed804113ea02b407a85910a4614942cc83f1185a056e12d8a2914f229bc31f8113103e231c1f78ab70c16071c35f4119962e13ba07ac3bb15e203342918e2b0a4902663cb80f50cc219ec04c8ddb11a5026607a867b0cc2096c089811902b6233404c415b8a5e42cc1a08f1b0a0e0f74300411981ea19ec4ed8a7905b21984537811903ce2fac1b5815b0ad5046608c852f1b2603d433d89db04b6044c53c89f501320f943018b6d03ba32240c285d10b3216bc6f68555142d077607a825b0226026430185ff138e19ec4ed8a2900823fbc33086330b7e3b2478283f103ba0e24172876c83bb276c5378a790ed2257c1f781f9119504663ac80f584b6044c2978a79168e08a400d80f51b260d141a089db13ea04642df85af191209b424d82eb06da36d442f883b062104665a383410a5e364c0898ac31e0a0cbc08c8d2b1e7a0f9425281dd1d9201a474e809683bb07948198297038904663de8629151a3cb485881e5012d03d6114825b02262d1c297811915863c1407a807503062eac3ad8ec9054240cc0ee84fb1dcd04665a385bf0b5e16c408c8011057e08744b887d306a108a612d8113168e013429784f10b7e16bc2d88c891b02365c008806d1d9a02ec20d82c3070e08a41a881eb104e0952278cb47158613c41a28341202203c2278cf0507e22b0c0668a790a5e280c27890bf1cfa3ff47928e5b012e0afc2c3858b0cf224544238bc913ea3b9c4fd467998b61dfc53a86e70e02345a278ca7904b628a453785910c7e31bc61f877e84b719e412d85391d86096c29c8ddd0f2e19e460f85e512ba28e4032822b1a820d141a58a0313ea0ba431182b509e213542ba8573101a216c41b8bd11f3e12e440581d9036639e2311c62302ad13c633c825b183e37740328345069627d451c8d41138e02b415a84d5101a223c41b84f119fa3e7a406cb090ad61dfc53786e716fd096e6ee880d11b2096c0328d41020f271c51c8a03148e041c4fa884b08b21dac484c36d09352036406825a91b3096c40688d9068a377403248d99212297212dc8d914ba24241a2825a91b3236478c8d791bba3eea46cca5d0f1e16440944225837e0892220c8250d31041e0f6866f162639c43048a870882041a2c0c0a7015e2652262c79f0b01057608f815d013d103e20784c50899096632881d31649095e12b829904b1051637886988233249446c8c88820f05140f68f5b020e013408c8d50934b07e43738ea684b71e3c50d8064820f07b433d834b04ae096c15c8e71020e2fac77242b594a21e2c52441bb836e06ec15a49498c3a205410440e38346038c08f44818cbe1202268c4d11db11c266b58c7315e619a4384908c824f0fec09341859d5606140c1833491b32f044d24827a18a084c10b8827002239f456146bf8f72271a136c0110722367c11480bb02d209b41b44229845238845d9841a8a0f03c44a444438722368207ec34d11060f7c22180fc8897141c46c86be824b04942a28e56822f00fc3c4878b0896045c0254abd8dda36da558c3491e892aae0368500954701dc039900e8dc3296450e9021137a273c02086e0953f09843e74117822e112a548c0c306923b6a306c3e50c1920ce035883305b52a362918c451c410a7614e8a1c8c8f28744e7865914b10a763238a54803b0a7400e4a8b865e027a543c1ed12620d2c62684f906352a16612811e892f030c19f8531092d28ae1f8907493d719dc4e8c33d1dc526ce3e78366935f0c4c30549ad927e428c7328010934f19d46c2449d948e14ac52e44998bb61bb424e877d122a244c60988d10c2e12644c04891849222424d0c0c500fd2676373906914d11836369860c912322445394785866e07e43c24999984a148a4cbc7750c3926563628482931b0f2c56485f5051a25aa4c5c6ef17091ec6066891b02461edc0cb83a488ff29bc05c859108761ec482240318062265a03ec07d08fd10b6018807d0859069e018807d034d11d6018807d08e90356018807d01a9261e018807d1d8d1156018807d08a9260e03e8031197d0f0e03e8031078520c603e80311061098e018807d04c508b603e822c92ff00c465a497b80fa3dc2377c03100fa1bba4bbc03100fa2af24bac07d19051006018807d080125ce03e8031171d0b8e03e803105c525be018807d1cb9133e018807d099d0ed6018807d076925b603e8031135d0526018807d029125ae03e8f2892cf00c403e906e8d2b00c434a496380fa00c483b49418062250206ec07d01b923b6018807d1e19237e0188ce491b7)) (q (ReplayFast.packedGroup 6 0x3d64e38a03219a291a069c05f018f153c52e405f80be031c069841913b5034e5018099002e28e46668a2914ce257432980d305d2074c07a81070ed60ad452e878f14f20b644b681050ef602e42d0859f06ee0de46af8699116e248c250410781a6031c501849b0132299c0e982e91452194c00b8a39199a0db44868c1111ea20dc81f885f152636d46488a7903f2242a07ac09914ce074c00b8a390e8613542fc8a51117e1dac42040d3818e017c501801713ea0d34455875f01a6294407a85bd0226297207ac0170ed6126c17888ab0ece1d5a064c0c9033d034e52e855700be27d44558a79069a08ac0278113148e0b6477787b11b5d031e50180c713b603d406989f481eb005c51c8157056a135404c8a6714de174c6668a2912ba0ba4030885515361f544618a5d0ae622d43c78f9714f207540e688f307ea1602063c0171472026402f8ccd04563b3c04c834d022a1d7a02fca030132005c51c8ccd1452299c4e380c714de055c2e98639056a135408382f501ea01041018b8100be1144014857309d62c6c44a8477198d017e02f83f510ee230476040f58132005c51c8ccd1406271c06380f513ea276c069c62b01a5041e04c80171472333451480f502ae0ad426a8a6714de18e42e9895d00c2215454d87d5015621142b988b506462a94102898c81eb005c51c80ad05d20182069c0171472055c15a84d50132299c53785d31406257453c85910ad624544898917123622e44498c130ff210d447487b713163762063ca03138e28a400b8a3901323334533895d0c1e031c4fa88ab126229e445489db213603b415a810700bb1354020845105e20174082810d01ea1684499819b01a605fc48d410d8b3e1bc425d8cdf02de17ac61d41058de607fc66840f589aa1a642bc861d12ea21cc56285d70f4a101c052811880bb166c02e40ed813222ac3b388a8818f280c4e38017147202b406385570ed6126c6ee836d14f211645608df70486066c4c340c78132005c51c8a03138e0ba405682fd199a0ad442584d51cde13ba030c017147202645338a6f02ae174c15a84d51c1d005e6ee809900c2031c3cb80ef002d03564758c730b863082064c5191005031e53c8099018e426c4ed8a4700c203244e38a6712ba1d2c076810d184e0d044a28921014201b45148c39008207e4602881910422074584899b16e2239c64f8df7021e15e40ce8975204a035444840ed818e02644548a470ed2280c06489c709363e14423891501ab1d9c77740c78f2e150452380610192271c04c89310fce27d450182e918f621144238839122a31547778e1d018e0c443b4890880c3018404c80d5083e03b206ac0f513b602645338a6f00c204c453c82b50c6a174c2c880c9138e25740ad8e4d1bc60414523873d0ace0354426415b94de04c453c82d90c6a16444638c13122e239c7168933194e1cac2bc86b91c01041604c8a290a8a03d44ed8a7905b2299c53786350b2225741f885210b321df448b891b11d21edc653872b0d761ae407ec4931d26016e25f805b111903d603082b50132299c53c8a6f0c6a174c2c880f5083e151414a88a5140615ac1748a99122a291c4238c1317922c7c5c440f580c20264076c979002e2972030c7970132164407687670dbe01841f683410fad03b604c8b788193032442b86810f2e026453380c908c229bc2e988570d0216443198f191452044c523847f028610dc08288c281930264064834701da03d407e8ddd0f2e16445d286ad00c103f604c8a6701ea16d44fa80ed01920d1c3bb854909ca03f468d8a8901d6341425883370283064c5bd40fd856a29bc4ed8099148e03f408acddd0d1103f604c8a6712ba107c33f8a7921860f3c48a40f581da29bc06483470a92026454080c30f660ad44a281e3037e35a45668a470172033426d8eef122a210c28d843b028203f464640ed81920d1c3bb85490cda199c02787970e720432064c11501ea026407680c90cfe0fb2076c9db140629bc101809914ce27d47dd88590cfe03b45144115992a03d4333810d81320dca083c769142d03d6441834d01ea377453c40f581321c6c08a8e348133096c04c8a4714ba03d433081070f1e29e408690dd16ba35644fa87071406276c17481f905b230642098a5106da1dac50b410d81ea29743c78a790132291c12d8a29138e19840ad89db141a245c0868eee82b7026452389c701ea297408385411b7e1e3c53c8345150e280c58580d7108e36bc48a8a51021b316c50c410781ea198412d8a291bba29e4086815b138e041c3b382490efe245c5068ff513b5041e0ad89c7021a1dac24d8ddd14f2096c5148099148e03d43308a03020e3e1445d89da82b704343b58ddd01ea297486e854f13223f9a086c099148e28e407a866114ba02e47778915108e210c6de83f10c5a33bc0fc86e7021a280c094885921ba27d2086c25b145202645238a39017237747778915108636f41f8891714f203d43308a5d16ba2c744e38a0d13b503d612d809914ba03d43c7876712f103d65378a5d14ea1e3c12d8099087628a47d18a78813337743cb8099147229e412d8a2912ba044c29a89c701ea198485f8abb038e04344ed865900820b645068b4f0fd621244308917104221f40ad8b991b12280c765808b134631b45b083f11bee1a6421483bd0f39056e4e3825b1452) (ReplayFast.packedGroup 6 0x40220c2c8fb1612316c3b08a4a82ff2314555417b8b861d020b9c2e91989059e6398af31cb616c4769414b969a2aaa04cc36d05d6217c42e883b106a0c1c1b08c0d056205ec047814b0131058e1b682eb122a244c48d883b11fe20d43db8bbb060e1d3c1b08c0d07422f441cf8237029e0aa40b9808f0fe1056e3958727051a11dc250413b8bbe1dd209bc4ef200602c209ac2e917ba1d4207cc663171a03e436186cb030903e63318ec30a8a04dc7a7813507c6410c07c8b8d123e36cc14880bb172e1e4209bc66307c603e409a8609081605fc1228f32826b198c5c680f909ce04d41f186d101020a4482181dd11ca056c09b813b081602ec6d985850ed904ee07c866307c618245c690751e661cc466441378ed604dc81e80bb0276027c0c7836882b7428c77d4137895611a209ac169054636ca07cc6631d86151c7a783d107c618245c6819309ce04d40b181e7038206fc07c8ef11f1a1dac0ad8feb0b6e04dc1b481670329058e09a8663171a064c2738ec30a8e15141f18d09018a14141518c30826b198c5c681930d86139c36883e3208604d40dd8d09018a10c4282876d02c607741bf832b0726428c75341dd857e09d20ddc663171a064c10f872f1d4d064e3318ec30a8a3d3c3cc41859d8615147a7879082ff3d3c1f18663171a112481e84a3090d056e65086631d3e0b245c686a70e5e1c5209ac6631ebe0f8c82186630c122e3410c821f174e3b0c2a3804b193a031403683d300d104ce0f086651cd904a63818740824701fc27c860a822b174c5c38d8b1291044e2898500821f00a44fc410d87ca089a083c717146d04160f6873700160c7a07dc53301f5040632282030e9e2a5419340fb882219a45f790bf0b9503d633a83e30a7e132c077844f03d6012a077c53f1d92360a076c4530ae6157a073c8fb15262c2447e8c9103f600da069c19b10c503464998e2d0af1031e04683248173068c0738122814b2cd4547409b9056388a04cc1330fe61a62030ca1d188e28f2014c78b0009005e3308a0c801b0bac3bf8779122a244c3fc88d109aa157428e8a32800b37743cb800d000a14e40148f7d001a001429c802916c627d400b8a390c460ad426a809914ce280c17480610b5629ba030c5d319ba15aa014c005001a03bc00b80fb001900163cb8017000a1dac523800d00c200a400b876b140600342a5849b14722d8c78c89f506da3eb2030c76b013600a609a8fe6800b02e43c08a4714f2026448a8917108623a439f80050de20ffc2498a6f0052276c84d8cfe805300347fa8f190251001604c8a67002e28e452382b5122a224c03085bd0172017c421873f07e2245c47488b914f2003420f895d0052128435d82d7014a29bc3368005080621bc4448bd71b910016421873f112622e400b85bd001a28e404c8a6712ba001400383c50bae031c4bf40298132299c00b8a39148e0ad448a889300c216f405c805f10861cfc48b88e9117229e4006841f10e200a435d80a508060f142eb84ef018f17d47f08a5d213638444fa40a594f22574253822d091901861e6857317f5017e4898851122a224c2ba84ed02961582014c871148e0ad448a88430e46033439f891b0f6e245c05c80170b7a29e451c809914ce2574241805f138e00a450180d901b61f3441f8cdf1f6a0dec1cf405f8906224c38980d1107e1a643e686f30ff206ec4b784ef02020e92014c8b9002e29e4006841f1472026453383470aa200a453784030fce24441e285d70b6a426c2fc402994f2129c31a8784801b005c51c809914ce25745148ccd0052017c15a84d5001a0d1c052806113b6013c3298ddd14f229742a78113148e02e4063864b15b615cc2ba84830f02245448988931086167427784df0f9902964fa809914ce01842da8ddd0132299c51489db0ca6013c014800d068e005c51c805f056a1354666895d14f229742a780a508ce291c06389230bf20efc32585d90b021852063c4d5116a031c45e40a5801a026452e8fa900510186014800d00be0ad45148017147202645338ff514de174c31c8ddd0b2229745708113148d003600b8a3900be0ad426a8029013233345148a6712ba271c02680a513ea0ee400680ad09de223c44a889911822aa43db8ff514de01847cb85d30c720bb417781c703aa0bfc06981f9170a2e1c30c83f50dfe1e74200882f03360b6c1ce40d3868a0e3c12940a59452005c51c89c700be0ad426a802901323334533895d0682034c4558ff514f22cdc4ed804101da071c35f8451103622dc58a859d1a960efc27785d912ea029436240ed8052034c7fa89db013222ac59b80171452017c15a8a5d068228e44e384d5199a2fac18d8fcd15d602840b488b3044213bc08c888f07e22c2485090a681a7034c02f82b51452005c51c8a6f0052026453386390682333426a85d30b3a22741178a471226297429a862b0af9034e02f82b51452005c51c8a6f0052026453386390682333426a85d30b3a206c6ae81c714ba1e3c35f40c78fda2c843918a9d09dd026e7fa815680bf005c0ab80291fea03b2014c05f018e02645338a290136276c329805f1406005c51c8ccd138e010452e8535148e16f451680d716920fcc57880ab1156034c15a8723113a228458a881f17f615cc01486be81a703b404dca5d01a6017c04c80170a6a03d452887670135))) (q (q (ReplayFast.packedGroup 6 0xd5a1a3c00506b10d1600289d8868300143cc432b800a29ca18fc00506a90c460028a008553001453b429d800a29ea140c005144d09a60028a4484bf001451b425d800a27ca124c00513890726002868c83530014536415b800a29920abc0050d1d05360028a7c824b00143ca411780da2aac2448502821f001453d8a1714ce2b3c4ed40d58c9e0f2c6274065800a1e6a030c005182623fc3a78aa080bb1d44014403f800a256450a8a73025e04ac1514029800a296a00bc0050f2500266f086aa800b018401f8341005222ac52c82a9001203fc00b8a3d1b82211c00289150ec220f201fc029007e0c7a00bc2a9093600a400b89e9007e273c4558a5900ba0c6c52a405d80c200fc00480ff002e0d44190802913d2273c4558a5905b2251c154849b0c1e36d442f885d10c2207441d883511d2243434f8c0d000a294c08b8763143a191c3b0818500822d3c52b8249025630140e4815b04be332a00bc2a9093601841a0810f05e200a401f89cf1156296400480d500ca04940fc814d0efe245c5658a1d0c8e005c02e414d8552126c1788a590dce16ac62b864700b90496014803f001222ac52c810f0552126c17880d501fe16ac32386e081ab295450489b880cb14bc0028029055222ac52c800901fe00fc02589cf01aa2874323876114ae092446788f919aa245452986ad035212ca030c029024a018401480650f0200143b18b6680cb00fc03280292132273c154849b05b2294c0308a3d001203fc48a891b103a20ec42387b7121a37041cf89e906d62acc5f581c7047207e45668c39029a3ff2032c02900c228f4004803f139e251c2f2806514aa22ac52c8d291f3a0b643208915122e246c60988e90f6e3efc39583a51d262abc23b819b0896176c39e81a680cb00a40928dbf0cc200a401f89cf00121c6c3cb80650ec22874134883c80c300a4004803f139e01845d08a1d02ae198400287890ec229645068917119d055e014803f139e00240308ba1143a0104154849b14aa22ac14e8a591a520c6c3bf816f13d224540e3881d0352243c4b441259156296202ec9cf14a60aa424d88f914ae28743078947145e312c3b3805c80c300a44558a5914a600fc4e780610f2d017602e8184807f00a40928281007e28bc002825d02ae0a5626a813084bb00a412e800514a617546cd41578052049412e800901fe08ac140803f000a39840ab8ff5021e0aa424d82f10cde01343c48e4910aa07e44898f2120b2233a0abca2f000a1e2452c82a90936294c4a38a5502ae34a42e981850efe135448a8917123622e44498c130ff223a43db8bcd170a0be4377403f805200fc2978fb08503002407f834b055200a40928005007e1a7c41b878914b227a41a28e39021d097609282810009049645580290f2e04c409282a900523e7448a8c13107609741a28a5914aa28f400480ff188e287434282950d3e36bc0668acd03f22e1452989b503da1b2212ec125005228f400480ff0552370442389151f3904960028029147a0aa400480ff0f1229643b08763107a061448a88471b820d146d780cd168900260148005024a28f40048915049b3154098c763030900260028029137a002478c813108c209343c488b90ec224a2126c029024a00144de800902620aa424d8461139628bc3c485c1128e1d844f3876314ae20f44e089e9030a2d9c48a891300be0db4671883b1a8e20d442883610bc603b412e88ec826300a40928a3d000a26f40048f19143a1e242e08a550c7e0fec7bd8d9a824b00240028789005226f4154849b21b200fc1408a5502ae28bc52981850ba61354694877f122a1fe417889c1049a043a004c029063e00a400287890b82273c4de834d001204c429e8dbf0249032642f89151d260e945b08933019104c61548029000a1e244de8009069a273c2e08a3d024a1d843308763188606146d7806f019a0fc41638e8920450496529806191f2366a004c029024a26f40028009062228740ab818514aa273c3c485c10dda1dfc0308915035235d2004c029024a28bc0ab818509aa0aa424d80050f1217044e78a550c8226f41a682d9128e294c2e983eb0dda1dfc47c8131049a24544898919147a2d9c60987f910a20a2c55e8c5f0f0a159c6f1873d05f211dc35d80cd0f9e1f0c3e0800903321f2a092c005005226f4092832a86370c6c6da432b80520c7e1548b9a86371bb434342938ece0612032c54500c907060e0829286231e2403242239546088a172c76b03090b5e62a8a3c856b07243ce42a98eca0012152c49b14290a8e22b84531329096616f82a482ab074c73d8259060a05544ba40e186f202a471980e0823703ac68d8529082a3264682833b1946046c545813f0db1031e04880c685431f742bc8dcf05660c9a148c7c507361fcc250827f110d00de19f800b017e422a001cb6105e200dc00187a0851b100461942758e8617b47c3425b81863f02122c2ef0ee906160c28a4883b31d3c48387b711fa20e402a837908b602bc5f6874705da0bbc7c38bb107960ef40a986c5074e201c16c81d884870f2c21690051f0e31440538475115908de36b83a483bb080442a861d05f21dd20c2ca51056a293c0ee81850ea108b680180af0be625ca114cb391f0d080e5fa844709de11e41e284830eea0bbc22d41dd9c3e29320ddc52b1e35064e18e831903da) (ReplayFast.packedGroup 6 0xb640e483570a6209241d28e930336069a11fc6311a4a2fc46d290a081fb0a9407a889106560aa435886b30546024c0148afd0d5a107c2998d4f03522f1c48a89171236304c47487b7047e2c3c196834505b203f4395432d8cfa323c2928cab01e108fe3208721047e0d1208cc39b054a0aa435886b30d5a0fc408c841103523dec5e386410e42246c1a287b7047f089c1cf411987e20e6c15284e505520a047d181a920d210541a282d90cb2046407980eb06620cb407880111b3a0b0412e81c506da071c256411987360a9415483f105023e8c0d49069082a0d1432c82d9009e179429a83bb0232189419b818b1ad214dc12e84f11d16148a0c5c34505022bf41248347008236a417e887f0fde208c6b7899f047e12e40d68e86823341a41a28629070e3f6c10f8ae30316092409880a109aa046229ac28105520d1432c82d907e23e8c0d4860b0c0a071c3128337095a0db412e833f098f05bc12444ad873e217c40e883b133e32041248d6904b909b657180ef0a56396c6c98d810a423aac20d84c70ba1061625185af19f616c4077852b1cb613f46c08b9d0a6a3b3410d84c3095a079c136413f830a04fc261454fa14600b47328011098e23c43a045138022428c6d240ed89aa1e1c489885101da144a2a5c33f12791516140826909b60adc2cd8f7280cf019c03184b08a83197c4d6449b824e09a2246c48d093601a229ec4d515e1146e2f0853c8127146c049413982720dd21dbc3b71aa514f62f1802283f7213c50285e10bc61a5c4d9409380f20a94049825f06220cac57e81fb04ba0db407a82a90d661ac44488c5b19a2245441d8d471a7e173c476438f8f1a00a20fdc02903f615021b0c59f0af107ee152832b0d5a07ec1c78d3506c21e9c1a2438f80f2024c12f832b0d5a0aa414e86b30d62316c48a89131236211c6a387b7071e41f40d484bd820e04c21c7c311054a01e457e834505b2268c1c741fb86220a9403c809304be0cac57e81ed068a03d415486b30d620b644488c5b19a2245448d81fb108e351c3db838f864a0e7c74983a512f6120c40086c5019e05d21b0c1a9071e211c48a8bc681eb03d4014428d8946148a049c029012603d63c6829c81271514188802906561ab4154829d0b12316c48a88470a96360427e83e50126002c3b2895721662aac15280790966092403481e7062e0c947c28359049603341348fc90a46099c67d40938a8a0a74014832b0552316c48a883b0622211c2a5891b0f6e244c42888351826179429e828115fa09741748859179237bc0508765026202f4152836d181a36d41b0846d061603d40498261051a12f22a5c52b0a8609a41248f850a931d9415245458a8200a229ec0290a7a150614e878d054514f60149081053914e618c831d03da0d2a29acafb20323472298c33f18860472297c2192051089e1b5836d1c9e0972111c3dd0c09043607c8a910186043446e8227072e01fc6e6803703ce180c1118cf08a371d9414e43af8d661ac4241409b8136223a003c69910ca175455a86a5000e0ebc587861f0c76252228bc7c90efd007e056845b183a007c24185f30f5a13ba270c78719ea244c270883506c62a7c1b0451390a2144c22b855e8a27214442a8e2305ee1f3a244c52d0a010d7e83289d70cb62892151c32b05521abc0ad427f94821abc51f41a5914628d20ccc489138d05de46888510e8e1d14351835f0ac503d6096836506c60e7c1d0827f04c21d1c17c819902ee0a8c2b240ef81de069482540ef81ea03bc36a89a689f703643ce44f18eca0a9417580a11efe0db40148ae302820d14183883910ba36d43c682a889db19a47af42bd8e9a23f458a84951d220af42d342c59ad20b1484b447599f62b8a029c05308e9137e26a8d4283b30ffc0ec40518caa0142266c5af0f79130e2ab876c8977155c2dd44b18aae1652232c55708c906167dc8184827b04f40c2446388c60612254c585030904e609c8184894f160c0c244a58b5a0612251c5a90309126e2bf8184891b15ec0c2445f88be061223cc01b082a3b2a23ac47908e9114626a84508787227c1e14027804e25ca0ecd03f1f4d017e26a805e80a301440ec412789b6049a01ac035053902265b680888913247414e44878a62039223fd051055111be583829c88d340b414e44678a7e1a72230c67720b903b626a80ec8047008c2c044598cb6133208ec33f0239114e013896e804b00944b5444b804e237a207c669081d112619e90848873253435441a58a8e069221bc53f195d10c63419048807303ec01c442f8b1a38c2214c6cf20fd10662d884a88827107c52f44079462097a201d03b04b9100682b802887ff409c14e43fb93520a721f7c3b3085d0b763cf894e817301242a680b90432012416e4257809219c412b41419dd205041f743758ade061216ec671168a095c16e87aa84af086428b825706ea32a21f7c0eb06860cda010c2bb067500160028020832700140c94107800a041a1f6c0051c310fae0028ffa80f3001403c407d800a01f21f1c0051a1502f600280bc87a7001483043cf800a2a821dcc00520bd020e0028082873b00147b2439b800a1b321c7c00518c10e260028c9280f7001403d437f800a1fda1bec00519cd0dce0028fc286b300146154357800a24aa1aac0051ec10d460028964869b00146f8434b800a)) (q (ReplayFast.packedGroup 6 0xc3c0a5810d11f20d12091c00b07021b6c1f289af0a09026e154832b0136056c091853f02fe23e41a2814583be402a091c3e302b62244154801b06560f4c3bf88f9122a048c1a24143829601a204dc8910552006c1958e4f21020d14140865917fa239c471881d16122d3c0e389a10e6e42d43b281c9054a04c404d823104d1048e45c8c3d201501863b0832b00c20c441c782a918b6245445c8847024616246f9824902860aa400d832b02b614ac27e83bb18f225f40d4816707a5048e1c7834080c31d84195838f05520c4462d8915108e0d046f9824900c2048c0a1c269154e04ae3b2807882470c44295876500f2184a030cdf304920cac1548c5b122a210c423859900c232dc1344061872e37fc2958cfb018a360402f8737216a01b40fc821d0c66018208cc6332106104a086c2111a420cdc129818f05760e62085c3831561001600281430351041e0ce883e82070db455640fd9faa0f0200ec0c520fa199462683e507ba01a40368213003903d629b80f480eb14dc67d8075133103de379814481eb33ec7d040ed96121ccc64f869880fb036c06c807c8127105c5978fe503f20ca429440779e36030404b40758a6e42fa01bc6410c7a0d1200dc6ad065600a404980f505460aa414e86b30d62006c12f88910b120aa43b28131054a00dc04d82690b3603b403a807702060d1407e8def1b023dfc6f6825d021a01b407b8ca281fb0d1484080fd050103b604d9081050222441548119068a03b407ec0fd1bda097207ec5430492042c09140ed8136420408c83450b120aa427e8def1b023f3c6f6825d00da087c5f8805f0e29026e2c482a9099a14ac6ff8d9300223604050822100be09741b682eb011a0d146a28db4811b41a47ea803c80bf01b4859897104ce3c6a01bd08105021d94152813111220cac2c482a915fa06a431f80371bde36047bd854507e20fd476681ab0ee61f3c3bc825d0966393c0e440378a56126a00dc32b01ea0a7400d8269006e06a43b28131054a166c15486e90bb6134c3598afd01da02f40834037853a04c407a829d1122006c3568093054600dc04d8119068a09a4140832b01fa182c1dd859b055219642698afd05b20adc426828b122a017c449881d10860ebc2778cc31bae023421186c50bc61fe40db81b10475046658e86651f9e181207ec1c704d22244154865905b20adc1458915103a210c66184230481026e33182c707e204c40378268806f006c07a82a3053a024c19586ad00ee123c04d889101fa183c65086631dd6040c0fc834d07c204c42a48269056e0d6c15486b10d5a2454421881d0c0e071c1548afd06ae1b7401b8b970492051c24f80bd107e08e207ec29d0a920cac0d480f51122006c04d8269053a0a8c04985db09a60aa43598afd0262166c07e825d12960d1432080ed020f33dc7bd857505f20bdc1fe86c5075d03f62cd8be081371ab404980f5054601dc154829d003603f40818269065622440b78765068a0a04356809b0c1604c41ab81c70231026e152834505020aa41dd860309a61ac43598afd0262166c08383f3013612e43ed87870316245412e8893103a210c27787230142023418e80b10eea0dac5a781b305ee138204dc5750256026c275418b85d607ec67a888f0a3613ba0b7c89105020aa403b80fd02060d141348607038e04c43b2835702330aa47bf816f109a09240669038820f166c5738cc28207199429740fd84d20a0419581a91c0623243fe822f0261006e27280f505460a74154809300520cac356801b0b5e03f40818b1d03521ba408c87650a4214a4152818b1f2a182c0f681e104ba03c41758463020e10720c5c0f50052164c2e684b6823314cc1964103865600a407a801b01fa16bc08185330a41040e1a2832b0052024c07a82a3053a006c07e85af00ee0a04448810307760a5408c825d031603340758249008202b4578418b8b5e14a208cc529068a0a0407582490082139406683bb11220aa43b2810b15d60cbc08c831d0262028429e4119801609dc1ed81c501e1042e0e3816e82070a041a282a90d5a182c0e3852901d6131a07ec3f1082e10340d482a91f460a0200dc32b01ea0aa435886b305460a7404980290d5a046407e81030216062c2c9841b173a072400d860b04a2093c12381eb0eca0ce413c80f3059600420c5c63307e21794154803d082a18941a2833b06660684078834705b241041dd818a82170a041f89071007a181c3028345038e0eec32c81a114760922081c3f1065610440d480bd1ef503f607a82a30206438407a859302060a743b280fc820703d40148093053a224415182a906560a041138345047e040c66982488207024c07a81a9055204641958afd008219647bd8bc707f20fd448a80610206042a11fc029012603d4151829d02320cac1548891044e0a041a286590342092402081a10492183c16c832115fa04c411f845101e60ebc0088811054e340440c882116122dc43c1855306c108fe294833b044233ea113ccd305022c740d4863f18ce0924272883b182626140fc833104ba15240d3c22720f5046607a802901260a7444884e506560aa435882a307363f54152811901fa0a0411f81a9178e245441d8c13034e18fc4c28cd3044e07e4124833120f60972198c1ed067a3f320d3c1a9178e246c3db828105523e8c1fc8afd068a) (q (ReplayFast.packedGroup 6 0x13f40508765021a36641ea801102ce166408981191c4203c40318145029a2b7a0b3cfdd0a4105162088aed03ee2fc208ccaf30a4605347cd410d800200fc0738dff0a56364c75587650b1213f405080890ba21664086811384ba0a94175836d178a0c1a086c3d315bd040e1a1825681cf039c29f80011bde1d9408382a504ba09a4175836d04ba0284183883716120932073c001020e00fc3b280e7054a09a412e82a9050204c42cd8c4700de37b40d483f1163a0d12073c2a500020974175826902622a643b083e2807f1e343b080e70b12040c6e6803f01420432081c7610002041c12e831105d209a4154803f01ce150c2c4832b1122316c6688915108e2f2406c8d830656316c48984dd11a2245457e815b07c623e455c87f9055e06d4287850d18be131201fc78d0002040c188825d0ec20ba41548afd0656006c4488c5b19a22454489891b107623443db8bd10eca04c41528d1906da1de450785cf08da00fc09789810989040e3b080e70a8616243b28001023234441dd8dcd0142040c08983e50c66250c2a18781087e166426682e71f7a148a081cc8b07a60d44081837282331d8407385430b1204640898633021504661e9810b8e9e23ec584814b0261039e3c680e70002162408c831104920aa412e814504d21d846ea8dd107761d940858c4906e5051612e82e904922a9c423891518b6048e3b0832a8233039c2c481071bfe02843b0810d800237546e883bb06a21d94645837302160c3448a410b8f0232b421f41078ec2041c09840e78f1a0004073810d1bfe04643b0825d04920c44560810a8233000412e836d0a910436188824904d2035c6d7813081cf1d842c4813101ce041c29584fd000237fc026831f011242dc7558ed30ba2149467d85af1e7a04343a788fb1612042a086c63306be1b1c80b410b8a5610fc3c084cd0b322a32083c16f0ea1039e098858907a606846ff852b014213f41dd800106a21d941b98c8b020502ce17c879c80ff0e7c1d0805f8336041a000c7730ec20002002cb030bf90006000800500be030c2a3810b04b62f9403f80b3094e13fc0f1850307aa01846128af3021902ce02f8a6b0001017e00080e7021601fc08c84a709fe017c296850307aa0c7405981e301e22b44291809f081a063425d411981ce0004244805e8217162429f850081cf1dc400080e700fe031402f842f00d200140858c7106821c24086cb23209d042e06280e70002017c6e8842f00d214b40bf81e305aa0d641a083530d060b7c12c81c304ce095421e84330e821c6429040e7818a000402f842f00d214b42c4817f03c6039c6c98d990022086c13381c481cf1e340028001210216240b38087829a09ea03fcac70681017e0868001000a162429f817f0262420402f878d028a0fb40c5405f8f1a00042c4853f000a1d9409884fd0776052c48a88b9108e23fc1aa816d09b6166c54189be80031d8402f839709fe129c2c48005000203fc0618d7f021601fc284876514a627e44e78a0b01ce2f9a000c05f0b1200141cb84ff010e31c41418755120a2dc4000827d094e046418e81c70eca241c3db88fb161223f445b828314ae26f452989cf141607ac2ea893317e61dfc23d8b61099e0dc43d4411980be16241cb84ff010e31c425380a10232021c02f8589000a0e5c27f8c7105061d5425381c900be16241a04119800a01fe141807f0ea9021e02f839709fe021c059c31d03c60462043c00500be16241cb8341016613fc27b809b009a108420a806d03c60d64335808682330c740f483ea8167001402f858900c2129a03fc8fb16120b5a02fc761000a1d4402f87650262048c1a0800503660464368807f0c66181425990b50c0e088c27c81e7125a1504200407f8262001402f81b302460d0408c88fb161224cc48188c70da2393c6bf82fd09ca0724050807f16aa141430183dd216a24b404581470a8202cc3c087d90b3e15e452b89cf0dee295208cc1190eaa07bc08cc6330506287c19e8993023228820f7cd7f03920284282831d0776071c0f5ca571ec6294a0e4c8fb16121e0447d8b09126624145b8890310f61c6c2cc8a1d0b3e295c4de877f0dce22c437d802d139e326c5df83b4824706cc02f8d7f000a1e346ff852b024603146c984fd010a02247cd85d08113121404441b382620014030805f026200143c6818b024718cc1e989d106bd017e02f8123203604c400281b30a721e343b780c5216a18cc0c541b380be048c09880050f1a06861e9818b8eaa05be47d8b09029731540a5416d82da284a0a5ca4118b6290a091c05f021b0014098806196222d7a02fc0051e9201846ff852b0f1a13f402f83d308420ecc1f48485216e3e6c76c405f8a5613f46ff80c50f1a360478d8737216a0f940f78359062e022412590b700be1342030c0051e9201843b28131128e294c52b8a1d141627e42ea864f05e21d3c5af8ad91d3223f42d0859f0ab61bec41a83670c3a09843e3409b96461d42030c0050eca0d0436890910a72031485a86330cbe1d5447d8a931ca100163b080050b1200a2002c0291be600a40308249071e026c1c1838508ce01840148249071e026c09183e302b60e0c1958281009a0f4c08682690552006c19588910efe23e448a83451172304c19e85f7000a071c3a4410d809a048c0ad838100160aa46ff852b0626) (ReplayFast.packedGroup 6 0xaac1e782f105ee0be416e407f883e1abc0ab40058eca000c20f80010c1e001457e832b0552097c448815b07c609a415284d30efe3f4c47c8915068a210c3fc807905ee0be45be8cd918fd0016002806f02150016002812d000206943b28a7114c61adc35a85d5029229c453185d514262554269874d15be3a6447d85a50b460bdc17c8b090efe050407340058eca00040a2800500df19246a48b26800b0bf40378951146629845208a110e9a134c47e890311f6241c56f8b1511d22c2439982010f6e16946fb869910123a3c34a8059079a3a4403f800482af1bac3a78c37110a2c0447e88fb092a11cc25f88d11612222428e814b11020eb20a2c765000225545388a3514c6290c76f8a130baa05140a4c63307da1d441c58a131486000451a8ef305e22e0c4ff41458baa1d3456f8e9911fa23ec2d285a305ee0be445b8b090bea1dfc0a0c3c50df6265a00fc6b90d7625dc00f8747181d04b613f8a428233006c3a888fd162a2d5c47d8b091072134c5388a630d6e1ad471d898302323a3411680af0bde0c2a08ccc55115904561778e8f08a5040e324874d11fa22dc41c865d11f62c2458a84d30de61bc42e38c9f01ee18742bc8203015e029c1e1401394e228d4531839d13e2175482387511de627fc47e890705de040c58a88390f6e270c5a980ad004e0bfc009802e80071d840014113916e2c5442a89b1159104161e584d31336400c2bc8975128103f62ba814f1761024e26a8cb080ff1cb40eb40638b4a036c70a403f8e8a0ba4179868b1319000e0008765007e0cac5118a71142228cc32a8e1715be23ec4838b090f6e1dfc6fb843f16c2018c001899d13aa0b6444d83a51d260dbc36b86e30a320f1c15e880308b2067a001c32b1c2e23ec5848b611bee1dfc48387b71526240c43d88fd162a195456f895113fa25841788ea90d32024c07e8003078e25ec03f40939d1e14446fa869480c70cac70b88fb161237dc48387b71526240c43d88fd106a22dc32a895114c20f2c0318093020a275416c823701f9041653083cb06561dfc3738951043203f436b83a50e3e1c747508bb907e23eba07ecb611bee19544c3869909aa15a4801869481270cac5b0877f12a227f44b082f11d52000c4c38699019e13543d28e9880c70f2c5b08df70caa134c64f90031f0e01ac34c857912ea20a46a58bb915d21d146d887a4807f018c3b2803f01fa1bac000810505021dfc48a8913122e20ec4238c1311d2045431f865903520d140898092822b0a9400d8bfd068a024c08981a9079e30cc25e81f907e20bac669833104b9044e3329069007a0b242974093854a01e418884bd0352024c0e381ed17760972049c665012624bc1634105822601be3758ad880c71d9401f80fd0dd6000408a801b0502097c134877f09a6245c1fb88e900c6437c1a24063850209a4375877f122a304c70181a900c62c741f8806f0261018e33286eb0efe2454423800104be01e41888063154e29fc83e82490916041208ac765007e03f408581138caa2ca487140fd855203f45938a2505521b9c53481130c660d7c5c1862903f21d4454a8ad6822729a437d86f90dea1b9c28482a9000228d450989550bca1d3447e890311f6241c41a887b16122a4c3db811320d24394098893308aa15a430e86990ffe222446a897b098221cc1cf83a11b720b4c0a4819f0d820d941b185750d3605da089ca690dce284c4ff8ad705e23aa443c81f900060fc47a083b521c903f61548001146a290c76f80fd06be2c9c15486fb133a1d4447e88fb152601c603880ec81fb290c1548adf0b3604c2038ca1312aa27fc178832516ca137427d403f80020f4c01f80710036097c1dc815b0f5e25f2038cb3f00e100fe1e98001055225545128a3514c612d41e585d511fa23ec45b8b09007e2f6c3bf86b70df604c426a84552006120a073ca3512aa0aa40a58edf06fe400c456407d877a0432031c4d30dd6097457e83110efe0ba448a8913122e246c26e88931076211c5b288e90f6e3a3c5e88bc912ce01f47488cbb0e51018611688ac807f11fc51a4001807e00a403080630da23d5c3b280e700c603f4000803f00c22704505840106da06f43a7867711fa23ec41c8b09060a22bc0e38804821b0bb412240fd807e01840318d31038e039c3b28efd1415039e000803f13d102de0968c0c811b040c1244061807e00a4000803f011a1d940308131016e2d7a069c3f1022902de2cc8c731382294c50589e914aa18dc2e9874f11fa20d442a855b1819023601f8029000200fc3b28131011a251c4e08a53141627a4044836d0e9e23f447d8907106a2c243db836313a60e84097855b0f8a1e94671408d95be0226529864f14390186098803f00c1018e1a0803f8f1a00fc2c480e71bfe14ac6c984fd00c62a244db83b3002202dc10d901d0582022403b81e50389022601f80e700c603ac2c4852b09fa2a241d98d93136e00446ff80b7043640741c88d1b02820004044811906ad02265ce81571fb5018e0738dff0b1214ac27e803f1b260c840008eab00c642046c080890ba21d842cc8cfb0b5e0a9c3b2808d08363b340d5876f01fa06a405e82a904ba0924152801b06560c6c77f836d0932034c4a440fda02a18cc647835e811b08840468347066e0ccc28f80fc80c7039c6ff803f0a56364c75580010b12))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c47e800114ce22dc00089c7145227244ed4027800203ec533800112ba29d44e38a29015a193c79c80db11fa285c58a84df05c90056000829d002a009c0008a47140604d44e34015804e04544dd89e50256277406b8ea50ea20fc447d8a9303ea3b5400a41158002051c08a8a38826b035c09a41158002280c533903f138e16f41748144804f000414e8001147204540a5875111fa2c5441c90a50002009c533414b93ca2ffc14941158002051c51c80010ea223f40a489070f6e20e458a8a47207e271c2de8ff710aa02b471d8447022905260008a66804f00044e385b51fee02b40134147800227d206dc5d50ea623f445b88390b8e036c6714145815a17c209dc61d0f8e169a09bc2c5044a35a2098c61d0d321dd425085731af504b60ac88ac8257278c26989e48247044c47e411b8fbe037c5e44071962a017c5a1807081ef1d4447e8b1500be22dc0498e3b1d320bbc2298228816318742ee813b10a9024e3a2875111fa20e458a80931d0a38ec2eb8023061217a413a409b83aa0ddc6174029867a42b2000c761000100963f180de80071c0c75340018002000c01440018ea2000c3b28a0b14ae04c40008025013628bc26a80f70da223f447d8b1510722c24457877f12660b5c698865f18821b9c3e481c707762e0c3148d4f095e1f645dd84eb09de273c0fc821f143a022c2ba8e590161026e07b802500061d9404d89f9141600161788751000a23ea044c6e7145500960018025005101c645b80710e222c542ea85c70f5a2154177845309de0c047b1405d86f60e82018c5d50d6e0172012c025006101760e885f68063000c56e805c804b000c0128b2320d9009609880030002295c07b8b27145e135452985d50b3628f42d0859f0b321c6c37386fb0f9215b430e87d9111221d401889f9004a0ba474b403194a628bc04480310e99022652986510112273c10c8f10806323f458a8093120e1edc45b84d50baa251c01981071416120c08d85751cee26f2012c60f145e251c3a884d50baa23f44818905120e22dc58a885516ca10d443d87b700620f1422b83b1080a193c2b48bf7026e400c0838303004901c65ed8070820f1adc5e985f681ef0d04001c78d0005039e175836d1c362eea06dcbdb0e2234fc3d6848281b3074c26a85d50ea6072c47e82ed05de22dc58a87110bf2017c22940bd886211d2038c7110905017e26a85751db900de31b8f7a806713543a988fb161224cc47e8b150126006e3a988fb04022c245b0877f120e1edc47e88b70baa1bec3e48e990c3a1a6417c877512f60f141cf900312fa0a24241400b998a1f42002cb0915261dfc4d28322800700040018005001601c415480bd0ec2017c0d4801b04ba152417580d88037006c3768033068a00dc66a40d98656316c25e8912817b1d8403880bd03520aa4000832b18b6244c09584bc817b002c002805f000502362518ae280f3012454240718ec2000c002800b00be29a4593405f8a66198c096405b9dd20e4423a40338cfa41aa005c033000a000c08387650ec20a94000825f04d2134c1548afd00360cac4488c5b122a244c48b891b11a223a43db805b0352176c3508fbf19c60e241a2825d06ba3194727839f074209240058c6908d6017a02dc2a505520cac62d891b0f6e245c4748915108620ec4498891003609a4000825f15fa107c33180710262252c36e8345172e0b640a38729073e0dbc661849300b501c6152825d06ae069c046405b9d22016a031c16311fa1e043bf8839106a1e8a019c0050006000401982a904be09a41888765054a01e409184d315fa316c03189151226246c12e88471a8e2d943db89611f0a036c06c82490d8a31943ff90790689018e62d891b0f6e134c4898b65122a211c41d82e917962f2442c8c7b09ba1fe422d80d90d8a1e7c2ed87ff102e039c0cf8c75041500ce3b0800500061d94594814b0efe00040a2807116de29a437586f10de602f43318951148227f450886dd09a61d4403182f1172e23f447d890701ee1f540a3883515261edc3f988250d2a2584648803300b206e4132407194e2290c76f89ff14261d4417888fd11f62c245498cc500e105167e58b26817b3f2c37586f10de635cc52089fd208e0ba43a8806311fa23ec483861d10722a4c3db881508b631ec42c896301790506251852080ff01fc0a0870f19f5050603f888b16d501fe2088da500fd04b620890bc8233024c35e410b874a325c1d040e785a221b47498174817b06e410540a588b62c64747406f83a623f44818e3b103e0834326401388f611f45fd400d836e0822002c761000600043b2800500260aa4448815b07c60a94037825d001a04c2037c0010006001400983e302b6224412f82a90656006c20f82fd017a1dfc7e988f9122a244c48b88b911a223a45ed806f0bed021e2088e9500ff33ec5474013802605345a58a8e80df2ae43928df9092206bc4074013964e250c0528a68800b1d940018001000a004c12f889107c609a412e82a50efe134c0af401380fe101c201814d00de290c08c801280ff01fc6a48ad880ff01fc5198a4113de28443a6836d15be23f447d859b107220d458487a30efd01fe03f8a711dbe27c450985d505d63a62002c76500020014643814d14d2021c57e801b06560aa412f815b03520a943bf88f90b2e245448b8c130712) (ReplayFast.packedGroup 6 0x316c53a405380020144533802f0e360f4c3a788fb1612240c40f88ff13b616d435f80ff05b237dc064405180020144338800d0a7e00bc5338a8311f62c2462a8a47099a104485d4051800200bc041874f11f62c24481881f11fa20e41ec841f028e183c4ae8a6713b616d46fb82d91266187412085790d321efc40a804501461e940aa874705d201ba021ce1d0ba206041ba82930956321427e402f828e00bc021822b05ca011e000895d142e0bac1b681630efe1e045b0809913a626ac1d082ad106220b416d805500b22f444298290808700bc000814705ca043a017c149005e051c00680470ea2000453c88fd11f624145848a9316e22d6452380430c9e28a400f8a5c8087000452e8001126620e445b866b0a56133485f8adf0b32167c0728523138e0334054804300a21a641e182ef09c6028c719808b10aa071c1b68213207e09c450b405180020a9c0b9801101e6280a021c839116e0ddc0214047800200bc0a3800d024a000453c80510c9e179c514801f148e136c2cd8fb51406429453a86b70ea2011c3494051800229e4335874f11fa240c47d8905107221ec5848b7100a22d6c523849d003e28a456f85990a42039429183f1138e0334054802308f611dc212404788fa011a00fc66b0a7e132c2228aed003e021a028c0010d6e026c53a90a51405011e48387b711f62c240118379180d00be000802f14cd010e13e81d5088e3b2471e80a11dee17ea017c001005e051c234903f0ed2043a017c001028e25741fd89db0b6a1d3c08788fd06b622dc41c8851008e010c017404780ae11ec23e84710bf2254c3a185d90bae39fc2b187f5011e1dd2021c0010d6e1712017c74f11f62c2448387b711fa20e401183791812053c1d04023800224cc4ae88db0a2e120a00fcaf31cfa428a005cea900150036000829d00020034032800114720524006801f000205343a788fb161215f200fc001028e183c006895d07fe29e43a788fd11f622dc41c85c716122a4c32e8df7003e280c174885919822d8422d857900d6120c40b89230415007e000800d07fe29e43a78b3f14ea23f445b88390cba240c43d8b1512ba007c011807f145201445dc842d0126090a011c0010e9e23ec5848df7120623a447e8b1512ba291c0818733193e041461b8b010ada0af41a7401f800200341ff874f11fa22dc53c88390cba2c544ae801f0d72271c017807f0032008a017c0010e9e23f42e38839162a257452385bd01ee01844c1402780022972006c00114ba003400ac001053900360068013800228e2006c00114ce004c0a3800d0002415438d895d1452333453785d30e9a2fdc47e890303a607340ea88b7162a044c43d8747085a1eb402b87bb1112229c77081591656010a006c14700260034013800114de00042e9863712ba142407f874f11fa240c47d88b70b8e231c5848a93002a215426a84d90f6a128c6f38a031982046a00ac0010ba61bf42a682e9002a280c07589330519009e000801314de174c31b8a470b7a00340a38be911fa240c47d88b70b8e21544638b090e7a327c00ac2e9002a08ac069802a802b00042e9895d13b616d42c782e2801b107c0a38013004e0034000895d138e29bc50180ad0c6e174c5f482e911fa24140a289df116e2c5441c85c7086a2dc426b8f990f5a074c0ea87750f76011c0a884b9005e1a2c279400d80021c6c4e3800114de2fa447d8b091206231c2e98637064214cc284841f0dfa014c348801500022fa448188c70c6e23f42e38839162a22dc2e980ad12ba051443584ef05de0f14086879d11ae204c4388285170e362c0068e7b18120a3c35e4053800229bc5f48903118e23f431b870d14ea0fc40388140804f00044ae89c70b7a29bc52386370ba62fa40a288fd120623ec58a88c716121fb47fb873d0a2a0f14086895b0c39005626a82928027000414e80011472051c013801500263cac02982830ea623f4011c00110722c5445b8a67145233342e3802280a71c0c33588e118ba01d2011c00113b616d42dc8d331592355c1df8e3d08fa0a3c01140138002051c013801501fe291c53385bd0026280c17480d9145233343278f39173e23f448188b7162a20e471d885510f613bc2eb80af014e014c01181d51c7a0a3c2fe40d98002009c0a380131406299c00a80ff083e036408a80930525036600082e914ce25741fd89db0b6a1d4c47e88fb1072215431087cd0f4a1eec0228aef03fe03b2009c00114ce2574348871b214a0fec4ed85b50ea623f447d88b7162a20e43f680d9145218545648d4b015e225c009828f11b5036638182930c5e263a013c015028e009c000853714ea299c81f80d90cd6006429d8b05140628a40c488f7051903660008a6712ba0fec4ed80db01b20b9450b40278002051c00a8a4714ea40fc2de800114ce009c08a8ccd1452193c0918f38822b00048238a0301730d0c05c40278002299c4ae83fb13b616d43a980d91cf6072c47e86b50d6e0bb445b8b151072260c2fc88ad09d20564604401580020a740008a390002299c00a8027028e000474089c7145202b479c88fd162a137c14940278002299c0a38027002a00044ae8a0314ea40fc4e382e9015a051426a84a3151e28a43278f3911fa22dc58a883917b61c44635812d1f5503ee2518a8e804f000400a8147147203ec01390a50506)) (q (ReplayFast.packedGroup 6 0x29439d400f8cbe14ac85f893f214600447ed8feb11ca0534096800f0032139c36a80bb012d006632f82bf0586239469a874103e20a7c2e48144801f197c49f80110586428c2b8817b090d000600a8123028e01c40298067000205c400c8047004e0034047806f0026190c26a85690ea223f447d8907162a20e458487b700be38b44ad80d10c3a1ffc416848306ee003c041853700b6364c03d400f801e01f45d7405380ce006402989ed13c2190c3a788fb16122f1c10a405380e2009c000852b1b2601ec01380010a56364c0338047001a026403780831eaa23f447d8b091526014a033c071004e003407786750996000400c8047028e019c20c80a700f5019e00984d5011e14cc0b880671b26020c04387511b2a0ba447e88fb0aea2cac42a85dd162a2c241bb85df1c5a256c09840a7868e01e607983930669019e29985b1034603a402485d100ce13243ae811e800300040a3402f8b320fc4477400180e200040178019029e1d5447d8b090ed20142000c071005e142400c8047004e0034047806f0c861d3c47e88fb120a241c41c8b0915262dc43db8e2d12b624cc068861d0ffe20b43f0805b0106014c190800101c2004c26a8569001e120c1de8377021a2caa029c9331c5a023c0438bc905d2033c2ee805280b708ac38d80ff00b60264043801302160ba422d819e800301e4000409982a201e62c3858b08c100be0a380270a66003433a84cb0032011c017807100f20d1c025844d081a1024008807b0886141a03cc769045603bc20f85e50026020c045875109aa02b42ed88fd120623ec6ca87d5162a231c584857305da0bbc17484ef12b638b4499844b12920eac30f402f80e200340138047005e14cc00c805700f61914075867300220e4419d8d1b03f216643b480e6805f03bc33a84cb017a00ac2068011005e01c40098087011613545e382e91b8900be3618f088033005400c8171008e0154047814700e20bac03c806f0c861d3c47e88fb107220d42ee8b09177600bc06d895b1c5a06bc097899680f3051c02a836d05d601c40478019008e009c00680ef0026135459580c10132020c2d88533073e0e840d180e9014e191402b8ae300920e5408f8cb30329006600a804700f2051c038806f0c861d3c47e88fb107220d4584895b1c5a00644998440814b162c18a4079808e03040138533001a03bc33a80a5008e023c0a3807100aa004c17584d506da02641d0839f1656065c1668083014e191402b802b0092103420484c9002204ac0b58079041e078482640a789aa0bac3a78aad11fa23ec0538ce30bba2c242ef879d0f8902c6038806b00de08bc6018f54814b051c0528047011e01c402a806f05d6190c3a788fd11f620d458480d9016e38b44ad87810ab604bc05840018a5613f41f28d811cb609b42d78001173a119436187050d5609bc76640a5814a048e02380c197fe01aa052c147004e14cc023800d00aa0bac0778675099601c4009836d09aa02644e983a1059a065c2e8859919ee022c361870502f5026642f885b11fe1fe4584874f0c221dfa023c01505ca011a031c2171f1d011e0a380630c1e009c006871b0246023c0358055008e0db40b187810efe327c1758b610132274c1d082cf10621f143e887ff014a020c3a888fd107213746408e330569029603580ff0182067c05280128183020470e85430ae2140469a8c0b018221a2091c02700c6003432f871b01f6048c0418055008e01bc1b682eb0cb62cac55680130142387472d41238a6e42f40c4828c80c70b9400a81230e36051c00980550ea20db40314123802a0b94091414f8c8a190c4e64123804e0034077871b029e1d440a389070f6e23ec584890310f623f441c807100de01ac02a80470246256c64f89d30c861fec5dd823509e905462b881551815053e0138e1d001a14ac72d84a304da053c0a8809b02ab19dc647415189ce059439d414f9c3a14ac6c084a31cb63ff4291414d8902240469c400d801a00520a5c7350ba105161b48d9f1cb50006000818480cf0004033413f800204fa09ac001033104b600084c282570004258412580021272091c001087500d60008034823700040bc4115800216ca089c0010b21043e00087b8820b000426f41038002333207bc0010b7903b6000903e81cf00047b440e5800211ba06dc0011fbd0366000903481a700041ff407b800201ea064c0011f8d02be0008d4c8153000450340a38002076204dc00106f9024e00083fa811f00044ae40178002005a045c00114e9021e0008a02810700044e3407f800229e2038c00114dd01be0008a2880d70004523406580020e32030c0010dc9015e00089da80ab000450b400d800200345334053840e0c8a00ccbc700310036000800d14de18dc02986370e9e23ec5848903118e23f414980010d22174c31b86fd12b620d441c89f5126601ac41487690031014e0008f7680a300047ba402f85d62bda006c001005e00345338a8311f62c24149800100a9006600080e7142d00360008a5d000200bc38d805107a61d3c4828b7111f62a4c584890310f623f441c88b707b2051c0068a671452014c02b865d1bee24cc30e86990fc22d64523849d00321e0459e8bc880330004523895d1406086400c8d93138e42ac31880e107e20f24250405995262c24849878080af000447d8b0900ab) (q (ReplayFast.packedGroup 6 0x1dfc1db808480131c6c02a808f0042183c0a4803900de193c3a788fd120623ec48388b7106a207c5848a930f6e1dfc3c086e70012004c081801b0ad224cc26a803301aa400c00587d10ab2021c15982ad056200b41cf836700ae0a1c3a280231771006e0108055029200e4037864f0012004c3a788fb15262c2438d860f0036021c178800b20a6019200dc02100aa052401c806f0c9e002400980270e9e23ec58487810efe24145b88903103e23f445b808f008601ac07b8c9f0526022c5ed801a80870004373806f0a120234041804d0076015c335833d19f23c9c5be80630892063c792403b8082154c6f58986801301540a4803900de193c3a788fb16120084013803b007a14ac02c8087001204b201dc00100aa0524037864f0e9e23ec1498e1d01da406c04180730002387480d808300aa193c3a788fb16121dfc04586fb16c21e04481887b0e36023c010805b00d6327c34c803b00ae01041da8be30a1608040598e988077434c000403980aa0084021803b002613540138bff00d63a0401c80ed151e166466f403b8086015401080270076021c178870900d62a64076806d00f9010e0a4871b00aa008430780430026009c07d80f70ea223ec5848a93013a021c178800b0baa1f5204ec0fb00d61d4447d8b09193e23f445b8149011e025c1498093011603b4435801a80870084013803b00be010a039c08700e6019204dc001013202fc27340998002197c6c48c411f2a197c030848d1a6a31042a784a500960dd403483db027d019e09e809f210e0dd47f2908d0322403a001c65f00c21204139800280130004381852b099a42cc6c9845d0a26105408b826f04660022005c2f10015018671f800080930004265854d18ca0d240249037089e122c03040118002132c334854d069201240158f53081e102c00880b501c5010e00084cb0cd214fc70e90b300ce406c27e846703c60d2c02183df06b224d4252829b013901f600084cb0cd201f4094811105360a641ac407d800214fc859845c8023428c783801080bf000426586690a7e24dc70e80432166019c252805f08ce084c85181c505be0a5c0bd406d8002132c334853f088a1c0c62e806700da3b246868ee70251012e24684a5027100ee04b853f00fa00ec025840f025a14fc26586691c3a010c03384a51fd5025e0008219067a13b201dc001099619a429f84451c52014c10f806700da00ec764845d1a1a04a203ec00101f219a405c807c810b1b9c83a407d81860cfc7b68944808f3d44000402180e200845b7807e8043000403e805500e2011c04b801309aa0084043809b05e2109c064808b1b8a1dfa010c01317fe01ac26a8071011e021402b8645124e009c47d890716121edc7168bc71266256c3bf808b0af21a643738187004201bc2b4897b07420e7c16980fd0905008600086750996343c21486070e820f5c0f382e1057203c40104097800201f40388047012e026c213867701922b645ff864300d60f44037409780021c6c4f580570c8a0e8c493806b120623ec24b887b1612020c716893312b61e042cc8027024a03bc290806f01130fc41da407d808e01c403e80858002109c0648b2680fb015c49388fb16122f1c149808a80f719cc5bd4047808e01c40a486370e9e23ec584877f007a0a4c06440739b563e12033c0010a7e05fa032c2f116122a4c3c08cc516c23aa42d34047829201c431b85d3008e004c02a808f0e9e23f448188fb116e231c584895b0dfa1dfc06480651dda0f1414984d512660772032c14900e218dc3a788fb16121dfc0648bc716de256c48387b711fa2c540098aaf0526034446a8118808f009c0328ef500e201540a48057008e363c043404780ae0154023805b0002020c2958d9300e2174c04790b30e9e23f448188fb10f6231c584895b0dfa24cc30e80670e3602143c0877f0b321b9c06485210a4611741f8861b03fa1f1c42a82f908560ea40788073076a01ba039c467086e09ac68b406791f62c2448188c700e2044c5c48b2d0ef9016e2958e1d0a02016c27e4065804e01c40a485d30c6e015404785090e9e23f448188fb118e2c24549895b0dfa019404382f10f0232447548855040a04ea032c001029218dc3a78903118e174c47d8b090dfa256c48387b70a5642cc02f822b20160dac03289ab16de0e7c13e883280bf00040f481df1d92050a02dc4a31b2605047c883750526321422f83b6808f000409b87b2801f0bf4000400d8ed2022a000c0170002003c0238015001a1d4447d8b090fda01ac15b80891985014e8518f12807b3154035400f802a00340138001008e003c029805b007a017c1a385b10cbe2e8c03c8a8f00e61d4447d8b090efe1b9c3148eb3157500f600a800d004e0004023800f00a6197c02f803d0ea223ec5848c590ea223ec549862903f2051c42c8086807b0e4c01e405f801a009c0008047001e014c02d801500aa1d4447e8839028e004c04182eb1f05016e2d880730cbe3cac29b81a301d201d429389f7125e013c0df811f1d4e032c0b5814a80a7003432f893f214600447e28feb1a9e12bc47282c3001a197c02986d307ce3422029c00d0033197c3a083ef1881003e32f893f010203e429590bf001e01cc2d88d9301ea148c026831f031e060c73e8133029a00640e081e51d92025c034812d02d2051200cc65f1a6a) (ReplayFast.packedGroup 5 0x3c0ed400986320002003c1ed000100160008003000a006c0138011000e197c005802301823cac0278d890011001e0088007016201c400880050036015c07f8509124e23ec584893312b638b428c87e30032021c0808a9705ea037a00cc00100e2000c002801b00ae009c010892711f61fb447e8b15000e004c00884d50a6e013c2a5802d023a1b4c0508d272081001e00180050036015c0388645000e249c48188c700550026000865f003624fc29b847900ea002485d80b50e160b0c0ae84e70031008e000800b0cbe38fc06180811276064a005c0010cbe0cfc2a589390da6002c2a74021800214dc0618f4300ee0f940f9401b80020d24023400780023d342a54005801e03fc00280570292024c5f388fd11f62c545848a930046004c003804f0206009c00d808716c21dfc008893309aa04145ff9003018e0a846be401b80261fb45848011020a028401685370079001e01180130292001402b8be711f62c2447e809301fe009c003808716c21e0400889330182166c795807112b6174c0808519086a0092003c41f00262f9c47d87ed1612240c40f88fd162a22dc07f800306b60c8400d802100e203dc035895b0ba62bd464f85790c3a21ac42a87bb008a00cc0038723012a0372019c00f00d6004c047803517f602441e2842b05f606c411e400797ce23ec584807112b61a6443388250642241c3db8903118e23f4468800306b615dc3b4815902a6022c06483a71bc62afc003402380020524002805717ce23ec58488fd116e024c00180c3004e150c0118c5500d614047a1858707763f5c0e3876901da17e2016c001067e048406680eb0e4601aa015c7690151008e0008e1d20350086000833f1ad23414075807900f5006e000866900a6002e1c99066800b000407f822b0022023c0a48027126e004c26a800b00de040c32780d520063e1c3a688fd11f622dc5848a930fda24cc002808717fe1dfc5b080c7007e1e82002c001126e004c26a8439000a01ac2cd80ae8017000c0138149001a002c015807107e200da002c00106920012008c2e50005002e000866b177a004422e8048801303a40c490a30c4d0016335821919d9000e00b80210012000c096802100120154002800100420024005800300de197c030802900ae196c00d874f120623ec4828adf103e2c245b885990efe1b9c314907503f224bc0e38135004e026424680430136139c4c4816106e9006e00080030cbe01840408069018a12a428283dd00ce087c5aa8ba904ee25c2005c02100162ffc0358e810259002e02a80210012002c002c005010d002e32f80611e9a01a414980530ea223ec0138b090096)))) (q (q (ReplayFast.packedGroup 4 0x22016c52b005a06ea00fc0070cee00d430684e700320092007c14900060d6c3a888fd120623ec45b88d111d22c24014808b1a5e003c03f80e5022a028c08d851d17f237e4019400f8292007c009800501061d4447e88b70052022c5ed808f0e36003c02b80310076120c055803709aa00e201dc71b00761d4447d8b090052145c0454037800a1c6c0078057004e00dc00f801301061d4448387b7120a2dc447e8b151ade010403780fb1d1e01aa01dc00f00ae009c01b800501061d444828b7111f62c24481881f1266327c3bf878100d600ec07d806e801f007c009800501061d4447d8b090052022c697814911fa22dc5ed80ed120e1edc4828b71011e000c1ad822b16c21e04083800f0af220b4241819d0215003e047819b02fa0424007403f8ea223ec584802900a100e62ba8bb0806706bc131401f802e004406080290116004400280830e9e00dc47d8b09003e015c0138933120621ec38d852b0e122b643c08b6100de1bec2cc80890a41007e3358c550efe01ac09280270dce12bc00f8c5d006500de038802918fa022a014c769000500160028016801f003c02e40018052000201ac7a70001007600e80008067045c000402da1660002015d07d000100967eb8000804724ec00040219c8a000200dcc4d0001006606280008017) (ReplayFast.packedGroup 3 0x6001875311f62c24000807f18b60032000c00500021d4c47d8b09001e00fc32f87810efe166437380110182009c004ca8f095e3a9c55d81f9038e001c09a4001801e005c00080090eaa01fc47d8b0918b600a40454001801e005c07c806f000a020c2f2800300020b940148057011601043aa890311f623a440f8b091a5e1154403802300fe04540878df9180a06b40054023802e003c3aa88fb1612000c172865f00c2009c016803c802f005c0088071001e00a404580c90bb6009c077806f0eaa049c48188fb00d6231c5848617005e1df200cc6e703f22f3a004c0050006197c00f808100c20d2c01180690032)) (q (ReplayFast.packedGroup 2 0x3043c0877f0b321b9c004400f807e000400180f9003e01bc32d8056801b00fc00081490c9e01bc013800d17fe073c035400d804e00fc00080930292193c0378097010e0014041863300be03ec03580f70ea2035c47d8b0915261fb43bf8019064d002e0018007007e00ac00d848b004a001407c804d0039) (q (ReplayFast.packedGroup 1 0xfc002807f01a6195c02b8021000e006c005848b004a0eec00980a10ea223f458a8ad305c90016002803f000218cc0068011001e1d4447d80271612) (ReplayFast.packedGroup 0 0x5400180010c66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h58 h59 h61 h62 h63 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z4074,Z905,Z905⟩,Z1768,Z2580⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1063 6),(R u70 Z1938 70),Z2691⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,Z1277,(R (R Z2166 u105 105) u122 122),Z2829⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2360,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3514,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z4107,Z942,Z942⟩,Z1803,Z2626⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,(R u70 Z1102 70),(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,Z1322,(R (R Z2217 u105 105) u123 123),Z2872⟩,⟨⟨Z769,Z3983,Z769,Z769⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u63 Z2398 63),Z3319⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨(R Z977 u28 28),Z4127,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1840,Z2654⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,(R u71 Z1150 71),(R Z2035 u48 48),(R Z2779 u62 62)⟩,⟨⟨Z619,Z3920,Z619,Z619⟩,Z1405,Z2261,Z2908⟩,⟨⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,(R u128 Z2467 128),Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3617,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z4148,Z1022,Z1022⟩,Z1883,Z2675⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,(R Z1210 u96 96),(R u57 Z2081 57),Z2801⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u31 31) u61 61),(R Z2299 u61 61),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z875,Z4051,Z875,Z875⟩,Z1731,(R u57 Z2505 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3489,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4080,Z919,Z919⟩,Z1774,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3689,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1073 6),(R u70 Z1949 70),Z2696⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3866,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),Z2170,Z2838⟩,⟨⟨(R u71 Z723 71),(R Z3964 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u96 96),Z2367,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,(R Z4111 u62 62),Z950,Z950⟩,(R Z1823 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z433,Z3743,Z433,Z433⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R u125 Z2735 125)⟩,⟨⟨Z584,Z3903,Z584,Z584⟩,(R (R Z1348 u31 31) u59 59),(R (R Z2222 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨⟨(R Z789 u96 96),(R Z4000 u48 48),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1640,Z2409,Z3325⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨Z985,(R Z4132 u48 48),Z985,Z985⟩,Z1848,Z2658⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,(R u71 Z1156 71),Z2048,Z2783⟩,⟨⟨(R u6 Z635 6),(R Z3924 u48 48),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z847,Z4032,Z847,Z847⟩,Z1705,(R u128 Z2475 128),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4153,Z1035,Z1035⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z507,Z3829,Z507,Z507⟩,(R u57 Z1220 57),Z2135,Z2807⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1475 u89 89),(R u125 Z2310 125),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z882,(R Z4055 u48 48),Z882,Z882⟩,Z1742,Z2545,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4085,Z926,Z926⟩,Z1780,Z2595⟩,⟨⟨(R u1 Z376 1),Z3708,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),(R u7 Z1962 7),Z2700⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,Z1309,Z2188,(R Z2853 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2376,(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z4116,Z957,Z957⟩,Z1828,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,(R u7 Z1126 7),(R u71 Z2002 71),Z2756⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,Z2253,Z2888⟩,⟨⟨(R u1 Z800 1),Z4008,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1661,Z2415,Z3333⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3591,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z992,(R Z4138 u62 62),Z992,Z992⟩,Z1852,Z2662⟩,⟨⟨Z478,Z3803,Z478,Z478⟩,(R u32 Z1172 32),Z2063,Z2790⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1422 u96 96),Z2269,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,Z1716,Z2483,Z3385⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4158,Z1048,Z1048⟩,(R u6 Z1915 6),Z2683⟩,⟨⟨Z516,Z3837,Z516,Z516⟩,(R u57 Z1229 57),(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨Z686,Z3950,Z686,Z686⟩,(R u32 Z1484 32),Z2329,(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z892,Z4059,Z892,Z892⟩,Z1746,Z2557,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4102,Z933,Z933⟩,Z1794,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),(R u7 Z1971 7),Z2713⟩,⟨⟨Z568,Z3885,Z568,Z568⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),(R Z2858 u127 127)⟩,⟨⟨(R u32 Z742 32),Z3973,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R Z1584 u96 96) u127 127),Z2382,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3564,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u28 28),(R Z4121 u62 62),(R Z973 u28 28),(R Z973 u28 28)⟩,Z1835,Z2650⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,(R u71 Z1142 71),Z2011,Z2765⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,(R Z1373 u123 123),Z2257,(R u128 Z2896 128)⟩,⟨⟨(R u1 Z808 1),(R Z4012 u62 62),(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1687 u105 105) u113 113),(R Z2431 u127 127),Z3341⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3613,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,(R Z4143 u48 48),Z1002,Z1002⟩,(R Z1874 u5 5),Z2666⟩,⟨⟨Z490,Z3816,Z490,Z490⟩,(R u32 Z1181 32),(R u57 Z2074 57),Z2794⟩,⟨⟨(R u6 Z653 6),Z3933,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1427 u96 96),Z2280,(R u128 Z3096 128)⟩,⟨⟨Z868,Z4045,Z868,Z868⟩,Z1724,(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3653,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),(R Z4163 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,(R u57 Z1235 57),Z2158,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z697 7),Z3956,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1493 32),Z2356,(R u128 Z3199 128)⟩,⟨⟨Z898,(R Z4069 u48 48),Z898,Z898⟩,Z1752,(R Z2565 u58 58),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z4075 u62 62),Z907,Z907⟩,Z1769,Z2583⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3663,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1065 6),(R u70 Z1940 70),Z2692⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,Z1286,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2361,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3515,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z4108,Z945,Z945⟩,Z1806,Z2627⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R Z2725 u61 61)⟩,⟨⟨Z578,Z3899,Z578,Z578⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R (R Z2219 u105 105) u123 123),Z2875⟩,⟨⟨Z772,Z3986,Z772,Z772⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u63 Z2399 63),Z3320⟩⟩,⟨⟨⟨Z162,Z3572,Z162,Z162⟩,⟨Z979,Z4128,Z979,Z979⟩,Z1841,Z2655⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,(R u71 Z1152 71),Z2042,Z2780⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2262,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1699,(R u128 Z2469 128),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4149,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1889,Z2676⟩,⟨⟨Z501,Z3826,Z501,Z501⟩,(R Z1213 u96 96),(R u57 Z2083 57),Z2803⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u31 31) u61 61),(R Z2301 u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z876,Z4052,Z876,Z876⟩,Z1733,(R u57 Z2506 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4082 u48 48),Z921,Z921⟩,Z1775,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z368,Z3690,Z368,Z368⟩,(R u6 Z1074 6),(R u70 Z1950 70),Z2697⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3868,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),Z2181,Z2839⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1530 u96 96),Z2368,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4113,Z951,Z951⟩,(R Z1824 u44 44),(R Z2643 u113 113)⟩,⟨⟨Z434,Z3746,Z434,Z434⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R Z2749 u113 113)⟩,⟨⟨Z590,Z3904,Z590,Z590⟩,Z1353,Z2250,(R Z2884 u64 64)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,(R u1 Z1644 1),Z2410,Z3327⟩⟩,⟨⟨⟨Z188,Z3578,Z188,Z188⟩,⟨Z986,Z4135,Z986,Z986⟩,Z1849,Z2659⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,Z1158,Z2054,Z2784⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2266,Z3052⟩,⟨⟨Z849,Z4034,Z849,Z849⟩,Z1707,(R u128 Z2477 128),Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3635,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4154,Z1037,Z1037⟩,Z1905,Z2680⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R u125 Z2316 125),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z884,Z4056,Z884,Z884⟩,Z1743,Z2548,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z4086,Z928,Z928⟩,Z1783,Z2607⟩,⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2703⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1312,(R (R Z2191 u44 44) u59 59),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3970,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2378,(R u128 (R (R Z3312 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4118,Z958,Z958⟩,Z1829,Z2647⟩,⟨⟨Z446,Z3763,Z446,Z446⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2757⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),Z2254,(R u128 Z2890 128)⟩,⟨⟨(R u1 Z802 1),Z4009,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1670 65),Z2419,Z3335⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3593,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,(R Z4140 u48 48),Z998,Z998⟩,Z1860,Z2663⟩,⟨⟨Z480,Z3806,Z480,Z480⟩,(R u32 Z1174 32),(R u57 Z2067 57),Z2791⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1423 u96 96),Z2273,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z860,Z4042,Z860,Z860⟩,Z1720,(R u57 Z2490 57),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4159,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨Z519,Z3839,Z519,Z519⟩,(R u57 Z1231 57),(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩,⟨⟨(R u7 Z688 7),Z3951,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2334,(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1748,Z2560,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4103,Z935,Z935⟩,Z1795,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),(R u7 Z1973 7),Z2716⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,(R (R Z1319 u89 89) u122 122),(R Z2196 u59 59),Z2859⟩,⟨⟨(R u32 Z745 32),Z3974,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1601 32),(R u63 Z2394 63),(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3566,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z4123,Z974,Z974⟩,Z1837,Z2651⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,(R u71 Z1144 71),Z2017,Z2766⟩,⟨⟨Z612,Z3917,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),Z2258,(R u128 Z2899 128)⟩,⟨⟨(R u1 Z809 1),Z4016,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1693,(R Z2432 u127 127),Z3351⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3614,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,(R Z4144 u48 48),Z1003,Z1003⟩,(R Z1875 u5 5),Z2667⟩,⟨⟨Z493,Z3817,Z493,Z493⟩,Z1186,(R u57 Z2076 57),Z2796⟩,⟨⟨Z656,Z3934,Z656,Z656⟩,Z1428,Z2289,(R u128 Z3097 128)⟩,⟨⟨Z870,(R Z4046 u62 62),Z870,Z870⟩,Z1725,(R u57 Z2499 57),Z3415⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3656,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4165 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z525,Z3858,Z525,Z525⟩,Z1237,Z2161,(R u63 Z2821 63)⟩,⟨⟨(R u7 Z701 7),Z3957,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1506 u62 62),Z2357,(R u128 Z3200 128)⟩,⟨⟨Z900,Z4070,Z900,Z900⟩,Z1754,(R Z2566 u58 58),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3483,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4078,Z913,Z913⟩,Z1771,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3668,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1069 6),(R u70 Z1944 70),Z2693⟩,⟨⟨Z532,Z3863,Z532,Z532⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2362,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z4109,Z947,Z947⟩,(R Z1820 u44 44),Z2630⟩,⟨⟨Z425,Z3733,Z425,Z425⟩,Z1105,(R u71 Z1991 71),(R Z2726 u61 61)⟩,⟨⟨Z579,Z3901,Z579,Z579⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),(R (R Z2220 u105 105) u123 123),(R Z2880 u64 64)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u63 Z2401 63),Z3321⟩⟩,⟨⟨⟨Z163,Z3574,Z163,Z163⟩,⟨Z980,Z4129,Z980,Z980⟩,Z1846,Z2656⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R u71 Z1153 71),Z2043,Z2781⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2263,(R u57 Z2927 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4029,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1701,(R u128 Z2471 128),Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4150,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z504,Z3827,Z504,Z504⟩,(R Z1214 u96 96),Z2117,Z2804⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u31 31) u61 61),(R Z2302 u61 61),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z878,Z4053,Z878,Z878⟩,Z1736,Z2541,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4083,Z924,Z924⟩,Z1777,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),(R u70 Z1951 70),Z2698⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3875,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1306,Z2183,Z2844⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1531 u96 96),Z2372,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4114,Z952,Z952⟩,(R Z1825 u44 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z437,Z3749,Z437,Z437⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2753⟩,⟨⟨Z596,Z3906,Z596,Z596⟩,Z1354,Z2251,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1647 1),Z2412,Z3328⟩⟩,⟨⟨⟨Z189,Z3579,Z189,Z189⟩,⟨Z987,Z4136,Z987,Z987⟩,Z1850,Z2660⟩,⟨⟨Z474,Z3793,Z474,Z474⟩,Z1163,Z2060,Z2785⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2267,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z854,Z4036,Z854,Z854⟩,Z1710,(R u128 Z2478 128),Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4155,Z1041,Z1041⟩,(R u6 Z1909 6),Z2681⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1482 32),(R u125 Z2318 125),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z886,Z4057,Z886,Z886⟩,Z1744,Z2551,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z4087,Z929,Z929⟩,Z1786,Z2613⟩,⟨⟨(R u1 Z382 1),Z3712,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2704⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,(R Z1316 u89 89),(R (R Z2193 u44 44) u59 59),(R Z2856 u127 127)⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,(R (R Z1582 u96 96) u127 127),Z2380,(R u128 (R (R Z3313 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3557,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z4119,Z963,Z963⟩,Z1830,Z2648⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,(R Z1132 u31 31),(R u71 Z2004 71),Z2759⟩,⟨⟨Z607,Z3912,Z607,Z607⟩,(R (R Z1371 u89 89) u123 123),Z2255,(R u128 Z2893 128)⟩,⟨⟨(R u1 Z804 1),Z4010,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),Z2421,Z3337⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,(R Z4141 u48 48),Z1000,Z1000⟩,Z1866,Z2664⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,Z1176,(R u57 Z2070 57),Z2792⟩,⟨⟨(R u6 Z650 6),Z3931,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1424 u96 96),Z2275,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z863,Z4043,Z863,Z863⟩,Z1721,(R u57 Z2493 57),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),(R Z4160 u62 62),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1920 6),Z2685⟩,⟨⟨Z521,Z3840,Z521,Z521⟩,(R u57 Z1232 57),Z2154,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2336,(R u125 Z3193 125)⟩,⟨⟨Z896,(R Z4061 u62 62),Z896,Z896⟩,Z1749,(R Z2562 u58 58),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,(R Z4105 u48 48),Z937,Z937⟩,Z1796,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R u7 Z1976 7),Z2719⟩,⟨⟨Z574,Z3895,Z574,Z574⟩,(R (R Z1320 u89 89) u122 122),Z2203,Z2863⟩,⟨⟨(R u32 Z751 32),(R Z3975 u62 62),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R (R Z1608 u28 28) u31 31) 32),Z2395,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3568,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u28 28),(R Z4124 u48 48),(R Z975 u28 28),(R Z975 u28 28)⟩,Z1838,Z2652⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,(R u71 Z1146 71),Z2023,(R Z2777 u62 62)⟩,⟨⟨Z613,Z3918,Z613,Z613⟩,Z1403,Z2259,(R u128 Z2902 128)⟩,⟨⟨Z814,(R Z4024 u48 48),Z814,Z814⟩,Z1695,(R Z2433 u127 127),Z3352⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3615,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,(R (R Z4145 u48 48) u62 62),Z1013,Z1013⟩,(R Z1876 u5 5),Z2671⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,Z1196,(R u57 Z2078 57),Z2797⟩,⟨⟨(R u70 Z661 70),(R Z3935 u62 62),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1433,Z2294,Z3098⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,Z1727,(R u57 Z2502 57),Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3658,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1057,(R u6 Z1925 6),Z2689⟩,⟨⟨Z526,Z3859,Z526,Z526⟩,Z1269,(R (R Z2164 u105 105) u122 122),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z704 7),Z3958,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2358,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z902,Z4072,Z902,Z902⟩,Z1760,(R Z2567 u58 58),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z4079,Z916,Z916⟩,Z1772,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3670,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1071 6),(R u70 Z1947 70),Z2695⟩,⟨⟨Z538,Z3864,Z538,Z538⟩,(R (R Z1292 u28 28) u58 58),(R Z2169 u122 122),Z2836⟩,⟨⟨(R u71 Z721 71),(R Z3963 u48 48),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u96 96),Z2366,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z948,Z4110,Z948,Z948⟩,(R Z1821 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z431,Z3735,Z431,Z431⟩,Z1110,(R u71 Z1993 71),(R u125 Z2728 125)⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),(R Z2221 u123 123),(R Z2881 u64 64)⟩,⟨⟨(R Z786 u96 96),(R Z3999 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2404 u48 48),Z3322⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨Z981,(R Z4130 u62 62),Z981,Z981⟩,Z1847,Z2657⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,(R u71 Z1155 71),Z2045,Z2782⟩,⟨⟨Z633,(R Z3923 u48 48),Z633,Z633⟩,Z1411,Z2264,(R u57 Z2928 57)⟩,⟨⟨Z845,(R Z4030 u62 62),Z845,Z845⟩,Z1704,(R u128 Z2473 128),Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1031,(R Z4151 u62 62),Z1031,Z1031⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,(R Z1215 u96 96),Z2126,Z2806⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1454 u31 31) u61 61),(R u125 Z2305 125),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z880,Z4054,Z880,Z880⟩,Z1741,Z2542,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4084,Z925,Z925⟩,Z1778,Z2594⟩,⟨⟨(R u1 Z373 1),Z3707,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1958,Z2699⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3880,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1307,Z2185,Z2845⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1533 u96 96),Z2374,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,(R Z4115 u48 48),Z954,Z954⟩,Z1826,(R Z2645 u123 123)⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2754⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,Z1356,Z2252,(R u128 Z2887 128)⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),Z2413,Z3331⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1851,Z2661⟩,⟨⟨Z477,Z3801,Z477,Z477⟩,(R u32 Z1168 32),Z2061,Z2786⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,Z2268,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z856,(R Z4040 u48 48),Z856,Z856⟩,Z1715,(R u128 Z2480 128),Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,(R Z4156 u62 62),Z1043,Z1043⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨Z513,Z3835,Z513,Z513⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨Z682,Z3949,Z682,Z682⟩,(R u32 Z1483 32),(R Z2324 u105 105),(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z889,Z4058,Z889,Z889⟩,Z1745,Z2554,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z4088 u62 62),Z931,Z931⟩,Z1789,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z383 1),Z3713,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),(R u7 Z1968 7),Z2707⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),(R Z2857 u127 127)⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,(R (R Z1583 u96 96) u127 127),Z2381,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3563,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,Z4120,Z964,Z964⟩,Z1833,Z2649⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u71 Z1139 71),Z2005,Z2760⟩,⟨⟨Z609,Z3915,Z609,Z609⟩,(R (R Z1372 u89 89) u123 123),Z2256,Z2895⟩,⟨⟨(R u1 Z806 1),(R Z4011 u62 62),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1679 65),(R Z2429 u127 127),Z3339⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3602,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,(R Z4142 u48 48),Z1001,Z1001⟩,Z1869,Z2665⟩,⟨⟨Z484,Z3813,Z484,Z484⟩,(R u32 Z1178 32),(R u57 Z2072 57),Z2793⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1426 u96 96),Z2276,(R u128 Z3095 128)⟩,⟨⟨Z866,Z4044,Z866,Z866⟩,Z1722,(R u57 Z2496 57),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3652,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z4162,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨Z522,Z3841,Z522,Z522⟩,(R u57 Z1234 57),Z2156,Z2819⟩,⟨⟨(R u7 Z695 7),Z3955,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1492 32),(R (R Z2353 u48 48) u62 62),(R u128 Z3198 128)⟩,⟨⟨Z897,Z4063,Z897,Z897⟩,Z1751,(R Z2563 u58 58),Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z939,Z4106,Z939,Z939⟩,Z1799,(R Z2620 u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3719,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1100 70),(R u7 Z1977 7),(R Z2721 u61 61)⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,(R Z1321 u122 122),Z2214,Z2869⟩,⟨⟨(R Z761 u48 48),(R Z3976 u62 62),(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u63 Z2396 63),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3569,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u28 28),Z4125,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1839,Z2653⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,(R u71 Z1148 71),(R Z2033 u48 48),(R Z2778 u62 62)⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,Z1404,Z2260,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1696,(R u128 Z2464 128),Z3353⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3616,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z4147,Z1019,Z1019⟩,Z1880,Z2674⟩,⟨⟨Z496,Z3824,Z496,Z496⟩,Z1202,(R u57 Z2080 57),Z2800⟩,⟨⟨(R u70 Z664 70),(R Z3936 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,(R Z2297 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z873,Z4049,Z873,Z873⟩,Z1730,(R u57 Z2503 57),Z3424⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3660,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1060 6),(R u70 Z1935 70),Z2690⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,Z1274,(R Z2165 u105 105),(R u63 Z2824 63)⟩,⟨⟨(R Z709 u31 31),Z3959,(R Z709 u31 31),(R Z709 u31 31)⟩,Z1513,Z2359,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z903,Z4073,Z903,Z903⟩,Z1763,Z2579,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
