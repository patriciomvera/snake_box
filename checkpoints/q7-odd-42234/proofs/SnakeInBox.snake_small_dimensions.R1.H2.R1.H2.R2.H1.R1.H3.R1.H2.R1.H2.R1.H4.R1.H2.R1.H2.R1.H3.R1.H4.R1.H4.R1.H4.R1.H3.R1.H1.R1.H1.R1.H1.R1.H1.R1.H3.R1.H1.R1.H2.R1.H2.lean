import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2172510 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 66527500738601) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 3342663) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399583387) (lf 126457259802696) (lf 103916399583387) (lf 103916399583387)) (lf 14698586323)) (node (node (lf 647215) (lf 1144045712696787118) (lf 647215) (lf 647215)) (node (lf 89462576903014139050622984) (lf 3359091) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 136904298930389)) (node (node (lf 7822230220957683957892) (lf 140754602934462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846773498580123812) (lf 1187847) (lf 846773498580123812) (lf 846773498580123812)) (lf 98531217785703672605851654) (lf 14832803997)) (node (node (lf 120409073901723) (lf 3391773) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995733) (lf 98966247473176) (lf 103915996995733) (lf 103915996995733)) (lf 1053962173398221003) (lf 9445746397716005126304))) (node (node (node (lf 172037) (lf 7449960523) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 3490133) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187765) (lf 128657222615126) (lf 106115557187765) (lf 106115557187765)) (lf 1531270608053633044)) (node (node (lf 663569) (lf 1728691) (lf 663569) (lf 663569)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 6644342851) (lf 52233044189259)) (node (node (lf 711652314142883974) (lf 3195139) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040468655) (lf 14228185172) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 69825364451359)) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (node (lf 3422871575) (lf 109962437656616) (lf 3422871575) (lf 3422871575)) (lf 14832738501) (lf 15504007331))) (node (node (node (lf 1122313) (lf 876621) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 3277151) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 16643981412) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232641470487)) (node (node (lf 12013707411) (lf 1153058409375531192) (lf 12013707411) (lf 12013707411)) (node (lf 58827831894059) (lf 1187973) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 122610245001371)) (node (node (lf 84122774184073) (lf 3293449) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 17046757502) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147913) (lf 122610245099679)) (node (node (lf 2080595991) (lf 3309873) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 61029808136231))) (node (node (node (lf 1417361) (lf 69826438324327) (lf 1417361) (lf 1417361)) (node (lf 56628003266595) (lf 3539301) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 8191327264458147414166)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 14362386518) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747322053) (lf 12839366271999406604316)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 14362484822) (lf 12148170899) (lf 12148170899)) (lf 58829979607107) (lf 1585320401457348688)) (node (node (lf 8191210140627843104918) (lf 3178813) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 1071984270166769830)))) (node (node (node (node (lf 1204357) (lf 7047028777) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 3457353) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 117661971955796) (lf 102816351084699) (lf 102816351084699)) (lf 14430134467)) (node (node (lf 1695889) (lf 7449944145) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 3506547) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197695665) (lf 136903762026649)) (node (node (lf 47830433718291) (lf 17249067233) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 10201653272) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 53332690034767)) (node (node (lf 981886983818403986) (lf 3244321) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 116558433779736) (lf 103915996881045) (lf 103915996881045)) (lf 630859) (lf 6913040483))) (node (node (node (lf 1220741) (lf 61030076801067) (lf 1220741) (lf 1220741)) (node (lf 15235113123) (lf 3424599) (lf 15235113123) (lf 15235113123)) (node (lf 103916399665325) (lf 14630551642) (lf 103916399665325) (lf 103916399665325)) (lf 121510330785941)) (node (node (lf 1712273) (lf 206716307046456) (lf 1712273) (lf 1712273)) (node (lf 6789194545579406164104) (lf 3383707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 104575551798932480008470554)) (node (node (lf 1253401) (lf 3293443) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 14630838362) (lf 12819226791) (lf 12819226791)) (lf 12101532530700077023300) (lf 105785658223678075989245982)) (node (node (lf 10805813397) (lf 3506473) (lf 10805813397) (lf 10805813397)) (node (lf 1396146674166186006) (lf 123156577386536) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5436465223) (lf 6778806341))) (node (node (node (lf 79791760605864921497911300) (lf 827469) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413531813) (lf 3408225) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (lf 12617996332616565440534)) (node (node (lf 14161207443) (lf 8523833403) (lf 14161207443) (lf 14161207443)) (node (lf 102816082665643) (lf 11275378728) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 3260685) (lf 119307817394327) (lf 119307817394327)) (node (lf 864788446778294416) (lf 11275477032) (lf 864788446778294416) (lf 864788446778294416)) (lf 128106595131529) (lf 140202699579551)) (node (node (lf 6375596055) (lf 3473717) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184565) (lf 136351522422836) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 13208364209916567142438))) (node (node (node (lf 1679493) (lf 69826438291503) (lf 1679493) (lf 1679493)) (node (lf 96218610196643) (lf 3457383) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 999917328870719638)) (node (node (lf 86321931657363) (lf 69826438225983) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 15033475168) (lf 4094009387) (lf 4094009387)) (lf 954875284410613892) (lf 15101305051)) (node (node (lf 50031738724379) (lf 3211543) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 15033573472) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 1585320401457250336)) (node (node (lf 10625473221738958618640) (lf 3350935) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576115739) (lf 14631305306) (lf 34638576115739) (lf 34638576115739)) (lf 1008921229187940496) (lf 66527500755045)))) (node (node (node (node (lf 1335431) (lf 128108608430249) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (node (lf 846779546229620890) (lf 126458065109076) (lf 846779546229620890) (lf 846779546229620890)) (lf 8043744303020015894674)) (node (node (lf 1433759) (lf 1007699) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 3408249) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 136903761928345)) (node (node (lf 47830836371475) (lf 141304358772929) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468971) (lf 12080701492) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 69825498701911)) (node (node (lf 6241361947) (lf 3457315) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 10201366552) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 7181492323))) (node (node (node (lf 73735) (lf 131407411765419) (lf 73735) (lf 73735)) (node (lf 55528088969251) (lf 3359067) (lf 55528088969251) (lf 55528088969251)) (node (lf 12685107357) (lf 139652607492186) (lf 12685107357) (lf 12685107357)) (lf 121510330671253)) (node (node (lf 3422724115) (lf 141303956185305) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3506559) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161584323) (lf 104576584825607806998102042)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 1106020) (lf 1450033) (lf 1450033)) (lf 12101532530700077023240) (lf 123710025195679)) (node (node (lf 14832345237) (lf 3244331) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 136350717116456) (lf 3825639465) (lf 3825639465)) (lf 7449731147) (lf 6778560549))) (node (node (node (lf 7379454313395251101828) (lf 7449960551) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 810742502202318980) (lf 3514795) (lf 810742502202318980) (lf 810742502202318980)) (lf 8523341855) (lf 12617996332616565440534)) (node (node (lf 1220629) (lf 13946306040904549089338) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 12483338298) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 53332555817045)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 12483436602) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769540) (lf 9371954918371161129118)) (node (node (lf 12819112095) (lf 3408183) (lf 12819112095) (lf 12819112095)) (node (lf 106115288604825) (lf 116560715481146) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 128108608643239))) (node (node (node (lf 918828892453732484) (lf 131407411994799) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 783718705347707014) (lf 3309933) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421857) (lf 119311441764505)) (node (node (lf 117108525670547) (lf 1720444884026638398) (lf 117108525670547) (lf 117108525670547)) (node (lf 368677) (lf 15436128358) (lf 368677) (lf 368677)) (lf 56629748359235) (lf 14832853197)) (node (node (lf 10404368998033204142098) (lf 3408153) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 15436226662) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 123705863954585) (lf 3490115) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550665754) (lf 15705047146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5704933443) (lf 7047274569)))) (node (node (node (node (lf 1597603) (lf 128108541313192) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 3375445) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 119861129461846) (lf 33539064504349) (lf 33539064504349)) (lf 46734814781461)) (node (node (lf 1187857) (lf 679987) (lf 1187857) (lf 1187857)) (node (lf 128104984289445) (lf 3506553) (lf 128104984289445) (lf 128104984289445)) (lf 9445602263833815416992) (lf 9150593986187843141784)) (node (node (lf 87421443301523) (lf 141303956119745) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 1572999) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023109831) (lf 52232909938767)) (node (node (lf 4093878293) (lf 3309861) (lf 4093878293) (lf 4093878293)) (node (lf 4228325399) (lf 139648178307096) (lf 4228325399) (lf 4228325399)) (lf 13758980293) (lf 7181459491))) (node (node (node (lf 1122439) (lf 130857655943338) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 3178845) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559213) (lf 136354475212896) (lf 12953559213) (lf 12953559213)) (lf 990909030104334484)) (node (node (lf 3422773267) (lf 140754200363224) (lf 3422773267) (lf 3422773267)) (node (lf 58827026571307) (lf 1106053) (lf 58827026571307) (lf 58827026571307)) (lf 15235342531) (lf 121510733439179)) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11215841098488869093392) (lf 15704580202) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128106595147973) (lf 140202833862863)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (node (lf 8120639529) (lf 109963242962996) (lf 8120639529) (lf 8120639529)) (lf 14027448523) (lf 57731273252903))) (node (node (node (lf 237573) (lf 7449927759) (lf 237573) (lf 237573)) (node (lf 56627600613411) (lf 3391845) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 122609976631447)) (node (node (lf 46731190509587) (lf 17181671612) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 13422862408) (lf 129205167022243) (lf 129205167022243)) (lf 97926681115943859833552900) (lf 51133398294557)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 417811) (lf 13422960712) (lf 417811) (lf 417811)) (lf 8560262142083443769480) (lf 53332690051153)) (node (node (lf 14966579355) (lf 3522871) (lf 14966579355) (lf 14966579355)) (node (lf 864792845361676440) (lf 12483067962) (lf 864792845361676440) (lf 864792845361676440)) (lf 6510223437) (lf 127008828350631))) (node (node (node (lf 385031) (lf 140203773452463) (lf 385031) (lf 385031)) (node (lf 1384489) (lf 3441009) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 136903762043081)) (node (node (lf 117110136316053) (lf 141304358756543) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 16644087928) (lf 12684992683) (lf 12684992683)) (lf 47834057990211) (lf 123709890928797)) (node (node (lf 120407060603027) (lf 3162395) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 16644186232) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 141302345474209)) (node (node (lf 123708011454621) (lf 3342661) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559979) (lf 117661166649416) (lf 105016045559979) (lf 105016045559979)) (lf 5839151123) (lf 8121032805))))) (node (node (node (node (node (lf 286739) (lf 57731139051561) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 3375433) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105015911276715) (lf 128656283091016) (lf 105015911276715) (lf 105015911276715)) (lf 14295916739)) (node (node (lf 9961593105864873607174) (lf 1144045712428351662) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582308) (lf 3391859) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 123709622493337)) (node (node (lf 7822230220957885309060) (lf 1153061708313116862) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 1105937) (lf 1433647) (lf 1433647)) (lf 98531217821735768226848774) (lf 8265136760400524181660)) (node (node (lf 120409073868947) (lf 3440925) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 102264782405656) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 9445746397715736690848))) (node (node (node (lf 303109) (lf 7181459531) (lf 303109) (lf 303109)) (node (lf 12013854883) (lf 3539285) (lf 12013854883) (lf 12013854883)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 12544200348022960848916)) (node (node (lf 1187977) (lf 15168323762) (lf 1187977) (lf 1187977)) (node (lf 128105521225897) (lf 3309947) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 52233044189211)) (node (node (lf 963853893275631750) (lf 3219847) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11745452199) (lf 14362001415) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 69825364418639)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (node (lf 4228177943) (lf 116559507521576) (lf 4228177943) (lf 4228177943)) (lf 990906280989769924) (lf 15772442819))) (node (node (node (lf 40134926082057) (lf 876589) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119098552483) (lf 3318163) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564735) (lf 17046683748) (lf 1564735) (lf 1564735)) (lf 47834326425623)) (node (node (lf 14161191059) (lf 1153058409375531192) (lf 14161191059) (lf 14161191059)) (node (lf 58827831861283) (lf 10200743941) (lf 58827831861283) (lf 58827831861283)) (lf 42336097181763) (lf 120410684874907)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 797232803100295312) (lf 10200743953) (lf 797232803100295312) (lf 797232803100295312)) (lf 128107132035269) (lf 140202699612367)) (node (node (lf 4228112411) (lf 3375413) (lf 4228112411) (lf 4228112411)) (node (lf 66524279021593) (lf 12080414772) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 13208364209916567371846))) (node (node (node (lf 1679505) (lf 69826438324303) (lf 1679505) (lf 1679505)) (node (lf 6912532515) (lf 3359079) (lf 6912532515) (lf 6912532515)) (lf 864796144299262110) (lf 999917878962176150)) (node (node (lf 46732801187861) (lf 69827243663455) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 14630469637) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7822338331541218279556) (lf 12839352759550854397980)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 14630469649) (lf 12550824099) (lf 12550824099)) (lf 12175256455500821782594) (lf 12986944728738600452128)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 13423345736) (lf 34638710399003) (lf 34638710399003)) (lf 941365585509941392) (lf 1071983720075411622)))) (node (node (node (node (lf 1335429) (lf 66527500509225) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 3490121) (lf 3422855203) (lf 3422855203)) (node (lf 855787295844221098) (lf 119860995244116) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134419)) (node (node (lf 1302663) (lf 663601) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 3539315) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695649) (lf 136904298930377)) (node (node (lf 2080579607) (lf 17249067201) (lf 2080579607) (lf 2080579607)) (node (lf 7449485359) (lf 11274616839) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 69825498701915)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 117657945423896) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 7181475939))) (node (node (node (lf 1351813) (lf 109412288176132714901618730) (lf 1351813) (lf 1351813)) (node (lf 8338730055520019054755) (lf 3473751) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 117112149942421)) (node (node (lf 1204243) (lf 25233924152) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3408255) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97322144410151951708749891) (lf 104576584825608357357961242)) (node (node (lf 18143619768341) (lf 3326211) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 15033171975) (lf 16040452263) (lf 16040452263)) (lf 12101424440460528091144) (lf 123710025195735)) (node (node (lf 12684894365) (lf 3522857) (lf 12684894365) (lf 12684894365)) (node (lf 1396149973103722518) (lf 11275108392) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6376005711) (lf 6778806309))) (node (node (node (lf 110512261243017) (lf 827437) (lf 110512261243017) (lf 110512261243017)) (node (lf 774711505958748292) (lf 3440993) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705583) (lf 136355146301546) (lf 69823216705583) (lf 69823216705583)) (lf 1540282755446358038)) (node (node (lf 12013756563) (lf 8255266907) (lf 12013756563) (lf 12013756563)) (node (lf 129204361732267) (lf 12080021509) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 990912328639266970)) (node (node (lf 101715094462601) (lf 3293453) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466419) (lf 12080021521) (lf 1466419) (lf 1466419)) (lf 128107668971721) (lf 9371954918371161194702)) (node (node (lf 6375858207) (lf 3506485) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 139650057355316) (lf 101716973658265) (lf 101716973658265)) (lf 16040845519) (lf 13208364209366475784230))) (node (node (node (lf 1417373) (lf 110621361574202983892762670) (lf 1417373) (lf 1417373)) (node (lf 127004935774371) (lf 3506535) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287591070) (lf 123709622509781)) (node (node (lf 99516071190675) (lf 1720444884832075870) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 819205) (lf 4094042157) (lf 4094042157)) (lf 954875284611965060) (lf 121510733455565)) (node (node (lf 50031738740763) (lf 3227927) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 819217) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 1585320401323032608)) (node (node (lf 10625756950164884652048) (lf 3547567) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 67624193450027) (lf 15033958496) (lf 67624193450027) (lf 67624193450027)) (lf 1728595) (lf 57731273498697)))) (node (node (node (node (lf 1597575) (lf 136904835670185) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 3244363) (lf 6644097059) (lf 6644097059)) (node (lf 855786745484361882) (lf 128657088397396) (lf 855786745484361882) (lf 855786745484361882)) (lf 1744981)) (node (node (lf 1695903) (lf 1007667) (lf 1695903) (lf 1695903)) (node (lf 101716168335497) (lf 3424633) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545760) (lf 9150593986187843240136)) (node (node (lf 5838659603) (lf 17249018081) (lf 5838659603) (lf 5838659603)) (node (lf 4228243495) (lf 12482723847) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 53332690001951)) (node (node (lf 2214830101) (lf 3522851) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 126454038577176) (lf 846777897163456660) (lf 846777897163456660)) (lf 630853) (lf 6913024067))) (node (node (node (lf 188423) (lf 129207851638955) (lf 188423) (lf 188423)) (node (lf 29140078338083) (lf 3391835) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557138605) (lf 15033204832) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573217476)) (node (node (lf 5570207763) (lf 141303956185273) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 57349) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 122610379350227)) (node (node (lf 31338296188949) (lf 3482023) (lf 31338296188949) (lf 31338296188949)) (node (lf 3288719405) (lf 15435874311) (lf 3288719405) (lf 3288719405)) (lf 12101532530700077006856) (lf 123710025162959)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (node (lf 3825639449) (lf 139649252048936) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 13134550210374361710628))) (node (node (node (lf 237585) (lf 8523735147) (lf 237585) (lf 237585)) (node (lf 1368103) (lf 3195235) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 122610110882003)) (node (node (lf 29138736029715) (lf 17248788669) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 1572869) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 53332555817037)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 1572881) (lf 3557187603) (lf 3557187603)) (lf 7969930299079227113608) (lf 9371954918370892693662)) (node (node (lf 14966595743) (lf 3424567) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184553) (lf 117660227125306) (lf 136902151184553) (lf 136902151184553)) (lf 6510223439) (lf 131407277777095))) (node (node (node (lf 253969) (lf 140203773485263) (lf 253969) (lf 253969)) (node (lf 1035920284480454790) (lf 3285391) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744829) (lf 123709622509769)) (node (node (lf 117110136283283) (lf 14093884496544365527102) (lf 117110136283283) (lf 117110136283283)) (node (lf 499757) (lf 15704342533) (lf 499757) (lf 499757)) (lf 47834058006599) (lf 14832853149)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 15704342545) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 141302345490641)) (node (node (lf 123708011454623) (lf 3178821) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178115550791936065562) (lf 16644571256) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933395) (lf 7047274537)))) (node (node (node (node (lf 873787397950718084) (lf 136355079848104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 3391829) (lf 11476967587) (lf 11476967587)) (node (lf 1423171021246464044) (lf 123159664394326) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 51132995510293)) (node (node (lf 139273) (lf 1666398938913718322) (lf 139273) (lf 139273)) (node (lf 101716168319113) (lf 3539321) (lf 101716168319113) (lf 101716168319113)) (lf 1597507) (lf 9150593986187708924056)) (node (node (lf 118207768879251) (lf 1157564758855778496) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 13422362631) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 69825364451415)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 3825524759) (lf 98967321215016) (lf 3825524759) (lf 3825524759)) (lf 14832738507) (lf 106993846205060452603936802))) (node (node (node (lf 1237127) (lf 129207784521898) (lf 1237127) (lf 1237127)) (node (lf 55528894308389) (lf 3195229) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559197) (lf 139653010145376) (lf 12953559197) (lf 12953559197)) (lf 990910679573102740)) (node (node (lf 82814444134824463330082835) (lf 140754200363192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32438613270563) (lf 139269) (lf 32438613270563) (lf 32438613270563)) (lf 14161633475) (lf 121510733439131)) (node (node (lf 10330428900450345598984) (lf 3178761) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 16643981319) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 140202833862815)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (node (lf 8120639513) (lf 116560312827956) (lf 8120639513) (lf 8120639513)) (lf 14027448519) (lf 61029808365639))) (node (node (node (lf 368669) (lf 7449927727) (lf 368669) (lf 368669)) (node (lf 3154452519) (lf 3424613) (lf 3154452519) (lf 3154452519)) (lf 140200686117039) (lf 118211661586583)) (node (node (lf 46732801122323) (lf 17181671612) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 14227767301) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 53332555767885)) (node (node (lf 7969714099905612644488) (lf 3358995) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 53332690051105)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120764056) (lf 126456320278586) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6510223433) (lf 1071984270166999238))) (node (node (node (lf 647175) (lf 1144045712696983758) (lf 647175) (lf 647175)) (node (lf 26940786663461) (lf 3457393) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 119311441666201)) (node (node (lf 117110136348821) (lf 140203773386943) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 17046683653) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 15101305037)) (node (node (lf 120409073885339) (lf 3195163) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973740197) (lf 17046683665) (lf 101716973740197) (lf 101716973740197)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 123708011454617) (lf 3162439) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559963) (lf 119860189937736) (lf 105016045559963) (lf 105016045559963)) (lf 6107586627) (lf 7047258185))))) (node (node (node (node (node (lf 548883) (lf 8121032777) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 3408201) (lf 1335331) (lf 1335331)) (node (lf 105015911276699) (lf 136352864600136) (lf 105015911276699) (lf 105015911276699)) (lf 14295916691)) (node (node (lf 1302673) (lf 909393) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 3424627) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 136903762026697)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 1187975) (lf 3288719403) (lf 3288719403)) (lf 98531217821735768159698950) (lf 1826911)) (node (node (lf 837756402579759250) (lf 3178785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 12886147096) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 9445746396616225063072))) (node (node (node (lf 565253) (lf 7181459499) (lf 565253) (lf 565253)) (node (lf 15235080355) (lf 3359063) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187741) (lf 139652339056726) (lf 106115557187741) (lf 106115557187741)) (lf 1531274456545656852)) (node (node (lf 1319057) (lf 2039929) (lf 1319057) (lf 1319057)) (node (lf 128104984289417) (lf 3416479) (lf 128104984289417) (lf 128104984289417)) (lf 5570617411) (lf 51133398278219)) (node (node (lf 963857191877664902) (lf 3227907) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819226795) (lf 14362402902) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 69825364418591)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (node (lf 1396149973103820838) (lf 117659019165736) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1695823) (lf 15772442787))) (node (node (node (lf 79790579942186610048679940) (lf 7181475917) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517145063587) (lf 3342687) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 128658296356966) (lf 4228341807) (lf 4228341807)) (lf 52232641372183)) (node (node (lf 10403111059) (lf 8523833451) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 10201636888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 999920078253867210)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544912) (lf 10201735192) (lf 864788446912544912) (lf 864788446912544912)) (lf 128107668906181) (lf 140202699612319)) (node (node (lf 6375596059) (lf 3391797) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703145) (lf 126455917625396) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 13208364209916567371814))) (node (node (node (lf 1286277) (lf 69826438324271) (lf 1286277) (lf 1286277)) (node (lf 6912598055) (lf 3408231) (lf 6912598055) (lf 6912598055)) (lf 1144019871287689390) (lf 972895731106496662)) (node (node (lf 83417800140907063963435012) (lf 69827243663423) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 14630821978) (lf 1417261) (lf 1417261)) (lf 918844288368394372) (lf 123709890978005)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 14630920282) (lf 12550824083) (lf 12550824083)) (lf 12175328513094859710530) (lf 1585320401457348640)) (node (node (lf 53328528793625) (lf 3309885) (lf 53328528793625) (lf 53328528793625)) (node (lf 67624193466427) (lf 14228652116) (lf 67624193466427) (lf 67624193466427)) (lf 1008921229322190992) (lf 1908841)))) (node (node (node (node (lf 1597573) (lf 136904835915977) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 3539273) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844221082) (lf 123159530176596) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569923)) (node (node (lf 1433735) (lf 1657385142991847472) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 3252619) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 123709622395033)) (node (node (lf 47830836387863) (lf 141304358969569) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 11275395112) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 53332690034719)) (node (node (lf 1946378261) (lf 3359011) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 119856968712216) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 6778806339))) (node (node (node (lf 1613957) (lf 131407411962059) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 3490135) (lf 1351717) (lf 1351717)) (node (lf 12685107381) (lf 128657491050586) (lf 12685107381) (lf 12685107381)) (lf 121510599237829)) (node (node (lf 1543675923) (lf 206716307046456) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3441023) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 104576584825608357357895706)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 15033491552) (lf 16040583343) (lf 16040583343)) (lf 99135754491495030974873608) (lf 123710025195727)) (node (node (lf 14832378013) (lf 3162411) (lf 14832378013) (lf 14832378013)) (node (lf 1396149972701069334) (lf 126455112319016) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449747535) (lf 55531981545509))) (node (node (node (lf 6198790635083801870468) (lf 1639368545190641708) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 810740302977712260) (lf 3473761) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216705567) (lf 139653681234026) (lf 69823216705567) (lf 69823216705567)) (lf 1540278906820018198)) (node (node (lf 14161240211) (lf 8255266875) (lf 14161240211) (lf 14161240211)) (node (lf 102815948431523) (lf 12080685108) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 999919527894007962)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 434227) (lf 12080783412) (lf 434227) (lf 434227)) (lf 128107132035209) (lf 8265145767599913156766)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 12886425658) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 131407277777123))) (node (node (node (lf 1679517) (lf 140203773485287) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 3539303) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196232862) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 1720444884832075838) (lf 117108257235091) (lf 117108257235091)) (node (lf 401453) (lf 1089636) (lf 401453) (lf 401453)) (lf 1630279) (lf 14832853205)) (node (node (lf 50031738707987) (lf 3277079) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 1187940) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 123710025212121)) (node (node (lf 10625756950164884619280) (lf 3359043) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 94902964506261946789871642) (lf 1572964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839167571) (lf 57731273498665)))) (node (node (node (node (lf 1335443) (lf 136355080093896) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 3260747) (lf 6644129827) (lf 6644129827)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (lf 51132995625029)) (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 3449251) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 8265118743802991411352)) (node (node (lf 5838725143) (lf 17249018049) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 12483354682) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 69825498701903)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (node (lf 3825623063) (lf 128653061865496) (lf 3825623063) (lf 3825623063)) (lf 761933) (lf 6913024035))) (node (node (node (lf 319495) (lf 130857656139978) (lf 319495) (lf 319495)) (node (lf 55528894275619) (lf 3440987) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138589) (lf 126458870415456) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573217428)) (node (node (lf 1812127763) (lf 141303956054201) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 1105925) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 122610379350219)) (node (node (lf 31338296188937) (lf 3514795) (lf 31338296188937) (lf 31338296188937)) (node (lf 3288719401) (lf 15436144742) (lf 3288719401) (lf 3288719401)) (lf 114912455614661) (lf 140202833862871)) (node (node (lf 8117414157133615939732) (lf 3359023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120639541) (lf 102266661453876) (lf 8120639541) (lf 8120639541)) (lf 7449731143) (lf 1892455))) (node (node (node (lf 368657) (lf 7449960495) (lf 368657) (lf 368657)) (node (lf 25841275035683) (lf 3309923) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405487) (lf 119311441748167)) (node (node (lf 46730922074131) (lf 2097372) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 1572997) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 53332555816989)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 483379) (lf 1573009) (lf 483379) (lf 483379)) (lf 8560226109437932765320) (lf 9371950412022486253726)) (node (node (lf 10671579287) (lf 3473719) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184537) (lf 119859250413626) (lf 136902151184537) (lf 136902151184537)) (lf 53331750395977) (lf 131407277777063))) (node (node (node (lf 385041) (lf 140203773485231) (lf 385041) (lf 385041)) (node (lf 1035923583082487942) (lf 3342703) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691389089) (lf 136904298930391)) (node (node (lf 99516339658901) (lf 141304358887647) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 15704563818) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 123709890928845)) (node (node (lf 120407194837147) (lf 3490073) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 15704662122) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 106113677893785) (lf 3195205) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124557991190806554) (lf 17047224446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6107619411) (lf 66527500755017)))) (node (node (node (node (lf 1089541) (lf 1925227) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 3424597) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464028) (lf 14362116182) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 1531274456545771588)) (node (node (lf 270353) (lf 1859795) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 3187075) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 1794139)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 13422878792) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 52232909938719)) (node (node (lf 6241624093) (lf 3227943) (lf 6241624093) (lf 6241624093)) (node (lf 4228276263) (lf 102265856147496) (lf 4228276263) (lf 4228276263)) (lf 14027432133) (lf 15772475619))) (node (node (node (lf 1368199) (lf 1071985919098699946) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 3277149) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 15435874404) (lf 12685058221) (lf 12685058221)) (lf 1761367)) (node (node (lf 10134659219) (lf 140754200232120) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 1187845) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 121510733373595)) (node (node (lf 10330428900450345582600) (lf 3211529) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783085) (lf 16644104312) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (node (lf 31339638497305) (lf 117659824472116) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 61029808365607))) (node (node (node (lf 9887797121271134814212) (lf 8523735119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 3457381) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 122609976533143)) (node (node (lf 29139004497941) (lf 1802428) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 14228168788) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 7969822190145161576596) (lf 3490067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 14228267092) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 53332689952801)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (node (lf 1116994424494424216) (lf 128655343566906) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 114912858317001) (lf 1071984270166999206))) (node (node (node (lf 385055) (lf 1144045712696983726) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 3482023) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744801) (lf 136903762043033)) (node (node (lf 6641530511650192507012) (lf 140754603065566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 17046741118) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 15101304989)) (node (node (lf 102815008776339) (lf 3244315) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740181) (lf 17046839422) (lf 101716973740181) (lf 101716973740181)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 7084274890716363292816) (lf 3211591) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399648939) (lf 123158724870216) (lf 103916399648939) (lf 103916399648939)) (lf 6107586579) (lf 7047258153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8121032745) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 3424585) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 139651399532616) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707)) (node (node (lf 1433745) (lf 909361) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 3473779) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728417) (lf 119311307448473)) (node (node (lf 1677910035) (lf 17249067257) (lf 1677910035) (lf 1677910035)) (node (lf 3288719399) (lf 10200743943) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 53332690034775)) (node (node (lf 981871590655615122) (lf 3211553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 109961363914776) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 1859683))) (node (node (node (lf 1122437) (lf 61030076801099) (lf 1122437) (lf 1122437)) (node (lf 12013887651) (lf 3408215) (lf 12013887651) (lf 12013887651)) (node (lf 12953559227) (lf 123159932829786) (lf 12953559227) (lf 12953559227)) (lf 121510599237843)) (node (node (lf 1450129) (lf 25233924200) (lf 1450129) (lf 1450129)) (node (lf 128105521160329) (lf 3359103) (lf 128105521160329) (lf 128105521160329)) (lf 6644359235) (lf 104576584825608357357961290)) (node (node (lf 963857191810515078) (lf 3260675) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16040452267) (lf 14630469639) (lf 16040452267) (lf 16040452267)) (lf 57729259987013) (lf 105784551419033653416149022)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 1396149973103820822) (lf 119858042454056) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 5436465227) (lf 1053968771877191842))) (node (node (node (lf 79791760533807327459983364) (lf 7181475885) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341791) (lf 136354877866086) (lf 4228341791) (lf 4228341791)) (lf 1540282755446358086)) (node (node (lf 12013723795) (lf 8523833435) (lf 12013723795) (lf 12013723795)) (node (lf 96218878664867) (lf 11274616837) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715075) (lf 999920078253867162)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 864788446912512144) (lf 11274616849) (lf 864788446912512144) (lf 864788446912512144)) (lf 119310502109321) (lf 140202699579599)) (node (node (lf 4228112407) (lf 3424565) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 128654940913716) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 13208337187768711561254))) (node (node (node (lf 1417349) (lf 69826438291535) (lf 1417349) (lf 1417349)) (node (lf 88859811084653856798556166) (lf 3424615) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287689374) (lf 999917878962077846)) (node (node (lf 83418980732527781374738436) (lf 69827243532351) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 15033171973) (lf 3020251173) (lf 3020251173)) (lf 954873085387358340) (lf 123709890977997)) (node (node (lf 32437539397651) (lf 3277077) (lf 32437539397651) (lf 32437539397651)) (node (lf 837768498751226002) (lf 15033171985) (lf 837768498751226002) (lf 837768498751226002)) (lf 12175328519692063703115) (lf 12986944728738600452128)) (node (node (lf 53328528777241) (lf 3277119) (lf 53328528777241) (lf 53328528777241)) (node (lf 67624059232299) (lf 14362869846) (lf 67624059232299) (lf 67624059232299)) (lf 1008921229322158224) (lf 7047274597)))) (node (node (node (node (lf 1204359) (lf 136904835915945) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 14227898452) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569875)) (node (node (lf 1695879) (lf 1007715) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 3375481) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 136904298930329)) (node (node (lf 5838675991) (lf 141304358969537) (lf 5838675991) (lf 5838675991)) (node (lf 4228243499) (lf 12080021511) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 53332690001999)) (node (node (lf 4093878299) (lf 3391779) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 123155503644696) (lf 828761849185206420) (lf 828761849185206420)) (lf 663629) (lf 6778806307))) (node (node (node (lf 1105927) (lf 131407411962027) (lf 1105927) (lf 1105927)) (node (lf 29139809902627) (lf 3539287) (lf 29139809902627) (lf 29139809902627)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (lf 121510599237781)) (node (node (lf 1812111379) (lf 206716307046456) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3473791) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 104576584816600607743361050)) (node (node (lf 31337759301641) (lf 3416479) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715651750) (lf 819207) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532526851584983048) (lf 140202833862875)) (node (node (lf 12684861589) (lf 3195179) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 128654135607336) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 57731139018789))) (node (node (node (lf 7379382255801213173892) (lf 1957999) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 810742502000967812) (lf 3490145) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341871) (lf 139654620758136) (lf 8523341871) (lf 8523341871)) (lf 1540282755446259734)) (node (node (lf 7748434236364146507923) (lf 8255135803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204227498147) (lf 12482723845) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 1810525)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959857203) (lf 12482723857) (lf 3959857203) (lf 3959857203)) (lf 128107668906121) (lf 9371954918371161194654)) (node (node (lf 10805829783) (lf 3359031) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 109963645616186) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 128108608643271))) (node (node (node (lf 1679533) (lf 131407411994831) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 3391851) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 136903762043093)) (node (node (lf 99516339626131) (lf 1720444884831944766) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 15435874309) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 121510733455517)) (node (node (lf 10404224882845128286226) (lf 3375385) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 15435874321) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 141302345490653)) (node (node (lf 106113677910169) (lf 3391811) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665770) (lf 15436611686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107603027) (lf 8121032807)))) (node (node (node (node (lf 1597587) (lf 136355080093864) (lf 1597587) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 3342667) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 139652204838996) (lf 33539064504365) (lf 33539064504365)) (lf 51132995624981)) (node (node (lf 927837191354318982) (lf 811059) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 3473785) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933327044768) (lf 9150593986187843240088)) (node (node (lf 84023517438318590189256710) (lf 17248821441) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 1572871) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 69825498701855)) (node (node (lf 6241394717) (lf 3227941) (lf 6241394717) (lf 6241394717)) (node (lf 4228325415) (lf 136349643374616) (lf 4228325415) (lf 4228325415)) (lf 14027432139) (lf 7181459523))) (node (node (node (lf 581639) (lf 130857656139946) (lf 581639) (lf 581639)) (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 128657893703776) (lf 12953559221) (lf 12953559221)) (lf 972894631594852500)) (node (node (lf 5570224147) (lf 136904835801273) (lf 5570224147) (lf 5570224147)) (node (lf 32438747504683) (lf 1089543) (lf 32438747504683) (lf 32438747504683)) (lf 14161600707) (lf 122610379350171)) (node (node (lf 10330428900450345598996) (lf 3547567) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3288703017) (lf 15704342535) (lf 3288703017) (lf 3288703017)) (lf 119310502125765) (lf 123710025162911)) (node (node (lf 1302559) (lf 3408175) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 12886376500) (lf 3825541145) (lf 3825541145)) (lf 7449862223) (lf 57731273482311))) (node (node (node (lf 630801) (lf 8523735143) (lf 630801) (lf 630801)) (node (lf 2751782947) (lf 3375461) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 122610110881991)) (node (node (lf 29139004465171) (lf 2097340) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 13422362629) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 51133398294605)) (node (node (lf 119309428007061) (lf 3293455) (lf 119309428007061) (lf 119309428007061)) (node (lf 417827) (lf 13422362641) (lf 417827) (lf 417827)) (lf 8560262138234951729288) (lf 1843297)) (node (node (lf 12819095707) (lf 3506487) (lf 12819095707) (lf 12819095707)) (node (lf 136901614182553) (lf 123157785346106) (lf 136901614182553) (lf 136901614182553)) (lf 5436448841) (lf 128108608413863))) (node (node (node (lf 647185) (lf 140203773452495) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 3375473) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744825) (lf 123709622509721)) (node (node (lf 117108525703317) (lf 141304358887615) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 15101305045)) (node (node (lf 102814874558611) (lf 3522841) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 16643981329) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 141302345474265)) (node (node (lf 123705863938201) (lf 3227973) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559987) (lf 116561655005256) (lf 105016045559987) (lf 105016045559987)) (lf 5839151171) (lf 66527500754985)))) (node (node (node (node (lf 73733) (lf 7449960547) (lf 73733) (lf 73733)) (node (lf 15235063971) (lf 3473749) (lf 15235063971) (lf 15235063971)) (node (lf 1423171021246398492) (lf 126458199326806) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 1531274456545771540)) (node (node (lf 401425) (lf 1859763) (lf 401425) (lf 401425)) (node (lf 128104447385737) (lf 3195259) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 52233044189267)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 14227767303) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 69825364451407)) (node (node (lf 85837127663781805736280084) (lf 3309863) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228276247) (lf 12886278184) (lf 4228276247) (lf 4228276247)) (lf 14832771277) (lf 15504007363))) (node (node (node (lf 1630343) (lf 876645) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 3342685) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 15704342628) (lf 12685058205) (lf 12685058205)) (lf 52232641470535)) (node (node (lf 10403094675) (lf 136904768684216) (lf 10403094675) (lf 10403094675)) (node (lf 58827026554915) (lf 1089553) (lf 58827026554915) (lf 58827026554915)) (lf 8338874188302428700867) (lf 122610245066907)) (node (node (lf 88520954929301) (lf 3227913) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 17046683655) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 140202699612375)) (node (node (lf 6375612447) (lf 3260721) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 56631493189671))) (node (node (node (lf 1286289) (lf 8523735087) (lf 1286289) (lf 1286289)) (node (lf 6912548903) (lf 3506533) (lf 6912548903) (lf 6912548903)) (lf 140200551866543) (lf 999917878962176198)) (node (node (lf 46731190542357) (lf 17181671612) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 14362001413) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 12839366271999406669900)) (node (node (lf 7969822186296669536392) (lf 3522835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 14362001425) (lf 12148170915) (lf 12148170915)) (lf 58829979623499) (lf 53332555735073)) (node (node (lf 14966841503) (lf 3440955) (lf 14966841503) (lf 14966841503)) (node (lf 1116998273120665752) (lf 136351925076026) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 123709085573321) (lf 1044962122311188646))) (node (node (node (lf 647199) (lf 1076488969238724782) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 3506545) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171361) (lf 123709622493385)) (node (node (lf 7822122132367603810436) (lf 140754603065534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 139271) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 14832804045)) (node (node (lf 120407194820755) (lf 3277083) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996995749) (lf 92369177608216) (lf 103915996995749) (lf 103915996995749)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 8264866511433774596240) (lf 3227975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399648923) (lf 13422592072) (lf 103916399648923) (lf 103916399648923)) (lf 14430150867) (lf 66527500738633))))))
set_option maxRecDepth 524288 in
private def p2172510 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e445c4daf9906270a6d6c75b11dd36ae4978a649b531c2c4774da78e0a198a6d2c5ff0cd6368e39a86629a3334641424da18e8219a26cfcd1b15ad356e57587e91ab5367621688d69b3735244e74d999b220dc26cbc57b0d99365648a88d6939b24dc4e64d8f9b1e286a6c9c3751b2327146c7c92f152222aa6c6c43900e1362e4568a91154a27141ba4d898c42361e49a8a209b0b24bc52c87b29b07245445e4d818c4235fe52e8a7d143d35f61ba8d7b944235e652889ca9aef28146bacaa5143535ce42b853311da358c5014d71879a22fa6b7c3750f6635b666589c89ad717fc33586630e6a1cac57d88c715c535a642b88af1acf23b46b2ca8f1ac72aa45534d618bb614ca6afc7c31abb34245474d5b804a008c3d98cdf115935664468d5795262a5453c4d558e7e19a26a9c4f50f8535464978a5915d6353e3c487b29a9b282453e8a969a972a9c6a4c9391a8f2a3c4554d45951a26726a1cd371175276e49c89da9a83242c46a4d3f869e34f6011802106e934ee2888d1a9a3334644d34d398a5e282c4d44d3787920dd45654d3590ba23b2505c935141534ce37b88d49a6313f432385b70f8534be5148a95155934b628887de9a57254c694ca8d13fd349e56b8d2589ee14ba691c5f50e3213f43234d2189da1f0a68fc6cf0d4d34762f786209a3717fc33686649a3324cc54b88ac9a2f2a3c4564d15915a337666e89c49a2710dc24c4d119216343e21b88d69a1b144440686790fbe22743324d0b869a0ec412f83750f8e270c684caa914c5341e2d080709a0b13443d94d03921a1a3c45e4d01919617bc44d4cff8b36235267ec5ff0cde198a67dc12b074d33d62e48cf499f30b6441e4cf784d6203c3ef4cf5865a025a679c7a1003533c60bd8183030233c400d82cd05a601c42b5809699e305ec0c0856f0aea01c4164809699df15ec16c801a99db214461a4ceb94c62aa44d04ce987f62362673c8a107fe1b1a672c2c9081d338e230845f012d338630e84ed098212fa638cc7119a7334c61b4cdf94b233765528a9099b704540898c6e99b32e3c0708bc099af29f45344cd5929e020a669c83f186531ce068861e98e331cc6388c3a994b031c4514c9f88c21d244824c7398e6327c16b82d905a22da45968ae9118e3294613857b0af215cc650801b012e01c40c183650de63342655c0d106e931c66558c9f18e620c463888fe9947250c6514cd1881a077c3634ccf83061b1a666c4570819332e4998a5c9993043c1d34cc791223316268861c9987097c1d24cc18c96187c654ccb7144931ce5748b2d193e0b646398ca1184e231c61d8ca91981328e425805c98e7327c16b82d116d22cb45748ca318e630ec4638c270302060c0bd8097191e01c441a86f10b961b12639cc9f19461024639882f114531ce64f8b6915d20b5c5968835191e05f46398096994732a465186cd184e231c61d8cc198e2235a651cca9193e0b641688ca3184e231c61d8cc1106a23d446b4cc1913e235c47c840c99472da45968ae90d96328c3798070997f24bc4e28372997b1e744514cbb9242001a65cc0db0c3d32de49c8a18996b24e4512864699671f9445c4caf84ca31aa644c007047a3222651c6f10d963286307860d0035327e5b48ae91946327c44e889f082232bc6508c3b118e309c218842f0d9632c63788070994332bc6518c9f113e104c5b48b2d08c23282657cca3193e227c208841316d22cb45748ca51876118422f80970ada32c264fcb2d16d232bc61d8cb3193e20da659ccaf1876328c5968ae908c2103c209836306ca006c41d8b6915d215c4658c431085e01c2657cca3165a2ba44638c27107615ec6528411195b0d8c1b2801a994b10c46524ca39952328c0c18365184e102c4638c3b195711645f54ca3965a2ba46478ca31922006c1b18caa9947328c0c381a711b9328e61388c7187632b461c8ae9165a323c0b288931122223c5b38b2b15ce06dc0b9846103b207542058ca3106e22841b1835d0aba213c43688dd00362f0461a86cf0b36126c25784b5076a1fbc38186691152306c547893912b628c453186a90f8a1f0c38c864504c6099427b808317fa25444918921000e02ec06980d1171e1a1c31b4cad95d22cb46578363080a006c6488c27195a231c0ec8ca7187532be5748b2d191e32ae2058cab106d32b66138187118e069c61d890711b132ae0eb8b69165a0cb404b85c5194532a62138bea994f241c4804ca596d22ba44638c27085e15cc0384ca396d22cb4574883b10721e8c3d2801b030605f461388c7193e30ea650c839193f21d44398096993b254464dc05d128b248c4a24c9990a21f1264bc83f186d325648f80db192724740034c918f4615ec41d4c8f8f461e9400d4c8d81c6322e0038c8980ba247454e8942990f0e94642ca8f19072aa44e74c81885e237263fc5790e861b1263ec35d0842103263dc44911d931e6288865e98ef13445fe4c758aea12fa639c095106a1e9441c8c7111fe235c17c83f905b531c64858bea98df098c1328c6d800e020c4908aa112a131ae4a8808298d32a045548a8e98cf12cc257883498cb1824305801a98c709ac3ef4c618fde22a262fc7f911513176122838e98b703e431b4c598fde229a62bc3b5176d31566298c410fce311a629c7f90fde30f2628c029017e068c0c2808500e1) (ReplayFast.packedGroup 6 0x3496012801f0fea3492738cd75152124d651088a9126a2a62737c7871cdb094c3ee4a5f926a297a735c6f111b939a61e788bc9ccf0f3c45d4e618f3a1f6a72fcd750c4939461d788ba9c7b2bdc7288e3c9caf105446b4e3d80b22b0c7308adf1cbe009400f88bb0fca22f4348868f1c7a2b5c72b8ae69c7b1a2471e4e6180b22b0c33e8e61117939467288af69ccb24e45538e369cc72a944d14e6180b22b0c72fc3d515a5397669786469cb72a545144e599952191a724caa9144932de65b88ea9c4f176c50e8e239c521d82707ce0f15dd387e0f1816080b3043c02c4e0f9c8a2baa4f3c95514e6279a706c6ff11b9379621e88d699671e443f7852b89ee1f0a02cccb315ee0eec02c810519662bdc29588aa9ad7109c6adc6e911b514ae56f8891004a00845488a97125e24cc50d862115b635ac573852b111e356a6cfc183019d364e2168d518dda237202cc05919662bdc1e08abb804600841a68d92934f17ac334475d8b56388a02ccacb15a601646888afa8a572b7c5048aef1bf635446cf40599596383400f802119662bdc1dd8adf020a042c5698e19027a078c02c8abb11562a3c5488a97127224bc4998aa71436269c5048de511da23bc29581eb130a247c4a7875c9bcb008c00f8443074611245678421092a124c19883c51bc938366598af715962b7c0828ad31216245c21b8afb15ce0eec4558ab50042007c00e8a8f15222a5c54c8939125e24cc49a8aa7143628244ba813d0a5623bc47584430892215c4298acf15de2bcc1ae840b0f3a0b6463288a29bf7009400f88051ac13546012801f09da14446a88ad695670d74210838a8ebb2aec5598e268a570094010801f0e0a1d743ad870b0c4a2b8c56d86070cc619a433684ed0a553546402852e92b32914496c083125a2562659c10f1965349e01280231176349c6e287e5140a35445774de18bb61da26dbcaa91405350e2fa87070d5534de44f88369967041456f8cb31c92394469b8ae70cea36dc57d88c715c6181c7074d379ca234dc33786791a8534de728889315a634dc4e489cb126624d46f08a211bf62b6a659cadf196639445698e1b0cf22b5c33a8ae7075e009400f88bb0fca387c56583bd158e37147068aee9c3f0ebc45d87e515a6386c33c8ad70cde2b6c33a8ae7004a008400f8e1f0c4a395e50d892f140a358270fc6cf1c11383657585db1c8a38342994e1b875e22f270aca1b1c232a945244d73804a007c2ed87f11ae532ce56f8e51196619d4337867915ce350e56d8ad715a6350c6fdc025004218946f3c6cf11a936b644c86209a87286c510892f126a272c6f388bb1a860f246d64de7940a38526d6c34d159534e64e383f11262277a659ce5115be041401280230042007c5698e1d15960d346f38afb1b5a0e8c69c8adb06ea27144e5892f126a25c44d18a05144204f470f8e110c4a2b5c573875f196614ca69cc0250046007c2ff8e1b0cca22f445c8ad709da0f4c3f28ac71a720a126f3ce1d15960d3401280230042379c56d8375139624d45108d1d0c422b8c2f5873f0cc5379e70e8acb069a378449989c91a6d36b670e8acb069a0094010801f1bce34dc56d89c3138a272c49c892f126a2a9c4b88a21027a38443128dad15cd36de55e8ab50e6a199c45c890111fa33d43e981d11b6d378645c87e50bfe19942768025003e269c504852f15ae37ec6f04e55895a1472729c86711d5394648a8ad29c9f0d341ba4e4d8bb61c143b44e11804a00847084e4b885a23724d5c183082524de49b89aa934b2a544d24e499122223c012802300420ebc1d98acb15a6245470e88bb0cde19e43f28adb15ae2bac6c08d049c8f1c544784e45804a008c6a74e4390ae39063c487c29c7f1e243e34d278fca009400f8dc51026349c5774e3d9bbe2b6a71dc78910ae38e63f387c49c6f1c444774e358e8e38ce43b88fc8a5714ac56b4e318a221f6a717c8eb1c5b358c5234e2b8652025a714c9311495389e42e885f010532de65b8aa69c3325d449a8e189c4b1c543b48e238b5a23aa710c9e1083d387e45c8de18046007c3f288131bc138761e488bc9c37008c0108d1b117222f427685110fca204c1e48aef158e2bac56587891a15386654c88aa9c2f2a944e24d43804600846a14e15804a007c3f28d609c271fd44564e118c4234742f58ae31c1f1cac3314d378046008469b88bc9bf719e46fd4de78046008467e8705117a0f246f38aca9c1b2814705caa514b1382621b88de9c0f320c4d04e059532380e52889749acf318442b8d669c0312b43194dff89c218ca6fdc8b904a634346fd4dfd92622a4a4bcca9d12f137ee577881304be2b1a6fcc8131ae137de3678df5882a23626f9c747012d37c61ae840c9bdf020c0b889511bdb2a844bd4de786ea379c4e14deb8af61b2a6f4c6470b6a23aa6f3c939154e23ba6f2c281158d378e216840c9bc30a145634ddf804a00846ec4ddd952e376e66b87c49bb317b43104dd793920a146eac933134d374e48488d49ba3226c4e18aa91501373e39e85790d99373621388d69b97137c3194dc99216235a6e3c85d11d5371640783d31175370e37f88d49b8319d46dfc919117136f644285329b7719bc45f4db98cde22f26dbc675121a1cd43c186630cce18242dd88b90a76147268ec025004234726dac3c9117536ce2ff86649b63)) (q (ReplayFast.packedGroup 6 0x2645478a91152624e44978931144a286c525864b0c8e187478a80ad022a12740718007123a247c4c281e90ec93d265ae8b610bda1b3c05280a3010a2c1402f8ac11e923d6c00a835f02022d340938159168a3d5c34a4f5b920e22ec44f8b610d9e2c145608b6d1d963d744368b711ea62d6429e86910a8a12fc5a28f5b00353d7644f808700c223fc41e840305b53d2644f8b5d16c2021c58288b71e921a441eb8b591eba09c45b685ed1ea613445b8861d0fbe28642768cb49ebb2d6444f8b6116ba022458280190446146c3ef8b6d1ea62dc27a4cb5d16c22d1434a8f490bda3d5a7adc5ed06c22d347abcf3d1d893d3e5168a5113ad12f63aa88a316aa3d5c5b8890b16ba2d8442287050d9e029c0528b6d1ea62d647a78f5b16f23b2c45b84bc9eb71b3c3828b5d16c23d345b88b6d1ea62d647a7890b108a029c05288a50d2e3b3440b83d1097b125c47d845909793d6600a80170f4d3d5e65e8ecc9eab289c5528a829ea717b427b84d10c8e32a430e4f4f8152028c7a78f51897212cc2aa4f4f8152028c0448b0500c62b0429084e90aa933ce5828ac10f3e33ca7a6c76d10893d1e78e8b449e8305845a2484596ba2d847a38b79108a17b438286cf16aa3d045a283bb1e7722ac79d8a8e9e8317b405480a5014605840ad83d1075e03445a48f151432286c49c892f144a2a4432388ad09da1f944058f409c5338a45494f47811202147a3876f120e1d4a7a3c8bd16c22d7438286cf1e9a3d1c5a24e599cb23c527a6cf3919822d327a5c7e509da02a405184f716b2154c5b684c11a9f08ec6a74f49969a3ce61e48b549dcf395c1b94cc18bda3cfa422c10516ba2d842f687050d9e02940518f39169a33045bc864b108a289406880e112722d145478ee702c533065ae86cf0e0a3ce45a6810516c217b47a48b4501c233027a4c0a5014602145828127017a058c7a3c3d516a93ce605280a3010a2c1479c8f4716f204941e781629e8f04145b085ed015202940518085160a192c512893914322a3c30e84c1024a058c1d783cb115a2d243f2880b0ab62d6279cc10516c20344422c5ed19811d56044808500c6017c35987550e06242442288d69e6b392454748458d66018c02f87030eda0214044875512123cd45b288a1113a2d745b087050d9e3ce44228b449a03125c5aa484581120b0c7a28a25127228644228ec3169921162f6808700c210b45a882db10762dd4513892f1506289449c8a1916da1e2c680835b108e21127a2c5ed1e393d0e1a683729e8315645ac4f3996ba02940518085160a3ce47a08f429e732d8405280a3010a2c147a185ed014a028c0688f15070a28640b08939020a3ce27a1c15b0192049a7a0c05f1582030c0804f3f81c23c5479eca191e77043c49c8f39944a192a792cf2506e53cd600c80150d66018c02f87030e6a184225ec8d50112021c0308f3509793cde044808700c223fc47e88d711aa12f41fc8f3585b6089c11482c3106912f60448063107220dc35a84bd0af93cce45e846f010e0214798c42d08c53cbe20a83709e5b17b430e4f2b8bb63ca638387609e4f213c3e14daf9b5e0e9a792ce4913853c8e42988ea9e43183c0c24f1f89da155278ec10f0c953c6e42788fc9d131ffc7448d049e33105446e4f17879a22ea78ac5ed0c3d3c4e0e4876898d3226c63488ac9e23018c02f862f0e053c3e2bf86cc9e1b029c05187e510020acc5a44f0b8f4e228a784c8610f853c1e0878b449ac313446b04f0586aa0e9a781c7e9114d3c0622184491dff12542138b509dfb1f944534efb90c21f12773c3af11553b9642787c4908b2114773861f09963b9277cc7b10c393bde36788dc9deb3bac1c84ef384be1f1a778c6dd1ddf17c42f98c8a9ddb22b464283a69dd710dc5aa4ee986be0d8400d4ee78c4a187442285f11dcb2c0455e809901aa037c6454ee3919a0d5444d4ee1882a0e2a76fc90711a93b7637688d4997719e43378b5909a22d72490caa11241248e49184cb19753b6e64e80829db3043c326482b869a0e9a2b1c82b0b12158a76bca631dab24e454788a69da70d545a84ed181ba0dca6ecc0e11bb13b3e5808abd0132041c0858c6e9d9b2db4765c83f16e93b2640887da9d8f250c02e4ec58cf21a445b08b451d8717b4760c0e10c3d3afe1e088aa9927247c6494ebd89ee191a75dc8a701c23ae654c8d870c3d373e07083728ac315545ac455f8c0e373a161c8a309763aa435c88d4857b0af416186ab0d4e05a40b685610abe322a507ca9d141d3ade257859909d13ad630086c69b87235c6e18d8c9d670dd41bb83af082a1262758c0c70241363621d8d8c9d5f09bc3ef4ead84de1f72755ceab0df623520fcc1f90dfa1dfa755c8d511ae1bf46c64ea999fe15f2753c8fd1202117467a44e38b42138a752cc330cea3072751c5a109d13a8674f8ba10ffa2ffa74fc8090ff62eaa74ec0a501522d845b486750f053a6e56c880315d93a6646a88d7087232c274bc3bd008604f274ac6070d9a1b1433480c50de60612658c6f319613a4e1e881fb02c13a4621b838c9d1f143c3ed4e639cc627126d9c6711b653a3646488ea9d17231c4774e8999be229a743c32b05613a161228e8384d20aba740caad1cff37f44534e7d94fa282273dc2530fc539e649a8dde9cef1c1c3b24e7589da1f8a739c4491c6d) (ReplayFast.packedGroup 6 0x2c140a180bd0241247e48f892e94ef2a9c5548a769ebb220c41a4eb3888610542474cfb814a028c1d783b507762d345a2867119ab03e40b1493990ae1fbc499ce8111d524c65ba8cbd16e124be1618089010a1bb437b8750923f1cd45b482c30e0a1b3c05380a512662de47bb8b59123e33545a283bb16aa242c24c8497082a10dc2218b4d11560d345478a91152624e44978931139e2714525876519f60dca66ac2c30cda02a405280a302c2058c32e8a638c62154a48fc2c30d9e1c1439a8b6912662de47bb8b59075e247c5314c9d96ea314e42887910f85298e39a8b690d9e0b0c4998b790e0a02a4051866d0ab213b42888b6d16e2314c62f8789151e2a4c49c893114c6292c3e18943910a1d8248fc3af0e6a2da436782c312662de438287e511522a4c4988a4b19c22d6433686cf0e0a1cd45b482c312662de41d787e511522a4c4988a4b19c22d64548892f138a2a3c49c8a630bfe3d745a28b550ec21d9448585d30bb2079c0f2891f09da14e4288863701a22dc43f28b01157a029c052809916da205c3c483c50f8e2d34132834d1d66020c11e8c9c923f17fc5808abd013202145828d1b1d62228c5b68787107e2dd44258885197a01745b889430f8a247c1328cd49ebb1b3c382873516d20b0c031873f12662de41d787e511522a4c4988a4b19c22d642ff80a9014602245828ac11eba346c2a9811b09ba006c5b6857d107e2dd43d28f739146089c41d4f5d8a22205c6a4c3d116a933e63d28cf8926717fc0448b0500be2b04483866f117a22e44998b4907ae204c1e6880f1a92199472a851d0c6e005c07e4d49810a2c140318ac10242005c05e84e50c6d24ce3378f7316da2dc413c8907117222f440c89331a922d3411d8f5d11fe2d54483846f11ad3d765a683af120e029c05288fb16aa125420a834d06e13cde0b286aa9a93241c6a44f339e66235a499c7e5120e24cc7ae4f27888623fa499c9c9126629744e1893914c61e2448380a9014608ec3d9883f09822dd42a98f3709da3c9a7b9c9070cde22e43f288bd075e1cd45b485ff00be2b047b98b5916da176c5aa8e1d07aa2d345a2823b069a010c7c089c5125e28142998531098213b431b8665017a03f27bfc0d11efd3e0672b83709eff130431b43819eb2228a161c06300be0e0416187350e7e1c0a77fc0a7014a23c4475844311923bfa7bcc82f0825299e33e8e688587018c02f82c30e061adc35a83810c0e2da43678a669ed3213c4754f23918a3c8a533cb7d16ba1c1453388911ef22de47b48b5919c229244978a1b0c3a3dee2688b6c9ed32df44648b51118a2dd4448888f16ba3dcc5b888571ee62dc433c80a901463dfc2a9855909823da47bd861c9eff2c1456084ed0cba142465688a3191e033c5b680d10fce187c3e18f7b9a1228627bccf7716b23dec62c8f791efb14445b84f7b9eee2d6453388c916a223145ba8891111e18f45808099151e2a445498939125e24c45318aa71436292c30e87610982174c7bd8b7110ae1fbc47887c50f860c4c228849d09fe34ae69580829ef72c14560879d0a2212fc7baccad1145299e05380a5010e2c145338b711eea2de47bb8b590a223de45478939154e23ac4778b55109e214c221844916ea2d443ce842719f21f8c3ed848f052a09c27bcc0a90146229c45587e50776156433d8b449eef20146708e29114d3dd65338b71014e02947b98b5919c2291c49c8aa711de2d542218449122a3bfa7b9c0a901463dbe288880d0cf21562533c85711d62a9c55689391262291c5478a6719c22d647b78c5916f23da47b8c679117d3dbe42b88eb154e24e45238ce116b20ebc42b88eb155a24c45338aa712722a3c6308b791ed219e445c8f6d922a2d527b5c0e106e93da63f2881316da2d247b3c7891ecb097c3e24ce18bb61d82161cb7d07022d7438286cf0eda1dbc3958b650bde231c6708b79117a22e41618d49169a3d945a483d316a93d965b88b6d0f121f9442b834d1b57097c44d87c51b562a0a65bccb70c3d3d8e1d28f61955a3d7e54a89d29da72ab43d5ca9514cd0b0e0448b0515822db441f8b750f3a1eac1a588a30586319441d82d91da51eae2f788bd11721f944068b59101e2d245b688d7082a0ebc3d58f491ebb35245a64f4984760dc46b68d048f5722f41d787ab11ae10546a48b4d06e2270c49c8f489a9338745aa4ce196fa33845a683b5069a0e043958b6516ba1b3c6a44f5b876a22aa7abc0e11b1f363c30f4f4d81c23ae44564d498bde1c146a48f49918e28c45408aa70d4e226c475855d0f0e209c427883516e9351e3ce883499c30e043958b650ede2df446388450e0a029c0528d4712722a9c4778b55088610dc24a4845814e02941d78d1316a90e06044808507023d343a9475583261d9225ec40d084e2d521c0c08501123d343a686b516ba2d845b488450eaa1c143678b05158212f444f8f4916f21a5c7ad8f5706c2006c0938ce11156029c05280a3075e05645aa8381121612627abcb4d02522de444f87050d9e2c1456083b5115633846568f5699c317b45478a91127224bc5128a1b19c2191a7abcb79169a0ed42f687050d9e021c0308b5105b622ac5478f5712722a047ae883b16e93d763cc8ee29eb73d34422869702522d745bc8b6116d21c14367820506be2d341da88ab1eaf2d342f68b01157a))) (q (q (ReplayFast.packedGroup 6 0x3dd2531c2c3024a181c49788a7151e2aa44e78663020a247c5aa49d395822c141a58899069a0d5430f8b4d16a2034421688a3072212e410f801a923f242c48088450886247a497c8051efa2d62092c2c30152029402f8063024a24bc7e58702925f2db40928b650152029405186cf0dee2da44e98b790ff224bc5b085f50e0e3ddc4538fb716b22a3c5a28aa9144a191c32584ed020a298a497c2c3024a2db44e98b790ff2029c0518ac1160a018c2ff8cfb0cbe198c7f78b711f42145c2728637115a034405e8a9119e6006c55288a3138a0d2c111835f043a24bc5a682a91f273e4c1ba4fef858604943678b6516da1bdc5b489d316f23fbc5be85ff0cbe13b467d87f90f12318454b8a7d14d21f0c4278f9911f93fc664788a29fdf1fe43858fef16e2215c4994fef8e163ddc5ac87b51f422d842fa870b1eee231c58080991266229c42f885d15222a4c5478aa5152a2aa45198a4b155a28943b288ef037a020c4a98a8d13fe191c35384a30a013fb611d83749267231c4994feb89ee3fa632387c31fcf335c5154f879aca23aa788c36711453c067cb866293a704941618f6d13a62df44808f111179274e37b8b691eda04941618b650e16231c5aa8d13169a22f41d7834d1e0223bc5568a9513a60e9c7c3810519fa2d82780c0a7014a3c027f2c7e71c863b4c4774fe39da623aa7f0c10502b62d127efc84f10693f766b288a89efb02a405187e50fde3df42ac4fdb8e163dda7ecc4ed0c8d3f5e2ae88349fab2abc4468fd394fa29ea7e8c4f71f9f176c2944fcd995a0b6a7e5c7831f93245c5aa4fc7900a3f164538e710c393f0e27b877799c23e0c32345278bfe197a092cb6505861b3c09287570eee149c5b08e9d0cd619cc33b8b7916ba2d645a285ef07763f0c5b64d79944235e41b94f31886e3cc27e1c7ff09a224d430e4fc190ae13dc7dfce5d11d53ef67a783a68a4f149c5bc81250d021a3c5a28b5d16ca17d43bb86cf1f7a2df438d8f3f169a344c5aa4fbd824a149c5bc868f168a1a045ae877705861b3c480844316aa344c5a68faf87663eba689c0a7014a0f246894fbb802a00643084faf821e03841a68f15074e34066418a188a4f04943bb82c30d9e149c6808b5d16ca1c6c5be85f5108a22ac5488a8f154a2aa450d89cf0c3a24042218faf074e0d341aa8b4d1b3a2d427d7c10f168a1a347bd8b589f130e8c3e44f47874e336c1d24d5f92a6020a680c6f7024925ee27b864c92a313dc76c48899abe229a293c12516ca17d458080990d9e22245be88c70a4e22ac5488a93151e2a9454a8aa9143628cc5418aad144a1a9c35588eb11de191c32583170b6a071c25180b501062544550897b1422340437b8b5c9a033c5430e818d0b0e05bc2b283e9104e226a293c88916fa04943bb8b650d9e1bdc5ae83bb168a1a345ac83af118e17d405380a50a4e2a545568d0111dd149e50e8a29152618743238527114d222609288890eee21161da8845169922260928b650bea1ddc16180a501461b3c4558a91151e2a945548a1b144a192c08286f716ba3c54068888902b22404788c8d708de2d52444ca8f155228947a3412596ca0294051805f00c61b3c5b487031e22049444481590ce21a1c34483af16c22d645bc8707100a3ebc670488996d204943678b4511122de4342866f16b22d8438385f51f113ee65258a9514523c72444c88916fa2d143138b690586029c05286cf1f723afc5a68b5512160eec21b88af0932201c1e28b489f732a5c5498a8f1f6e29f454a8aa916c2282452589cf0cda2d643348cfb100a176c2768f990ed614c4480812d08862d5448fc459123d3ede5478aa9144a3ed62fa87071e3922263168b690d9e22243368b590e163ece3678f769f47292c670488996d21c2c4528b4516c21a642fa8fa3152a292c55688889f4702a40518a291526191c2768efd0aa922264638e370e1623ac18b85f5160202643b2876103ca1d740418951154228444448a91151e2a945548a33144a1a9c32385850946293e791856491131d8447583bb111222ba092c1051f462df409288c70e162c0404c86cf025219c45b085f50c96289c5128a2d154a2aa45288a33148e2ac435587650ec238dc475818b03721d7418b84bd81062554539898b03d104967d18b7d118e1c2c0428b05024a2df431386cf0cda19bc5ac8b79097a234c5aa80a7014a20146708a4b149e2a545288a93156222bc47783af0886123a25ecb79010a2c1425e8fad9d62228a716ce2d0ec912f65be8105010a2c140908cfb018a3eb425e8b5108920d544778fb19ec20e9a25ec89f09793eb6043808508d637342364fa385861b3c7d18b511f5a19b43378b5916f233ec402810516aa242c480835508863bb27d7ce29115d3eb65b087070bea04140428b05024a1a1c3258e2316b13eae05380a51a03110c6804fa385863e8c7d4cf9912013e9e54c876b1f4b29445274fa388b22d527d0c5ff18f13e7e00b81831e1d3e762a98b589f373e546564f9992162d527cbc105074d3e56450857b0d9a10246484f9384762d227c8c89f10693e3e2fa8f1c9f1b17ac4514f8b9122192a7c4cf1d1c47176c7118a289f0f0ebc1ea8f07074d3e161fe883a94c7298c0ad4f839c92291a48fcf0516a10b0e48f82c30112021437686f70e993e0642b88ea9de71e24779492f810a) (ReplayFast.packedGroup 6 0x2da416180871582022403186cf14422d3452f8b7d11061c4442b8fe91452384479184e918ce2dd252fc9071e662402510cb6d0fce1e245ae85ed014a028c042805f1582018c5108b7d120e24046798a5f1c221f0c5328a69154a29f450d8a2b0c3e193406880e11fc1297e2748eb7002e12cc30686cd114610140c24a218fce1e242f680a901461c4442b8f5316b23fa42768e110ab21304409861d1692288452f8f4a9aef3f9c3234d1382c2058c05e8126943b247c09286ed16ba17b43748b690ac22dc416186cf143a241c480844316aa344c5a68faf168a1a445ac85db09ee2db464ec7e709a214a4553cd770c3928767b6856116e22df442b81250dd22da448f87110d9e1bb45ae8b551a263bfc5a68aad154e2a545548a1d148e3b1464e8b58945317b405280a3155a2a9c54a8aa9143a28a4523861f0c961d9479c80d1025604140ac8b449dd304ac78a4ecd920e23f2708c0a9014613b427b8f9c9a03336c3264cf3909e215c47e8b7c8ac33b341618cf31d9a04943ce8e1115822c1465086b91d2a2d4437680630c1a13a46db8b69123e2d742f68d010d9e2df438888c91ce602a40518aad154e2a545548a29148e191c67084ed0ac13a5616c883a9c2304943768db716d23404766879d123e0b0c36788a31d2a2db45ae85ed0f3a18f45608b050112018c2748ee9169a3bac5ac851b09a21f6c30e886d1436384464e4eeb8bda02a4051855b0aaa1a4476284ed168a28640878aa9144a1932774cac1160a3ba274ac57b0d9a3e547a64db78dd204926cfca951439342e2bd88349a0320345ac8b6d1d9a247c09282c30d9e1ba43768b6916ba17b4268861d14362a945248c9d19e7241c65dc86d11f932765be871119c12976322853094b72a5452d491f824a0b0c0428b0516c2181c48f8b791a1619f46db86691f5a2d84161891f16f204946db8d0b19e60b0c0928b610c0e247c5bc8db70cd232745b8889f0f0e0414685867916b219f45a286ed16ba2b0458286cf191e02f45b68cbb0fd63a5452e8d05045a3bd45a6834d01c20ecc1d38d010c49297652b8a5d155229f44e78a1f0c4a18740708899169a0e9c1d78eeb071933ce30386690cfa0214582808900c6367a64ec08900c633cc3ce8c9c9b6f2d8448f8b791a1619e458280891b6e12e428e879d1d9936de0928b610c0e0b0c5608b05114636dc3668f4d081232b46488ecc9b6f04945b08607123e2de44518d0b0dd22da4043806115822c140448063096a15fc6568b511ef619e45ac85db160a022425a851d00c615fc276884f10da2df44648b6d18f632ec3fd8aa71b6e14a24b9ca9512e5342e161812516c2247c5bc86070cbe13b433186ed16ba342c5aa4f0f9e1e2aba685c085160a022403189151a2622f445c8b4d07aa0f4c3f28b4502423ac45a480e1193a228c3c3879d16da2dc411d8d0a9fe7243c45e4fef90661b327e6c8990c3d281e54a8a069f4319b47d04f9788863e5a7d5c79110c23d927d4c0f30719247e48f8b6093b327ac4ec4f7b914620d441b857b044e3f32787ccd70f85367e0908c9d802e0314787491f824a1bb448f8ecc925f2314476491f9ef624bc0928c9d1f562a3c55489cf152e29f4534889f114a181c1618087010a2b04582879d191e315448f846d08d6060c21386cd1066104248fc7a5160a021c3ce827716e21e8c5608c8f113e1e1c45281250c0e0b0c05380a3010a022448f866909da14743e387c30cf614f412f884f169223f415882ad12160f6c1c38d9f08c5247e5608b05191e227c09282c3010e021408280c5123e1b34231882d106623f446984109ef7049464e8fab15262a545568e950c0e0b0c7d48f7b16f93ea644f8ac1160a3ea447688c9118a2d445ba8c8f03061b347e5c83308253eae45387f916d93ea642b885316e21e745ba4e95913e0494043806115822c142218e9516fa11245a88b55084e103420581830452323c16e4e9588863dea64ec1250c0e327445182c3024a181c3348105125e029c0528085160a0d2c758867b029e2d6440288a7151e2aa44e78e9506ba2d341da83a708862d54213848e9ef70b0c7d44e958c0e19a408280c7160a0214758814f1ef63a542bd8ecc9ef70d2c5608b05195a006c5a8835f169a0ed41d384491f563e645be4c9d824a1ba45b48b5d09da32742888b59100a176c4538a9714fa28247bd85289e9b021402f8d698196061264ec4ed024a2d7449786070586021402f86cf16e21fbc62c8a9714fa29a44518d69002e12d436681851f2a32726b4cb710fde13b44528b050112147433d853d168a0eec7e588951e9a35a27e5c0a701461f1c3e1825304be213c42b8b4916fa0ac415688fd12160dec1ed4d699ad22d327bac4d10c4935a65608b051dd2228a531c3d1091d274e1d783bb1e8124be0928607058624bc3314931874e224c476492f94c62df416181250c0e24bc4538a93152a2a3c55489cf155a2a445528a1b014e0294043808515822c1432f8931075e0ee41dd83b516aa2d245a28b4d086e046c247846d15660d7412288a30972006a498c105024a181c4e983a711260d2c4768d6910a624c24e9c105024a1bb45ae8607014e0294367844308922d445aa8427091e3f2c08d8f7513a60ea27e5c085160a3ede0908eb11efb03142064f7595822c1408d83d11692097c5b8851719e6)) (q (ReplayFast.packedGroup 6 0x121419f8c090cb230444088511164204147438c151fe22e241dd88a9151e2aa44e78f7d02420754206889f06961f7c12983a89fe32c845ae8add0cf6012c08e85590aae025c2ce85bd09d2182432f4cef9812196460888110a222c845ae8add1216305c6718cef1ee230545ae8427122e409c44f88a10fbe1f6c334826d109e40b2677cadd16ba2c8460486591822338c2138cef091d3a1e4088f7099c72044288867b00960acc1588559043209b463286650cbe04742de809693cf098c3ca87c4937b23fc48089bd0e8e012c671833f1d0d114e42c885b0106279c22946598cb237324dec8ff1202172c3a4873519c60cfc2488497084a07fa460c8130cf2230232cc9bd0cb2302448a8c151fe2242c8198c16a06b2184475503397120eec4548a9714fa29a46078b5d15ba215c7fe8253206a0d0424289172066303281acc0f16ba2b74155883f1826109c48b9027091e0d741b1901f049e40a6168840e9be7327c6f989049fe330545c483bb11522a5c53e8a69181e2d7456e890b182e215c7fe8e4304a613b47f886730a9e30342139029068240ce46e8cb1181624ce3858932a05b2c845ae8705205a24cc04b8741181540c64508c65205f0b64205502d8e0a1cf44998c0aa0530aa42479027203e0d741b1840f05ee093a7f8cc0f16422b742138ff1081620fc60982d918ca1992813c40d203e123a7f8c8a1195a142433249bd981e1964604867b009605840f789bd1fe1404e1ae840a937b2b7433d804b02be05840d484872026305424681ef16b62b6c5ae890b182e26f462f83b517760d7463e80eb0816061c55982f7196223724dec8570f12148c13c8a91152e2a9453e88491096296453d8a691ffa390c129826509da0aa411687b30982127426a855313ee173c546888d137a0ce2655c0bf081924c61da88a9069a2a445478aa5155227144e783a904a60ac4157848d045a32ac0b14659964224c432c9021884e124c7be81cf02413fc6025867b16422d7456e84270922124c19f834103ea025c038850d0bba154c26d8ea311b53ede21084929263303c8109027181219644984cef839e121c7db4931982a305c5c483bb11522a3c55489cf15262a545568a9714fa29a45488aa515061e2408288571ffa24c41ce8917181a109c5908b5d15ba3df40908cef03aa07740e7889b11d6123c2f5870b0682302c65886c69efb0d947be4cef918e302c3038b2102421d040ea840f16422d7456e88c5118e304c60582d1196233bc3624659a04e305c6049021182a046c33d811d181e2c8456e90290cb23fc44508cad2057142432f4ff1884e046c025867b023a303c2068ff10c0e061c80281f502c53fc608d8ff08cb3215c08d87050cb223ac5568ff1152a0d745498bbb076a317a814cb2116ba2b7446288c71826302c6478607114632b4284865f0e7a025c16b8c90a04f30245908b5d121623fc480874719c60c842138490a04b1cfc48250238c0e228a810cc09102619e448a88c0a03f07340d081fea03b012c0fd868d02c1406e41f8c12a01b40343e15019922e303280bc8950f8940564098f70a027204c45f50118aee12fa807c5f51815403644a864ca0172a3c5548a2515262a545568f8b11d540263ce8836a00f0c8c41b4381819a0e02802c1b111b9400e36386c91142183c6778412a0030ce4041894f13713ffe54e89fa9ffb1e2442b87c49fe32c8456e883f1fe2304a7fdc35508920fc2233c1db03be33f2232c467012211927fcc7f509ee229c79a864e9b33224c6cc4ff799ba0dc27fac7010dfe01c27f0c6fb0dfa01c214dc29d0536156a7d7c70f0ed216a43234fad80da01bc2204f9d8fd222a46ae87c69ef70e3c1c581af01fd3d56541889a9e9b14943b04e2b807a38aa7a5c45f11fd3ce6014802d0c6d3cce5e88bcf17aa3bfe2f78cc49deb08ec775c4d114513b8e17e84409dab17fc33786349d97167c46a4ce3812e338c762c749120135fe0ed86689a031e243c58c4499e73b8c7aa8f1c929f2a744a74a1d895e15fa50dc89b1eaa191a4ffc029005a18e2422c56116f22db442287f90ac22de409286e9123e1bb45ae85ed0c7a02a405186cf114e3f144ff8a8f098213445a2869715522d642a98a2509da3b624ffcb71123e04943768b5d0bda15843748b6916f21b3c4538fc515222a4c54784d109962a9454a8aa91436292c512861f13fe1c4450e8b7c93ff04a458080990c8e192c3b087650b5206ec0c9850113fe2a344c481e8943b0494043806115822c14765879d10da20d435c8f7a908b247c09286ed16ba17b42b08b7916da2c0404c8abd0d9e1fa43c488451e063f1454b8a8f099629f45548a1c908b15845bc8b6d0fd22114510ced5144921162768b55024a1bb42b0891f0c7a1ba43678b7916d22884349869716da1fa43da8b5d0bda02a405280a3108a2df43888f031f8a192c54884c1020a2a942aa8a1b0c3e03440ac83d1102d21165b68b790fd21ed405480a7014a028c4858845115a2a445478aa51552286c4e7861f0c3a03442608555102e0f4424c849702b210dc221810510562d3252fc34f06e121164858844945318746bf87b294432db45ae87890fd217b45808099157a3c0c7e28a97151e13042658a7d1552384450eca69144a34c468087c68ac315845b88b6d0fce1e2450e891f024a1bb45ae85ed0dd2) (ReplayFast.packedGroup 6 0x304c5568cb10af223c416887111076302464781830abd413e1d98cc8a08b12b43ef50319bfa22aa816c04b02c512268168489208a37148185047951e358c7915045891230443f38c0e938f2a544e35031a01a3052816c915182a1224806c7f9181d29be5528a6ea00707642064ff185a2102a4a7c94f010533c627b900c94f71cd44804a098b9e1da2244c4891b991f063e083a4939f078c3b544d98a6214cc24e84d8938b0c5c18a83a4933b11444a9c71711dd122681f848917ee29ec2408ff112a6302448b8c15209e30324a9cff1207e12245fb8a7b07a22e241e28bbb0902245c60a8ebf151e2aa44e78a93152a292c54b8a7d14122a4455289c5181a254c8168c0e92a7176c1a683af16422d6c58f8add109e217c42b885d10a6304460990310f3a33c40f2808312a62a344ce90030fba1f6c12984ed075204b4298500398220d341d78279163e0a543f18c0f09da14c4096813107520dd411a826694f7245c53d4cad83360dca53dc90b182e40fc60a848917ee29ec6048c0d0e22109c8234a7b9216305c822903f182a12245fb8427122e30342ed88a7152e2a4c53e8a9514f6292c8288b2116ba2b74427885710a63044609879d0fb61f7428c85171262401c04b8cad2005411681f8c1509122fdc4858c17084e245c60685db114e2a5c5498a7d152a29ec525904520a32234198848f03c63bdc3b55045a07e30542448bf7084e4114604904f8e22411e77b8f76a08b215c608885318261e74427903f182a12245fb88a715262a5452585db16422d7456e903119e2078c823848ea00741142064cf196422d7456e87690ed61c1438586cf18161b148018cf1106d41362e0883492970174521894aa0971c6c824c5f50c8d411e19f82910fc6146428b8097195a20dc20682d9208b05f400d5043869a043c1d983a91e9e193a820c4b5106940fe48a8dcc891312246e64f9b8f12303a490c921000d12262448c0e99df1b3c3624a598e0a19a232cc8571821122632c83af07a630541e28bbb11522a3c5548a25139e0d341e88b8909123e6c08783a9074e29644858cef182d251619c805d128a26ea52cc253021e213c4858c1711d2193c27687c114b140ee69b840a93ef2a344fb4f9b9812122432c83d3182a12044858c171f36245c606902d9266302c3038b2116ba2b7441f8c1320760b5c168902d19621b1467886c6a077102c6488cac9f37213c42b88531822304c541c5111cc129a618483070749122632c83af07a630541e28bbb11522a3c55489cf152e29f45348a91154a2a0c1a683d11712204460887890912043c1d3890b182e390c42b900b11ce18fc44d44899022304432c829d075e0f4c60a88a9152e29f4534848109120f445908add1812245c606890b182e390c42b84ed1266302c303883f182640ec81686691efa04840ea8f9b081940f616b840aa0772d7456e883f11ba304c65882d7060140e620a80d106e527d655089f4a067204c80ec6911185196632c8dcc9ffb204c45d4e87817e068c0804ce38436093a655c04b02b132860f1848e92eb3bdc3b246598cb2303a498c2230442102a32cc659206624544988b89021e242c60b891719c6215c4298c1118261e7481c49318cb224c44ba9033122a30544538a93152a2ab454b8a7d14d212142468341067e2c845ae8add009640740ac8c0d1216305c3888f2318263a1c1298ffd18221e741358cab0a161f6c427886f1266025c6058cb1194206046f54cab995a32ac00d5039981a1c4460a88a7151e2aa45128ce30c9e213c27687da9d0f30544538a93152a2ab44858c170e223c8c6098a8f155228947438c110f3a1f743ef884f09da23ac81bc8910c8d3dc6025869102c13a1e5498a95155a2a5c53e8a691216305c3888e8710ae3ff41d188f094b31f846084975884e25d24fdc10f171125d660790331262196424781e3122a30544538a9914a225d47b882b3056208b44858c1704a6229c54c8a5112ea2a3c5548a25139e2a4c54a8aad152e29f45348a91154a29640f1852304f22d6c56d8b1f1ffa304413690371712043c1dd813b0752012444b889912761ecc325864d153a1c8c24e89fb0a0140de5908b5d203a07bc60680970e22143c7918c130f3a21bc3ed50338cb2204c60a88a7152e29f4534881118222d6c56d8b1f1216305c7218ffd09fa13ec66d8e869ee301040258b89021e0eec09d4931a066121459086590c7a3df409381d518fa2eec091804b1ee204148138c15121624c460b868d1d0e304460b8b2115ba338c427840d113e32b428587daa0672c8432c863d084e123c7be81cf024d409e34888bea0430bdc2054f719ee23fc64858c169ee3204c4088c11020a1964743c85719df245c671cc15181a1c444ded00b114d196656e8b211812196460885111022409c5ae8cef118226f460a8c1719c61994334867b0ce61c144538a93152a2ab4743833f206d3a1e2488497084a074c0ff4ce3981233bc5ae8b210cb23044408851115ba338c19f8ff1204137ce42788532065338e2888811204e124424b8ce30842109421181cf024207fc00a8673049e197c155873304da025a677cadd1642302432c8c110a2220448138b5d19de0cfc7438f71182a19a438288a715262a545568df3182e40de8168f23109e40ce7308c129be723d46f95027913a318c6324e8799de)))) (q (q (q (ReplayFast.packedGroup 6 0x41660488752a0af00ac014838e8e9f1e941af88a28e971d3c049874aa0ab023c0458752a0a7180c3d188a29eab2244449864b1e9e0ea2721c1dd024d344e3cf87da99db33b461b4ce38ffa201c6204b4186be228c10f838a80a3028c0284b3d8012002c1b34b39821e2e3259ac019044e15f441e4b318c6e06c43194b2d86c218144514b2981f20572586c01506c22c32592c06d03092c86015802907252c7601f803d0fc52c6651887c70c87190c1d44b15900e22a2588c7e717592c360798b09871e0e3417f824a960b18042bd85730d6a13943194b038d0a2ae640688be956b08ec1b84aa98af612fa552c9171d552a8e3f38e4280372b8400d4a9d95ba2a7254acad515292a365748a8c95172be45454a8995fa2a22543caf5150d2a1656c8a8495032b345404a7d958a29f2539caf114e529565768a5494a72b245294a5195a22942521cae51485025e560809694772b0451d4a37957e28da01cc027007100be55b802e93d300744f44aa18056338a54fc31b1a2501460138050809b009c026404f804e013a023c09b008d011604d80448093026c02440478062011a022c031008901260188048812f2ae404b40138026025a008c011012d003e007809680372c9400d4a9d9642006a54acb1900352a36596801a95172cf400d4a899682006a543cb3900352a1658e801a95032c4400d4a7d9612006a539cb3500352956598801a94a72c3400d4a51962a006a521cb29003528ee582801a946f2c0c00d408d811a006a045c08b003500fe01f801a807b00f400d40398072006a017c02f003527a655a801a811f023c00d403b8076006a02ec9e900b9001e4f480068107290c0414929948624a24a0ca43128125265398948925729cc495492794e6249a50aca73142926fe53989be924b2a344924997951a265a4b5ca8d12d525965468964927f2a3449f48d1954223423cdcaa10f3528ce5508a3a94232a8450849af954226ba4b1caa112c526b654e89ac936b2a544da4a31954a3d52255caa50955257e552895e833f2a940cf4a2d954a28ca4eecaa513b9264e554899293072aa44c1431995520c624adcaa912b52536554894c93d72aa4518495d93d6257205dc9eb017525de4f58976931b29444c6495594a225524f8ca51146d27be5288a2c842f29f410b48d1953e23424f6caa311a1226e545889a936f2a2444d49b5950a226a4c9ca8111352646543889a8f37294c3cd498f94aa1e6a255c9ef095526364f884aa930727b42554319936a0c624c0c9b70631085e4c8821692bf263c10b495d9326085a4adc98d042d067e4c0819e92af260c0cf40bb92be02ea4aac95d017525364ad80ba8107255c041494992aa020a02ec94d00b9251e4a3805c9257252402e40079256001a494c929000d249e4938006924b249400342bd919a0af2693c3d31a4d114e42b84529e93200c7a44cdb8066336a637c03518dd40de4558c388703032c1c04f9f8c1e3e7a753c03f1d4d2476011891c9f3b1e247ce4e73919239ca659c851196540ce1eb90329ee30f5c7b84de386ba378a757c7a11d5d07e648b81f895770ed455d41178066045a0f6c09d03d907a604e81e883d702740f540e78042039a80fc8c918f50ce604f8338847f008c11f424180460902133c03504cd13fe01b84fe8a0b00dc2824503806e140a280c0370a01135e01284d689ab009426a4cf78f4233da023c01f008d011600f80448093007c02440e580420392671c2f719c540661e48ab29a27029c6894e55807e3952271c02d09c53a8e0168ea29d6300ec75845e78152179a290c03f0a41146e01f851a8a3f00fc28f451d807e1472273c02d09cd014601c80508bd302a42f445e5815217922f1c0a90bc503f601480fc81ff00a407f4101805204021a1c0a706850d1e05383468693029c1a441fd814a07f2026c0390099080e0528202809f00e402741ff814a07fa67ac03f19e9048601d8120824700ec0914275807a09d2138c03d04e1049e01d8126820700a40814345814e0d12128c02b04a10806052820084e700f41394277807a09da274c02d09d1139601684e489d700b4275424f8056093a125c02b04950936015824c9d6f029480f4e8780523a1a50ec599143937ce0168eb6923b1e243c98795000e090448e8a9d1329344e17a8344991f1c1c2fa8ce11e3a2fdc3488b889527012c0b04a258a321f8a349c24900e112262bc8834852f37346079019122a30543fc8489191e116460b8b2116ba115422b80970886414c4538a93151e2a545548aad144a1a4c68982971be5344e4538a93152a2ab4499892f1816304c677c5790f3a21bc41a42978912110c5908b5d08aa115c04b8459182e323c48a869308fa11dc4278853052e304c632c79d0fc51a4e276851918121c4481b8e36852f122422c8c1710a6304c3ce8c1517ee1d5c5908b5d08aa115c04b8443052e09ac6328c090d261c4471b8d1311223c745c44c6590a6304c427844316422b746328cef11de1c2c605855f0af2101c41e4cef90a6304c46388e318163ddc39e857919dd414e60a87f90a1e20446f98e8111e224bc3888c1318121e744378e30991f323c6075051955a2a545498f02a0031c5c8004c8f922e3034608848908b2305c42b8915182a1fa42398b2116ba115422b809708862b7445389331526302c41f8a9511ba) (ReplayFast.packedGroup 6 0x30cc5e18c430da20d3c4778aad15562ac46cf8e5b136a28b47d2861d1e2a191c25386a70ec2161c29280db21e943762f690dd17962f045658b0f169623bc3688aad15562ac46cf8e5b145a3e9430e8f150c8e192c353876509a2134c2658193015a43da86ec8a521ba23bc61d90b9176543761a785ed155a2aac6cf8e5b136a28b468e864720de1b4435385af21b941be5d4823b21cd39468378901212639445eb8bd117c22b3c5898b4f17b22ed45ea8bd30da242542f790fd1aea28b4799861d1e2a1aac35385230996038c06d90ff13de39245588a4711de23ac3b281bd0b620c5c857d0af02dd43fe323864b21e20704518816f06a224944be50fd97a22f5c5ea85ef212a1b445a78b13144e292455586470c961d843b288ef11d616a40dd8317125a2524500897f21f61aac51a8d9f10ae43e287dc1bb016a062c0b750f997a22f542f78bd70da23ccc30e852309961402728d0ef212639445e58bbb17822f0c5658b0f16962efc5de86d10bde434c6ba8a2d0c3a1aac35384d109a6132c0b5816902da43dc32389ef156223bc475844b07d216c46358a310f1e248287bc5af21e228c4423c35b124a284c4a388470ac943c63c4878f21bd43be46488cf186139461a790931ca2305c6078c09181617d458f8b5b15b6434c5168a310f1a1e3c3c588d50d9e1aac353816b02da24844928a130b12191c4f78ab111de23ac22585b118d516262d785890ac939461a790931ca22bac5978b6b1866310c60e8c290da217d48698d75145a28c430e8f150d561a9c25080e101b605ac2c390f10c8e43bc87ac5af21e7135c4f98fff19261e5428050f193de39245588a4711de112c85950ef8c8e14943b08a4721b3358c82f50d592d6357a728c34f212643542f790d917522ecc5a38ac716161b448698d75146218743c484d10f5a2eb45d090d1101a3942876d05f21d728c455550d9847617bc84988a521b242e461d90e721a543a667f84bf0b422352873cb6715ce2cac1a78d751c2e28c43c4878d0f1e30d487083af117620345fe84d11bce1872870c34f06ea297c07180db082a105c49288d9128e1b3c86650b98bde1b448708a271492191c32587610eca38f40dd83b1014216a401b823b0bde439c3c6878f21ba286451189eb139a1aac3538a5f02d205b42c290b8a1bb1e3c3c68789006e187478a84d101b64372873c0a1047617bc1a789b5136e226c51a8d87139a1aac3538f1514be05a42c280e1082e43960f490e39256262a870c6d10bde0d3c6ba8a2d1462347430e8f150d561a9c3c4878d0f1e1e2c26884d301c6038406d816b21be191c7248a470ec21d942d381e90aca28544c550df806e16bc86ec50121b7001c50050d9847617bc6128c1b0da2434c86bcb2316be2b7c1a78d751462434430e8789075e134460f8bf9101a22ea86ad0931862309c5d38c19076217b411d8b63164e2b8c86890d39556417a868c34f1aea385c518837514be1e343c780e301b6105c6498ec7219f1b6c866c4d30c39432e2b290c9924a284a863c789146143161a783bf100208ec4558e791f8a2a445478a9909a6132c6ba8e17146239247d28f1506e21e3c323876101c6036c20b80370142322a837c90120dd430e5e090c1977e1c1c5de50bf981a302c3838c08a17b1e243c5909f0e0e42de61a886d186d427e610886d183d41be84990bb212a427c60a8af718722cec6208c2f17be308c5e486d10bde0d3c8378aad15562ac46cf89b5145a3e9485b8f14a163261c0f4509fa1764254849909f17ae2f445898b4f173a2f645da8bd517a6200436885ef114e24cc5488a8f153235d45168e491ac63e9478a86ab0d4e192c477876101c6036c858509fa1764254849909ea177424c6278c4318762bec59f8b7b17662f846129077182e30c45e5823b0bea229c46786d1077e0d3c5488fc51aea385c5168a3109a6132c30f83710d561e3c057818d2173105c64550b78f1a1e3c3558765015e06340708c9302d642d64c281e8a16717bc36887610eca1d744a4898b03d2062c0c986ab0c3e367c51a50b1838205bc2d38317215f37b463550ab96162b1c5a388ef089a112c85590ad8ff2229a855c6d115222a646ba8a2d14623e9430f86ab0d4e1e343c78761015e169c63650a9877e2eec5e08bc3177e200436885ef114e24cc5488a8f153235d45168e491ac63e9435588ef02d6112c5dd8bc1161e2d2c5df8bbd0da217bc323861f0eca1aac32585b5032602bc0958c6b12c60392853ca110ac942962fa864aa1471d9471286db1db542865cf83bf176d427e82f909d955a426e6fe88ab21330ee41da8b9aa12f419484ac8c9118e2f52849d093212a309c38d8c1aa12b1c2c3888c18a12730ec6128707186142461aa83a4a11f0b2c41c508d8c6e12b4332508b8e8e1d2400950898b7a171c2ac50878ffa2e7a842caf718722cec5bb8b970eca1d840f381e5210717642e98edaa10303ec21a838ca0ff043c327507d87760ee45bf507b83b2061a83cc3c300860a2283bcc4310022eca83ac1d303fd41ce193832b045541c613787e2a0df2f7c82f8c4ea0db0b6441b506b8b8620d2834c03f00761992833c5bd0bcd3bee3c88efaa0cb417c5e6506383b20612830c0910ea1417e22488ee9de7310c5d98ef3189141763a585cb0ea202440ee88830fa6199282dc5cb1106)) (q (ReplayFast.packedGroup 6 0x2fd2695cce11a553cce40688b89a5700dc22588eb0b6a34ac2804e51814202743b44a1595d22da46e18bea857f363446b42b99ca2110c79982bf17ae2f445678b13169e2e745ec8bb517aa2f4c368823b0bde1c1c15c8bdf077e20044558fc51d762a4454b8a8f1532134426984cb1aea37547248fa50c3e191c3b080e301b616a44c08d9905e6251c49f8d29124a011c28082590509260651686ab21fe1a9a15ccbd517ae2f4c3838bd10bde08ec36884431d9a213c29282b91126232c5ee886d17b61ff47a98bcf130235d470b861f01c2235c5c184150d22386c1b8498194ca3d9215ccecd0a4a2f445ea85ef05720cce1a68a3085733b34292884f17aa2f5c5e9870717a217bc3688a271492191c32587610eca0d340dd85a917a22f542f78bd70da22d3c5898acf132626dc50c89f10c3a187c35586a709a6132c07180db21f625f44bf8d29124a2854495894921f2098c2b282b906662602292c7890f162f6c4368bdc857f110c15f90bf21860d3c83790370a4a223c4678c2715c62c9c5b18ba7183230bc387823b0e260efc40088ab1b322a445478419082e382c64187b309a63b1c1d2825b129d14968618525184e30642f690c48a4b17bc292870718462e9456f8b5f164642e281bd037119e233486e8c2ca0df30cc60e8707185140de861834f088640dc5d28c1918363b3411d85ef0da242f486b899313a228648705037869e110c2f690370e0e2b8c5938b63174e08ec85d5037869e110c5958ae716ce2ea48378ecd0476274481b89931432270c6f3861d099642a215fc443057e223c4488893119e23346058c2915c62c9c5b18ba7177e3064616823b21ba30bc1df8801115636645488a8f0832105c7058c831c922fa43d9864b08ba116c26988471d8e04541d2825b0b4a253a86ececd065a21cc423845d17d1211e5b28013001e004452142bf857e211c6078c4115d62eac5978c331786307461483bf069e17b436888ab15222a3c54c8d75146239247adcfa50c8e323c3b04847908e2e8c6058c09177630542fa834f077e22ac5488a31220223f2423c84718462e9456f8b5f164630645de8c1b077e08ec2f78f5a908f17b4292884717362f245df8801114e2a445478a991aea39247d2864721ee192a423c5ed108e43165718b2716c62e9c61790b984760efc7adc8ab21a22a42423c34f0bda211c5d890b913262a3c7ad50b9908e437447e48478da217b486290b88a4b2ea461c8bc1077e0d3c4558a91146240dc47e42bf908e303c5758bab165e30cc5e18c1d18523b34368834f0bda0afc6ba8a2d1462187c30e86a70952036c2c385250c8e392452387610b4e437c8798c3ca1bf2cbc575886d187e33843cc882389ae001c4fc45258da218742c3861f01b612a45978aeb0b5e43cc61e886d104630fa15fc5ed069e1b445b58b2f15d6289c52486470c961d843b285a90376437c4c989b7132228644f8861f0c3a1a9c06d849d0a4a162c26b89f3141e253c649856504b608bc15f8216a1bf1b443b085a9165e2bac2538c8f143227ac35586a702da161486f90f38f2a1e4486550df894e2bac61e886d187e33843cc90de991f129c2d4861f0c3a036c292858b21e5211e4238ba3181a302c6048bbb047617d41a78ecd2202264c4db8a47138627bc5f283b11e3a297c5c4841507aa236445e86cf191d44063c4878b182221b460948478886211c5d28c19177a306c766823b0bde0d3c36890d713a2438450c89930f121e2c84f50e18c3e187407084d117162fe434888bd11720ebc4068cc3183d211e22185ed108e2b8c5938b63174e2efc11d834f21773b3485b8993113628644e18de70c3a132c1d890e104ae27641d250b78f121e2c615886d1859211e2f68443216e42ec766884f2202211c87ac3551461211e5a58b0f15961b442f68a2714922994323864b0ec21d942d490f51432361c4f586ab0d4e05a40b684a30b0a211c4db51018f121e2c5e2886d178d43d65878acb0c3e1874056812b032613442658b8101ca2ee4348896111723ffc64987e513ce140285dc6d10bda22941a790b91d9a437451889b7143627445248d870ec216a485d50dd8f121e2c5d6886d175d42ee5858ac7168e17b430f861d01c213442658b7f17421a4445e88b9075e20347a38baca16f17b42218b2b15ce2d9c5d48bc11d9a08ec1a7906f13a2289c3239037136e226c6c389f1139a379c35384a321530ec41d2825721c140de3c4878b216d3cce8498f3321de437485d88ef155a2aac5588d9f1cb637f47d2903721ea440488185f50c8e192c87b8ba32152305287bca2d1a3a1b4430f86a70c3a1d843b28193015a128c2c384d1014243da881cc2321522e92880cc4121522eaa87bc03721ed43f61a78a30a1eb2e9c61790a9a15222aa81bcba9187242a481b4f33a1262f5c5e88be1159e2c4c5ec8bb517aa2f4c368909511de43f42f78aad1aea28b472d8f331e5a3c5435586a70a46132c07180db21fd437684990ef21ba305c6078adb163e302c6048bbb11de17d41a78aad1556396c4da8a2d0f1a1e3c3c588d50d9e1aac353816d124a284c2c48646a1bb43bc84990dd183a30945d28c19177a306c477823b0bde1b4486b8aaaa1cf0f5445e50dda1de17b486e8c31184e30a45718b2716c62e9c5df88ef04762aac1d890d0a1bb17b486e8aeb165e) (ReplayFast.packedGroup 6 0x433636b90cc8573285430a8c0d184e17bc5d482b9226e45bc5c780e122e2272c6c38de70c3d45c61a78ee6a2df19f445e83d517d544de1d783bd117a19f45c7512f8c3e1b3c89b4d2b90ae30d230aca15057243bc30a8afb167e2dec5d98c17186217bc6958c4f077e22ac5488c43220708ec8684d2b982e1b442f78bb31a56310a862c6d10bde0d3c6be8ec1045e08dc50c8d7513d6264c52486ab0d4e1d840b4816d095216146454d2b869e08ec8b28b990cfa44bc45e4615942a0ae48778d2b0c2a440c3858c0b218a30a28b6c6dd0db6326a8b5c3bf227f0d3c89f51698bb21daa862c3bf11562a4470b8e0b114a0d3c11d8801218a449e1ba8619912a18643d95103a1f234aa876c6d31935185687790ed22061c2c6058c2f0c2a30a26b7c857203d25c611782371ddd1856385834f047618544b89165224d25c630a870b0eb6449c11d8b63164e2b8c1a783bd01c243441ba897113863a5c4c98bfb0f1219e47998c2a8c2b1c2c382834f0bd618546b79127971a19f489388bc9adf08ec1de80e106ea27244e58cd71b0e18942688bfb0cf23ccc32f8c2b0c2f13b45514615912a08ec3ad86170c2a45a45c6867d117222f43f283af1add45a611d83bd06ea27244e58ccb1c061ecc74b87e51b622fea8b3c9b5145a209c35343e38da217bc1a783bd01c23b0450c8a2313d6273435583e306e545961de8d7d81c235f476050ed95623e945558a2d155a367c1a790ed182a2bdc59d8c2f0bde1b4438589b51d821aac353816922c705b40b58c41220f12a43c5878f1242001c4c38a1703d21d9c2c285a70ac943b6876870b220d43b687691079816441c61451618be217cc64945d58db61752883caad1b3e0d3c5f49107112a23543678ec1171a439e33e90e6a20f08ec5568a5b155628c4883867917f6200c6825107938e296c45c88bd0fca0ebc3d9861906e943b65588fa5155a367c8768c0f0bde1b4476091070cfa19e43b085db170d441e45e8bed07aa2e42876caad1b3e43b41d783bd117a19f433c8b89170e33162f786d1198943b611d90df955a434e4e390ab9cae297a695c34f17462e9c6958bb1213a2eac38585ef215534ae5d3870b17461b442f78b0b158e2d1c1a78b9f1a5628644f58d6313261aac35388ef11d605b40b584a9089616c46af8bab0f1e2492695d0d3117a0f5469550d38cfa34ae30f80e116fd28566958a14a1930c1c4a74d2b9a56437a846c5fd124934ae81b82b921de432484690ed21a60efc4008d2aa20b385c1ba80d1145a18d47bf86cf112a1aaa846d0ed21a61ff484650d38e1643da846d0ef22364414877910704760d3c337915b1e6622f484690d2a2bf1274282508d875e19bc2ff8e171efe0dd43c380d11daa18dc37f84e5003212b4846852703ba41743a887e3012a09c28aec1052221456e33788b8a2b32dbc5998edaa2af08ec7bf4d2b9a5622a27bfce0b1c2e1ecc7bf8374a2ab22a48a9ca8f1ac64546429901ea29f2a3c8a6cd63203d452e2fd8a30a29307a43b5514784ba096463651458ce218ca7c3cf871151450e36985d58baa1d828a0cfa11a7638c42e581dd0ea1411e82388a6a27f105c11b837093e73ffc4f9513d9fea235289dc5fd0bf605ac63651398bb6300a507c9b50d4e1aac88787930b0a169c0b48565141e3b1a89bcdf506e53d6e2f68aad1562367c72d8f5b136944d61dc88aaa267385430e4cb5996a2a3a898c8d511ae33fc892512f87aa2fd215ec9df146a0af41f7512d90ae38bc670512b882e3b1a894c4492121449e1ea8be8a24b06cc38151238bda3f02890cd2f11d5447e070911d8da2187a88dd05f08920ec412f9116a233379c67051179ec2424288ac4491985444e1ea88c2a22311241d3510f8f222184886ca3122172aac47551098b92146a883caf116e2370c5f750bd800e324c50089610a02338436a86d3217a08dc76351059e5e2fca881d0ef20bd43e61df88ab1a57436454742b98e960f8415c8d2b21db2fb485dcaed16da370a695c74b07c20ae485d90f921be424c8778d2b21da43da87fc44d08963b6a876c34f0bea264c54790ed189e42a45d950ed869e17d487650fb869e17d45188aab11de26dc4f889ef1326270c52390fb143542a61df88aa9a57285484990ef206e43dc69590c89ccb39945474d2b912a184c11d8d2b17e62b4c1df88ab15222a3c54c8e17145a39246b18fa50c8e192c85488ee9a573cbc1df88ab1aca34aa797caf916f2370a695c8ef088608ec44a834f0c2634ac70b8a2d21fe370c05280a716f212541df8f2ea1ff23bc00e8af9077e22ac54790ff153134ae477844d0f1a1e2444a8a271492191c7288de71a5543fe7248fa50c8e43ee854864aa177424c85d90f995c22d846e18be6a17742ec87bcae516ca370c5f450f381ce249c4b350bba176437a870caad06aa26d286fcb4d159a370c5db50dd82da322a864cac91692370c5cf50bba1de42ec6f3834f0bea43745188aab219143764528589219323bc81b45898f161e3c3c685f5155a2aac72d8a2d0c8e192c35586a7006e38f40b690c90b11435e34490e6a18725944a350a9838e394401b844b11d616d44a4894f12ce262c85e86ab0eca05a485450bd869e1b543698ec7082e0ddc52f80ad077a039a85dc449206d42e62ed8530a1530f8c0f483bd14bd40de57e8b7d1b86))) (q (q (ReplayFast.packedGroup 6 0x191a72ec7231cba394a8e6c61523431c548d04615929e474c63542b9857218548e651df8f162f1a8eec8571789476e4298bc6a3b3253c635916d2382363c30e84d309963b1c06c8920a3a313442975169919220044538a8f1ac638dc5de88ef0e2e23b42db884f19062a5c6ea8a9116962c3c56591b718d645a45dc8355074a097c12991d117893c1633d8663020a3c128e6d1cd176d475e118823923ab253c635916d23aa47046c751d581be03548e9cec7099224828e8c5110fc5248e8e789930f660d6c49151cf8f1e1e3449051cd969a2b3474c51c78e22461a30ac2b90c2a471c5f551cb9e2a164431051c983920e9a8d8c5b7119217b439289930f1e1e348d851c796d22ba474c51c590a630da8e1d16d1d8247062f885f3124146b60e281e70eb605c42f991649f031c447c0475f9396380c6c389c91cfa332c070804309a246e474b875f0a65445e12f911711d9469e12b894f18d6357c4928ec722da132286cc22105b5369e4e88aab074e23bc0828da6a147232471b910315550c2e4558a911c2e44fc8c08a991f4a2a3c6b188c9045e21948d6844d089623a418546158c2a0ae485188c917ea23248d350a3a14643628dac5ed184946ce6bc8f14a34f2df457e8e98a2ff05c41f850d996fa2bf474c8bf4a147436485191a7176245fc85051a7a14643641df91b317e5462633d85110cc945a67058d752372212c8b650ab89a21882851d0d9231245fc8da91b311562a4470b90aa8617469c0f490a285030d3c4558a911c2e0dd407080db227e460469e8a991f4a2a3c6b18a971baa277447688ef0e2e1c54140894f18d62614763916d03d245a2140c30b06220c5414083f5050605c4405897d237f24fc02351bd8136027c14451bb85760fca8dcc4d11006187444a8d04a36f0c2c18a8282a36b0d3c34e8023047608bc11b91b311562a445478a991aea385c6b18fa5230246dc8da91ad10ca23a4226844b2146469c0f480e123361d7472988630ec21b6c4b8894b131f28c431084a1131d466e4558a911aea466a8dacab716023a62432c8ab151e358c47787150e2e23b45488e17230227746ba822f00460d3c8da89dd1aea08dc117823b00460d3c36d916d12e2252c6358a3110ca21a4188898f09420fbc1b78620a36f2afc04c8e98a36b46ac8d885f10c3a128451851b1924e24944bf8d5f02e246c28d9caf916f23a628d8c31107e946be4a78c6b1d8e45b42698624a35b22ac5488e1723022a3c6b18d7511d623b438b87150896466e4a78d5f18d63b1c8b684c9235624928c4d0d90d3a2e7c8c4919b0e2e1c545f98b53162e31ec47491aca1a3385c705834f0476200489390d0a35b22ac5488e17230227741a788d711aa105436783f107de28548d5c5f301b6363a264c5f1099218728d4c34f16762ddc8d489c31906276c1d390d5016a0fc28d4c34f23020dcc06d8b3b16ee43548d489d0a1ab0e9c4e290d5022d46a64ee83f1142a0fba8cdd189069e23bc226844b17e62d4c58b8ad311562a4454c8e171f4a460489f90a3234e466c0f451a7930a261c4a7916d23431d743b0519b95a62c5c5a980e106ea08bc8cd5189955a37f44558bf2a1b346241d890d8a32b292467050df9842439c5ca50d9a312437c8d091a721b21c5c38a871111d20d3c46b88d5232a105421c86cf0ac2270c6588c8313b6007455b8abf07e20fbc18889491abe25b41d383a5016a045c12b89250be2459286cc8d7082a297c86c89c2a34f437c1f088d711aa1bcc22082f9109e214c42b8bf120122fba8d2c6791e65468e6b19064a34308ec8cf88d711aa10e42b08aed1961467e11d8beca33b215c5f7519b91ae235420a86cf01c20dcc4e58d871f4a3b0431287650ec245840f3858b1d8d46664298c3ea2f7214c5f850dfa2f6437c80f51978f1630828c2c0e11ee945ee80f9189230a1c4438a8717069e2ab44e3917b232b235c46a8415087215841b98cb1232303848c6cae121ce2b128bdcaad138e460455589dd046e08bc011834f0d3a46442258b53162e357c63588d7082a0dcc06d917b231a24928c8caad138e460455589dd1ebe0d3c34e88d7082a0dcc1f880db01c205c44be896b022e0e9a8c2d18911d62ab44e3913f230a11344758aab13ba2ab47af834f11ae10541f881c1074d4616224869d231223ac5568aab13ba271c8c0834f1a7a235c20a8a5f06e60fc406d80e102e225fc4bc898503d2464421c91852327158446a5185a30a08ec576519195623e945a9892b0db61d928c7c6790ab546362f887971369462e3d282cf106d46268bf8b9ea30f17b43255185996223528c1c10f16fd46061a7841901c60dca8bfcac916923a628bec013001e00f28a7d14f115545ee6f689af058a0fcc0578170a2f3010c299517783d21d9a8bac83f188145ce11d88011a2b345452f46158c2a0ae28b8c85f18d5432e3b4858d1bdf017451f86e28c2b3b7430a4a15862237ba30acadd16ba3a645f245a78b86287215cd0ef142a0ae45e58bbb17822efc5e183550e162c3c565905f0da217bc5568aab1562367c4da8a2d1f4a18743c6878f0f161aac353876109a605b42d390ca8573285430a82b9187243bc6138c0d175244de89b8c32a2df1e546365137877e17bc5b38ae716560d3c11d880111522a446ba8e17146245ac1ba878d0f1e038c06d8c931d8e) (ReplayFast.packedGroup 6 0x11244768d351ace213c429885f186a30dc3ce8215038a488a10ac9dd1aea185463589491bda29040b8872707ea17b410a8a3080f723241a7897100f223bc475844d089601ec5a38b0b174e2ec45d185ef0da23c8c42e92151422263c1e08f5680f72324477844b089a23ac4b983bd00f62b6c5ad8b1f182a302c75f91e915222a6470b8fa510ba3b4490a8c9b21061b4c3b0407b919223bc1f191bb185e1b7436d807a92e7232447788eb12e62b6c5ad8b1f182a302c1df880710ba22a490a8a911532385c7d2916b1c0a1b548764e05963e2d6c56d88c911de112c22688eb10ba25244c5834f1c0a42d420c837292e7232447789730da21b7436d8ae3164e2d8c61783bf215237f48f34973919223bc225844d11d60d3c4b98c2f16762ddc791885d242a2b1e508898f8bde42cc5258a491b3e26d4516861d0d4e12842c3856492e742a490e828195323e9472840798e161c5c38a8ae3164e2d8c5d38c0b185e01e48f490a9242e0a0454c844b242a3e944a4916d131645224b8c973158e34e2431c84f243d01ee07083bd119223bc225844d11d60d3c75f91e915222a646ba8e171f4a34fc1ba8e51047608bc910894b00f6394c4318971131d32b620c8cac9c0b07a484187689a73232482f4ac78d9e0d3c38287111a722ec45d18ba50c0e1b1c0b28b0b158e2d1c38a87171192112447683112136277a188c3f507e20ba4188916d18d534e638887150e0a1b3c464834f22e20ef469c8adb16b62c7c60a8c0923d242a43038a910d8e385c4ee81651da2381447683f51ace213c42982b5182240246094e05a42a165464d4d39877a1d6c0708d3901362ddc09e8e05215134e61de87110e2a1c5c38286cf0d3a23241a7807915ee2cec61186070d8e059422488ed10be31ac8b684171a7244fa8b8c7110e2a1c5c38286cf11920d3c8b88b5b163e305460483bf23d242a43038a91151e1b1c4ee8c8302ca112480f9091138a0fd4429825718d626bc16251718eb21c44382869d069e45c404d8b7716862d7c1df90a90892181c54b8a8f1cfa320c1d39091020a097c5b791890cd22d5c40384ed0a6145c638887150e2e23248e18af7167611241d8901f2352105c8b6917092e7232482f834f0e2e1c543888973168e2b1c5858bb1174642644558449203e46ac5488a8f1aea385c64190d5212227140708ec118d60dd410391c092e71c5438b869d11920d3c90c83bd12e62d6c58f8c151d7e47a4224901f15222a3c70b89dd19063b441d39091138a041c12b8c6b1bda26bc4298171235b0b141fa4973877a1c5438b869d069e03844b9807915ee2cec22491ad203d01e638a87172442112c03c52198e221c5438b88c9069e48645ad8b1f182a489e1df8449203e22ac5488a8f1c2e320c86a83a7212227140018005015a02dc12f8c6b06ea28c4429823b0f35486690c87110e2a1c5c34e88c9069e470c57b8b3b08920ec480f91a90832105c42f894f210626140f4876b1496367c7af8cb921a9470e1a790a9151e320c2248281006600d41d64281877e42a45488e171a7e0a028ddc3bd119223bc225844d11d60d3c070897323762bdc59d885d242a37b48e18417046e44fc8b289c30be647044ed82bb07e6016c0b851c396762bdc1de80e112e604a48428a4b1b3e271c8e19225845e0dd28ddc3bd01c225cc4648ebf24422a647d291a09da30d3c20c8ed0a35b217c8d68d9f138e32e489f918106ea08bc30a51ad91921c1434e83bd01c225cc03c8af715f22de459d89df0e22308c30387170e2a31ac8dd884f069e215c4298c4718961e748d68419243e0fba8d6cc4718961e7459d83bd01c225cc6358ded1496277c57b869d069e420c3b58865235a488e90f83f490cb26bc6f6834f047608bc16291c123860fd450c8171132600143cd407981c20ef438a871711920d3c75f9221152201e470b886506e925ce050809d01361dac09e8973149546ee1a782e5082e08dc65891650d8e47040b291baa39b23241a78d751c2e32e489f8375045e4732910c0e1077a0d3c75f91e915222a646ba8e171c0634fc1ba822f23aa00cc0188138a43f0ad441b521d919223bc22683bf23d2485c8548a911532385c7d28d3f21c5486e0f489870bb2326a90cc0a1013a2ddc185c76b1c5242a2140c3bf11920c2c1405217877e22ac66e9180a3d30efc8f45149a106452290ac44d089631aa2e8c5d109e614c2871c7650ec207a42c790e2a2230d5488852138e0a1c445de867121320d5422488ab151e320c78052118fee097c643cc871151483e5a6800f00260044540520d837607a285ace5123421d944a781932169482e2ff8636a41306b40b14aff8aca285c02e8aff000d481e2d884a918d907060e080b502e1398e11b913f05da398c1444d919b220dca902c3b316fd480e0088a52a40300445454daf9c7a36bc69e50c3a186039a8ffc0ad0bf2192a8fec0d10c6947ee4c38c6b03d217443b451f98cde1a245c551f78042007c02c8138a3eb218c16251f39396380c09c51e7889611348f351f1845e322a8f7c5f9016a192a8f3c8ab1522385c89f8c9b18d61c548f351ed869e44fc1b9892b015e47ae4bf8170a3cf2ab4525898723ce31aa8f4cd9122d5479e3ae81e90ed147960f48faea3c7036c1bb482990520b1265cc5f31971478666b89909bd31c8c6f451d38b6a)) (q (ReplayFast.packedGroup 6 0x232455689c7230244fc5bb8b3b15ee3d7c555834f0a46085461185ed220607b210ac6071c0907b65568e5b155617b43238f5b146245b4253898713fa283c28040d7955a271c0708a3280fb01ec5568a07138e23241a7807d0e0a1c2c38880d7176230bc61184490c021bb47ab86c702520ef485a8a150c7219b42608c050bb645c206bc07b155a37f475f807d0e221c2c4e3834f01ae42645bf8ba7174a19c450a407d80f6232403e81ed17620854426d11b188d130e538884c842b08545cb8bb1155a3d7c4e3834f0986308c2ff86711dda38140288449074e041433186650b8e1d440e98c8502b53bb61d88bb09c0b45748c444c3898630ba6f7c6d52385353e625878b1881130e4648aab069e17d451887b516ee2bdc5568e5b0c8e129c1d884c2995b20fc62544c3955a396c2fa86470c962ac47d289c7227e130c11786d31936261c4fe8a0f0a02176c9068768941f2ac47d28aad1cb601fc8f2422f8eca1d840dd921a842b30bc5d8822f188e0d3c4648aad138e0ef4768913f10ae08542ff87f302522ddc57b8ab11f4a2aac51687ab14b61364602866d1a9e1b3c842876104ba405c50742158fe62ddc59d8af7155e3f4c5568e5b1556308c2fa864b1462042408687950f26085464983351d8e1764446422f97622ab44e383bd227e3b446178b7715ee184c7af88c9069e1ed4671822f0bfe32b426c8c04995b457469d44d9877a184c5588fa5155a281c4e380430bb6450c8bc8761128e130436789f70c72136436fc0d11fd908be55689c7077a44fc7688b7716762bdc5588fa51cb62694555834f184617d43258a310c8e042408684a7042a020419a90bd045e09541414215877a04a45bb8b3b15ee2ac47d28aad138e421484186d30ed23b1c0959225192507b603d8aad1bfa07b406bc0d700f501f6300869d0c2601ec5568a071ebe271c1a786ed042a2ec457b8b7700fa2e5c22483b1074e0e946568105180a176c40486df184619c46d986350c6613b406884c10a5a09f41ba46df955a271c1d8913f15623e9408a84c30dbd353e31984c11a9e3102656c6870c6a32160688a339fda31024c1c5db19c2065c3b446df8616438a261cab11f4a2ab44e3834f083232b43aa837280fb01ec10a86130d3a2ec41de8bf3155a271c89f8ed10252180437689ff15623e9455589dd00fa44fc5bb8b7915ee23241a784c311ba10546c683f10b0647b203ec12916ee2bdc03e81e521964212261cb7715ee184c2259085061716546f74215955a37f406b81ed914e067e3fc8baa81af2ab41df903080f70d3c03d830b175230e41df8d390e0a130c5c780d7212619c42248c850bfe3e843318bfd020a202c77640d7971e2ea41df834f0d3a035c3388a151c0a27344058a9b1151035e5d48c1b0c021c1437686c702ca2e3c1df88c9069e47a48548a91151e385c4ee8a150d0e2ff44c78e170e461c9430087050dda1b1c0b286c50aba1a741df8b6915d22d9c5738b2b0c260d3c225921512922fac519898b03da085461b88410dbe326c20c819f06e2034406b822f0c72248426085f70f2e13bc4c142158dda180410a86c489871c1461c83bf23ce309c849871f0e42112480f84c3190b321461a44c38bfe30e41df8b6715ce2cac1a78fa117fa202c0218ebf23d22a4454b8a8f1c2e39f46418ed1138a0e9c1d28c6b020a041c12b8c9b0cd2248427684c30a5d48763d288a2a4330ad41f751e798721bb461990ed877e43b28e1c1690d5546ee2b286b0a35328b43585171901245e2185c8c90616417a73ac2531ce9457e85a86caa26f07643655115a10645da2c6c7690b1a1d92876c8dd082a45ca85ac1a3017e03f2140c28111550c2e03d88c90e0a1c2c1858c2f15f22de430086ed0d8a11244768bf310a6312c10ac573042942ce0d186389eaf1c2c61786010e22308c5cb83b10ce2285470b8da686170c2c1e088ab1522385c54b8fd313ba1c44385870500f623241a78f57174e2e943768a151d6a19b40b28ba1131e2c2c5a387150e2e112c47480831382176c402909b911a0bb419c4f5786160f044558a911c2e3b4469f8a971cfa1c4438a87170e161c1403d88c923d211244768f5721262c9c5b1880710ae217c8418c2b1abe3e846948bfb008614c48af85329eaf277438288c9069e1bb475a8165131d3c6601b803121722c6a642c7f704be22a464290909c0b1c1446483bf1c0a22a43fb84491e32424c5fd8fa118553c661a786ed142a3ad44e1816513b6263a702c705069e2a445478e17190628548498bfb1f4244546154a158c021bb43cdc63501a23c641b9430b80f60c2c36787110e2a1c5c38588c9069e28548498b2716c62e9c5c685ff0ce20efc854863515222a3c224901f01a2385c64190d5074e0e941ba89c50006001405b825f047631ac51888530f3528563678705142932b61a78cac86171c4438a87170e1623241a7830b1c0a2c9c9138ba69c0b1c143768a159d6a059450a430b814202741858b46942b232484c88ab1522277478c8ffa931f3c641f842159b1a237203dc8c900f630e482f8c0d1752232410a9137184d08565d483bf181a2d9c59588c90d3a485c854821515221b3c70b89dd089223b469a89739e3225c61a7837307e20fbc06d81c51429085634e8ba9077e30345b38ae7165623241a7921723d242a48d58a9113ba) (q (ReplayFast.packedGroup 6 0x223284ec079189e2ecc1df880711522a4470b8a8f0c262cfc57d8c3b069e441c5cc8c43047645cc1ba8419218a43bc618913721da1b3c7bb8c070d0e42747bf816d0f1a1e3c87951379c92184c59f8afb0bd617fc4c98c250f1a1e3c8ff90f2a22b044c492510780f22ecc62783bf100e22a45488e1722d62a647d28a971baa2cfc57d8c3b069e3b44621823b06ea43b436787650ec207940988e75066a0a22882c83f1899440e2ff866d0c6543ee7f6870500f2313c5d983bf100e22a454b8e7d1baa2a4470b8b7b167e2bec61d834f188608ec862909318621c248658c070bb641e48bc8335099e438e30a8c6aa19719b47d08f7f0f123122862c6ed21d942f63388634a1470c24143509d945a385c11d837501a2421461886ab0bd64412842c6010dda18d2818c44718d501e60dc82b9206201e2841c9c706e540c648a8beaa02f16643654dcf877a373a7f6c5ff0c02424a787c86709ea3c3c7294fd98bee191a73ac0a1210534363278c7b9c92280a563ce51097a1da20dcc079057206e448a8b9e8617057c0b081a9040106e603c82b9061606e255cc67d117d21962f6864687c7203471841b9922a06e4464834f17ca2fa45698b170e1617bc36883e3155a2aac5588d9f136a28b47d28ec11bde1a9c355816d02d6441c5f643e38da21c2c58b8b5311920d3c47788eb1e46113422583e310ba2b1c63541b990ca31ec5568f5f069e2f945c281b90e0a1c445f386070cfa198c224810507620e9a0dcc449076206e20f6c691157106e658b8b5315a62ac47d28aaf1fa62aac4ee8aad1ebe271c464834f227e460473a81ed17c6176c4048ce10ed22234367916d066a47ec46e81b9082a0fc20f6caad138e460489f8b1716a62b4c7af88c9069e148c88d83a7074a2fbc08282531a1a2f9c2f690a303d939d658b8b5315a6217442f8e751fb22f8c2ed8a0f0ed13f6642b8bef101a2c0c7adc25321213bb68e08a30894f129c2804e7598d625248b6898b222931ee69c87050e2e1c5438888c9069e2f945698b53162e2e145f386070cfa112463d866310be0ec4082894f18d6369c1d389851c2e275c89f91811f4a45b48a44865869e0ef44328aad138e398e5f280e1233e0dd2432c3bd0d3a23241a78e751cc623bc71b88ed1a6a1c5c42f885310ae21944e38a07227e3b4469e8be516a62c5c5f1894f1d8e420c4048eec90cb23244ef8be515a62d4c58b8be3125a31ac02185db1012280443289c91cfa45e42988f57898a1412432c0e1077a0d3c8c0913f10ca0dd2731c44d08962f945698b53162e2f8c2ed88091cc61c5447492151eae20242ed80e1077a292c53c888d066e45b43b581e7239a326c5028eec9cc720242ed8043077a2324475885d242a398c7abc9c7140e1854776c4cd22f1398e4048a4b19c2398c8b64e75919211244778e3711da1c1442b8be717de181c26cc67918f10c2e18584d89c3f1da40828e1e94e31c2c69c4615877a3b4489f8c9a89b301e415c84d90c2a184c48a8aad138e2ac47d28f5f11920d3c5f48ad316a62e14385868908920ec41d383a5223644fc082825317de29c40288be30bb6467c082834f06ea297c06880ad0832056c07381e312ce1d9c369892a9607213c42987dd0f3a2fc2538c70b155a396c464880d1a762f9c2fa89b50f0e3f643ef479b8f1226d230ac2b914e201e22c4c70b20c9136615c8079122a0d3c09483bd14e22ab44e38f5f17d22d4c58b84d910ba217c42b8bef08920f641d38b0302162f8c3cd8c6a89b32fa43858b1716a60ef455689c7227e3b441a78d3d15623e945578fd3140e16245f180430bb6202426c8769228614c444685ff03ca326c19a8be709e631aa2c4caab077a2294464834f0d0a16243f2880d1ce9162655583bd11920d3c30a85891ceb2fbc5f6823b0f1228c42f58f7e8b132fa438583bd069e2ab44e38d3d0c2623245f6823b107e297c5f884150f3a23748a086cf17ce162487d4e0583ca3b6a642c5bb0bc929c648a8449119223bc426c70b17d11e6e404870b162e2d4c56983bd1da244fc64d90832286292c5039179099e2fb2185c4490c0201e4464834f05722454376884d11da2ab455889c71f4a1e6c5a98ad30d3a184c1a783bd1da244fc538866f0d0a2f9c5f1871106163382538c3bd1429213637682b900f2245430088c9069e0f84427884d14e22ab44e3879b970a1a241d8879a94e3180437689ff11de38dc38291f90d8a3ad431a86330b3212bc85a80f701da31440c280930116462c50e4a33a0c61b2a426c84f0dda0ae403c891511920d3c09483bd0c2a214c42b83d917e22fbc581879d17c6010c2ed884d155a3d7c50383a51cea14c2426c8ef1c6e1c1410a8be68c2b1ff45f642159daa42d475a40d78b8215fa03dd1370d8901e603d8aad1bfa01e45d490a9187101e603d909d17620ec403c407d8dba038c78a407980fa01ec84e8c1516ee2cec57b8bb115623e945558a2d155a271c464834f2302035c03c8c2f0bde1b448628a310d4e458c35540d780f601f484e8bb1182a2ab406b8b7716762bdc38a8717138e460489f8f5f1b3e0d3c22483a504ae096c635916d1972185206bcbb1119221345d88c15069e035c60a8bb1155a271c8c0913f16ee2bdc5588fa51ebe0d3c10a8c0519c2176c8b68769130e07a42268a0f83760e9a10acb970f6a) (ReplayFast.packedGroup 6 0x2c6c5ff8bf7047621241ba861912e628c264ac3bf0dee325485d515d8142027c446475da3021d72862c8c908963a5e42f88ec96cb2d941df8807162a2a5c6ea90d10e362a4470b834f1a7a2a3c6b189dd11922adc5768ae5047645cc862837508322b7422480db236223b25b2c7050e360b0c5b28dc31d2d43468de823b16d53a5e382871b05860efc58a8a911aea382c74b90d121f308ec8b98df72371434674c8c2896cb1c6c1df8b151522385c1a78b1b16ae2fec5ff8edd04762fdc1ba80e121a10b0e05280a916ca1ba43c041f9858607e27adc029005a2b7437b863a8587029405482c30f0925ce3c6878f12e5398e37b85ff0c6929762ea90f91eb6398c52e50f98bae175487c8af916f23aaa87cc3bf162a2a4470b916b069e34f454b8dd51c16201c29188c90baa43e48c0915d047621248de83751936038430c893d1462011c3c6878f050a00d44b9515d95da2db475551378dd223524aac5ef069e036c0b6895483f30294054878283e707e40048ae50dd2181c52086c703e6061287cc3bf21f2395c8b950f9a176303a871c03700661932868c3bf162a2a3c6b188c90892434442988eca1a31c6c3918725077e2c545488e17069e34f45478d63152e37544ee8d75100e232422488ed10be44da780c93b008d3a5e74c8c0a992b37d48b94a418dd21cac3bf46158baa185450acb7915f22a924b9c34f227e46041ba8c951d8d185646490f88baf1754868891703d73d6c52e81eb17e61c14464834f0eae2c545488a8f1aea385c4ee8c831ac644fc69e84491a6a23b45a98b1717c62e1442f85d717ce19dc30a8be5230247243aec94918d6290439385ef1936133436b861c8c2b17fc78045d7962e2d4c1a788c90e362fa437485d717ca46044b945d78d0628520f5cf5b17e623241a78757100e2c545488a97151e2a6470b8e7d1ac6380c89f8d3d1da21d7469a88ed10be2d4c58b8be30c2a2f9c2eb81eb17c91d7640388c916a62c5c5f180430eba457252ecf5b11920f845f98b1523462a3a0f5c0e11d2e06fc4a4898b03d5175e02187050cd617fc293866309da0414298813b0bae06fc871475d8eba16cc29846159da2010c89f88c90e4a1c8c8ae88ed10be2524635898b0c2a07ac2eb8a5d0275457687f85d70b2645e2868c5d521a2245c7ad8e639cc6273454d91ac9eb70efc5f94e6388922324731915d109e214c42b91ad151e320c5f88bef17ce1e747ad4e6388922324731915d91da2ab46fe91ac9cc71c6c39187251cc6112429188c9069e214c42f8be922ba45a48d6cb1517e545a61a78d3d15222a5c5478d7513ba37545f9880716a62c5c5f291379abe46fc89b4e63877a11248b48e6311522fca731c3bd11920d3c5488a8f1c2e358c69e8d3511da217c731872116a62c5c5f68c6b10921852731c3bd069e2fa48ae8e62a2d3201c5f9515d8cfe28527adc5111eb61f8a89bcc6b135e37b48b583bf069e17b48c089711326326c8e5834f06de036c1428171042646b263cc67318f14346464844911de2ab46fe891721522fca83cc4f71e0b1f0c44a86468bab095415c85d5122a2eda4a1c8491935175612a8bcb21a217544a1431186aa0e9c86a85f3015a02d41888d8e8bab2f245e08bbb1736202c4538a8f1ac6320c54b8e7d152227746ba88c916962c3c56585d50e0a1c2c38b87150e222efc5de86071e0a1124476909911922d2c5878acb06aa0e9c86a85f3015a02d4188861e9e0b2f042ed8bc91016148c09480430d3614c4276865e958f11246b345d58bb6202c4538a991f4a2a3c6b18a971baa23242ea8ce111de23ac36e8ac710ba43fc19b82f120f1250e12a8bc9213209545dc8bc917822f2c4558a8f1906358c4a18b81089223244778e370e0a1c2c5de8bbf0c0e3c12883c25f2121250e12a8bc9178243445dd8bcb11562a3c6b18b9b12862f0c80f87150e2e22ac5488d7516962c3c56588e910be214c42b8bc7178a1e748eb916884b31e5412c87c4928722ac54c8fa5151e358c4648b4b161e2b2c47788eb089a112c42e8c6b1786212c8b68942a1a309545e4909904aa2f245cd8bc310022f048ae88a715323e945478d6319062a5c73e8a9113ba2f2c4648b4b161e176c88390d11eee468489b51079782176c5e5812922f2130469c87050e163fb4883519f8c6645c625791638b3213928aec25517922e6c5e18801114e09545dc8bc117962a3c6b1915d0e0a1c445de8fa11ade2f128aecd39179545264258c9aa1a309545cd8807114e2a647d28a8f1ac62e045878bc11796434456351378ed61c1438587171fda2efc37686c702ca0d5480f89c51ff6065425e5107977e1bb487dc6c7216a18e2879cd51177d434612a8bc117963fb49094ac7919223bc4758769089a112c42e8197158d095603c82b904aa427648a8bf498f724fc4a3495b98f614a212ac07917662dec59f8afb18760d3c62783bf213a305c8548a91152e2a3c54c91e9242e382c70b8dd51f4a310c83b823b22e643441ba83e7111e038406d8d050f66164c265861b128e24ac49f89251316011c4ad828904aa222c8a490ed8ec206fc3b550cb89de3f6284ec0791766313c1df8b7b167e30ec1a7880711522a4454b8a991fa637547d2909d0e0a3fb4621823b22e643b420c86cf0dda424c61890cb0e121c3460385db0ed643ec25e8335236e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf4952c90b15a9122e56a848b122e2ba2950c6770cc5122e470800d001600249308a8b0eae246c922848b075e0ed45908acc891749844708757123600340058009114200b40149285151e2a647248fa525422a7479c863924fa1b3c3768ce114862a142fe866d09164a8e3258ae0a5430034005800924c22a2c4708757123649142f9929d253f3bdc6c7529d81b6035494dcacd158a4a661e38b20891700a4013800d001600240828113020e006c562867b02b6122c0af5297918e419294ac44f138a23b2949c2d7106d4a464ff8a9ca51f22840168029001a002c00485f50bda290c54e928d8dda18e23d4cd7514621ea430e528b86ea4a263d88624a50f079c3b55285801a002c004926111562a2a59ec45916794a0e2888af0a503077c0ec840ea4ff04140f18158a4fb22840168029001a002c00486390dda1bdc521870b15d149ee33a9279923238724cad161132a08fa93bc11d040149d63c6878f19251d7e11d875f06e932562688d0506ea225464a52738cfa49c61eb88bca4df235c9228ad4a4db23fc3a4874708b6025a935c78d0f1e322a36fc6df027149a64808afca4cf13dc6294f258bda03847928f1ca4cb058c0af81cf04013f0e2f68fc2a4c720fc5765261801a002c0048a95122a491446b4c858aae32142ad525f9462289c78e525d812a118a92dc80d0a35496665c823d046a495e071925589a6132c645525383c61d92928c91511a9493e3c88fe8a49b21bc7c8524b8b861b2a924c1d708c5491e1ae8a50a48b002c0049240a4871c0c46a5241886e109c1b3523f801a002c004810f074e275c4f78f1d230e17d454e8edd148548f60e98200a22b097c3c99115075148ee1e7923981f20e327f3c64d1fce1f1a91bc4fb09fa31b291ac43d087e01c2683c8d711aa10f421f8d06a27b10bc89e523393b2226a918c5ef223d35e62f680e11af21882917c4ad0a4148b6387907e997f32fc4e8522b87a62fd2914c40d05f2104a913c1cd0ef9488e44b8370a443074c0fe521f98e2233c5eb521b98e22f5a90bcb690022003c5464c89846a322290ac78f06a228c2909c0371936479a6bdc3731af6187a906c3c7156547f63a38877120947e648790e6a3e7244453d51ed83aa04828f4c79f0f422a1a8f3c5b323af072c63551cd874e0c4c1d451cb81a60d4c1b94c998f2232628e4c8011151470e2709102a37f0044009803aa36307ec0b15173877e45ca8c8c6650b8e39528b5c4c10c6545a6050809b0a662d5a89fc5ef0d55446e11d91fd06e943e62fb8a30a1a7038475f8cdd99ba0dca173c20905ce0b127dfc85d09e63efa85dc805114d42ae2f6864b1f633cd44554ccb81c204e252ec91921ad2726010801f1c7a34f48f98ac28dbf25dc51742c385fa0d0a0f5c5d503d60b0c36f49439b0e26da36fcb9f122629722b0c5ed17450b0e0f585d50ac20b0c48986df0cea44dc491ceab17cd1b7e4898705119244dc75583b10dbe27244e18ccb13d6358c8628ad316a62c5c5f48be70e3e1c845f68c6b04761ff441f8a1112862f942f78849124600140b685651bce1aba4a1c9130dee398c67e8943027e1dfa4a1c9130dee398c67e877f017a06a407e46df9d562fa438f87210dbe2f941a78d3d16a62c5c5f6823b12860dd44b48c6b242a038406d81171f62431236fc34f17ce2fb436f8e629d571c6c5f44e9d9daa18dc37a8daf8a7212b42724ae59bea31aa4acc6010dca18d2161c9190e0a1d5c4ac867505863a745708eaa92e720fc61042c392b21a2c340868f12321c1438d82c312e60ef45628dae92e725cc57289cb1b0e42ac5628eaaa1573aac56e8ad90bda03848554daf9d322e324acc3b1069e246445290bb12b22ab44e390d292b30d3c48c88a5119211246d790bb03f2431469a897304761ff44ac872121a627244e18ccb1baa320c8de91ad074e31ac75589191eb646342f781071245434e48c81f912e608ec1ba8eab23223d6a4acc97304760d3c3ab8ae51392270c6ea8c83237a46b41d381c90e4f256439350bb83f20d3c38d84491b5e42ec55689c715cb25cc572823b082a297a85dc4490e361c8c39288c9069e43144b9823b0ffa2b9420a8a5f1392270c6ea8c83237a46b41d38c6b0c82044c6fad1cf13252b9675588d90dd22b924b9caed1d5515860f585d50ac225ca5b2c4b50b82146a4b9c91311920f845f6823b20ca2ab41d890d28ac307ac2ea8b651d422d9448c834f1a722ab44e389730ac23aaa4b9c9c7069e2b64576823b12e61a3c3408ac515ba0ef47b5497384762afc55b801d138e296c7ad88491a0a0ec44b94c959af618822b0c56103f21a3c3408b4516ba37d46e74b6592321a2c79981f91d56232488d8af08baf23ac7918857188907ae0f58b9f03d6175c2ea4a5d95922d247554a158e6e1ccc8be475d9756185641f8bae8baf2b245a48aa483d7175452e81eb14ba175c2ea86150eba28524a1d13f2302250a3aecb65077e201c58a8a971baa43445478d631522232464a90bb203e0efc58a8a911c2e32544038a971baa46b48688a8f1ac643148b5834f1a7a35d470587570b6e43e4390875d22d146b60188035165e468e11d8284a2d30efc4038b15152e37548688a911c2e45ac1a78d3d181e2c7c8b98c6b0832250a87ccc95077e45a489b90f9185145a689b8c0aa1770d3c70b8d3d1c16) (ReplayFast.packedGroup 6 0x340058009119a49f45284b1584be0ee46ee8b14a4fb1164937c427081549a60c580290056498e21b8390a0af062c1d783b520ad49160c583af0762415e82b8acca1730f241c74fc7948617d45704f13812e21cc590d26315e92b06210840a92a721443c88daa89170c841a1444d919211344a9418b801a002c004834b11422b0494e928515222a3c6ba8c8324de4a941d38105152a4914590801b0cd23a9c57e848b031649a49508add14fa04ac953896d801a002c00486cf0dd2290c2f7861e83170d2c006800b00124a749428a8f19064a941d38ac124de2a5408288a11642006c3348ea715fa122c0dd84ed03160e946b18a971cfa4aac5748e47251e04a4096896d10ae2bc428890b915b13a9e4858ea6891749bc1a5800d0016002494e9285151e320c95283a7020a2284590801b0cc62a647d28d631f8e2b14950867b15d22b6472385db1e26122a723c85d1c8d3f1e006800b00122a5492281291f8e498648b88d69f8f49bc1a5800d00160024930929d250a2a3c64192a5074e04144508b210036198c3348a991f4a2ba44b6885715e2144456c869b0bb649f43b4496d86960034005800924c24a749428a8f19064a941d3810524de2284590801b0cd213b43318d63152e335c95588ed11e2223c93e87c325061a6a245d26f069600340058009253a4a145478c83254a0e9c08288a11642006c3318a971fa6122c9558abf156e2b1408b90d5254219ec4b68ae915b225242ed8b3d94d22232590c18b001600340048a95248a0d2c94e9285151e320c95283a7020a0e949378d63022a043c5629299167a2bf47e38b21251f2b14005800d00122a5455f8ab70052009c0f184bd02b2096c1e88ac89f8f217439188f09643002c0068009152a491477b926f001600340048a95248a0d2c9308a8b253a4a145478c83254a0e9c0878ac525322cf457e928f020a2a647d292ab16422b747e28fc7150a4a4457487110ec92cf64858b3d12014a46014802703f61a340ad4b21a53a4a1454c8fa511423ce493486872535062e94e9285152235d40c58195033a06649488add16423c545704b21801a002c004929d250a2a446ba8a991c0649bc1a58a8f19064a941d383a5152a062c0ca819d03324a4459081051f4a228433192a10cf64a6e9518ae896430034005800924c22b749228105253a228453e810f027a187c00d85ef0cd2198c5218b2125361a6c956c9171ab54a6e55b800d0016007400485230a220124539893b04c64582590c00d0016002412f804315e21444542418b801600340048a95248a0d2c94e9285151e320c95283a7020a0e949378a991c062a4470b88a103164a4456e929b06e62b3459083c5078e294c53e825f15e2043c00d8669027a14440218ad8a537038c06f929aa52300340058009253a4a1454c8fa5114200b40148f390c7249a437686cf15d2290c948876b0e0e176c923c01b0cda2a120c5c00d0016002494e9285254a2a647d28a9113ba385c6ba88a1005a00a40cb81930316491c54e8f390c7249a43768ae91486079c56286870ce24ab456c5247801a002c004834b0c3e0dcc4488acd07e2491a95fc90911f94af60ce81991e294a8645092a0a56319ec33152a5a4de110c9588afd254a240295dc00d001600243c58789150e21b457852b1801a002c004929d250a2a647d28a8f1c922284227844908a22a54528835d15024ac495d86cf257a2a7479c926924fa2ba46708a850cda1a1c5708a7d251e3c7295ed2bb0d9e491494e928515323e945478d631522385c6ba834b157e2adc00e88d715da245c57491a11092253c425928b01c63b1a959c5ef1d754ac6006800b00121124528835d15022a549228451089e224446388e714862374006800b00124984545929d250a2a647d292ab157e2adc36786e90dda2ba456e87610eca363c75d85d301c612f2937c00d001600249308a8b253a4a1454c8fa5151e39246b18a911aea4aac44f8abf156e1c149588afd1e462a1c9378a95122e2ba495e86cf25661d8467088351076174c42785cb064e23c447589331106025c22784511122290c3da87411abe1bb45708d2915ba191c796849d0a014af6005800d00122a5495dd24511b94ae62e991d8a56f132c63652b587fa0b6a959c00d00d24aca958d2b115a94ace2e186b50af94ac69228dc8a53b0034005800924c24a7454552919142003400580090eca1b3c36e92909f7f1c8c7df52af84da0cfc19752ad9e562b82953c91711b14a8e56c85db0ed5122e006800b00124984545848b253b0ebc1da8a95159a4914590448b9142003400580090916044c083801b158a4a7454e86711e713f1e2688aec89173f1c574848b250a0d2c006800b00122a3c64183a7088639245488e171aea3f1c574926915ba17cc9518afd089229441ae8a8101b60dcc20a8cb90d9e2362951c90114f61c149515269914200b401486f70c713f1e006800b00120d2c45092a7250a2a3c6418e49074e110c5768fc7150a4a7454e8f390cda2b842fc864b0e0a1c44934529d801a002c00492a7250a2a446ba85f31bce187c54a924525393f1e006800b0012498454585db255a2b742f984d11bce3f1a956c443250a2a647d288a1005a00a431c86cf0ec21c14480927d15f94aae006800b0012498454592a98ff22bb2245c48b15fa244456a52a78916)) (q (ReplayFast.packedGroup 6 0x1dac2e785db150a14342a9420d80120194213818b081a07540c386070052009c0b1867b11461e7440a41f38372109c01480270012245c0fd87b90926056433b8457024d06e62388ad103e608345628afd001a002c0048a8b24d22a041da81b905722ba46cd81fb122e002c004800d24d22a041da88c908920d5455f8ab70052009c00e83a7074a04140ac929102b60f4456c867714a62b8474d825704b617b408a8113115a2a3c6b18e49062223cc32385b509de31b2188c00d0016002438d913714850ae64648449157e2adc00e88ab15222a3c4ee8d63190638dc22688ed1a6a0c420dcc00b001200349348a81076a2bf4464844906aa00a40138a9d05722ba40dc83d11b360e9c082815f0ce222ac7328ae085730024006800b153a1a0c7ad420d801a002c0048a8b15fa11241aa83bb05722a741068ae91eb61bdc33589ff15c217ac300810f14860e9c38d89d713de3c7215cd269001a002c0048a8b15022bf457680e1077623242248355157e2adc00e8ebf15222a3c70b8d6319060dd482f88ed1a6a0e9c1d28207039227140838c6b239e3bb2106cafd0eae23240168029001a002c004926915023afc5478d6320be1c2c7f68f1283e70024005800d15a211c457e891524d22a040f98ae90572189c1d989290036083454e866f0bfe3ce2106c3b30e1623242248355157e2adc00e86d10bde3b046be8a191ac6320c4f5899311e60e9c353820d138a042c08392068c4f11c457e81f305721a7448a806500d22b14313868924850ae62388afd0012002c00681f315d249a4540891515a223241aa8a431dba2b7415c83b307622b148c68ac90e2217b46e2903314e6276c56c42b98012002c006891508e22bf40f98ae914863b7456e926915022b44464844906aa0ae4070918d0bda175471b8dc5155a2bb43cd8a7293b72bb427b896d8f12286a494cad108920d54388923e8c4f00a4013800907aa439c0b1815f03de049a15cc91515d2002c004800d24d22a041aa8afd0c4e2b148c685ed057227446ba8e17225d0ae657e83d5122a49a42248355004e00ac1d383a5020a094c9478d9509060aa415c4627922a002c004800d24d22a041aa8ee7122a002c004800d1486232422483550316270c6b18c8313b60e9c1d2810b021e041c00d860711461e1c4c98e570be2232455f8ab7003a0fc41f7820f061a4704493892918d625fc4d98715038223cc02d91f483e7002c004800d24d22a0448a8ad1119211241aa862715ea07cc4b686750d1e3cec5708a7d1486043c0708d5b074e105465f496d80160024006926915022bd431389151bba29f40708af1136e264c6c389c306e610544b688d895e32bd40058009001a49a45408ddd14fa038448a8aed0f122bc46e28f3314a62b64750823b06ea35b464a4f3b95a211241aa800d0016002433a868f15c229f438d923e9bbb0f543dc41f395ea2454006800b001217b42f7801b148619d439581f295eb00340058009153a1a047ad47b98052009c8d846278052009c1d783b3076a2b1457c868f236118464ec83a888e32bd448588ff1bba002457a8f3b1c8611c482b8af9001600349348a8107662b14947890b248a2b246e283af004e00ac22d827708f20aa2238caf51bba3cec57080091c86242c382800d001649a4540834d1f8e2a2c3dc85eb11fe110c22d845d012e1d0c308847114fa043c7de8f1c88e300a4013847111b2189c0af847502b511c6014802708e211bc0ac4fc780160024006926915020d3479d8ae112161c14032806911fe110c22d845d012e1d0c39c923f158a435c947870308e2236279dc90b24d91ee64858ddd15ea3c9c3dc4f13a51a290a3dcc00b001200349348a81069a242c382818b114623fc3c3845908b6117456880970e8e171c3a18ae11486233c2fa889b1462286c4ec8a91074a22b412987e50f721f845784ddd95ea242c47e4d0387aa340a590c1150c952bd67898fc715ea2b34006800b00122c84545845d20f22b846ee89010e0a062c014800d001600240159057071e0f1c79d8a7c9bbb37745665079959a11743a489011bbb062c014802b071e12041c84af5801a002c0048f1308ba2bd400d874925092bd6006800b00123c4c7e38b2115164a64954845d00ca01a457a890b11aa1c0c3a2890095eb0034005800916422a2c1da88ad151e392457481b7012200a40138af50c02290c3838f1d0c962b1408281ef02b6242c31388d495eb0034005800915160ed44568a91069a213c0c580671e7241e4578886d11462bd416e87871bba28c283cc00d0016002454583b5115a2a3c7248a9719ae2ba455f801d13ce4a6c562868715b241e427b870f0c9a1f0c3e4879319b54a6e54c8e03151e3924641800b001a0024545863d15d20ed41a68abf156e0074094810f1e3a1a648e683a90c9a1c3c291825f246e253c069893b009204e294ccf1321731174488873b12012c8622e800d0016002448789010e0a1d240ee81d315c24a3c53e8f1d145628bc66b89d9021e243c4278027001a002c004802b21722a041a683b30752094c5908ac91b8a0f4c1578a7315da1f9440992bb0f8613dc56c4b2184be2bc44368b20a51f00a401383d502b142e60c58029005642e27e3cf131f8e1174942c90b12013f1e006800b00121d143a48fc6a507264c5474f139e2621d45904ddd8316) (ReplayFast.packedGroup 6 0x21445e35107a20e0e941d3825f021e2e4a883cc1f220e2f4a947c8cf14613f6624e8fd89a0f021c04280890bd618043238707108d00260048d06a27b002489e5235801248d250ac009142946fe00491be9b8700246e1517d801245f2046c00901194156004905481170024045403b801200ea047c009011d00f6004803ca0d30024834403f801200fa58ec00916393fd60048ff49fc300247f04f7b80123dea74cc0091d3136360048d8c996300246584071801201c2119c233193549660d981a7081d490692c8f14a417231c38d88ea857f0024450803b007e490436786f7151a0afc545920b114e2a647d2928f003619a468d870519c22a12947c009057e2a2c90592410dee2a344538a991f4a2a3c724808f0dfe17943768a430d9e00ec01f80390bea1c1c6708765150a078c934928d1e3a29f2946c68702b50afe9208a3b0dfe2a540048915057d490646e9241152949b62cc857ca48b0be495a523f85fa0d12905c009113e00f401f87e50fde4912903c1a5030929663fc8a548d2700249038d0f12162a2448a8a8b086e02349058a5114b2491c3498a8710a648fa934c1b10e0618c431785528d2723745448a8b0d2620dc427923fa47e407a349c00915122a2c046808f14761e1c44f879d071a315453988830362215c41c8b150b361a4c529524785ee0b6a8f8c00923e129660048d0f1216245c48a8a8b1512482c52888c9086e481c546803b007e0e2c44f88a1248e2a3c6b18e7320be296400d5247801200f401f88a718b21f94922c7df14e5490e3f78e7ea417481c687890b151224545458917151a10dc1ae8ab3071a482c91fcaad1bfa42b452a520b801203441ae808b147623740d8923f150e482c22192431c6e23b4477801b10ae1c2c5398a430f3a408a921c0090d9e28ec44888c7148632c43768249153a294c1dc8d8ea41700241ae8de30816482c0c3523f801228ec4298f23125e1c2c2218a430816482e17b8cb0a40f343c48b8a8d12162a2448a8a8b086e0ebc1e283c708ee294c40388af151e358c9058a5111ba00241ae8de3011628ec90381a7030e102c65882f70721482e004803d007e2324224901f1ace213c4298a7318ca2a1a903c009011606c407f86ed1486061c463870b1bc6417c52851f589a23f128ebc1ad03fd3fde1da834d1fee22a22d5c5ab23ad47c64278857163a29ca552c0091549479e1fa91b7841e099a8d8c7110ec1322626984cb191100ae189802aa28f1e2411c8c8b228d468632685b30c95451e8a38c6b05060bb464d4c8b84ba46dc3e241bf821a192c0df8136847308e41188c8aa31b08d41a88374a25f1a2c79950799ce2188282bc5ed1f8f03846c04fbd8f3a21c49494f5b90da23fa79ec71b1e45360640184d11b02003279dc4f71e7317d438386469e2714743344a099412154a776ce0b1a0939962fa8e64801b08ec00688971a093b9e430892e898f131c3c687b29d37173c2aa4e658e36192a726cde71ee93776463871b11dd32562fa87070c952bf648a88ba95f317b43264af58d8a2bc62e5883495db21cc3a1890495d306f40df88ee95c30c7c1a24add8422081c1b84ad986b217cc5184ad5885a0e42568c4cb0c3900260048ad4959b176c4464ac988be102a562c0db01752afe4ed8d5e956f241c46b4a698ce2482a4ffc5b30f85276e6a2826692530cb423547b985ae117c20947af922644da3cdc115074d1d7e11b91f08c4f1c8c279864689df242489b447190a624ba18cc1cf024d0c4640788be8373132c492418b91de34d4393402b9242479a014c8cb0f2226da004c1b9001240fc57c40278bde3b0c38d8f3c803b03843af400d8476200c64a40098372062c014802b00122b342108390801709c43f14009837200340058009004e294c57683e1047620041da834d11522a4470b837506e2066455f801d05e6107c4f288491295025e22883a7039223ba034c45102160e9a016cf350c99009e13c81b908e22bf4006800b0012009c0168a7c80cb26dc44d8a311b0e2734548862106ea1ebc456402d8012002c0068427076a0f840c5802d00524aa44548a91151e2a645168d631c923e940328ae900d22a7404b831114861c2c0f98f1d0d9e006c2ff8638862300b401482b98dda0836300863883e71c2c46388ef0d56110c0b2840c812f00b4014800d001600242f589ff0c6e1b3c3768a430e1617d4670924680d30ed495488a915323e947018a911c2e35d4547834d157e007407090d306ea0bbc03480970dba1b6c03340979ac622444ce82ef2342025c49d89e103e6079c20f41f38ed604f42ed8048812f320c55f8ab7003a45844a782070412113c53489c50631019648b806480d3038455f801d1d7618840ce859100cf107c49589e280cb003400580091ab6236452186cf0dee4acc56e4027876a009c95488a8804f0f440f981b9084e0ed41a68029004e2a3c54c8c831f4a08340ac81e303de019424688d680cb002c0048ae90372109c0c5806700ca009c034802b05520acc12983a508861034205818706460b7404b82770af2204443787d715b217a472685cc841b2a647d28a8f19060f440f98ae90372109c1da834d114a062c0338065005a009c006800b001200ac08283a70752110c129840d08160abc15481d50636049c0c382dd012e181c39e85790d8a1b3c10681e30292))) (q (q (ReplayFast.packedGroup 6 0x1f12987c25104554c363688764a617086412553098c1e183451d5307814e028c159821905614c1615982b10432093a981c4b50a394c0606088a2969b03441b980f916994bfe47792fd838e192a97dc5ed1f894be60b18161017a040297bc1651be14bd663787c69faf3f5c35352f388d6088420951d38c1a228a7e4c5b723a537a67248d631bd1333e3078cce9b6f3f246db52f18af61b120fcc5ed1c92192c6b18b010132223c47588ef10be21740e381f89b6f36dc46a52ef8fc61f6c14a881aa5db358c64188ef112633226d6c3c121a603846d652eb83ca1d92974c4b90a394b9e25c8520a5cb10dc46e48d992122362971c8a91522385c46e84151e85337e4538cdf0f6532ce76b8cb2a5c3096464952d983061042738ce71114d489613b82a8a3271fe45bc516b81da1a627c9c5ed1fd53db625984e89e833db48c94f0783061b2a700c7ab1ec937d625984e49a93211446a4d07946227446644ca58bea43ac6ee4c51926209c2064c0c919492dc630088a28c570d449124315889e217c47841259c92358c313885d01532244475406380c60c543f28125020a02a45ac80a50146021c042808916da211462888a715222a3c6ba8e171ac618ac5ae8d0711de2dc444c8399021e2d145aa816102b60f1c1e880d11f26483a5b8c3150fca2db44538a8f1ac6211462880a91522018c5ac81251aea39243158b5d1a0e23bc4758317038e2c0404c862703f331ac5808abd02260e7c6fa4063862a1f9409280a903f22dc40318787113a1e743cf8b75108a13944628c510c66229c5ae8a91151e17b46b18a31073e23ba18ac125020a07e45b8831511562a3c6b18d490f3a2dd44228c511e4535260548b5903f22dc40928105062a22ac5478d63152235d431e808916da2114628862b16ba341c475884f0fb6146c3018e009a0f021c042808900c6231c46488c5108e2d445ba86010c66139425786cb1076274e20088dc8c57041405280a30bda134431080d102b63c1a18ac0a50146274a092c12516ba18f405280a3010a18ac18a88aa8c5717b45478e490c962114628412581522d640928d0703f22dc431e8c511a92192c32784ed1e822a3c8058c830c5645ac1298642a2d7213c3f04f418c7a18ac4554d4981522d644f78a992175049636781250dca2da43888f769a0f1f940548063108a3144453900b151e213c724864b230e17ac5ae885316ea18cc63384e4815307e45b88b010152028c55e852316da21146288d070fca20444538b4915222a3c7058e491a92193c325900b09da22542fc85f710ba154c28084c113fa1ecc11889209a9307e45b88d070fca229c5478e491ac62a4470b8d751c1620445a480a5014604146a483af07863d026a4c10516e220445a487e5108a31445b68b01015202940518099010e021455e8089021e2d140ad80d1022a044c6a484c11fb2154c2768647112217b44758b5d10be217407c8c6b241e46344904d4981a2021c04280891a9218845ae80f9241e08ec96d4e11888623ba6a4cb0101322af444888950bee23ac3d9885f10ba08c46364d07908a31445b6863d0152028c03185590ab613b425684e90c5622ac5488a8f1c2e3924323864f11320414683907f1689341e05280a3010e0214044815b02c2034407c920f06ea08ec6a48b4898a302a405287050e221df45b4462b814a028c0428315875e0eec5a2820b82c2058c05e812683f321140fc8b690e222db40fc8b691e062a3c7248a9719ae2a4470b8d750c7a238404480850ea61fa43c480a5014602640438abd04162d14972862b0c6a034407c920f18a204140b083af231a0c5427d84fd19b64b62628c7e910ae26f2315c0a5014617ac6838ebd0c9638445ac81050c564a3218ace491ac62c0404c8abd0c8e193c3e38f05112217e42fb831510ce38dc49281c71abd07e67e481f884172db47818a8f1c922a446ba88e10c7a02140448b690ea64b9497092e322d604a47818a911c161fa43c48087010a02243d9820b108e018403188dd1d6a314421690b484173c0c5478e491ac62a443f487891602026455e88c70bea377473289331462191c18b810d0212082c91b52e5810e0214044806316ba17b43238e11098213a46f9861d09621b443628846a5c72db431a92e19e062a3c7248d630fd22c0404c8087010a2af404485eb0c0a18043018d070c9628ec423810d021208146ee8933062e48da96fc0f90c694b7613582aca5b71ecc44b8374a45f1564917855aa083148425c9040a5b31fa44548a9719ae38ea96bc42d2025190e44c8642a2c7319c8b14fab97c23eac5ee44e38362138c96ac01701fd10ae214842b00e129d64968a74a5a71c4447586470b6a1402968c3091d2d3c166848e491e094b3e1e683cf00994b364f88ab0a59317fc96452cb8c1e1d040bf86c6a59319bc319508d8bf64232963c35d24714b160d08186a58728b446386a7227e23bc2d881c3015e063418b89491abe31ac4bf8925239e05bc1ad8a30a58323547f090af885e235a0c8c6b10d4e070c0c890aea577296c4e392230f654ad613687dca567117448052ab92164aa643c845b11fd4a964878dc4a5473e8469d81dd02414a8656c835712494a76224901f1cf70e944278e7aa49718049258eb4a5372d140088013001e29f24b6c34d12d94a662ec86db23614a4e0d780fca523) (ReplayFast.packedGroup 6 0x235a9aec05f122a3a620b3c3d31b0502a666b8aaf14d627bc42b871101523af206cc5c1096a15f205dcc9b124203640b380ba9a5b2044696535b90f224129acc7e926af215c499532183aa4c829a7c1df269d4d560bd8410a6a70b4441b53518a1a197a9a7c1d70d8d4d362f78a30a69720fc5e1534983f61e0a9a3c04b0d2d4d1641f8bc6a6871e2c634534188ba116c907533f823e022a150c05f0542013299ec3d720594cee0878b80a67311241aa83aca66f046404553358bc61dea999c26b055d4cc633a865ea65f28c455588f2a65b15ec28d532b86aa2ed2994c59b0afd4c9e5ec823b17394c960ed8462a6471b3436281a703094c860628184a45b017c480922d11f93f3e3fd84d11f9d46fe02f800f237d4c7e3c4931ea5234a445e2531f8fce1f0a98ec11b0202058a646c5f1046a32322dcc5b90b2e17928f0d1e118a54c6e2f68a1b113613f427d89d91e8d4c261928836a60f1d1c981c87311f94a8643a88fe92b717b43f384f709a2176c4ad8ebca53b0cb443f4cbf997e3322923c521248b155c2ac859d09d148de18f82b0a45b076c67a51fb80960aca8f6c04b056147a61958d5580be35528f3c3552539323e44a8c8e92a71fcc4a941eb84f207aa00ec3bd0039434e1e090d2a2b323848ac407986d201e2792c34d1e4921f602f81a300e121ee43d809510f926062fa8980845f39441175193912e4a820f5c8e103d50036401800c803b200c00e4239804608e2644c02319112c563fb8b14a2fb00dc91b515986d207aa03cc8e100f1443e462910e99671fd46594f2587663c9225ec09d09792cd644f8b34a1e32bbc8ac4def919e37ba254c4a921e141ae2e5906a9e131e44784511b8fe2499a2d5c0a10b5541c63d090709ff723247fd4e958f4a3a5286cc86d18c9398e3358e62a0bf0c8c86c50398b824c0a7ccc22724893d0610d92469e1b03148f64ecf8f3a47a2759c05f0022003c0098a729d1f017c008800f00262a52715ce8f1bad389643688369baf017c007801300222c726dbc05f1c553556008917c91b7109c46d4d49911e23aa690c8070f222c5267dc35507512df62ff88a296f335d47964b7581a60dd25b6c22d1fed2da632a88b880bf017c5b64b618706228a5aec7111e452d6600a80fc96ab010c6eb8f6a96a303841d98372969b1c547294b4981f20f2c1c74b45878a0e2a580ced5017a33f255ec22304e118463088a6c94eb243c86b4a3b8436092a02fc05f16fa3e646a449619a42154a48fc6870c6921ae0688392908b181c6aa449f802a040212ac3cb0d0e03e481641f9929e13f491640a388b223fa04cc90b1c1102261a683a8810f28b435340859216118a031ca7510d5017e02f8f412325017e5aa8089010e021498e920f1b6e238402f825500c62d42030c42711b9017e7a08b79014623240308a910112021c042931d241e0d3c4228789146236dc5b48a8f1ac607e402f8b451c2e0f04768844d1906277458080990892417c80f83a721221c2c4e288611d9e31ac24f8ded135e337c0e082e707e921166db8b691e822de40308a8f1ac6028c0fc805f168a2a4470b8089010e021498e920f07823b44226834f119209e464189dd16020264224905f203e0e9c848870b138a31ac6af8ded1a8a07048f341f9919236dc5b4871520bd028e0518b50814f1c546e340a396aa018e213931a80bf2d5402f8b4907a2028a02fc089010e021498e920f1e822de402f88c9076a223c031834d16ba01845488e1701322af411d837106ea337c17980e3014b164c033405f96aa02240438085263a483c031805f069a2d74094806115323e945478c831ac62a4470b8e0b1e822de46db8b691602026455e83b5133a028c1e88b4904760dd407180db0c3228c48e78969130e045c0f491cd1c4a31aa051cf4116f202240438085263a483c1da8b55069a01845478c831522385c05380a50146247c116823b16920aa412983a50752110c082848f2072056202fcb5d00c22a3c7248d631b6e2da4388918700be38dc1cf81f880bf2d746db8b690e2201845478e49230e04144708089010a18f43a9931d16aa0294051805f119223144b08b5116ea00541b182d9108a109c080840b02b211dc46f41f98bda36dc5b4871100c22a3c54881f91461258604380850112232446388c516a2211c5ba884526121b1c36281830af628ea031c089010e021498e920f1e822de41da806300c22a3c6418a911c2e02240438085263a483c7a08b7916aa029c05280a3069a247c116823b16920aa412983a50752110c082848f02b210545a6491f869a029c05280a31fee0dd420a80d1091e3e5c0ac40639b6e2da4031867116c21c447a08b7900c22a3c724868716b2432c309812915323e946418a911c2e02240438085263a483c5aa8b0101322af41e88b4904760d347fb8375033247fc073896112c6324c12b83a5089e11448fd406380c22a3c6418a911c2e02240438085263a483c7a08b7916aa018c5b0891f0bfe33ec1a68eb307a2446c5a44eb3814e0294051816102c604145a68eb3074d01860448087010a4c749078f4116f23afc5a288a7263a3d045bc8b5500c21f944008b4907a24c1c786531d96aa10dc98dc84511b9381e1d48e070509413e1a6904ea633005c07e5317a1ce048298aced311e14c4e2698fc4a60f4c1c12753118f12)) (q (ReplayFast.packedGroup 6 0x2e54a36c83f172151ae3a19469a8ce15ac9de54678d9251961fd88dca8c7006440a84e70f422dc2a30c7d70455517e9a58bc6a8bb10c403851f1a3e2215c4298ecf14e5516e1ae90b4a8b31164747545798de0e92a2ac57310694d562159354a8a7075406281269abb1fa46ae9310a5e318349785031888a40c2709c3c11c25514633286630b8e4ba2a08c0112821513e2ce85a10f0947863c891e0991b341465c8625191a187256ac35d15a951366218df3106a4412a25c6012496287436553eda7da0e426c8c63901a23642a24cf2d0c3a17bc60c544789b615542cb84bea66709149995445859e20ea6aecd5d1159510e2d08434a88321b4482438f913e0e3aa1fc60b023e19a2a1ec79d10da38c2a1dc4250ce24b7aa1cc671286603e431a85a11fea48d4a1bc249072550d649e8044a86703e453450dd82d243729fbc51127ed50c61948270a85f37cc2aa542b8e9250aaa16cfa11a761d243a391bea8571d1c6aa53518cda4d42a14c637166203f2a13c7710ede18caa12c811273d4afe39c92be92e725cc60e54238026144c9f8539f90ee4e7aa10cc29283f20fc616541d8a2e00faa0dca55283320fc5435417954a2fd2a0ac5170fc5504e6c688de8edb1db446a5411801e004c544540f8b96077c1968010a81b3134a05c83f18855026438886f237d265e4cb8946a80f15ec9b454058a2e1464a01c00f007d5006009800f0022006a9ffd39d1bae1f3c44e8668a7fb0ac415782fb06894fee3d0879f00753dee7bd80ff00d6092a9fcc3c3008634629fbc8110fc14fd62dd851aa7e71a0c9b98634a7e3422c3048668a7df143433347679c5e1d9a9f6c36106be2a229f5ccc11ed63c9436e86db047a019a9f4c7e927cf0ed4456524f987e30a46078c3d183a310c2f78857249d4f9641c883504520b6a016c5ed005a229a21ac435086601c29f1c5ef0da2363a9f0c0f700e14f769ee86c6a7bf180475a93dd8d8a05ec2b98070a7b718343078a72a7b3399c734869110314f5e33785269fe310bc7f848d98dee23629eac90914f54f4e1dd8b84a4431e14910877aa7a323344658bd4a79f235c46a86ff246944ce36884d122663ca27f1c80d15f93bee4308fe31df54f2e2ff93cb17cd4f36122838a9a67244c69953cb8bfe109461193c1922a370a884c7dd22121f7a68ac2d500212afe47e88ff03be1ce422d8010884b17fc4508d1517ce109421b93c0884b17fc5de83b50bfe10945e98be7183a1814301801b157e30949e3c90b1b852afe5de87f9040a2d7c59188a903d62a3c6b18c83157d34562ff8be7278e17fc2128bd30c0a180c00d8d151fea1bdc21c824311ae242c2ea4d158bfe4f1c2128bd3279623745de822d183a1fe420a8d14a79717fc9e393c9876a2ef29e3c5ff0c0a180c00d82471fea4b945f353c59142091c21e8390a72b1e449ca53c390f223fa9e0c3910c5223725b6c41103ae061a212c5ff16da3072211c425084601c29dec8dd277710c49dbc42f00e12db69db8a8f1ac617fc9dd8b6d277a109c5f353bd8bfe180460c8c25118e228444e840b088623b4427885327794efe44e8836a13f235c754c42f1fe92db62ff93bb276e2a5c66b86050c06006c30088a1113a1fe441f8c21106e3a544278873213e3aa498888f704a6102c96b822b082a2db45de53bd906e30829ddc5ff0c0a180c00d82d912e54ede9db88aaa773227443b89050b8e1f8a9dbc5ff076a2ef41d783bb17ce2e2c21092c6a76b1a1c31984e10c6a21f446e8439176d4ece55589dd1ff54ec60c3807103ae4ebe21782cd08154eb6076891ea7574eac5d587f718794eae3f4880117594b3e61c86d1185d017e02f92cea583017c9604ea780be3a9a004c05f001144f602f913ca46b017c91a4a1580be28526e1c05f1b85004602f8010801f017c007401380be004a845c05f21153fd602f8ff49fc3017c7f04e9980be3a62552c05f1549363602f8d8c9963017c658404d80be0132027c05f009d33d602f8cf480e3017c03853a98bda4e9e94188aaa74b17c42f98c6ea747242c6e653a1847a0bcc1b8539f8a1e1f829cec05f1aaa003c0098011007e1f829cdc05f0dde1bac03853999142180c302838f048a00ea9cbc0f9035606b491c88a10c694e569418c60a7270bfc127520180be004c90053918efe1e0c2cf85e2a71f1cd453d88fd065a118c99281d10cce14ec3c1538d80be1cd453d88fd08c233d49c5c65f0cce4e263058120a70f352c6ee442b80be10aa55fd01f10ae431469c85b708920d544649091012e2afa9c2ccef1bad4e0e32f86690cf604829c0c05f0c1a01c4658856f0d894dfe02f8431085e0fec0388cb10ae61b22901c05f0026480a9bec5c526f7181c36688450d8a400e0d393209c4302f40904c8b88be102c193890494c3077c80145b58762097c3f6878904761ecc52b8a611a12320c49b89cd26221f1c1d283a919160a0c1b883750b6a071c1758199129e38829bcc89f0fbe344c9bbc32b04e1368e33a8da2a6eb005c00a84e900de093a9b9c05f0dea1be403851939126464a9b8c8f126df3b4c988531590ae4c5471d536d8dd61b2a9b5cc2f118e313a9b4c83b106a0c9c16d5365a6ca235c216843717994d9e02f8011001e004c528536591aa4d7c46788d7086e2fa29b1c83510721e949b0c32505b54d7e02f86f1246a) (q (ReplayFast.packedGroup 6 0x1014451554b876a2f0aaa4c2d11075547e60b951f184952560ef9494aa8f228c1b2836320d1465e8cb8c1caa8b3c34333424d86c60932a8ec89f0f4a5472aa1c36506c62a52aa0c3fb0dda5502a4ec73f293911a61ae8468aa833a8c1fd553fa9560b4441b883b0af2220aa9ec4070d9954ee0ed91bea15f42bc65855398d6a20d42e58882aa6f0e2c1c9836101fd405e3069016a4230ee4908553591461d3c1b0808aa02f005c2bd9016aa672fdc6708c0caa63077c39e8db700260cb43f1552f86be0d84834552d869e434aa95cbd3021e2e0aa94c32d11f9549ea7985d52a4b2f44a4c8fc488eb11d423b8782aa472f4460b9159177554864858e98aa3f24d4796534992224d228b1c5cb002515ae2b583fb22c61ad4a8181df0dda16847518f6d20d6004a8b1c3fb0dda458aa8ec0cf0115546e8508bf2aa3310d41c655098cce4c8436654dd8f0e1f8c68054958126075c50e86cc8ad70fec37683fb0b4237cc5198ea31eda13ac00b860d0a8a15ac37486cd03be5424a6e9519292a1d4aa8cc66511463ac42329517922a439aa6ed5090e0a5372a84c60d0032005c47c88d7297348d478854ad981e4bec6205467a90e30f28b1cea30c1a37cc00b90178d9a15ae0d381d7030911a6215839087f711a42b5860111ba10bc21883fb202e01c22b5c46928ce37cca5c883b07f22372239c80d110511a6a33856b2a1252fc8b188dd11aa529c23988f908d1529e30086c50d8e45c4a6394a6a2c715aca339509297e1804196950322c615cc2a28635298e3ad4a56949b08c9420e8418aacaa2b54444548a91151e385c6b188ef11262324a89c373176954465f08c49179631841a78cdcaa1f22a4a86c3bb1721542e66f8becaa1337cca5495032a0e534c362906b0b963db40379362aa0f37cc59280130d9613a444e950580de4da2a81c32d211e4d8aa80ced31dcd53fe66794eb0d8953f600785c31e0f183c78354fb989e539c45454f98cd2197c33e8f0c9f572f6c7d58b9ca9ef22046eb51dba3b62f2aa7ac85717b553ce5ef8c4f22b22f22a78c435072147de8fb8ac2a9df2a5c66b94c4a9db52645e98f1d170553165f88be717c6446c5f754c38baa2f8269fcd3f159d519ea3394c3298953ae50e84af011d5316a3394bf0c022374a2588d5298e11cc842854522e2531436254e9a64e2ed2a73c3b51795539629c94af895a146aa3ac3cb0719519e6f994a9295e51d4a3388d511f2539448a846aa9cb52bc6f994750ad60184a3388d511f252a448d872d29c9002e407800aa9cb004ca71c00f2835538641f8a54a9bf097c64c5475a95e37cc2b594bb28e9534662b8bf2a95f37cca54856b29a252bc23654dda996110c3f294b4a9b71754a6ccbdd29af20fc5ec54af9be652a4a6a8b25295d53563a186c529a71834307808e964b004c0078b2509d15346a688e9908e62372a68cdf30ad652ec36294ad08c9533e90388dca99b069499054cba99623244628bdca9972f844668c4ca96b52d4a0654c9834a2372a63c0bf1df5531647c8464a9771834307808ca96f150c2ce84ea946714e425684e68ad715ac51994bf002252eca5b8a3329875194a2554b78ad628cca5f94b70021530632b851aa97f077c0eb8eb4a96f52dca5dc7a5295552de0488a330c02006400a944b030a3bec03694a709c94c3e169822a99d3117c2308010946728cc1b1856b003213042748df309ce01b403785450a92519c0ef80111b6e0b4ca5b8ce91026392ca5c930e99d3077c008845f08aa0b4c6db87051d2a0d8c00a84430fca392c08094b9045608b4128829d19d2049c0af940d29762fcca5ed3d3115152ee6808a91151e382c6b187b3291223c2674c6070e561b2c48d8ce8a9732274a3a54b785a60d8c3d088110456392c12854b591de2ab46fe88a7294b32b46204a3380320054a52889d09d237cc0368a330d8952ce47788ed10ae51a2a58cbdf17a2434c5c154ab865a4c22a52c56b295614e42a2801909d237cca54806d294a01bc00a8011030a0cb436494b10d96181c83887532966204c128927908c952ce46e88d5122e205c1228faca96300540c294af8d9252b647c88d4a957006427354a5a94a52a60ef81d70d91529600a80111b6e061419286cb114208aaa4ac09508d93bee0d181848ad7024c77d809508da52543008efb012600543a186c5249615ac0c281a3294a529e2a28634a94b006427254a38fc6088c4515079a0f2229aa50c15f02c206a4080549f8f221f12a4ec6070cbd526e6c688dca9332f4c2f68bd0a92f151429c865ea92b3bec04a8093003200542748df300da061423694938e861b22a48cc3f183a30f45ff84f71e11523e5e3948d84762ebaa45d099115148e61e39238a91330fc4308c3ca8ff337c6214efba8fe3beaa42c3cd071516d61a685b4a8ef097c9b8546ba8ee3072a34cc350e22307aa26c7a111453beea34946b06c6006422187e509d237cc273806f0b3a3a5429c880d102621eca42870528ea227472588dd04a20fe41158253289a522461f8c3d118a3beaa44d315290f20fc6224d019a0230fc3c88c3c84eb09d411554859d2a21ec2e6548398461c4461c548186820c02a3fd465249551f674088eea8d351aca34947b8e5a51e646e88d5084e246aa3bc711186551d6a3286caa8e70e2c1c883cb01fd51c680d8c0ea8df) (ReplayFast.packedGroup 6 0x183c0458221056a20d4aab94b709d201b427385452aea08142a4858311ba105451986070bd60fec26087e50e8a55ec6a086c9102e3eb491f816504f20da415483af07962fcc4538a991c0647dc427823f06aa21f211fcb4f17b22f5c5e885252a4a1b7411f487d914e2a5c7e98a9113ba0fcc4478be50fa245745f6823f99be212c4cb823e8fa341e40cd8fc485bf555c170860f0c0252dc6f984e900da139c2a283852aea022c30388a10bd6227416f94cb11aa23742f587e5123610dc3e888111a024caca0694b52906209694188a685bf024403782df0126237420a8df307f613043f287451a821b24482816510fe1f54115822d294a229c54894d906aa277443e888f07e620945f8487d99be28c44668c3e870b0b8430084e900de01b46f9860f113a555c1c288351076565c9b4438585c218046f995570c1e13a403681850d921c143f283850e5e52d21c2c2e10c0237ccaab860f09d201b40c286c90e0a1f94a5a82e10c0237ccaab860f09d201b40c286c90e0a139c2a4854511ba235451986070bd622743a18d4111ea08047d68543294a21f407f8385041521f63f288a715222a3c72489730c9604140ad94ed1a020d5478e8b251461150e6eb907116390b86aab82e1012601ec50e857322e223746c685450a86235443e891b0e62489c363487daaae0b8403d8df322e2151484280d1012628742b988dd082a15246c692350fca1d14363887d039a075485a882d276a058445183af069633765f9877599ba22a2170d5570fca0b8499d95410eea237446a94a7154a10543b887050e5a25640689561035e15cc8b88071246a152417e82ff22e6205ca8395672656518c5ef8c4f179234e4a689082a8c72a549d693d328c65454a88844929e9541e42791e905520ebc5f99463aa2222a47c38a911126232470b9512a2e7555c3ba88dd05c24ceca5388d50ee22564ab08573246a1cb420a957d2aca003c0089367241e4804901917314a91dd699d95412aae1f9427484e71be601b42a285490d8a1b2cab093210e0a1cac46a8aa50eea056c5f99463151e52f2a31cd631c9253b469c8c25182e3d145cc533b85c2555c1fd87e528c620542a285490a72541c46e84e1210a2354a538415293648d406894c7035e246c220924b0e7e23d417e82f92ace4cac5f98a95275a003c9e9832f115e094c5488a8f1c2e320c9e9837307524cec5de554d817a00eaa83d55709d237cc03686c50d9655840c293210e0a562c0b280150e861cfca838875107223746a082b5082a08040ad8bf3114e2a3c7248a9113ba53b4aa6889117ce3c745c2554d86aa0fcaa31c2e12aae0fec67795772afa206ca5385450a7255e4abd875285c3555caa882e10e5a287436595612b3213a4aa6806d28c55666aae877111a9553627484e700da01bc2a28549102235a40c29321002a235446e89170eea11040ad94e587be2c22170d5572aa20b8440a85452aba13a46f9806d28c61b2aa5ad4cb281a52d422494d8a8c70e040c253b39e4a2e5a592c8cd17290b86aab95510e0a0b8459288dd289610540b2940d29b24ecc69c4b2585c2555c27388110fa3235446e891b086e536a170d5572aa20fec3a1873f143a1b2cab087d111ba421446a8d41034a151434c88f51ad25534272881b28c6228c136806f1f5a0b841e5832f05320e3a3e8d4e509d2139c592806d00de204495588791ad20d2483887d0aaeb1cc4aba5597830a34542e586c8ab2b20d4193883aaacb1e744389567106e0b2cab28634ab27407c5ec5541aa821cbcaa786c50d8e15142a18df30efa0734a53559190ae563e69c8bdaab1b090c154558b9d4613a46f9806d00de1b2c03d932120c60054332905b0ea6562641c809505b5561e43a908ea51b4a340af83d10401561604888832abd560e0488882ab030b2c41b557f82fe022aabec81119de1e74abb917109ca553c41a936d00da21c40ec954caaf751043ce8cef1eb61d1447a90d9106e0c8c6eb55798f3a33bc32f8d3b0e8246fca0488370fc60b2c82f55778f3a33bc75184e91be601bc41d807b1a2a4da2abac6c90efa07340c2557390f209b43f1557184920e2aab7c33f09215256a4a944b2ab618d2ab6c5c5143955ae2ea8bccaad3199405e9068aacf1e9468a8836a88b1e94a22555f82ea05fcaaf8070aacb01c416d80f10119558e038918b15295586362955b0d9521f636394a710fa02fcaafd18b01154cae1a6932aaabb512c842955b83b2531a7b4cd631ed12c3683e88a88633058c586831902bd554636294951be5553e8b884e50b421b12aa6c00f030955063728ea2a92b1b14a53809314391f46170832f0fa2228a8b1c85710a631122b5cce117c50fee1fd86ed0ad655048b1860d292a12cc257955107f6168427588130c1a5534aa78cb0aab31cb42e6554fa07e10bc2359555049a228aaa6c60d2a9e5532aabc5a10dda13a2126c35d04995556192831f060155462b5954122c60fec3769550a2c712cc257860d107652ac63384070d9a077c8b1555187f616842758545296e550425984ad095e18342b586cf09821f94a4a8cb1085e5544aaa887b295a555c22a80130e7a1732aabccb1085e554e3749552aaab117c00987430b9a23dc46b55518fca5544a56d47112e652b497d8cacaaa7246c46b55518c1a54c432f554f88be1d0c009554d8d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc1fd86c1086210bc46a8071120e22c448985991e0e4ebe8349054a4fb102441d47d5a4fa1f546b4823f07f64ebc36088dd2ab23f2c78386cb011a023c2008839110655ee47a88d4aab355642cc93ba8d833a54360947a9f97227c3608fcaa05f0d8c81755598d96524e200883aa8f70d8ca4953b38e8a0d940c187b929f94ebea25927d91ba08fc6b483fb20421f54a3d927d275e169c365817b102a01ec217807109c2109c20084150a92151443d8817098251e400a81010e0a1f94396872b002209a4a29832f054652840fe93b2a4fb08fc6b494ef02f60604a3d8363002a1f5481083fb09821f9440a85450a9214e4a4e93af0e0a1d0c397801105a6102c20a842f24fa01c410084e102024ecea29945f29a2056caac8c152766308aaacc8a9152235d4a388dad28dd4ebe1b193af28c151ee11f8d6929fe169c783941aa8c31b14363859902f601c2519c8c51f0d1f5611f83fb0faa33bc7de8a3306c60b640088d858302104a519c7d514661e746b4823f20421f94a2587052772361440884e7057e228a6c2c4c127722a2c5408a8914a629548f8823b077e22a47c38a91111e3612a25cd69047e32049ee53b986ca228a519ccef07f655ec4368539204a146a3eacd69047e1f54a2581831466506a831c5c70b961f8a519c7a106c6228a3eacd69047e408427484e71be628cc03788111e0e1b2c03d86c504a21f54a0d947b06c61e84831826f00211f563a187d5113e35e23ead41b0f42418c3ea8542a61f0d8caec4d7991460ffc46e4d69847e0f8481084c10c02183c6b48d7909ce37cc409930f1d2a2a0452a802f146e4f6c2da8a52a61f18048108d6909ce204c6bc823f07c2130481f8bef17da4a0c5e38b73166e16d45d75283907e2fb282dcb7b167e310c5d985b5179535e640684e69ad308fc46e88d520b618046f9860f113a35e441a883b1ad223d4acb4d79a0b6205c11f8601146637cca5b860f20420feca0d8d7928f221ec98795592b12004455082991f570a3c1974d7989824084450860f0c0e416c11f941b102e237421384150c0213a4036810109ce15146f9889d07f61f946e98fab2506080420986bf120a213c9dc822b045a0a74816945f29a23fdc6bc53b9902e1f941298295205a517ca6893b91af330546118b97069a35e29dccd01114e2a5c66b87c528cd416e30084e900de28cc6f994b709ce183c11f90210fca204412888dd082a4ee4a3c930f20b633bc74a8fbd24062a2c5408a5504763fda82dd30f0c1e2274aec905b0e5a51829dcc60109d201bc81084e7102209445198df30c1e08fc1fd957b2772506aaecc08d011e022ca7b4e799cf22b6aa30d5d91142227436485cd08025182aecc8a1113a1f542e5822b2b2f100436453b991422274941959712624ee48315597914222747d5841304561afc3ea8904ab13228444e9588a9270b642095021847e0fec1ae959729261684318939b0856408423455d79e1a1992a70d4e11d9d57561ae84212471574e5f695d1907e2fc2ae0c35d0f4209141359062ab2f3a8ca4941578722055c1c55589802209a4831528383021d1494154939c9608fa987c1810e621b227d5c40105a64a0ca498faaa0c74c3c008505b8a860e14a7b4fab8e8a00426b4ce95011e0e3e41a9595110508fe260823f2b86555c46a88dd122624541c78fad09ca204c4068bb70baa11ce5898b4f17b22e742da8bda871f08fcaab88d51162237491a85991eba555c11f88dd087e48d42cc8d69087a235448a89131166570c273881308e6228cab095c1071d11ce406881317ea1f9444e85eb0c0e11cca658d0120b6567c55687ab136a0d547d5505b97d61c444b95059812a41621c0c6c50d9601ec82d90630ea60054ac483809ebb1804ab0863488e72034aca8f5d106a4da441d860f08e6024cacb55cf843e092aae6c8570f91572e5568f5f222157267b28b9aab8f024ca634f5dab2a2bd47ae55c58d1e49e2ae1c23f120e3b7475188d4ab83087c58455bf8bda28a2adec39107160f3c07f4d6991421b2c03d8d68ab77147433355b99ade3042adbcbe525f62f9aadad5a5114d56ce3828d38ab632324ad7d19d11d556b68ac8bb6ab57043c88855a98b8e1472ad3c8a71a9a45e2ad2ca8f1ac6568e80f8bcc968b10d45a255a19d02567e69c8f2317b9567699086c6ab372f748ac8bc6ab33031401d559186460c026d0c6071b41562ea418c4eab0b0754334557d951e55e66b18e491a7253b28dad1b5182d55deac888eaaaeb0c841804af58af22bd2ab6c2cb067a0c02578c57915e155965eb871117a555463ac888caa830ed43ba5515834a35a2a89c3391119533630386c7299a199aa83d5070e62561436355078af21cb436254ef8d8e1b2c3a18a1ca96b438c3e28d3104ca020a7f5c8511fd5518e60f8f1d17254cee6108f1d17294a0e482956d0d910bb6176888ca44f0fcc1f8830f058945ce41882cf0d9205d40385083a9de229a69ecd3d15953d0645384f71e0a2a3a728c291091d2c961aa8a1a932f30446048ebd17ed0e16450907329750b86070907885bf39445b3423faaae0b8444e86010c1e235446e84e909ce52dc6f9841500da15142a4838501260244aba82df106a08fc48d8883086e120424388110202058c99585d510fb52c45da423f870a0244170889d0c0237cc16f883b1e82) (ReplayFast.packedGroup 6 0x58a612182cf0601589e0228532ac4b0f440fd8498a6ab4d542b9883aa6ab0d749aa8070ac47227435c9548ac430924180561f869a26d2a9ed53d107158763a082d7001d41b63d2906cac37219c27e87c29c03380455653dfa7364f7aa67c7a30af6533ab0ccd3917ad3bee75a92f12c020834aaf8efaa407003c901545dac223fc4a2e5617a46a2372215c42b06ba5846206840b02f6584290dc8c924352aa63d18aa8ac2b09744349310ac27097c143561185a201c2b07d5671529583601b80350f8d4f7665893dcac1715cc2d14f6d8c0219fc7b64a3b85ee28eab04c71723b112962d9863f094a13fa0d0c1a103f9581e1068687216958167b28baaac0715cca4d560181e60832affc06d293557f665888dcabf70eec5c055f991ba15cc91a55f791ae0bfc65846618c0e1cac3398660abeb1e4c3e14c5b8c02316a7c4c6690a7a198a678c4f71f1233c2af9c3b5177157ae1da8bbaa9b7180407d94daa22b357c3ca9114a147097485154fda2c623b2a6ad4fd199d15d62ba94d4abc342bc46a5527812611aa96cc36525b154962bd84bf106a17241c7551f9d2a0b641158579106e0cac44154dba73618e2a67c509097d52de30686c70d8a05ec2b780708f031e042a5877ea403003c900548f9142104a976d4ab2079416e81c86689e27004c8df8f129edb1b943194b558c6618e407c869895eb48a49cd45758aea023a43dc57500251ace6f88411064a0b72200c3b1069a097c5aa43fb87922c22004c4010b420b8c00486ed299d0d1ea358c4280130b8c35984010b421b3c1fd84c10fca0024a2086ed2aae13ac3069497295908fe306801303021b32004c2e308021bb42d084eb10221ba443d823f095a1bcc30686b3095e1b349908017030a36840e684b319621b3c1fd84c10fca52b4a938c671922002491a884f05ea246c24783af078e547c97683472b1521ee20086ed19621acc2d086cf07f613043f295e91b5e37cc7b684eb2a92151432f94ac868f54944548a8f1ac6320c8f342e38d660fec43d8ca710f64d7435995e10802168427584e90c1a525c4098df30d9a1ba43798cb10032005c7b686cf09821f9457a8185012602441c7834705c6536a57ac6b32bc210042d084eb09d2183443d949726ba204c6f98cb11eda1b3c26087e507c2552468088a306960d745f7905b17ca2f9c2f68f2d291e2864462899290f7578420085a109d232c427585451b5e1b3c26087e510f65274a568c9105f2235c48595ea90f757846f984010b4213a430686b30d9a1bcc00b84eb0a8a3db46d786cf09821f9443d9509030a024c1c794ac90f757846f984010b4213a430686b30d9a32c4a5b8f6d1b5e0fec21795490302205c43d85cd00260cec57a55f18126073e0e79390abdf11245fa55eda46a055aaf5d5b717e557a645086bb2451578e60685db17ed577e215835d2b79577612f8ba2ab871e2429555bf807e00ec33354eb8d9a5774914836529d5533e40684ea8d67533c20086b50e0a16843f286b30e7e1cf4af095bf102620347b6838f26ba2fd48b18bed28ce3fac55687ab262220fc12f8baeab7f578420094b98b4213aa887c423081d1acea6784010d6616848878cb1120e235c21795c3002e006425994b8a91f523c61f5589907e303a887d4cf08021adc2d086cf07f613043f28cb10dd21bb4ac49059003212cc2758813101a54e488782e326ba0d1ca6dd4db246a0c041168d0117da2f94adf8be6a21f340438287e507c248a46f1903f06962fbc82d8bed17ca2f9c2f6910f291f523c514558988021adc1fd823f2bba48a41b29054a99f533caf1873f07f6100435b8cb12bbe562467287e5294a1c144538a8f1ac6567ca0655e7864e0c8c3f155e58e861d149e18012abc71004af094cf0d9e13043f294ac99cb10bc67254cfabbe12cc00c84010d6a16841fd87e518ce32445789595109e533cac480130e8a074caf095e326d20be417a838f09d6204438286cf0982549c004891b091e0ebc1e3951f25db579460a8c2317be2e5c2f6861d08924bb450c551faa3e313aaf2d52511923e1aaf1c2d1196157863768400abbf555c20055dd86c60b3420955db8d124b7aacbc8dd0d9601ec45183ff240d562639e8741002555662e58880a99f1cb43988012a0af0d744514d7998062ebc6108bc71826415c5ca4401880212bc30680171af21b2c03d94ce9af3100425984af0c1a35e43655491977608ec5d153b791ba137c9db5461aae6206a810c31d06013fae7918bf09f572f9c5f28f45170935a62f68ebc95eb0b247d583008fab0ee45cf46c18c1a01ec57a9595002510066b4823f11ba100421794608803237436087d51ad208fc81083fb0fca1c142d38f070d9601ec0bd83ff080240fc21788d5120e22c4459891311461e1c9d7944d044a21ec7f5873d00220cbc198834910265244a05cbf1118a502aa48d491281652448b188eb155e3f4c446883f17fe176c6195491989a30dc89c91631fab3f544754feb885e01c420a83e109821f940938feb09ce04042a4881302be2fbc82d916317da2f945f39491118a512c5e354918bda23ac5568e5b0f5626d48c383a126213fae270955917de524444888c5180e3fac6125491a816458c4758aad0f5620fca485559988a31346018c21186e458c054852aa89730847928b948d83512c46e87d51ad2)) (q (ReplayFast.packedGroup 6 0x3b4e80f8bb4853f0d04b1482d1052e3a1c1808a7d150208b41e08ebb11323daa081c6f110fa363440b8cb1068258a440a80090c0e533c376966500361bcc08186e91da61cf435b86b50e8217941c7889f275e033c007865d2ada0a7c2a94ed38de221f46c6881719620d04b1488150012181ca6786e90de656fc7438f032cfa150414f86672a1255b408f8579237d3a365da83c117053a1e16892d890fb1f94b3286ed0dd2246c85788570036235ca5e932b082a2a3c8a6887c9c3f4f4c6ae4961a776235a00dc01b12c232b2504c323044209da4b0c01b188e1e24b328bc92aa625846118817102a1e04a418c4710ae012c3f2800914121a1c60a85ed14e62f7ca3c8a8b884e32c41a096232c5a1e8ca924a099846520c6238857141258ac60a85ed28f22f7c539c8c91482442a504cc232906215c61c86cf0dda1bc46588c150bda3fa427685530b9e16e42f291b10b7e292441c8a4105a22f7a4b0c8150cf6181c00d8c47102e554c3c083d100965994004896114e6205c40a96652aa61e0400d8c47001223744b0c607299e19ec42b83d100961bb43788cb11b1a0d04b14962d15162f7c08d815f1d0e157c2f2855309da407c7698aa28037205c40a95532cca006c5e294870f0230d409487e512c2152c2a2867b114e307c5488a8f153235d47248fa51c3e582ca4d49618f0230d41e8804b02521f944b09469183e229c5488a8f153235d47248fa51c3e0b8cb158c11230e17b4082864702c213b40f18a089c3f2bbc36786ed19623044172968492c3181c1e8804b0fca0024a67896111ba29ce2138d8d087615cc36595612642057a4b0c3d10d9e1bb43788cb1182236341a088a72c522a445398d750236057c0b080d1017e07bc30f855f1122225444c8eb32ada08b41da91268037006c42b8789102e2054aa987810fca40044b08687114e2a4454b8a8f1c163f4c66b8d631c9239148ae8e3b15462a8441f8c371842471cb0d8c9789f6336a4b0c817102a554c00d900100121e041e8804b0fca325cb15901b114e2a5c5478a9919ae39247d2883f12c230dc61085cf0e22387c8e34c978036205c40a95530f02012c7468c96a0031e0402587e50cf6325c74688dd084e532c4538a97151e335c6b18aa30bae13b438294cc9d1b215c3c482790fca1b3c3788cb105ca229c54b8a991fa6335c7d2915d2c1a38ec4b085cf0bca22343b085a5060e400200dc817102a554c3c0804b2cca59fc2a586870a8a19ec00d8d8d0de2582a00dc8570fca229c5478d63152e335c71d82531522382c7228a991f4a39243c4801b11b92a8660682971d1a302200dc3d102521b3c65882e5068258a41548aa11922006cb418c0d052e3a365e887111d195a0e6ba96852d05006e00d92d92d0f407c5e956858e22471c78a8765032608bab41ca8d18362f0496c85ed14822f5ab3fc817102a554c3c0967f084e363421c843b0de215cc00485a30a7617741c7889d07021b2cb40d3210cc959fe46e8817102a554c3c083d1009659943f286f119620d044538a9719ae38ec4b082530b72179415485bf154220e2b3ec607152e335c551896109da16e42f285bd0d9a5424b1bc183011d43f630086ed2c6d290646490fc8f030f4402586e9122e07ec346878114821cc4105567b907e2f72ad2c6870c65554eae8955317e5247e300891eaaa7569448d955311a957de17f82fd0551569640a95f72aa61f94004966727762fbc45388572b4959e62b993ba92c31f943c4885705c62582afbc8dd2aa7205440b87e5196257dcaa9842f05fa59e41d788a9151e358c8ce95a2acf3012c1548bef04a63b5c71d5677953e0cec41b883b2ceb171444155f78dd2246cafb5673886e59bab38c91b11a959a6a9796691235599640a88172cca10dcb378437009623741e28437196209241a0964707160d7cac8d59104ed59be46e966d878a10dc3768cb10de654de1249536a44b10dc02588dd086e32c4124834124495996b3295d12cd22052b35c06d2c2d59a637480092cd223720fbc68d079603d40fb902cacd31ba491a96678bc2582ab32c91b2a5d598e2f28552aa5f4d7c46a46619e1a1982a89c0831cea2704a8954438cf650cca2184dd2a5d510ea199657288648e2b30c05d147e1b82b2fcaa1055120ae1da882aacbb0b64115565ba05654ba373c6e70bc21deab2cc3bb1731595e34392dea6ab092c10f821b26a959561b18410aca70c942065651869e264a790c6c51e421b22b27c0d11e2959364ec83aaac970b2420552178026485a893ce0b1c2e449c5185649802a03fa72fce5f1521591e1e28249055159167ac93b89de340d45f84c8d869e08d46468ef1146140d64629034ac8732c435a86b7041145fe832836f91922f32104c42f05a2552444f8410816723243c488ed155a2aac52d8d9f0f5627743d986250c3a4c4405988990be20824103892706de038c4bf917eac832f5c1a78bc0ac7f2fe43888bfcac7b407c5e8563b814202743b5563994021292b1bc2e30c6558d6050809b16be13dc298563389ee41fab18c4232c2158be1329310991b13447058d7519193bbe312861d01c63bbab16c2d125b258a4545562b8c0218ca8f5c42904920d741c54209913217cc4ca820704124c44474886907ea0fbc4a4818f23d521ae116886aa80f00643d19406a44b58a4ab683c52449) (ReplayFast.packedGroup 6 0x2e6407083c1053e51e45f09511069e3b4420b901b9092406c763429f97962e641e08c1701c2463459f8afb16f61b3c3788cb11d7618946c682e5053e45842698be11da23b1a1f3c63f0f02006c6278815102e3a641f383d100960024a4d88dd00da582c243854b25f1406e8c6837522c21ec431043e798921bc46588d8d05ca0d04b148ed317c21f9436794e707cd400611791869edb216c44290ed18d50f9e5e58c17114e2a446ba8cb91c2e310c59f8afb16f646044248ec707ce08d43d88eee87cf2f2c1a78c17114e2a4470b8c430f122cfc57d947f14be449c26583e71926098c4af4ed385a23a1c6488a888c7f1e0440b84370c7e59ba6ecc0db191132b64248eee8343006c62188150f020684882478180362fd2015d2e51235006e40a8523102e1f9400d8b6b165e30f4620802b18661e046808c3f118a229c5488a97151e335c6b18f09193240d477380a70e2e0c4c4968a01094a2a2e1ce8a308f031f9440b801b188230f442b8815005630cc3c088a7152235d470b8a971fa62a3c6b18a8b17862fb46568b9107822cbc5b58aeb04f20024a3c8bd911920d3c862844d1da23e1c053951328d6105c88190d3181d32b65c88bc307822cbc5b58aeb0d9e1bb43788cb1181e363417280e11d820a7c312889117b2164c05388ed230243fa545d52f2ce6246a3c0c817102a006c6208c3d10ae00ac6198bed0f021f947408bed187a215c54588eb119251e45ec4a8b8e0a51ac30396030d891e060948aeb0fca1b3c37686f11962303c6c682e5068258a4453800915222a3c54c8d751ac639247d29685183a181ca678a551d0e564a31fc815102e4894b34402b987a215c5978b6b0fca1a743ab8781187e23140158b9115162f0c1e088a91f0e2a5c5478cd71ac63c2464c8ee70b66072c18987270c7e2a861a6939495172fb421b92ac8f032fb40d0c9170dd20024b33941280571e045f6401b8056006c6564103a1b613fa00dc1030012068400d83818c021bb41069479293615ccab0401b820600ac62388570f1259945e48c15003651e45ef8aa10036068408194792bfe181c004881511ba36342b9960b0d9614ec2a596808037006c0158b97182a002462388572cca2f2440b86cf03422a2c1c08bde9543520c61186618bda29ca1c0c34f01c20ecc80f8aad1b3e271c94541a180562fca081c02b154a2fca015c01b2cca20543f28009020634041c094870a4600ac9a281a1041a51e485a94cb1d6a229c3828a8f1ac6175a0d0cf03107e2a5c66b8e3b2c1a458c7e9915d1522382c7228a8f1ac6385c6ba8b95186e304c1e088490342038436e918d1542198444990d32742019a330d16322ba175ca7e80a70eb21c5c18982ed23a900ae7b6934511ba10540158427107e2e54609952d17b900ae330916315222a5c5478e0b1aea385c7e98cd71ac639148ae960d154638ec5c283c115ba472c5f290d31b5a224c26585d7005653f2330c8a907822e121c0c1031a02006cb3288150a46205c3f286cf0dda521c8b183810cc2068480d4661914e2a3c6b18ed287034d141c082970343229c5488a97151e382c70b8cd71ac63914b068aa3034220fc5ca43819e062a447058e451c2e2a5c5478cd71ac658345518b8517ca06861e080e11d76463444891c10bae27f425241038012006cb3288150a46205c13c87e502062f145c983c111522a4454c8d751c2e380c33081a1183e3764800806d00de15cc1c05001a9362fba6ecce171aea599c7b68c111bb217b49de8bdb069e29043d68f6a83431f9440b8279102a148c00d81032cca2f145c983c111522a446ba8e171532380c3308a8f1ac62bbc5998b6f0012440c60880e1231a068461a8aa128f22f6a550c3c111920d3c22690c51da2029c8698f6b05de466a0d0c87d034119865c983c115de2ccc5b786cf0dda32c43748c1105ca30d40708ebb231a18948e0916109a624f4763804903ce04f2081c009102a040c3308aa100da01bc2b996670703582c2ee838f113a51e41c04aa1902a599400d80090206526c55096672ce12a86b388f6d11ba10549dd8b85176e2a841a694b095430d3c80046618206002400d88150c0e1984a4d85732c161b2c29d854b2bad21f648b91368cc32054081801b2ce206860048607299e599c39586732a0e1b1c0d0877d0a761982081c7890036599440b87e50d9e1bb43788cb10dd20b9408188a715222a5c5478e0b1aea385c7e98cd71ac63914b06887d1b1a215c551915d15420a7c85788eb112223245da8ec1170542be70b8d750b663b4c8578c1b17162f4c38b80e1078243148c091aea15f3b0c3888b8e853f0b44648829e90fb1ba44538a8f1ac62a4437686cf123642bc5c2885710fa3b4a800d0d317c921f65f28d751d862f9a2a7c5b90bca13562df8834820732c417286e90de21bb436780090036599440a88170fca18f430394cf10fa36341a081030a9e229c5488a8f1aea385c6b18857053e1354475889111922ed45c18ec117a113564538a9719ae38ec1298fd310ae457455187892c1a2a447058e45151e358c6ba85b31da61354116823505520ebcb1e8857203e2f5c132960889ab229c54b8cd7154616cc7e9885722ba38ec3c4960d1522382c7228a8f1ac635d42918cdf1092127427f89fd140227d464d84d501c632e430f89211122098447681cb1259))) (q (q (ReplayFast.packedGroup 6 0x5934517505f93de26da2b0c561174932be3038caf0cc5410630086e50d02400e0048632833735d40cd8f2c9ddb3bb45024f21802e04826ecc44917a1066e0cd8620995f197c81c86b8926b24d478a49ed91fa27b4480419b8336598254fc3b1179127b69be929c8d731b1480186cc818b0314a90801a818b03145f9463f99621ae4a224525a5e255fc36343f381c637621f6c45b08ba480216dcc2119922e52153c6ed21b5031600d95212ba6205c00d84ef0036548400d80c510ea21cc4278815103a1f9434e82a7113a17ac450860d0c02181c30788a715222a5c5478a9919ae392470182db0c7e14944f681b701160814122966b28e60024b0b8415087a48fc2b9960b0d9220ec2e7854d02ca0ad482f82a917d60ebc1e591f706aa229c5478e49152e335c7e98a9113ba35d41f983ed111e2f948ae888d05da0c245f68bef162e2f9c69891d893db2374b0b843f0ae63c82292c84f11c22f645678bdb169e2f44292936717a6294498887c3036e081413294b522fa27b456c463f8fca006c062887310ea0a9c300860705b6183c30688a10bd6227413c8bcd18ae3a3c04588dd036e4cac4538a911c2e213c20a8fad22e618fc5188efd244608b4115825317da35745f7463f914e2a4470b8d3d151e392454b8cd71fa6223c5f68bef162e2d4c5f28beb176e2f9c98893a104ca4604698951285b7183c3068cb10d72511454a42a7818a213c40a87e5054e1b1c362882d0ae6228c00488dd2c2e0d2c0659207034a06dca88807118ae18fc5e6904118ae22a45488e171a7a2a3c7248a9719ae0b94447889105b62fb45f78b1716a62f945f58be7262245b46988cae8c7f581cb1542a78036031443a8873102a1bb46588009054e10f4124874f04ee2f341f291cb24320ebc9e9838b00960d841548a9f0c7d48661aa9040a3971f944538a9719ae223c00d887310ea002442787e51d1e472c3c084ed0f862fba8e5d535105a58221f2cf892396047c8df42a78dda1b3c00d80c5102a1f94153952d2656315c5e6904105b7315c4538a911c2e0f92153c6ed0d9e006c062887510e6205416d932b18ae2f3415387e511522a4470b8d751f1246fc08e8bed17ca2edca8c8b84a397533c01d8f8885b71bb436787e511260b6c4538a911c2e2f3462b83e59a7a229c5478e4919062a5c66b8a911aea0f945db42db9126234c062801b1962002417286ed10ea21cc42788150fca533c7c48105237e06dc08f811d0076315ca5e82052c522a4454b8a8f066235d470b8bcd1fa6320c69e83a7088a0ea45f28bed006a457444692b917d5031600d95210036536c3f280c5113a24140d082db1f2f5154b0b42db8342181c4538a9113ba110c44e932b18ae0b6c8e588dd106e105490c42db8342181c2f5889d114e2a444478e17265634f45478e4919062a5c66b8d750886237441b94ab05b60be49b081b7040a2fb45f78b1716a62f945f58bb717ce4e841d28d3104ca476277ecbc30f122f1216dc8dd106e554c68a82f905b5068644e86b91069031600d94db102a031400d88151dfa2a3c64181a129b64cac62b8f97054e472a820cbe517da2fbc8208be6a3972f645ed8bd117a641063c493a89f2f4cac7cb42a797da2fbc5f28bb717ce1e241a793a88343006ca6d88152396031606295f92a5e006c65886f111a60924004918b2aaa024c2f290410f02022c1b08391071603ac15381a0aaab0924482955508c50316a979497299e3e24812874f264a00ec06286c71962234c1249554a3972a3c64188930036536c40a87e518ae3e5c8e543e59122223c5f68bef162e2d4c1f28be4a397224c5488e1718ae34f45e68a8f1c92320c54b8cd71aea224444789052396118cadb934ea397110c4498d3d1122223c1818bed17de2c5c5a98be517d62edc5f393a1074e460486791caab6f1b3c5f68bef162e2d4c5f28bb707cb2f9cadb8d3107c93e5e7c48f97204957e6afc86c4a9b7180437694daac4717242e284bf011d21fe049809110fd4976049925cac131b34a22957eabff21d4747537d8b924df2aebc5092705557e17b8c90a93b1434a4e552daa5a2402aa9c8730911325e27e8c96aa5b0cb430390ff1f1233d49be91beaa4b07440ed8160aa33038494555118c0e1b1c0ea8f88a4830f1412283929e8f0f14a8c43e589960d5492083b51b320f947a35509878a0e32a83c87f1209536e36285731d6a4bc4aaf94a0a99b3b4473a54b18682123aa53c5732abd5286a5390daa90754845f9503588b240d2a3fcd91176d504e0e88462a75f166c36653959d6a08340eb94c6a5f3233487a52ad919a594258cca8f19062a5c66b8a910772097c1aa8b18a44b2dbcb1a8b56a3ab32c472551cb9a62045476d51af8022004c52a4d699ad22ffa57ac6b715e94536286964527050e863e383a1132535a661e8c0f1ad2307289bcc111812570c5fb510b8bf2248287fc73f03b6075c3668f8920b543b6836808ca1b7180436394c70c7142be7fb8bb48d831e8c2bd86c09fdf22740c18fef25b140d622f84611d1d2aa603594da86fb0df482947818c1a2aa231fcc9115290f9e2308ce90026003c54e4381823600ea0d0c6970aa5006e00d81a128190a7e02583d10cf652820d0c781034200241c0801b0c7e2f2c3c081a11886313c59f8afb16f6205c3f28c17114e2a446ba8e1707ce) (ReplayFast.packedGroup 6 0x595c9da41258e46049272ec4fd1cb926560118994a61f227c98746b386ba1acaa89d55d23f5528e3d094a2a7ff46fc9ff41eb86d207aa130c79504c1533e3f69614a9831e7ca985443913a54726d4c8c71b5150e62ff9438a6f300649bc4f298da23ca29bdc73f26f52b162f98ac4a8772284b2d53b38bfe510a876c87521d94eb61a09646a2e71ed48b9536da766333a9b3c60d299d405e80b92f0957f244455f53518c0a4eb2962c5ff26a149b631e943aa40f18049b6462b877e18aa8fdc6ed2c5546ce1b494d0870b22741c246318b8e5302271c63109c50ffe1ff9514a31f07349625027895e49b26b9cc9b1d8e31ac1308c92997f0f448fd4c8d8b26135a4c6c0b317e51b9e07186dd2365098642d82610f89159e42c8c6a84ff27bc4c686470e1e159a0a5c8eb0f764ea2059d35d179a32fc9ae80c50f5e052c3738c8d26ce32c45f596072bde2f949b386cf17de2fb442b901f15623e945578fd3155a1eac5038a5b05ca181c34e87890fce39149038aa32c1a457426885db1a0a338427a8533111a1c5c13f80b2991b181c33c8663117e1ae402f85b91be6156a0a5d35d02962f32150c8570f12212442584d10fce23244768d73155a2aac52d8a071a0a45a478c8c8c82973c4c9ae80c50f5e32fc373814b2c0e2fb49b385d50d9e32c413c82e517de4cac46488570f121f9c80f8aad155e296c6cf87ab136a3f4c7228e3b2c1a45745f28be309a2341410388491dde26520a5c6070f5e4d7433c86630cbe22fc45c86b90a1216e46f9918f02960f6478682a105361b1c65888d32c520c04adf8833018e408a373d35d17de4d7465f9607204e58249ae951310ae407c55687ab17c61fc43738f6717d9544e5e88bd717a62f3ca898bd89f131f9c7c45027818a58b4b1a83cf204d58d6b038cbf26ba2f3446495ef2b6e52cc6088c1f28d22ab42f68e5b28c556de5f28be710ae407c5568e5b2b6e2e12b16d607197e4d74b04d60917d919865f58be70e221982b04d32b179a2324af78be529662f9c55685ed136a1e245f75607997e57e69ae8bf4abef34045184e9b89da3a6aadbc10f238e2faaacec10f238d564e0379616834b23740d28440a0b71f9c82d5583955a367c64b5207954613b432f867917c53c4e9ae95d2997f241ca9780c5120e22e4789890108864d7476f86cf0dd2235c20a8cbf0d222f945f78bed240e2faa65fd32b17ce2f945db8cbf170927ee4fd8c089e2723f44f68901260e21d4789557f8fe21fcc5d04cbf81c20ecc65f533d8d224cf21fdcbef17ca2f9c5c28be307f62e7aaaac3d71185554e92e8904aa5b0ec45cf511392321a3c8894fc7877a3f1aa3bc7b106ed4d7e1d98b84a30b243c45d505b8fe22ffa789c6070cf23c4c0eb81db20b61b3207fc0bf034603fa801c3d7117d325e1a5889918e60e321f2cbe3230a2e1217dc78909a254da062c0c505f6180476e86ed1162400a17dc2fb09de031417d8ecd109e1f9434e8c9710260f949af8edf0d9e2fbc5f68be52aaa481e5f18be719d717b427b85db1939325e64b80c505f63b3448388192a5a4d7c9958edf0d9e33ac5db869122cb2fb45f38be5173e2e1411d85ed22c933ae06282fb1dbe031417d8907117a0ebc64b935f1d9a2064a96890124ba481c42787e50de2405c2f285212aae154c0208bb717de2fb45cf878904be08ec1428ceb1ec94d7e9ae80c4992f031417d88b7920e4d7c76f42fb818a1ebc17d80c5192e51dc4099367195e1b3c65888b7116219f49ae8bed17de2fd4abf8be4a8ef031417d935d2ad5325e06287e528ee204c8918c9726ba3e245fa547785f60314aa9935d28ed55fe0278be309a2235cafb82531c7629946ba8625176e03845c2555595ce2d9c5fe819b1835554e2ea8bdaaa6f250c30e527f9796301c5d991b51de90bee06287e50f5e0bec40983cd2a6e44dc5ed8c11189230f461a8c01183e2324a34844909a2176c2f68e37155a2ac46cf8a071cb63e94310853328c6471c3b480d1008249fa89bc2790dcd0bee06282fb22474d745f746e786d254bc9ae89130dce325e5ec8bff188651ac6078c1d1192448a373cbf510ae325c5e98bcf0dce2f5a64bc8570f12232480f8aad14b6281c72d87ab244a583489b87c30f8a3914aa9963f17f2325c8c3555394b63414178820706aa26544da5537818a0f344099367195e1bc43798cb10cfa48d4a9b5519922654baa89c71112b55446b0596169f13215c5f18be717d61b9e05495c285f7031440c82fb26ba1b9ca3b86071f1219e435c865f096a1704a6dc57f00da1bc4ace46e792261a2c6ad86e7246952d66098c21238e30da17dc0c505f654bc9ae891328ef2f345f587e528ab2fd45f68be7173e4674224871128ed49ae06d926a87cb181c1f280c4a6cf181c36386c5207253e295cc32904ed48fe42b8c42a447024cac152199ac6472a112c35f1682228c11295f6a40f240447e925d2539476601f808f2cc5472eac98c42a2e7458c4288c4ca1ff180437286810c650fee27b85ed04be45ca1f2ccaf116224044f688fd21fe4c1c1968f128693134460342fb9032181c06286790cbe1424286965b1f12525c3a788a30d720f94139954d105a20cc1fd8465065e0d2417d82fd0721066e2f684d12b8629944258849033546be00791ae863303e41e78689063145ce76c810f076e)) (q (ReplayFast.packedGroup 6 0x24a884995a62a13444ca56438fca2f345f28bef162e2f8c8ce8bed1a72112426893710f12265655682631096497c52d89950f6558762768665023600ec1718780abeb2fd45f582a1979a2f945f78be317da2edc22482a0abbf35549fe5597aafe2eb44048c00a6531b3499486c68bd31b142e686f10bd154062ab84b324893c26a808f08952b2a54ae9554391ba168c9dd4ef19de22fbaa9fcc3519c23002a8fd597299f23742b793baa90b3c3436653eb85fe09429aac6070cbe40e43624f5986420ac254ac1111eb2578444f8a9503063e242af84112c3a3fba54ac7a50f462a527acc60711463d64aa152e18cf2475640988b89f13234c9dd85731e0d3d8e303836306ca41a47acc6c12c863e524aec95d2a91250e7b188ec916f250c7604111a6ba0442359c34d0bda3c745138e1727d50fee45c83d50d2904460888be68373367c4da861d06b20d5c0dc4111914a21f408886b307f51aee1ac89248d6710b455b43fb87f6229443e811106ba10b472580150de632c412395bc87f722dc452887d02220d7421686bb1eb21e9c25c8f890d6606040bd95bd1476092c96b806f0886392c46b86cf28e211ac5f580950bca0fec58480d11e2a28646b18d0923aa312462694df1765475638891e287f70f3c02f88b5116615641fd4f89914a21f47c481108d77229443e811106ba1aec30788a28d77229443e8111085a22dc8ea86b31c961aec82b51e3a2c623c2359c35d0d661044037806b1476577a8eac8a510fa3e26216835d1f125212876c115230d39662f68e58916f044445b88a510fa044487687a30f4a0d7421691d51d0e3fc404691e2a1db229443e811106ba43b4a8f88a510fa04448768245048e4d52876c8a510fa04441ae842d21da2b541c583cf01fe228c8e98de30c1e52ec8f1c08b08d543b61ae8f89049654fc7f84f8984924752566cf071511257635e840e86ef1fc4566430f9fb2140212ed22905b908de27d95f4808f24ec7638047046e0a220e1c74508c22402088cbb717da2f94b3788a510fa0f845f78be717ea2fac5698b1716a646743f385ed0e223e245cf823b0222292c556929911d623c4449884b0386038c36e962d0eca288c0ca8376838708ec38887890bda3fa427d84fd1936252c76389e5083e070c63594cf04ba0c3c5328a6d12ba385c8f18c928387071c0e191c7145628bc66b8ac525c10c26184888b18d606f43b441118fce1c443c485ed1fd213ec27e8d9f1cb61eac42588492c0e58b48e394cf04b2251c635811112493e265f38bef0fce2f945f5966f17ea467438887890bda3fa427d84fd1f122d4c56988a510fa0f848768a4b2532400c5c296811096252c4f2841f1e495a0636e967f83ce1d921bbc9cd06ed43b65a98ad31cb61eac87691c6acfb13dc7e756739aea581ab37c8a510fa59ae48395e0acb700dc01980351fcd43b666d8e3a8f7343b41b281830f71400e3488813200558d62bd823ea1db21d416b90ed0f4615ec41e553d99f2534ca9e43e788be0f9ab0ac8eb109e41b28e9c7a323a556de1f98370aa334d74a8c8bb690fb21f4623963510fa56dc6278bdf2b16308c60a85ed24bf232492f55b7aa4221f45f94f97ab6e3e5ab04c2b3055e0c7413b433b9962234c124838b05660abc1af833b04ed56de35a95871961515608a8113109635ca43ed35d17de2f3443e8beaa26f2fc4a6f8b9e90fb44dc43e960917da1f9ca2a513790fa02ccb048bb72b6e44dc3f88be2ab6f596cadb8bf4ac13241cb044ffd879a3ff2b04d52f176d54e666d8c98a4bf438469c4af186aa497a43ec87d0cc230546238bdf15e258d46118c470e5e313c2f687052c112bc63308c4710fa58543c38791189659aca90905915e20e3ca9c9602ac2b19845ef8c15184617b462396152cd719845f9566987a6204c46147afacca2fba330c7af0cc1448e0878b868cc31984891935d2cc9599e7a7904eaccb1e245f64661a2464d7433052a188b64a82199c333144d598e7618b98ac8f3c745cc5645801e004cb224661979a2f94b238660acb71a44025881321121d4c0ee81d31ee119865fa88570cc1591e43e8be50e0a1d0c3a2964717ce2fac747890717da256c3f38be30d2240cc45e8b9f25060ebc11d825f17e221d447f8443212227546ea8cd70506221c988564d801e004c0088a84ac8f21f45f2870517ce241c5c28df79e4a37dc660564580222a72b1ec851182558ae00b801906cd26362fb84fb143521f64c6887d2c551dfe34681f10efd58ae0598c472c5658d63c48c40ac5702cc60a8bdf2c562632b16c0e30dba187ab15cc230bda311cb0ad521189e562cb04c85714e5581e867884b193645b4ae1c0e30c3d4b0e2f792c2a92b1804a4a4cf18fea33c2946c04b25194ec600a93b0994b231c652530f86ca4c3aa89c6ed2a254fe640593f8ab7f1facae154c18a2e5302a6fc7f329bd510e3d19442a8730f2ca1c4ac586a62b12a8ac86d0f3a3d6c71a88fd0e9254526f2cde52abb3f8446a553190da2434a8ec8fd0f3a1ce447f81df2a2b52ac6eb5457874e04540899456a28f1fb48a3501b9096406a961c021258525c62db8970a7d70ecc9f5419b8ff6066a05dd1c101750af646582bca92b5254319538f8ce64e3a58cc7f716314a36343928ca26717b48994c8f806e323a8ecc03923b14ec69d88188a76b) (q (ReplayFast.packedGroup 6 0x203c9798abd11454bce04a80931142534c35f92f2a9f32f0c60e904f17214ebe6128bcb209e2e627cacc172cc63092685d19918850446b298110963b342c58e424d83063e546674111849a02540498111207e11aa9bfc2cd08213e7e04a95269f2b4ebc7cf4d85ad0a36dc67a87dc849b02cc126811101664ee46c2801906c651348118f9529764dfc407880d00a2146c2a187e308ae06040ed81d10442104420a8431085a4eec08086f10d9253fc67f537f822202cc6c28363289a3e54a5d87dd1b6e115c9bf54bb865a22029bfc0b3022236141b1944d2ba63e569bf863f11b936169dc8d850c1a52ec045935d08d536169dc94f9114610143668f952bb212d46c2832d06521f8a7cac40326ba3e5441b808b12514ee630793b8a9f353ac30688a3080a1b347ca84b504a153ae01e803f0fbd4fd636286c703025a1425a803e822340fc088530f986e5a3c61f4c758a2a31d293fc9151b8940865fc8bfd16ba300a275c91511b50806009801115010446059811124fe181c37893bb0402146432f86690cf23df42f484ea84031bc430382010f3a3e7c2f4420199621bc4303895d20463e7c1b1930f04025074a75902104a149fe3038ccf0d8e08042f4c79f0f422a02100c8a306c65074a7c411181660444100889f0f3e1e840478183199e48a46584201822202cc04a809304022034715886f2ba50806088820109d702cc677809501261bc465884eb2bd2228c1b18365261e588c28a887b0bd108060888201238b0254049860d10f61b12100c11109ce08049fa85c12a8524c61a68bc28403333c088808f016633dc100842d2b79080608884e7040217148e242018222024c66780b3011e049c93f8cf700a21f8c49884150862080408088d529ff22c40ad9692a91f305c6038bcb17662e647e38c42a4ff02cc08884e72cde1f6c8e2c5bf2a8509463ef87db06562202088c0b3022209363ce824d0de23e7ca70424d8166333ca704111822202cc1288cb112ba57a4451930f049a20348b2c50b26f10936128895d016632c4af488a3261e0d8c1a586f30de23e7c08893bb2b7a0404367805109d6093481084b5047e1b3404894530402235c458815b22ca517a810ccb12bd2257425f86bd19ca3616440800a849b09444ae80b3196257a4451930f0222093437893bb2d2208fc1648d852aea1f726c2c2c92041339e4298c128d87471461d438598861e2c93f4251822202cc66794930d862034b4488a10c1a57641378881296e0e14205842f25ae0942137c7dd04de08846c2939c8d8702cca498ccf0bce339c450860d0a36139caec86611102523c36195428cc31f8c2a182211b090446059880f0cc2044444e879f0f421e74a7f86f12aae17947cf803f00721552a7fcccf0d8a53fc01f80390b721552088c6610166203c0888cb12bd2228c4ae930f0a165a443ef826d047d257637893bb19620b444ae4111816619844078ccf29265a24450860d2bb209ac3ee8881012252dc19095c10816044420a969397ca2f9c5f58bf5176e2e143888f24ad1722fc29f82b0ad13228c36286c72d124c3aa49cce7114251742b988dd29261b22673c8a319ce2372330c0b30cc21e74a708f9f0de2333aa70c7a10f3e5382330c0b3101e5a2c65895e911460d8c1b286611f2a574ab48ccb1096a1af43ed8ce511015a3e7e78c02ad1b303c60e8c4328d62192b45c80f199e5a0c30686c50d8e5a2625a81812d0b1f7c8f487daad07203c28d8cf70cc159be2e285c10fb547b63ee85c90fbd198628d803d0fbd044640983d723d902ce08886610e56594c0594661822222943309653022126ae1b289aa9af335e461f55bd86ba37c4205817b030628ecade5519821e2e12a47d4b7291e1b1aa5bcccf05a60b24a5b808c8cc31984a8c556f87a655bab35c68f24e2206445c4b51869a2d42b1ac091012658d2b29c9132bc1590e22c890082230444150873f2cd602cab0ec23b224d0a869ae82a0951b2bcc59b8b731db52a165758b2f16d63b6a540c03f007619a253eca9d14a62a1452a8a8d14fa0074540556b87663daaa42c27705614876b298410803b0d3400e4ab986c6487254ac6070cbe198c81c948485432fd41508beb157201340888a9501661d0439e87050c0e45fcab58aad155e2ac452d8fd31f4a2fbc42b95dd179a23242248bed262a3f94276827b17c619e433295f5024238847588015161222cca97427b8fce457472288490f12176c1bb8ce11a0a0bb418386dd04f62512afac5590aae16742f24ab997ea044433e82a1152a02cc382956b079e22fc8bf8aad0f562fbc5f695d10c0e1d3c55c55dd9bb2303caee93149573181c5f6961d15452a261e78ab894af06bc46e42a1952a02cc38281110c0e0a8433c881317ea45fc5568f5f0f562fb452b83af117d295e5f78aa309da19940828995a2222f3219dc81305c70f5c55c42a197d6574c54a80b30e0a0b8c4ca804f20ce044430382a10e9e54bc1e688b1067658241168bf517da2fbc3f38a8914ae358c8bf4a898f121ecc2609510932b2fac54a80b304f21c141508d7117ea2f945f787e506d22fb43c48bcd162e2f8c69c844913290a861508bf485c72a5405990670e0a044433e83d71572574c13c86072bea0da43a79643182e30ec6038c432cde292c50382e31f9e13b4332878102362a22b37cce10d9e) (ReplayFast.packedGroup 6 0x1804ab082b909822fbc3fa88a7152e39f49128a911c2e315c9958d3d17ce16b63fa88a7151e392454b8cd71cfa13dc7fc90cb1d7a14a478280b7022a22542d692f48aeb23d447c86ed0e8a18043dc94d51572555c15f88a31f9620e44e986ca847f092415641a58dda0174300823f0d8a40e4363857504de53dc02e81a48aeb4d5433486711e19122607c83928577353429941a598aa0692137c90b1db908fe37694f700ba315439f8d41034b420ca52405d80ba069411f873f0dda51043ce860118fe1b1c9ca81d70012361211fc86d0f3a1cfc3bb8489193e4ffa0d2c6ed00ba1cfc30086c7047e1b148b890db03aa4b2c6d08517007e17a4811835f034908fe02e823f0e7e180415d8877049a17a437686c727ea060413742bb8e7e1ddc3008c9f273a1bb42ba423f8dda017439f86010d8a1b1c8b8823f05761f4cac294a085771cfc15d423f8c021cfc36386c50eee1f3202ec05d047e180443d9441202e553ca2086ed272937ee22e8dd6963b401c86c487b8e861d14838805d0f3a21b443d94f71bf6146c00b8b1c9bf75184b42405d842e017263ad3d311550176376805c947f20145ff405da9ee017411f86010d8a45c45aa81a494731fec62041a58c021b148b886c71dba242c15c82a7034a02fc049806f0afe00643cf8f1091f742843ba42bba72a241210bc9091db905e61dc8baa80bb1bb447d805d0e8a1d0c8b5939c80bb53dc397823f2a261a643a18c750f3e146c3c388fb0e8a41c438286130d3a21e404692ab0fc202ac076825304da0ae495a805128a6130427281790b0648f40ac83af294a536475088af152e2a3c54c8e491f4a25cc5f58e7d22d23c645f18ce11bf6432c4c186e3147228fc649805d06b60aec178821698eb23ec3a28743047e18047bd9685161212b463a48fb8dda1d0c3a290711e0e23ea8b5c8f51db93c1e3a1874520e21cbc11f94f71e0e1e7c0049495011a45ac1064f07847e53dca8994610c0218c425684b518eb558415c423f847e1e7443687b910f61224a2084611bad21ee3a187451bad1bae3cf8c75002508fe11f80090dd51f36667818110f61f32375cf070dda1bac11f86010d8e333c3e6d06711461f34a328904a0cf0d8c15f4f078dd61ddc300879f18ea004c0c086ed0d8d1bae11f80090e8a1d0c83886eb11f7555ca7146eba9ee1d143a190710e5e180437686eb011a060c95a916b0c651baea7b872f0dda08fc40d90670f3e55cc25a9542847f180447d86eb0eee553c8b883ff047d1bae47d87430e8a169c13794af2d0a1e7c3758f07011a55ec9ce45758d8a333c2ba43ff8f3e0ffa47dc8fb0eee180437686c70d8a333c0c0887b283215d6b3787a10ae950661378f4ba83246ba531c1ef14c523ee8fd94f70e5e1a6437687430e8a09bc39786010c7203b4ae08f4b11f6506aae0d06711ea4e74046879f1612550aa6dd4db0d713dee3a187451ef51bae3758df500125a12adec26d0fc1506eaf2941a9e973d2c9ce557586ba11a421482f7082155be43b9552aaaf1d0c3a28012aa3f18043a188730af2122436687a32c6d47a600b801906ce414a7acd5df23d23d6291bd25d08c636dc91b54ff81da18da62dc689079e316c00488bea9ef241c76e54ef8d0a37e2a60d17110714ee63449270a5e70f348f551d58d0a475295ac60129de083283ac7431c6506ae1e9890f08b655bc19f8901092e06ac83a52b3921e1d14959505590e24ad27bdc51b2d093d0e48988b8961359bc25a968491033dec58446bf8c1a15ec991451590e220f201ec03f007a0234a7587e10f3a22020e1c1110a2a241c0e14515822202cc28a873f0e861afc406907120aa3d0a838c0190022146c43c90709e87044428a80b30e863d0c009925b9aaa46bc01f90d928311afe08885150e8602cc13786bf20ab003c7a1c45f120e4f0a6f5c3cf03d909be3d08363002233a443c826e8d7f044428a87430166241c35f845f27851afe00991af29d6198641f8ece8a2b044405987771bd6145435f866100211afe05981110d7e1f3476646bf9bd602cc08887770d7e004c6eb91af10da50626f5c0b302221ddc330800e8eef117c9ad45158a2a004435fc0b30222198643b8ecc8a2b044405985150f3e3b3c046808f107e46ba28ad4eb07fe36149ad801287ff21dc28a87da82234d7405981110f3a574a1c2c9c71e850b4e048808b06ca0972088d03f022109462e385cb0fb5044608880b325e64ee4128801906c6513481186bf05a602440ef947b110209bc92d866084a34ee408882510c1a181cb29905484a302cc9dc92f302221c1482b83ff01221cc43a0818103be022c3bb888104a2002c3f2880f101a13b425a807b0d9e530460b838518991dde4ae8dea84a3044497983ff0e821cc405993b901161c1412884ed0a1612d403d86cf298230948da8c3b0eee301aa60cfeb17da2ab4503883f1ab74c3c609456f98861fec60343ff8166228c9dc811129fe0ffcb2995e10ea622c47b143ff816604449dc88a32bb253dc1ff8753283a5304af38d5b19ca103c658856f2775356e9dc86b72a3d0ffe48986e91ab64eec1ff856f8ade1b2aa7fd4eb29fe5a1448986e9096a356c1ff86ca85a7004416984131b0a0cb4406851b20e1549e41a80090fa61e02a7fc753283a5a1212ec25d08254bce08880b3012a418c2e385cb0fb6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a5c66b8fd310a232cc64c823722ba20fc3ac864b1262552c1d1945692c7012c91b427f899609fa3a2c35d085a1d123acc713125a31ac4fc8c8d25f61d64176916c92bf17b45b98c37187e2f1c389960718d51cfe02e873e8eab16e4a17474595922d54658473faa422f922c6c30304664d6c3bb887925560ca4192858d0bda2fb45f58b53162e2b4c5e68bf30ff20d544538a91151e392439f84ed0c8e00b4389870f022631ac8e78a31119a40245f8473fa1b21cfc5f84743802e1e7c3f1860d096a4c8a39fd4dd119a28c22c6c05d25562f92292c5ed18b21fbc7bb8a91152e2a3c54c8fc51aea335c7248fa51fb2162c78a918710ca3c748ff8765022a13f40c984bd092a0984411449589fa316454b8cd7152235d43f785ed0f121492119c2330e8a1d0ca908e8e84672d14119805d016612544838f5a8a8f1e744079054892b0174059879d10ea1d143a1873f06520c946c290d9107a20349964233aa4208ca1f5cc59151e392443284fb0bda2a5c66b87ef1a62461c24a854684672c7421582330f0e315402e8705168a1ee439f887d114e2a647d282df151e392454b8cd7152235d45f58be7162e2b4c5f78bed0bda21948c384fd0ea908ce58e8c5508562c7402e8705168a1ee439f887d114e2a647d282df151e39246418a9110ea0c0c5e68963006e2fac5f38ad317de17b48c383551e3a044c08a84fd09f645f466d879513263e5c3ca8c6b06aa2b4c6ba8c57176e515c03e83eb097a257c2c6823292c70174382873f168a1ee443e8963114d2c765f98b450f3a2c7445588a70fca41543ea4b1d88561cfc5f38b45151e39243ce88750e0a21942768b1c8eab433c24a86dd0eaa3c525a2d5212ba512464858491119a28c4687932a89232f6c27d849095534aacae94a5f979a4ab45db49f597824ab45eb4963951e39244328be68d6f2bc45cb4591a10e2fb22a3c8a715323e945478e491e3a04540898c6b12c627d407290790b16135a2a1c5ed114e2a3c724864b0226045478e90e310ca31ac6af89631a5203942808fd920f114de7828a8f18b11496867849589f65152248cbdb1a6254e2239c78b17d910ae02e8be485572044ade427599621adc672426f98122fdc9338c10842f303478a8c1a827704ec5a141a586e62e6a0a9c49502a612420c2cd4d0d99032e5a590d1168d017610b805d034a032c2708f06819709d40c2801500ba0694260859129ee180437686c704de14949b693512942032c05f8cbd210a151c15542758b221d0c0c28745001e21d43dc8015034a0174a7b86ed278e4d4413a8bf32656315437684c118ae52f45488e1711ba002420a82ab176e151c1b980d121090aae62a83db17e6315c46e8415272658245db8a5f08e509d602e86010f3a32f406090850a6e15143ed4185a9ee01740d282750856315427084dd0982164430086ed0d8e09bc0c2818102ea022c06280710f4a2374995841505fa0bfc45182230a860f6c155951b176e11cc5f98a5f914e2a4470b8a5f17da08ec5cf45438c021bb43638c55123e4ed406891b319b9061630082750dda1b1c0d2805d09c2532403887cd030910ae02e84e109ba164430086ed28821e744368c7f297e36146d7854284eb01742c881a50e8a1d0c9e395ff09ba583a0d2c6ed034a164402e94f70c0231fc97886c50d8e15cc6929657155258040388dd70856436c9ca808b28821e941af8247059e09d41158b4504a63bec4278bed17e6387c5f7442b8b220604a2c842a9baf02443dc81849a4b0694692805c8aeb0ed4afd41a58e8a1d0c39f859100ba53dc30086ed23f60ae434385752ac215ec2b981a52c2e03449e3870518aa2fcc5f788a715323e9416f8a8f1c92320c54b8cd71522385c9958c571a7a2fb45e687892c1a2edc8c68be7170a41fc27e904f1e3a13ec8859030834b32f43ce886d01820afc6eb85430a7a06922bac5752bc13d2e75b848e9e230d841c64f078dda585a756c277055535362e084b526512a4e1e88a929a4b1804ad28d2496ab117cb254ac9a96e2b22582c85117dd26360f28e74834b0694756459184de574a2c5c5910b161d8243dc7f917851cbe7d688dc8b5b205c0268554854f00447a541a58f3e1e84046405d842e1bb402e94f70e5e311c62082a70126301461c85db0fe221ec5ef85ad034a18049788d4d2a9e308c5aa84f717920d3c4c6884f2b7e29945358e1714160ae446e852901a21054a3b498d834a16b49788b04854f21ec2d682a703491cbe2d681a50c022634397874f0c021bb429282a683f3043c1dd91cd03f105fe0bf86cc8e5f263439781a50b5a4f7c214806f06ba584423084591d1e21cc2bc8cf92a3d263643d898c9a9b4bc4363851d03aa2112692c60121f5327e2ed82ed06ee1e246ae88490f860c1c76384f5129d320660d95bf18652c1630086c5294e1b1a4c6c5ad034a1804376826f0d8a0a9c29287a511ba10548b888a30696315ca3f487b8b5a06943fad3df0f9b1bb4640472f8b5a06943dc8091054f180437682a725e2553a2f4c793131916b613794f717e61bb446a86ed0e5e53dc39f805d0e0a18042f48b55098231545f78be317ce229c54b8e7d244a34942d645e9834a15d4397873f0e0a0174a7b85e90f9a1a6458247cd834a0174382873f11ea15d42f485730af645c415c80ed01ee558a2f4cbe30dda) (ReplayFast.packedGroup 6 0xf9c10081b7105a50fc9bd8da10cbe15ec2dc8df3020a04740ea803b02fe1a6c9e994bd0d8e4cac2d68a91152e2a3c65888d31c2e3f4c64182e52c5234f45f58bcd066222345f7887d006e0ea41328b85299a2eda416c77718aa02ec812884f2a4213b443e417f8c0e54d43a7882d02fe2a024d5c11d256121f65f7966511111dde119824d017606141f3860704020174a20879d202e11740ed884509da1444a9a8c5711562a5c73e8be50e271c4c5f54185846602ec126860704021ddc30381db03ae06144224777846624042a0c90b2ba50806007820087cf181c9ee82d1085e4b6464883e7205e2a021f3c46119d2004c54040bb80ba2d141f380bb10fa33bc5a283e70466017405d887d0f3a09342a08bf28e7f35d470b95b70c391506a20886d1bf50fae42d962e8343088413840bb84662d141f380bb10e65484aa940bb87d654845a281a110da31541f3873f12be213c4538a911aea377c2f68a8f1c922a5c66b8a9b17d60c0c5e6835516a62fbc5f6896313ce08dc988826519b6433c635884b017506861f38b45046626ac80b873f0342148402e8b45046631544538a971cfa0f9c0629521049a118c9248a5f08862fac5f78bed179a59f41aa8be324221ddc5cf41a1968a1cfc11989ab2a4209341f384632492297c2b981d1264a405c221879d036e54845f58bed179a1fe44538a91151e35d46418e49034242442a08e6c8343068462b454186aa2d4c5698b170bda42441d38cc904a6044c5c287e309da146c29e854110ca20440ad870f173e034412b825b256e18820d0d2352a6a068446e4a5fa952068436649ab846624121f3cb45049a08cc1f38c53240258d423089ab14bd0f9e5a2824d0466314c1f3940108c22c82629c87318a52c865768905280258d44d5c18128f62344045882f135523464ae949287cf2d1463b8873109e0f9c119824d16420f8440e88e10d3a3154453895f15222a5c5478cd71c9231fc23088d11d6531fe119824d16420f8440e88e10d3a240464688d12c6a0604a3d808b0c1e31fa468c2371aea377c2f69217001e004c00891af12c60c0c51b8789262209946378c6b11a22b62646ceb32c6a0604a3d93db011631fe9ee8f891d0d31de1198a5f168a09349d18e8f18a715e467c94d327ba0b4441c43e7849a08cc02e8c5310e60f9cb229635030251ecaf0808b199e3e247f7895c98a708cc126805d14be2414b2285792a792c86a20886d0f3a11849c24b1d997e086413b4af98f161fe44124ac9876a2b224fcc9471d8e24944fc811323990b7617b82dc92c713f44b14ac9869a4ea252fc461120928fe73a888c947300dc0198af9164527e64a78c93022646824fac0d1253d258e387886492bf00dc019802d16451bae45083630dd6023a466c4d10ffe3a2483c822d01a22b523cdc4d120f11d66375944d011d1bae02e91c529721baa3a2cce3033e2ec23a1c83f180512462488a3918091afe415945e8a7f30142688c40892b303463b8c32854f004c153424d80ba0934059887904663b32126c233049a116c942424d849a2fca18fc0172bad09fe2768fce849b1e6c1198095049a1254a9088750e86315413f902508860ca418f83250e8a1afc3ac95030ae623343038233018a229c5478c8317de0d549088b9f12be315c1d38105108a14fc331495fa46a585cb108cb0919b01749748caf0d36046c42247b98d9e187a3a2c8750e891e6e1269521179914fe33d853f05620ab41ed82491962585a3bbcdf30b721d549a385508eb321d4a5589048d7f024435f808c8e8b024404a95668e8708cc24a887526b61e74984471397c63f3c5f6464597723f3c5e1458d97a22f5c5ec8fcf179d1256126827f046612544f6890b17e2093413f8495046627b44859282892b09fc303824d01220254119805d26b621e495583290e86536c42284ed0a2212444538a971cfa4a0c6ad44918ff228fa13fc27f07d754845f3424d87d608cc3a2849518ae22ac54b8cd70922117c812884f012a08cc3dc8607049a1ddc0488d0118aa1f0c27688450cbe4e0c0908815029a053c7b28f59175e20fcb0244918466125413f8be687d708cc3bb849517dd0e8e1aa87a886071c4c590427f80ba18f42c6873f0bda0e8c43e823318aa229c5478e4921c62a446ba8ddf19062a5c66b8e7d1532031418180910d3a124440e88752a422fbc5e68beb16a62fb43c4967d219e0d546988be30eb20da4482844324222e7c1f58713125a285c13f83a7075e258c9e9427f8e261e242f6864502261f1c13f8c6e87d717b45478e4921c62a446ba8ddf07d61b74292475986aa2d4c6ba8ddf0bda2edc62b967318d640c43cd449192be12446888bf0892334042f6863d00ba21f44538a8f1c92438c5488d751bbe2a5c66b8fd3060627d44668d3110a232cc629915d046e20fc3ac8bed0922192a466cbdb119a0d54afb49f5a5f22f5a4afcd010bda18f402e887d114e2a3c72490e3152235d46ef8c83152e335c181895f13ea2dcc5ee8c3f188a2f1cb398d3118d60454223882a93eb17b44538a8f2a42297a4afc9f5186d0e8e119858d0e7e0c0c3dc8745092a2fcc62a83a2892b117c94243a39a0217b44538a91152e2a3c6ba8cd71c92377c87194671a62334c1d18b73187e2f1c4af807d0c96125432343a38bda229c5478e4921c62a446ba8ddf1906)) (q (ReplayFast.packedGroup 6 0x155c2ce8149886a52c40384145828a024c21b8148828b0f440a2867b06ff1794093428b84da0cfc1584149828a0dfc40883d100964ccc0a4839316ea46fc08c81db01164fec247850b05161f7a2eec50f09d317742aa437f86fe0f440a2867b029210dc48584e88a4b1c1c2924a878da21c1c54344e989261174788812686ff0f440a2837f086e0e4a1bfc3d1028a19ec6468c7f086a3a441b0812703b6298c14c837f09d1323644f8e9098ff091463f803b0cf605141e8804b086e3a44450812703b6298c14c837f288d31fe0a283d10bcb0d8474844e98cf6514c1248691028a0524343868d07a2012c21a807116ea06d43678c550eaa17942aa84c109d2005c093809303b6220ca568de327c9179633d868d0bca024c0938c7786c23d1a629d48516eb0254048833f056236dc2474b3587a2012c81685590aae07d42ce8b21886a50dc038437f87a2012c1bf811b0a1a142408e803b1d0a46fa1bfc3d100960dfc1588cbf04321ae613b809501222c821bfc4ed07a20cfc1bf8485091a490499e8255205a315459a868d11420d841ae8e43007e12d428386b91106424c7c88b45885620fc927437f87a2012c59a836106be5824093837f03b607bc2494b3587a23a42590c52115db005c0934a9587820d4c5ba4a8795222a3c54c8d751c923e947968f390ec2130474d4a5f8b7e172c3c14a3f81f60f3c344939702c5283e2f78c3093db10dc6ca487d92263792422c6fb246920b6644862089f3099c4cd899f1242020c2fb870f09f2191a3bbc2271a6d1d766d1922d26611d6647a88f703c11c4e32f86650e8e1d24063803b237e21d459a46eb8dda1bdc5ea870b17ad1afeaaf94068b5b16b455686bf176631243c8917316291afe8b1901f17b634845ce45ad9bfa490c89a8bac8abf05043334543a57a0dca29bd1b506063092277c1bd141d09d6a5295d30abe09d462a870500ba13bc2a18c4289df16b462a8d0100ba006c38284ef22c620fc6098af3166e2dcc61b842b188a31642138b150a6e2a4454b8a8f175e30846ba8fd319ae358c3a0873d07d64c442eb91e3049a094c448844308a20cfc35f8bc7078a0d746f1848f05623a440a88eb68d7f2124425962d128a28fa2d6cc550e0a13bc2a184ef22c61bb462a8705107e4b94376805d178e0ed47c39479299514de62c8537137a2a5c27e84fb19b6376a2afd5d30dd2245c704870509de157c61f954b1a963c8a2afc9170ff2229c5478d631ad6567a13ad5d30abe1c1402e82750fca12443a287f9188630fc7918aad1bfa22ac1dd8b91009616b439e85110cf657d22d6ce5b181e310c61f88c50e0a416460e968d2ab2461c2f684ed072a26d43c387da84eb1c1427782750a87411c61f427580ba1ed42a1873d0e821c1441f842b049a109c22a827511b9150e38288a715222a3c54c8d751ac639247d282df281a567c7918427182630dc61f8c21296a0c542f68f1d022a4cec2d68bc7078e0d745308e910ea603442d290790c3e134436e85428b5b17b494c8af300fa212c64d8a8d130e47922afc6ed0c021c1402e855f09221fe46218c3f1e462ab46fe88ab0776552cb2b8b908abf1c14ae984ef0abe0eec1da8e812b3e3c8c5ca95d5178d157e376805d11522a3c6b194792b3d13be02e940c88573134ad08c4a8693305c1a48c4287cf14fc60a414d97da2e141aa814c854f2e0c5a88bb4849b004c0078011150d08ce5188e6f07490616a948a7a80bb13bc02e417f8bda0ed49f48a91151e35d470b8e49274201f4867896306063b6a0a7c221106d02164078f1680bb017404280b304663b34436814f2566574a0a7c05d010a02cc1198ecd10da241c719824d001e0a9a0a6cbe717e233243c59232810b0214a4140bb83024ca2042c17f017608cc12680850abe2bb46299521249102160c2817f017608cc049824d029a4df44f68085204905360c2817f012602ec3038233029a453402e869b152905360bf80bb029a19eca4e414d846602ec0c28c5500ba181c4538a97151e39f46419471029a110c1f388450cbe04140a781451056517c216835d07190f9e9d184ed0e2505360bf80bb0466061462a88a7152e335c40a93a31a02181c1269025109e1724a3387c5108a197c7b28253029a053c9fe875c830b02ec119817f0a3221140829075121647f42218093049a55bc0c281211e1a388463a8ccf151e32c43788c832aea1afa0c2c6070a32197c4228093023619ec375875882ff08cc05d8607049a08040bf877703b62114276845d18aa0614427887c830b02ec1198607049a08040bf81db030a0f9c80b8777108a14744d5845d18ea2a5c66b8c55269e32c417284ed0d9e06dc31e88e10d3a10ac2d695350f0e297c3e1882c94bf02ec1198607049a08040bf81db030a0f9c80b8777108a14744d5845d18ea2a647d2934f0d9e06dc9e98e0323ee32c48c58a81015610ac0eb869d11c218f427682e50b5a54d4a2180d11b1e17c44168787152e335c62a87c714be58ec42c93a494bf2d9c42c8c6e905b08cc12680bb0c0e08040bf845d0eee2fba2d6d3d318ea2a6470191f71f4a2a5c66b8a911c2e31545f7887d17d6216442d963b179a2fb43c4960d125a291439487611cea46045db442b817608cc303824d040205fc22e842a82ff1ddc0c2823318aa017405d8607204a24044279521049a) (ReplayFast.packedGroup 6 0x244c48a89071d6202440ee827727ae0aa427696771a02333a66ed5ef1e11333ea6586cf17ea458c65986eb203e2ab43d587c318561c2c61a4cb3a0ca2ab455887ab1f4a1f0ca9f4caf901e204c5bacb7518a5328eab88070991b2f5c6708bce98ff4214376915e98a719bc2ff8c5298ef19bc2ff91d522b622f49dc880f079a261c5ba8c53a32233f25bac66f0bfe2d145b0c09303ba39549eb4b459c42048431a8017163b1bfc27249878bfe18dca1480bd002e33f4ad486648fb34a8c69d8fa1017a047c84287512112172c14993f68ea71a2430294fe8e9b49d435cc8491945196e2918349188615bc32d94171875196e52d8c17140e367c5bd8b3f15f6176c299865b1a0a212442588952c5a49ac310465b847608d411e89c71b3e2dec59f8afb10923bbc367916d11ba24f420a8b51008917963408f428ad30d94833454b89e213d4636453b8daa59fa29cc5db13061da40dd81e92292261a015c02b11a9136e6078c290da230ca236c73327dd0cfe48992c08653203c45d4299a47603e4469923509c218ea0abcd0b239505260ee8152818b012c1e8828b02921a1c33d868d018905262ac95250a16500a062c04b07a20a2c01d81571aaa076c0f7815901a2075c0ef845d08ae094c0a4903308860a6444e879f0f3a4ca4849932b281a567c5568d9f1ebe37f406283a5055f229c150c3b510f50a6601d804b07a20a2c0ab8d5503b607bc0ac8149053206c446a42998202030c980415785620abc1a0824e8293012c1e8828b007611ec23e82b1197e3554a9281db0d0e0564127806b0202030c9ba80c10aaa05163ec88a2818b30549678b350c3d00ee29c80c500e200ec1e8804b10224ccc1458c53065203ac349850b09b61552062c03b1022051201dc539018a19ec343868d0d2200ec1e8804b054215142a5853d02ae2c8403880eb02aa4eb435c92b90291055e21b83d102ae3a4492083610d2613a42cd88dc82af04643f2843707a203ac0aa86b90d26055c19f848f065a0c9422a845b212611b43d1883682af03ac35c869302aa046421b83d104ee055c290874b05322acc1c582a90312227c45081e108f643a214cc1190a42424c049888300de1f9414c848f08ae11b42b893e488db10ac8ba88a7107e2a3c61e923f2431055e07586b90d26055421b83d1002615a42748157053211b424744e9913e228425f446d888603ac349801301a21f9421b83d105321264485874b212611b42e68297109e2cd446e86cf0c3e28646ba8d63152223c466742a18a72031434383d100960a841a0833f00e20ca407586b90d26314c26d8f510aaa12dc27488a28a43242c22e849289d30e0cb044329886e00ec1e8804b1d2232ac920836103de13a434942a1886e14e4062867b0d0e1a34348803b07a2012c1588cbf04920914038853b1d2232ac290889f11420d841ae81ef06520234195832320b2511c27682a12126315446e859b107a2d1229dccbf048a0f4402582b1086e03140aa8b7504ed141e075869289d3136c009850709d10ca6062867b0d1a148404a832b0652054c482453980760f4407a81f5195514861e8804b163a0ac20a2c249068232fa062c03b152607bc02583d102be03ac07c85211d2610dc35c8693028a14ec062807104920d0465f8811102614e408c8d110ea114ee284850702a71d3402e8752828b012c1e8803b02be03ac07c85210d721a4c74981450a16054c150c05d05424e0400d837f849258220a9c03b152610dc0a9847d11ad054e01d804b07a2057c07580f90a421ae434984b9096e2d8402583d10076057c07580f90a421ae434985091d262a4c0f7850700260cfc21b8153122a242c849918f1bc6142c25c84b509da32fca3982a90fca0d2c1958323107a532c215924f2b122cd457c91e1188d051602583d10076057c07580f90a421ae43498437018a01c412493ad068232fc4089590818b136c32d85528077051406293b30236047429086b9007614243049383028a31fc1bf8813023203149d9852102361ae401d85091a2210dc08e804b0a7246fc3a8833f122e589229cc0950b7a09dc2a993ad09b601c2290c3d101ea049e0fa902c818b05141e880c504aa03e49cc81ef0c6e595c09385a118ed03160a283d1009603141058127027e179208cc05d003503161bf881328a631fc0a2810507a2012c049811903b607bc0ee902d01a203d40a4806f191a14e429d92e70a4212d46578fe1003232cc6f186cf0fca031459a84370c3e124c50c8d751216358c548909326d2567c667c8a7189d32ce6048c1518220a5c6068c59018a2a3c6058e49192932be0ed85a3029132360ed81490d72553426d855318a7167c9724b358bde17b460c46b9848a0d7c21b947286ff31fc0a2804b06fe024c08e81ef04aa1ae400c92468d7305141e8837f03de40b407a811d18fe012c049922f2c1209241c480710cb7167c46e437f828a0f446298b350cb646fc286837e8cb7051459a8c7f07a2012c19f8cbf0562091435c811b0a12196c32e8a8098a731fc0a283d1009603e407580f5027e3234aa68c530aae14240934c8d803209147418011024e14349224c53aa9a136c21a80710682314a63fc14507a2012c408828b18fe46fc2878b350ab203e407585bf2a0238c40934c7f90220f440259333028a04640ed81ef011640b428580f50ab2))) (q (q (ReplayFast.packedGroup 6 0x290a29cc011001e004c52a87fb0bb62204a008a3713d22ab45578ab11cb63f4c7d282ed1092260c3b085391256399451e86e291b70044007801314aa1fec2ed8881280228dc4f486130bda13448998a4300ba0444a088a510e2247c446488eb155a2ac46cf8a071cb63e9486791790a72471a440c011001e004c01f8d551ae22a7446d86790cfa19d4b26929b242e176c6eb8de50fca37ec4078a5514fa480c268883f110245e412688a106ba280c86c820114a2358cad994109bf7236c6f288b10cea485c008800f002619e4b26867d253635c454e80b3108e17bc3688a5509a2187451189cd11ae3a3c20a843716a2483a6f2cdd715fa3a3a6ebcdd71d1d376e5258d9f2461375e46d86750cfa19e40078011002635c41e983c914f9365672b8b5091b73a3c009800f002241a430388471ae22a7401f91bf0cce236c39a92170da217ac48790e71c3a3fcc94d920f075e0f4c1a68d7d240608ec8d748db8026003c00890690c0e211c01f91bf0cce1c142f58d71153a50443a891f11d1e2464873927b117a4a6c90783d301c2231c8ac88eb14a22ab46cf861f0d9e236a199c3331db135c633785ff20d135ae41f824c9ab71bdc31a4a59802600440078a589a9b231c38d88571fa9293e27b80a9154528fe233846a942b18dc2d08ed48cbb144433344b18226336c3e487c710b645ba195c511248a540400c84b11a261f7c63c832b142908e632e81dd2d09021636885ef14ce46940428ea10f6a18f411c8bff18862e445d585db118e1c2c0218ce1149629245238a07145a358c8bc85310d4e133426285af0a0a27f45088a4e8bb3037c30f42398da217bc533823909a228fc30e8b991aea1c2c8ca4239a34a3a843688a67170e301c5d0870b1a9a1d943b0853b0bb2174c5f183c917c6078c38588c716362d5c56b8239155634e44778bcf08863eda11cc3b703ca1c2c36885ef1aea187430f84cb01aa04c411c8d37155a26941448285066e0cd48d34d37918e34da6a6c70b118e2c6c5ab86d10bde292c5248a471b3e358c30e861f099634de96188ea947f1b442f78e9f09a2176c30e8a1f1aea39f45249179028a2eca0b1c66f079e28fc07c815f02c6245493b4ce5a6ee1f7a66ec77b0f0632ce0d681fc995f034407c861f182d31fe212863498ef2464345966896f30f148f54acd8d822b325bacb6300ba2dea5b0c70b118e23aa5a2c8951f8125663408958967321345fa42c185820fba59ac5ef0fb12c0606c883490432084353499596f2289a3eccc0d092a18723d3cc1b0bda30323a9c7111c6e34bc43245698e36219225cd1b500ba0852239c47317e11196208840b03ae24a210ac215166a30221a2d5ef17990a36848952b0755089659c8c18842b2cd480740fdabde424205ec66f0bfe31dc48389151226089445f82e31ae202f43ec80fd0d9e1bfc37682150f3a1e7c3d08df50c6e553467e870517ea3fac5588fa517c633845f542158cde17fc451821504a21d440ee86650a2e139431b80c12851085633785ff27ae33f428b80c709ca50a20a2c70b19c103f611282e318ee241c33788bf122602f43ec804f1ae224542ff92c91daa45c463f8215049e12b428c84e500da01bc07e8b0101821d440488345028a0ab2127c5ff0cca197c0ee8b44842b0a3410a84e51bea411210ac06d00de03f400a824e823f2d8471040bd8cde08946b882e318ee245448385ff023e4b2431b91fb28521bfc7fa90b5002a005c05e80c12ad233f445184ed01b21c143d3820908c9047e11282e30cde35c463b811f0972346c286890719fa244c27682150ea2076423384e109ba24543a993bb0ad210323a9ccfd0e0a12e468d84ed08c9085638284b909c22454483866f0bfe421463f8741216a169c10a846597ea45fc55687ab0e5e2324232472f97b22a8c5ed4465abde2fbc7f28bec842b3d8c9dd9611243a11aa08fc66f044a35c4171811f210a1bb410a81dd1c41047e11282e30cde35c445f83af18ee1cbc08f87011daa2c04949870111b9047e25c84e10e5e4f5c06c92c51e1a137448a890700e21d4c580811f018e003c5ba88d3243a11923a9cf0d020a241c48a866f0bfe41a407e863511a651146678bf522c626547af8aad0ea63bc25bad2c5020a241c48a85ff002a2c0408f80c7001e48a44518bf50f4e4254847884f132a3d7c55695af0ea7407c375472f820a241c48989150cde17fc38281dd1c4204843a88635012a234c2358f7d17ea45fc5568f5f132912e63378b75130d089663b8813101e0894a1c89150cde17fc25c8ff525923b5407b80ed00e2137c83495d315721cba25cc9071226245433785ff0972199432f811b023a574c3a9800923f51d4e035907b0ea2170c1048cae897301bc48387e51226245433785ff09da40e46d7875323f632cc25c8cdd281912e6a229549097241a266ecd0122c62fb466e8ce51a4b23144638c2c99cb23ac671c84d17d5337655687ab0f86521a667c36326fd32ce337903909da241c3f2891517ea32bc5e68bf119ba2fba657c5ff23d251148344225901e31dc45988130fca244c48a89070cde17fc65792c9130e47ec3678ff511a64bccab8889f044a33f4332870520ba13b481c88351a02532ca0691631965089665792c91fea203c3378813130e31dc45988d32ae2227c12485ff009e089497991fb0fca) (ReplayFast.packedGroup 6 0x554a08920f053e02a490088ab151e358c01c802f14a2290c1a68a991f4a2a5c7e986e30552093400d879d007a50040878711201500f6008800f00262a9490b8155282209e451b89e91aaa181c6968a81007a593438287e51bc2176c18a8a5503ce0bb444688491289006e054920102aa50444558a8f1ac6320c5488e1700260044007801b057e332447894010e0a181c9ee83410f9a0ab215fc4431cd6517444f8478855b0ab454e42a98dc6004c0078011154a485c0aa9411053e02a490088ab151e358c52188c511d61c143888201a802181c100402f815248044558a8f19060d340348d631522277470b80130022003c51b802f1192407c88884491a723b447399091109e271469a8705280231ac9ff8ded135e3acc0e08ee704c60fd47fd82e9058900e690780a9240222ac1a6800f0022004c5488e17007246fc6aa929b057e0f4420a837106e608b406882a90906056215fc0110026003c15f929b07a20a7c52180a924020554a0888ab151e358c01c8d550fea1b8c80f8a5108160d9cafe48818bce582a3fac1550886003c0088013053e290c552921701524804a0888ab151e358c37188f10e0a1c44a00860715011b8e0aa94110a4b003c008801323e10d9e1a082f705510afe94d83d1001e0044009829f14862a9490b80a924020554a0888ab151e358c5488e17113e228415f8367015211e4126827516ba0804a0042bf954a485c054920102aa50440098011001e00e46aa84430a4a223c15f8e99153a11ec15682a902322044116964d1d122952292c8a1002600440078e3711de50043828a8088f3257446e429f954a485c054920102aa50444558a8f1ac6004c008800f118e1c2c8f888ea82ab1b8c0aa41a98da217bc6be4155815248044538d5500ba211c55292170022004c007803f15222a647d281551d6643643fa824d11961a4c907834d146217d42f781a928022a74951964d0bb6017442380110026003c01f8d5521b209344659217241e0d3451885eb0bea5004100870511021d820d4c0110026003c01f91bf0bea17bca008db3153905565488e17015248044bd964d08f205540d4803b053e483c068834d076a280c1b941a991422a3c7248a911aea01744238aa5242e02a490080130022003c94d81ff1f6a01b40d484251e8e2a74918920e88f325ecb268a8f1c922a446ba91bf00ba211c55292170022004c007803f08f24a6c7da94011a362a749188693241d11e68df805d108e2a9490b80a92402004c008800f007200ec54983d102b2483c33d868701a20ed4a008a9d0da224d20aac97b2c9a2a3c7248a9719ae2a4470b8d5500ba211c552921704f202a490080130022003c51b803913d200bc0f18525253600ec1e8920f069a0ed414f80d102aa0dd41b99069045a0bbca00815305523ce464a8d2308f2123427d811319b6240c48e8ee4853f25ec14f964c8a4b2a647d28a8f1c92017442392170022004c007803f237e3ed4a0093831a361c149868a9c853f46fc02e8847154a485c0549201002600440078a3713d200bc01d81f5251a0a7c54e94010da21492501c4151b9125ee02e8847154a485c5488d7500260044007897b153a1b442f7861d09a246ba4bdca8f1c9201744238aa5242e3ceca008a991f4a17fc100870519c222063678d408feb0044009800f007e355486c824d0f162952371c0a914b24802330cfe111bd174669187ef0bea3af427b897b0e3a12c2156c0130022003c01c8d5505620ab41d783c507a208b4907929b069a3daa054c0a91d1d14e67cc883a8a5735dc3e443359cca1c6c89040a981522a9490b43098bea231c38d8fc081530c240548a7d1d6502a64409401061201744238707015259343ab80110026003c01f8039066a57d4348868525362a7474786d1121e36d4660920e866b2204a00830900ba211c38385f5015259343ab8153002600440078a550f120cd434888b125363a3cb218a51119e2bc219ac0130022003c054964d06121d5c483833511aa3a8c6e18e8e866b00fc01c91d91d96154a184c0a92c9a0044007801328221744759885711021d5c0a99411001e004400980a92c9a17442958eb328021c4401f8039066a23ac3f28aad2bea396c348853906111746406803c866b2204a0094110e2202a4b26875702a61ed429588eb155a14e43d583348a732204a0080110026003c01f80390bda17d454e8a430d0a43f4afa452b8026004400788c7118a2324521824d14a21fd405943359102500411b87110022003c0098a3713d223ac72e8aad1cb6192c19a8cdb0f890cd63c491ae86133c7494d40a9910250041848eb30fe20cd4a08871110ae02a4295888f16890cd61848eb30bb62204a00805d108e1c1c79d8e5b14961d843678ede8613004400780130a46220452a830914a61984b4143098022003c009803f14aa355418486e328210c2629c80430022003c0098a550ff6176c4409401146e27a4017871123e23a3c2e8830922f2133c5018aaf15623f4c7d282ed111a260c3b483351c09280e38888eb119240fc52843098e221fec2ed8a031cfa281c6b18a4d14f223c44c182ed1092223464d83088ba3049450185d08a7329f4a08888128021c4429c4a7d80260044007925a91b73554371d0d91ad514e60088013001e236c54e8881280247c429c8b5d11d63b3c46382bf16e2)) (q (ReplayFast.packedGroup 6 0x26444ec8cd7209e446c5c7903317f93a6e10a90c11d363acc75b8b8d0e0e2e2a75bc215206641bc30e84d117f61c1c5fc4eb3842a28646c38d09005240cca624e9b82523a6a74fd2731d3617bc5f44e9b9d36361c5db8e9f00532e345c9802917293a7e5f78be917e21e441a688cb116d00a61a680289d372edc74ccec1170936560e180cd21263a646188c3b179649cc5cc9231144627346ca8b989d33070c81f8ce29d271c2c5f540f181e2022a747c6330c6a138485a842308193a1e1a6956a8dbf1b7c8c34d978c1a365a742c2d92ca93a0e434844b11d93a065f78bf528822fc2737c79322950a7e22e845b053d39b628584dd0aa11be63cf85170cbe1ccc11cc6650472197a07dc0fb0df218d2735cb9910a62e5272ec2512d0939563fc8c289c9b507428c800f0842115c0be8df09c871c2c6064e1f97fa1c2c6034e15988630cc3858c289c13115c2054e0590de37ee438800e864b4d841928de588ae003a6f1c491114d141e44f879f0f42141c748460f8c1e18340454dd78cd2198c288869a9b6742544754d7f83be35fa651d0ad2a1a22aa584c79d001e2c24926408d922a36d2045c08b011910d65568e72811f0f14840843519450236047808d001d367631d86390bfe1a620bac1750d9535b60ce901a801b038411d83b1069a3dac6b6800c995312e46128f951952591a6c9c8c9119e309402e8c189aef2e2c5d28bf918123f1c60e4d7198521ff45d34d6b92224aa21a1c2f5068512ce25980192a0935566a58d389a5f5584a2d86ca99e30d545e94cb7909e1f7c12989429967213c8a74b719a9641923bdccb30ef52db610c8270968b03e454ec6831ab52a066ee8d2f1cc929f69cd965694b308d4001918d06e206648614a559192233c529cbf500ba2fa2528cbe70e2229445258e5b1f5529465f288c717ce1c447948a51156222144754a51970a2f9c3888be50da21d946c389ef1dd23992521c7ff114d0d9e3a4874706cd28fe0198035011128de475831711dd280e407915893d342e448692a11397003c39c930292f7504c9c8495d87922464461491d96862d1c5bb903316ad2396309891325820d3446b8415154a2d444e688e50d163ccc0598bcd17de2fa43c485ef119e226a472caa51226235c20a8b511396361c0708be31226393246dc6751e852346b3289b49167374c41b88390df61e8c2be4845a4ba23fc2e589008c533fd431493c48feb0f246c147cd89a22e1a2c8c85711e103360668d9c82231bb4088447986ba10b42c8424d8bb644ca066c907122a244c1ae842d17d62fd406683cf258e0e340e18be501a22fa4368870b0bde231c1268ce117c637ac8ce8cb6819b245423c8be9019a1d0e3678e4a8b232db496b4479885a24544898beb120e2fd46c98478819b10b448a891317d6241c5fa8b8508f20d7438588c70b2209346708be3019a2aac51686ab0e8605945f3921d147e37c2066c915120e2fd41ae8f2311d623bc2928bf1233a110c4519615101a378c066860329d51d0e5568e5b1f69164648a890717ea231c4898beb0e1610b423c835d0bd622542fa8be7017a228c0268b9f0b2214945568ab10f563e942b58be70dc62fbc8ce8f648dc719bc288880d1f421a4e84495f48a4b3c8c4758bf10f3a467223ccbed06ba070c5f28be90da21c2c2f7820117c611e43b085cf0a4a28642c5cd6313d607ca292c61d0c3e1304068838d00be22cc45a855a88f317bc368824d86ba29245238a2d1ac607ca100c6d1030b338470a8efe807f442425b87de8037243c95093070152117476240138e6a0612008c74317fd003e8d7801b282200440078013007e0d9c46d8eb28037006c90180a92402004c008800f1d1e1a4c90790a9151e358c2928201203e2942100c00f002600447478693241e006c9018a55047602a4900880106ce3acc1008ecf049a14948548a8f1ac62a4470b83bf146e27a41f080a511da23ac22187050152480455288d108f2485a179c37506e206641798066814b223c4498d9919be0dd40cc82f301490806292801b240602a4900800f002600447478693241e42a45478d63118a23ac3828aa5242e1c4438582008907162c30e43679d1e0a7e14f94110036480c05492010fee004c008800f0d26483c1df88ad152e2a3c66b8c8306ce223c4498f6511ca330a1b3c0a92402006c90187f7001e004c0088693241e0efc4568a8f1ac62a4414f9411069a0d9c90b86e3090623aa371c29f10ae5042241c705053e504400d9203015248043fb80130022003c49987110403080452144799266211a1b3c9171b862a7452a87892c390afe72988670b661f22156c899112a1fdc7b288e924210a7e00d9203015248043fb82ad115a0a7c54842ad8036480c05483b924010a7e70b80130022003c52a80a92402006c901829f241e0efc1a6823b06e2105446b890b1d1d0a7e0098011001e0a7a154c9091ba6211446b429f8d263a3a12cc909258105561dc8a8f1906097c8488445088e0d547248d23222a2c6201eca8f1906097c1dc8a9719ae1fdc3e2889707520e940e387930f9209647248dd519e2043c089917d19263c04851403987f220e2017c5f50e36064432384a30ac9006e747800f0026004434980a92402483c1da920f154a485c0aa941100260044007829f007200bc52884270026003c0088aa5242e) (ReplayFast.packedGroup 6 0x10040148c13172a2f1c0d4c34d035110065c68c2b18162fec5df8401174d00a64658029178a2e6c4a9903f265500a64658029069a4172014c8cb0da200a480d8791069a33d2014ca191446361c4f589cd005244fc7b5816508264caa812c90f1202117422d800f260e590c2ff8abf0356181c2f58f89265634044c98a19204a4d2c7519471246251b2812d025182533d6518899314ca28647b295c916fe48c45d34abf921e182c59c90b923e619d439a8abf262e33d20d5c90f0c0e17ac61a8c271782487c1a6906706ce4a840d58c3712a62ea2833c90f12020a7c9838cd28cb7196c60b505d9746304c4a98c10a0b32f14823cb9b12a62f1a2dec70b0b7941169af8bb6a0634b844838210a04b2e546169231178d406e5c98c2b186a447c5e2501784d634b21b0c361283a3392807c79d1eb632ec0ef906b02a5402e1a789b6a00f30f48038c008df71bec6c6500991ae3eb47785007978a2eb47e38b929c87390c6054ff9985617bc6084fef97f617bc5fb4fe5985217bc6074fe3974e17bc5d14fd5971217bc5c6424f8cbe199412781dd1c4218da7e5cc250bea30c26eccdd9182d3f0e6808f8914613b7676e80b29f83003411d81a917f93ede6148bfb174e2efc5c6800d181535de6bb8bbc9f472f745d783ff17293e6611d81a8819f033c04542a7854e2f420a6c14d17993e5e8ef8bc29f2b23fc0ef88fc9f232f841a78bca9f134f445ee88cf1859283e5078c16834b4cac5f78cc30349136633c880d0a2213642e582388147243c05141a386ba10b456a8411017e068c23c47d3921a1cd447e87d30ccd3dee9c8806d035a4cd2759d2a91c6a3dec7594f7d92023dee22e800e9c5342ec7148de08f0b07ec34687848f9b1f345c44ce599ca1f6a410ca49145a20824c6c765131a1d827b8cfe11c953d3e5de90c10e2201745e543ff821e0edc78e8f4f2221088e11183fe9ec70f5457e4f59821e0cd27a8c7071f853cfe33a8eca9e2341b459c4f09a0d6003a783c0f524113c1634995f50cbe199c04993889e031c2c8964efb87923f8a778c8d5224a235a774c35f06c2022a773cfe11ba53b963858f2281df03bc045473b886e4a9a39cc7390e7525ee89793d50cea1cd40098ec51c6a25ea76fc0ff07193b3e2e5815299eb33d4333425d84ba2352765c90d117136b67a78fb485c7203c17144bb803212ec9b4473b8e76003a1b2c365011535b648c8bf486f33afc5488e171aea03841e087f910960de483c8dad113235b21bcc0e1078246343d88a9506f2067492a4eb78f121e3c1334e278cf22ce43314e2386ba10426cac89d195320dc2e2883a944b21bc5124b398c161824045484d87aa360a32dc6d1186114967118f3a8423084460b88130d0a427445c4211a45657e43099015102614945e58211187630c484986d117ea24548198ca88a4b204c1e680cd202a2f84612909d065240cc4618c4917321a1434584b90166424c8778c430f122bc2108c9130d1622e205cc7890996134c01287ab0bde231c71d8857154626d4b0688eb04222aac516913f0d4e02e42d78925142620fc2b24103819a40fc5db8103207e2faa1b5c36b0c4507b650c861e8207070c81f8be903861b3c81f825d03da3adc081890717ea21342f788c71d3228646ba8d63149233845f188eb2b5e149442783e282073adc0f681c304ba241c81f86cf07ae0cec33e83111672070c0818c070cb63e8a081cbe90c7a231c08195ae93ef30040c28c3c820717bc4638aab145a1a9c5588fa5155a1eac6708b1b15ae2ffc6008789154648544da85af09460d4c08141ed83860974483903f019a1b3c0f68be5212625820f6d03f019a2edc1eb89f71b2a07b40e1825d120e424c81f86cf1c4e2faa751c83f1851389e5f18ce1148e358c41f8f23188536560e1825d120e40fc3678be52006424c6ca446b8822102c0eb846a9b2b2f9c5f58be31f862fba528c857241527de81f8be5038640fc5f481c30d9e40fc12e8907042a2fac84989f7144e29245f3864b0eca04140f18f710ad527de81f8be7145a35d41a683e103861b3c81f825d120e08545f590931bbe3cb465c962d162e2fd45f888c714621a9c3c3855d0b0e20d4427833517da045426889f692c32f9c5db8cc117090a4e5f68be304022fa212eceb71b2a40fc0e186cf04ba0a4c819927312c22f8c52884d11c4e5122528cc1d1f8630f24b0cc3518362ff47a98c3285273adc6ca903f038603343678ecb052516f67608d75149215aa149ceb71b2a40fc0668b851dbe2f9a12eceb7207e070c06686cf101e0ca445c83d71d9e1a545288ee5052623fc48093c310ee054c0ec825d06c60ffe7dd944c84bb0b4c12e879f0a16228487489608527118422f800f284a38cc2e385bd07fe0a4c75185549dcb203c4368cbb0a8e1e747ad81df1c5527de5168a31227e12840b7897d13ee249490a84d69dbf37dc5db4edb9782306c79f8b8e94a3070c5fa8be914a22f0460d8027171d3b3e0e1832907ae3adc6ca903f019a1b3c765d2e117d22f8c5db8beb170a376e6ed8ce09d8b38d481a8eb39c6a3aca75bd03f17c93ace48093c31d3f1d240074e9b97ee302c6068c09042a3cac7c18ebc9b2b40fc5f28705207e070c06686cf1b2a23f4480832d08861184007887710e63a7c10a8e9b184e487c5e08c35186e306c1a687911136)))) (q (q (q (ReplayFast.packedGroup 6 0x228a64fc7e9193d32d6b068d72896304542584971a30225c20a5c14b19691c4e02e8712a0b718f482d4acd80ba2b3247dc36911f53b4e02e8ed29bc722946f14e398f1238e2304c60920cd34be4508d2e9d072324741431f8c120c7a169c17d05a5351e59c95688633180418c4c5d86be317237cc6090df129f63008a7c87d71f9c1f5463f90da351a302c63f0c1d040602e90b681e7180c080408b81e6022a0bbc177011505f60be808a81d303a404540ed81da022a075c0eb0115060e0c1808a8183030404540c7818e022a061c0c301150406302808a817f02fc04540ab8156022a00bc0170201062600b8188830f005c0c34123802e048a00ac015030d048600a8120a0eb143433d8666904746ac1a68e6f1045055646781548e3b1c74876507391d656c4a7a507197d241a62f78be4a0cf422c32f505d921e4a8447e890110e6117405440c98192048a82dd4630c963af48915055970a0edc5cf49cb921a4094230845f13954096486890111fe21d439c4b2d965a414c045501b8e1630aa807c8571ec93f7eaf385149c5741547154fd7820a2a4a738cadb1ce2377a65ac5ed196a22aa7e7c5ed1bd10d961b183649c57003c4378e2a88db19cc236447983623fd437680f305ee11e27e3c80126853ee622789c511e126164328f2d0eca1d847ec81e90b5226147ff85009f531b3ca3c419d832a06743b246ef9232439a18cc0f70dde18d20b1c051063217fc0b18a669ef755249cd4f49869a1e241d887ed22ad09ce12f83b10fda468a10cc21904e53b16048846a9c632aac4774cd5aa62403a461c691101a230a3bcc68911791366406918909b2046e08d93fa82c70f3c33e92df02c61de466a4cb7901a144465b8e309b0b077c6c24eb381f24992750c89f1f52538274cc68907ae0c4226cc4d91c61390e44f836186be0d82689d4d72b3531761e68c5c93bf145c6894389835e0bfc1c484408223277c02e94cb022213aca054e2f978e23145e5432987ae0ca26edc8cb17e10b6e6108b951b5a0b6a6c0cfb90ed1277e7c4903f13be2fc26bec9070e99349681f8be893bf3e2481f88cb17d125ee801966a8e9b427c46a45bd9a4a31344658c30852717ac30385ff002600a4a8b890717ca0a4c7508bcb0cb62ecc60b8c0715f62cfc5bd834918860ec411d8d811452038c06d874c858f0b646ca40298026545c009867d005249c44898bea805300a41638bb70b7a2ecc8ac833f173916f65db834d058e004c33e8913117a0ebc46d87e5167208142ff860715a62c5c5a98be517c62fa45fa8bed09a208ec96088d7179a105495d8f49109621244ef878d21ba3fea163c91311b625ec40c42698e6a23f2014cbeb2a2e004e2ff85eb005209a41638b8f181a2ff45e08013186a16f45d48fc7186516f61e98652802717fc01482c7181a2f045c780e1002630ec90d82690bd6303424a8c330c421e2450c8993207e5902163c0130bfe0b1c60b8b390c0e16f46188b99246235d45248c070bb6196c134876b1bb638bc6be8c489c5f079c60b9231143e39f47e98a23180e176c5bd8b3f15f6081482d82ed18860d2481f88491f9e1ae42998be109e2324c09690dd1589376e00982c71732181c2ff865b182e16f461892311aea292460385db0ed6079c3b0870d0e122dec59f8afb1afa312442d894f0d72310a6bec2c704d2004c2ff85eb122a19566e2948e858f181c2ff826900520b1c32a884f19ce1dec60588c71c8617ac44e9533149228b47eb46559816231c721877b1c5e54ca163c6070bfe004c2de826900520b1c5c686550ef71b3c92846558c0e2fec2ed8b63164e2b8c2f58ec11432287c6ba8d091fa629243b0876b0e2e1c540f38655174e0f4c3298e1518561f9c42b8e3b0d72432444646559f8e30a2305c85f05d90b1e2f58b390c0e17fc00985bd04d200a4305870b0da2231c10286550ef62c1c5a18ac316fe33842ed8a4b149229346cf8a2d1fa658b430e8cb90d4e131426680071926285c1638ec68ef71c2c3688dda8cab231c368870b170e48c450c8d751ac629242ea8f23191a5854601460b8e161b4446385ff0bd622741e98ca71432358c4f586a70aba182c329cb3919ee1954188460b8e16231c4758fdf0bad16f65df8bbb17722f2c385820117850b1e404884305da21742b2426984d22eda149cbe90e160a4a14ec70b040109a62ff801304d2181c2f58bf517ca2e145f486d10b7909a60148bea84570d346be4029954a236c01487330e6e003c33a8b39114222743bd8269122622f414e822b058e5572014c6530cea182c30489130052199caf881208ca7236c33a880f0ca51dee33a865387b2244c45e451d94be16fc3bd41ab835607f60e8939083574e447bd81fc805314742dd809319b9004e30480290356194c4838e990cea004c39a938d264a4974add4e9980522ce432989071d3233a498395d29d3317fc014860719eb241c8044ca78c3e187407087cd17212da674c8be48ca7194c3a38ca68ca7329c0148b39114222743298749001e241c47f88b9117a41cc14e83d8880321cc43a800e8357241c01481ab07b222f433a95151d8a334c30385ff0eae40220d5cb39101e2da467b4029921e3acc55f890f0bfe181c59c88a10bd622740d590250e0a194c3a4874711723fcc00787e5075e0f4c950845b11fe213c1939073045a) (ReplayFast.packedGroup 6 0x1db40a6890d1d9622f468187e5075e0f4c5c88931175629ec8688c1d187a3404087825f0c223d920cdcbed00ba30a44aa876d17860534486844308b2116c22e932b0e72003c82e89c914be172443b85bf0f2e07ec7b78d011722066c60e49c997da116c39c8ecc92ab044446789cb123d1e5e02e8c291fca17d45288c1c8edb053493c8bec829b21f40a6419b8766341a0a6c33f033654c43b6844311c219d434084b90d161a3c486805d1b124cac088800d114a1e5c6e2904502991e5e7db8797076e0ecc5cd47979aee043c6bc8cc91a0e27444eb8f970f161e5c6ba8e171392303c5b58b2f17563b0c7688e8712aa1b5c3af4d89833654c4347946e83370cfc00688e10cea1a0425c868b0d1e1d5c0cd8bf918122e2c60f8d9310fa2ef40708ea513d31e242688d892015066e33a833f001a238434084b90d161a3c02e819b17fe30f45c884f706aa3b645138fc313d22fb2722cbfb119e43d20cdc6750eda110c340868b0d1e243402e819b180230445c984d11c8a2744827887d178939166088d751bce51220cdc05d0cea1a3c345868111c212e419f800d121a1d5c3f3878921f6416c382835521fa382c5188e45119e23f45b18bfb1816213c0cd50fd921a19d4340868f0d16238425c90fb20b61c143b6844313a2299487e8b87209e21f45dc50fd9e3656fa87dc789144e0cfc00688e10cea1a0425c805d06aa28c47e188cf13d22fa2876c3b1076e2e02874c4d1187d439e5c680e11815436e1aa800c8edb24343b68900a1a32434864d3c30e722402861c68b10263b2a53bca77241526be4d789baa1833a7c96289ab001d3ace1e58eb29d3f1d1c74f4c698bea31a26e8c34d1ba22d4240fc81f187d36de6db87e09f071d0439e800e9ec70f548c24f059ec239ca729c6f51da9318e4ff8664823727fc332865f023a046c72e49ff913a318c59c49db8e4a4bfa48cd537136e13444f78867a0de35a2413c6a7104e28c2416c82d03aa0052416d59903aa061a2ddca8f1c922a4451685f5005e47bc00291ba8b2b394c43389fe86cf13443ff889519be08ec11e823522c224ec76385950b1e189429980e100890a7e5da800d17be4cacaa0427d876a0d3404b4207853e0d9c48041bf9e2a187465c92568373244c897400d979a00344168bd10bde4d745ea400d905a2f440dc800d101a2f3c5ec84d11f0618740df8aa517ad06fe0dc800d101a20b45e88a1f29b235d45248e7d179e2f64268880f173a1f947c185db19c245e43828b8320ba2f84388951717a500365e6800d0b7636d2006c82d17a23d8c5c1800d17a654aca4c8f8303721ed45a78b13176a4cac07083b31d8628645118c831c9225dc4e68089239a468409c81bf1d0e081c6af827d13b500365e68f6303720034188c679234a144448c8f05009a0f4c188400d97b22f347b18b83105a2f445e7808d176a00345ce90b787a62bf27b1cf63179942a63478f42a1471c147d04dbf8d0236fa843ce991bd6058a2ddc915179903ee34092790bfe4b2407d92210b3a16ea819c68926313e4e3428f329f071dec5e64f519dd2228a6e3c68f1cd11c8e3918dc69b4b330c44b8f6499eb1b447a84ac59f063cea528c90d0e6a369491693d6837306e4416d3c1179902e638586d10bde1f9c5288aad1b3e02e430e41b981662f5467a8be1212a3e4c5ec8bd1170606e443e8bdb0bde1e245a78b13176a4cac81980e1136a264c44d86d9155a28644e18e87105a55dc08386a3158940ce8198bb483db264c0f641b997ae1c2c5ed8789159e2c4c0dc9576a0674cac45b41b98e161b442f78aad15562ac40dc8a2d15b23e944be913f2d02422c0b74f93816633d45e88bdb1f262f3267acbd92cf640cc8438bb519ea006c82e8bd30e0a428c5c1884d8d222132851cbd1120e37da67ac0b3123e33d2843c9ed179940ce0598bd517b22f6c5e789072066379c4838bd109a217bc30e883f1446235c5ee89cd082a428c5eb908717a6006c5e650a390fa0a9a819cbcf01662f545e88bd917b642845eb908720662f4a850c90d2cd5421e3688ceaa06747e45e64f9397aa17bc5ec83d517c242548198bcf1f262f4c33e8d82a0672f845ec87890fce215c48a8d0f20664cac6d58b9c9f271c6c3c487eb10ae3e4a842c689117d0e26344831907ae354437691fb210a3d741c4844100120bf4159804b22e1316e62d80b28f7f225c3df83a89f1308d484092149edf4d249c54e8da10e3e22459c8d700ba3b9c17c92bf116537e644885952625150e44980e30a8500ae464802b17ae247e5528bcc80574254376860111922384a6588a50eae247c01582b91b3355842b986ed1bf100ae37688a50056237446a800921422ed47468415123636646c68485045a138402782b329d1247e3ab90950dda180447094cb112222947b78639123e18d42608bcf0ce2201485d85db17a62a5c5478a990e2239f47248fa51bc214cc32581e3008204140ac90a191ba2354240891a9edf1bb430095610ae637e6a4d96708ee739246b18303112226722abc57101550cae33c8df9009a46947b7880d0a22155c782832b0ee617fc998509f9936251c63591932399423e38b8ae90ec9422e38b92eaa10f0174a65508386a6036c1ba50819122225444c9126a0f71e7c3d0954c8bc70774a0445bb8bc616ec3998526a0cf241c47f4d7381e6)) (q (ReplayFast.packedGroup 6 0x30846e083111f82466226dc5ef0e36009c7d186cf09d509be021891511c2458c57e83d51b8a3c4c25885e522b6424c61085f50eb9010e13791630dae010c8bd8f130962203c42984db18421c6c610891521ae1d7681f8fa289b709bc8bd86d70086458c2ff84da8daf3c4c13784b122c617ac2f785f519ce1d74610917b09b719bc406880f2a2e1fd4127959b0a2e1f3caa344b190a630b2021c26f0086238426d91db019a436a021c26f19ce23848b18d0b101a3c4c08884db23b612c43ae8b3715e62dcc6168c03172a13440218d751462212c310878d0f1e0354492861d01be1b5c4a3404384de458c4078baf101a300c2588b950086238468584d10fca28146de475d90a609ba258c26f22f609bc8b1880d10a6300c7898c2d0252238468589152b8a12c486f44db86d2136c137885322c6203cacd44dba07e45ec13744b18d8644e4899426f9e26213c3978017120e3b348338f9509b621e40a984b1188a30ac60f85f504de49743a6877f107e1d72137c4db10f212c460f8f13185617d43978017186a311442789071f2a3b340a985a520ce110c38287e5022240fc4f6800d25224cac3cc8a27145628bc5168cd713b2413c5c9884d21ae09bc36888268f333c4c61585f5188a21545998b6f15de04447da8b93109a435c377881f192a0c0c86586d10226253c63589210f324ab44da953714320af4266962d225512c643c84db109e1cbc7668705002e20844f69291096233b442889d7184227bc7898c2d0bea3af47da8c03109a2e52258c72f09b6208481f800d10a20d5443c8c211e2630b42fa8b7315e62cdc00b8ced109e241c7ca8ecd02a6169483384430e0a1f94088904f172a213437784f71e76286c2f48a2b0f7a335c25883ac90f3136c427872f20ce3b3442dce9f08b620865828bf0903f58f460844db909e1cbc76684db15523a7a26dc80d09b600423c1d6671f69136e3978017109e241c7ca8ecd02a6136c06689ed1089136e78994210e5e213c83389071f2a3b34382801702a616944b985f502223c4c66987830886208461f8b6b165e2bac4988bc310aa207c5f6903f21ae003426d8c0f255a26dc4da82bd2a6e28644f792bd082e13341818a8490431cbc42789071f2a3b3400b8153012a25cc2fa8f1319a61e0c2e3883f178e20843c3800b29463eec53a8bf09043213c3978ecd0e0a241c088961f149644623c1c72f109e419c4838f951d9a203c00b815312e61e0c66987d3909e419c2218f1305b620fc6148b911b5a53e216dcbc7175e30b41d8834d05b51e5e2fa83b3069a341a3c1c095120e3cc446b477f909e3b3438280171e2604443778ced0bb61db46228c2b183e304479486d110411db6428963d185a33d4610475d901a30f44288c3e8e5f313441f8d0a8dfb1a0493c46f5a2e63122377cc0110a2300a2efc681208222fa2dfca97151e335c6b18ef3203e1cba2b3cc3b0d86407a004c79d20463ba41b0857b0a2e0024274454d8a9a487436386cb0b86003a2a6c18119a114761e38b2889c71c1c3888a52893f17d4412447f918e217438f8f8688eb1fc47a041ab8f3a1d3c596419b91fa23fc22f8e9e81f7244c2ff819b0cea03ec99886650e6e06ac7108e5288db4c645ac8d4681f7456c07d85ff0cea3a7207dc675117a456c0cd80fb09c636bc036944f0b3a488423f88de81f719d48ad80fb0bfe066c4c38b310f9e145c5ac80c1114503ee2ff819b0cea244c8ad88bd01f60f3437a8819035607f63e785171ea106ae2ff86752662199439b81a59c423c8427286368337066c33a89131cd1066e37788db122659ac0cd833f176e280c006419b8dde005c5fa41878f3a551a0adc1af081d053600b800d2b5a2fd20a3c85b0acd005e00b85bf029a24340a3887910ee434439c800f012607f20a3c90d028e2404486814d117a3b2c00b85bf214220641e981ab012614720a3c0170e7224340a688bd1d9620641e985bf10ea574a061c18706c9005e06185bf002e1ce443a95d10335030e48688d7005310e477340178b7e0534486801720ba22f4799890108ea177c94e40178b7e11b41968443028e00a40a6890d11c23b2c45e8f3321860ebc43e833f001a235c23183d9082a07443bf87830dfa1bdc2a684b902b6034400b849f0182030c451878714aa4cac518899313a2270c0d2446d921a24020a3c5bf121a051c48081cf865a54ea0a3c5bf029a243404985df14be33740a388bc805316fc0a6890d0e6a22f401481cf012614342ef846d14be197c0a38abf19b9073e01487351e7e24340e78da31c4e240455f8ce9271d073e0148f3f101a16fc0e7800f065a4f520e7c87f03b64092014c90d029a16fc79f8735005221e443b87d3039e003a014c90d029a3cfc45e87350eae20641e680290eb916fe43e85bf0eda2fbc2df8797029a3b2c48688b311791db63cb890d029a22f476585bf0eda22ce1e988188edb066c3cb890d029a1db42df861100ba22cc4bd89030e6a2544699821492a300343c48a5517c62e144db89ef12a22f9a481c90324ba06aa459c797029a3b2c2df88188f2f24343b685bf0c22017447090c320ce4afc47e8f95001e1cd422d879711aa1bdc25c8fc314ca44dc5f74797921a22ca3b6c90d2656184647f88fd08be1ce22dfd5310336243447e87391ad657420cdc19b20ce213c0cd902517da) (ReplayFast.packedGroup 6 0x176c40e88d51892286450f8a231b3e040c3c48c9d09e213d44f58e7d139a2f845148849109614cc87789ed11ae2f2c7c8841501c208d41b990dd026a04bc4a686af12ae2bfa491c57b00f62c2247ec78918391ce659d8af718d9116e47f88fd08b61ce2486c839056a3c9c1f742519eb641741288d8492070da4876920491b70eccae58d3891671c445af488b80ba2c9a43cc9171b8516be25086a710ca161c25485af09af135c4f9850090b7229c5488d7519723f14b16925490ab137498c86368f03060c2084729a46a0e2c1c883af01a2397c455470f8302333228ec1c30eae3ea21e1c5d30e121d821accfcd2515072620c922681bf20fc62688491096313c3fc88a71532380c5478c83152235d45fa8c3b086e235c46e86cf06b2305c0e483c301a21474507861d01be325c7488a3106ba43bc5f040df96f62bec59f83c708ee2e647868c7d01be03545f0925521de0d6a28ec0d1114e2a446ba843711ba1b3c0828c17151e39246418e0b16f62bec59f870f184a14dc7969187005a147426084ed17321e041e38ee91d211c3e21b88dd0de232c437980d1020a1c3c3d9822d2ada2b549f68f832642365a387c0d116f62bec59f84c126ce3ba49f6838d1e8e091c1d783c717663b4c0558b9917c2037c1aa925504ae0ea21e1c83f189a10dc46e86cf020a305c4258b7b15f62cfc312861f1f9a130425c85f3141e4d9c3798cb10de23ba41e1838d1e8e0ebc1e38bb307522e6412b813703ce49521e1d54d2c92091c42a41c9982e10dc46e86cf1092212c62787f9114e2a647d28a8f1c92320c54b8cd71baa2a446ba8c3b15f62cfc0e487610eca222c44283c302525a041dd898d0e1e2ecc1e2966d192e283c8e6812b0c3d1c3e12d8287050604c494443c3982e2dec57d8b99078e00ec64b8bb307723d942778c4921ca064c30f85eb231212e20e4c83f189a10dc46e86cf1aea313c3fc870503922e641e3803b078612e48498caf07260e3451d8c911dd10f0e33d866709da144477941c98e0a20fc626843711ba1b3c424884b1aea313c61d812907760f0c61886052cda2ecc38785370392072c6eb83ab04be3122387c1290e0a305c424884b189e1fe461d8b7b15f62cfc28e8c251bae312477983eb0b6624b452287288a3b0eec6ba8f151e5a1c3c08780df0996427a1e1c1290e0a305c62787f918762dec57d8b3f0d3a17bc384870d2126187430f84cb01be035492a8cb5040a312459c8dd686b32fd421b88dd189e1fe44538a8f19062a5c66b8c3b1aa21bfc618851d0cda4ecc5cc83590e0a1c347d0943b1892023c5d983c310b6199c2768ef290b72dec59f8105162a097c1d483ab06aa114a1acd3b3173210dc6a88c3111ba1b3c4258c4f0ff2229c54c8fa5151e320c54b8cd7152228b45bd8afb167e1d9429d81e50d7226344bc885b020a0eec8e6889306b20d540b788990d55216e69d83eb1891147661886cf15323e945478e49187630948498fcb192a1d9408281e32c8e1a1c28e4855878e0e4c1c580f9195e228477484b9141e4d9c284867b04ea197a413c4552b2a15ccb18482180f6054c362435b8f1e0d6c4c941b39aea32b2033c84b00cd05d630781b3035e05d42bd80ce903f2e9c5df81eb17a91f8607686368fa700643d2826e8a9b183c0c186cb2cf215323e7cbe71d563eaa3dec92311d51e66345895c8f2f0d145cf8bef233a445a397d4170e5e530c81f8bf48f070d94451477fa2ca3ba2397c9ed17e91b5e30186350c6603dc9db46579ef62b3232acc17184a301c61d85db26ba310c8998c30834b17fc33793d70cca07740d245e59e922992275c0ed0c690b6e0eb801484df20dc41d85c50af9097600b90ef123e244c3a6410d94ee2232084d5ad0019028e086810918d9010e32b826f0146005c16d80431e263f2c85489130bca06e412e808d0ca90976051801704de2fd2051c84f00860b6c32b80a30dae3b342759067120e1a140ef8153012a09449cf87a104e24a9412e884487f7265443241119d9a361483340a3909e0b6c05183fb0086195c02e81111d9a419c483844303be054c04a85c704a221143f087870f42033413883290e5d1db62fa8be68e5f1cbc4b98b8517d21e0c5db472f9836309c5e08797171d0fee1378bf5014709bc021865701461cbc48783fb2309028e02190b700861bbc051475d8b8e3b3237ac08b07191bbe1ea9084814751bc32b826f00861bbc051808d1795028e427811100ba028c1e4800d177a3e5c5df8bc11e9e17d457846ef86d209bc669940d0cae1f4c4b9465785b6010c137884f0cae503236bc26f2819195e27589071d9a419c7ca8e350cae36da275c90711710b6e137884f0dea3b34833885b0dae13ac428826f0dea213c83384430086241c45d801719da0174410808d07a60b6a36bc4eb04de1bd402189071172005c676805d0cfa1a24348876d0ddd13ae13786f5109e3b343828043120e22e400b8ced00ba04446228c2b09d6399c34486912522207c7fc86ef069a1b446708a4b22ce2922275c26f0dea010c483884f1176005c67688211726017461583af20ce110c766808d0146116c1e9932b1d3e2eb460f8dad220d0f261e4918489b728647248e6486231e7c3d0808a84df45ec78984b110a6458c4708043122a2bf40468dc5075e0f548ed8baf1cd60d341378ce709b6))) (q (q (ReplayFast.packedGroup 6 0x2a145ad8b630cea2d5c14e8b6681df02345a3809b16ee203c0778afd16a503be0468b4701362ddc1e98b528137015402b807300ea01dc0298a850ff2026a065cb391c9a19a204dc6e500aa015c039807500ee014c54288a915323e945478c831ac62a5c66b856f109e20fc5b9828116de0a1c5a986e50136094c5bd9129169e213c3ce8837106a03bc06588e9154a0b7a065c6e50136094c5bd9129169e109c3ce808d168e09ac1d2889306960d34477840d1696032c55290571672424a077c2d10f3a026c0468b4704d6094c3728443064a100c1d285772cde15b41a6829500e22d2c0778e90850f026c0468b4704da094c3728287088642445a98459169d0a1e04d88ff120a2424a15890d16cd0a0602a805700e601d403b8053150a15bc427809b04a61ed471d8b7b141220dc3d292b911fe242c5a9409b81362d9c5a98879050e2d5c5ad82bb16d504ee47788f111261f0201fc89d007d026e41382810e0a1b944558a971cfa2a647018b6b16be0a1c5ab86e50136027405087ff057614c45ad84ed0a4e1094338813b0cd124364138b5e850f0a1c4278b6b0adf1b943fc8c5f1aae4572143c08d168e15bc5b7881100ee01d4039805700a601543ee8a850f3a0a1a2b7cb530dca027c050856f169e1fbc6308a971fa62234427885716f6116448588fe8adf25542b78415121a36324aac90b12aa2dea486ccff06aa1b943f78c6115222a5c4ee8fd322ba213c42b885116f62dd45b988cf121915be2b786e511922b1a4aac6e5013e02844aa495d820a20aa4abc4212a11255642b87ef1ab231824a8cb670e0e0b7a459ccff2775209e39782818dca0a02397c7070e222dd2387c24516710aee372809b014213443ff82bb11590fe632a83f88dcb2d4c3728b6700ee01d40398057013a014c0508055076a2d2c21b88dd150a1b3c7d390ac8dcb2a945a946559692091407943f981f22d2412493f2829b0d04ac6408d829a2ddc039807500aa01dc0298057011a43c43fb88a7029a2ddc1dc8a971baa01cc03a805500ee014c02b808d21e205345bb87f70ca904ee082813a867f2d8c9ae8b52829b0cfc5bd890700ba0534372884f0086419c38788d71de201bc67f883907f24d8a387c33f16f64f1c5a946e580e601d402a807700a6015c04690f10fe6457453c87ab1ece2a1219fc33f16d514b638585d6867f01cc03a805500ee014c02b808d21e2215c3f9915d14f21eac7b3414d829a21f45a5414d84f20da419f8aa5029913de039807500aa01dc029805721e213dc04f809b0142005c5bd885722ba043453c8b63140e02cc87f84c10a59195604f809b2c2515be6e48b7a8a17137431944f5914e1b442f78eb8811b023402a805700e601d403b8053150a015403b805700ea014c0398287907e2a3209ec1051a75032e20582d7030233bc007408d96d604f40658b7716a62bf49e08aa526ba02341d783d516b62d9c5b18b4b16860d347cc40cb8ffa09e45a982870a1622a454b8dd5019613d446b450b877e343c5a5428787722d4c48b8b670ffa09e44548a97153237547d280cb09ea2374367963a827b04f41438b76827b0ee409e4287850e2d2c4f68b52850f0ec409ec50b16ee20345ab805500ae01cc03a807700a62a143f28279027a15bc065413d8a162ddc4068b5700aa015c039807500ee014c54287e5013e026c09e8253050e15be4d48a0b22d213445ad93c116a504f62858b77101a2d5c3f2879d0136028409e89a9134a282c53c853109da1f8c427915c827b142c5bb880d00aa015c039807500ee014c54287e5237a13d42b7822d027a0e422b7c80d0fca2284774856f1cfa293432a8b6711ae241c45882df01f6178c45946559226235a09ecb570f3a04f42b7c7b122d104f6068809b013a28145068d7512ee04f45a180f916b613442b7450b8caa2a5c6ea850a8cab015402b807300ea01dc02991c91509142e45287e504f2027c04d80cb050e46f4129822d0caa22b45478d631906206c28584f50721142e3ce835d1dd22d3c28590d923ce2dea32bc4dd0c6d178e3ce85e28cab1f948de82790196015402b807300ea01dc0298a850caa195c77445e38a2e1f8c32f85e30cc9195e06887e5013602744568a91153235d4701813d168603e45ad87b10c4a188436785ef0d822d8a32ac0d10fca46f404d82790196015402b807300ea01dc0298a850f3a02744568a91153235d4701813d168603e45ad87b10adf3e3431044f5886e2d4a25bc8a3167212dc826851a87af2c9c9058b2286674b4419c425d849258a4ab68eac84233ba4047413584221e8c3d2818304ba04d4903939b08463b4a12ec7a30f4a060c44f88330ae6108c20842118422209c12e85730af2108c387800e84bb3a5432b421186ca0d8c2bd8656825f01c49b98dfe81f71cbc09780fb18ee2fd207dc72f24561cbc07d880f025e244c45d40fb9892301c07d8c170166283c621812f213a0cfc43e966b17c22f2c5cc90ef01c227a207dc12f1ada0844097825d0d02301c39788bd11720f344078bcb188603ec6248789184a3f2c27b872f07ae0ccc5cc4211825e43fc37286811e2645c47ae81359d2a2b32097c12f0e5e059c5fa412f97ea4f04397821117ea04bc33e8654825f2fd46038c1718761cbc57d8b3f16f62e649ae891518860d246188a0f0cb650342b78dc51dfe) (ReplayFast.packedGroup 6 0x17459386cf0da2374c5954099963e007459d863d1472289c6ba828107760ed41dc8b07162e2c3c585803b16360a1c79686cf01310a1e2688b2e850318f400e8b3b1f6228e2139c7ff23a100761398b2b0502392400e8255164509ce0b98b3304e606e458d428182e62ccc1398b1b101a00c4019896f162e0a0463b87991b7e444c5858b0f163e2c1c1d88cca85032c5c50c8173166609cc58d880d16560a0402e83c9121e2c9c5878f93163e48c458383d511850a0658b8173166609cc58d880d050e2c3c1408db4850f00745918b2b167e1c4458b8173166609cc58d880d006e0a1c58f8865145e27641cf8afc850f00745918b2b167e1c440b98b3304e62c6c4068035006e1bbc8218b0684ab00cc01b864f192a1c4412a4273803a2c8c1438b3f04e6148c0b98b33006600dc14e8b071d322c2c40482bb16561c446868f18857709cc14e8b0714ba2c5a14ec287167e09cc00e8b23006200cc01b829d0e361c445938b2b21fe256426080d105be14bc506897702720ebc2ef429d803a2c8c2918033006e193c5158e7d053a2c3c15d8b2b1e320b7e3fd8b2e857709cc37e8b16853b00dc00e8b23006a410a143c523003a2c8c0b98b33006600dc02e8017164e2cac2fa82bb0c9228ac73e8f1910122c2c9528b1684e700745918031006e2c7c59784d104e628ac73e87fb0a5d09564458b3e803b2c5c0b98b330502371412a8b0702e62ccc14091a516362cbc58582870cea19bc5958b1f003a2c3c41f8b372a2a00240428b26850f0a0470e8b0f02e62ccc14091a516362cbc4018255160e0ef48d6829d134109560b98b330502469458d8b2f006a00c4019867d14ce2c3c1a6828716160ec412a4287901e555212ac8030476381a0b9c28705be05cc5918255165e1fac3f68b1b25c22c2a12ac2550f122cba12ad60d14da24dc1d68255075a58345978a6d13b229ac505828705be05cc591839f11822c6c0b98b23050e0b7c018803707ad0eb6b068b2f14d6282c0b98b23050e0b7c0188037161e0eb497083cd16360f5e6dc91d1163d0eb6587960d14da2c2c16f817316460a1c5338b0713b224dc01a803100660edc142822d07520d540069019162d0e7e1d78a3e850f0a1c59d432587722c2a143c287167e1fbc62c82df006a00cc01b8a97151e335c64187c70f92225c42788ff08860eb216fcb1705022cec1928a9719ae0b7c4858b3e867f034409c8b06864b0a0462c8b3a85bf00d401b87ef2b990a766418a3e8503245458b417385be2cfc1928173121e2c5a0b9c281164e17d40198037064a0aec3288a2f13b20a740b9833f0fe62c2a19fc8bb075e3c5c51f8b0e864b0a743f78b3a85bf00dc1408b270bea00cc38d86511cb62ab431e885707ad0aee38d870701f6005c595429d85022c9c2fa8035006600dc59787891fcd0a061408b3b00ba2cfc143c035006e1fbc42b8ed70f910a063da828112263b72140c05d167e2cac38882811456396c66b8aad006a00dc42b8d490f950a0602e8b3f16561c4401980370c9d05ce1408b0f02e62cec143887d16550a1e01b80350fca2cbc71f8cd7155e1e24b2d88910bea2c9c02e8f81167d0a060b98b3b0fca1ed401a8033006e2cbc71f8a6b14da282c4f7893704aa204c78c8b2b002e2cfc4898edd164e17d438d865084e718f451c4255965e00c41398b0a83e303e412a83f900960f2c0f88ee915da057a0b9c7b5114a046459385f50fca2884871411186ae1aea077c0531c92461c0898d631f9e23bc51b839f15c9027e60486d118350276230840b05a210340b980710b0640bc0be87a3093602740b28a61288201740db881d106a235c42789071212242c04f88dd0d9e3fd42cf85a1114631542f58b39114e2a445478a99145a39247d280ef186a30ac60f8f2b07861c1c79c85010d52429c4fe40ef97ca315481788a31672229c5478e49152235d42f5840b05a210340b2861d0c3e03440778ad5071a044434b83df05020a6c3ec42818d2e0f7c14d886709a21f345fd8fb517f104460689475049503be02988a7152235d430e80250c3e257c5478e49152e335c5168c5701de306c6388c27178217444f388230f122b22077cbe917ce014c3838963227e47fc637888f0f8902867a78bc0813f235c485890717e5027616c82d102fa05cc2b88070813732e408984da811b07bc99b8a9280ef285c2b24075890a0ac4159826b272501ce3de81c32b45015e40780558f3a21b43ed875d02210126029801f18f60122029c09b16ee0cfc04e828116be01cc03a805500ee014c02b80ef21e2026c5bb808d168e027c5bd8017120e2d9c8ea8b57158a254204fc07300ea015403b805300ae03bc878809f0fce2daa04fc28116be01cc03a805500ee014c02b80ef21e2027c0508d4c813b026c5bb828116be01cc03a805500ee014c02b80ef21e202345ad80b316c62d4c48a809d123a33d43f884f716cd027604d8b7716a603bc0598b63050208545af809d01420a1c5b3872f1b010a1e1408b5f00e601d402a807700a6015c07790f101362ddc0468b47002e31dc5bd830916ad0a065a9807300ea015403b805300ae03bc878809b16ee02345a383d305022dec5ba8017121e2d9c54288c116ae1fac6dc8b5b09a21b442f78aa722d10a060468b4701362ddc1e9807700ea01cc02b805300aa02f49ae8d83202a)) (q (ReplayFast.packedGroup 6 0x20b4332409980a600744ee8355203e34e42249111252a025c2db90d5010602dc05a89b314623fec1fa82e9105100c604c867b006200ec1e388a5086e03d402e8607043e07bc12a8151027e462408c8273287641d4333838b001e13b4687821908fa123451d93ab20260502139c67b0d2614245a080ea84ab10dc1c98e911dd250ec51d8c9104e9087e04c867b078e229412a8e91043e50ea12ac099086e229410f88dd086e0f1c33d943b0716181c6588247205603aa10fc437078e09d47c192e504e632c435a833d2a06123a07ac03b01323444018825501ea10dc04c867b00760f1c4528e910716054409f821f012a143483a8b6d2112172c40b85070fc5087e07a83c71d2204fc21b838b03de00ec04c8d110cf600c43a8800f0cce235c27685110a1211f4246821901d6086c9d592d702830cbc454884f0b7d03d601d80992766344421b8031078e229446e82551d220e2c07a870300de167c2d0859b0282087cae7838f05022ea461a8c370d863482140c099006200ec4528c55071e22a42de8a97151e335c6b1828109da3bcc2eb870b28410a0633d88170aa1087e21b803b078e141c288930b14761f8c41d848b2976123a0a0c67b012a14345b685510aa6050483a85cb0496205c10f87e284ab19ec452889f11420d2c1ae8ee9287609542848705115219945478105023a320c1d4875104a641ac83185ad085502666888098833f0c6c1a1414b914a1d1445640998132052c3438a7d0866067a10bc1931309052e018817301320a040948523086e22ac5488a8f153235d44ee8d631c923e9410b92e50d9e32c417282bb05be052c6048c0d1ce62f420a5c053003a320c6b184370d3a0f1c64b8097252a052c224901f222252cc69a884f0a0e252441b897f056a07020a5c053003a39246b1949917a62f5c6f4861d0e2224b47ec86470296280428042df9122232490d8acf17a62f443888d8f0eca064c80042bb86ba4834168824719221e0210bc031013205cc4558a8f1ac610dc14083c7042e30846098c371ce617b45ee835d13ea3a4210bc031013205cc4558a8f1906358c5488a6f086e0a0415d8ef7042d0aee029801d118a1a7444a88990f4e025c94a8b5d014e214c2389151181224b422194990be2285c80982b50ac5085e018817301320a0446288ab151e358c5488d75078e085c0688e9106960d74518959f0f1651aa10bcd8f042e2d746044281878e30ec25c88ab152235d415d8c4d05023a341ae851d195e3a4215dc437078e3bdc6578e9107260d7435f8ee8850310dc60b8ef7086e00ec5d983c7192e3f1c62141558d0e067a04cc173006200ec2918099078e04a410a88ab15222a3c6ba8a2d1ac610dc0aa835d1d22034414088dd0d9e085c14ecd8f03e6302a140cc3b0cb632ba0aac053003a22ac54c8fa5151e39245488a2d1aea0854849828115f62ecc61d8c310cb6305c6128be11bde0c0c0aa8984850300740298a991f4a2a3c6b190951aaa23bc4758a372c322f545e98bd108a22174429892d2532285c2dd4099878e1a1c07c80991d2107061f783f5031e0702139c45520260c6c247419f813248e2018c3b9006100d677488a10d0e00d2018c03b00620d745ce81731752067c343867b17462e942b08d111766112446487111ce61d4c92f8aad1bfa229c3f287b70efe2eb20cfc03b006205cc5d4819f1a222eca0cfc03b033e2ab46fe88a704ab1f943bf93aa833f0d745ce8e731a722e94382943a82e710dc93040999dd2228401ac0f90cad00ce3998737001d00c601883c7086e00d4748838b01a2091c04c88a7152235d4afe803b0065026601d819e806f39941cc8ddc806b10dc1e3838d01d6034401d8bab086e00c41e3838b147600d46488614806b2eac0198d75152242b2019cfe3174600cc30f8ba90d9e1cea019cba3174e3f8c88e4031878e03e4748401d962e00745958879006d007600e8b3b00620c9400e8b3b006a2c1c14e8037162e00cc21b8d11287257546a88b3f16462c4c5938449150100d600e83bb167500c6597801d167600c45878a3f13aa275c4ec8dd513de2a6c01a8b0b01323afc5834099803a2cec0b98b3304aa22b459187ff013100d6597801d167620048d64031803a2cec5978031006609cc5838281006a034470c8138806b2c5c01a803307520eac1a5835508863a449318b1324de0f1451d4281803a366c59d4273962e10dc01b801d167600d4019923906960ea44ec8a9b18bd026608d8b1a806f2c5c597801d167600dc58382811616026459f8035006200cc3fc88a7151e2a646418e0307764ce451f83a902722c4c587834b01a2255a01bc2bb163e2a5c73e817316660a045858a8f1c9228e408d8b1b165e007459d8031006e09ca15dc28116162c7c00e8b3b02e62ccc85d8b1b0236257c3fc8b2e853b0ed45874281850200744038b3a8503007459d83b9003a2cec4548031006a2a5c6ea82851532380c5478c8301322cfc019933901120ea4587834b045a2c4c58b8421006200cc1c8920d067d02665978b1f003a2cec04c8b0b07720a0402e8b270bde00d401891c910022a4468c8d751df10a1e288881113fe31e208dc8110a2219ec08d409981322c8c0b98b33050e2044a1e8b37107e2cba143cb1f0502017459385ef003a2cec018803716360a1c30e8a1f1cfa14bc3ff8b2e8503) (q (ReplayFast.packedGroup 6 0x21e49e088dd0c6a51e420a80d1029a27542ea829e93ab17fc49689d511ba18cc31a8d8d09be16647b980ec93ab17fc496850f1fea1bfc4d089d523d203b2289c513202127561e885ff016e47a41c0826f0596003c8358662925b1e8c3d280ed125a1f824e5c3e10a1e21e44e583d10096275c4d089d50f4603b41c0815e93af23748e18d8c93ab1bfc4d0854f13aa29a40af84dd07012756076850924d1272e9e388790ba914d607b81268a1f1bb4b018f5c89ab3e8428887411cb90d1eac587f9068d05369e0874509220f4401d868700961f9443c8dc327823154145807509aa156c736855909c2143c007808d03de09ac0a693e12059135626a85351c1a321226ac5b90f3a1354afa49c980964b724d4c6ff1fea1bb49dd93b1199d268637f8ff50dda0b3c3e94801877e20024cac89d0c6926362fa921f1461049e1e8812692e3213c72043cb80960f2c7838eb29003200411d8d8a839b07340ea81608ef704044538c2e820304045f443298886253a080c971120e26341948ba718521dec4f68bbf28424f1c46a801b20ba4a8460586cf1832085438289950872363467f93e502023bd45fd8cc1109a2e324cacab712e126361948d70845708ec115498783761f2a4c2c85d0a0d25ee27186b892e326144b8427f84fe479a4b8c0fb0652349440f477b914a25c2194cbe90ef60ca208fd2c9023e3b52194c329181625ec87b4329865225ee48a8be8865325ec5c6900317f6261c6138c29065249cc6158ceb1831261e4bd8b8d0d1e244c938497b92f62efc4c2c9ed17d126069b788ec92f72fa461480e112f62fec7ba883f185a0f4c50c8d630252184c45289151b062a946e2869512e230ac00d800d1ade03ea4bdc813216e2fa24bcc44f1d2d25de25a8513071d25c681f8c2e858f0b1c59c44e989d20d924b7c35d1581257e04a809102a504860908f211e150fb665d8f5b07da25662e1863e92af3634a4049558e0a1b24849411f823e314a4a8cd2909ed230e4618564929f213c42b906701f5130e21584c292972fec3838bfc853353bc34293d9006a0a624a4d2810ea1251e07c8ff511a624aa314c62901e525163a392c4926f17fc85e492d9bea1bfc31a435f86be5132495c3cb286d249e0458634860323741808ff4924b02544518abd23d924860a9800f2a52240248ec2531605243607c83cb0d0e012cb2b939902bd1956450865491fb1bdc46e47fd8ffa2c42461ca110a0d23060ee8eb085d30fd417483f091171a1c31d4861977e4b5c5ea42d38086222a114cafb15de218457940bb8176180437694cf00f505d662583b5178d02ee0c080bb0dda3ad205dc0bb06ca18040ef81dd15ea05d403d40bb86ca060404986010176077c20982d30452228a445c853189505d60c0840d245215cca3d817500e1216e30781830d9520b616f8992905330e4611958b0e0e017461748278d621ab434986d507f1208e84c8a9f1761205e7a489d0901303ec84995af155a0854403c7af13691fee7cd8c108fd723f460f411184f2565c08847e79a12320c6d247d98a3a0ef23dfd151184111ae976846a8e73307c6158f591725044642b825f11d62ab47af8e5b0f561f144f387c9112a225c82d8adf17f22e2c1db894300d21efc22781070a95007600e811081df0074077405380a61ce23e6c01d00a6216a3e5c05321c906ce029801d0365019e029806686cf007402983668147007402980a283170074029818a837f014c00e81be828f0074029814686f3007402983788d73014c35c47c780a629623e0c01d13191d7e029801d0ebd152e00e80530a9500f600e805300791ede00e80531a6d029602980a480c7014c00e8062805f014c00e802e8f4f0074029925489f3007402984f885e7014c17941f980a600740fc479980a6007464f478180a659ca3bfc01d00a627e239fc053003a1cfa0bfc01d00a605fa359c0530d651d7602996068e77014c65a472f80a62512023c053008d0fce029801d07e51c9e00e80531ed91bf602996608ddf014c00e87268dcb014c00e8eee8d7f007402990dc8d77007493a46a980a6007498d45b580a600742da469780a64e920c8c01d00a60642349c01d211919d600e80531911196e029801d228d16ae00e85aa8caf014c8be465180a6484a324c01d2381177e00e91608baf014c8b645d1803a473a2dfc053003a25c22ddc01d00a6466a25ec01d097916de00e8e748b5b007402990d4800f0074003456f803a249a2b1c01d12410af6029801d0579158600e80532275154600e89248a3b00746494507803a014c63544f7803a014c6af44e380a600744a744db803a014c4964453803a014c4a44083803a014c041443380a624aa215c05312950fe6029894687af014c64d43bd80a63b1a1d6c01d13010eae00e805308a50e7e0298cda8687014c637433f97d6138c5f3433d8f56396cb1995bf17210cbe2108e08864b3a542cd87d28637076476742df86aa2f7a147cee90fc6277c55e8295051e0e4a06fcc3b189e310c3c480df2c2e3ecc60342bbab1e3122140cc4f17be311c620878924bd09d6464957684e731546238c411762313c42b825f08924dc212acf1120ad087e408879d1c5508665128dfa82a34b54aa641418282407c5eb41419266407c5ea413f80da09ba018c173006103d6774838a816f07bc08e815c816b) (ReplayFast.packedGroup 6 0x426489868f117a0f5400b92711b8e03ec960810887b32a94489868b117a3d0c409887d07b1157e1ff86b28a1f1e246d544cf944e396c6ba8aad1e5a187c26587b6891305f42064485909e3984021447d90be096c4a144798d761ae223ac35f0115112e7829110888b1e242f28f64870f260c1c1c4bd0ed10dee1a6881719850c8e2be8838864320dc0d0c32303410136288801727ae50b437188f505560132161c4ed1c810a7e161849284df46041de41ff81b6038c3ec41a3986a04b460f4141975204b45d24135986e3084096c7110e0e03ec02e8100807b1fdc01e88ac81bf030c0698437053e4f1c43c93c11aa223744d0814d1fea037c17b82cb04ee046402793ad025a04d4abb8aad1bfa2c3413941358a4e04d2096cc4f1876301c5cc8c43176607fc2ed87b12b4d04661e3848881bf030c21b88dd0c521bfc7fa86cf1aa2034c9e393c110f2046444f8ee9106e20ec4279223095e171400794ab2ada0c841c1837b0c6e123c0f191d70ce2424c0968db301be0aea096caad15621eac7d2876517fa320461a4119818610dc46e86ff1fea1c049e380d31aa205344d0829f10f24f0491c808f023204b4a788e91045a0ebc0a0826f0f0e068c0ff85272aee2ab46fe88af04e709cc5ef41ff989e301c6248b991766097c9fc41a3826a313c6248b15176505060618879278e10dc46e86ff011e3544069829f27821e8c41b884f026a313c6248c4317661e2458a4135826a0ea461c41358d9e05341d4847c825b022c3d188371076488c2e281ff001e55b41908387091d046621b88dd13424f1c6e184771d22022c3d18837107652acb3a40d3886e4f1c43c8dc327820d746a894791fea0b447f881a308ee11e474840c3a78e4f0443c812d01a6109c6a880c326d630e46028c47185e1c2c7d4912c8187034c2138d51025a4f1c14f8879114e2a3c6b1844b0e023fd437f82d1023234ac90d88ed088640ec7f8910f2446030a08cd3c110f24f1c14f8141025a034c2138d51114e2a647d2844b0d9e2a5c7e9811919ae04d45fd8c2b171a2b8c22288570782422c3cc8c28826b3f6c09a444b90f2034c9e393c128f104665e091dd126643ca069c8791b864f1c9e0829f025a050408c8475089612142ea9095009e205415c88dd0d9e034a242cbd726ae2f6a23ad095009e30e46028c47185e1c2c2ed8857225a23ac3678aaf1fa6223419888dd0872120440a930529e504660a0804f053e1bb408c88dc889742546138bfb185630bc5df8b8d17aa176c42b8e13078207ac7c38a97151e359c38b87151fa6358c22584e305da22344dc83328233370c20a93c7278221e408c82b90baa53cca7490ae888b109ca3c8d510d9e309c5fd8b8d0bb64a1a15cc439090a1204982413597fa4d5c600412d8282013c9e38bcb173204d4618812d27824f1c6278c49180e384c54c8fa5152e335c73e8fd3078221e461d85db15f60a7ca3c86cf1fea1bfc7bb83c30ed60b94168870d03ce0ae45d991791886133c3cc83d70e4d0ae61728c4f1892384c54b8cd71522385c7058afb12ae08b454a8c430f12131c424873a826b4f049e38dc310f204646a881350872121424093052985050614f93c710f24f0405b8141189e30ec6038c49184a229c54b8a8f1cfa39247e88f3b098230c415c86010dda04d46cc4141816e04a40a08c3d17fe11d49e08445188111d643c946a888b215c49c84750056231c2138d51183105069e0829f10f205045778c35188e3004a348c1f0bb6229c7bb8e29151e065c6b18e49024a111442f84bd03763e2c5744445914e2a5c7e989bd05da21244c34141853e21e49e088570f120504602963f17f22b5c4538939137a2a5c547889119ae39246988e3b046e0e7a0a0c85710f24f040a08c811dae30e20a0c857278e4f0443c8a4f1846229c4998a8f1832358c37694792d0d04b69e3814d053e4f0443c8c4f1876301c6188be11f222f2c62490bb15222a3c70b8e6f1c923cec61280b717320f04768812d0d9e1b4c6248afb189e310c3c493a1104a0fe446e85fd0aa2105411a8370825b4f1c0a680d3825a143c14f814101a50a7e9e0849082834f1c43c85752be602dc84989391eee30d2096d3c72782313c60394e7100a034e99593c710f24f040a08c4f1876301c6188be1179653ec7bb8a8f212602dc5cc812d01a6041c0b685fd129904b661d8c070bb6313ca7d8a991f4a1dac0f38a8f19062a5c73e8a911c2e30c47bb8709189239bc3868bcb15f60a7c1a1812b025a0e941ba83730a6614c422282ef0ca2133c70a414190f2143c4548a8f1ac655dc0a085279a56215c80d450fa78221e461c847d980a30bc7808c468753229c6b28140853f313c61d8afb180e30c4a7d8c491eee2a445478e6f0e1a320c1a183a8829b43bc84a8be0816f17fc6e193c710f24f0433880b7125a0a7c7fa86ff0dda234c0a689d529861b3c2ea94f3179e2f5c3758f76829b0b44aa4826f01b215dc4a48526816f370c33893c710f24f0405b9479084e3fd437f86ed13420b440a6836501da0e04205847d08ee05720a6c6710bfe137428487a30a2629a42a789490abe154a05bc671139605345da91e9016e03b44d089d6816f4f1c5f086710a1e2f5443c8bd70e16231c9e08bdf0bfe18d438089a1070234ec5ed88571f0e0ebc1df80b7251a2e7214fc5ff278e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c38a844f1c2e335c04189e713322104421824105e5030e3da81951852149c291852f1816030ca0f452f820230bc61487e9114e30a429384d1142e309c0808c2f0f121fa45ea8195177e2b8c5488e0b1a0a08f411a852f127624f42ef85d71f8914be3f487891522382c682823b152e39f470b8d7509a214bc02283c105c23b441b3452f8fd21e245488e0b1a0a08d411e8a971cfa35d426885330a5e163c27886e503fe1b741b38620836713443c487e92176176c7448a91152e08ec11e82351cfa06cc29983790bae50d2293cc29020230bc0ca8bbf17aa0d3c50b8c2715c618ec6058527183205fe62c8a9719ae0fac0bf4527820230bc50b8c271d4630b461487890fd22f540ca8bbf0ef62a4454b8a8f19ae358c1038c31029a149c520420792164c1c95082068a4f24e4741844d169a149c551463b820230bc5ea93c7186205342e08ac6863f30c450b8101063e30ba2e0c19513d116560808c2f032a4f9c5df452792a212921d4c2ed06710c7e8498938853b0c7c1c040d981b203ca10bc42106ba0e441c683c5049507f63d18834832b34446188ea3185a285c6138101185e0a743da891103fa4b943678c29215a2a3c6b181951832424c7398f7717aa2fec069890d042d06566888a17184e04046178ea3185a0a740fe879d185242b454c8fa5151e320c6b18a9113ba4b9436789111862149c5fd8ce10bb61c5c38a876b0b2a2f540a683a9218a0d54224884f0a0e20dc6f682b507de07040ca9111077612f22cac3c520ae1c3c55945278f3a2434288881123ce27fc4598bd483fb10dc46e8101185e3a8c616829d12222e9c1dc88af151e320c3ce8d1118621b3c0fe86ff01a62f54894864f04a62c043f141fd820230bc7518c2d1a220a744888c29174e0ee44578a8f1906358c5488d750f3a1ed461883691816085c0fe88a30bd62ce47e2861f09a203445fd9263278a14449858a3b23ce289443089f517a907f60808c2f174e0ee4450835d06c207f48f38bd4842f302c0808c2f115e2a647d28a8f1c922a446ba8c31142e309c60c8215212624d43b98f1d1eee085c3b2429d9a2230c40808c2f1856215c14e8ba70772097c6ae8c28853b30a42e080d1078a3a8c6168d11186230ac42b8527142e309c21b8101185e2b8c856878907522a4454b8a8f1532034c1ae8ab3145a335c6b18fa5181608b471d8e8917f6392c018890d0d9e2e3414e908b1122165434b45c1878a34446188c2b10ae149c50b8437020230bc1c6835d075114f66e48c308a4f261c61542d581b250820efc35515f104ee38089a881b3077c61882d5088603646158a17020230bc29e8a8f1ac6320c7248a1b0a4e17ac2128fed0276191a293c0190a4e1e943c1452781b230ac0808c2f1852414406c82d5088630c40a68a1711de149c47642d583be0b5229ec101185e03646158f03185108862e592230ea1077e9e38be881b327cc3bb85ff144218fc4f9886d0f4a00642e080d9106e146c813859b04421f740ef853d0c7528864f9886d0f4a287e0a790d88eef21b43bb8cbc93e70b542218101185e285c6138c310f4a006450d88ab151e358c6418e49143e1e0c5ea864f13e5287e2f584251fda191c71b88f109da224c73d4a1b8202286c61742d5820230bc16a8a1b87760ee41da8be9171a2e9c5df8437048a046216acc310202285c16a8bd5185e193c4558a8f13e704046178a17184e1e946b18e73084a1ddc451464f820230bc6598c3085ab0d8c16c874d24de246a0efc0d10f4a04046178c29003221b450d8bd506aa077ca208705106e088416a90630fc61f7474f84ed0a361f9460c8811114e2e9c54788011c922efc4f9864e83bf21b43d28a1f106e077c11090631a29287e5f4890b1975286e436906c942f2a945f44a0f84923dc20e3c1c70396461a493c0450ac624f2285c0f30a16249a360c0f30a161b02506c0ff15a9282e36b80ec940717e4518432d865a077c2e5800e93f3359462f49f588aa37924f9c0f9044924460808e55185d116e4888d6b2172116c43b800e93df03cc6e586c0921b040461783bb17d200ec5c643cb80761a1c1e5890c93d3040461783b5177d275608986569397272c4468e410b52141a4e6c7891851272e44682f10b1e0f5a4d1c56f1315261e08087ef185d039631087d101c9259e1b1965c929b405c2888b390cd1249e07986330c6a138407880708d8303cc493454d8dda1b041b2854c92933ba4596492d9cae35ea106cd2f04191b0637686c0841b15ec3ce92f1041a41ac2568fdf001d22ce3ce9056851322cc41a401f803e008c144491399c2291c6b18e8a90eb21d474f4903869a4732472c0831381226e54c8fa5151e358c847487d978e03845ca40ad815a0e9a40bd0ed12062e6a401c23b1d0d1fde2b789668c47009401086228fb324fc1fc47b78ec22f9c2e78f1f10c91c9e4328cb909521a3a245c3b109151b8e02e81010bde2e4c5618b8116fe240c5c8848b869a17a43c4896d047628c444d89932a6e13f44d18a2714ca273450c84d30606420cb16865a85fb0f5424b849305fa122a111c22328611a3e4328ddf191e3ca2345c8031de906365dc80e1170d05be8968c3c815f02bc0c6816e84570edc11545e58e1638b469c45c5970e2e245c88fd5171e1b4417d4109954a21f40848bb7170a34cc5f288e517d9) (ReplayFast.packedGroup 6 0x10443a693bb11a6166496440398a7a08247fa803911b914f607987830f3a4f0427c8461244514be3378a148a431a043be44f9880224a2275c60115721532258c0f30d1213aa252c42b27d62372215c7a512cd0f063fe8c3d0fe62eaa1acc35917cd0eae2768484830b306c60e8c09013e06145fc43598da2482c5568ab11b3e396c7d28f2d09821eda1a9c633206618e218fc00d17bd0bc607d8c4e85ab3fd428542c1941631fa148c7ff1122223c2688e89198e0bc4170823b0bae24f42ed962684b708ec40083710163066435c40ad8cae0d4c5014099816202b2001cd3506aa026400185ac83bb22543d6907883a703e4a3a419f85aa03ca0cec5df0d71065646e84151b21054e46e8137a07604061688ff481870d4c2a8407997d2030c6158a17033a054c60c822500f2025483040799852030c615819d02a630641128a17107e30b43ce82c1018630ac0ca8c2900f2040441f8c2d0f3a06740a98c19044a30c440f84270126115c0e981dd14c24a0409b88a1157a067c28b87df07ba462440d40799852030c615819d02a630641128c3100f204046178195177e096c42784b10f3a0d341da8c5f151e2a646b18fa51a722f5421380d9205e0a4404981d3052a04da148c0c318561e7450b8c2702021d44a02821f1cba418c5fd92ef052232846f0425b820230bc3fc80c3185606740a98c19044a30c403c825b185a0c7c0a98c19018630ac0ce8225020230bc3fc8c31032a2efc03c825b185a0ed47c3814d084e317c5488e1721de224450b8c2715c64a0416880a5046a08f4a3c86cf1fea1f3460542958a2e1f8c4ef82951ca10c7e3ce8a17058341ac3a8425b9e462ab46fe877a844b4aac74f4153942e067431e874b1216030c615815308863d6c6168101185e06545df8c27076a22ac54c8fa5151e39245488d7500f22b8c42193c71a82302c3678f450581054e0808c2f032a2efc50b80c31856067431e874b076a22ac5478c8315220d34571882b074a04540898253044a096c12b831f08b211740a985a50b8e418c28390d90f0e158c74690f8863f04046178195177e285c61380c31856067431e874b076a22ac5478c83209e2a647d28e49152235d4485807915c63d6c6168843278e350460586cf058301f48004225818630ac50b819d0c7a1d2c0ca8bbf020230bc61383b511562a3c641882b044a044c08a834d074a392454889dd1c2e242c5718ba707a20c7c47f8f5b1d9e30b40f78521082a109c56e8bd51d1a0b0427c431f818630ac50b863d0e9604046178195177e0ed44558a8f19060d341d2825308ba054c2e38c2921b2507a0e3c23b014906760ca8bbf020230bc1da80c3185601e40ea8c31038e306450b8c271aaa2f542138ae318523bdc1da834d11562a3c6b18c831f722a647d287731522385c8d887650ba6138c35c819d03260dca11bc5b70f961da20e3c0c3185607546188079020230bc2e088ab151e358c6aa8bd5038e3c8c616419f833e123a03cc5c1020230bc0ca8bbf018630ac38288ab151e320c6b18a9113ba285c61381d518621c5438b834d046e2f5484a8079089244a4888929504f2141c27b8ded1a8a09068db81c0846f30a40618c2b142e1c140ea9093038e507a10cca8f19062a441a6882b146204144d341d592164aac7198f7c838f109c0618c2b020230bc0ca8bbf142e0d341da80d9038e146428b8136838f40bc59c83b50f3a197c334810511562a3c641808904a61f8c3ef821903aa0474206840f05a220c4a3c84e91fea525c34d4137a05e0d94206840b02fa0b5c42340d98f3a110c4fa886f0a3228943ed82530fca321a061c101185e06545df8a17184e2b8c061842701b2302c0e3863d026e110c22c89f5186216941a683b511562a445478d751ac6320c41583a504ca08dc38b869709ee25ac46e86cf122232e475d8116846f110c2c84137820230bc50b8c2701b2302c0618195177e2b8c3f78c59152e2a3c66b8d63026e30b43c88851293e4e8c61885bd1e462d3438b834d0d2e209209bc0d91816285c6138101185e31645478d63152e335c7e98a911aea1fbc0e380c3084e0f840ca8bbf15c6081c8178c311672215c09b89390b22223c44887c52c5a0c4c614884b109210ac4f2841f08a23d947fb872f139504de6188c290e0a302c50b8c27020230bc62c8a991c062a5c66b8a911c2e35d457181b315462fec276865f0cd219ec0828b8d21ce0f0409b875b06b1071e50b8101185e31645478d630186071c9d18c31212616420e3c0c3084e14f460c80d91816285c6138101185e316454b8cd70fde2a3c72481c701860f841d5823712c62b8c47091c7063e223c1cf87c481b3040461787ef1dae129444780c3274630c442b8101185e1fbc50b8ae30f8a1f0c27680d91832424c27d961b073e26f206cc4a5048203643da80df01864e8c6188101185e1fbc0ca8bbf016e19b42ca8a8f1ac6320c29785910886163c1b2865f1a360774790458f9fe23fd4747452f820230bc38288e712ba199a252c7b50482037c29180c3274630c442b8101185e1fbc0ca8bbf142e309c2e085951ace3e1c54b81cb0e2a335c1a6844f09ee34a44e687c3094a2092293c7c50f921e4c27f4241820230bc0ca8bbf01864e8c2de8c2d0f2230c442b87ef07c2285c6138ae3069a0ed458a8c61107e28cc6b38a91152e)) (q (ReplayFast.packedGroup 6 0x42401c81c300f2002c08880fb118e02a459c903f019a056c0be80f111ba040c0cf8aad02ee228c3c1834b035a3ef40a141ad838601e407d88c720e2201a0bbc079118e1e1c5db834d20e226d2078c15b0072070c03c800b022203ec46380f101522ce481f80cd02ee06b43c1879d0412073cad7420996720e0410441cf839e2ab2104c67d067651420e7cd9f038641c45b48bb6835b4eec3d185711f0a228a0bbc41502b600e40e180790016044407d88c7015240fc0668177033f2ce4ad788eb0f3a3ef4427878304e250520bec15b0072070c03c800b022203ec463903f019a235446b8103082a05dcad788eb0f3a213c1444177955a271c5db8b9f17da0d341d88ab48223241c0cd811110ea24020adc8a50e0a05dc0ad82f082ef40fc01c81c319c5050e13885170bc622c467240f1a07e00e40e1807300f1002e81f8039038601e4005807397ca1b445f5400b82ee00e40e18215207e033403c800b0206237446a93bb120e03ec463814300e656bc427879d01e220d20a1cab11f4a2f945f5896119c2400c5f140f1901e231c2ae85710ada1a9c5168aab00e612145f289612006146a005d03f0072070c078800b120e2fbc898863e801700e40e1807901f6231c0a1834d01e205dc10a903f01520f845f28be717d62fbc5cf809b0f3a3ef40be8a27155615a403984ed109e002a0becad3118e382c6ba8a2d14623cb4b1686a70942161c3af8bed2372133c1d64143a07e03345db40f182ee00e40e1903f019a2edc1a680f1120e235c20a814282ef00e40e187052126056e7668907022224020a1c14317c903c63da80f0828708545f6834d15a625840948be717d62e7c245825f076235ec7aa86e710961cfc524822e823f348c4bd411190e60822080c1a12862103a078c07901f6231c40440bf82261742005c00b0fb502ee32f86690cfa3ac2054c03903860b6403c832511aa40fc48380fb1d2600e40e1807905b20c9446a890701f6231c74a855d157236548368fbb0bd61e940669615155628b4358816528f652aca0781cf110602a400986790cb902a633e82e30cce14441494039807203c44278101015217ac300819f01e651ec0b28d33278235f407d8fed1d2a231c3de855d23522aaa054c0f1007202ec1b28783105e102c75480cd157202ec25880a9017e1e0c4ca8685009e04040c180f102fa100434090930c72130403c80fb118e00e41b2882f08161e7442793930e9a4f0445a88b10f7a1ce4b048aad022255fc5038ba9174a3f445d040bb815200e482987a3081220ec25780bb24b242ca05dc0a920a610243d1883b095e157455c80bb06ba0594084835300f20404078884f0d9e35f407d9093118e1ab496688ea815300e4078822120a602a40a1811f0c720326064874c823f137c08f8070828700e407882210152414c1ae93190d12050a05dc0bb1921050e3a686d70193234c8148ff4815302a40d79004815300e40788221015212bc41892590c7102a66be8101007203c411087a302861a240648681157220ec05d905307fa56543a588dd0c5a06b427481e10b9202a20a1c06b1fea18d2080c0f1007217fc55c8101028605dc11041438bfe19bc598806b00da1e8c26e84af095a0694aca86650cbe0c6407b93f30c1204742e58750820317fc55c80f100720404038852f0286056c110c3651ef21e0a0adc5ff15720404038852f028603c482987a309be15c41ae92c909d2144caca920726324dcc28b800f023a33f443a8220828702fc82987a30ae249f208fc89f06ca12bcaa44101807217fc337842f016b0b44205840f113e0d94aa48c91096a02d2078c14301e20ff401c815281e300e48368d730f3a040482984b102860b4414d850b023e147c07986352a9a03c43198df50b3a056c41980bb05ae34cc83393c10e96080c2e681e101510a6e01c906d0202056c0a18d730f3a20cc3c380bb00f219bc34080cd20ce4f0407d8955118e56bc5db8aad069a1db44da41018202050a0e8c5f520be192a0adc14305a23fd44e9814281770b5c16880bb27be4e6c00785c32496216c20491d2828700e4836814302b6414c05f841282b707440a1803920da03cc44f835d06ca20f425786330d124c6485a815a83a300e414d93bb2075050e0a181d10537166c41c41d18072050c92c81d0828741b407981430c69074641b803900e204fe44f8ff0807300e4202840703ae414c09f80f3030602fc6b993c109f207446be86ff1f3e0c8a0e8c995028718e434294c0827f00e42029053080e2ae43d28601027e0b6a01cc44309d601e4066803915721e9416c85ff02861f4c74a906d2956365403785990b2e213ca07800f13ea33a40e880fb0a42231c8498ae1110623cc5568f5f053612941298bb7069a54b41d2429b957217fc00c8cf704d6203c28d968b08561a1414d414385b20c9201cc0cd09d603cc9e0803920a61e8c20183850cde119c27c883d095e12d42bb92c9166218dc9eb866508da08243a8876f028622f21c2c03920a6100c1fb87a3278213ac03c84431a6635f484980fb118e23bc5558a2d11ba1b3c41d855d0eda1a9a104c46108be02a201cd3c101e60334275844306ca1e0c01c88330822082420a80f30f061e7403c8d330e9a35f49dd88d301f6166425888c7296618e48228aad01a20e145db420986ca03cc3c180391066) (ReplayFast.packedGroup 6 0x5345cf8009176e0ec40a785ff0cf22fbc3f98bed06f60ca4222414f82860174096414d82862384818414380120424005800d0baa02f40a6814317d9053600481090016003407d85d50676411440988c9068a19e49958cb70a2227fc3c3879d1b4e28c478990708287002c00480fb001a23241a2932b033e02cc03c870b17de2f9442b87890bde4cba096c00902ed026603c805d05e101ee74c8bee80af1afc02b40778016003408480090ba900fe02e80788013574c03b8be5001201dc0598079025a01ec01f881d01323ff405983c100f202642f7800b001a0d544678143029a1c1478d814f17dd05765c8850f16fd053e5f6850f173d05365f785ef033e1b44005800d06aa233c4688a3514961a9c3558761078616140b58bed0f122644a9b8cd709960fac4614143801600341aa8079119e067c07d83450e1623bc5f788d1155902662f7819f0da2002c0068355119e241c07d83450e16497c2f288ef155a2ac46cf8f5f1f4a187c68e861d01fa444427783c3013204ac2508343172504b60048077016601ec01f8079033e0424005800d075e2f9482a86d10bde40547fe890701f6424c92f8bed0fd6133c3c4946280f7002c0068355001201dc0598079119e067c03d86d10bde03d65f78be305f62fb2054c0790b8a2e4a03dcbe500ef00fc05494ef20aa01ec0048109001600349e7890701f60d14464807729650336774943b0a12230468d407b81521a142ff874f0d82002c006803f015253bc82a8009279e1bb4483814d00f502a601f8009019a02f42ff874f103202a46dd837d011503369e78907007e002c00680fb11920024084834517c652cc5568bef10ae033419e8be6819b042419f407b8f2e03ea03bcf61028501463ac8400807f0f3c01f8051120e1de2028c03f00120144801890727b10146005800d007e017403c88cf0012067c084890714ce235410a86cf00a201dc096906f17f21fac2688cf12a6d01de01f890711aa1b3c1e788bb0fca0424533805d042a0024005800d00f2233c0cf8bef030a149456b8bff0f1201dc7f484fd09f639141aa8a6503a20e7c71c4077821200fc4838a670016213c4a78f1b1f2a257c2314051982242fc74d403f8016003407d88c902122074004819f007e316c80180790e1641945568aab155e2ac43d58a2d1fa63e9403d805115121f94066925f0bf617f42f78fef1fca3fe456d95e310ae0fac4f38f0f05da21242b0800700ee015a066c7fb0da233844fb80858f122ffa03dc0f9277231744a380f32bb5014603c82150212067c07d870b001600344649073030a2ab472d89971ad21b4405c89f6807f002c1a28009007e003407d88c902120f3c0cf8163296602cc5568ab100f208548498d9f1f4a497c02887eb0da233845408f150eca2f8c08280d103c61a440ae403f8016003407d88c9079e00240cf8a890cfa0d1440c816306aa02cc03c870b20ca2aac4ee8a2d00a21b442f786a724be15743c3838f106a20ec2e5943b007d0146aee8c10807f0ad451d8ee107dd00260cf800b007e014442780430f3a0214407807b079e299c4838009068a03ec03c814d0e16425c55589dd106e002c0068355056a068451d83ef282a105407a407b807e0144042880f00f6010a042c84f00861e741f1848513be1f74774814f096d015e41386d30d5900260048f1280a300fc0cf800b001a014402b8a671bd60b8c48380fb203e2ab45558ab11b3e28b47d28085001201e45f286d10e1623242f78ce1227e497c3118def17fe024e0b68478810b3c4ca38801100f21b440a24057aba600fc195804f00a2067c005800d0f3a02141e6880f0ca6015c2a388a301f64ff4774901f04a6145c5848aad15623d7c7d28be5267204143348da10e0a01e4368856a810b00fc03dc32b00a2067c004807900f6241c07d870b17ca2f8c1008bec80f700fc0048079033e54540428be480bf197c460866480a300fc05e866f0bfe421c19595d302fa1e74451824f0fae0d8201fcbe700f62f9403d8051101a18f4049803f00f208540cf812d0da22fb4066805f1176241c07d84cf0f9d033601f8079101a18f403d8215114a033417880552ba103360cf86d1101a04b431e84cf06b20eac32340939bd6014601f807900f6067c5f68be3049a2f9201fc19f025a017407d800b001a042469c8ab11f4a2ab472d8d9f00f618f40d28deb019a3c4ca9781ad0bd6183c302860d0c8e192c27384ed020a33dc028803f11620c2c04985e72a2100fe3078cf71e261814450879d1bd6042445f803f1d5e1f6c5b6886f110257b20d6cf130f3a54bc6f5835f11463ba42bd81ad0386151c49186cf1962234ca99964f1255070e31e8ce5124a13b441088650d9e54ca0d6cf130af61e74a9341a580ba03ec0cf812d0016003469c8aad1cb618f403d819f025a3eaa066c0fb033e002c00683af079e5464225407b819a18048438f130f3a228c77486ed0af6180403d820c819b01e40059087033e00349e7890701f639cc5568e5b0199067e0848bea82fb17fc337879d0bc63d420b1c1631bd60a620bbc90702b7042400590088287002c0068355220e44448c18be682234f045f380bd120e20648ad410384360b72005c00b207e574a026c4d9009903c65f380cd9f6a2e12054c66f0bfe14bc31b84e5095a069201ccbbd183a2e948cb868a8017))) (q (q (ReplayFast.packedGroup 6 0x148c3688ce11496367c77f8ca71785005e0098009121e013400d81d50e0a005c1ea802711ae51c420a80fd28bd009e004801303aa006c952890f00ba01343ce886d1eb63e5411190631241005e004801303aa4aac00d92a5121e017402680170a463fcc34a802708ba088c49085c721b2002400981d5121e006c95292ab009a005c2918ff30d2a009c22e89210b8e0cb402e822308861c1410a800b265601e404c800d114a334c46b841529ba51c4368803903a226d4a9b8e3d057a43a2013c009121e419c01381ef1d9d009e14f8496803708940ea401380264d740044013802e148c00488a500f2009c02a8757009a2eec03b807b0e0a1c2c178801b1d4e3b348fc887f002602ec090866880f7009c02a804d17761d5c03b8c11002e002404c891528e2006c46a80fb0d9e44b203bc00b001a0d3c60880170132085460490bf1d7a289c3fd8a3080ab0424013800927823032013c079002e002404c800b0bde042448a8027186a590446a8c330d9e0bea013c0170bb6009c03c86d10012015403b905d00361c1403d8bbd17863d4c5e2407b8c2600240b38109002e148c34a8129122a01e4005800d069e01ec3f58d27010a005c36885ef0132002c0068a271cb635d45168a4b0c3a3bfc65c962d227e1d8c2628c3d02d607a43ca89a2810b1fac00b80790da204242f786130a46002c00688672196461c1818eff0f1e044c50c8d750ade27ac524898b1bde45da03dc01700f21b4408486130bde148c04c891880ef009c00b80790da2002408486130bde148c04c800b1a024cac51889b72a6e289c6c384d110ce187c61e8bc323f203842e24055804e01e43688009122a042430985ef002e148c04c800b103222e47b1932b0d2a401c054801b208e340445b402780f21b4407d870b004e03ec3858201002d009e00b809902dd005e004800b001a013400b810926ba01e47f7802701f6387c03b8bb900aa300442b808514e50156005800d00ee04240138009009349fc2ea4027801234440048017009a2fdc0848027170e002c006835526ba01e45fe86d11fde24545dc818d076624b2013c0170012245408491f9004e1174490804903aa25640084049809a005c5fb8109001224548fc802708ba24842d2844326ba2fe44a58f630fca002c00683551fde01e45fe8ad7013230045ff80438bd21b443c481d1146226dc3549537022a0e6c53289f109a60fac64c88c30d4d009e00b804d17ee00248fc810907aa3d8c005800d06aa4d7403c8bfd0da23fbc48a809920ce24042e58ecf029207bc24b82fd054a203c0ac8c0117fe03443c481ec802f00244f6804d004e238402184b900aa20344098009121e005c04c800b001a02cc426804900f6027c5de8b811dfa2bc204fc01711c212e403d80bd0012243c02e8079013e2e3c5c586d101e9027e6fb809e80f7002c006835500121c1482e807a813f307404f822a80930134005800d17522e940a08b7f173601245d140b3902e1a4470d404380122134026802700aa002400d8043101a340448786791c3a204c3f2800b001a0d5402e80790132519c46b841528e217bc82c8dd102b90156004890f016636c4004800b001a0d5447084b900aa1c1457e905d07a601ea059c00907aa407202ac0b311c212e4004800b001a243c57e805511ae1054237906701fa30246078b891826440467940fda89625cc792946c80ab002400b88e109720f2457e83d30166243c02a88d5017a1b3c76d80f5183a2e2c1158ba481eb002448780991bee1b8a059c8e1097200241e4890f002e0264005800d177a02847b18b8115e21e1c7cb82511df901ee00b800901321c140a0813503aa254c0d14027809a009c004800b001a06e493f8efb0ba9009e03d80fb001202cc03c8215122a21341ec9093017a03d43f589ed11aa3bf43678edb004e2e4405c8b9281eb02cc849821501f6002c92f800c817b02cc10a8099001600346048b890ff62bc203dc0090cf2002c006884d02ce1fd41ec85d480ef27b4004404da7820026005800d114a04240cf8009009a01dc13c8bb717ce0cfc03d9045170a043c05e8be300922f948ea88db120e0bc2024c10f1e4a330407086db082e106402486de817b067c291804d17ce01ec5c2810f0012042419f8bb70016003445288db05e2017403c8907192a396c5258de70ad501ee0268be7001201dc00580bd01f6400c5f180f517ca0e2403d830900f103d60cf804d17ce002c0068109017a03ec7398ab11f4a01dc0048bb71556400c5f185db067e1da44c189dd155a396c1a2812915a64cac04c85ed25320c0c7df87cb097a105c15b83ee817b017403b8009120e4ee40ad40998016003445288cf1192026203bc077017a01345f6883f17e2241c66a40bd97de1ed4005800d00ba01e44678009009a04249958907108a0f044908f95109e2f9c5cf8bed0bea143a026c00b001a02f407e87b5016601e4467804d00124cac0848be520e201cc07a40fd97de03f4088807681fb02f402680090016067c006880f02220b8c8228bed17ca2b4c5db8be3170a134407080fd1432270c1f2862116a2463436d85df082e09ba07ec0fb001600346b18c83203e247407e411180ba04b405ec0bd00ee04445f789072a2a574a088c04d001218f4084800b001a1ed408880bd0ba901360a1814f029a17fc0268f92829b) (ReplayFast.packedGroup 6 0xf6c46f41fb876a2ef45478d630766093412883af0a5e07ec48b852508720d0424c452f876a2ef422c8bcb1782028418788ea8a4b0a7c2f68a8f1ac62a444ee83b508b22f2c12889171fc2237c213932b176a20942249151203e0fbc3c388630011146639985190646197c1358b388613003c68a830880a7045408980528a431e2442b910c836b07d41fe80e982f63a140da83cd01d20f4c03c451f8cf62a4a1c1c14106060e0a28dc3d9106906f648b9625068219820cbc44321762a647d28a8f1ac62a5c7e985db0ffe0ccc7bb8de103c6065c0de848f06622234425884910be08da199c7170e2a239c474888d05da4b44472833283c30f3c20341cd823a07bca9281cd07ca078228ac8570fde3164444882512722a5c2f885ed0be616cc38b8cd708d9144e2ef90788a171a1c7eb44fb8c3e18942f784c1007e154c30b829a861f15d4094829f114e2a647d282e3151e39245488d750bda215c7e4885f060621948c385ed09ee0ed408989651a520c3c07242e3a5321c4485d88050bb6260c7148a97151e0b8c7e98e49024a461c0dd87cb0c1612f21e5c1a5076a0eec16e83cb215a2e42275c81d281a2a3c6b18f230e0a3e841dfc83f28d50da61f6818c85130da41df8288876715d409083b30221133e1ed84ce89bf060c202401980321e7c28b8b39097d13661ed8e4a81af12d406b44d58e0a1012267c3cd080d131e224831e897717fc8a244b782ba235219dc3fd067512ce07f8102853b2ce433189ab0539069e0d38015048e0cee1f380708207388c90e810280170f24725835d06be228c1fe83e70f3e01c40c1833b001603ac83d820107ab0f941ea800e8963235c46a83e71b1912be36e85d888eb19c433490b50a2e11d2252c4072ab601e2250c5a7143a571c20244978d0e37fa248c7a12a8d0fee27d84cb07f50cf606a833c8913056c242c83f01f5120648490c888fb21b4484951c88df232c57c446d89fe09864fe8a010ac6098426d4467928a0bf481a93bb02a5118e2ed8de10d3e1daa22cc459176d0b1e59c82c7206a40ba22cc12108b20b74453445988c611649d18bb488c74e8c995446184a609c222cc03f119e2a4422c945f121600fc6e18f5b17763bf49a6445fa3fe16ba22ccaa508b24d045da932b007e233c5e0890b151e39245488a2d02422b2c4708bc328be23546e193070d9e2ef425c80a10d561a9c7bb9049132605b4254445d8ffe1e6a222ca552ca110ae5f38be50bda209203dc89500f50eb638383ac87571c6c1d540478bda011a127c5ff049d009e309802680030d4400043898a2e0e22066c66d019907c60f883ca88531a7438141898d3a062200ac69d0029106634e8fba881f1a742c044098d3a15f203cc6cb00f1101e3628078880b1b1c03c4183830601e2201c6b500f10ff6379807887ef1af403c417b82f601e20c0c18100f10fb6376807887cf1bc403c43e58e8201e21f1c73100f10f7e396807887bb1cac03c43db8dd201e21ecc57900f10f5639e807887a715ec03c43cf8ae601e21e6c60f00f10f2630380788783180403c43b18f3e006428b8ce480f7225c03d402f918e00ba1d6c6d10d1d0eae2fa84ce808f1c442af401f803e011a013c5ef004d0e863f68444851f227c147400180021f1a1cfcd0907410e6e39f8d7a852b1e7c14a438f889e11f21c4c7a312ed00f61dc803c80eb120403a40c5902203121c2c8a10e25033601a80cc86fb04544ea437b89aa450213ac3e104e90d8e301885485330a64779412f8cfe04ba1b0c06f12ad07fe01081fe83e31a340f843599016569a1a9c0f30fc1028e7048ec480b301640514347913a12ea19ac8c706690cf601287a6867701bcaba40bb8e8e02ea197c7a30a250cb6343853486571e7ca0a432986ba0cba192c5ff21810c8e3ce8a2486331664259430b878a2c82184c79d0a290bf637f91c282770d8c09d42e78f42405a171ce7102c50b7e806812c85bb21ec09042dba7920502164d5f302990af673c8162854b552c07d429fabd604b214dd4e705e10a6683b82f085272aec0b14289a13205ba140caf917e109ee364807884e71b3403c42718fde1f12137c0fb05e2042442b8163025a07b413d85f10c9226ec4fe84ff0b52426a0bac3bb17250026004817484a30024a68424d8012208a115c009068d089600488288447002441642218012367210dc00929c9085600483ec841b0024139420980120b7a100c0091bad014e004805283db002414041cf8012353a0e1c00907cd06e6004853e835b002424841a580121d120d1c00929f5067e00494f2831b0024a3c417d80123cba0bbc00907bd05be0048bb082cf002461c416380122bda0aec0091235056e0048c4a82b300241ed414f80120f720a6c0091809050e004869882830024611413580121a6a096c009182904860048bc8822300245cb41098012311a07ec009102903ee0048c4081eb002440d40bd8012315205dc50d0cf6197a059ce9f11f240f2054c55d136e27c4353409f8ffe47d204cca2d06b61abc518878d0d7d021624f8be680f71e343c7877e80ef00245f9405d935a147417384c680ab00249e98bf2809b002461186b717bd01265478e49214900e61b28488802f212c32840139e6a3c0a006c8c70d61002e21482c91c45002600489ed0212004c004800b001a005c02440278e16)) (q (ReplayFast.packedGroup 6 0x407c5568aab14b6367c3d486190c490c66168954913ea0fdc887430f80b6053409082fb049a09441f38d8d07fa01c41a09629079a03a43ce86cf0c26176c3ab834d02c60ecc4278835106e4d4c1e9840305960c7c055800f119234e42269337054a06b40e18225055e1744334953709da192429482351dd90bee463870b0bde1b446708a4b1492291c6cf8a2d1ac618743538f2311d60a8426684c50b62429a0c7c16b005209440c782da842b1214004418f8c261d5c0c680e90bce23746c683cf0b460c64273416b80520a6c02d814d04a204240b5891702ce063c18f830f053e06342ed88570fe2016c0908163076604a4126827904a21b3c242815b070e08545258aad19c20ccc38588ed07fa0f9c447889100e20b441b082a5045a3baa10ac8570fe2176c1c382ed06ee367c50387ab042a32e44f380e305f6164c26489270a650e1e2ed88570fe229e453f8d9f0f5608547d28cb901c633843b58717070e26240f4430f80b6094406f8488860b1b7436d841f0866278a10ac7ab1b3e215c3f88cb90c3e224444a912d0e2e0c3a0c7c05b029a176c08488570fe204841a68163049a09e41288449119235bc5568aab155e12246cf87ab13ba3f4c40e80df13ce0ddc1768215053e0fd41f7818f06da0bec36d85930c490bee39783eb098505ae02d810900520a6c0a6825111ae10546c68427063e05ac37d88d4842b22341768489060a0ce440e89af058905ae2c188570fe2058c0b385db1ade2ab45558aaf0f5627747e98ffb05da05ac258402980b6094410a8109274600a210ac2511216016c10a8488805300fc02d831f119e09449e3829f0052059c368814d0bde04841a682fb01f500a612883b3049a00a40de438793ce0c3c3c98550861f279c3e287c304ca152a0b5c7f102d605a40b683d707f2051c4f385510f2613c43e142db80b61222164cfbd0f3a41b441a83d907a60f3c4fa800f084600e2157c85f13090a864bc899d130a23aa0fdc979133a23ac42e84bc81d31e74437851a81cb07ec41a405b81d2105412683b508b22f2c1d98251037a2f041578a8f1ac6039402d901f1ce6476c05b82da80b72f2c5e08bb500b606344f183ed118e25e44ce80a708a5039612683b508b22f2c12883b301d210540de8bc1055e2a3c7248d63070e0a7c072811b177a02848c382a1061d03961da8251049a0ecc0748415037a2f0414f845917960abc54c8fa5151e358c54b8e7d1fa60e1c3da812904f20b2440285db05c60e5c42791db0f3a0394464849d08c21f6a072c24d076a11645e5825104f20ecc09480e9070e1ed420a81bd17820abc54b8fd31cfa2a3c6b1829f100a176c54c8fa505c60e5c42e885f23b62ed47de80e508a6278c02dc41b00b61072072c24d076a11641288279076604a45e580e9070e1ed420a81bd17820abc54b8fd31cfa2a3c6b1829f100a176c54c8fa505c60e5c8ed884f0f3a20d40db899d001e0394b374397a03e0bb4446841b13c227944f18fff128226fc02283390a6614c40408f56870f03a41da8459179609445e291dd054a42b420a83b5152e2a3c66b8d631c762a8c1f58d6f072e212c20d88ed11e2278446385b309c6126438b8bc083f70f3c03840e9876a11645e581fb23ba14f429a82a103f603a412683b508b22f2c1d982510a7e0b248ed885f10ba0e1a29fc45917962f04025832d0d0e046c5de88a7151e358c7398bb5109e476c3ce8837106a0b442dc80710b32156a29ec25110f203a229ac1fb01d20ed4126845917960ecc12891db23ba217c42e8811059221e41c3c129178242ec2ed8a8f15323e9405b8bbd01421dcc1c341fb854207ea292c427091b0fb446e41fb8a4e229c5478d6301d20ed422c8bcb04a22f0480f8bb5084e23745b083ec81d30abc1da829f049a11645e583b3152e39f42928527178203a442791db23ba0a840fd811b1cc21186276864481d30a8424683b504a22a3c6b184591796407c5da8427053e149c5e08525152e335c5488d75076607ec49983c90a6a11840bd83fd080a03a43828f230011118623080708a6b116429a4461854a09441da824d08b22f2c80f8bb5084e0ecc1d783412962118422182c911da23743678cc6891b0a841da8527151e358c22c8bcb203e2ed42928a991f4a2a5c66b848d03f514d61f3818c891b09441d7824d07660ed45e0842711ae12340f1845908c20b242ed876b0a5f1b3c0c644618096046c1588bc51dfa1182293caa504a114961da829f04a21f940fd863d01ca12745528bc0893b09341da845917962a3c6b189790fca2a5c66b8e7d1fa60ecc0948279014e267427b8083127e34a44e08045093a2f148ee88ed07520e5c293449d8fca093440882a51ac20b22072c3b508b22f2c128888f112223244638bb5084e12645e0852f23ba0ed42978bc50fca2a3c6b18a9719ae3f4c5488d75049a11645e583b3025209e42928e4711e21c5c13887c304ca13dc04189651a5227041d484ff000a127407243a98bb60ea41bb452f8fca2a5c73e8a911aea09341da8acb076604a413c8811054a0b2426890cf0bb614cc3e8884b0fb20112292c3b51596093422c8bcb076604a413c8251075e0e5c1388bc510220a940cb82c883f72a3c7248d63076a11645e5829f04a22ef40fd88c9118e2ed42138499178202848e3830f861e0e644784499922e) (q (ReplayFast.packedGroup 6 0x508a147cee9113e21b428b883705960a3a1d9c143024618dc0288c66872b01dc02488dd035a22bc54b8cd72ba62684317808b0f460e5412784ed096a145c41a884f17de4c7c5f6439991ba0e5e37b815d279d0e5603b804911ba06b437b88af15323e943678beb067e15aa10dc391048e086a09dc6ff1fea04ec1c3434386863e7210dc21b07210e1e1ae84690437092410d436d8e0e1c2c612431b97e23cf45f3430f9b52377460d42a581f20a92184c3cf09490b6e2ff866b0e9e27ba169d4330ce245c427284ad2b0e1822164c94516aa40d474f942d2a0d004e19f8bed17ce2fbc00990a4854b138444541f1809e03f4159404980ee015414f8655168a50e419f83af056a07c416982c917ea2f9c1528049007d0b4e1698055053e50e432a8b45067e0ebc15a81f102522fb45fa8ad317ce2fac5f182a5179a1ffc01f811502260e545488a9914aa02142fa8a2d1f4a17446f790b11bc10b4e02a829f287219545a283af056a07c403b82c991c20d1419f8bed17c62f343ff82b7919251f215ac42d258d0a9603b8bed14862f8a14fc7d500ed0a76972800885371e2442c8d5284cb072c97e424d8782090c85a8079080a1664a134243878218d431c87710b32101a10ac8c70e163e1a105c70d0a0d07f60388ff514ae18d20fac7491d3e2514336958710ea559c16a415b8dfe056c1e08489006f01bc46e879d084e00da0adc1f50dfe12140ad817d11ba4f1c05b8487084e0bc40a0819f063e0024225850b042907d637f92e483b7002445541cf9b520f041f681cf03ea3634213843b005623bc4768e370e0a101c2028599079e4c84319863922c611d40ed41f59b5212320edc471184107668b8863883af10cc51e41cf87da238425b41bd87da0f0422188e106d200ac4778705080e10140eb94c70c721664a4d41b18d9e0fb43858912835310841ae8391071a0f1451d8e22830704441d981a9024105ae44f87a50f461bd2062c8a1279a03ca04ac42101d23ef44fa800f030237c2036c84f05a6215c164810880b70f4c0fe4043889e21a41328980805317bc290400984a2010c6c688dd07660934014804b04a20ebc0368ff50682002417b81bd102232fa004c251049a0ecc014806d054a010c02d83af018a07bc00487870f12073c41b8e050211002602d8251049a0ecc014816b02ce01b49e3829b07da1c2c46386cf02420d3404a81410bea32944da800924be110c51a831f1e6e0322062cff50d0e363402594b11526076c1058095816e1222036c04304a20254036829a812b36346e4406d853e0a94128804300b609341d9802902d6012c090834d075e01b41fe80710682031408d867b031e06f40f1836104860254382829c812b093402183fd00e209441d783b30052012c1a080c5023606f41b0822d054a016c0848857017a19ec0e686cf02d6059c04a889111d61d9c55685cf14b6367c3d5861909f5025612683fd00e209441b0824311c2363402d800903da025409f8ca9001d0316128824d00860ff4038834111c236341d9802902d6012c02d83af028208942f680092c5203140f681bd029304fc6548318827f227c3d18183082102561fe8071012a115409f8318818b012c408828b0f3a03a42a7800f018a298a036c6cf02ce231c38585ef085214840fa81b1021232ac08d810502820eac64a4043876600a40a4824d00da09444088043009601d446e400980b604841a68009039e3c8c46290ea80db0524128804312160a6c02d824d076600a40b5816700da1c1438582250792101c1e7848880db016c0a4825100860ecc1268029075e242c0b5806d028207640c681ec83b317ac2f68497025901b603682fd031e121c46e41bd9412597a0c7c67b00964c7428f414984a2010c485829b00b609341d9802902d6059c090834d0d9e1bfc1f3859f0b420a7c2f788c70e160524084852101f5052602d81670e160a7c1d9824d0096204408d855502820a9427683ab10c9010e02d8251049a0ecc014816b02ce012c1d788d50d9e1bfc2cf85a1053e010c408811b051615542ee8141044a13b40078e5903de034465581db0292124c0ea842705360c7c22488c90ea5010e46a86ff053e0f9c2f7805b04a209341d9802902d6059c090834d02c6042416d818f063e233c0de8207054a02f40a082250f1207444b6839909fa010a0dec05b04a209341d9802902d6059c14d870b03d9063e6e6825082d7245c0de86fb0f0a17846c6402980b600a42938166806f03a41e7936900f2101c0ec8308805305ac02d83b304a21d5c0c7812d006e00a41e088dd1b1a12140ad80b70f3a0f3c41a80790636101a014c0290536016c3ab818f025a00dc0c6831f0766094424482158e1634e45588fa5155627745568e5b119211240a685db02420d340b18129016e23740a08415130617d418186270ed2450c1f78383056e1f2a01bc05b031e04b40a685db00520a6c1d982510d9e0fb4152883f02b602dc0a091b11496291c72d8d63006d063e014829b00b605ac0a682fb031e0854128805b029a048417d83fd07ce01c43678613069a1e740748319063e11244648387056a0c3c0e1836c861f016c128814d05f60f9c1fe80710f3a03a418c831f061e407a1b6caad1556367c4ee862506da0fba1c3c8c900b6184c090834d049a09441b08837045a213c15281ad0386) (ReplayFast.packedGroup 6 0xf3c9de40ed824610142038671216a45c411040798e0a419202ec015006a2fd40ae805100f20fb47fa805d11ae0be403b88c704a2352c11f830f109e23a441b879d20e5017602e848880f3005425b405d84a20172028c01502ba1d32024c1ad1cfd005637b8dd3002900be467891e802b0124017807900a2005424440518dee24dc88184dd01da03dc17e80710bfe033c3d282cf107620dc654840907ba3e842029223298d005601786f700f224dc024910309ba03b407b82fd0bfe1a0c00a805101150056038836527760b3400a840b07ba3e7c2bf840680f301dc5fa8049005e00d400486f702b205b40bb932b068a01e434186f7006a2a7424b863301a203dc03884dd11ba0bfc07684151dc61dd43f280bd139206920bbc0350012033c1e080f3084a231c38d8d4b2c2905b601a8bb682b300bc341803500121bdc0ac805d0115056601a8bb702b217ac1e088c706362aac1a6847314610566024802f0dee033e24b93bc809301dc01786f7006a012431e8937097603dcae988dd019e3eb422082f9027b45c46fa883a80f30f049c3842480932fd40d68035001222a45478c831ac62a44024802f0d0604a437b8079068a00ac83288ed0e0a048c6ee872100062f4a091c3c1233e101a03cc6830dee1b5c3a688dd277601e446380cf0e36585407980ed1539033e37b8683084a2ae41604079879e090c74a80ec80bb352c18d4049806a00240d688a9151e358ca06802f0d061bdc18d83c10c6645c420387051fd500be03b802f0cfe00d437b80491cc601e41a280cf155a01745fa40cf9ebe37f4a5e82dd017a04f4415405dab4601743828fa12339014601a82fd0012503446393bd068a048c7f590a329f901265fa803518ea2a3c0248d6300a200bc33f86f7019e028e46380790c6a31fc079871b2c2901e646e81af085e2d6416a40499ac60144017867f0dee00d41e086331ab6137485a8079080a0f6438283e3001e01245fa805d80564192024c04906ca4872028c02f0cfe00d40288c75151e358c18d8bcb1886313461287f90f16232c1a6849e80a31bdc1e086331ab642d4051402f80ee1bdc02e802f1cc619ac2ff863301a2013c01a8159035a237420a81af26322d6427293931f5a061c07e9609176e0d3447d402f806a017402888fd17ea06b400488ab151e39246b18a91145a00bc067c345019d00be9dd80cf01f22f9c2c183e1118e20742fa920b0e36276c4278317055e5854ad78a110f3a00bc2ab883480bb014401a80090dee06b402e8e6301a24b8ca2f405d835a52f45478d6300120c6c5e58c43189a30943c588cb069a31a2028c035001222ac5478d6307821bdc47e804917ea00ac8328705080a101c85a81d880931bdc9dd824d227900d603b8049006a48d437f805d054a01440d6926d055222bc54c8fa5151e39246418a971fa62a44516803f0252160c2168ad3179a2f9c5f18beb067e17d479c85db1bde37841aa84ef09e612f43e589c505d905a67468c3317ae077c61b41479d1a310c5f08c07184a31341aa87ff0bea1e2c412400d87d20032097c6ff0782022c184863481f322bc5478e4908fe301c61284f30e32412202ec035246a01dc0248051007e03e402e82fd01e32fac09788aa80bb00d491a817701f2014401f842d082a01dc02481ad115e2a3c54c8e491c063e948fb805d17d62fb45c28be3179a29540788355088e17fc3a7816917de1e24412814703ce118a0a3c5db115e2a5c66b8fd3028e221c3cc41478b06223442583d7028e2fbc0b4c63f0f3a15c44a4405d835a22bc54c8e0323ee2a3c6418a9113ba382c40e803f17da2f8c5e68a5521220d541f783f1041e0c340b6816900ba1ae20bbc2d300a104be5478e4901e103e61548051a79e0574ae98035085a0d1421f843d00ee012402880f9025e10945fa8ddd02472ab45f68dfd18bd03e601a95d300a248d437f842d00ee01240d682db068a22bc5478d6317ea033e6ee8be680a348d437f842d07820f3c252805081230cfc832408b878204ec31a40518dfe090c9e7403580ee012404895d300a203e434380350722074c1168399007e236446e86cf1fea1bfc31482470c6e130426e808b01760c9420495868117069401f88af15222a3c5168e4901162fac5f38c95020a033c0b28d43111e233c66f8bd88117069417a87872a150146ae988dd279e268437b870104061bfc7fa83ed012201dc024808b070e086c44f8ee9019a06241cb812300a220dc41a82f7096a0e4c0bb8ec9017a22bc1658a8e851f2e0c7da8bd28117574c46e89a10dee0fb4048807701161e8c14780cd16f90bd61ae809d08024d4a169c541279d0a3e14782cb9c9203c45f5428f951e31d213bcd4b047f482c475870b1835028e03c85a7080900561668ccf014600520dbc5f5118e0c3c38d844325ee1aaa09dc3c1094a1284319409180ee012446e8399035a1bdcae98ff50dfe024416988af15323e941f686cf17c62f9c7958bea81230e5402488dd0dee01dc1cc81ad115e2a647d28a9719ae3f4c3808203009e574c7fa89a1279e18a41f686cf0276086c44f8ee903120ecc5f5828f01fa0b2c04881b70e9209dc17a823f02ee0e4c17b8bef106e213c5f183c317da1e241f584e31eca26e41d442f591c2207419882f5106e213c47b8be3152e3f4c1bb8e808597227c75884012b02))))) (q (q (q (ReplayFast.packedGroup 6 0x7144c7408580022f9485d8a8f1ac61d5c0c888ef0e0a23b442f919d1a6a13444028ad3007217bc3908084832342ec5488d75100a231c0c8412580022f9426890bb151e39246b18a911aea201456987570bda04946ee87d1032223b44ed885f12f5074e7f083dd079201e420283cf02f601c20ddc87110de06ec07b41c98fa21c7c4bd41bb87c6003a0c8cdf91122223c2688cc71d121f44370884b0046075a024c049155900e61ed879d01ee4d4c01c40f790e221bc007818101ee09ea0c4c8c9123d05b62f790cc826304c45e98cf11192025a098c725022a42aa06ec5ef01871f4435c40c1874a28c41198eb704f203d201cc3db01820f3c1e993bb00e200e40bd8e84818333e426740b587b603dc03c40918ba22092042c7d112f501e61ee83db0792101a02ec00117c90146744801080730f3426f4035a06a21dc308401586a2030a000c07700022fb2009c34f0d261afc4d881c907f1000601c8035002a0944009805108b200fc309932b15a62f345f58bef14aa1fa43c488a9010a2a4454b8a8f1532385c7378a3119ae320c7d293a12ba647a402e83eb17c6118c424829b09de037427b80010d2501762ff803f05fa19b44a2805d08120b540fa95870cc64cfc007405d928a00fc17e84090cda17fc3d288a3044e0e1441e84ed12e100e65f680512ba600d4128801308b200fc99591e9007217ac44a85fd0bea17ec65e87770182031c0b68ad3179a2f9c69d87f918be01745f18a91152e2a3c54c8b850bb6382c70b8e7d19063e94768884908c6212c1de851d046a46343d9812b026213048e683a70a6218e432886cf1e9900e6ae98035002601448f4879d04a2116401c85ff16fa1ddc05580c1018e34ec0d688a915222a3c70b8d3f00ba2f345c284451da211e202eca69163a24da01cd5d3006a004c02891e90f6a00541288459007e22ac1498a91151e2a645168e491f4a2fac01c877701562f345f3833f14aa11141ad8f39192a37bc3c685d100f227f47d78de10a0100e63ce886d007e03cc2128f3909da287a009c07717da014400a8039113a17ac07995d3084a00d412888ab151e392404880bd007e004c79c864d243e017461a4013806a00e407995d3002a014444e84250bfe09444558a911c16024405e8e0f152e335c102803f17de074c009409185b2389201cc07700a2024405a82fd0cda25149dd903503121d342338ab911ea100432f85090071062617e93bb128a19b401f81fd081e0b241b284dd0a1213a205acbed00a206b401a801504a222a45488e0b0312383c54c8fa5152e335c048803f17c62fac5f795d30bb60a6c42580b510922e141f5813d07ae141c38681e51bc104f636a9286816b19c431e874d15720b047fa87010dfe234c16880b5027a40d4197835281bb17f43c484f70e761a4c06e918c83130144048803504a206b44548a8f19061164ae98cbd10da0d9428b89df065603d4129826d011204149f84091812201da067c53b0d7102465f38bed03be01440dd80bd006a005412888ab1522385c0ec88931a7a223c5478e49007e17d40c4864708b202440c88c9515323e9454b8cd707c2033c052823503a70fac1be40cf8e9a17d432384ed192a0414a318687019e455c7bf86cf1fea234c0e98bac83bf01440ec8ddb007d06ee028803f03b2232c01a825111562a3c72485f50312191c276809103762fc20eccbed00a2076405e8015006a09444558a911c16383c22c80910312064401f8a8f1c9232542fa8647007e17d4516852303be28c43c49463022612a468f80ce83bf0d3422c41d9806a09444558a8f1c92014401f85f50312191c2768459012206ec5f6803f0bea0d3414041d3845a39dc3b082d10096078c2e7830102c20a8c2ac419191562a4401f8c33183606444558a8f1c9200fc60d85f50c8e13b466981bb90da1e7486c8ec9064106be3fc88ab152e335c548834d1cde20942fe846d0685064661a8789069a2632048c077002a01440d683e1006a116401f825111522a445478a991c2e39247d280911126487c69e818917da2f9c5f180a5192a432c6f08983046a01e20c4c015067d024601a801504a201440d688a915323e945478e491522116401f8bed17ce2f8c5f5833f0bea32548658de11306485403cc1bb17ce2b4c07881290226268c0f4405d8f120e7a028cbf500a200d400a805d00ee0f044638fed04a22dc202ec07700a2017401a801504a2024403c8e93176e2fb45e685d5252e2ab46fe88a91d7e1fa40c8407980a200ac0c4805d012200d400a825100a201e45568dfd11522edc5f68bcd1d7e1fa42ea8191970a046c5f7418980ba02441f6866d0c6a014401a8405298e26ac85a409180a20dbc01a801504a222ac0288a8f1ac602420bbc8ef11d602b6221884f02a5001618b88e91c92358c51688c70bea412c1328de909ee34a400292d30f6a1eeca448229242a02b2002c005094606420b6c01517d5017601a801500ba05dc5fa807702da0f020bbcbf500ee01741e088c7002a3fb4079803504a210944558a8f1ac658545db8bed17c61ffc1a6847318d101765fa807700ba014401a801502db094474988c716e105668b884a480bb01dc01a8009002a01741f680ed0e0a01440ac8d5517b105665f18015006a014402e83ed01da1c141a287ff005651f2091c65f0cc6145c248838081ef) (ReplayFast.packedGroup 6 0x3405d847d006a247c02e803f0bde11641288bf117da1e2c3fc84451a2d02ee006847d037d00d64848035090102ce2168e85048a283204ec79d1c861f7445181a1277d0266384820a80bb01dc5f6805d03760034081803f000202745f285ef013e2b4c5f58bcd17c61fe44678355114e3f1427a882515222a5c54784d30f121eb45168dd51c922fbc43680b3287a0494408863f04a60a7c5cf855d05060cdc04c40b395a617bc19f845f17cd02760dd800d007e0004039405d97da040c006842d06ba027420081bb007e01742f78743013e2fac5f187f9114e3f1427a8a91151e03446ba8c83071a0ebc078819b0166322c482800f0886143442582c70cd202ec0828b85074e0d5c0b440f186ba10b402e81bb17d60034081803f0ff213d4068838d075e1d0c4538a991f4a0f0c56a8a8f1c922a5c66b85ef013e2f8c078833f17ce0714094876506062fbc0c983eb09790716216800d06ba027401f80010f3a32f410f82f50832092a081cbed001a00fc6ed810282d312bc19e41038376003401f87f9114e2a440df85ef02060f840b486d10745040e006803f03761fe44538a911aea06fc68e816d0bde2a647d28a2d107e30dc5ee84f50da210b41ae80d11f8a0f0c56a84cb020605943578565142606243d441bf800251c20ddc2a90019021e2ae808680471c1411283c9004506de3c487e911562a3c6b18a91169a3e2441286490a0d062644c8ad10039060636d8482815f17bc6ba80ae82f71b3c1fe83e70c3a187c03882e5067902be516861f015e44fa0aec34d274d03de3248a3081831a5c545407d95222a3c6b18c832222000c082812904010036006807680470f9c0f0400d804600340ae8bf5000202f45698be517d62fb48ce8bef114e4d645488a97151e02d46ba8e171fa6335c6b18251176e38ec42580251f0e56c44788891014a0c4cb168781047626ec19c888d08a216da012c1b3114e2a444258a9719ae38ec5478d631fa6385c6ba87890e2a1c5c012889111920294b16823512f61f341839550804b23b41ce8514804705ec006800117ca2fb43fc88a7151e358cae9879d02ba2fd40118933203e02d45e68251176e00941e4818910e221bc00783d5030203dc13983e710620f4c9dd836508d500963fc88a710922a647d28a8f1ac62a4470b8d7515a60cfc5f388eb062a1acc3b9807d014a08f411b402382f600340008be517da1fe44538a991f4a2a3c6418d63152235d456995d30f3a05745fa884f004600945db81b704a203020dbc00117ca34e45e68189118e1b4400a923103f61d920c4d353036d03061a6885f10ba213c3fc87050e161c5c47188e907920abc0418f891056267c3248105018246241004025aba600340ae8bf526ca09542c480b4804700345fa885f10ba05ec0008be517da1fe44538a8f1ac62a445168d7515a6057419f8be71a721dcc5e684e303122edc03e86b880430094010802325b62b2a0dbc0e507fa10c446f419185262b2a0c4c8d5016a10b436781b682f700345f540dd918e14b205ac8d711aa0f9c91a4085978e3b945e040798a0e01562dd86492c5900e616e8e2f23b602847c340338bbe0ef200ac5ef0db2570a006c077010a574c006801517ea2fb4128800117ca0ebc02a87d502362fbc8ce807900661e2446385ef179a4384ad1403386ba10b40c8401597da2fd40008be5010a574c006803911522a3c6b18a9719ae2a44019901f179a02d4463847f0bde25e447688eb0396141c27b801517de1e245458e3a802b34a45fa80b5118e00045f28ad31c2e18f429187b502f603742818b9f176e08ec0c4801480672fd404295d3001a213c8ce80330f3a0c840924189a1061742092c51118c900e633987e5017a0694288879d0a3227fc11c400d97ea01dc01c800d17da1fe4ada400d801a2fb205fc21304cd003642780390312574c042852300022f945f38bcd233a17b442b885d10be1fe4453879d151e358c72489db055e136c500800d07b602fc12887d500aa07dc092400d914e2a3c7248d63152228b45f38be50bda1c6c6ee904b094e140421584a3001902fe4538a8f19062f9c5698355222202fc2154125ab26039201cc07707c2574c3ab800115a62f945f68be70ff217b44538a91151e35d470b8d63024a482c01c84d917de09445db878910962b2405285431bf208d437e81be824b00045f287f9114e2a3c7248d630bda2b4c8ce8039118e1c6c4ed8124802b17bc6ba8e0b1462005426584ab0f661a841b54191941e0e2a019c511055600cc143417b8a2219cc14382e710221cdc01986f918c60aac1b29599064e24a42094085810a01da06ec79d06ba10b482b825516720b6423240398f3a0f6c01c81bb07c60f7c9a980e5001e10c40bd82d7243a20f41e98364810b02145fa407987b601e41e79616810b574c5f18bed010a0d145f680850eae00045f2819109a242ec5478d63152e335c4028ad3089e114406e88eb0e0a07140e985ef0391074e38287570dde00e414d8bee838b482cadf803917dd0376228844f00022f94569884f233a2174474879d09c64d4c0928be701ba074a092c5ed01dd02163ab800117ca064485d8a8f1ac62a444ee8d75100a0494476885f010a2f344778d3500022f942688ad306aa07140b685ef0e42027c3e884e30d460ba41de41c586aa23bc3ab83db0316)) (q (ReplayFast.packedGroup 6 0x58a40a4406180c200020acc0010f3a06341fe815387ce01c40748318804f378c5478d63004e303414b8dd91b51009e6f18a911aea06b40ac8153171e009c5c341599782009c5dc41538bde48c424a82e08157017459c902f04d60c8c4fa405d8f3a061c451851700bd01665eb8d2b203d00e60008059007201741f680ab011619b40a28aad1bfa4b940ed41458216567c0ef81d92ac902ae02e83ed007200ac02c810b01e600240c8932b11562a3c6b180ab028a51acab281d902b905161f680f3001222ac5478d63078200ac0008143aaee03b601b949a81570f04015863d0cda028c63f9577216a135202ec03900b202ac047805d021603b45568dfd1a960f2c45340f3a5ca0002076c001086e0f140b5808f0056042c11f830f109e23a4abb881125ca20d438086ff0b720c2c108862f1cd9023e00082fd019a023a055c0390056042c00488ab151e358c06780ab2b3e1c2c0ef40cf91562a3c7248d6303c102ae000810b007200244558a8f1ac6064401580590a4618f433682fd1b1a01ac7fa870106820d8cb1480ab014602f4abb847f0e421bac38590c518662f0461a85070ba206ba051c8110f3a0dea035c9d7000100e6085800103ae016408580a306d2042c00488ab151e358c54883e10a46231c035823f061e00e4361800512e501ae463810b001222ac5478d630002109c33685ff05fa07f4035836306ca033c05e80dd03d230da067cd3b1f423c343828e110819028e0008427091a042c00488ab151e358c000842700b2231c05181448193000421381528147231c0008427021619b42ff80a31fea1c041b1817706ca061c3858ff1186a110c6b340598216000402c80df0f3a03cc00488ab151e358c0a185ff11460d2c06491e9019e06f41f685ff0002037c3ce80ed02b20f9431883d51c0a579c95741d98892073a067c02b021600244558a991f4a2a3c6418d631522385c0d6800908fe06444bc809709c6033c3858c33171e2f5c5e08ed10d71033e0c880092c3235545ec80cf17050326000805901be03cc0a185ff001222ac5478d630f3a109c3c18517049e07941f6862d118e05dc197870513ea19a478680c88287042c00488ab151e39246b1814303b200ac0f583ed02b107ae00481e1847e0c3c47496191aaa0a3a0acc3c10c66056431a41d982160004213813b118e051611f80ad061d04ee292800081e7000402c80df009e06b40858437078a034c972802b0d9e0fb47fa87010dfe0d049d6824906160acc31787d7049e07845478a991ac63e9411f830f088623a4a5892532c310166085814503b200244558a8f1ac63924810813b0bd60f040798fed084a192c31388c704ee08148658a3700b239aa09dc009021622ac5478d6315323e9481081eb028618d40c6805d027507ae08586cf07da231c13b830f0d8623a46704145821617fc0ec800911562a3c6b181452b3e077c382870b07da03b20a2c10b11562a647d281ad03ca1b3c1f681e9186e051460141e990a6085466941e5821606320ecc1ad03b20786856950e83b306b413c810b152e2a3c7e98d6303b2567c0ab81df039e0ccc41f913883bf159c5eb41d98002075e5bc8ff5031906fe5c98b91037e2e020e9cbaf1eca31120e5cb9102362ffa0e4cc0f13f2062a0e2c009178e2ed48a988aa82d305a431040c180122f1477e91dd04e2359c49c81cb018106fe1a690c6817f07ac05f9128837705a422e419b81b6420c1b982ef083d062e6098dd908e105ce0b9800083031fec608865914822c545e88297174505a606d847880f722b45478e490e3a2a446ba801502da320c1a6807b146105764558a8f1ac643143fc8c83012e11246aa901f2222062c15781130c82024208fc1131cc9017602e8ca3151e358c8a8959f0e363082085caa5000101de8ac8d1280e745540a3405d97c22f745e9952b10a60cd2017c5630019007e38684ef0ec900364b48507022e240a000c07700ba00bc006800104a2116401f8191003e2fb44558a911aea2f942f78e17151e05b45f5807317de4f8c30e834d0f120fcc22282f2803f00fc834825111562a4470b8d750322116401f8be5002a007c467921f0da246ac30e8bed0cea1fe405241038da20f0c30e87071e723cac7ec818109ad007e12888ab152235d400a8a971baa06440818beb00e62fb491893e3198a2da48d5861d069a05b490a87f917c6132c1cd81ff0a3a046c175801f173d018e4e28062820722ac54c8fa5151e39245488a2d1aea057405d8beb00e60cfc5f38cc50e4e1a9a05dca991f4a2a3c7248a911aea30cc1d68c1c80f7212c03d4035875a30ca017c077006a01740068251121200fc4708001017602f44568a91152e335c12c932b005e040c9ea826909f2213c3d78a310bd617bc6bf8c0f05863042081c0bd115a12e454887af146103c63fd928f17a102ee01a800d121202ec9ea826901e2211494e40f1801a02ec9ea8443121209a439a80351a02017422c8251007e000481a80bd0b4a17244568a91152e2a3c7058d7519ae320c70780f10bde00541a68a31119630fc62283a707d625ec082810b0cce19dc5ca40f19826232c10c40bb806a01740068459007e238400084b91a02094405e88ad15222a5c5478e0b1aea335c7248e0f017600541a68993119630fc6108c450e3a0fac08f40bb982630444658aa0806b) (ReplayFast.packedGroup 6 0x497282e704020ff41f38151061502ae055804f00ca009c085803919462a3c6b18e4901ae03940de901f1ade213c063946881cb042c013804f015600e46518a8f1ac6035c6418a9719ae2a444ee8d751c16019413c80cb017a016438b871501ca072409c8d6f02e90726adc8bd081cb016438a8717017a0f240728139218a13dc2298d4512fe05ee4648d6f225244441aa8449048104e67078bd917062f6c42b83eb26221a5c257897a81cb303438b81d681af1c2c38d8bd7183635bc80f80d7186902ae0858039004e019402780ab19462a3c0728e491ac606f480f8275109e031a072c04f021600e46518a8f1ac6586454c8fa5152e335c5488d75004e0194000843701560284072889111922f645c187f92d02032c15d885713ce05ec46e40cb818e076c43883d48157328c4638a8f1ac60394abc40a185be376415b8bd0809f000403283c5086e042c01c829706ba2acc0278e91048a034407f8c7d243a110c22b8e21030e231c2f780a10e161c1438d8b8f18360eec0658d671869028600088ef155a367c3dc92e480cb009c0858039001206444558a8f1532358c7248e0300ca04e4acf81df02ae071438287110e16072405580a102e31efc0de40ab8ff2567c0049163107e02aa09cc0650072042c00488ab15323e945478c831ac62a4470b800107c20a5c66980830e2204e41df8c208273042c01c800911562a4470b8a8f1ac6320c54c8fa500ca0f84000829719a6020c3828027012a380c0c88139118a38bc4718c3f01421fe4055413980ca517c0858039001222ac5488e17151e358c6418a991f4a01941f08001052e334c0418705004e148c04a8e030322028405e91631a0202ac41f8931019f145461e40ab987e009462240a18792002440885110402041478682730eaa0104050883f19962e42050cb9510fa04e2041c19100123c8c5ca8bc7069a3ee48698f6b2d020bbc18287c080cb00e4085800911562a3c7248c831ac62a440c8802704f202ac995806502ba020c0de90c51192407c22680a710ae13dc6a280cf014251ac115871111d230241468f8904cd033e004957d1155020e085803900120644055932b004e01940ae881d11562a3c6b18a9719ae2a4470b8d750792033c38287170e2a075c0ed81dd11924314060808308a646040b2897f080a05c43678cb88107042c0048191265605740ee88c9017a1c5438b88ab151e358c54b8cd71522431406080831366407c46489dd1c2e23a442b85bf07ea30f420b8f890589077605e8bd9176a2f6c42b802483b70f24173879d129a087c786933f07a609ca0ebc8ab151e358c5e88d6f00fa30420aed21b02b9033e0558039021600244558a8f1ac62a4470b8d750322009cb0c80e5112223245ec8bb517a22e0c15387f9014a3b04177830480cb00244558a8f1ac6231c032870b01ca033a032c00911562a4470b8c0d0bde0192072d57711d6035e4278036815700e4085800107c20a5c0c38095801222ac5478d631522385c46385ef00ca1b44385889b015e23ac6f682ae80cb00246198b8f178233643fc834d1ed60774032403790222a0a013c10b007200046f18a8f1ac600dc6698027078a013cacf87050e161c444b983c901e60ff41f3830b00e24b54b24954d0682092410081f0809f000421b835d156612cc7484027821600e46f1803719a62a3c6b1813500020024013804f2b3e1c1438b871112e60f2404a9163203e536204acde3152e39f432f807d09da1632027c001021600e401380371bc6517c0c88cd3151e358c09a8297015602540eb804e8157378c6698a991f4a2a3c7248d63204225cc3888f4505c502560858de328be06446698a8f1ac604d41e4809507ce013c38282010cbe3c3406b8272812b0f246f1945f0322334c5478d63009e1c142028f0d0401013e0088f231eee30fc1bc8b94806f042c01c8de3151e39246b18037012a02ac02781bd203e213c42b80c728d209d2063c001078a10dc3ce92e500b60ff4774957101c9013e0558001006e0f1421b8039009e02cc07e88dd07fa0f9c18580712c920dfa059c3c900021e7497294b91146076477440ab812a000401b8437021600e46f18ef7152235d40558a8f1ac629c459a8c0c81572f5c5ec8bd1198a2f3a04ac001006e0f1421b810b0072378c5478d63026a013c1ae80b31d2203fc6878c7d088611ec06380ab061e0252063c0fd25720ac201bc10b0072378c54c8fa5151e39246b180010012064401381872656031c01b86cf037a232480f90c502ba029c44d888509c646c43b58c1d1716079c35c41bdaaca53b201bc04f006e03f40d9c00111aa0ae446e4037821600e40008027030e03a42f3800111ba363421c8037079e168c1a384e6818f042c0008039004e061c0d983fd07ce01c46c683412c52031c000810b0072009c0d986cf030e378c54c8fa5151e358c09a81bd03af1c140eb415d986605745eb41d987920f4c1c484be83af0f2432f866320723c3413941bd84ea3232063c3c90f3a228cb1580c704020f542019594836700040858039004e061c0de81b280fb232431e8a8f1ac6355480f84490e0a01f20d9c1911bc62a3c6b1813503ae1c14b0c827505762f645da8bd103662f3a0ebc3c9080e101481c9544837b00040858039004e0f24076418780c20526000842707fa0f9c03882d10682))) (q (q (ReplayFast.packedGroup 6 0x2c5e0834d04fa007460d87230a0e009c0a4818c804f2b9c5478e491522047c2e8898c803b042c5e08001016e042c90d8c5f15221fe400082971f122a3c6418d6304fa25e4573801d11d6061c62f8a8f1906358c13e8979152235d438f801512f5007657387f910ba34ac15784e30236192424a80c28017009c0d2907d0016007401c8fdd02ad00e6085800b003a009c83e8c5f151e358c0ef959f0e2e1c443858a9719ae20fc5ee8079184211241e481cf00f90076005802720fa0694085801d007230cc5ec88af119211245478d671ac630f469c8da9003251aa027c001086e013c385848c8073009c83e810b18be2a647018a8f1c92320c6b18a91034a002c00e803923ee019404181bd203e2324894911106aa1124739844d00060abc4fd8107174a174412b80f6810741f462f8a8f00ca2a6470191f71906358c54b8cd7152235d470581a50c7a020c38587170e2a0f2400c81d7027223248628d6f225244441aa8449203e000c2838bad04ae041c3248090810741f462f8a8f1ac62a5c66b8a91034a02846aa8b9d00d20064abb82bb111e403a00cc3c90f3a228c7748e4307a6145c07a80190a8a017a034c8c70da226741508ded015d01966418d63171e2f5c02c95ab2252407c60d8253109e049407a809c8073009c83e810b18be2a3c7248c831ac60694005801d005625e401c81cf014e26742248507159e2e745c180652aca2f4c83f8f1d0c8617dc2fc808280cb000421b804f0dd62372027c5ff005606947c39577109e1e7404e88a3019a03d201ccc831ac62e3c5eb961900b256ac894901f1fda1e7460d8253109e0d7c1958948803b41f4a45932b0baa2a445478bd717b22b3c5da8b9d17064c9c70b8d63190601a405280a712f2013a005c03906ba0074013907d034a042c00080951a1630fc6198bab115e2a5c5478cd71ac6537c4978f23187a110c385946b12de002c51d806524c5025601c835d003a0004213802720fa042c62f8a97151e335c7248095107e304c61b8b9500f2035c005959d1841035e2f786d10b150256013907d0216317c5478d6300720d7400e80010c2a334c0e7844318fa25bc51d9263012a1c2c1f689d2812b2a3c7248c831ac62a5c66b907d1e462bcc5ca807900ca308499d907f112217dc2fc86430542020e12b856280f306948b18d0103a501962ff8311114500e6013810b034a522c548801d19a62a647d28a8f1906358c70b8d7507c241f401c94710322020c38b871500ca342c61f8b9117862eac49780e11086113c315807880cb517c5488e17107e2ebc4018b948073009c0d2948b1522382c00e8a8f1ac6385c83e810b19a6069401c8d0b12660da201cc10b19a6073c0008427034a00842468451089e1c2c042847f1e460d34271825b175d0076013907d034a042c000803900ca229c5488a8f153235d46b18e0323ee025405a88c70e161c8438f871b1866303460d89790bde13dc69480ab0886359c61a80d9112e062400e88cd0d42132c28184aa81570004213902f0155025601c810b004e01940d288a71522385c06b870b20fa2a6470191f7152e335c6ba83e1012a03944988b9117862eac0a78dcf1ed630f417782ad02a1039604a80390216009c03281a5114e2a4470b80d70e1641f454c8e0323ee0f840728b8116fe08ec0a780a5210206fa072c0950072042c0138065034a229c5488e1701ae1c2c83e8a991c0647dc6ba83e101ca223c4488893029e05c2072c0950072042c0138065034a229c5488e1701ae1c2c38a907d1532380c8fb8a8f1ac62a5c66b897901ca200c0a780c081cb00e4085802700ca06944538a911c2e035c38b870b20fa2a6470191f717360d340db814f1759025601c810b004e01940d288a71522385c06b870b1746053c32c8c110ff62c52032c039004e41f40d2810b0002034c09d948b118e1c2c390871f15222a3c6198ae717822ea470b8d6312f2019201cc039012a039405ac001084e0d7405a806107fa0f9c03882d11fe2388c23b8ede81cb042c01c802720fa06944538a991c0647dc5478e491522385c1f080d701ca03fc0808b8b17222e045bf81c70bda358c4ce80ee82033d145d28bbd1006307207fc10b004e00e40d288a71522385c06b809520fa2a6470191f71f4a2a5c66b8d750002109c1f080e501fe040444788911126053c0f081711702071c5bf41e1987a215cb02417182e2200c0bad1dd162a2f120b8cb9b27422d440a8c3051d81053e08581588203053c83e81a5114e2a6470191f7151e358c54b8cd71522385cb0a8f8711de24e4053884f0886040409280c1175a30f411d8e8717250406628831d1e96040207fc0d700c21b3c6708bff17722e1c4018ba081cb229c5478d63062a2a6470191f719062a4470b8c0f17762e8ca48834d014a025c053804e81af30cc6068b8f1782200c5d44095804e06940858039114e2a3c6b183e1118e58544778443012a02ae000835d18fa3fc407f8216812b069483e847f114e2a3c6b188c7146e23bc54c8e0323ee2a4470b8095181e2eec5d1845100cb0d34027c4e304b500e60008427004e0694069948b151e358c09d88c702ed009e055804f021600e46518a8f1ac6567c0ef87110e161c140ab8e49152e335c5488065004e062c07280d702e103963fc959f0e2a1c5c6ba8e0b22c6407c09c40d78792) (ReplayFast.packedGroup 6 0xe46b78e73203e213c02780c701ea02745d2404f83923584600403d80020f1c21b9239023205ac06f80251dd228ec07a93791076390c5b2402b803a000400580210062001462f8a8f1ac600ac62f8a8f1ac6000421b8031078e01240538c83152235d47058129004e26744bc803d0a0e4b94367804f089239cc001901e809f2b3c5e88bcf2372027c11886488093223c44888c917a22f3c744886b08b900f662f8a8f1906358c54b8e7d152227743fc80a7133a25e428384e309ee37b449d8d4502f6011401ccbd11ac22f3a015c001078e10dc91c811902d6037c012821d009e03d451d8ce516ca20ea00ec0010016008401880050252042c5eb8bfd003a0ee45d480251bc630345478d6300b2407c972884f0d9e031c2f7809e804b00046e1894725c900765eb835515ce317c5488a8f1ac6320c00e40218ff200140058129021600249958c5f15222a3c7058e171ac6320c010801d004a3a34acf870b005e071403b8279005500be0a283ed0ce2022a012c0250216002c094800500124cac62f8a91151e358c64187f91c16385c010801d1aea00bc2ea94e92a462ed47fb9081219e58b4033402f821600140048c5f001604a49958a91151e358c64187f91c16385c010801d004a009c54c8fa5152e39f46ba800104f20f44015889111922ed45e88291014a37e4b168bcf046a08f402587cd0d9e235446e81b30876121c408818f03ba04c47dc823680571fe462f8a911c16385c0108a8f1906358c4ee80a712f2025c271850709ee27846f68d4502f62ed40578bd0804f2a3c6b1870b1b5234e401c8dd8803b486c5eb801d012e112480f863d000500963fc80090216317c5488e0b1c2e00845478d63000a4cac0058001016e0074085800918be2a3c6b181cf08920004085802b016e002462f8a8f1ac6073c01283c107da55940a140258012317c5478d630ff22a447058e1700423924995870b0ff20a842248bd30bea047c048401dac32306c38d815c800b0004213800b021600740028d0b187e30cc0128031078e06b46f18bff152e2a3c54c85db1fa6358c7d2888d125e0cc47258443091e1b3c4e74025803a001461f88c5021630cc6858aeb001604a40048931178600940d28bab29160854519838f15222a5c54787050e221c5c38a946b1aea335c641850709ee0f2442194df12d630f401394710bae46ac08b808904ae0152013c6710245009661f88c5021630cc6858129000209e4012813b052e22ac54b8a8f1fa6358c4978f2328d6009c40285db0665009e61f88c515d6072c68080ce804b30cc10a8277017a20140e54005803a002c0858001000a009401883c706ba4834aea8e91045a034441f8c03182600bc74440258ff20f84004948b1522382c70b8cd3004e51c40128021118a38bca4680a4804f1fe4004948b1522382c70b8021151e358c00084270c2a123400487f9118e021423f8026800b0074005800107a20014018835d241a5754748822d052e034441f8c0300a200be44a845c800b0074005800902160f8462f8a911c16334c00087f91c2e0084213800502760a5c01288911c5e029411a823d0a5e1f32012c7f918be2a447058e1700422a3c6b180a712f22674271850713c202bc9a2400598be2a447058a8f1ac6334c3fc8e1700420f4413c8129010a037438582151b523c8c0cb8c0302360014610401d8016042c000801d186601940128031009201fa012c01d00ca2eac1dc81a5021630cc57583e1001604a4a45893117862a4454b8a8f1aea385c66b8d631906009409d80b10186303c61e81e110ae1f9c4f3825f111e22543c9803d089e114415f962d005e138c4f0819a804b042c61983e1004a00e46074065803a01e4004806480f3042c0c3801d18660f8400580010062034c6f18039052d0196085818718660f840008025052e00e44554025821630cc4558a8f1ac6020a00ec00b0216000400e8025001200c46f18a91151e01946b1807e804b0074005810b18be2a3c6b18079004a01fe000842725ca483451d896f0652388c22189f5034e36a409f8ca8804b042c005801d00f2317c54c8fa51522385c6ba8e0b0ff20f8409480010042028409d80b1018602544478891018237e406c80a52c5a009411e807f01021c5411b40d982ea2e6a012c89118be2a3c6b18a9719ae2a4470b8d750ff20294b16823b175a215c01283eb12f6114447840c183022eea04acc5f1522385c3fc8e0b00422a3c6b18a9719ae029c4bc899d012a138c28380c113c202ba061c0010f3a054c0c640b18002109c0da40af9c2e35d41a68f890c9258b4412819b0ba1025662f8a911c2e1fe470580210129028662f8a911c2e1fe47058021151e358c1f088c708fe00e404180959746009c5dd4083918e1c2c000842702ed01e662f8a911c2e0f845738ba900ca2f041a6823b10920bca032cba91aea382c000803125ca034c9068bfd0d9e303411691b8804f317c5478d6312f2320c3fc834d04fa08ec40084e301623fda00ec001084e002c0858187003a002401880d306ba378c14b88dd151e17bc06b86cf013e2ff200ecc5f151e061c1f08001003a00e4013829680732a3c6b18a910e1601a2013cd630002109c09d88c70e1605da00ec001084e002c085801d0062034c0c38bfd052e23742f786cf013d00760858c5f151e358c90d89791906)) (q (ReplayFast.packedGroup 6 0x2e64024810b008a305c621803917660ee48e48a8f1c92320c5488d750ff230ec57d815900322f8461284b906aa3d140878cc9219e12bc01691cd002d013e024810b0006011460b8c4300722ecc1dc91c915323e945478c83152235d400e8c3b15f600041a48c07281a212c2ed815906b22f841aa92e50d9e18943b5884909de064c3e540498216000c0228c17188600e45d983b923922a647d28a9719ae37545488d75151e1fe400e8c3b15f6000466285ef0da213d40b68c071f8a0f0c01884cb173212bc06a883f009231241f5865b10961c343e04049989a39245cc8fb5184a305c2f780d10da2310c0248be1119e0e8a024c00101562b544fa845516da0c8a022c001003a10dc2468003188600e45d983b923922a3c6418a9719ae2a443fc801d15f600040228c4905321e24a6f825f162a313442c80df01a6148c0188be11732233c1aa8b19212233ec73784ff088e041c1304045800600e45d983b918861fe4000801d086e01145cc83c702aa0ad491c803d01ea2f846268e4300e501160018c4300722ecc1dc810b23922a3c724801d18763ed46128425008a13ac06681ab18990116001810b1876310c01c8bb3077247245478e491f6a3094212801d01ea390c0d591048073000c62187f90002007421b8039008a229c5488d7511ba305c00083c5086e1b3c19d83fd07ce0924185838b01a23ba431292d500620d22022c001086e123201cc01d00020f140018c430ff210dc0858c3b0072305c2f786d1114e13d454880d11aea3a4464b835d17c2233c3d440398006310c00e810b187600040228b992cb200e462f8a8f107e39246268fb501be023c6124045803a00041e2843700060554a1c82b5007a051a01ccc431732596462f8a8f1c923ed461291050057000421b83c51d4203143a792e51146252437f87010a2e0c2c317805e803b000ca06800318861fe45e5810b03462a4470b834d00122bec00e8039182e00ac5d985d504762004424837101c6019a015c10b0006310c00e8039182e00ac09487f91796068c54c8fa5151e39246418a9719ae39f45488e171aea0d340048c3b15f600041e8818717c246040228c070096012461284b90a6e05fc8678c4910220a2c42586b901d21f2c027800f1f5e03440f784e3195604148e6404980962f848c083d1069a310c3fc8c3b15f60f2433d811b18924e841f588490d720f5c02780d1205a057c02481e3020a1b3c41587650b561daa027ce4f231a1ec4289404980960f44094815f024e0414990882b080a111c3828236808b1fe414883670376209201cc02b00020f041f68027092e526a015c0030ff22f2c08581a31522385c6ba834d00122bec0158bb30baa08ec4008371033200e460b816d00cd00e6085800317960d340158bb3100200243fc81a31522385c11d8371033217540948a8f1c9230ec57d80010c2602dc612836d014a17d48ff8825242a039c3c687f68057000c3fc8bcb0216068c54c8fa5151e320c5488e171aea0d340048c3b15f600ac60b80150bde13d436880db1f8a007c1e186750072309403d88cf014900e60948afb0c7a1e04006402b80020f44094881d00062f2c08581a315323e945478e4919062a5c7e9834d001230ec81b80b7184a0db464a810500561a1c025816103c6121c4ba402b984a17d4181836d15f6301c07c85db1e76260c6f0914300c60bb43e5401d8006310c3fc8bcb0216068c5488e17173200740158bb32986200c09d8c168057000c5cc8c430ff22f2c0d18a911c2e35d41a6800915f600ac60b80e106f24a2a017c79d03b6204428883e51cb900ae0018bcb18861fe408581a31522385c0048b99003a061c5f08ed118762a3c7248c83069a2bec1e083ed004e01ac61293af088e00ac62481f90d7100ae0768000804f0fb41e0800101da037a00ec0031732310c3fc8bcb0216068c54c8fa5151e39246418a971fa62a4470b8d75001230ec7da9231184a305c2ff801d1766530c010866d00ba3d2462440218bfe000407a80df07621e743c1401d800630940858c3b069a310c57d80011092008429180a305fa31246c68789003a23745f086cf119e007c1e181ae8043310c3fc88490bfe20741a68afb0002301c06f85db0f6a1e7409e88a310960f5c01086cf19c2007c1e1809900c62cf2010c00101be1e7446e819522e2565429c401d80020f8421382f311ba08b47fa82d106c1001609d8004801728ec075824b0f4601bc41d842907a500161f6812f2935000e002800b0252042c000801d17b2000c0ab8aad1bfa00840188de2804300242ea90bb004222a40e580bc800700740028bd9089223240858c33001604a4000802b006206b401e8de3004e51f45488a8f0e221c5c6b18c83239635bc4278003187a031c0bc402b803a00145ec84491192042c619800b000200242ea8d67187a008405b811b1bc6009c6aa83c90e2e01f2010d46b1aa90076002800b021600040108031003a3a340158de3152e2a3c73e8d6319a6029cacf818b004e26744bc87050e22536427b897322a235bc69483c9261e3114276850506be19a424d838080570074000800b004200c4002810b19a600ac5568dfd21760042015d59f0e1600ba00ec01d000a00840008437001600c41e3803d0092378c5478d63014e2a5c73e802b0ff204a401383b9133a25e4271893b008a) (q (ReplayFast.packedGroup 6 0xb400182f1002220442918007044a059c3da80fb0282058c000812d0bda005c8e38f450c8e044c08884ed0076012c3aa812100120d3400e8187063e2324739844924be2ab4555878f0f1a17447af89dd0aa2266c894897d017e0c340e0401d89da000c0b18001118e1b4400d9537136a497c2608a35155a0c7c274842703e5006e46384a90ba21a9c96682a0802f001c001812d044a059c0a08a271cb62ab4739831f00d2061a008c0030912000c0858167000200b417880110252005c0ad80251b1a002424680030252005c0128121069a059c0a685db000e06b411281410bea231c7df801d003628c45138a4913060e0a00dc003000e05040d68167029a176c0948017004a04841a6801d0bea231c7df80fb0f1e1e3400d831f00a60cd40568a80803b231c227885f021a0c1c4a1401b9ce6112c5568aaf00a63d7c7e9885f1679005e0018167029a176c00381ad044a03ec0a0816304f204b40e180170bda0bec0898187063e39cc92f8aad0d76281c49d96268023042c016800305e205340b380070282044408780170022000c00092e501a6131c0d840118002000c0a682f1000e0504088810f002e08940b380fb0242002401388db192a0cd4540831f144e213c2218427026e004200bc00302ce001c0a0812d05f6471c0c38e5b086a0c7a003c0030912005c00080070036023c06f401ba87200aa003c00301f6000400b84371b9200740b382f1078a18f413c812d003e042405e80210a46006c0c382f1063e232407d81090f12215c09681630412407c0218aad15562abc5588a5b0f5626d456c8fd31f4a2a8c71d89e70be2001cb1c826e8037215c463870b00361b44ac188ea8043000c00084371b920bc40a680fd000210dc46e83c505f60cec1a0825c803f000c0968001002e10dc6e4801d02ce0bc43ce92e50d9e007c01d80cb006e0b9c6968111118e1c2c2f7884f1672094c4759057155a0c7c6cf8f5f0bca187c0999128803f000c000812d003a059c00b84371b920bc40a682fb016500760b980178216000c0008017121600c4244401780061224009c0030242004c0b780fb04760694178816702c600240cf85d5069a005c096801d0212097c3c485b51c7629945358a6d1c2e449c7d289d91096200c1ba8cc30112038c30d88e7045d007600182f10026067c00b812d0002109c004812102de03ec11d816702b2231c38582fb0bde1b440c1814d0cf6144400e886f1c0a27d408e902f1672199200ec5110f3a06940928253034220f42ae85b91be61a9c2a98a35008226941424017800603ec0b78121000217fc05b80210cda017408488570741004e0018013025a0484004801700060bc40848857069a059c0b180fb0f12006c0c3831f119211246b78943155a098c4e3801f1369006e463870b0051005e0048013000604843ce8003069a04b4178816702c603ec00b811b029a06e40d682fb030e0c7c464801d1c2e3e2400d801fa302067200ec9d1140a2aac13f401b9aea28c4b168168802f000c07d834d025a0bc40b381630222038400b83c9005e061c0a681b9035a04d418f88c90892369c7058d751c2e3e2496d8f750c42460411e86db0065005e463870b05f648c40a68a191ed200da009c81d00060bc40b3812102c600042ff80fb00120d3400b810901be02f442b87890cda01ac1f68ff5118e1c2c17288eb0a422ab455585fb0f5627747bf89e7045a21241b0801305a20c7a00bc003000202dc004811101f617fc0be82f102ce0484051814d004e176c463870b002e004436781b111a633842248a47063e358c0bb4011945a385c00182f102ce1c2c46385db069a058c00885fb1092063418f8d3911b62ac47d287690ec204ac352837306ea46341778056802f1e740008a4915561da447588ef1a72078c4278443063e109c14a87828023000c17881670e16231c1a68163145a28c40c6831f11b637bc0838478800700040018d11001b042c008800300024f1c0064011800611640088289034a000401f87b500360754382814b15222a3c54c8d751c923e940078cd312e64f1c7c782bd0bea51c4b1686d1192a17d4081884b045d003e00081d52556242c436879d1f2a0c84831800e8023005c008810b001b000c00e8009017a22a45488a9719ae2a3c6418e4915323e947058e0f001a340470b8459007e51c42f786d1069a13d47e28a31119e007c4658c3e803f0fcc052400d9aea00240008459121600fc470803109724e8c99580f1001a30745ec8035251d00366ba86d102da0e6c36883c3235648c4b16801f007239dc3ae800c807312f43e583eb082e2f6a018d30725423a7c7be401d8012000c0008459007e303461a85ef003a081c6694011802e0024001800108b200fc47087b508b6006c0ea84b90e0a00744558a91151e2a646ba8e491f4a00b4008881100621fe416f8103183900c600e88ab069a00c4465846f104a02ec6074031951e39246098c212676012c54340118012061400888ab15323e942ed8f2928e100b600081d52556242c436879d1f2a3c2200ecc3315ce303490f8c1b0ff201ea00bc003278e0002001c00318861fe4000801d086e00e45d983b923922a5c6ea8cd7008a305c024801718921e24a6f825f162a313446e884f110e1b3c1f3805b05063ba411687b10e51005e001940d0006000400e804f0062) (ReplayFast.packedGroup 5 0x455280090016001c006800302ce0bc40078111000a1c2c01183ed2c2d003e000843702aa00f2002c0090016001c000800d00060bc4069831f1a722ab47af8005041a11240b78209076e332488881412796041469d81ab01ea390a005c003025a059c002816f02c60004004843701f600340d28dc905e2002c104831f1192003c009801702120044112801480230f24008401790ae143a00ac009000604b40068001086e3724005831f02c600140b380fb05e2003c009820d1a722ab45588d9f1cb63e9400a812925ca0f1c367833b0c3e1d9417280d103263a4480088a10022050200ac16f022200641ff81408027000421b8dc905e200140d2816f0bd622542f681410022042442b8e011add004600280010f3a00641e388a31dd2390c0ec805b01ea15142a481cd1c09003e46486d10bde1c2c92f8d39155628b46f780930d55002e0068009000a00041ae800f00c202d419d83fd078e4834123800b1d21003e004835d0006000400684371b920bc409681670da217bc06b8a1918e6000421b8dc905e21c2c463812d0da20d740d48e9102ca0f1c89f80ab145a110c718400d80061222004c001001e4f1c00682f1001e04841a6800501f60024009819f0282089409d80210bea04243ce813b118e000421388dd02ee1b3c7fa8aab010e5522007c00d025a04840b3800502de058c00080fb002200fc48586d10bde00240078031274604240a08225063e233c2454011801a03ec096812102ce00140b7816300020bc40048013034a0504112819f0bda011c08880110162030c036810904be4c5471d852b089e114453284fd0f02141a008c5ed069a1b4446382fb0756026c824801d003602a2004c00d0911001600180050911001e6888000800b000c07d800902121e2405e80070282058c0008011000a0bc401f810b278e4e8c2fa8167044a04b418f820910921b444678b2507f601341118a3103a213f401d8a1914ca045408981211096005439d4005800e000c07d8009002204240a0800110ae005c43c8225003e00ec3438121069a0014010c5f5118e148200fc007000221e411281410222043c19a83ed027603cc18f88db0241005e47080030012042407d8007028204b42f6810b02ce089405c818703d900460018109028200040a680df025a042c0b3822512b50026001848900222044001810b02ce000401682f10012370c00b803b0096056c343832d00ea321403884dd068258a4046821e802f059c003814100020444087801707da04ec14e844b063d005e0038141066a2a0442784430892032418f40098216))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172510 : (runProg 6 (evenMask 217) (s2172510,get4 s2172510 0) p2172510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h114 h120 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172510 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2662,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z789,Z3651,Z789,Z789⟩,⟨Z1462,Z4107,Z1462,Z1462⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 Z297 7),(R Z2856 u120 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z972,Z3833,Z972,Z972⟩,Z1626,Z2261⟩,⟨⟨Z472,(R (R Z3260 u123 123) u125 125),Z472,Z472⟩,⟨(R Z1105 u118 118),Z3940,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1769,(R u126 Z2374 126)⟩,⟨⟨Z622,Z3452,Z622,Z622⟩,⟨Z1301,Z4016,Z1301,Z1301⟩,(R Z1902 u69 69),Z2485⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2703 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z830 65),Z3713,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1508,Z4127,Z1508,Z1508⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z994,Z3868,Z994,Z994⟩,(R u1 Z1650 1),Z2278⟩,⟨⟨(R Z521 u91 91),Z3319,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1146 71),Z3958,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2398⟩,⟨⟨(R u70 Z661 70),Z3508,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1336 27),Z4036,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1949 70),(R u121 Z2529 121)⟩⟩,⟨⟨⟨Z141,(R u56 (R u54 Z2756 54) 56),Z141,Z141⟩,⟨Z868,Z3754,Z868,Z868⟩,⟨Z1528,(R Z4150 u114 114),Z1528,Z1528⟩,Z2183⟩,⟨⟨(R u65 Z402 65),(R Z3103 u123 123),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1019,Z3902,Z1019,Z1019⟩,Z1693,Z2317⟩,⟨⟨Z555,Z3357,Z555,Z555⟩,⟨Z1200,Z3978,Z1200,Z1200⟩,Z1835,Z2421⟩,⟨⟨(R u7 Z697 7),Z3550,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1391,Z4055,Z1391,Z1391⟩,(R u71 Z1997 71),Z2613⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2817,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z911,Z3783,Z911,Z911⟩,Z1576,Z2218⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R Z1055 u69 69),Z3920,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1730,(R Z2353 u62 62)⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨(R u121 Z1252 121),Z3996,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1869,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z735,Z3598,Z735,Z735⟩,⟨Z1428,Z4089,Z1428,Z1428⟩,Z2048,(R Z2645 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z2666 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z798 1),Z3656,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,Z4113,Z1471,Z1471⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 Z303 71),(R u56 Z2865 56),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3840,Z977,Z977⟩,Z1631,Z2265⟩,⟨⟨Z478,(R u126 Z3293 126),Z478,Z478⟩,⟨(R u7 Z1118 7),Z3944,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2384⟩,⟨⟨(R Z631 u69 69),Z3471,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4021,Z1312,Z1312⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z837 65),Z3719,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1512,(R Z4133 u114 114),Z1512,Z1512⟩,Z2150⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z998,Z3881,Z998,Z998⟩,(R u1 Z1659 1),Z2298⟩,⟨⟨Z527,Z3325,Z527,Z527⟩,⟨(R u71 Z1153 71),Z3962,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1820 u44 44),Z2408⟩,⟨⟨(R u70 Z670 70),Z3514,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4040,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1965 7),(R u54 Z2547 54)⟩⟩,⟨⟨⟨Z164,(R u56 (R u54 Z2765 54) 56),Z164,Z164⟩,⟨Z882,Z3759,Z882,Z882⟩,⟨(R u27 Z1547 27),Z4157,(R u27 Z1547 27),(R u27 Z1547 27)⟩,(R Z2192 u44 44)⟩,⟨⟨(R u65 Z409 65),(R u57 Z3118 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1032,Z3906,Z1032,Z1032⟩,Z1698,(R Z2326 u125 125)⟩,⟨⟨Z560,Z3376,Z560,Z560⟩,⟨(R Z1215 u120 120),Z3982,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1841,Z2427⟩,⟨⟨(R u7 Z704 7),Z3568,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1414,Z4060,Z1414,Z1414⟩,(R u71 Z2003 71),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2824,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z925,Z3789,Z925,Z925⟩,Z1584,(R Z2222 u123 123)⟩,⟨⟨Z448,Z3231,Z448,Z448⟩,⟨(R u6 Z1065 6),Z3924,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1744 u114 114),(R u126 Z2358 126)⟩,⟨⟨Z590,Z3424,Z590,Z590⟩,⟨Z1269,Z4000,Z1269,Z1269⟩,Z1879,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3613,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1440,(R Z4093 u32 32),Z1440,Z1440⟩,(R Z2063 u120 120),Z2649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1479 u125 125),Z4117,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2112⟩,⟨⟨(R u71 Z311 71),(R u57 Z2924 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3859,Z984,Z984⟩,Z1635,Z2269⟩,⟨⟨Z487,Z3300,Z487,Z487⟩,⟨(R u7 Z1126 7),Z3948,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2388⟩,⟨⟨(R u6 Z642 6),Z3483,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),(R Z4025 u114 114),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z849,Z3733,Z849,Z849⟩,⟨(R u126 Z1517 126),Z4139,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2161⟩,⟨⟨(R u1 Z376 1),Z3095,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3885,Z1002,Z1002⟩,(R u65 Z1675 65),Z2302⟩,⟨⟨Z538,Z3333,Z538,Z538⟩,⟨Z1163,(R Z3966 u114 114),Z1163,Z1163⟩,(R Z1824 u44 44),Z2412⟩,⟨⟨(R u70 Z677 70),Z3521,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1377 27),Z4045,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1974 7),(R u54 Z2560 54)⟩⟩,⟨⟨⟨Z190,(R u56 Z2807 56),Z190,Z190⟩,⟨(R Z897 u114 114),Z3763,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u27 Z1553 27),(R Z2196 u59 59)⟩,⟨⟨Z421,(R Z3129 u62 62),Z421,Z421⟩,⟨Z1039,Z3912,Z1039,Z1039⟩,Z1707,Z2330⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨(R u57 Z1225 57),Z3988,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1846,Z2432⟩,⟨⟨(R u71 Z720 71),Z3574,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1418,Z4079,Z1418,Z1418⟩,Z2016,Z2624⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2845,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z945 u91 91),Z3816,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1616,Z2253⟩,⟨⟨Z454,(R (R Z3236 u59 59) u64 64),Z454,Z454⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3928,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1749,(R u126 Z2363 126)⟩,⟨⟨(R Z602 u5 5),Z3433,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4004,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2467⟩,⟨⟨Z772,Z3629,Z772,Z772⟩,⟨Z1451,(R Z4097 u32 32),Z1451,Z1451⟩,(R u57 Z2072 57),(R u56 Z2653 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2696 u114 114) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z3707,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4123,Z1487,Z1487⟩,Z2126⟩,⟨⟨Z315,(R u57 Z2928 57),Z315,Z315⟩,⟨Z990,Z3863,Z990,Z990⟩,Z1639,Z2274⟩,⟨⟨Z501,Z3309,Z501,Z501⟩,⟨Z1132,(R Z3954 u32 32),Z1132,Z1132⟩,Z1789,Z2393⟩,⟨⟨(R u6 Z650 6),Z3495,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1328 27),Z4031,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1938 70),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2750 u118 118) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z858,Z3742,Z858,Z858⟩,⟨(R u126 Z1522 126),Z4144,(R u126 Z1522 126),(R u126 Z1522 126)⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z385 1),(R (R Z3099 u122 122) u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1008,Z3898,Z1008,Z1008⟩,(R u65 Z1682 65),Z2307⟩,⟨⟨(R Z551 u44 44),Z3341,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1184 u32 32),Z3970,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1828,Z2416⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1384 27),Z4051,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1988 71),Z2604⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u56 Z2812 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z902,Z3776,Z902,Z902⟩,Z1564,Z2209⟩,⟨⟨Z428,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z428,Z428⟩,⟨Z1048,Z3916,Z1048,Z1048⟩,Z1718,Z2336⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3992,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1850,Z2437⟩,⟨⟨(R u71 Z727 71),Z3579,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1422 u91 91),(R Z4083 u114 114),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u56 Z2025 56),Z2636⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2850,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z951,Z3828,Z951,Z951⟩,Z1621,Z2257⟩,⟨⟨Z463,Z3247,Z463,Z463⟩,⟨(R u70 Z1091 70),Z3934,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1757,Z2368⟩,⟨⟨Z613,Z3441,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4010,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2477⟩,⟨⟨Z781,Z3641,Z781,Z781⟩,⟨Z1456,Z4103,Z1456,Z1456⟩,(R u57 Z2080 57),(R u56 Z2658 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z3652,Z791,Z791⟩,⟨Z1465,Z4108,Z1465,Z1465⟩,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2857 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z973,Z3835,Z973,Z973⟩,Z1627,Z2262⟩,⟨⟨Z473,(R Z3261 u125 125),Z473,Z473⟩,⟨Z1110,Z3941,Z1110,Z1110⟩,Z1771,Z2377⟩,⟨⟨Z625,Z3454,Z625,Z625⟩,⟨Z1303,Z4018,Z1303,Z1303⟩,Z1905,Z2486⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2706 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z832 65),Z3715,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z995,Z3871,Z995,Z995⟩,(R u1 Z1653 1),Z2280⟩,⟨⟨(R Z524 u91 91),Z3320,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1148 71),Z3959,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2399⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1339 27),Z4037,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R Z1952 u118 118),(R u121 Z2531 121)⟩⟩,⟨⟨⟨Z161,(R u56 (R u54 Z2757 54) 56),Z161,Z161⟩,⟨Z872,Z3756,Z872,Z872⟩,⟨Z1534,(R Z4152 u114 114),Z1534,Z1534⟩,Z2185⟩,⟨⟨(R u65 Z403 65),(R Z3104 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1022,Z3903,Z1022,Z1022⟩,Z1694,Z2320⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R Z1212 u120 120),Z3979,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1837,Z2422⟩,⟨⟨(R u7 Z700 7),Z3563,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1395,(R Z4056 u114 114),Z1395,Z1395⟩,(R u71 Z1999 71),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2820,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u27 Z913 27),Z3784,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1581 u91 91),(R Z2219 u123 123)⟩,⟨⟨Z440,Z3225,Z440,Z440⟩,⟨(R Z1056 u69 69),Z3921,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1741,(R Z2354 u62 62)⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨(R u121 Z1260 121),Z3997,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1874 u5 5),(R Z2457 u44 44)⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨Z1431,(R Z4090 u32 32),Z1431,Z1431⟩,(R Z2060 u120 120),(R Z2646 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z800 1),Z3658,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1476 u125 125),Z4114,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 Z308 71),(R u56 (R u54 Z2875 54) 56),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3841,Z978,Z978⟩,Z1632,Z2266⟩,⟨⟨(R u27 Z480 27),(R u126 Z3294 126),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1120 7),Z3945,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2385⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z4022,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2726,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z840,Z3721,Z840,Z840⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,Z2152⟩,⟨⟨Z368,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z368,Z368⟩,⟨Z999,Z3882,Z999,Z999⟩,Z1661,Z2299⟩,⟨⟨Z528,Z3327,Z528,Z528⟩,⟨(R u71 Z1155 71),Z3963,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1821 u44 44),Z2409⟩,⟨⟨(R u70 Z673 70),Z3515,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4041 u114 114),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1967 7),(R u54 Z2548 54)⟩⟩,⟨⟨⟨Z187,(R u56 (R u54 Z2766 54) 56),Z187,Z187⟩,⟨(R Z894 u114 114),Z3760,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1549,Z4159,Z1549,Z1549⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3122 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1034,Z3907,Z1034,Z1034⟩,Z1701,(R Z2327 u125 125)⟩,⟨⟨Z561,Z3378,Z561,Z561⟩,⟨Z1216,Z3983,Z1216,Z1216⟩,Z1842,Z2429⟩,⟨⟨(R u7 Z706 7),Z3569,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,Z4062,Z1415,Z1415⟩,(R u71 Z2004 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2832,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z928,Z3791,Z928,Z928⟩,(R Z1585 u91 91),Z2250⟩,⟨⟨Z450,(R (R Z3232 u59 59) u64 64),Z450,Z450⟩,⟨(R u6 Z1071 6),(R Z3925 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u114 114),Z2360⟩,⟨⟨Z596,Z3425,Z596,Z596⟩,⟨Z1277,(R Z4001 u114 114),Z1277,Z1277⟩,Z1880,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z763 u32 32),Z3620,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1443,(R Z4094 u32 32),Z1443,Z1443⟩,Z2064,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2693,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z808 1),Z3665,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1480 u125 125),Z4118,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2117⟩,⟨⟨(R u71 Z312 71),(R u57 Z2925 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z985,Z3860,Z985,Z985⟩,Z1636,Z2270⟩,⟨⟨(R u27 Z490 27),(R u126 Z3302 126),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1127 7),Z3951,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2389⟩,⟨⟨(R u6 Z644 6),Z3486,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4026,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u54 (R u6 Z1924 6) 54),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2745,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z850,Z3735,Z850,Z850⟩,⟨Z1518,(R Z4140 u114 114),Z1518,Z1518⟩,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3096,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z3895,Z1003,Z1003⟩,(R u65 Z1676 65),Z2303⟩,⟨⟨Z539,Z3335,Z539,Z539⟩,⟨(R u56 Z1167 56),Z3967,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R Z1825 u44 44),Z2413⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1378 27),Z4047,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u56 Z2808 56),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z898,Z3767,Z898,Z898⟩,(R Z1558 u32 32),Z2197⟩,⟨⟨Z424,(R u126 Z3200 126),Z424,Z424⟩,⟨Z1041,(R Z3913 u32 32),Z1041,Z1041⟩,Z1710,Z2331⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,⟨(R u57 Z1226 57),(R Z3989 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1847,Z2433⟩,⟨⟨(R u71 Z721 71),Z3575,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1419,Z4080,Z1419,Z1419⟩,(R u56 Z2019 56),Z2626⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2846,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z948 u91 91),Z3823,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1617,Z2254⟩,⟨⟨Z457,(R Z3237 u59 59),Z457,Z457⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3929,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1751,(R u126 Z2365 126)⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4005,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,Z2469⟩,⟨⟨Z775,Z3632,Z775,Z775⟩,⟨Z1453,(R Z4099 u32 32),Z1453,Z1453⟩,(R u57 Z2074 57),(R u56 Z2654 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2699 u114 114) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z824 65),Z3708,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1503 u32 32) u62 62),Z4124,(R (R Z1503 u32 32) u62 62),(R (R Z1503 u32 32) u62 62)⟩,Z2135⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z991,Z3864,Z991,Z991⟩,Z1640,Z2275⟩,⟨⟨Z504,(R Z3315 u120 120),Z504,Z504⟩,⟨(R u71 Z1139 71),Z3955,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,Z2394⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1330 27),Z4032,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1940 70),Z2511⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2751 u118 118) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z860,Z3743,Z860,Z860⟩,⟨(R u126 Z1523 126),Z4146,(R u126 Z1523 126),(R u126 Z1523 126)⟩,(R Z2169 u122 122)⟩,⟨⟨Z391,(R (R Z3100 u122 122) u123 123),Z391,Z391⟩,⟨Z1009,Z3899,Z1009,Z1009⟩,(R u65 Z1684 65),Z2309⟩,⟨⟨(R Z552 u44 44),Z3351,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z3973,Z1190,Z1190⟩,Z1831,Z2418⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1385 27),Z4052,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1991 71),Z2606⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u56 Z2813 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z903 27),Z3778,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1569,Z2211⟩,⟨⟨Z431,(R u126 (R (R Z3208 u118 118) u125 125) 126),Z431,Z431⟩,⟨(R Z1051 u69 69),Z3917,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,Z2340⟩,⟨⟨Z575,Z3401,Z575,Z575⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,Z2439⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1424 u91 91),Z4084,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u56 Z2028 56),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z2853 u120 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z952,Z3829,Z952,Z952⟩,Z1622,Z2258⟩,⟨⟨Z466,Z3257,Z466,Z466⟩,⟨(R u70 Z1095 70),Z3937,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,(R u126 Z2369 126)⟩,⟨⟨Z616,Z3443,Z616,Z616⟩,⟨Z1297,Z4013,Z1297,Z1297⟩,Z1895,Z2482⟩,⟨⟨Z784,Z3642,Z784,Z784⟩,⟨Z1457,Z4104,Z1457,Z1457⟩,(R u57 Z2081 57),(R u56 Z2659 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2664 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3653,Z792,Z792⟩,⟨Z1466,Z4110,Z1466,Z1466⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z301 71),(R u56 (R u54 Z2862 54) 56),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3837,Z975,Z975⟩,Z1628,Z2263⟩,⟨⟨Z474,(R (R Z3263 u123 123) u125 125),Z474,Z474⟩,⟨(R u7 Z1113 7),Z3942,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1772,Z2382⟩,⟨⟨(R Z627 u69 69),Z3469,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,(R Z4019 u32 32),Z1307,Z1307⟩,(R u6 Z1909 6),Z2487⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u54 Z2707 54),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z834 65),Z3716,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1510,Z4131,Z1510,Z1510⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3052,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z996,Z3875,Z996,Z996⟩,(R u1 Z1655 1),Z2281⟩,⟨⟨(R Z525 u91 91),Z3321,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1150 71),Z3960,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2401⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4038,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1958,(R u121 Z2532 121)⟩⟩,⟨⟨⟨Z162,(R u54 Z2759 54),Z162,Z162⟩,⟨Z873,Z3757,Z873,Z873⟩,⟨(R u27 Z1545 27),Z4153,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2188⟩,⟨⟨(R u65 Z405 65),(R u57 Z3116 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1027 u5 5),Z3904,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,(R Z2323 u125 125)⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R Z1213 u120 120),Z3980,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1839,Z2424⟩,⟨⟨(R u7 Z701 7),Z3564,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1412,Z4057,Z1412,Z1412⟩,(R u71 Z2000 71),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2821,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u27 Z916 27),Z3786,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1582 u91 91),(R Z2220 u123 123)⟩,⟨⟨Z442,Z3226,Z442,Z442⟩,⟨Z1057,Z3922,Z1057,Z1057⟩,(R Z1742 u114 114),Z2356⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3998,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1875 u5 5),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z746,Z3603,Z746,Z746⟩,⟨Z1432,(R Z4091 u32 32),Z1432,Z1432⟩,(R Z2061 u120 120),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2681,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z802 1),Z3660,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1477 u125 125),Z4115,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z309 71),(R (R u56 Z2884 56) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3854,Z979,Z979⟩,Z1633,Z2267⟩,⟨⟨Z481,Z3296,Z481,Z481⟩,⟨(R u7 Z1122 7),Z3946,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2386⟩,⟨⟨(R u6 Z638 6),Z3477,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4023,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2738,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z845,Z3722,Z845,Z845⟩,⟨(R u126 Z1514 126),Z4135,(R u126 Z1514 126),(R u126 Z1514 126)⟩,Z2154⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3883,Z1000,Z1000⟩,(R u65 Z1670 65),Z2300⟩,⟨⟨Z532,Z3328,Z532,Z532⟩,⟨(R u71 Z1156 71),Z3964,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1822,Z2410⟩,⟨⟨(R u70 Z674 70),Z3517,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4042,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1968 7),Z2551⟩⟩,⟨⟨⟨Z188,(R (R u54 Z2778 54) u62 62),Z188,Z188⟩,⟨(R Z895 u114 114),Z3761,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1550,Z4161,Z1550,Z1550⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z412 65),(R u57 Z3123 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1035,Z3908,Z1035,Z1035⟩,Z1704,(R Z2328 u125 125)⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3984,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1844,Z2430⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,(R Z4077 u32 32),Z1416,Z1416⟩,Z2005,Z2621⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2843,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,Z3792,Z931,Z931⟩,(R Z1586 u91 91),Z2251⟩,⟨⟨Z451,(R (R Z3233 u59 59) u64 64),Z451,Z451⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z3926 u114 114),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1746,(R u126 Z2361 126)⟩,⟨⟨Z599,Z3427,Z599,Z599⟩,⟨Z1281,(R Z4002 u114 114),Z1281,Z1281⟩,Z1881,Z2462⟩,⟨⟨(R Z764 u32 32),Z3621,(R Z764 u32 32),(R Z764 u32 32)⟩,⟨Z1449,(R (R Z4095 u32 32) u114 114),Z1449,Z1449⟩,(R u57 Z2067 57),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2694 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z811 1),Z3666,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1481,Z4120,Z1481,Z1481⟩,Z2122⟩,⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z3861,Z986,Z986⟩,Z1637,Z2271⟩,⟨⟨(R u27 Z493 27),(R u126 Z3303 126),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1129 7),Z3952,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2390⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1325 27),Z4027,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u54 (R u6 Z1925 6) 54),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2747 u118 118) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z854,Z3737,Z854,Z854⟩,⟨Z1519,Z4141,Z1519,Z1519⟩,(R Z2166 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3097,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3896,Z1004,Z1004⟩,(R u65 Z1679 65),Z2304⟩,⟨⟨Z544,Z3337,Z544,Z544⟩,⟨(R u56 Z1170 56),Z3968,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1826,Z2414⟩,⟨⟨Z682,Z3536,Z682,Z682⟩,⟨(R u27 Z1379 27),Z4049,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1977 7),Z2594⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u56 Z2810 56),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z899,Z3773,Z899,Z899⟩,Z1562,Z2198⟩,⟨⟨Z425,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126),Z425,Z425⟩,⟨Z1043,(R Z3914 u32 32),Z1043,Z1043⟩,Z1715,Z2333⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z3990 u32 32),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1848,Z2434⟩,⟨⟨(R u71 Z723 71),Z3577,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1420,Z4081,Z1420,Z1420⟩,Z2022,Z2627⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2847,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z949 u91 91),Z3825,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1619,Z2255⟩,⟨⟨Z459,Z3245,Z459,Z459⟩,⟨(R u70 Z1086 70),Z3930,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2366⟩,⟨⟨Z610,Z3437,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4006,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,Z2471⟩,⟨⟨Z777,Z3633,Z777,Z777⟩,⟨Z1454,(R Z4101 u32 32),Z1454,Z1454⟩,(R u57 Z2076 57),Z2655⟩⟩⟩,⟨⟨⟨⟨Z35,Z2700,Z35,Z35⟩,⟨(R u65 Z826 65),Z3710,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1504 u32 32) u62 62),(R Z4125 u114 114),(R (R Z1504 u32 32) u62 62),(R (R Z1504 u32 32) u62 62)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3866,Z992,Z992⟩,(R u1 Z1644 1),Z2276⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨(R u71 Z1142 71),Z3956,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,Z2395⟩,⟨⟨(R u6 Z653 6),Z3501,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1333 27),Z4034,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1944 70),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z863,Z3746,Z863,Z863⟩,⟨(R u126 Z1525 126),(R Z4147 u114 114),(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2170⟩,⟨⟨(R u65 Z396 65),(R (R Z3101 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,Z3900,Z1013,Z1013⟩,(R u65 Z1685 65),Z2311⟩,⟨⟨(R Z553 u44 44),Z3352,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1191,Z3974,Z1191,Z1191⟩,Z1833,Z2419⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1389,Z4053,Z1389,Z1389⟩,(R u71 Z1993 71),Z2607⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u56 Z2814 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,Z3780,Z905,Z905⟩,Z1570,Z2214⟩,⟨⟨Z433,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),Z433,Z433⟩,⟨(R Z1053 u69 69),Z3918,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2342⟩,⟨⟨Z576,Z3408,Z576,Z576⟩,⟨(R u121 Z1249 121),Z3994,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2444⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1425 u91 91),Z4085,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2038,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2854 u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z954,Z3830,Z954,Z954⟩,Z1623,Z2259⟩,⟨⟨Z468,(R (R Z3258 u123 123) u125 125),Z468,Z468⟩,⟨(R u70 Z1097 70),Z3938,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,(R u126 Z2371 126)⟩,⟨⟨Z618,Z3445,Z618,Z618⟩,⟨Z1298,Z4014,Z1298,Z1298⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨Z786,Z3644,Z786,Z786⟩,⟨Z1459,Z4105,Z1459,Z1459⟩,(R u57 Z2083 57),(R u56 Z2660 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2665 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),Z3654,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,Z4112,Z1468,Z1468⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 Z302 71),(R u56 (R u54 Z2863 54) 56),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3839,Z976,Z976⟩,Z1629,Z2264⟩,⟨⟨(R u27 Z477 27),(R u126 Z3291 126),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1116 7),Z3943,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,Z2383⟩,⟨⟨(R Z628 u69 69),Z3470,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4020,Z1309,Z1309⟩,(R u6 Z1912 6),Z2488⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2712,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z835 65),Z3718,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u126 Z1511 126),Z4132,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2144⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z997,Z3880,Z997,Z997⟩,(R u1 Z1656 1),Z2297⟩,⟨⟨(R Z526 u91 91),Z3323,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1152 71),Z3961,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1802,Z2404⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4039,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1962 7),(R Z2537 u114 114)⟩⟩,⟨⟨⟨Z163,(R u54 Z2760 54),Z163,Z163⟩,⟨Z876,Z3758,Z876,Z876⟩,⟨(R u27 Z1546 27),Z4155,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3117 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1031,Z3905,Z1031,Z1031⟩,Z1696,(R Z2325 u125 125)⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨(R Z1214 u120 120),Z3981,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1840,Z2425⟩,⟨⟨(R u7 Z703 7),Z3566,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4058,Z1413,Z1413⟩,(R u71 Z2002 71),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2823,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z921,Z3787,Z921,Z921⟩,(R Z1583 u91 91),(R Z2221 u123 123)⟩,⟨⟨Z443,Z3227,Z443,Z443⟩,⟨(R u6 Z1063 6),Z3923,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u114 114),Z2357⟩,⟨⟨Z586,Z3417,Z586,Z586⟩,⟨(R Z1263 u91 91),Z3999,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1876 u5 5),(R Z2459 u64 64)⟩,⟨⟨Z752,Z3610,Z752,Z752⟩,⟨Z1437,(R Z4092 u32 32),Z1437,Z1437⟩,(R Z2062 u120 120),(R u56 Z2648 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),(R Z4116 u114 114),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2923 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3858,Z981,Z981⟩,Z1634,Z2268⟩,⟨⟨(R u27 Z484 27),Z3297,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1124 7),Z3947,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2387⟩,⟨⟨(R u6 Z641 6),Z3479,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4024,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u54 (R u6 Z1921 6) 54),(R u57 Z2497 57)⟩⟩,⟨⟨⟨Z88,Z2739,Z88,Z88⟩,⟨Z847,Z3724,Z847,Z847⟩,⟨(R u126 Z1516 126),Z4137,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2156⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3884,Z1001,Z1001⟩,(R u65 Z1673 65),Z2301⟩,⟨⟨Z535,Z3331,Z535,Z535⟩,⟨Z1158,(R Z3965 u114 114),Z1158,Z1158⟩,(R Z1823 u44 44),Z2411⟩,⟨⟨(R u70 Z676 70),Z3519,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4043,Z1375,Z1375⟩,(R u7 Z1971 7),Z2557⟩⟩,⟨⟨⟨Z189,Z2806,Z189,Z189⟩,⟨(R Z896 u114 114),Z3762,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨(R u27 Z1552 27),Z4166,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z417,(R u57 Z3124 57),Z417,Z417⟩,⟨Z1037,Z3911,Z1037,Z1037⟩,Z1705,Z2329⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨(R u57 Z1223 57),Z3987,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1845,Z2431⟩,⟨⟨(R u71 Z717 71),Z3572,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4078,Z1417,Z1417⟩,Z2011,Z2623⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2844,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z3803,Z937,Z937⟩,Z1614,Z2252⟩,⟨⟨Z453,(R (R Z3234 u59 59) u64 64),Z453,Z453⟩,⟨(R u6 Z1074 6),Z3927,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2362⟩,⟨⟨(R Z601 u5 5),Z3432,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4003,Z1286,Z1286⟩,Z1883,Z2464⟩,⟨⟨Z771,Z3623,Z771,Z771⟩,⟨Z1450,(R Z4096 u32 32),Z1450,Z1450⟩,(R u57 Z2070 57),(R u56 Z2652 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2695 u114 114) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,Z3670,Z814,Z814⟩,⟨Z1486,Z4122,Z1486,Z1486⟩,Z2124⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2927 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z987,Z3862,Z987,Z987⟩,Z1638,Z2272⟩,⟨⟨Z496,(R u126 Z3306 126),Z496,Z496⟩,⟨(R u7 Z1130 7),(R Z3953 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2392⟩,⟨⟨(R u6 Z648 6),Z3491,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1327 27),Z4029,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1935 70),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2748 u118 118) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z856,Z3739,Z856,Z856⟩,⟨(R u126 Z1520 126),Z4142,(R u126 Z1520 126),(R u126 Z1520 126)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3098,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1006,Z3897,Z1006,Z1006⟩,(R u65 Z1681 65),Z2306⟩,⟨⟨(R Z550 u44 44),Z3339,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u56 Z1176 56),Z3969,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1827,Z2415⟩,⟨⟨Z686,Z3538,Z686,Z686⟩,⟨(R u27 Z1383 27),(R Z4050 u32 32),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1978 7),Z2597⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u56 Z2811 56),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z900 27),Z3775,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1563,Z2201⟩,⟨⟨Z427,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126),Z427,Z427⟩,⟨Z1045,Z3915,Z1045,Z1045⟩,Z1716,Z2334⟩,⟨⟨Z569,Z3388,Z569,Z569⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3991,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1849,Z2435⟩,⟨⟨(R u71 Z726 71),Z3578,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1421,Z4082,Z1421,Z1421⟩,(R u56 Z2023 56),Z2630⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2849,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z950 u91 91),Z3826,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1620,Z2256⟩,⟨⟨Z460,Z3246,Z460,Z460⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,(R u126 Z2367 126)⟩,⟨⟨Z612,Z3439,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4009,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,Z2473⟩,⟨⟨Z778,Z3635,Z778,Z778⟩,⟨Z1455,Z4102,Z1455,Z1455⟩,(R u57 Z2078 57),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z2701 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z828 65),Z3712,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R (R Z1505 u32 32) u62 62),Z4126,(R (R Z1505 u32 32) u62 62),(R (R Z1505 u32 32) u62 62)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z993,Z3867,Z993,Z993⟩,(R u1 Z1649 1),Z2277⟩,⟨⟨Z513,Z3318,Z513,Z513⟩,⟨(R u71 Z1144 71),Z3957,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2396⟩,⟨⟨Z656,Z3505,Z656,Z656⟩,⟨(R u27 Z1334 27),(R Z4035 u32 32),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1946 70),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 (R u54 Z2754 54) 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,Z3749,Z866,Z866⟩,⟨(R u126 Z1526 126),(R Z4148 u114 114),(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2181⟩,⟨⟨(R u65 Z399 65),(R (R Z3102 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1017,Z3901,Z1017,Z1017⟩,Z1687,Z2315⟩,⟨⟨Z554,Z3353,Z554,Z554⟩,⟨Z1194,Z3977,Z1194,Z1194⟩,Z1834,Z2420⟩,⟨⟨(R u7 Z695 7),Z3548,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1390,Z4054,Z1390,Z1390⟩,(R u71 Z1994 71),Z2610⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u56 Z2815 56),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z907 27),Z3782,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1575,(R Z2217 u123 123)⟩,⟨⟨Z434,(R u126 (R (R Z3210 u118 118) u122 122) 126),Z434,Z434⟩,⟨(R Z1054 u69 69),Z3919,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,(R Z2350 u62 62)⟩,⟨⟨Z577,Z3410,Z577,Z577⟩,⟨(R u121 Z1251 121),Z3995,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1860,Z2450⟩,⟨⟨(R u71 Z732 71),Z3593,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1426 u91 91),Z4087,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2042,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2855 u120 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,Z3831,Z963,Z963⟩,Z1625,Z2260⟩,⟨⟨Z469,(R (R Z3259 u123 123) u125 125),Z469,Z469⟩,⟨(R u70 Z1100 70),Z3939,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,(R u126 Z2372 126)⟩,⟨⟨Z619,Z3446,Z619,Z619⟩,⟨Z1300,Z4015,Z1300,Z1300⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨Z787,Z3645,Z787,Z787⟩,⟨Z1460,(R Z4106 u114 114),Z1460,Z1460⟩,(R u121 Z2093 121),Z2661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172510 ok2172510)
