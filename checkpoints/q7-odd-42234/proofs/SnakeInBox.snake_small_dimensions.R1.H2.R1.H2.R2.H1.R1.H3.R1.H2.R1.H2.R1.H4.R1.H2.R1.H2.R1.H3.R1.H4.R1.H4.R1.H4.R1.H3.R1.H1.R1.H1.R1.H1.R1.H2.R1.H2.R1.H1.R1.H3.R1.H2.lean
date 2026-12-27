import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2458667 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904768684216) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 15704342545) (lf 6644129827) (lf 6644129827)) (lf 12819308705) (lf 8265118743802991411352)) (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 128656283091016) (lf 128104984289447) (lf 128104984289447)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 120410416439491) (lf 6778806339)) (node (node (lf 4093878299) (lf 15704342533) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 5704933395) (lf 7181262891))) (node (node (node (lf 1597587) (lf 8389361724) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 125354526933016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153025970560958624) (lf 14967070875)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 10671546515) (lf 3277151) (lf 10671546515) (lf 10671546515)) (lf 31339638579221) (lf 761933) (lf 15571132580)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 121510599237829) (lf 69826438324327))) (node (node (node (lf 581639) (lf 17249067257) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (lf 111063963566275) (lf 68725987057693)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 401453) (lf 138553498501216) (lf 401453) (lf 401453)) (lf 43985364615176) (lf 9371950412022486253726)) (node (node (lf 252219172996694024) (lf 3187075) (lf 252219172996694024) (lf 252219172996694024)) (lf 12819308695) (lf 7449731143) (lf 130857454854310)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 47834259308566) (lf 16040911023))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 116560715481146) (lf 15503515811) (lf 15503515811)) (lf 117111747289283) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3244351) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 8560262138234951729288) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 53331750395977) (lf 15638241481)) (node (node (lf 10805829785) (lf 12482723857) (lf 10805829785) (lf 10805829785)) (lf 17114325179) (lf 136904298930391) (lf 140753462165712)))) (node (node (node (node (lf 548871) (lf 2072811) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 17248542881) (lf 9150593986187708924056)) (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 117661971955796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 69825498701855)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 6241394717) (lf 16912449541) (lf 6241394717) (lf 6241394717)) (lf 34638710399027) (lf 6107586627) (lf 130857655943338))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 53332555817037)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 139652339056726) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489772093574) (lf 140202833862863)) (node (node (lf 7895918115861830975622) (lf 3309923) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 270246767524986916) (lf 14027432133) (lf 1892455)) (node (node (lf 1302559) (lf 13422362631) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 120960776315076) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 2105599) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 109963242962996) (lf 56628003266595) (lf 56628003266595)) (lf 46734412128323) (lf 105181121531399715726917660)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 136354743648356) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 53332689952801)) (node (node (lf 119307280507029) (lf 1089543) (lf 119307280507029) (lf 119307280507029)) (lf 12752191638) (lf 14027448519) (lf 130857387475110)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 16980091053) (lf 119311441649815) (lf 131407411994831))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 125356808634426) (lf 31338833174565) (lf 31338833174565)) (lf 125907840344261) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 10404368998033204142098) (lf 14227767301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515673) (lf 14027448525) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 14227767313) (lf 123705863938201) (lf 123705863938201)) (lf 17114325167) (lf 136903762043033) (lf 1153052362061512880)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 12685025441) (lf 52232909905947)) (node (node (lf 647215) (lf 3178773) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 126458065109076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 3162451) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 5167996997) (lf 1876069)) (node (node (lf 3394471143134332141588) (lf 139271) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638576115755) (lf 51132995624981) (lf 8389484621))) (node (node (node (lf 1122437) (lf 8523595838) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 68725718605909)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 31337759301653) (lf 3309933) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524872212) (lf 1695823) (lf 60480052543526)) (node (node (lf 6375612447) (lf 14362001415) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 120960574849172) (lf 13503584176538449985582))) (node (node (node (lf 79791760533807327459983364) (lf 17249050873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 123157382692916) (lf 96218610196643) (lf 96218610196643)) (lf 55531042054213) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3195187) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107132035269) (lf 436900847076114464)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 14966972619) (lf 128108608659625)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 118761685827734) (lf 9372022478413690945710))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 252227970163589156) (lf 138550948364346) (lf 252227970163589156) (lf 252227970163589156)) (lf 8412634141899923931268) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 3293509) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 120407060603027) (lf 14630469637) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 136903762026697) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 1794235) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 855787295642878112) (lf 423388948615217178)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 139652204838996) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 105784551419033653416149022)) (node (node (lf 118207768879251) (lf 3244381) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 6241787981) (lf 6778560549)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 279256166205636634) (lf 50583239802900) (lf 1639378441198141484))) (node (node (node (lf 1105927) (lf 17249067199) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 3615931174303144902723) (lf 53332555767885)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 360328107062231048) (lf 8265145767599913156766)) (node (node (lf 2066179465188917542920) (lf 3285391) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 103366442524820) (lf 7449747535) (lf 131407277777063)) (node (node (lf 4228112407) (lf 15033171975) (lf 4228112407) (lf 4228112407)) (lf 12685107373) (lf 47834326425623) (lf 16040943823))) (node (node (node (lf 7379382255801213173892) (lf 17249018081) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 136351522422836) (lf 127005338443943) (lf 127005338443943)) (lf 97926681115943859833552900) (lf 139103053766869)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 128107132035209) (lf 123710025212113)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 16040845519) (lf 136904835915977)) (node (node (lf 53328528777241) (lf 11274616849) (lf 53328528777241) (lf 53328528777241)) (lf 1432179320012783646) (lf 119311441764553) (lf 16040730801))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 252227970163572744) (lf 119860189937736) (lf 252227970163572744) (lf 252227970163572744)) (lf 1630279) (lf 53332690034775)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 120410416455883) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 8265082710607389065360) (lf 7449960523)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 12819341489) (lf 123709622395033) (lf 136904835801273))))) (node (node (node (node (node (lf 286725) (lf 1153058409375531192) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 15704662122) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17248542905) (lf 9150593986187843240088)) (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 136352864600136) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 69825498701911)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 129206509461699) (lf 6778806307)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 6107619411) (lf 61030076801099))) (node (node (node (lf 1597603) (lf 17249050845) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 126454038577176) (lf 95119098552483) (lf 95119098552483)) (lf 1153024871049330848) (lf 999920078253801626)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 128657222615126) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 14027432139) (lf 127558718357668)) (node (node (lf 14832345237) (lf 12080701492) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 121510599237781) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 141304358969569) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 138549740404776) (lf 25841275035683) (lf 25841275035683)) (lf 1613893) (lf 68725718556749)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 1843297)) (node (node (lf 252219172996677640) (lf 3219847) (lf 252219172996677640) (lf 252219172996677640)) (lf 12416508055) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 12685058221) (lf 51682885550102) (lf 17114718415))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (node (lf 15503581351) (lf 117660227125306) (lf 15503581351) (lf 15503581351)) (lf 125907840311491) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 8560262142083443769480) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 12416622745) (lf 12396576851988690042896) (lf 15638241449)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 1564847) (lf 123709622509721) (lf 140753462165680)))) (node (node (node (node (lf 286739) (lf 2072795) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 16912621692) (lf 93469629776035) (lf 93469629776035)) (lf 12685090993) (lf 1794139)) (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 119860995244116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217785703672605851654) (lf 52232909938767)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 1053962173398212802) (lf 7181459523)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 6107586579) (lf 8389484645))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 139648178307096) (lf 125905692565667) (lf 125905692565667)) (lf 5570601027) (lf 68725987057755)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 123159932829786) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (lf 270246767524986900) (lf 14832771277) (lf 61029808365639)) (node (node (lf 2214846491) (lf 13422878792) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 17249067233) (lf 1122313) (lf 1122313)) (node (lf 10846892702916925472774) (lf 116560312827956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042021443) (lf 105181121517887267174711324)) (node (node (lf 3422773267) (lf 3211569) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 53332555735073)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 12349390998) (lf 14966989007) (lf 15638257893)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 122609976533143) (lf 131407411994799))) (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3195205) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 50033081278531) (lf 123709890961569)) (node (node (lf 87421711769747) (lf 14228168788) (lf 87421711769747) (lf 87421711769747)) (lf 2039993) (lf 123709085573321) (lf 16712016073)) (node (node (lf 15100813469) (lf 14228267092) (lf 15100813469) (lf 15100813469)) (lf 17114325151) (lf 123709622493385) (lf 140753059315888)))) (node (node (node (node (lf 1204357) (lf 2089147) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 17248526513) (lf 50033349713947)) (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 128657088397396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 10256524826167014998022) (lf 3195219) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187619) (lf 6241755211) (lf 6778806341)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 46734814781461) (lf 8389484589))) (node (node (node (lf 1220741) (lf 69826371108926) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (lf 6644359235) (lf 51133398294557)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 136354072559706) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 5436465227) (lf 56631426072614)) (node (node (lf 2080595991) (lf 14362402902) (lf 2080595991) (lf 2080595991)) (lf 11658617006051033448476) (lf 990910679573102740) (lf 13503584176538181550126))) (node (node (node (lf 79791760605864921497911300) (lf 17249050849) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766243) (lf 125356405981236) (lf 11342766243) (lf 11342766243)) (lf 55531042086981) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3211577) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 53332622835744)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 16040714443) (lf 16712016103)) (node (node (lf 8191210140627843104918) (lf 17046757502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 999917878962077846) (lf 17248936169))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 216195324652584968) (lf 139650460008506) (lf 216195324652584968) (lf 216195324652584968)) (lf 8412670170696942895236) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 14027432137) (lf 9150634525732254580904)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 17114325167) (lf 119311307448473) (lf 6577340466)))) (node (node (node (node (lf 1335431) (lf 1144052859522465978) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (lf 1153025970829459632) (lf 414381199000682522)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 119861129461846) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (lf 11289668610479358230546) (lf 663629) (lf 55531914428452)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 279256166205571098) (lf 46734747664404) (lf 1639368545190641708))) (node (node (node (lf 73735) (lf 17114718431) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 125355600674856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 68725987057749)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 368683) (lf 126458870415456) (lf 368683) (lf 368683)) (lf 360328107062231048) (lf 9371954918371161194654)) (node (node (lf 144128933447761928) (lf 3309935) (lf 144128933447761928) (lf 144128933447761928)) (lf 101167217803412) (lf 5302214727) (lf 128108608413863)) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (lf 12685107357) (lf 52232641372183) (lf 16040943791))) (node (node (node (lf 7379454313395251101828) (lf 2105593) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503532199) (lf 138550545711156) (lf 15503532199) (lf 15503532199)) (lf 112713432342723) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1405154423310975000) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 10625473221738958618640) (lf 11275477032) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564859) (lf 136903762043093) (lf 17248886993))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 53332690034767)) (node (node (lf 99516339658901) (lf 3260743) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 129206509478091) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 5839167571) (lf 7449960491)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 12819341473) (lf 136904298930329) (lf 140754200363224))))) (node (node (node (node (node (lf 155655) (lf 1153058409375531192) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 12819243169) (lf 9150562459341049888920)) (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702697) (lf 129207314800843) (lf 7181492323)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 5839151171) (lf 58830516477995))) (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 1810525)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 136353804124246) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 140202833862871)) (node (node (lf 14429642899) (lf 3342687) (lf 14429642899) (lf 14429642899)) (lf 29140480991253) (lf 13758980293) (lf 15369535652)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 119311307415701) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 17249067257) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 139649252048936) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (node (lf 368677) (lf 126459138850916) (lf 368677) (lf 368677)) (lf 128106595147973) (lf 53332690051153)) (node (node (lf 88520954929301) (lf 57349) (lf 88520954929301) (lf 88520954929301)) (lf 12819161239) (lf 4058707078566841499718) (lf 127558852591782)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 12685058205) (lf 423386199232135190) (lf 17114718383))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 119859250413626) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125908377182403) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 3309887) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 8560262142083443753096) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 12396644407632502292496) (lf 136904835899593)) (node (node (lf 15100813471) (lf 13422362641) (lf 15100813471) (lf 15100813471)) (lf 1564831) (lf 136903762043081) (lf 130857454665904)))) (node (node (node (node (lf 548883) (lf 2072763) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 12685090977) (lf 52233044189211)) (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 123159530176596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217821735768159698950) (lf 69825364451415)) (node (node (lf 17044108140563) (lf 3293521) (lf 17044108140563) (lf 17044108140563)) (lf 1450157) (lf 1679437) (lf 7181459491)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 102157552558725185994768402) (lf 7181475917))) (node (node (node (lf 303109) (lf 8523726942) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 53332555816989)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 252230719546621972) (lf 14832738501) (lf 61029808136231)) (node (node (lf 2214846487) (lf 14227767303) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 120960776315028) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 17249050873) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144907794660253702) (lf 117659824472116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 46734412161093) (lf 105181121531399715324264476)) (node (node (lf 5570256915) (lf 3244337) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 53332622934096)) (node (node (lf 101715631349909) (lf 139269) (lf 101715631349909) (lf 101715631349909)) (lf 104465954029718) (lf 16040730831) (lf 136904835916005)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 122060287959238) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 128655343566906) (lf 31338833174537) (lf 31338833174537)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 58829979639883) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 14362001413) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 14027448521) (lf 16712016041)) (node (node (lf 15100813465) (lf 14362001425) (lf 15100813465) (lf 15100813465)) (lf 12819325103) (lf 136904298930389) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 1925339) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (lf 12416589985) (lf 423388948615282762)) (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 10256777031044682629126) (lf 3277139) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3557187603) (lf 630859) (lf 6778806309)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 34638576050203) (lf 51132995510293) (lf 8389435469))) (node (node (node (lf 1351813) (lf 69826371108926) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 117659019165736) (lf 125906229502117) (lf 125906229502117)) (lf 5570650179) (lf 68725718605901)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 138553095848026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120437257) (lf 140202699579551)) (node (node (lf 31337759301641) (lf 3162479) (lf 31337759301641) (lf 31337759301641)) (lf 846777897163456660) (lf 5436465223) (lf 60480052314150)) (node (node (lf 4228112411) (lf 14630469639) (lf 4228112411) (lf 4228112411)) (lf 11658900734477227884572) (lf 1761367) (lf 16040943847))) (node (node (node (lf 110512261243017) (lf 2105597) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 97926090784102505085681668) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3227961) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 53332488618016)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 14966972615) (lf 15638257865)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 122060220711062) (lf 16040927441))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 252224121671548936) (lf 116561655005256) (lf 252224121671548936) (lf 252224121671548936)) (lf 8412670172895966150788) (lf 9298167940976408625308)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 12175328519692063703115) (lf 9445746397716005191840)) (node (node (lf 120407194820755) (lf 15033171973) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 15101206733) (lf 1925227)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 136903762026649) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1153025970829459616) (lf 423388398255423514)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 123159664394326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3342685) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 6241755205) (lf 128108474179749)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 270248416591036442) (lf 414377900465750036) (lf 1639378441197944876))) (node (node (node (lf 188423) (lf 17114587327) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 126455112319016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 40136872591368) (lf 9371954918371161129118)) (node (node (lf 252219172996694036) (lf 3342703) (lf 252219172996694036) (lf 252219172996694036)) (lf 103366241058964) (lf 7449731147) (lf 131407143297191)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 16980091067) (lf 51682885648454) (lf 17114718439))) (node (node (node (lf 237585) (lf 17249018081) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 139650057355316) (lf 11745419427) (lf 11745419427)) (lf 117111478853827) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3309885) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1405189058262794264) (lf 1712209) (lf 128108608430249)) (node (node (lf 10625756950164884652048) (lf 12080021521) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819325103) (lf 119311441764505) (lf 17248886961))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 125357748158536) (lf 92919941079177) (lf 92919941079177)) (lf 56629748359235) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 120410282221763) (lf 6913040483)) (node (node (lf 2214830107) (lf 15435874309) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 6107603027) (lf 7181459531)) (node (node (lf 3422871587) (lf 15435874321) (lf 3422871587) (lf 3422871587)) (lf 17248542909) (lf 136903761928345) (lf 140754200363192))))) (node (node (node (node (node (lf 286727) (lf 2089213) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 17248542897) (lf 9150593986187843141784)) (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 139651399532616) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 7822230218758660702340) (lf 3342667) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450159) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 5839151123) (lf 495454789460115498))) (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 138552827412566) (lf 102816082649251) (lf 102816082649251)) (lf 8486466154191170060422) (lf 123710025162911)) (node (node (lf 14429708439) (lf 3228003) (lf 14429708439) (lf 14429708439)) (lf 33538661720085) (lf 14832738507) (lf 127558718357668)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 121510330671253) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 17249067233) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 102266661453876) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 105180088500219139439820828)) (node (node (lf 3422740499) (lf 3309867) (lf 3422740499) (lf 3422740499)) (node (lf 499757) (lf 128658162139236) (lf 499757) (lf 499757)) (lf 110514274869385) (lf 53332690051105)) (node (node (lf 101715094462613) (lf 1105925) (lf 101715094462613) (lf 101715094462613)) (lf 12752191654) (lf 14027448523) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 16980091061) (lf 122610110881943) (lf 140203773485287))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 1663051) (lf 123709890961617)) (node (node (lf 10404224882845128286226) (lf 13422862408) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515689) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 10805813401) (lf 13422960712) (lf 10805813401) (lf 10805813401)) (lf 2089151) (lf 119311441666201) (lf 140753461969072)))) (node (node (node (node (lf 548899) (lf 2089195) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 17248526521) (lf 51133398278171)) (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 125358553464916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 1450153) (lf 5436448843) (lf 106993846205060452603936802)) (node (node (lf 6241624093) (lf 17046741118) (lf 6241624093) (lf 6241624093)) (lf 33539064487963) (lf 1744981) (lf 7181475885))) (node (node (node (lf 565253) (lf 8523726910) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 102265856147496) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 51133398294605)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3244397) (lf 13745439023113) (lf 13745439023113)) (lf 270245118056103956) (lf 990906280989769924) (lf 60480052543558)) (node (node (lf 4228128799) (lf 14228185172) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 118761551593620) (lf 13503516619794991923246))) (node (node (node (lf 79790579942186610048679940) (lf 141304224751841) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144907794593103878) (lf 119858847760436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530505183301) (lf 123709890978005)) (node (node (lf 3025491222364862709779) (lf 3309873) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 53332622934048)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 12752044182) (lf 13893198023) (lf 128108608659657)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 122060287959190) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 136351925076026) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 7822338331541218279556) (lf 8265136760400524181660)) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040468655) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 15101206735) (lf 15638012073)) (node (node (lf 8264866511433774596240) (lf 14362484822) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819325087) (lf 123709622493337) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 1925307) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 109961363914776) (lf 55528357437477) (lf 55528357437477)) (lf 17248493745) (lf 423388948615282714)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 138552693194836) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 10268893331) (lf 3195229) (lf 10268893331) (lf 10268893331)) (lf 3959840803) (lf 5436448837) (lf 55531981545509)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 279256166205636650) (lf 50583239802948) (lf 8389435437))) (node (node (node (lf 1613957) (lf 17249067231) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 119858042454056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644392003) (lf 68725718605853)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (lf 43985364631620) (lf 9371954918371161194702)) (node (node (lf 18143619751945) (lf 3211631) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524836) (lf 6376005711) (lf 495452590436827174)) (node (node (lf 6375596059) (lf 14630838362) (lf 6375596059) (lf 6375596059)) (lf 12685107381) (lf 52232641470535) (lf 17114718443))) (node (node (node (lf 6198790635083801870468) (lf 17249050849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 128654940913716) (lf 11745435815) (lf 11745435815)) (lf 97926681079912863791333380) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 3277113) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 123710025212121)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 16040714439) (lf 15638257833)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 123709622509781) (lf 16040927409))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 252227970163589128) (lf 117661166649416) (lf 252227970163589128) (lf 252227970163589128)) (lf 8412670172896167501956) (lf 1826911)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 113813212455107) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 15101206729) (lf 7449960547)) (node (node (lf 3422855203) (lf 15033573472) (lf 3422855203) (lf 3422855203)) (lf 12819341497) (lf 136904298930377) (lf 141303956185305)))) (node (node (node (node (lf 1335443) (lf 8389369917) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1153025970829394080) (lf 14967087323)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 125358687682646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023044291) (lf 140202833862875)) (node (node (lf 14429659287) (lf 3244383) (lf 14429659287) (lf 14429659287)) (lf 31339638579237) (lf 630853) (lf 15571132612)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 279255615845777434) (lf 50583239688212) (lf 1957999))) (node (node (node (lf 319495) (lf 1153061708313116862) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 128654135607336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 136354475212896) (lf 4094042157) (lf 4094042157)) (lf 43985364631560) (lf 9371954918370892693662)) (node (node (lf 252215324504653832) (lf 3252619) (lf 252215324504653832) (lf 252215324504653832)) (lf 846777897163456660) (lf 6375989319) (lf 130857454854342)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 51682885648406) (lf 16040911055))) (node (node (node (lf 368657) (lf 2105569) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 109963645616186) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 139103053766813)) (node (node (lf 46731190509587) (lf 3162431) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (lf 8560226109437932765320) (lf 123710025179345)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 1515701) (lf 53331750412361) (lf 16712016101)) (node (node (lf 10805829789) (lf 12080783412) (lf 10805829789) (lf 10805829789)) (lf 12819325087) (lf 123709622509769) (lf 15638077617))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 126457259802696) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (lf 1369121227842879504) (lf 129206375243971) (lf 7181475939)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 5704933443) (lf 7181459499)) (node (node (lf 6644097059) (lf 15436226662) (lf 6644097059) (lf 6644097059)) (lf 12819308721) (lf 9150593986187843240136) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc01484bc988330f44b6827d06a2042c61d8c3f92ca2e4e6198b92987b042c03189550bba174423c802f005230ec25e8964987709f41a8806312aa042c02a815b08120d2261cc6a3092a174a61bc95906aa25745c180ff07fa0ce2577c3e315de0d3261ac7bf0e7d09f661a827d12ba304e0858c12986b018c1b4895496d3018c4aa810b0bba173c33b810b005a00a45a9827512c209041a783d307e22da2618c261069530ae232871e96ff08b4390427d84fa30ac031895518622eb44b485f312ca30cc4be810b0696090412d8b7e97db2fb44c04c33805e00a459c4c3180c625544b685e30bba25d44b48c2f974221544c4427d9856018c4aa810b069209f44b68bad12d203fc204815684fb042c1a5834905ea09f44b48c2d929e251c5c689710ba2173c3588555014d09f60318955021603fc263815904fa0cea263c06312aa042c4a78947004e03fc0ac85af0ba2131c02d4c2b80c60d8c4aa4b7b96f609043a04c2988d616ba613c3710ffd0df61be87fe984b0d443fe4bb1930a30940318955176225b41b887ff0bea2fba5d8c06312aa17a45d887fe984b216c4c24c1f902225c2605c02f005a00ac6054c1d84820d2a5d8c06306e225525d7c5e916e7216c3ff4b3b975e25f2031c10b16762614031835906ae25645b9895c975f2d844bc4b73983a2d9a492c09307b2222c49c88e280c72494088810b00c626341f3802d00520d241a7836704822eba584cb09122d018e01580290286018c60f895c80c7018c4a6802d005225145c1835f07a60d2c418882f177a090434a81dd1152218c4428b73012625f416d825b1761308e3828c2189061cba492c10b167626144928357183f2d4c4b08beb07b60d9c1a7895904822dea492cb3b130a042c4ae835f069624941ac8959183b096c4be8b6112f2306e1198b70924b042c4ae896d17060f9c4c683d300c6253401580290002251441881430376249408a81dd113225044544bd58a6e2f525b9cb7307a60d3c1a4824106c22dfa60cc37317652dd61b98b74980f198c4134ba1805e00ac5d04be7876e0cda5efc373061e1062492c02f005600a433b86c90d8e167c4b485cf0baa176423c8be6911f2494438c09310e2223a59dcc0717be0d4442d8c1912ba0d4c4ac8b3b0ff930660858c0717be0d4442d87ff183225d42f68bee98332efc5d34c1787a62ef260ac3a907312f7e0858bdf12ba0dac609cbeb18232d4c4b04bdf8216216c1b58029005a2cbc1208bdf175d303e2c186790c2d303641885bb0979301e4b68c071809302e1968c098fe2166a603c5e112ea176c4b48c03805e00ac6014c0590b62d3a601c59f178718ec3138bc31311300621d84a497ff1eac4164bfd80fe2fee236872497f309fc3f54bf787ce2e0a5fac6fd0e5d2fce2418bf18dfa1cca59dc02f00522e7c3b88b3b12f92fbe5d6896897db1e2c4bc4beb87b60d225f4c25b0e812f9e25c896497cb126439f4be384b62d9a5f0c85b17bf1db43fe4bdd85ea029a5edc02b0052050a5ecc7530ff52f5e34386d317ab14e44164bd386ee1ffa5e8c69b0b9d2f3e2bb876f0fd52f363b587fa979710ec2d44bc98f421cda5e3c4670b5122864a088a0978b20c42a1882e9787202c4b84bc1812605a444388a39286228a5dfc3d307ce26345dec68310612eee27b844097730f4c4184bb78b7a15044164bb5878e0d7c20e4bb3861e10825d8c26f12b12ebe13a8958975b00bc0158ba8975711b403f4ba98af6166a5d3c36506912e9623085a897470dac1a44ba18c76167a5cfc75b173b0e043fe4b9b840e0aba5ccc67710592e5e2ed87fe972b0d9442c87fe96fb0dac5be4b9392fa2e4612d834a971f0c441964b8d805e00ac59a4b8b8cee20c25c4c3770ff92e1e2f287fa970b19f44184b8386be0d225c0c5d70d4a173a5bfcb7b12b12df61f3834896f700b4014827496f31ac42ea4b73929a2514418882f0a862dca5bbc2330e412dd6187842296e71eb40494b718ec61c825b7c38116db0c3c1484b6b879201fa5b4c83113192d9e1b0834a96cb11ac3934b618dfa2d825b1c233066d2d86017802d0e352d7e315882096bb12043974b5b8dfa1c6a5acc94d00062514049824f111222ee49f88ba96af21445aac36b0ff92d4e1888b51805a00ac1964b4f86d61ffa5a6c49916652d2e3b08b4988d613925a3c4870b7a150c3974b4586ee2d0e42d87fc968312643a24b3f911223e649f88f8967b1c143f94b3b92ca2ce624184bc8d17160c34584870b792cde1af8b30966b15f42cd4b338bb21742598c3c708452cbe1b2834a965b1d4c595c8590ff5231649c88c496530c441d48328964f114438d4b2588da169419e83c516470f0c03f4b218bb6173a58fc4290a2213c422b88ff128223a258dc55716352c763e78557014d2c6e17c80a696331bfc3c34b17943e039c5284b1581b21662589c4510b2d2c464328010961f03842cc4b0d8e6209041a74afd8022086c57e465d8cba01fa585c5e70ba12c264a188aa960f221c582c06d1607219c43d4b0190c2004257fc01115fb01b4430894110f12bee442894112112be624c85cc95ef114453d4af58a021102579c011012621944a1888695e3221c0494aef84ae029c05980b513ae0db40ad4aed823e1742575c25b0e892ba6106872495cf11943924ae588d61c7a571c0ff0b5d) (q (ReplayFast.packedGroup 6 0x34143f34d0789061702682c79f0f7a33a461089fe90c333dc374886119ce283a681c74b0e3d34061ab8b3691ff042c0a94861900e27cc2c185bf0b7a264c054894f0c4a282c41086150c2e14540c082c70a7610bc062806d10f2204c4a089e310c223fc1c7801109e633fe38687f299ef27cc037807319ee19c267ec093111624e444f811299ef33dc6464cfb8ec21faa67bc9f70cfa33da67cc76313b533de05c80b7105a1e7c67ac8550fcd33ce049888b127222bc0ed4b37966e277a652c359194a276a678c4dd13cd33be08585c299bb1d34390483786d61082357ccdd016e02d435783e706be20dc21046af99ba18943578a0b13be33ac676c3a9104133ae40989e299d31ef43db89ff0e0a280a36bc7550ec227fc37e89fa8d5f1abc36b8099012a196433186b899cf02e405b8ce5905a338e3cf87e699c30e8c20c4cdf81fe0572357c6af19bb283c33b80b9016e026404a882d0f3e1f9c36d861f0d79336e40b8a0299a703646694cd9827e042c2e84cd7901e280a357c06f00e61a9435788070ce1335608f8c4499a7110c2d74cd1817202dc3f346d780e601bc36b861f0cdd333e2f4837c999b1e7c4164b3f967e024a665c5e5100133261068cc181ce0cb265ec21906511b5e65e869b13e627ac2be86d71982277c3128cc718c2275a663c0b50166331608f836902b5330e40689e299831b6c6608b37816e02d459b4cc1997a01cc03786750d3619ca65fc57b18c532f604c809500e601bc30f8673100e1b0265dc0b7016a0d4462f4cb98746208265bc219066132d610c8b5a99671c7c4fd4cb187460ca2657c57b0b2d32b64038a0a99570dec3fe4ca98af61662653c1d70da5329605b80b306a2312a651c2610e9132861308744993f1e843974c9d8d0620b264dc365066d32662418732992f02dc059825b051132561de89e299271e843984c9186be108a647c6250b6132364038a0e9917111c23d84bc991316144314c8789de1872642c80b0d81320e63a8a029903214c4134c7f90aa209a63ec57f0b022bfa63dc0d9067531e61d1833696231e7c3f2486592862192433c86708962c42583cb07012531de3c3851509e131d63c58a0a98e7038c1954c7181ce2ea2637c9ff0f7a1f9a636c87900d931ae33b86f698d30f6c20c4c6787c2107a62dcc5b140531962bd8c6096030d644ed486390c62c02631c4830b793186073859898bf0f9c2104c5d81ce0caa62dc78b13f5316604987af111a248c49d4b0b823e2c2a62bc0e704320d4c1964c55928223fa629c43d0a4a11d2628c20506860cea627c5750fd531361b38c4b84b60a425b5c3cb16d53126294871e988f1f0412f874098830d9c1a34c3583d619a437a4c33894230d2616c52d08dd304e24f873f0baa1f043df8127014d303655c85e1153d2f0e2968474977f1f043f44bb1816a02e44f789f70bc21be25bdc35315df01340a1465f900e202c56f867d156513262e784c90ba919760e081cd083d131e32f865c84fb0dfc0f6815a80cb042c5d88aef12b201941aa895d17ee26345c183d3098e25b4017802904fa30344b2427d82162ec4577895900ca0d544ae8bf7131a253c4a38b8307c60f9405383d3098e25b413e806312aa20c45df867712ea07b42b58b698bf21be25acc3c70671133e24b873e80cb01944ae806318262552032c4c712da2bbc4ac84cf12ca01944a6802d0052000c4a2827504f230cc16b82ff1192218c45b824e899f018c4aa84c712da2eb44b485f306ea042c07f815703da25d40f081d502b22bbc4ac8c4112fa00b4014827504f2090416b84cf131a2f5c5ac8bbc899f133c3a4894f128e1f3c3e680a6899f253c4a38b1d099e2dea263c4c712ca018c4aa810b005e00ac01484bd08f231144b4859f171a25c42ea869b178625d2263caef12b22ec45b4806312aa179c263896902162e0c1f18c2c898f2bbc4ac8bb1098e2da64ae835516d1304e1b48c12898f2bbc031895506ea131a5acc1b916b131162ee85d098171ef43f04b6995de25646058b6912d1310e35186f09883018c4aa8b61175a25e44b48c3b88d617cc5714c03893217425c9c6610b512bbe031895506da2bbc4b28c0312da042c5c94c0380c6255461d85dd0bc625a460189749877042c2e8847915de310c4b24c1f861e106a577caef12da018c4aa8c1f0be62fba60fcaef12da2fbc031895500aa042c61d815b03da307c3b4875d1675307e0858c3b00c6255402a815901e6310422e8c1f09c131064a380271889307e577896d187625d4031895500aa042c0ad81e103aa310460f897d16c21b4c4bc855d1691311661e80249883253c4a38497014e30fe12c829105de1d02577c06312aa0154085894f128e179c61d815b0ba2173c24a81c515de029a61dc06306da255261bc7eb05de1f82617c2270e41307e0f689750d0619e460f898c84fb2ec403189550216253c4a3802704fa0d4461b8969187625641aa895d170610245d6896d187e016c617815a987f253c4a3827d176230ec4ac810b06aa25745c183e307ca029c03189550bce12542e84c3b986e25a4031895502162eb44b68c3b0ba230be2f18c2f12e930f6129834a987730dc4b48bad12da30f403189550bce30ea61ec96508f2310a61bc27d06a22ec40318955021630dc13e835100c625540858c3d12da31042f98c3e9887) (ReplayFast.packedGroup 6 0x22fa45bc941116d22664a088988e1f249c387488d92521c3a2c6c9150b19222e489858c910724442c6431b91a20c6a049c88d012521fe445809280db220c036487d90fa01b2437c87f00d90046437801090db21b4008486b90d60042434c86900212c9601b8b24982700746094d73809235ca5e4c70517911d9e3b38b9c9bb70da46b34c3590ae30d258ec04916390bfe05782fe83b702b40ed41dd815a0772076c02b01d903be01580ee844300b4110421d805a087210fc02d043d045601e8114822700f4089424b807e092a126c03f0499093e01f824e89130104244448d80821232245c0410915115e0178456963f00bc58f4455805e115222cc02f08b101460148050809f00a40274565816215922b1c0b10ac5014e014805281d700ac0754ccb8eca332a6ecc37717cd2cc64288b309a8b1d2c6a24c0180923002616c03718592f0e01b8bc28957012425544a38092128a253c049094d12a602484a8894b01242524473806e11ca02dc04300b515e605c8578820700cc08141078066041a082c03302090426019810880af010c02b4059808601620f7c0b503dd2c6e0248b1a82530114094446f806e11ba11fc035047d0996023826488eb00dc23a4471806e11c223bc03708ed08f601a823c847300d411c423b806a08ea11bc035046d365605a8d949a9f14946a74d639aca358a629c03718a5375e02a815a9bab1bdc37881ed0c09374e2ac854b0fd137463f1854d0fd536161ed8d849b9f01542714dcd80aa05726e5c2310525221e118872090f736f43d38093110e250c43d87930f2201b26e4c5831511371e2ba86f69b8b036c09e4dc3831a2082442c8850125370625985c29b7f12fc260842708b136f63208dbb876220826dcc689106136de07183b1065536d60c6832a910301b449188809b671a346d8c5830b7936be3158a8a9b5b1bbc3f54dab861e1dbc3f1486590ca0042478c92311e12c0e0368b03119523b649f88ec9b5308343934da781b20caa475c94311d5369602a81529b471e7c6d0c4790e7d367e3c58a929b3b15cc3f54d9b8f4220b257dc56315f6024a6ccc45f0e3d365e33b85cc9b2b06fc0c981ee9b270c3c3f14d918eda20026c7c28108411dc63b888009b1b126c2e64d8586ce0d1c120825b1522204c54c8d850e621c146c14d8586ce36141a34d8b8a0611026c4c56d0fc9361e2c18a8a9b0b096c54887a11b07205c5494d8190be15dc3f44b6386ce0edc5b14d7f88d21c7a47ac94111e935f612d83469af72a5c6bcc809152535de130834e9aeb120c2e14d338c8234cc4104d73894635c62a48d6f8aae1f926b6c66d0cd601fa6b5c6670cd201fa6b4c33b066e06840824d6787ca046c1a44d65902220645394d63956e204c5324d61806e1c8a655c76d19552f760238bdc9abf00cc01b85ae9abb298452f8a651ab715f45894d598bca2f326abc2ed0fcd35562ed85ac9aa707342ea4d518dfa1bfc5674885928222126a7c43d0a11353601980370b6121e643c8d31141d21e64ff8861141627ec03988230c4a21e44fb864f13d615ec2cb84511a97279c3aa8d2090f3218450589fb00e602a44a786250d06208436686cf193a2ef40c382c70f161e545ea82e700da1ebc43c8935928224d26a4c31106510fc61f8834e991b21844118c8d0ebe02e405b885b0fd5323650589fb102a32326a3c2410e6533c605c80b308f2120c6784d45817202dc6a1c7b50fc935062dd84be80e7208c405807297b321143ff4bb190b62f62580c85b17a501ce5808a070d5e01cc361885d176134fe3f8859880e727bc5808a0700de01cc33a8d3b8bb63012580c9ef10c22c0269bc5d915f12c0669b83511a62283c5058823016e02d403780730c4a20841d18b010cea34ae42f8422960320841d18351017202dc05a841907a60f6c41789e30f3e33b43f289df1a560ce44ff80ff0eae2c044eb4d37941618946988a0f10420e8c69b882300de01cc42f86751a7627fc69589df19da34e2695c0b7016a0d7c20c83d3105e1e846954d3b8c4a34c4507882107461abc05c80b7016a34ec4f18ced13be0d7c20c833907a603642d180ff105e173c57c89d70f3e042c4f3813f0fca013469ec75713b534ee40c88229a7320644f14d379a62282c41180b9016e025c04c8c5b0fce34d640a87d098b702e405b87e70fd61ed43a58c5a9a67061c3674d319022208a697c2330e4934b61ed841e9a5720545014d2988a2167a692c37f083132363c58a0290c3202c411c6af017202d4037807310c23234337867310461be268bc2190659339e05c80b3132e026427184e508ba12aa646cd251a2e198c4fb89f3191a19f46734837816e02d41e988369a4f02e405b8ce29a4b208c68b4d2382aa275a690c0b9016e1e2c3f287b51405347e12a87409a2f1abc430806f00e6345a68ec3fd066d346e02684bc9a331e7c4174d17817202d4338885f0df134562c18c629a27110c2cb4d1186a205725a4c0b901662d22687c74f15c934363b08ae49a1719f44164d098e3e11ac4f34cf790aa1faa59bc4790b9921864f9806f00e633dc374886113de175c2f189eb166e19ca682c2330ea21c8a59bc9d70afa18946308b36966302dc05a8377166121864f9806f00e621843468a0f1a0a201c33948899112024a682c9f310c21a345078cf70dd217ac4f380b9016e))) (q (q (ReplayFast.packedGroup 6 0x1bfc6bc4c25862237fc6128979137a2ae454f8aad095f189c2c187f30b2e32a430a842d01c214442de84af0a76115c47488f510c61c242454e2187aa05f2257c5bd095e1b3270fc3d519f930961888e1f0afa388451c89d912b2267431387f30b2e1bf42288717147a28c47068759184938862be8dff1c4238947168ac0974716fc0858ba29c5b0c44715c7f30dfe38a64048abc9c4f076c43788ae9c4b189c2be83110fe62e342cb8ca90c2a1bf4380870308a2038471185bc920b076c2798905115d388e020853b0916004447e4e21843215f454e8627136227b44b683110fe638342cb86fd06a211445508a770eb21ff270fc311156a2a6c2bd87f30dfe38764048ab09c1b0c443f9832d1a921c0438180e901c20e944318c6d1c1318e4702c4530b2d10de21b8e05100e2b72702c4371c1238144038a709c0b38144038a969c0b38144038a5a9c0b38147068e1d100e2b0270ec57d0c4e38744038aca9c3b3844188835504322eb42cb845308961fcc65483290e0616f436680e901c20e9402080b115fd38364038aa69c1310dc7068e0914ce299433c8a629c1338245288e15949e19e45264e0986223822708c807148538365468a8b0cf22a22704c83f1c0a15f43f98e09157219e454f4e098dfa1bfc704867915761f1c55e4e0995461f1c5504e05900e2ad221bce151bfe10dc5338a61134a27845238a6514c6189c2be8d0b1952185c30a85bf10621b3407480e11c2110de70a8dff086e0d441b48831105a0f5c1ea8e0506222d4c7048a39147628cc4ec899d146a28dc2c18e0c9c1320b470e8a8f13d226b45458a89143208642c185bd065a1fcc2a080db0e02382270ece1901ce0cb410c8ab9153e2ab470dc627195138664cc89d5143e05f450e4e159bfe2b7c5668ac3131a27445068a4514e62aa454c8ab714ba08642c1862706aa0c442cb87f308a6112c2cc83290c2e1c0c05f817f074a2bfa21bc437152a2afc52089c9140a2b245598a6f1c2a296270bc8a903b53856313821910620f5c1ea8e1506a605f62be86270d9a1b3c5ea887f115e076c0be86169c2b1b3c0ea841d1c270e8c6a44437886e299c53089a513c2299453186270afa342c2cc86170c2a16fc41886cd0d9e061405f8e118366059c29982e71c17228c5784437886e382c51c8a3b146628b451a8a370622160c707c99d12b2276441883d707aa383631387f30b32185c30a87010e061b3405f853315e5382e1aa8a4b14a2293c313857d1a16185c418816307aa381221bc831105a0f5c1ea8e0506222d4c21b8a39147628cc4ec899d146a28dc2c185bd0c4e18542df87f30a82165c2cc8429017a38263818af29c0b292c52889a113ba293c52686270afa16f42cc86cf0c2e16fc2a08185017e04b4578889301d510de41883d507ae20b41888e05151e26f44fc8ab9153e2ab42c185bd0c4e1fcc30a85410d9a10dc3c1850f15e2237c2794e0596a60c4441883d507ae086419483a3074e0e9420e841b03aa0bf41388279048200fc055834d021638145458a891c0f160c2df4e059c062aac54e857d0b7d380e3678bd70c722c1a6ffcdff1c022aac3468a9c9c0319f43418a9a9bff2b0c5548679156d197e32f8abe9bfb2afc3158ab29bf71acc35a801c9bf3152c2aa84e29bef24a43c589429beb04041e283389be70d6402682789be32b0c3158ab69bdf07140f74ded85e60bdc105425f84be1d226f5c78b15ad37a63aa873e9bcf15542a884409bcb012402285d08a1715442854de38aaa12aa649c7051925378655e862b1561377e56d878b1599358601a8d609bbb028435f46bb806a00cc19d46b78d76028c35b49d3813e026c35f49cf839e04a24e5c46709b9271e22e84dc938702cc02d49bf957218ac55649bb936e19c42d449b78b5e068c2d449b3824a0d224d7c045008e0d324d5c07b02ed269e02480470e91266e103899a93470864594499f86760ce4167823893370b2411b402592de00924cbc96b133d26564c5899a92a725dc4cb494b930e26524a3c98f128d250e4c189429283259c4a0493f92be24fa49cc957127124b64bf892c925325ec494492792b6249a491c9631245245e4b98916814f254c053491592a62452489c9511225010e01880428073252401c48e7804e239a02dc03100b5015e018805680b300c402c405181560142027c0ab009d014e055805280a300ec028404f8076013a029c03b00a5029e4a580a6803b0074053401b8036029a00cc019014d00964d98024933f26bc012499b939e00924cbc9bb004926564e58024928f274c0124943938e00924a0c9ab004924fe4d180249273266c012492d93860092494c9bf0049249e4cf80249247269c0124917936e009248ac9970049244e4ca8024813b0274012409b81360092024c0490049011e02380248087010c012403980720092473c9470049027e04f8024808b0114012406d91ce01b2008c8e70021024e491809290db248c436490d9246243243fc93910fd21be49c886e90d724e443549059272241247dc93911f523be49c88ee8e1f24fc3874869927e21a246ac93f11a922ce49f88b2913b24fc44e4895927e225243bc93f10ed222e4a1888a8637250c18d4911928624b2480c943122d237e4a189009183250c46048b1928622c2449c9431125220e4a0888291a3250446f48bf9282) (ReplayFast.packedGroup 6 0x3a66416879f12fe27fc3f087e3061a39e66b68c491cf13a4e74c8e92895f12bc2d64e998e963a62750c46d16d53a662c788310ec20f4c74c8e9f86d23a7608f83489d370e9410a83289c7f224c31686cb160a050410a8e3e9d331c445688aaf147a27f44e0897d144629fc1aa8d0b009a1e7c3d487a710620f5c578809311d622f474a855d0fce0bf474bc27904ee07cc1274e958d9a18a46df4e938e9639ca746c903086d38de2c5858902c62bca710c5a908da39e2481c5db169d12be06c8e51065510de6ff8437120612bc54b8ab51582296c4e68a09154e2b842bd8e20895f1c446ff8e37158626344e88aa915322adc2578a5c9c6f37fc71b8a8913da26c454d8a4d153a15f4710c6270b32185c41880e702c6388271bcdff1c6e20247468a57105a1e7c3d08e9114a93a366ff8e3710120c4474a85831d1a2af459e8e9315753a561888a8b156215ec59e8aaf1d2716f46d1cda310593a36188882d0f3e3a34748c7e30e821c841868261046d3a3674686270fc215743664e379d2229445278e371c953a461888e930b063a443f985bd105a1cac3a58aba9d272a2c2bd87f30b7a20b4395874b155d3a46188858310623a4c1eb83d50e522cf44048e8d138a28047484e93862220c41eb83d510121d2c2c18e8d13fa2704748c62718c205f2747c77d0c293a365458e8b95222a4c744c583167936a62218da89d0f039c742c6270b31240e21b8e7f12053a0e10687209d030e0c4024e7f8ebe2d5273ec20519421d0473dc557094539e65b588269cef20245404e758e9a2d52739c809159d39c63af87209207163c21b87111bfe240c55a8ac114b62b745538a4315c2160c1888e2b0fe5240e4818a5d14a23996527895f13be202452b8e370e421c7c2368b6b104e342c6b6879f05961f8a71bcd0b0f421d2c52a49039bfe240c5548ab70b060c443f985bd08f238b43828ad51c6e3992737ce3f1cd708546364e658e421cfc3a282051cd538de382874b15a9240e6ff8e37105a1e7c4048aa30f42240c5504e379bfe399471b882d0f3e202451f8705120628f271bcdff1c6e3992736c465088139ae3df87210e3e08dc235846d061a15e43f54e698e961cfa71bc7ed0e2220b43cf8e331c6e20245588705155e16f43a58da09c6f0d545a9883107aa0f5c41687ed0b1e38ac4dc89f510122af4385870d0f061e9c30e888902ca21a2715c35516a620c41ea83d7105a1fb42de85bf1c5e0104219872b0a8238dc444820f1c561c3a732c3111cca395c51b4e6586221fcc2c185850b0e25c44da89f1106220b41eb83d50f3e202455887a10f4e2abc444874b10d21d0410782991cbb09041014e33905a1e7c72d87a115a2240e3a5871f0fc21cfc235846d0a9215e221bcdff0d6e0e1c21b89031596294c5668aad153e160c1888ab913f226f451d89790b1e1fcc2de85bf106220b42a0843303720f544448e371012083c5638e2b90d21e0c71949038d6e0e1c21b858f1bfe240c7158ab51582296c4c48aa714862b842c182191cb938ae6ff8e2b154a2aa451a896d13da26c4526835504320c444048329106220b47328aa29c9b2bc43c68b049c5737fc7158a5d14a225744d089dd149e160c7268d0b0fe60c5c18c85bd0b7e20c42a081b907aa0e4c444861d085e21a2715cdff062238ac72f8ab712e226d44f88a37156608641aa880915620ca4733c831105a39963d3878d0f1e0e9c731c3d71cc30f545834e5f8622395e2c187f29c5738ac6ff86ff1c5a387437f8e571c8d39762de85bf1c6e20c272dc80915ad395e10c86ff0fda163c4048831130216f471b85be9c570c4455585831c55240e6ff890315522a9c4048e571545396616b88cb05fd395e41687a106d638ec550490392062adc55a8ba390122e8c5584c1781da21ac44b4b0396060bfa5d1c82d0f420dac71d8aae9207160c4818ba307a6305c5de8ae09cab39145144c1787a6305c5de8a5c982f160c1888c170fe5394e6a48e518746209a60bc6ff182e38b2727c10b0691393637f8e4b9012295a724c16515fd391e4048a3e9c8b17d46134e43901228925d1c5831745390644a887c9c6f06e4717804107aa20b42a0887f110a225c4578e3f0c2e1b3c0b08e369c7f0c44316862918da0e941978d49017a0d4c0764e3d86d638ee3a987fc9c73150462c4e37871a076c71ac3531a9138ce062861c9c631d643fd4b3f80820f544168541167e122a717c0b1015a1b4a716c80915b5240e5608e2d14a114ee37f87f2886f10dc1e989030a75389655c8a9f0cf22ab2711c9f3003a006400d8916895f0c442574e0d92e226d44f88a37156608641aa8e0c9abb17f4613453b8a763572705c3110fe535766ff883114e514ee6ff853b10622a6229dcdff0a7620c4554453b8a7620c455b453b8a7620c4566453b8a7620c452e453b906238945614437886e14ec481c807152e29c455a8ac114b62a9c56586791c4914ee6ff853b14ce29844b089a514d2291c5328a630c4e15f46ae85971952185c30a84ad089603a40708902984b382c0b349038b7a16fc71181b30fe6059c1898869114914ee6ff8c2514962944529895d134227745278a4d0c4e15f42cb86170c2a1144229844b02c205942de853b1c461fcc18b8869120621f43c784f29c471bf43818e22984b0c446128a8f15122a5c54585830fe6)) (q (ReplayFast.packedGroup 6 0x28dc2be867d105a1e7c7078a3b101228fc59e8a3d1c7f1d2c7534e0f8cfa15f47074c87823e055a257c0e7142109362f48c26848710dc2578243158626e4560897513ea28e45558ab914a208641888903157e0d546a483a7074a202455e86ff1cce27cc34886930bba17643c68a1f14f621f46368df31d820b5c4424243895e10dc121824d14a6296c5278e4b0cfa28b44818a590dfe27744d0895d0b1e20c441683d307ae0f543d38889012623b44678c87001e0c5c108829904061c6c120878d0f1e0d1c22a82ff06d237cc5094c879c7e1fc418c8393190e21a271fceb50fe611662c58868849b090c2578437049a11647238ec31d7208641aa8311065220c41e983d707aa0e347218ab51c7e3b1a766c2190dfa2ffc765c71b15e23b2628f8b049c7f28244e6835506220ca41d18b530b1e17742ec8a29150a01346f982fd083e07545eb86d30d9e2bc444285611c7d3b1e19680d90b5a27cc31287ed0c2d390e10c835506520e8c19685b51d8e17742ec8e2f1cee390c0268df301b609d417e803f083e07545eb81411112227408a4ec7865a03642d689f30c4a1fb430b8e1c9d8b1e7403689329d872b2c75ec809158d3ae633e8e1d1569391e75c89031cb511661268e471485093612184af08b228ec51b899d12b2276473c8d0b1d7a1ea445d824d1d831bfc18887f31d6a162c43482131d7f0a641014ebd8cfa342c3d487a711123aee1eb883088b3090c257843708b22ad4565867d131228244e68e671d73240c56e4e6784320d547338d489d33176c3fd4cd393fa270458348e9861a1f9a22cc45911d2086437f83110fe61c6c2158e99065a030c6694e9986a20d4c5cb8a270bba047c74685d10aaa376c35e4cd384321bfc38d802f0f1e1e343ba8311070e27cc6a485db0bba0e8c1d38987140e2724502882710fa19b46b68869061a07c411d82d1056a02841f181ef083d23a64818ac888b30c442c785b506aa116433e8aad12e227c437f82190fe61c6c194832d01861e343c7842b074e220c636445988b217641aa8311105a1e8447486ff043227ca474cac50eaa3aa222cc3550622163c2da8831105a0f5c1ea87a10f4e116455689b513e229e437f821910fe1fcc38d832d0186111c2c6445987a60d545a983111d6a23a422c8a7c91d30d54188821906521de41d1838d104e189430c44599c5e163c2da89bd10e223cc47e848d08b23a7c51044599c5e013447484bd0ac21162121c4af086e2b8455b8a5d048619ec33f8e2d19a62b3437f8311148a086450689d1131a0d544f983290bba17643c6878f074e28ac5438c6d009a37cc44282d704e9090e52e8ae10486334e4818ade93e71c6c669832c84870c445668a45043228344e8898d0b1e0d5419683291c5a0e8c1d383a50dfe3ad43f9871b0f1a162c413887d18da21a4312889511da0a6436686cf01da1154101855f03ae090c44244af886e12bc33b89f3158626e4560897513ea28e45558a5110121a443498abd1d3234dc7378aba9d3327dc4fa8975137239bc74c8aba9d1b1774732c11f0b9d27ce25786771d1a10dc732867d0d121a1c51b8a4f156a2acc4048ab113e634dc2ec8aaf1d6f1e843828b370e5d27ce4f9880915620d5453c8eb7155e3a663a58e989d6f0c444f889b512e21e843828c930e5e1fcc123824508f211f444488690192030c2e6832d0bba09ac09f8a1c9ccb12bc33b8437131a27445068a4515c22adc52e88090cf619fc56d8e651a6e39bc56a4e65948a28344e8898d1cde399456a4eb58e163ac62c487f29d2b076c36a4e6f86221c143f9858b0b1238cc39887a5111221a414c820f040538ce123824515e512be74684371c662b0c5708ab714ba20241888adb1d622b5438287f30b16162456f8a4506aa0c44257846b0bb216bc06c8ae9065912be56f8a4515aa2a1c1aa8705062228344e8898d0e22163c257872f0e6211e42408247048a21a443188891cde33545154e6f912201340eb88e916f61b3c0a0856101c639ba257c355141e28344e8898d131e1e7c3d287a31d2a28ac2ee84af0c4a35b43668eb3861a15743f34e958e22163c02688e90aba1f9c17e830d1be635b4106882707962ff2474c6d31d2a075c44288e89d631d2c7548e658e963992757c5dd0b5139965078e989c6710dc7198ac110122af47328e6b9b362aea732c74b13ee20b43cf8be51d3138ce74684371c66296c4e68a0914862b741aa8e6515a620c44168bff07a60f5c1ea879f110a2bc4686898914122ad4388858f150a39ac74f8a289cd723a41aa804d1d2a15742b087e71c7e0bf43678e6b1be539963a58a0b105a1e7c5f2873f0e822a14250849f0482098c1308ea3132a00646ed8a29009a09dc17e87e89c6738cc7324e798f42342a719ce331cf13a4e3148eaa9cf320b43cf8cd10fc21f8c1868d611cf138ce7198e929d5b047c0814eab8ac21b32719c831105a2ffc1e983d707aa1e7c3d087611c6639dc723835516a633441888eab1abe12bc3128d6d104a1b3c18681d5083d3aae71787110b1e17744048e43156227140268889110a2bc44768e950aba15843f38e3f05fa1b3c13c8e6b83b239aa754cd37169a2f942ac81cf0d793a666b08c330e3e3a8c23687eb16d60c346b688269d273a4c416879f1d323a9e5f2873f09423a8c3f04ea588861c7a751cc490af1) (ReplayFast.packedGroup 6 0x3a42773c4510b35380e77381db1c051586188832d01ce03846bc878316a220bc41886890d0e3bdc776888515e221cc45488c918da228c70c81db02d21b541cf856103f6014417f826e9df702ac05782789df311442cb87ed164d3bde16d82e504e122361708b06885b1fcc2cd842d11193bce41886870d1220bc3c1820f005a0c447798215041e086401683110c723864721888115e21fcc3d487ad05c222342168397064e166a779cb0f1de615fc2cb8ef5885a1fca779c86b10d2229c444816905c20e7a775c2130f060c445878ef3064e3baa779c5990b3e3a9c2298c6c9de322145788c6d1c32114c2cf4eef8f0620b441786890d0e0f54776c88511122bc46368e19089221a4587c581161d11262bf84490b2d3bae1cc8243072d3ba622187249dcf22a445588851c323b965ea86cc9abb255c6ae89669dc717947184ee18dfe2a8a76fc57b0b7d1e0e18883a701d20caa368c0090f06202c3688ae09dbb1e7c6f9804d05b609d45788241160a1d24227856108f212ea0e2c1c5083d3a4600e8019008d1b46368888b94862b7434186870d1219dc70683111d222a9c5218add06aa2a5c76f832d154e2a5c3058e8d1452036c7658aa71412273454b87a91dba2bc4007870d11161fca76fca4315ba0d541078a431d963b767468a29141227343d087a915a622140498d37119222f454282ff049e3b6602682769d232a9c5218add152e0d54706860b131228244e68311105e0f54578888501263a3446488bd14523a44194832b041e036c0718edd10ca2c1438587f30862148428d872f05fe1b541278137826e09da748caa7152e3a345148a09139a20bc1ea8af107a6290c56e8e0d06aa262418883a7071a0e2c5828ed9065a036c7658ed30e163a4276cc311064e3b2c4c4898b1412273476987ed0e161c147488ad30176033c08585d51aee127c0244ed38a2a1e1a733cd3715a51b465218add1cce2b2c521835510620f541eb882d1c1a182c50489cd06223b6c76c83290656083c3688ed51dba3b4c5784edd9146230414e839d017e05a2368c83107aa0f5c4168a09139a06340bf81851daa0e74368829d17aa23045784ed990620f541eb83a71db13b6e521820d1d961e7c50489cd0f421e9c56988850e9623243a082ff048209c276cced91da72ffc7694ed9931228244e6860b15e2221458288a90e4a2a5c221846b150a158432584c1009a076a76bc04d09813b563d08ed395a63b463a587209ccf2b744c48a09139a399c765c81515b1395610c86fd0f5a3b2a726c7a91c99384e10c8d488f0700244058ae10f0639fc5654783952e290c3c183531ca91e0e5218a9712062a9c7228a2906d61ffc2f88a85009a2ef41e982191c261e0a5e0c75315a51e0e20d82fd04f1192e4c48a090d9e1b4c28c806d123a192a121c2e117810026121800914ba1e0c52d4ecf89322c2a3c1ca4b14a2293c313857d0cfa185c30a8831105a0e4c3f988090f06295a761ce7f14a53a6e1c986169c5324242b1443796262922004c24300122b0421b8e29157d38f63cf8b989c532a34555857d158638f474d859915561a4c3488a8d0afa03844fa897513720c443f98597085a38a4748c70d10ca3a445784e9b951a2aac51c8e3d1c1a0d544fa897513722b0c1888e9b06560e9c7304e9b951a2aac51c8e3d1c1a27d44ba89b9158603a4730c57d0b2e185c30a8831105a058c288853d1cc138f651c8e0d13ea25d44dc8ac30c5e18cc5828e3d0d221a4c4048af1157a3a461ea8e3f8f5220ba71ec9f513722b0c418882d10120f5c1ea8abd0f4e2bc2707c62f1c0914ce3da873e886f090c0048a8d155615f421b450f8886166a21bcac1062238a459e8e3d157500261888243086e00244c689d1141a29145708a99156e15f4313850f15be1fcc63085990b2e383407480e1085a14cc33f880915b61c344358863115e38fc6364ba388862ba2299c42d0c2a1b34288853318da3154431870d09e5143e54c86270afa143a482cc611455143e630824d1455002612184371c1e2e8c004867d0d121a1c5458971136a27c455a8905155a3b0c5788889110a22a4464850f1c1a386463085970b3203a45828e3f8a2e3a5270cc63d0c722c12706c3551af30c4474d450f90ee2a2c4f889b512e20d5418887ed0afe1604434820f065a352407480e70b220e940ed8b050daa15742b0850f14f2014417f876104de20243f081fb15621e7c3c340099c1e35e44168009120a2ab455a879f10122ac43d08e3f155d24161aa87f5062208647068593865a05f63f685930e35002641883d507ae38bc41683110afa189c760817d0fe618542cb85990d9e002404587830a2203a44824d799c1e2a5c4168e191af22a3a70cc79f10122a4c3d08a910e963a426bcc9ad13d225a47338d7897472e8c54b8ab515ba3b041268a2897472e8c33e86890d0e2a2c4b889b513e22acc7618af1110a093450e8e1918c2039c1a9863d0c7231b41d282150661386633e857f0b0226d44b88865041e0c4470c4ec387aa20bc3d48e1c9c87083c10a8c7c9c330d4c6604ba39c322e8c5594e1990620f4c70c8a951d823a7c5134e1990620f541eb8e431d822d3c2f48e189d83189c75cc57d18c1390e4168b551af21e847214ea78afe16044314e4b8ebe2882723c57d0c4e2c4a721c7531521383e1888a431466)))) (q (q (q (ReplayFast.packedGroup 6 0x6ae67683a906220cac06c8d791532384c5668dbd141a2634312863f0b6221f4235889507322a1c79380bf036606ac0768f81809a05027bfcf1305c22b0c0048f7514893df616c82769ef7157c23f84be9ef306e40d781408d0306f43408af09eef06d47934f7599da36f4312863f07522a647098acd062228344e8898d1a9235e4195820f10fa220406c8895118e16c4221846b150e3dc40768f39009a12f421984310fe53dc605f80c3073a1fcc16f8f4c85c33c4c305800905c228e45468f7106aa0d4c55f8f739c8a287a7b8ca8d13ea25d47a88abf1c8a287c7b7c31119da14846bc8db71ecf191c437891a9ea30ea44fa8975062233b46da8f4b8a42191c48e8e0d00d90b8678980091e960b845198f511ece20c27b6c5f50ffd3dae00d89269ecf0d443418a351e9e2e5c5204f4f86ae3d3c5084f5190621a1c3448dbd133a25644ec888d875233b431f83111a920e5c41782c511190b861708f6706aa0d4c7a888309ed3006c4a54f518d063d447a9cf53144d3d9e5ed82e09e9327547a2c10b02812f6e3058ced0c4a3d144188ced0cee1a0c3638f6317b625b4746895485c33d9417083531e910b864d689e912d236f441886870d1233b431f8d79160a0b845784f49977a3d22720ce4101d93d267a48a189ecb27a44b4860b152a0d547b1c311075233b46de8399106218fc3448f269e973c4c00483d707aa3d2c5198f6314820dac5aa87ff0bb628d46de899d13b23d947b38af09d5718fc7554f6792b22764676863f1ece2c127b2c6831eca20b27b3c7970ebe28ea7b2c7ab0ea628f27b1c60b1b8a0d5c1ea83d714663d7e5088f4f105a26744ac89d910f6205451f4f5d8a823d562e185bd0192044a7a7c6770d063a3451a4dc5933a25644ec83d507ae0c441d48f4f19da36f46a4832b0c7e0b1406d8dc510de31b4440882d114e22fc498887b02d21e6c1ce821305393d3e4ce895913b20ea46768dbd1a9218fc1628e269e973c4c0048f2f1eaa3d741a983511c973d2c5a787fd0bea3d3c341895513aa0f541eb8ced1b7a18fc7af87971c953d767978353143209347ae8a889ec302f42c385be9c4f2c147138af09ebb1a0c4f489691e960f541eb8ced1b7a18fc7ae8f5f960a3c827aec7971cfe2a3a7adc0d90b593d6618687ea9eaf1e845684f5580123c4c7978f3f86aa0d4c54a8a271ea628144e4898507aa0f5c79f4f538cee1a0c7468aa49ea32d3c7a7c5db0bea286a713c68703fe2f5431f8e270da53d363bf829c9cbb00ac0148063027d37161ea83d706221a1c34186c710fe2bc45ed88a7113e2c1415d839d02d239746e24f4b935a39144cc4f49849a2a227a3c11f02b13cbe67686251e5e3d1618883a913d2384c4fc8f43815602c419580d90b62110c2358f4189822792797c31116a23cbc676863f075236f41ea83d70c160c447a0803d000e00ec6bc8f27028222041ce86c7118e20b43bd829c9e83182c79a4f3f905a21ec7924f3599da18fc6de83d507ae0c441d48d491af23c9c1078b0511020e7457888c70d0e0a7443d882c9e5f33b431f8dbd1e6a3cbc4cc89551e5b0f541eb8f2c9e6b0c443418f3d16a23cd279ec041007a170a79acced0c7e36f479a4f3b88d616a279ccd491af23cde1078afe9e6b1a0c1ea83d71e423cce6bc8b049e63161c06285be9e5f33b431f8dbd07aa0f5c795896d13623cb66bc8b0515e21a1c7904f2b87a63a7a794c4650b513c9e1888d79065621bc05f88a702d13c9640a8ad69e47002c007858c9e4322ac5788bd503b61b4a789c0091e263b945614f1f835e1b3a789c0091e263b9478e42e1905e0c441d482e1072d3c7618883a9072e20bc3bd881515793c6e074832e9e2700241eb83d51e263b9451c8f1b06a6287c1268e7f157233b43218645153a27d44ba89b90f2e31b44428b550ea63c5c55d48038ed6200a78dca391cfe268c55c4bb78d2a2eda78cc5410b793c5e34a8bfe9e2b1e5457f4f139e263b9451c4f1387aa0f5c3058ee5137225d44fa8abf1e230d5418883a919da38346a487830656148410780e10b2231b443e88690fe6228445f870b02d20a741ce4ee58c7633b20ffc6871dc9002600481ff1016296a787c6ff14ad037e4428af11c323b2c2cc859708a6112c63680df10c93c3622884bc9e171d545f24f098dfa2c9a783c5e71cc911264428af11c32112476585988893039406e8c6d08922192781c8df15e1219e77787f30e360c5c4334eef8e061c044324eed8d063b7a0ffc00903fe202c5604e1f8f422af2368c51d0b3507fe00486d11e06290c57081ff1c3e28a2765c57f0b02219272ec0c502292e3e0738b8e9c3f039c1a9898914122734188860b0f0635e4196820f1de63bbc1eb83d51dda1e9c765426f84120ab20ffca4303fe0d5456e8311049a2d54553857b0ebe09bc5654bc187ae387a137c7f30dfa2f020ffc60b148604ac4c48a09139a3c146a48989141235e44e6812b1e0a15841ea83d70f06380c3438af11c32221463688731dda0da41e98311074639743f9841b03fe0bf41378597089a0142782cd790f06083c7798eef07ae0f544158e029cbb15ec55387ed1af21e0c095898914122734188856107a60f5c1ea838b1c061a1c1b4811f1dda39741a64f0390160022780c57b15513bfe77e82610baa1ab47484c038bce300a77ec2610942) (ReplayFast.packedGroup 6 0x2b2c10c8e13071a3b1c2ec8a85009a3e5c76e4faf8e96158438f873f150a110c23c8d1a9c9b1e9c7264fab81b20cb410682191daa2b2a7d4ce9d0d6d3cb61aa883107aa0f5c70b8f2d0c521b3c0ff8cf29f4f1b4c28c86ce9f2301347cb4f0584c61d22715c10f10ca16143f984330b792cfe12e83468e5738bc41883d7105a0c442c187f30b7a38ac380872b167d3bce0ca80d302053bae7cb8e629c2f20c41ea83d706220e9c5a98e170655222e33e82e10b1e3b244458ab49d9321540044e199d1a27b2701c20f1b6b03b41964b53862236d2170c00905c2215456045618e9e2f92216c7030e02148457f424386220cac1cc839701c206dc12142e180120b842b08fa91e0a3e9c7608eeb156618f431c842c8ac319f442a8ab485c3002417085611f52380c7d3863d0c720e6c216c0e706a620c41ea83d7105a0c447068b53065a38bc10c820f1f5622040458bff0f4e390c2164e039c063e9a6dac3a71b69380e31e839b10620f541eb83d306aa38345a98e2f1c063cf44cc8e9f136115862b0880b148515862b08f9106a61b1c0738e190156050a70cc60b1d923e8a2b0cf910d8a1a0c33b8fa30ac202ac4ea89ed023e173c2ea85e708f212fc4f245618d0e182c1aa8e0d16a638642b0890310162732764c6870d123eac1ea8ef285c300241708ec91f523e9c775c83107aa0f5c775839a9f5b083c1964eeb9f4a07fc7d54ec98c160c4434486871f5a27644ac899d148228cc1ab80e70b3e1e0c195832d08860e941068ec9105e3bac3928a3a9d931a1c76489029f5b3eb47c84c7386220e9c6394fad8c163e947d6839b1de7039c1a986870d120c447d580891de60cb27d6c3d50d0e1a247d18fab81ce0d4c1888e0d16a60cb41078449007a00ec09f42e180120b847d4c85514852f065e085be85c300241708f059e0a3e9e42a8a969e0b38bc1cd883107aa0f5c1aa8e0d1f1a2d4c7828e0285c30b847c8c80b152d0b8600482e11f223e9605880ad0da93e8e4058adc9f23182c1cd856186aa2d4c2b08f0590aa27322b0c3551e0a15827c6c3550f050e6e42a8adc85c31a0c1708855154d0b861cd836905c10e6e1e98e9d05c32154514400980120b8452e839b14a2293c33e862b13ba26844ae8821075a392a761c3ab05760e5a481c3d707aa2bc21cdc2e1001229747c88a4b07362944481863f0c823b0c4188b5507ae0f5473f8f8d14a53e5e5ea8541097d3e364ee89a112ba1e5c7c64ec38c4a19dc34186c7149a176c5908d550ffe042c06c8351028e04f450949039f22292c4ee89a112ba20841d583ad120620c45aa83d707aa3b0c7c6cb0515e21d4c5ff8a5492072944341890314993c861f18f9a87370b8452c800914ba3e4452589dd134225745288f21073620c469983d707aa392c31f8f971f193e663b087209f2f3e5c52e4e4b90620f541eb88210d9a07fc1d5851b160d0e6e516860b13ba26844ae86770d121a1c3418a4d1c9618fc3208f9f105e3e6457888a3160a0eac15d839707360c640b44f9986b23e627cfc9dd134225741ea8f8d9f462bc2725c683149a1a1c3448677145a0d644ee89a112ba20841d583ad1f1a20bc7258f9985b61eb41728a5504ee34dc0268a489f1b1a1c34489dd134225747c64f2194263e4452589dd134225745288f9f0c7e19047cc883107ae0f547908fa3960a37c63c98df09f3f3e4452589dd13422574528882107560eb47cf883107ae0f5474a4f9f94263e6633b86831d1a29327c8cf91149e15f4528867d0c7620c4410838d0c2d3e561d588209f271e5c5294f9194a23e4452c8f991f2620c27c8cf9114a228b41ac8f9f14a218ec4ee89a112ba20bc418868910420eac1d68f949f43148c2bc4f9f87aa0f5c31d89dd134225747cec82107560eb474a4f9b93be006400e801b127d3e467c88a2c9f27294434386890c7620841d683ab13ba26844ae8ec3160a2bc47c9882e9f330dac1ea83d707a618ec4ee89a112ba20841d183ab075a10740ea8ec3160a2bc434386ce9f2f20b43d38df09d871e547614f9194a218ec4ee89a112ba20840ff83ab075a3e4441788310d123e5c7c981378c762bc4442809308922c14464893b0016003c3c8851b0a3e0bfc3d786d50b3e38cc09b4f978c7607fc41083ab075a3e444188689105e27744d0895d1f2b3a547c9c7a91be13a560ff88851c4e22a428d8e949f2327744d0895d07ae3e361ea8e4b95e22c143c88df1902a295a170c00905c2392c6f88cec9c970b840048f8d1f0a0b84004835506a6392c7c98abf143e3e444184f939e262acc7ca8f7e9c973e141a9835505c200247258aab157e287c7228f871519392e7c2835306a20b840048f7f1f26163c7254f959c8a28727c9cf8506aa00241708f8e9f2309346ff4daf8c7636ba7c7cdfd19d93e1617080091f0a3e3651c8f8b9e2628da7c2c2e100123e147b8cf7115563e261d4831119da18361cc860d10613e1e3188cec9ee30ea46a4820f06220cac6bc8e13155627d44ba89b919da148431b8881118e24c47b88f391d6a1e6a7c2c2e100123e0c7898f6392e227c47b14e179c5e07fc3678885030a385a7c1cf131e6b27c44da89711e693dfe7728a8b1e2718ac67642e19e260b845228a991efe0d541a98f8315bd3dfe78982e1148a2b0c30580091efe06aa0d9c1b3018a05a27c1ce451455)) (q (ReplayFast.packedGroup 6 0x1a627f6cac7144a315c5494feb90ba2d3a5d4c0e708a22ea27f4c57d16793f9e45581dc9fcb21742fb8b4e9fc71a9c3518e909fc3110c7efc0d90b353f7601d803f137a3f6e10c82749fb3039c5bd4fd781b217bc2d64fb3816a02e403986f69c4319dc710831116a21b0c4048f8b150227145008a930d221a4c3c18fb29c43198c71080b501721bda710c8091546260c2eb8e209fab3bec10c89f89fa728647e8c1ed06d21072710c6631c413f2622684b68d5f3f2405a80b90d5e1bea7e7c1dd0c953e760f68f9c9f9b00d401b87249f9715f418880e102ca033a7e4c0b501721be27e3c5eb1f8b198c2d64fc3808200f42e04fc1901627c27dfc5171cc53ef64058a8a9f7709e47dcc27505ae0bfa7dbc06d121d3ed630e861502ca05843178afe9e370c441d38f1a9eb708647ad832c9f6721fc57889210d3215f45828faf889a18bc2cb4f9f8bc639927cec5e319893e5645781dc9f272f5429f84be9a8335040a04f8b90163872790c5eb1be3193c79d4af98bbe2be2004c00910b601aa581c72f0fda16f2362c64108930eb441041379a663aac636406b9f0606ac52e8a51145a296403584490cee1a243438683149a04dc524882f0d06293434386890cee27744d0895d16061e843d68af1110a24444648df10d8a284c7468a4b0c763e72362c359009a37cc13b872d097a12fc28b86c510420eac38c879a960727744d08a5516063c845094b0386b201345818f2b85b60b9413b4b03910a222446488bb1be23a5a09bca5914a220bc3cf89dd134225745168b0314aa1e843d68a571e56292c31d882107560eb474a8359026d3cae2ec85cd0b9e124424a8125024e24fc7cd825d060e0f8c15482fa889320c4035ca5913ba26844ae8a51145a0f5c1ea806b0cee1a1c341882b120622144448a4d1162232445d8f2b14260d642248a49009a37c46f98e9704ee3dfc7c586fd058a08827c5c04d0e5e11e423e85d51c66042c18c813f01861fca6f8c2c105fd112651689dd134225745818a551efe37c4525863b1f2a11226f8c5d90b9a11e439786fd1f152c0e4ef87550932304c65085d5024a24fa035c3d507ae27744d0895d14a228b40358d331c963aac3158a4f160637c47134b0392ba27744d08d331c9618ac5278eab105a0f5c7c88f9e80d728b44168a4907aa0f5c52c89dd13422574528806b06b2284c6998e4b0c4a18fc31d8e27149617cc79d8f9280d729241ea83d707a627744d08a511606284c1b4806b0f5622144448873119222740288faf1f6309dc13a82bd05fd3ebe50982410e5a0d3408f8f55149901ae5098a4907aa0f5c4ee89a112ba29547d78885111221cc46488bb00a23a5c17f806700d63ea27d7c7550f3e277c4af85310e8209841318ddb1d212c0e4ee89a112ba34cc725863f0c76292c58187ab1cc61e5c7c5cd0d14a52c0e4ae89dd134234cc725863f0f3e0f5452a87551f522f5c2a08f8b17ca1d0452682410b8604cc13a82bd16053ea61ea83d710e2398c7c7c93d0f261eba7c5c79f17ae15045f28741149a09042e1813304ed3c8608f8f2109421752790c3691d3a0f947904f838356002442a8a5a9eff1c2412287309d9310f42928470835700240ed8a451d9206ac42d8ade9eeb1c2c3cd41ab99da2b0c1aa8ee50c563dd40d54f77865a2e8c2cf4f718afa165a7b2c70b10d13b260ed8ec915c13cd623d8f3491332264431847b1ea9305e7b08c169ec711ac7afc5d90b513d764058ab69ea717742d64f4d91da1152100c2011e993bae44088c707520c447754f518a423d9a7a7ce4d0e7d3cfe1a98c5c9dd72ca47bb8eea9e6b16142de4f33980216ba797c81515453cb6015802d065d3c7640a8a009dd70e74107829c9dbb20545674edb99da36f431f8ed58f2e31b2763c74d1001393623c8e178af616f26e2c12106912f6e1b88800911b0d4c6398f3283b7002442d81da8a13153c28441db83b622345ed8a951dca2afa5edc88d03b63e3c44681db14822f6c1a98abf1ea620c42c78f3e97b72afc5ed8ee515292f6e55f8a4117b63c4c55949bb90ca240a446c1db111a26e44ba89f514720d547b8860b13762a3478e83d707aa3c424ddc58f06aa182c7a8488d83b622341aa89bb1dca28ca4ddc88d06aa076c7c583551e9e0d5c41883d507ae3d7a446c1db13763e2c4ce895913b2182c6e28831178a1a246de888c9377076c77289bb1c2e3c4c7b28a8a9c2f3dfc7728f2e9377076c4dd867d17b63cd47b14bdb8b1e3cbc5ed49bb8b1e20c47978f8291170834768439b8c5a0e6a395cad70dfe2b220edc1db1d922b02325c04d16f6050406d81148737058430b42e18c2e144c30e41db80120e6c44582e10b1e3b244e68a091312290c3958a2906d2192c7468aa71e5a076a325ca29148620c41e98fa9145220c41e9858f0c16076c74e8aa683b70d5450489cd10620f541eb882d1c1a385c32581db115222647ae88848e573b245218355131228244e6888b05c2163c7068c731c9a2ad4763872b13762a9a763c82d106201347498eea9c9b290c1aa8c731c1a20c41ea83d7105a290c1aa89891412273440a8ad91c9a2b2c76d8ed493772ad41aa8c731c1a262450489cd10620f541eb8ec715a62ffc766890315962c142868e93150a176423589ba9d8f0d546398e0d131228244e6882d0f3e20c41eb83111f5e) (ReplayFast.packedGroup 6 0x7b41b4815c8da30c441aa88530d5e0e8c194820d0e4a00dc5b585750de21bec33b841119c90e961aa83d306220e947098c5d1c06214c36887999fa22882368c8530d5e0c441aa8c5d07a6209c73b857d10a6209c3128329041a344c39243a586aa0f541eb83d306221b0c1d383a510ce1e644e689891596380c073832d041e388431286d09d67398c481851d1d96166a710c0e7161e31942cc8ecb20391b461e98e0301ce0c44196820f041a217c7688ad30da220b433b86f10dea15dc0ea898b96f62a12368c9891412273418887ab1cc6240c76586d11eed1e661ea83a50f32219e1aa83110e2208645a8832d1fba03840be88670fe622e446587030dfa40823ccc8530d5e0e341d283a70f32262c4bc89bd13f23af44058aad104e15f434886251cc613a430d498b86aa214c4138625071a0f4c188898b1cee15f430d87f30d1a1a441888b5110a60e941d383d507ae0f4c6b087610e963884274870519a5358642988271ac235ac186841f0dda1faa73bc65310a625cc50e8d6b03da3946186841e9317039c7bb479990a60e341e988270c4a194c3cc89118afa185a3ccc9731315144e1e980090a26261c5038add152a214c33185ad19022dac1e585750df610340f683490c970344081451380120d5428986770c962a5c4f5896b10a624447098a8f0f3220945b585750de1244654b83a3074e0e943cc8a8f12d226b44f4880b10122a2c54986910f1a398a3ccc85312d627ac4b489ad13d20f5c1e9880910162a4c54588270d2235ac186841f0dda1fac3a58e6f1521192e1aa83110c96384c3cc8acb1412273433b835507aa0f5c18886c3065603647f98ab50d221a3443f8aa7113e22bc74685af145211ac6398fcf15091e661aa8e728c970d541ea83d707a60c441d183a7074a1e64488864b04320cb477d80d91f8a380c06d8311065a03647f98ab50d22240c77789f28c970e8c3cc83550d861c3c5048a0b1596380c095805716962a140268f9310fe024c45788cf03ba0bfc0a183271be5144e1aa83110012144c50489e910a6198c7288e728a270f4c00485130c962a5c4f5896b10a620244c583c916d635ac2ba86fb0de210342088347189e1f9c39c82f70ab21f424c5c853104e35ac186841f0dda3392325c35507a60c440048387131639cc42f864b145207b41b48421059a0f4433280fd0df61bd474e8ff302ae15bc08d86c08c970d547098acb141626244e683d507ae0c44361812b00ae2d2c542804d18e60cac194882d1f2e0364107887f1fe6227c4578ab503ba2f043254e738cc638ae6d385ac93170f4c4c5870f1c0728a46f8c85f1fa1262e09583551c260c44195882d01b21e7c7e2898b14162b2c02b885f169616b42d78a850cca1984221804d09823acc03f4b4b8aee2d2a5e0c5830b7e16f471585411205144e1d187990a2624464c4870f12d11e664e689ad0e1f214c603451387a60e8c2898df1105a0e341d283a706aa0c4438787991206398c44982e10b1616240768fad10c91e661aa87ab0f4e14f430e86190b0618947ad8799095a270c6408d7a8e1f0f4c1d185131be220b41aa83111222405c5e0870f203232047d5470f87aa0f5c438893d105a0e941d383a30f5e3b343874df1952e28644298fd097830e941ea83d7074e0d541888df120320364196820f105a0f541eb8889178221a42c387770fe52f060068585178137c643f889f10e224f441687af1f163b346f884831ea9244641683a306aa0f5c18887a70a8224443878219065a03647c58aa7190e28a2387c70f095a3e2c4e18d7b954e3e745144911874e0d541888f550b7a226c44f85870b0a224c701886a8f33404c7398e771a1e3af2387cfbd202e408a289c82d07160e341d283a707aa0f5c188870f0a261e644818e6310e224f417087ed0b161624432820f040638cc3d784e90a4218623ccc82d071a0f5c3d3853d0c3a18642c585890c4a1e6406c85ad1af51e661d3835506221b0c196820f10ca4072289c5830b7a187430b85410a26398a387c82d074e0f541eb86c3202a3ef4387890310fe244444f88af03ba406c41683a506aa0f5c1888798a04732046f8cab5159637c45424799865a086409e811501921fcc3bb87988e1f3ef480d870ea043093c80fc2ff04e1404e5698acb1a1e2a12387c7a70f560d541eb83110d86404c38787f2a0271b0c80f470f86220cb410c820f074a4084006870f2025407e188832d04320e941d39021019204f40ee901f11554086188832d04320e941d3901d203f24443cc501d913622ac08a81dd027940561d283a706aa0f541eb83110d864054481887f115e077480e80d920323ef280ec32d027a083c7155015905a1e9c2a085c30b7a043c2c290151f7b3ef454b501586aa4054196901b81b240662d690178cc6193c55a5015841e08644349013925e1e62808c1f505720a72807c1f9043d4036073813e9e5f3cbc54d500b9ece1a44731500990ba3912803c3970ef620ba802cced0a420d545a983d707aa398c3488f111e9539861ea83d71c1a3e3478886311cc1400e31a86371cc5400640a8ab2990f07b41b48c869fff0ea4188832b01b23ff62d68ffb8c4a33b27d4c58319da16f4416818d0c6a120c23f8fa89ff307b437a4ff78af628ca7fac4c5087611c27f9c64f0b593fc60c481dc9fdf039c773488f911e))) (q (q (ReplayFast.packedGroup 6 0x380c67683a90a420d545a9831106563cb470686c3143226644ea8a170bae402c7a58fa91435380e2fc85eb143122661d483111e5a38341aa86c318ba22642bb85eb0ec21f844f489ad0f3e4014416405b9c0600241c38837103a2f0442f86af07520f4c715805b1eed38ae70188371f1638aa701c009070e20dc40e8bc110be1abc1e98e031e22016c5134f119c0620dc79383551c0600241c38837103a2f0442f83d31e82270c7ff8f109f1b07b40ae4f1194320da40f6842102ba0b340d083d09d1706941e84e03906e0ea41888f3f1c0523c63488bfe913323c4706896911312f0641b83a9062200245e08f8d1e7e0f4c74583d507ae3bae78885f91dd53c46676863106220ea4796899913aa3c427c6cbc1106e0ea41e980091f1a3e2c7c98f6f1d153e4e42f87989f1b2f041e980091f263e34745c85f1d153e3641b8f279f563bae1aa83a907aa0f5c1888e0d1f1a33b4796832b0c62190c2c885950fe63a847938eeb0efe0e727d5c8371e83002442f86af0aee33b431286fb03da255c02b8f409f272f0441b8f8b87523af61888f3e9d6711bc3934bc1906e0ea40048eb3178239bc7bb85ef152a0d5475e4f77944e28847b7c3551c2539be1d483110d860d4c75e85eb0bae268c7968d7906562b244de89f914fa2a7c8028fa91edd2f061d483d306221b0c42f8bc11fa639bc74585ef0bd6175c706899912aa275450b8a1b200a33b41958b531f523d2a5e0c3110d860d4c7bb8a9513d226b44b48e0d200a22642ef8ced18e62ca44168a891e96083c5e04f778d8617ac2eb88f1126324c45524f438f6a1d02498c35318e633b4594820d1af228144e489850a423b447318f1715a123c61a9871107520f541eb83111c1a33b47968c73165214841068ed11eee0134478882d1f260c441d4832b01b233b429086251e5a38342d88f430886398c02084bc91e301347c88cd30f421e6c49888f1121a15946df4f7793ca26a453f8e6320162ffa7a0c85f0d5e15dc3b084e508d21fac186807f03d63fec37d4eb38012217c41b83a907a63acc71587991cde384a715c8371ff60ea41a98e2b1d7b384c5474e2b862238aa759c00910be20dc1e98e031fa639bc7ff4e8b9fa2289a737c35106aa10740f68a269cb700cc01b85b2988715bc6214e21902a353c3114e0380120d4c41b83a906221b0c5948f2d1af20cac10680d91f323ff444c498b8aae300244cc353152a27a44d68a75200a20b46768f6f1f22400a41bc31100120e9442c883710ce2a5c44c83a31fd617ec79f8a28913320dc42c8867152e0dac1e98e03083a07540738b4f0bee262a433c5ed169d20de188889910ce3fac2fd83a310b220dc7108f3f12ad38862fb85fb07462dac4048e210b1e3cfc7f68a21142e1bfc10c8b269c4321643af87fd0816313a433c8590622219a5d4c4430b512266188889917523faa6b0c2cb0e412ea62fb85e10bf621641e988371ac238844bd895712de2ea44b34e2190b23ddc4134d618ebe358244cc85910cf3fac2f685e11512202c5aa880915161d4c74543a5862200241d28867074622644e68a0913122b741aa83290656083c06c8e21152e31740708a290bf2178c0f6836913862a1455381530af6042c76f85c10d2a11ec4dd4e219c1a0d542f78a2918e63eaa44cc3a3062222644c38a0716d6199c2ba8e21152a396c564880b10122acc56b857d0a75396e54a8853101620245598ad70afa3cfc51385f90bc6376c6ea86c10ab22cf43f0874b15a1388618885d70bde396c4058aa5144e2acc2c18353167a2b444b98e13159125ce2368d029133214c1d183d706220d547068e1316a20ca4195820f1c423e3407380e112e626f44bd89f913f628841e48b6b0bf2178c0f68d6b0a1a15d453e8a9f0dee31b433b889892e738841aa831107463e341948853041a3b441d188090e421c944b98761088600dc5b5850d1d4239bc020803b097a26a2750c0b101563d02737c311065603845a88e431e721fcc3858707159d38861d1835506220ca41078b511c26388454789bd13f2175c2f7880b153e28845568ebd178220b2710c3a306aa0c44194820d16a2214c1eb8ed1101620243928973006e3a844f489ad15222a2c54987a11cde1a444164cd18cc6199c329882312d62daa4b9c099012e1f44668486787aa0f5c1e983110d8625cc4e68a0913122b7470183551c1a31cc7d58a9701ce219c1968acb041e3884759820d131228244e68ed115a62ffc3d586950a7e2a9c39a85df04d63e2c5424fab931228244e683d507ae17ac2eb8a85154e01347c5848308fe222404988bb119e3e5e17f8e969f1712fc25e8bd51f7d25ce7c583d319021bac32988230c4a214c20f830d1ad625cc7e8857d18c2255a7bbc6eb1eed3e2e42983d31902198c3758653104625ac7bbc41f1eb70c346b54ebd951e2ab42eb85138d1a2a7a1d2c3d30622002428983a5130e281c56e88531d7a0e8c5b586670aea1bec0f68f3f144d3af64298fd1144e039c1a98ebd1a2e2b2275eca0710162acc2be880915ae35843a586d1967a2b421d2c3d306220e1c1aa83a5074631743688a0b1452217c02dc1ed06d2108416683d1034a068437d815d0aee016a368c31106aa0e8c62e8e130da2214c357897b14420f2475e81ed1ad63b362ba86fa8da320943684ebd96d600c401989571cef) (ReplayFast.packedGroup 6 0x1e547b350478d1a20c281cc62519da258a6aec5830cf216fa6a3c017002a004c6ae8d47125935761a88017002a004c6ae89972072252c35d893f06aa256c1ab8957208e42446be4d47802e00540098d5d132e40e44a583510d7624fc1ab895706aa256c7e6897b006200d437e908f0be617744b3896f061e120c6a38288a11f004c00b80151aba265c81c894b06a21aec49f835512b60d5c4ab904712ee00cc018815d1e8e396c0ea896f0c4a1b3c3418679211e263a823c5ef208d40e61a88017002a004c35d893f207242762fa8d5ea1230f9c78f503992720d4c828895a9e3f0f6c4b18977002a004c00b893f212206aa6aec0150026005c1a88f1f130e1aec49f9039131e357449c83532136256a6aec351002a005c00988450d7624fc7e6897b0256426c4938219101e35744c186ff164d426e4228b9d8eda2e7284bc63b195d40e641480150026005c1a88f1f130e1aec49f8fcd12f6425c49383530432255c81c81db1246415481c89771f9a25ec829863b1df2259a84bcf1f130e1db484b509990a21ff284bc3511fa5425642287fca11f204448b50759012250a78fd07512ee423c4ab8f1f06a200540098017006a00cc19a893f06aa256c84890950fe20c842cc863b207a2652848c017002a004c1e983e7131e20c45de882f0cfa009448b811f102a0d2c4c1825b0f4224b278fd08f12ae0d4400b80150026424449f835512b642344ca83bd12c60c4484a8031006a0fe478f8345051142567e6897b002e00540098d7d069224b408f86fd12de424e2bd87f2a1230e8c00b8015002640a48458994a11f0d440198017002a004c01a835712be40a419a8995211b0e8c845c63b104141d63fa858f06a200cc00b8015002600d483a892d11fe24e41ab9086a0eb0d4483a895b0eae3f4a844c57b0b81421e19d895e91ff00c47ce8f8d0bf223fa842c5f91f1906be0d781b11061420e0739068a1030da483fc11f17d52f4608f85e317a141f617a8264a0f70bdc132507984ca0d3a83bc77b072d41d61a88355204923fe4b58967006600c44b786050bfe15ec24181ed11fe1702839c361067541c629a85648a6f1b5429b8562a0df111457f4c6b83aa31aa836c631104141ae5e88916a0d315f43188598a0cf17742d750658a7e1cba831c7630fc13cde10a8f36a0c31a5423f85bca0bf1c04434442d92a225240138caf085a1c6a82ec48318c612dc33b855d0de1416e4328e02a0b304f40ea86f4a0af202c48b5055901a265281cc5fb2071414e1c185fd1007216c40150518eda3f4a827c3a3209b1894410504b8f4e2212824c0bf02cd411e1bf8f8ca08b00dc01885770bbe1392821c96b0026005c00a89170afa41063128c60a02700dc019901291b7039c4a8802718c2166c0c7851d076b0ed443788daa07f1c5c3f9503d90aa307a81dc5db1abd40e61c18f8ca06f090c7b34f8d806600c47c650358bf63e321fbc33b07ee0cf278fc03300620fec1fb81528d0b1a1478f503392ee005c00a80131dca33b44cb90318c4a3532817c86f11b60eca816c0e71c5540ae0098017002a203c4c18807132a00dc01a87250f1625ea814c033006a409e1e3833ca04b1aec4af4db987ae36e2811c017002a004c3128653122e40862be8598a037145c28c8caea033063c0c58ca8a02b095c1f1834c9ffb07fc416883112a22524013882b05ce34cc7fe86cea02719642d8500b92f61e2c4c150058b2a0cb2801c7b51e153ffe3f987130b2d3ff60d78b069fdb07b42104fd3806200d418782929fa317845ca4fcf8e021c0c4314afd8b0215fc57e4fc7900e263a7dfc017002a004c3a9876d125a32d44934f47806600c47a34fbd8f2e1c043818afe8fef1bdc3fb86f29f571ccc0888e329f5303a47c9c45308962bfa7bbc5d70b593d6e07f83389e971dac2724f41890a121c5794f2d879a0f3c03f4f2781ce166a788c57709c512ae21d84aa85bb0864522429b85ba07ec14d4e738fde0ca2288c51108a9254e4fb801b0032254a57ec21315f939be38183130fe5399e1b283469cc301045828e029c570ea41954e038a7e06f45784c078b0a11ec2e04bc181b60c541954bab90b639fa5a5c5ad0b5e06945d54b239bea2c8a44cc71d0a5d20de1a983110aee20dc44c80e71a2e217c3578acb12f62d2a44cc57710be1abc44c8a9712d62d2e418882f0cee1e7c3788f5b0fcd24c62338f5e9133217c1a983111af231cc4988b4b0432226419689cd01b23f1a5a5c85f180e2b2a498c3110746352410c8e731595226610c857716a20cb406c8fc5141220c44178bc50cee1bc480b868d0d262a9c72a8e66906f15dc42f86af0ec22d2c2728443006e11a441b8a9701ce167c41886250cee1bc241bc85f16d6209c7ad87ea80b720dc1d4881d07a600241c38bc110be016c44c89311c0638ac7bb4e0392622b241a989a292630ea43618f6f1c1a25e44de89f9200a39847378e0291330e1c40e885f07a622644988a271c5717e42f185ef03da0da44e18421059a0f440d281a102a6042c7154eeb803600740224e2b952a2a942bd8a8310be16fc2e0867708f2120c6ea8ad10fbe1f6439f493187520c4479f8a950bae24c24ddc47b08fe26ea44cc3d507ae22647758e0386aa33b45a9831107520cac7968e0d0d86380c71585e30bde2a244f489ad14ea3d2c8028fa89c57)) (q (ReplayFast.packedGroup 6 0x1aec49f89a312460f6c1a3824104ca01d417b82eb12ee217c2bb87e6806700c403b8d47002e005400980a7006e248c1ed8033068e24fc1208075210a25da053c03100ee351c7e6897b002e0054009803712460f6c5f58347048200cc49f821900ea09c44bb82fd208a217c094803583ca1082019c033006a0edc19a40759f9a25ec4a8802704321e543cb8dbd04e2220446782ff05b60b64417403780623f344bd8d4713464092018c0771a8e3f344bd8031002e00540098995205224fc403898f006e42642168939101a258c1888fd3124e002410c83a5106e0cb42f580e712d500de403898f205201dc6a3842d006e25dc053807507b6258c3b7800880eb01d40f78807002e004c00a8939205224fc1a48347025220344b18281132e17646af42818622002462e828119c1029e403898f002a004c00b9029127e0f941a4810b024e25bc8288eed12d500de42b8d47085a3f344bd80150026005c814893f006e0f940f28347083a10841d183bd0502258c7098926806f005c009801512723f344bd9029127e01dc6a380370bd6177c4b5896f025215ec0738beb0b36258c188903f065900de42b80170026005449c9029127e01dc6a38033006e029c1a4810b1f8a25ac073902320b1029e42b80150026005c814893f07c6029c2b586f10cc6194c82140378cee2ee401b803100260d241a381290b961a8c26e80a70dc612c61758420885b01dc403908512ee005400980172052263c78f83490216047c4b7903b1dda245c809899680ef3f344bd80330062005c00a801312ce3e14258896b08a22bf44b78caf00ee25dc2ff89490c76255c4ca815902163bb47e34077896225ac00b801500263e1457e896f006600c460388ff03da25fc0a9810b00ee2654403898f2076415a03bc0150026005c7e6897b12ce351c35d893f0af601dc216896306222ca438a87f2885b0f6c6f84077903a3f344bd84510af6166c00a8013002e24fc0708caf031a01dc03a83d107b635f43cb8927043210b2603c4b112d63f344bd896708a2005c00a801315fa25bc2bd859b006600d449c80e7210d2bf64b384b112d6005c00a8013006600d46038f47127240ac4c78949210e25dc2da8fcd12f6114400b80150026039c6c7859b021615f483549499f9a25ec22889511292005c00a8027002636d44ca9029127e039c2cf859b0a4218f43f68afd164d36d67e6897b0066005c00a8013006a18ec8468d29066a039c49f4c079f9a259c258896b002e00540098f85180e0d24085811f127218243618db5131e201c407900b132936d62da8033006a421c6c7cfcd12f611446a38951004e039c2cf859b027a14843f68581035e0624593901d04362c12603cfcd12f6259c4b58451002e005400983d307ce263c4188c07132a40a449f90570afa19f42cd897701ce178c4ab4c079f9a005c00a80132016205448b857d12b718c42cb44b19a8e12c400b801500261aec49f8c071abe175c4bb895b07a60f6c1f38963131e20c433e8917202640cc4ca495b9abe175c00b8013002a42c435d807506920d1c09381ef12b636d44ca880d12c63e0c42a8d8e9b6b35341d190311041353620e87dd0831256e1a380150026005c49f8fcd12f601dc03a8813100e256c4b14c078d763efc6da8c07021642441a44c079f7e36d44bb8017002a004c4b786bb127e259c603898f1aba245c8098d4d132936d62f78f8c9a9b204c81c8d4c980f301c095858f1a8e3f344bd89511292005c00a8027002640ec48b9013132a1e5c7fe8e5b0bde25dc3418dbd0b7e04dc755886f0fe2161c4318897042636d27fec013002a005c80989951f9a25ec312864f12ee1e543418ffca0a3004c00a80172076245c828881912453efe00b8015002625bc2588939215e3efc0858129068a07048478813131e40ec40c8916a11f005400980170d7624fc6a38fcd12f601dc03a896320a2263c403895b932a0f444d184190502256a828c017002a004c81d8917202635347fd8994a077160c8544fbf802e005400986bb127e163c6a38fcd12f625440138beb0692258c1e983e718e6263c8238917177a404c4ca87970752423c4104f858962259c00b801500261aec49f8fbf1f0a265c81d909d20a242bc8598beb0692258c1f381aaa1670054009812901421d4c13250af80260d1c1a583e502513e1600a8013002e1aec7c2893e9f7f259c00b8013002a1aec49f885d10ce25ac7c2cfcd12f611447df49878432345c3f78b26896312c45a189869307070421044b189623f4c4ad44b1806600d484389671a8e42bc7e6897b04320c741338967002e005400990b313061e2c4ca8855096225fc7c28349068e0904131827105fa374421081c1014d3e1618e83db07c60f941f38963014e263c3df90a71f0912c67e6897b096209041a383d307ce263c85ac7a1105d42ce0098017002a3f344bd896708a2265c13390b3125a42d41a3824109632fc42588274a16b1fd41ed83e307ca0f9c4b180a700d61ee442f90a6a167259c00b87b50a661d04120827104ea0bf40268d7312ae42c62ee8f46a15f3f344bd8219002e0054009871b16b61bfc4bf89430f6a14cc3a08479048212dc13890ad8aba0bf43f250ab888e1c0438d4c1d82163072854c68d0b7d429e2b787e0a14b2f542b250a388fa12f2850c8071329427e4098922a11f) (ReplayFast.packedGroup 6 0x257c06c85aa9a472ea44ff89fb10f233c45a489e7137620c441682e70f3e06e44c980a9012e02544a7809920c216f4444847908f6339c3a48f9b04b639bc4ed886906aa086405e83150659339e5d4887919e226ec41883d3194b042c5c14bcb8216114469189df10620f4c5c145199692279c5d489ff1376042c65285b50132339c4fd887919e214644f5882d0f3e1cfc5e584a28a33042c4c980b5016602a44a7857b08a216f42cb859b08f211ec06c818d1ec205544eb812f098214643a2824104b6276c10b827499cf2d245d489ff19ce33c4416879f19e216d404c8d390e3e1194251873e9a733d3c4f54ce7817202dc81189bb10461a0c2dd89f70c9e27ac7528ce69a4702d4059857b0b3603640738d22994b02d40598ca4937734e44f589bb175215ec2df8cf10c4a21e469ecea50b2d34e64dd80b9016e34e4411864f13ee1a0c8114d3993762ea44ff8cf11b46170a4ddcba913fe1d2c5a48ba913fe025c04a809910f233c42e185bf20763b7c3f685871c4627ac69e8ba910f233c441889bb0b51345e1aa8d169377279c4fd89930152253c221871b042226ec69c4b4997522d243aa89fe96932ea45a4887919e202e405b9023962220b2678c0b9016a19dc34186f313ed2d265d489ff017202cc3a78b4909c613944f584790886339e2bd80b9016a16f433b868313ee1bcc3128596994b0d440ad8ca513ad2ea605c80b319e22ea467c89e719ce27ac2bd85bd08f21d842714cf9932602e405b80a9129e120c63185c316061fb42c385850f3e1eac4188733037238cc67c87e4975327ec5d490390c4a21844fb90251415339e39485b50ec2339a678c68313ee025404b80990d1a388c05a867701721bcc32789eb0af6194c50586250d2a1a5c4c980a9129e165c2218cf10b3220840c5851f058e2c1457887ad0e6a0b8c4174ba9a07227dc34189fb207227dc81889d720561bf45d4871b204627dc37e87290b6a084c10c89db2086120c4f3876f19cd410e4c980a9129e16f42e187331606161c2c282e50f562ef4434903f8372222281cc85f0d5d40c64fd89f720562ea437e89930152025c04a894f01321c6c16290311c46202c5058c9d1a661e5478b8bbd0f5a01b4582890f15e206e40d78d752067158c36950318dfa264c054894f0b06411c81d8d0b0fe616f41738111021e07dc7a0502b812e025404c89eb0af616f467884430b2e18ec3138a0b2053202c71150258d06264c054894f1a66327478b8bbd0f2e1e543d68685160d408e4ef901d81fe16b2809c71b0fde0cb2255c4e309561392805cbf109061dbc4f34b9b87b60d7c03c8ffd032a066c1d08419102e0ba45cd83369ffb0d7c19c4fe3869641f41a44fd38042041271cc2e70d063bb42bd81b91c7216f27d5cb030b7a170c3d587ed0b0a161c7d544598b1211620c9c623103206fc0c981769f9b1efc351855a95f719f4685859708a61144488883103fe1b340da82e715f5309630e8615036a060c6124fc78afa1fca7dfc5770bd61bc27dcc7571f1b09643a04f8590b63e1420e81df00fd3e1642d8f83861a106a468c3a9075e0f644688c6c9e8f3aac36686cf0abe061c5834f2d90aa3c7e18787ea9dff15dc42f86fa9dfb01b4499879a9dd71c54739493993ae006c00e801912713a460d081029647134c616401380262c8a72dc0131e5938c60098fe29be3004c7754b4b80262d2a6f2c0131df936d60098e909b1f004c77f4bfd80262ff204ec0130139274e00989d28137004c04d4045802601124d7c013135d027e009809e808f004c0234d6d80263792024c0130091269e00989a69ad7004c6b64d69802635aa6afc0131ad12dae0098b6a898f004c263407f802601fa6a3c68d105931ae2928506832f065c0bb4c07856a0b4257fc2c905592bf60098047008a0d7c1a5498f878e10040cd833892ff066c20f497b833e07ba1bdc339067a0dec11c49778fde0304416882f0e5e1cc421381fd05c6416a3a1c7b50e8525be2bb875509bd25ae1238ef70e61259e2df8c6b0279085e10b821115fd258e1b383db1af9257e10983130659255e1f3895186ce0d3249fc5f71c61249e3e2826490cf039c4c340318bee200a013c1270691005e42e8866802700c4009836912ad004e018801306be257a00ac04d1dae41c425e4013804e3f344bd8031002e0054009836b06ce252c4938e0d124620343cb899491b7071c09440778eae2fa2013cd47002e0054009803106d6252c7e6897b06ce249c10c88db12a2009c49f832d01c601dc3f6871b0a3e10ac4a4cb0510fa232c4768455009a3ee46f9407780ee1fcc0098015002e26547e6897b0dfe41d203bcd47002e0054009803106ce01dc493493f9a8e005c00a801300620d9c4938311124601dc49f48db9f9a25ec0188d47002e005400980e706ce249c10c832d06621fc41888599058e207c46d493f8026005400b905491ff120c41bc5830cf216f235dc4a50ba910b6085834e874b120c19ac4511a350b6e02690a2850318dc41040a78d2620c203bcfcd12f6005c00a801313461e2c4918817128501d6093834e806f0c4484f40338762038c19840319a8e3f344bd8017002a004c0188033131e00dc49388130d76258c4d1893e806f00dc03b403380ee00cc01bc76f1fa500ce00b80150026249c01880771a8e3f344bd80330eaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2546418f9b0d5e20a425a81ab1985218604c8097012a320c7cd86af105212d40d589e320ae218404c8097012a320c7cd84b513b608645ad851f0dfa033c4eb86af13ee264c054894f1b7a1e5c73787f318da01b418a8863121e109c855872f0f5639542b181d70d121b4a430c099012e02546418f9b096a276c10c905b140e2d6c28f80cf13ae0d5c37e896b0d5e20a40d587f108560ca419683a3058e038c06d8d3910c231d225ac099012e02546418f9b0d5e27dc4c980a9129e12d46dc8c4d192a325c5058edb18d2221264bc367016e02d464b883107a621542104c978d5e27dc04b8095013219f48144c9593fe305e05b80b3182d313635789f7016e02cc3438bff13fe305e3ab8c4c896b1abc4fb89e3182e282c25a868717fe27fc3ab8d20896b416c5038099012e02546418f9b0d5e27dc06789d706ae305c50587971b7a099c4c980a9129e1e540368881160a243c45e836707b6208c6be83a313fe3bac6348af103ae1a2436988310ac63de425a84b30e361ccc109824a98d31eb441782e32089305e1de8860904702dc05a836718d1033e067882313de27ac35789f7016a02cc1b48cc7023e054c2f380d913ce11441a4859f07a618ec4178a0b10aa349a411c9eb0132025c04a8c831f361abc4fb86830af63b7c5de882d176e305c0dc82e70622208a60bc57b0d5e27dc341899301522ef441687f30dfa1bfc71c40cf8132025c04a8c831f36416c50386af13ee1c4405b80b300e2423c2ee85f313de279c3418f3519c2305c1a8835513b6033c64a81f10e0608f464b828913fe090464c40cf8b0e3d847988c63019e27fc0858b90992b416c5038099012e02546418f9b182e0d541a886af13ee423c2ee89ef0d0617cc4f38f350256264c4a7886310ca21cc0278f7b2016282c5de8993016e02d405483d31206325420c500b8d5e27dc054894f0f2e04da60bc6af13ee026404b809519063e6c84785dd13de1a0c2f989e71e6a33842c7812b06d2305a670c6af13ee1a0c4c980a9129e1fc418a8313177a20b45db85bf10d20b9c81f4c178d5e27dc3418099012e02546418f9b10521c4405b80b5182e402c4ed81ab0432278c19483db19c1305e04c8097012a3e6c4c98071129e083411e8329065a07c40c58c16a01702dc0598c9705260a244ff82412015423e82d8a07016a02cc28c8cc513dd320e8428a0b0d5e27dc04b80950132423c3158e23102a4214641508fa10a282c410878b0746280c1af86af13ee02dc05a8097012a026420c83d31062421e33e88151c4542161e3886190c231fa83ace4517a6040a835c0210205416e82d885b06d602dc05a8e3d0841416e05c80b70f3e216c3f35059902a1af282bc80d14154156290851b0da941461b18336a08b1bf43985043841a0cda642c20504711abe42f86ae96932064711497793fe02e405b878b0fca1d2c4fd48798b061a346314823932602a449246d7803e05da357c823017202dc05a86f70cee1abc34f8ce5141d1abe36b89eb0d5e175c4f78095012e02647118583190a282c05c80b510461bdc2f5897713cd208e36b89eb0c9e208a36bc8790dae02e405a8097012a02642bd857d13de01cc71185e30d361bca43cc8790c4a2d2281cc8311a6306e42df4b49990a282c36b8d310bf617e44f385e313de163c05c885f1baa25de33b897690f32d245078c851416217c05c80b7016a20841d187e710f2107a71ec3d3105d34c65a48a0f0dae02cc357885d140e14647ce89ee991b19144104c6f8c8611342cb4b49909602e405b8c6f017202dc3f386d70d5e17e44f38b4909061e7c674872e98cf1d343fe46d790be1b5c5078c670cee02e405a8c8c9a033ffc22b4c678dae283c42f8e3d0af602e405a85bf0216319c646cd310ded319e36b8a0f13ae38f46428a0b18ce31945fb89de8daf217c05c80b7016a1b5c680497798c6316c4ff46d78b1e217c3578e3d0b6a3234302857b0dad21e61e98d188daf18944c980b9016e02a44a785990b2e21e44ff87eb0fce1b5c3cf89770fe521e6394862510f2165c3a78ea4a063044434b85bea0570d9c6be4f198a863c62812c8111c45408e116833c9c7b408c71e8a0ea047212c5a44e3d80e602e405b80b510be340637b8e3d0fcd321642b8c8495d71d445754c85817202d481186f70d5e025404c8d01140e17844038c849a03201c8118827074602e405a86f70d5e025404c903110161b042f185d713ae27ac6809025205540c64fd880b0d5e408c41383a3017202d437b809501321b042f185d70bbe275c4f589e708a23024815c3c713bd40960738c0917460cc2811c65310453ede19d80d11abd30261ab8c5d01ce30227d9c1d70d9d3eb605d89149e9f0d3c14183489a73253c054887d132634e412288689b870ec46e183309a73264c054894f10fa31b443488bf06260a7c1014d238c2a1de44164cf19f6e158a673c90b0ac5319e04b8095013218ec31889f70d3e388a5e5c67718c52ea605b80b518cd2d264f786a51f6526ee3188c608b5711e42994519975227fc28c874b0b5516e61898fac8b5726ec69185b90b0a161c3f887ed175227fc28c89fb10f233c45a489e7179627ac418882d05ce06e404b80950132339c7cd8d390a7212dc22187570b56276c06c8d169a73264c054894f15e22224432889d04263d5438d83570886) (ReplayFast.packedGroup 6 0x14f462c4c9f80d61dac2bb85f710061bc41c1838100ae3d2c271843b178531763c58a5698b729a410c8a2e97bb03540bb4ba980d600646f84b499b5e2a343188aaa9663095c1a34aff80d6006c00e80191329283e27084e30a5211d2505c1cd1635281e02a82929407015414849ff85ee02524fdc1270b9d0256035809493ef01ac35a8dfb003600640238045069d016e18e805a93df0d5c62e41db863a076a4f5c57d1f6923461d888d080b7099c02d4217805a085a4f3c0411e81278e1888e2a93bf00b472141db9052076a4edc03f1c65269e188902c92ef02b4679494f92fa334a48ac705193d236e3e08fb890730104701483386ce4052411c5d71f891446214851084030aec100426f85e209ba357c20715fd133e270854909c9033e035801b0032007449640b9899e02ca05bc0d511b502ce0358019003a006c4d340999482096c568409780d62f7204ac01b1b6901ce54b8ae11dda2a9a037c2370e4901ae06789fb00d62eac503406b80de279c06789fb00d6276c3b4807312ee27aa039c06b13b6033c4fd806f13ce1da403980b7141501ce35789f70c76026404b809500e63e6c67689e31972208a035c0b300d6282c35789f712ee27ac31d8099012e02540398f9b06aa033c4fd87210e3e08342218b2913c6165c2be8b4880d720344f18267100e01cc3fa86af00d502de05c80b719ed01ce06789fb00de279c0398b310eca0ddc5058ccb107227ba039c0b300e514661af80b587ce0d1a059c0cf13f601bc3b089e680e7281c03789e7019e27ec357883313de02d4507851900e611ac22f89eb0166180c2bd891506ea08b44a740b5906627bc4038839141502ce50389eb13de1abc4fb80b501661464301837501e2349c0a94833819e27ec390822d00de279c38f845f122a2ddc03789e7019e27ec1af812513662fdc7f183d3141e12642b085d50f3e19dc419499381b20ce24bbc0cf13f601bc684483980de279c06789fb0e3e20e423589ea929f033c4fd87231fc20cea41cc0cf13f61abc4fb84b58c763a9465740a9803e08b46af407186ca0ce2037c83913be033c4fd806f196611945d48a0b0d5e27dc4bb8993017202dc054809700e2253c42487e70fd612d462d879f19d21edc38e876313c60ac44ff8a0313b61e443c986c50e5e38e47bf8c6d08fa0904431820b1f5932ce35789f71752282c4bb806f0886025c04a809913d618ec2cb857d20492ea640389779072277c8428a0f0d5e27dc4c980a9012e02544a7809914162ea450187910f2625dc417882d0d0e19f4711881913c632b63628e6292ef1e7c3d089769753283c06789fb1a8a27fc35789f7132602a404b8095129e02645d4882d0f5a2054711862b10421b3c16381af1e8d2ea635789f7012e025404c908693af19f431586cc907320e450588071416033c4fd80b9016e025c04c88550fce1fac3a588090fa120e635789f7019e27ec4c980b9016e02d4054894f1072212465d87e70fd6316c3cf8ce90f6e1d8c4ff8a0313b61e4c3c88f7f0e5e36f423e848318da218c4f783e71d3e107c5d489d6982f036c19648398d5e283c18e883903b6278c656831d141e1abc0ed89e3019e27ec05c80b70fca1d2c4ff8c170f42336a60bc6af13ee025c04a8099182d32b635789f7012e025404c879f182f342c5a448398d5e27dc50780cf13f602e405b8097012a02643b187e50f3e342c7118c171a6901be0378073819e32ca037c0cf13f601bc3af8a0680df033c4fd874b019e27ec3b1806f13de27fc2418097012a02640398cd9141e20e47cd8725041a32b45948cea907301bc4f789ff0d5e27dc06789fb0ec633645078097012a0264392822d04ca20447118679090602e405b8b030b861e7c08587e710720d3a66cc6af13ee033c4fd868319f101ce4ed89ef019e27ec04b835106aa277c392822d04ca1abc4fb834706960f9c0858a0f0d06170a037c0cf13f61d7c3b1874b140e276c037835106aa0d644ef89d7023e1b2439282051fc501be06789fb0e9627fc3b189db012e01bc4ef8725045a099403986c9823e0d8c1a54073819e27ec392820d13ae013435789f706be0d2c1a3810b07a60f9c5078275105e20c40a0872d0d9212fa037c0cf13f61d7c3a58763063a01bc4ed84ad019e27ec03880990e4a08dc0118205094a01cc08f834f0baa0f4c33b883d1a4101ce4f586af095a275c30480e7009a3362037c5b500e6033c4fd807100de1c942d485b1046e177472ac01f020538e63cf8ce90e61352e6af8fb7003e3f8a69cc75f1689349e0858eec9a4320c45074ce18d0e2ffa66bc0ff06f20cea663c373066d20061c28800998721147224c97840e08e264ac59f1907036419f4c7584a60d1a626c01f02112ea61d18bc0896b0edc5d440cf819e283c4038a0b019e12d45074949803e08146af4861804611d225ac78b19ad06ae1f38c40819f026404b809519063e6c82d8a070152253c06789d706ae12d44ed821903561fb43f8871b06520cb466082c70a3e10ac0718948835721844ff8099012e02546418f9b096a276c10c86af13ee264c054894f0356282c6de87970f2a39bc43e8c4d062a21a48558d4a989b253c054905b140e026404b809519063e6c35789f7019e275c1ab81ab14161e5c6de84b513b61e5443e8e6f0432264c19687f301b6417a0d5c099012e)) (q (ReplayFast.packedGroup 6 0x102437951998e0a1cc28cbca930e0a2a428c1d1810ebe460a8caca932327324c5485191a152463e1af8336a31b298c2bd8a60a317008c00f862302ee01ec237918589a613142e65183903220448c0871d00461d843b1846f0a52028c00f807b02ee01f44e180a510160f4c40a8623056219dc356869d0ab2082c2ff9173068a460c19b9184a3132b8456c918799262b4a8c2c8311acb00246b25183a2920fec0ad80a8a2ab455454751819032028c629801f004611d403d817707a620448bfc8151016188c8bec67722f720c48b451759aa245d28bccac7153e2b1453e9177890624528bac71b0f16295c10c8a3ea2e7100c1ff87e6a2e30dd47ad516f95ae2b243c58adca2db3544417871b22d53d5e7ab8ad6a2d72b1c3d08ac4a2b72b8454c915b158545a66ef8ae0a2cf0cdc19e8363020945965708aa70d062b028abd157153d458e55d86831541458639a8a8109062a8a8afc10b069535466a88ac70e0a2b128aecaa91586425c54c515b8c76165a8accaa50d062afa8abc6831571455631d8ab8a2a70cdc19e83790209454637f871aa29f14a4237514d8c9e452e42f8fbea29301ec03e83d09a13217c684514783ae1b3c0dd81408f4b091c3d2873091bb2b343c58adb0a1a28344c689d111ba205455b5145848a407a46ec63b0afa3a14743906d0b2e3ffc06e80e50f2e112c4408c6d10c6237418b83b2a1ef217c0f685e306ea43dc2118b75060e0c348a286f50df22da42ba89c300fe068c0ae51458d4e1a8c4a350f786ea178c0f6885f215215d437c86a70d46251c183842121ee1f9a4a3c01b128d3b3642f8ecca2870c0c8a0c3e3084144fe1878757052144f620d841f06d207ba89dcda70b6144e63dc87bb175144de65785970afa2a6a89ac45b09be148c22050af80fe42a48574255844a0952899c52d21512da62bb8b68a26330042e64be586321fca3e3c7c717c944be11987510e4144b6117833ea25717342e784a1023a2ea2894c0ff20cd449e3a887409c9305847245085a10a2a8a85dc83f21760d3c87490da907b1ad4359883d1076097c0595105809a115212fc263069e44142e5825ea24b00641318e32a2470d143a451219142059a88fc11f223b0da41a6511b8bb234d24dbc5af136e040a889c36d2225446654b91179b3e2a3a88ac30305112d0612d8b40a2270fd4888c11b0699443e24f8048a177049c85d5105a1f20d3c71990bb220a011287cc3f500e943de87b90f8a21b047c515510b8e921efc3e0801aa213049c1f2834ea1e312841f283e321e1441e0ea86d2a20b127c3a4510386ce2e42880c25b06ce1d5c87e50ff96d6209a87eca0b205543ee0cd81eea1f307442ac82f9128f006400e8946a1ef15640e882f9003543d618482b0a1e70f9404b835f07c62ea41a550f18036437a876c34521da1d223e4c7cb0f922ea2877c20d218543b63df87c1175143ae459887ca1d31ad4093873d0ba9439e3c58ac4a1cb1ef4424883ea1c722f474b50e186c235f286fc49f0942006402450dd803a006400d8024a1b7098c6f285d4a1b31f0c4ff50d789ee156c2948440a1ab0f140f750d383460412838c4bd20e21302868c3611661433e03f846d0b5143366af810500f208e2865c78b15014326514878b1449431e1ac804d027d43163c58a42a1870d64026827481731d0413180b8a183152425150bf8bde3d2c2d650bd845a0cea85dc7cd0f9e2ea285cc33b0672267c44c90a8a16f270c0ad504b846a1c9280dc7a920953f2680d8fc8a1670da45f550b18eae3cb2857c0fb067130e62fc86c9023e3a746ed8c39012d186e318861aa1530f141e1807e9d0b15f474250a381fa01fa84fc85b1ab1427612d81aaa1330fcc848c263068d423e11283369cf71d0473d8744a10f08b439250858f162a7a82fc637160d416e3eb872085530aa400d50578fb61bd2824c3bb077201fa81fc74f017140b62748b06a0531e2c5514f8587b60d1a035c06b1f09004e03580129cb701ac72d4e3180d638c26f8c06b1be12d2e0358b4a9bcb01ac6f24d8f80d6363a5fec06b17f9006e035801a803301ac00c401d80d600726b5c06b1ad535a60358d68982701ac6094b6b80d62daa263c06b098d2c960358b24963b01ac58e405780d6015a02cc06b00b12c6e0358b1a80ff01ac03f5025858e40ba80ac21b058e0ca2805c7550f7e125c3a34fe180d6196c32b807e9f9b0d8c7d04f5d900e3d727e2c2cf04793ee61b68e9c9ed301ac00e8f689f6b15542ac8ca29f5b27fc1a74fa180d6004c7ad4f6b8d0615ec31d8c9d1b7a1b3c63081ff106206bc17389769ec301ac00e8f6a941701ac1a5874514161d027a5c06b0cc2199403f4f41803e2cbc1b280d1133d3b6e035801b003200744914e439126226a6c8c3811b2138e62a7843f0a0d2d063ae8b409c6704941a74e2b844e37b2701c4a31bf700840944afb8c4e15f457d4bdd838e2f726dac4a10ade3f326d7c74b0e81351622884b69a6b12542e64d278f42295a501c76f1405348642f8d929a1307b437c4cf9917e31b20dbc61b0c2a06dc8244cf7861a108a679c06b11d235a2675c06b0fc61f8418685751ad22dac41341238246026a674c5471f41336e0048a4699b31b8c3f34cd384ae310212ac255051d32ee13187409967155404b45c58d2e20c40dc85c498b320c4416861505ce) (ReplayFast.packedGroup 6 0x1a742ad51ed8ebe1dac23851eb947e2a0476b8a24a3cb1d8c3b78470a3c72a8c3418abc9dc33b8454f41c9903220540e44b238b422c8a496ca6f19da29620e4c1c90c3e24b28edc65500fd475654b857b154d473e8bd8674980f476c2ea492da3aa07244058811125a119421d871d0a5a110c3b1874b0ebe0f4c8f1865500fe008c83e80210c4a473c8f286eb0dd2301c5e885d506820c3421183a323d320845388a9715ba296c514831113dd479601185cd180f135441083a3061a0f8c60351cf87a647945e885d50682473a8f2d1e5020a0d8c19b91e7997213528f2c33d19722b6456990b515c1478e33a91d722f7068c8bd51d5902207248ea892d0e3a1d8c3a583d30c9e475c2968012a3af00245368a6b216a29ca8eac92d03921d8461651af801229848c685968807100420186f8a2f7069419e4e2186c60cea496c8150392187c4964d5785f2355a496c92d1c42072432785a70a5a0f4c8d7916da1523ff2710c811039214b47fa892d0b42173422186590c9e45a41f18fe10b4e18941e98ec908e2008c8bd82b51c421f7c8c0875722da458c10682d1074642d44108ad8a30347148d24e21856a45a41e9830d1a3238842ad83e5016538861e9916922da23a41068e209bef2bfc00e801b003237da496c80b12592146428824c9acb0c3467a4d55995e2a3a496c3d3102245f422181c90a5a314c8c091ad178611dc26983e30b9a204431284d507a624b43cf882f1bbd24b62ad83e50039135654b8caf154d072640a8819039100964cb8025128232fc49641c990160722111cd550bb603442e841c987ce07243b1822308da135438e83d307c6359433b8013106229cc4a3869d0011004e1af8013066d38861fe82d09acb0f9c0e4874b0ec6088c23584d50e3a0f4c22191d723aa359471085ef20ed478656b8a8315a245dc55251d1950e291456a8aa923a228aa83bd077105e349c8ef90b522e62b4a8efca81147e2b3c55191d1144945ce85a8a6b06220ea4803507794e62b6c5708a8714ba2b54554831107521c1424190770e5d088e0e4875f03921c741f391df044647841f187610ec61d2c13284d507c60f4c6b2869d003a453c8b951e1a1e60d7c19b85590a960fe41fe87e6a3bf0f8c1f384d503921c741e991d523be1d2c3b087631aca217c6ea85290ade007423751df83921d2c8eb51dd8a4a10f423751db823e04940228609087617328ebc1c90e3a135411191d507c60f9c1e987610ec6475c6b2856f10be1bdc20281eb080245fc7f1855323b32f7431151d7975230042ea51d5a3220d7c292833b233e188a8e9d0a9067947462418d1aa39f3edc1a551cba3962b7a8e6ce5d12a913560518d4f09a9472e56b90b515a147260048a728393206440581c8a337316c5234e219c4218846a785472335471e2eb91c2a1db03447f146218c42188a693cd2714a918868cf85ac839343b4710822307c6072434e862083930724876801707c6217c4088e2107a6110c7df8ec90c46467c7f985ef00b2471c3b9830f06ce45a4417916d0f3e08343f382890ade02528e3c85f238e1bdc0c9840500321efc8bf51c78faa15bc05951c586be267a876c8110392088c1e9917d21d946de00e80191ad943b671090ed0ed61db43a9885b1d9241f45a786230b4a46da876ce2107a6110c8769169238a471c2d684d30c0e45b47648369041a188c0af882f10620cec8b187a114da2b6460a8a56a38f467c3118d4f087a3b2404f80f9235d471671090ed08861d543ab8ec90c46467c2d6860706d2267c0048a6d14d2291c62d9150a1db0f8c2218e8d21da470c26985a50ee6016418783671aa20f4c8b4916d041a0a241208095068a175419d84790936012439980d714d62b4c52a815f1829470e2e785cd23832ea4092849b009143b686f90ed0ba946fe37f8a6ca3771d548dd51bda1ce2b3a710c0a31c4146ee3a491b98876128a8dbcd550bea1fe41a580d5025142e656c87a115a51f4e26885290af1072640c81c8847708ec16841c990160722310c01d003237dc57f41c987c646b48c08c53044646dc0e489ab09a618840e4919f10220f4c3aa876f20fa45cc2ad87d30de246bc1af90b8a2e72ea43e89173069546de629862310220f4c8be51af90221d548d751b5841a0a228cfc0d3233d46968b48009234a291a8d9c80b236320448b451af8ede35924d5c47308ee00844d551ad89a214a423b5181898a10ec239422384464604710c1d1039238828d5c78b159d46a6153820aa3030f8c00d517f90be1f9a26ac1d10392188a111c819230220448bf84d309aa1314233881507a6088a8d2c1db229729c487aca690f1629b2111c0a50146007c2d6919f234a469c87a86ad0d3a088c6b250f58b5a469c8a54223803e094c1b3834b21ea088c8518128a2971dbc8a58d64a34f4644080822900fd46966518fb50aa6188a8cfc19502ed45fe40c881123020f4c8bf871d08da46448cf91a50d3a20543b18d64a34b20548cf801f07a61d8c6b2856f10be1bdc0c984052347154c3f350f5841643d414451a1801229c26b2cd65001229ac85a8a6ca33f0294051801f102a09841058fb5056201e40bb8623233b153c2a98ca2a2ff028c40c88110046007c1e9847100f614940bb917ea3072aa456a8c99150d30561888c14a303008c8c0918309f21d84237519b8de2))) (q (q (ReplayFast.packedGroup 6 0x48be4158734a45745443c591faa43f15542ac8748a3f747ec521521590be3752081c819020547f61db917082a30cf40a88336a3e72b845698aa715b245dc54251e58c762a4a8ecc71b235347cc565510ba2162a3a756d1a90035040e40581028fff3bb4550410380261d4c0814473a43604a2081d1e5002611cc8ef881103921dac3b691ed1d9201ec29687ff020637763fc881522d200241a38a6b14da088e1208c92820716b408191d90d5a12942e882231d59040e40a9169102a040c0a3824100124882081c1031de6007c0688623069e09940528ddc8fff47b403e876d10b60ddc3ff85a50676321473351e58026005c239c01323be1dac23945478c461bc42a38d4ea3bf1d7c00951d9a3b2173a8ebc5fb1729462e1b58bd89d6f2a44141d1e515a5004e40582830e9620440098b230a5a0a0c38e84430ec21d8c61685a70c4a3f84327918b23a600248e48a6b102a187c75b8a6ca3170adc7509191001247244b089a514be29c45338a6b14c6208464e8bbd0d061eb4342c6851e8d11be65c802586ce106a009c80b10220a0c3a587630ec2004c40a871d03920094237921f231600248eb89a513c229b45178a6714d629cc3d08705105a06f434387a51249462e4088283102a004c01281c90e3a1d843a5876308de11b48c8446f88de19dc34d918b001247248e8ca6d1b3629aa8c5c35f20ef3a746a54fd795c22a64561863b0b3e477c410446f88de01ec8ee918b0c462f742ea834f094a0294132402590220a0c3a587630ec2205438e802508da3f5c8c8800914da297c5338a6b14e6298c24186830f422c0a7ebc4430e3a1d843a5876308da46447eb922b08861d843a587630c161c7423691911fae217c361858f1d4247444909077106217bc0f686770de924868fe88e38f421c1448a8c93105a0104171853f037a21fc49088e30d320f646108a3100b629228e8cea1130229b456c8aa3159e28fc5408a571c1a0d542418ced096e146c90a4147868e051c1a74fd794e62b7c5708a4514ba0ea4188835506563f5c8e84b0d8bde4072012c81105061d2c3b088150392110c8ee846f00f600948ad922d0cee458c3118bdd161a103a916c82d081e1e845698aa11522425c55d440f95b22a8c55e909715250096141876108de14a48ee88110e96004c40a871d0392103c42f8dd50cee1a740129228a45729bc8e5ca412396016c52c4025804a0c1c666917e804b006c00c8024961b1e843828b0ca45329cc56d8ad51e022974913c3111679103e207919f0c461a741af89d3060e45fc4ff8ded23ee0d32207ce210c0a103a912c5cf24471554252521f8d36175c3108d4f0a9e17328efc3a301b20cf206ac0d50089460e0048a668027205440882830392028c6a7921b0ec21d2c3b184a516f2487c0518d4f08da1d2c3b1876124361c740e48443069e09040098ddb23be00248c1922194da324c53551df837e15748e891df192629fc51e8ed71445460e56d8ad50e0a460a90fc0a31a9e486c2528b79088611bc294921b037e2e0c00491af243b29c4533863b14c1456e780915a837f217c0df521b839e486a8acd15915bd486e0e386229e033c0454c41bf8d42188c0df86f6a433299c3418a62a42f0b341e8521596a63d9a909c1b502d148461ce839905be0a72907c7b7107d48365a8895c935f0d9c4d7520b95222a246318a7492ff06844bf52099c5e27d2903ca9d0c762a22902d0eb043948062cd818d0b2d47de0688044a3cb18ec55d51bb84ae0bea8d9caa7152e296c6388a2882eb05d404d5195845e0cda207c33b067a103c20686fa85072054141518183ca3bfa892c00914d2466c5ad8a6a9be30ea41ce4ce58ba203446b644c5a33e0cf220acaa715a6318c54242b386920d1c022825d17510a0e405881103920a0c26282b309a613448fb86a10d3a45a433b885f1dfe339420a830713a72ea41a442b3850613140e4847100fa0aca46ec7c1060e45fa159c69b0d3a1a8446e87730cee3d3c5d4830504ae0d1c1b691b3139e007c1598ccd05f5237646e80191be202541a748dd8f82098c8dd44c590220a0c0e489d309a613143aa876f0c3e110c46e8b0b22d2469480e836306920d1c08b8241008e465462880d92217166c2bd8a9f205340a455348dd8c3e480433b844308ea23748d28d51105a45ac38d820d06be352a5e1c35f2349237654c8ae11586237451549d3888611c4239807b0a1a45a44e987570cee43447a78fb90cee43442e3861f178616b2868cd511d4220c4416916b0e3600b416290b90f1627145368aa3159e2af478b8d331cc52f0e35686b1094a17440928df121a2040a4e9c77308e6274c2d28bc30c0e46941b18e21068e08144cf4bc38d5a1ac42e39125069e35dc02349d38c3e16b45e191a5203a03e44e78d7713a52f0e35686b1224a35b41308d770b96442a141c811050614b45e185a723ee47948b691a498a746948c0822923a50a0e40881c918a6217c141920389a613443784c5398a60a0c269876f2403119c2d691a51706469c07c804498a711d42398c5300f61dbc3118bdd23ff2e0c8d251fd947a29ac02d8a5485073b24238862300f614a45ee834f06920a0c3b98d770e761ce413180470ab605d400c51fb8432296a8fcc3070fcd47de3278bc2a3eb007c11c51f3951e2a7c8aa8caea3e32a4c8458abca3df) (ReplayFast.packedGroup 6 0x2b4a8d6ca6b0f4229b28d4c0f90b61469608b8044a2eb1c1c39750578202415a8b9c871121e45ca574cae9165106ee0dd9174a2fb0ea41888396a2f70d541ac8a129efb091c7be5175836205028b9c4bd097e145c2b24ed38c9e2c321c5c3ab075a0e2c7698e62a2b70eb41d5897d138227f41e983d71056398c7558abb10be456a6dfcaa112fa27044fe8711105e20b464e83d307aa0f5c8b1869510be21c4479890f22b6208431285210f26253c85286451b7e2a440268b0d1445456e1d183ab075a0cdc20e894f046a07ac286807e88ef2b6423b91a0a06f182c81b89dd148e295c52a800908ef1b0c23b50378c1645cc0048ced0d8614848ad903713b211dc51f503787520c4402d8e0d06aa42d44178831178a2d445a98a01138a40da8b9c96113c2297c5358a2f14da48843d09173122a20b461184790a7e11f433b81bd14c6276c18a85d5167a042c08f80c3218e28528adca3d159e016c8b95125950a120c553511d8f861f9a868c7c3107d41e62b487e6a0eb20c48b190b523c5415e7f085b09faf0dd48574f6980323da26aac57b1a0d314e32891da91c7178c68446bb803a2ea435d48c987b64472342c3dd0d0919d632785a889ab16a42d880ff0c0d134e3d68884898b221446482fe8407083c1898245040511de47190b488eb23a403f4403976e253a0e4c56f11d106fe2b7840282ef2044405801302ee14b440a88190e9606fc2d38fe10c9e1d5c62941bf8eaa11da009c80b002605dc29681c908ee1dbc40a8d51102206fc8c28819088611d433a91a523b208348bd447588860724009881502ee18942968475037e11dc8c2876f0046008426991ad0caa342408291c509aa45d46aa8a9e839307240bb852d002613120e4c80b039139466ed89d296170d9c21041c990222054009881923be117c38e81bf02ee07243b184430c4a3944011852d1616195403f91e7061a217c20f82d10dda0ad417988e89ca314b421d85cd0c4a2c2c2f18e51074642a48f44b0b8a5a473c5854e518caa1bac3748e5100fd3eb6376841e9bbb32bc5494d4da3321cd42418a808cb315bc8f740139022004c0bb864f0cb2169c296875f0eda47b40118815103246944d5c365133d248637e8c208c43065c55c40139022004a081c7050e65004e0bb85a1037e14b400981031fea173230fc049008a174a009c1770c9e19642218103102a20648b4801308ba47cc8bc87950f16478c868410388ca040a262c75f0ed611da0dfc61f02ef072408181bf1016131421e80231032188c3af876b0eda1d4c0bb892113550dee8ab81978f162af20bbc7530eda10f401188190042064c6a689210ea61db43af88110c4605dc8cf81970c4201e41bd8ddc9a9b17b482b4c078eb2270a5e1d0cb14f91fe68f28abc8d0b0c1c20f44c5837e07240818023087a13143a9876d10b620445a787f906920d1c90d85c704ca029435f44c5820607240df8859004213143708b4e898b1a6c42c875f098a46b437d87f90bf6273c1a444c590b217b42d686fb0fbe25fc83a440f951e424c54f41bf8206103c4058811102a20640e48443037e13143b0845b08ba46143aa876f0d0a4492262c43d1016204401188151032188c0108bc3180e1d5c262921b23fd13160bb8079047213148d24c078c46064c3b98fad032e490a5e1c43d1016204401188190c46008438e84650e961d8c5858921098b065c2624b0b8876008c2218009243a301c8d741bf8206008421e840f0326415c269840f0206008421e81931016353440a81c917863f5c3ab9057088606fc585855d0a5246b485485ef23d648ac51d8a7d1dae288282bd0570de53f5e3b98fada4363d3a5e1c6231032064c5e14d4d8392040c0108023087a103c40c874b0ec6188c0c989211787065c585c85f083e1f7c37b49218142486c83c440f9016103a268ca950af62a92207c8190206134420784431022205449087550ede449422e845b0876008c0e490a90d0a1ac45e18b0b238a066c6f746859aa247641069190881f134408188191022205449081c908862054408843b0d0a3eb43ab8d4d234a46a45c1810b081e1e2c0398ac09f5b205440886770ee6456c9168fac8d0b2054408843b0042118434287571fae353635686b11a993f5e8d290a922e2273c5c14685902a20443b986850d5a3eb63588cd300391a1622191690cee45f486891f30d0a148441044d1820600840e4869d0d4200747eb84d309a21a8434d869d10be0c1c77f87e703da3eb27ebc1031022206440a892103921a74350801d087649146698772924319dc0e484430e3a117c23284630e961d8c4908fd7232200248e84fd79fae4722490d22d0d42007434d8021060e248437181ed22fe3eb60948fac92431a8434d86c30cee182c92390a924523a844188921247546ee18291baa48b1a746a6c01d0f823c125e1d2471a9a2f0c3aa876f06be44925e1cd4d248a1d5c5e1524790be1a7420f8307003949163b99243861e0d9c20c524194960864519523f9176092a91dd23b150148f63d78935026d48ee5498acf197e2a8a62eca5318ba296a91cc219148148de3c591548a97152c2ac87e6a46b31745295233947a1e8451f46859aa23a848bc882d0e361e2c1738797103e00b44e28aa315021a1455e52318af62cf28fcc7c5109247e2916c6770d5a1a748add22d22b5)) (q (ReplayFast.packedGroup 6 0x2b3c5408a6d18da21f42398c69164e22fc4599011043a0c5c1cb4c958f1632e45408a9306e6114464a51eb9d9648028f4c78b0f2a207c500898115022a4c228864518122c1443a890b009e41c28f3c78b10422a045498a57164e1144193859e9dab31a44428ed4a3cb48748f288209907083464151e58f2a297c530896113c211442cf818b2049478e1bf81ed084547860d1807ea3bf068c19f51b5a36a2c9a06fc80b01be064c6f5cac915ba20546f54ca780da2c144878ca6a3b71eac243872e994f2bc42b18ca6a39709941a651859b7a2c1a7b0c0191ec1456e2b9852ea29b1eec18383dd19b2107a827c0c702793bde77b882f05b20b8c138501fa09e1bda6eec5630da93536085813c992f061c36a4c8d86be125424890f313660aca4a5c2470f5a4112472c6510a5d19d6020803f0e6511ce37e879518d22d8441581bd208a1cbc01f853f1bba223a06fc81501bd0c6e1d88c8c81bf064c3b98d4d06362b1c06f847310162b64567882d0f5a2ffc4c089c5140212b43cb80130cea2af4699879500da2c144878af10ac606bc36946758bd619d2239ca3f159e2b1c6a8880b08e511de1648c9688e72a4c56c8981138a280418e879508e62af450089c513022ffc418882d0f5a252c5518edf212615ec0dc80c70b7a024c4f388e5062e0f62239c63b1a66392c812882081bf0c6c5678193158e35346a8877310162b6451f80df0cee453455e86831546176423991850b9e12442d485af024a011432b91a681bf31a43cb8677130227145008a930f2a037c1a88359144a11dc5e28ddd1e0e2a8a23bc981138a28041e9882b1d3a1cbc551853f1bb9037e549879518d21e5c4c089c51402182c23b8bc51bba2a8c4a58abd0d12037c0498211048a233c80f4ddd8d2e2bc48858b0492971e5c4a540df8d12037a23bca930f2e26044e28a011056377423b910b8c8a431680c88209bbb2a4c4c089c5140220ac39784771cc2114c3218ddc8637064c18d8ac50f1639b64058ad28637064c3b9831b1cda202c8624e6d9016366c7368d51095a2d846498915216a1e840de853f048e00fc049888911ca23e41ec910d22161fca886c53f0b6e10c4244510b86320e444ed842f163139b63c58a088637202c0c98a3b0f4235346a887730c160c6c41686771cda45348ab431b863a12b418d50f790be23ae0f68b6886372a3c56589bd13f225e43d08d51105a24543d28f7f216a14fc41c81bd11d63b2c44487f311f243dc18d89e70712422c44750f7951e2b2c00680c1091216d4654910b0c86115a877c80d14d540de2bb85df0de135364058d4c9b7f0a6c3c34d4d832636fc4e68a0915a62b2c56c8a432172296c4169045048e353448a4dbf832636fc5638a57147e0d544d1881914d940ce47984549d2b243c8194e6d905a39b43974dbfa1ce35443c58dbe9cdb11e433b84729b7f1e844fc89bd1476294c41689150f4a353685a853f037a016c492494b8c1616d44a5879f08ed252e42f85770bbe1a6c4748c530de111de416872f1efe20bc29f81bd01be223a239c5d90b99064e0c98761150e1d8c522880b15c22b7c3058d63002611cc52e835f209611dc7f090570b622ff406c80ff045a28ac7f1810b218d11de0c980130c16358c56f880b15c21d8c522847314ba20543b08adb150e0d7c56a8705131a283454c87a508ee2b0c31d86c510421e4c3c883a30e4a220419c820d045a233c06c8fe305fe32a46f9910d155111de0c98adf0ec22a1c009860b1ac6202c5708763148a11cc52e904b15aa4764629847715523c045e5921488ef217c1af8a4521ee1a6c51580a90dee0d640268fe303aa3d12239c35515d1064e40c847714de2054009876323960d7c82581931bea3f848d485b100fe2ff407f822d1fc6252c5ee84fd1cda188c2e584728327205423b881914de1d8c3b091cb06be2b4456b8193157e1e84416882f1b720f4c1ea8d4c832711dc0098815103229bc3b187612396412c42f91d923c2314c1af8bd10d3602a437b8fe303d6049403f894b09fa064a23bc7610ec6202c40c8815002611dc1af904b1b7e42e474a8df51fc201fc5fe85a90b6246a411680ff1fc62f748fb84fd0c46171c2394e95902a206400987630ec211dc1af904b1b7e46b487789fd138225f451e8a7f159e2a443d487a71d2a2aec42f8c5323b240dc418915b1042191432187931cc540de55d8a7f0cee40dc6ea51d990be0d7c2ba87df0ade42a4879841aa06f2aec4e089fd0c1616d45e8888f14460d6481b50ef902a20641af904b1b7e46b43d087ab0f5a28044e28981147e2a045498e95157a43bc91d883117a20f4c6a58a25068e08348e8c24121853a5631d86c51b72208404983ab0e4a233c74a820d05fe37ca877c677102a2a4c540835f10be314c8778aa31baa35542b7810b239f43cc1a450ef97a243bc8d7c359144943be36189c51402182c2da8bd1111e289481bc04d037536fe40a881910160d7c416882f0cee0f4c0de8b83068e090491083d5206e35346df8ad2a06f37d45ee8725046a08b47f0807f04ca46a431184fd013936fe417881510320f4c1a3824124420f5441681bd1a9a28f453f8acf1b7e3a7483b90ef144535361a382410cee20543058c930e6a353450089c5150211e42408aa30b9a223c74e86c30c1111de4058819102a182c81b8a0908ee) (ReplayFast.packedGroup 6 0xe162fd8384a53712145e44385870a201294cc20d067d4a5e7528c70a52b21745aa4e8190ba17ec740486786a6219a804d00914694a4e18890929b5b0c3c1488293040a3f146d68422a5232b1440a91aaa51f0b3c03f528d86d64a1c5a1419581a6065408248018bd22002945c81514d92c563f88b1506714a2629587eaa50f202c2395285824a3f8a941c00914d54a065438f01162549fe1bb8bd8a4fb02841f282651ccd49d68fb899ea4af114454350e78032495a63dc20d18f511ce40a8472a197120c7d54c278bf6309a804c353197938d65198a4b248228641d48e349fef49d419b4ed5840a011a6efca6314c2297c8048a668a8f3fdc51a42b3a1e60aca239d26110b649843af90e708e6151c40892610ebe35443b6876b1bbe29c45708a8521723b546108aa69dab176c93e4ddf902249843af8ddf24c21dac3af876d1022151c23990cb24fe4a045368981138a28045518abd0d063b52940d2610ed6151c3af876d102211cc3c590caa4ff176c3c58a6d24fb2f4c00450cb959a29a40048bd30bb645e2239d2610ebe439c2a3881124c21d7c6a8876d0ed611cc5388a97150a432c8b29277997e2a9a865cacb150a49dc54b4473a4c21d7c2a38811219625e44de8acd13f22b1c5348ab90f221e4c2398d9aa19749843b590cb24c21d7c3b688110a8e1dac81491171aa21e2c536927780122f4c1bb85e91a9649d61068b26a05337dc5e19029159a2a7c8ab8cbea053377c3c58aa3157a40263418cbe9bef2a345448a9924da3272606c1770b51151e2a392610d861d7c5a785e1205230322a3d2610ebe151c6fb90e68a8f193c2f690090b5a2e542d48ef30a8d37de40892610ebe1dac93e8df724fe49843af876b24ea2f0c3af9276a4eb1e7c93a527da1ce49f493fcae115b22a1485c8c22a4fb2f0c1b58d511842120c936857b24f7393c2e04df787c60f946fb527995521e8455152779aa2308293ad261002e15bc3af876b24da15ec93792711626189437b840522fd49ce6938a5ca4e32a043d08a86a4df45ac566526d95261e8454c50e7959e439c569526b85960b3c20f52698e0e21a2839c23320e5499e0938ba8a4cb294c37e8a548d031c1c384886513ce1a042de5263838607340ad52619022004a92fc7c507d220fa92ecf9b07523b6a92dc355134549664fe8deb13c9495e00d801d125149469288a7ca4ab16c44cf833b04523f82929c7f915b149465628a8f197e2a7a927ca6b14c6297c8c68c62a49b07ac37b524b86fe1082924c1190089491e1d183bd06560c445395245948e0d5c50a424390622f14121513381fa3fca88ad129245244cc8b8425184a2445248ec06d123a19220cdc19b033a0ce2916c6510ae21bc2915c0c301d9334e1f18cd2a45317cc80e52219d4e2f94431521b88f22fc2009c80b0025064e12090448027004c5708193102a377a0e2c1d1038947fe0bb852ea3e70ee48248c531b8d336618387bb19b147b606c8ca8a3d70f244134953803a254a8f4d04907ba107a2c9c5930fe5479e00f8104a3cb039c2cf51a986e608bc14440139016004a8c2c5750fcd230646088df053631da5b0c3d316c1415e1b38fed98ea26cc4d74dbf94ce0c445284b6196d60d9c81e40df8e36147c3ce4013902a004c0c99057002620547f688152356064c06f8013102a20646a88bff0f2a2d8433a882d10620c3c3cf87a1235a28046df8c9514ae2af442f91d90fcd415e8b5882c9fdb42e44164ed597fe20c43ca8c949bd702c405589ed090612fa6dfc31107521e5467687971062240c73188c1031a060c1978213242114e62a085391a89367e192859a992b1e5c6564c7d8c8a1122278c30f06e6217c854841a8027064c0098dea89a7167c2cb80e918f911ce34386890d8a32b463684d3105d004e0c980df0ede099c30588151aa2004c4fc89bd158a45ac53e8473158d004e40a81931aa2037c3b782670c16004c4e68a0915a62b6454290b908e7324c48a90b505c614fc41c847d037a222446f88bb18ee07ec125401388e620540c9801301bd0efe1df919480273544009419794ae0ea453640138026182c40c8c95032e1e2c3b78797061e13c20cbcfe120ae01fc3c58797061e46a433b876f032e089413f894309fa188c5ee8b66992b1dbc00988190c160adc1858c950f1613c650089c513022b3c5408a6d14ae1e5463484f119da189418883a90f2a2604500858f0d86367c7b387db16a6060c1a88357073228941e98fec992b0adc117878b032f28044e28981159e29b43ca8c69192a065c34386890d8a2c1a64aca81159e3b4c32780590b52175c551848317e2090464a4d9f8cee217c8bf86f10f3e175c6108aa2992b0d8414444f1832e1a1c344918488e720540c98d5101be1dbc305847312f227e44de8ac522d629f45638acb151e324c48a8c23216a0b8c29f847d037a20e444788c111be18ec41087930f220e2c2788dbe88e7064c40a8d5101be1dbc305881908e626244e68a0915a62b645428a9714e2324c48a90b5164e11443c6878f192911ce6a882671b3e479c6cf8795063a11cc8f281970d0e1a24362878b174228044e28ed5159d11ce3c586c31b3e35445408b27041a0b1423951e7a3ce1e2c31d8a570f2e47a264ac2e303e614fc73091eb120511ce18e8d5104ce32546cf86450f2a1e2c40f8a011302)))) (q (q (q (ReplayFast.packedGroup 6 0x4c466be825b14154c3e2c587f2982f0d5c18a8c16a61b15342ac86f8a6170ddc6fa53098afa2ada983c8531f7d1cde23c82410e6d495e54c925715994bee97d8a94a5ef2ea404a92f6a60b05a490853038f221e4c43e4943803a006400d8942a497078492553018886167a6d4cda919814bfe0b481f50739483e424920e93270d7c4c9511382d20e72164c2c9055d0de61198379066d37de1068df6963b2bac12d912722262c72893c25b224d4b7608d92dca5fb010401e908913614bee541845115912bde5468af715714be6390823100fd4bde7cd8b671ec14bd601e8cfca5e718ec2bd8d331952385c76f8fc30d9a1b3c29a81ad025a25da265c4cb0fc909663ae8258a5e346e438f52ef95762a3453d8cbf15394bb618687e2829b107c0a6841aa5d725ec20f42d186160b42974c56d0fc14b9e1b6805506093f564ee8fd513b12fd65658bf515a5375e118828a8a3b0dfc6eb45178a3a145c36652e595b21bfc56552e380ae137a174c2e90d5d2fce5428aa717e62b2a970c62509a94b7e600871ea427484c1ce52dd86c60d227fcc5ef1ff14b6e5628a7d18422a7a93dc479096649ea6e5c3091b954b66185822f05252c462ae8b10a42f107490b8420845708ac3904af595ea0072692c1e11a494b5e2bc87e484b309643a3423b856a08ea6e2cdc5013521164228b548f971f2c7c652d589464b1a87ec25b06de43f2866d0cd133d311e623801aa5a72a646548aa88e8315542ac873e85df0bbc1758740a5a30bc41798740a56f2a6495b8aa8a59f4b1c04b8b1b0e814b3602380490e892bd624e8af4a59735fc03f52c995322a1c52e8a451456219c5665157951e2a7c56691571c2d4b1e3a289ff0e7d4b163a085570e894b0e824841ca4e349c453f438590b21db41c25139a2721e22946c01302121a6c40c928c8ee317dc3b84dad90b21db46d6838500b125fe17587e2896321645ce410980261fd440c897f251a1a7435084b102110c0618091e8a58301641495277860e1f8a009c01310b6093440c928d0d621ab41b58b4f2012171c93b52bf81ce0cba804c30707c64022936d26d15214af63c592bb930227145008b06a57325e44de89f9160d4ad602480450ba92f861c08be0a2eb047c1b891751d390c16182825705213c265698f09159520063b68800a55f2a5c5148a5b1596494e5218867150948de410923724a54a4e512878b14414a46120820d05194a2e5978097174d1dc61b78770a4f73d142ea4b3187da2cc293bc095069530f608f8c3ca2eb025c1a55029808a011c1a550098842106c0ce81ee9fd71bf47fb4fa390b64ae2792c85b16a921064208caa9db708d43904df78e4a05dc39040138fea206400943f1812a2ea41f849d3890a45d234fc87318da014410a827889630ddc42e8feb21e60d1c37084b113a50426946869d0d4219dc5258a4d14aa042465f8a48896b1d7c5c440139bee2a545528ad1157e2044009869f0dfa2b2440584b515b91a7e6fb8aa50d3e296455f880b152a15ec56e863b06be377a6fbcdf710162b4c5d592909bef216c408880b251a19dc6fb8bab16aa1dac40a902924ee2a126fbc811102a37da6efd2a10fe51a7e792897f152a2b445378ddf0d421a7434f8f6900264abc3828ad71c6b217c18387bb0fc5377e7d1897f9e4a377c4bf8e3514d61c149454e358d3a1a8433b8e35019e2174183836b17560f8c6a886e5084138d6405831d0dfa38d476d8bab153e32fc53e4edb863a04224bfc97f15222a842bd8e0b14d525fe7928ddf0d3a1a844bf8edb231a298c7f28a5f09060dac1f1927a92ff202c7928ddf0d3a1a8433b831d1c6a40245538cbf1fca2a12084c1090ed625fa804c6a10d3a0c7471a8311021240248498bab153d25fe2fb85771b22015c255410990ba3a040f683830bf6414c3b689c302ba056c08b8ba902120c1c1f1897ea0130ea418892b50eda4a4c8048a1aa56b1c441d48311063a4a4c86e8a1b186e01646d690089c6b4ad454b8e351cdb2eac5474e35860e21743888e6d1c6a07b41c191409c6b1c4402c8e350eda36b61c08dad1b2139b6183876b1b021eec88b4c3790b21dac2bb8c369bbf377c5488a6b15763b947364ddf90164aec8c68a61243a20445398c61142a414c6ef52bb863a204495852b98ed62d5295bcc6514554ac642d92b0a56b006400e92b49283006400e801b12814ad600d8996a5632e740044f25a51a2b4479292b0a5670c241188a06a5634a3454a8a6f255f0c448498aa49b9f17e42bb8dce9e4b1c147924fa3952a3e8c53752ad81d218f42cc528581d216627d1cabf1dca3e8a340c7ed0d0121ee3d4887aa3e7007c942425f87e6097a5cdc6c303b5186e2be861a87830f045cd4e4b9c5e392a653ce2f194d3d1e7178f469b5b217c6d6405b9052016a159c35f056533ce42f91f2898b02bc262425f8f9e097a66cc85f19e5327e42d8c9e93ef1acc4fb46e58dca33623d2c7050f4930e61b18c3899d7217c6754d8f84c6363a899c5ef226546a618491a884071c241014df1862237c28a1c3672285321e2f18c86a5571a947cf45b986aa16e26f2c2631bc947ae42a91eaa4bf212492f4c6b86be2d6221ec43d18d5281e1bf8a06a5531a0c6cd52a7817e4842952c1491fc54a8e3f58dd10af14a8665c8b149913161c644529f8a5a1c7a94ec8591711) (ReplayFast.packedGroup 6 0x251c394801b003a00640248ba91b36245433b85b721ba2ccc35d43f1975202544a040378036007400c90a10036007400c8037132e2044711863107e226ba01bc80715fe0fc44088e231752254c5c090dd0b06204471189af0c6e18d400e80190036248c0218f611226239c01c8ba9012a25045fb93451f3649741b480371af22ca419589390fe621f410780db24d126be00e80190036248c5d48ced17ee3e6a4a9c8111c462ea44a98b5f17ee49724a0c3512689010e02189531282251c00e801b003226bc1e9933892af07fc4bb86ce92832ea404a89568e87075c7a34043803a010c3a1934f21b9010e187804321ce1d8c9a440438e86437434d8e2300862504133801d003600648db85e30bae24e44cb84510afa4bda8dbc743236e437297bcf2725ed4d3e00d80192569010e00d801d0032012402185df269b15dc3b784e28e872ea404a874312ae251a99ec30f0ede36023a1c74312530c3c42f8bce8e87006c00e801900924d349a7891710162bfc575801b003a0064024809512524cf43ab8742a69f006c00e8019269e411a9a6c941019e4d3443c8e22a69f0f4c4d7534d9282033c2418915269720544a15349803a006c00c8043012a4d1e1b382909c7b38f41a7534587ce0d328dbc01b236d2dbe3b68b6ea6871d4c2994bcd8be22f32814c01d003600641b59028a68317dc3b58f1083d303f40f48154a67f15c44e544dd8aee137299ec78b12854cee2c2870b0fe54ce600e801b003220c45de8677256a437299bc1a50ce54cd6294852d0ded4cce2f78f28a6632a6431d8ae08233047408c8c4700894b362e581cf258d38ce07285989c570e8c8364d0195d6127c12d8751258a449c71992cd1aee38ac93348fd8aae138a1dfc373077d1df64f888111419186e2be906d0b2e0b1c0c5851f18da21bc036889711e624cc30d877d01d60c8c99888fd0fe51df600680c11a01186e2be85970a3e1144222879b266203ac06080bf0fe61df430d53318b2e147c587875b10c54cbe8b4881121f94cb6570867d15694cae40b8a60a65329cc40c8ab6a64f29c440c8ab4a64b0984991ca0b068d4c5610290cca5b3299c3c588171579465654e8aa70c562a6a866c99f01a243328b3c84d104d455e5468af70b2d454e54e857b15193c067808811177d44b63a9929c977f2efc98a8a88a1fb2ab455a878b15613dd6834859b1dab2a142288aca9b0f04140d18826977f4c546c342ef85de2efa75bc7531689369635385e10b9d06ae12b81aa9643465403f49b78b5e26dc06880211642488c2e8484f909e309a67ec8ff156d30fe11a807e97d311f42408af2979b216c5e64b6d884e12225acca8f155a189c55c4a0f96922ad45608627152d23f67e78f748eb739bc1898cff0f35187e3ad87fc89c31d6c87e448b98f6166a13ec1cf0d71095643888fd0af63b7c2de8cfd001a122a128c291051e0c2411e415197d22bac078c3e51635011e1bf8055225a187c0a8875d187e0954128807f061e44fc503827d012a07840a980f1008e124c76a427d8ae61efc3f2425182a21d7499441518c3e09442f9912d04fa05441bf8b5901e20f1c8b3827f16cd0c0e5dd801c82a309f41e3861f04a217cc896837f00aa1384184830300fe2db4078915315fa283c0a8827b07ca0d325b6c37f16b1138613e8c6b0c3e281c117807f06fe0154148827d078e0944078814f1daa4c642708a0e8d7f03c457e427d86fe09f406c86bf0671283e22d801d091e4c8a35fc27d01b244b41bf8da5099b0fec5c1427d84a2179c2f985f9225a0dfc35f847904fa41cc1878a0304822fdc2668aa117e22a7a266c4cd151e2fc454844cd8af616648ab8bf11d6d09f612886bf099a0dfc02a80f1029e09f4507822506660124247801d09c22db2692c3e50839138613d84e0941f0c3c50346bf8d7e03c430f837f00aa1dbc1878291140e081402346bfa25a0dfc6d28b8307f60ce230fd12d06fe03ec0f38da489c30f94692427da25a01541bf815306064c641998a06808f0dfc02a92d900fe0dfc02a830f0ae6280c26f845b008d0946896837f00aa0564992851d01e2078413e86bf04a2187c99384e1264e1afc896851d03c201541bf815901fe1d748978c3f003a283a270c76f0956138429492d900fd4c9e896851d00aa0dfc0ac80f10d7e078412893270091187e2e984910c3d4ca61178309140d1afe896805506fe0564078876f06fe0154187856d0522281c2718205091e011a13ec05504fa1dbc6fc427d80aa0dfc896851d03c2094413e86b9264e1afa128c22504a2006a35fc05506fe44b40ac80f1008e1b2235cc6b910221afa993c83300394c961bf80fb263b079c6e6512d8ede44b298dc48f09b94c5e98a931d0b314c562be857b1535454e11283c722a544b608d931706fe015498d912d25ce2ea4247811726294c6e98b837f00aa03c407d8145264a47dc98d84e1091e0c145d4532580464c5298dd1f708b642a403f830926354c8e2b384dea6430f9c20e531f90922dd298bc14b06fe0154187876f140e4c6c8548225022e011422d80550ede15cc98b84dea63b2d243138ab4a6370a441a28418a633029405083030522025c20c512d86fe01546e684e309c2079c29490a9225a01fa98bc37f00aa0c3c1488ddb022e095c5d4848f262b0114989c22504a60a3a89ac4932269)) (q (ReplayFast.packedGroup 6 0x2a2a9c1caaf0afa2a428b3ca790afa29d2876caad0afa2a3a764ca370afa28ca748ca190afa28726c3c07d00f219bc8f54d5f98d6361c6af4cf7909a2d3c67b8c6b078e459a67bc80b100e005c4268b4f0bb637fc9bd880906d639145ab876b0ea61db49c18aa1154649e467b83e5068e09048cc4cf786d6005c4268e4516ae1d4c3b68ec91d222dac4138d6b12f633da748c66b104e16c4748801f21d94e0e2c18a79146e25c450e89b513e2432c5574ec9802e2134722836b2012010c4058807169e176c35b8dff26f62d5c3b587531cfe1684764882707962dac0f784610a52129c2ad879f0fae4e06210937f87a620d29bec37717a60f1c19c91678b46459a9bdcaa90b062ada9bcca31146a318c51e5281900e3d74561862725014dde527857d14952bf657e8a4ca6eb028c05087d0a6e728bc1888a2ca6e328fc51891771469035e06b809a9e1f3c3c529536f87d6107a9b6cd510fe54dae1888a6110ce28529b4ca7306222972090c12100894a06566928115314c269848a988a27144c556497f85ee25fa695c1ed1a55363e364811f1bb6363a804c0a1201135fe3b08d7ea16f0f9c1a390b726a220fc87287c313fe09940f28205084246446a587d90cc21bda85bd25f22821b8c8fc4e11860e0fa421048d191a228b485b8a3726d228bc0048a391e2638429b4c8d114720f6c1a88a2d06ae284474e8a35216e28dc85993678216357285bc8d1216d104e3f284130fc14d9651f878b147542de4088009103228ba468ca2d06a20d5c42f8a1103da450446890b70bde3d2c186842107ca010c2b793618a961be285bca1103da23449b1914114664d84021856f216e047c51a936500fa01e41868673084220441e98a451a3223a29b2d3631486314c51b93651c5610729b2c3d307ce411c522536399ee35a285bca1103da23443128a2d148642dc20e83db19da28ba85bca1103da45049b080430ade234485b83d307ce0fe45228d1922fd42de0d28a1103da42dc21053619bb6284285bc2cd26c523460f69141145a4d84468804307ca046c20e8421059a42dc2fc89c302a606849b1d0b307a142de0f68eff216d234652181ed12b227642b786fb0dee178c2f786770d3a1aa451a8547146628dc52286310c2e185441090470a2e14540da88d0a6c307b48a08ddb008615bc37d86f70bc617bc2ac854726be10741de8a2f19d620241888a3f167a1fcc51e86ff0e9628ea67bc3c919ed4d7e41383f90a9545061839140a6bb07b442a8375078e108c186935b9ad24d5a980c1ed0bf21bea912c7090fe607f43994095812a2862869d30109bd38565268e150d06204452e4d878666361a73fc84d1cfd0346869802101a24894672535981f60d8c19c40f581ea026a9abc3c71901453e261914ea6a31aa49a85355832a0ce29a9cc3f066d4d463558042a69f15540e78042a69b0d84988511186da444273dc0231cf54d2e2f68b2a887b0d5c5f08ade81df05040a180bd01dd0ba63f087e30ade10f41748788a6934b1497887448f771ee43dd8042a68b17ac2ef8f00a673070c0e0834ea5ef0d9c5f54bdb8bea2f6a95ac6b5008549a65248cbf149903de07b809aa4bb066c0f74bfb97f64642837c57d20d2165c63780e501ba41ba82fc795104231a43cb905ea49b1eb41ea882ea36f217c926515d902a38e43c44eb18e0e3ac200cc3eb07d20062893c49f21cf173435185d1259a1732867cf4b219d4376390871f046a11b403f50a1820219942d650598e824b1a814c67d151940765668ab90cfa2ab27d0c3df00853e6e56f8aa520762aca184c07f0cde0c248f14d538baa173c24c8608964307446a9409da1e6438204dc09b0139027e1b98df521522c8204ec09f013a010a7a1d25722b9148e3da807d0fca148c40b8f430f113da685380429ec315d43f04f51a0920f7c20f4f4384de3d0a79dc1ed0bf21472788c25b0eae3d0a402c3830bd22012720ca950c622aca6bcc7c10f7e010a6b6c6f70dea15dc3024bb39c6217525d4c68d15692e062eb85cc9667125c6f44afd943628d453b8a8910ce2a7a572c3631d3926be2f58f3a932f211c352883e932b17e402a934c92a71d5460549479fc248a24a0d01d225214b47d049238426002c4af832903163902489c8651d96109c2cd45b7a24e340412d8aeb163607341a54517905a0b9c41843b586fe2eca159c76915c9090e3468cbe819f1a342de40b387ea010a04ac451142d012623b8336808700dc4a38019019e1ef40594037812a2ea400c8037019d00e6196832903160b1c1da40379c7a1e7c059401d8a2e165a00dc04d22e5006600e8019003600dc1218922806f40a40218f610032007400d8039132a2bf47cd8037128e20244a1805b006e42d44a34039806e251c00e801b003201244cb8243056600e2121cba9012a16da01cd0291ed23e6c18d80431ec20d5400e801b0032244c01c892324ba016c7c48243105d245e1e98b8a91cf1fbc189831510d2276c44487ad0e61012600e8019003601242c790291ed2010c7b08037128e244c4738ba9012a0acc7cd8355122e1fbc2db892324ba2e6c02d8f89182a35e4676832b02fe3d4248bce0b124616de1ed834e8093006400d801d0b6e43742c1891700924d2a49ccb8300111aee2f58f108b6f00dc02489430036007400c8d6d256a175c82c4049806e) (ReplayFast.packedGroup 6 0x31b4290851b0b3e1304073804ea77f06bc0ee53bd8ea249826a2c4791a894eee2f18aeca7731eac5ae53b786d234aa9dac1ed10be0ed29d9c85f1e3d4ec67ac8f4aa00b1c5c8024fa99952165c5878fa8965b17b459653af88da42a29d6c1cd02514eae6f2834e881f103c9d4c7531e494e9e1028236a74b1bfc7fb53a3a74629b29d0c74d1d49432e06e859a975f1d7c595440f975629a420788072741103e5d78a6314d629cc207896113c2269400b885b17c239145e68a67145e285452f868321954e8e40a8a64975f34ec207d28d14ca103c5338a610c4e15f4534836b175e2c4c52f4baf90b61dac3fe440f975e4e8c9468a6514d63f945398a6114be090c5318fd1148e36b42074bafa74629ac9468baf14c14e8e5348045274329c43c5880f14d94e7e33c8cbe975f29941c18a7320a6297c1218baf14c52d0e3af8b42a73b084c9be8e6ea73707b41b48420a7331d843f053978a423812718c6c91f3e095c71850d5861e21241f38bf7272a30640e090d4a72b0f9c01253938bae1bd29c8cc4f16d63b4441382311ad14e3e3228e32a71b190c28f8cae960f1e546348b06a7171a240d786ce9f671a247d953898ea20544815461b8c3641a29c3c3e307ca37440215385862a0384196537d8fda1fc42c9536b83ca1bda6e2d0f31b894c5e867822b01e54c46090816b01ad4c1e1b393108db717bc2d68f2901e50c063308f4b0db61b74180420b841629520bcc58f262d05ce3fa805a81f3198c983409b81f2026a0b7c16f013505ae0b5809a824b05cc04d4107824a026a079c0f30135034e069809a817702ec04d4021804205e200fc01f020d4ce600f81788253007c09452f39486430c54252cf943228748368a28a58b28dc3188a32a50328a452190c7150947d624a85e70ba547ce113828905161da402c4faf8afa3eba8bacab5158219e45535167902e2992887c0d920d140b69988ac282e305c404d4fef96fe03d419c4f418b9e17542ef84a49d2315ec5db46f383da17e437942e18c3a0b842794e7f8a2e4bca427c0ff18d5045e08d8117109d39ee0c3818f0d9d387e4e190349abf03fc7104bd987062f6268cc163160d0f3e1e7833899c7023404787ae93670dc42f48e6515da338c2e5c9b30b95338e2f48aed094239940e8917498af4b3c962874118ad32d687883e50e8a416462bc34521b5172e88785cb1aed2d660e892ce96af2aec70f8ac284a339ec1284b4f9af21d1a57ac23d00fa4a8a300cd911b5a18024bdc4e125192146211841b038625ea427caf50135213612d87468fef127c39f44a79472219c55c440f94c2285452f8a2f10ce29a20a5c4ed2059011673f8b570ea6315c0a5880d101235440228a6b1c162952022c80b109a2d3c02285db0bda201c6ff8b570ea620344048e7f1aa2052c62b876b081e29247058a5e881f1d4c6a8820b1c16318c531420b98c62932022c045101a29840a58e7f151e2d5c52587531522315c10542b1900e2a62105c6fd1c15052e1b5884d169e202c5ab876d1cfe31ac0a583c7104e326c9c08d87190a2cbc7a081491abd052e426937c820b3fbc50840458b1e202c5ab876d1cfe21345a7836b0fee361c022814b078e31ac19b819b029e47d4082414b8fee2024406858f18ae2d5c3b587531cfe082c94082b10295082e02287f716ae1d4c73f8809101a21341b5880718ae202c3b5876d049a129c120834726720fec4bd8826829701143fb8b571cfe21345a7836b100e163c405876b1bfe1804940814b012b4dfc1a440458fee2d5c3a98e7f10123544406884d169e0dac403858f18ae202c3b5876d228202545b583c7008a21446b38dff250215a410582410562213c65a8b5914a629a4188840e996b1cc453f4b599c8e32d2427ca7b1576308454e42b19aa2349c70591ac84170d1c1a583f919c6459a022c80b0b1e1fdc6c38b570eda39fc04a83c7047e2dac4068809109a0dac8a082b10ea62d3c4038c570ed6180496491f3094e09041a3834b041644241e985c70b9201140218d1921ad129e253858f1aa2213c5ac87f30b1e4dcc6df862726d5213e6a8884f0e61129e5628e9114fd02564268b5706d645043fb8b4f0b1e202c3b587530eda209c20e842307ca1f7c3eb8043012a068c3378527094e18048f98104894f1fdc1b5884d169e201c4058b570ed61d4c3b6885102921adc7f1855b0046129a04ac36b109a10741e98b57104e18943fb8809100e163c62b880b0ed61db43a98e7f18d602544288dff2502213c41a40958b1e4b2404a884fa4e22c4c93747f7909a2d3c1b593810bc2213c403880b16ae1d4c3b6882716d615d49c391410fee273c1f2935f0d81273e1a48347270a273a9c3c41107f607948bf8349068e04a417b9385803e09929c0c6eb26c540763338b6a812b20d480e8597012a2bda9b5ca7926d6293a04ac58f08a2025453c8ec114914dde1838cf4a2cf052c9c04d679ace010a1bec5fb06f93a4652a8a3d10ce288a67bc80d26e532d65568a37155e293c2288cb498af202c67b884d177e09347488b570eda3b243a98e7f21da1fc41b591f31abe4ddc1a98b5118ae202c67b8a8b135a27a45ab876d1d9239fc876821906a61d4c9c1876b22ce1fc43f6881d0e360ca4196844f058e038c4068a610fe21fb4762887d08b23afe1228ebe98af1fc462b5029a052))) (q (q (ReplayFast.packedGroup 6 0x13e406741498b6a1a0c1bd411790be239447480cf80fe314c8db40b586a201ac05a80cf0716376c6bc814915ca2e0c8488347210a042c0218261234a127439f83f1109245a481d90fd02ee045a1f8c0b500d6033c0a48ae5210a0e2c6ed83512122010c6bc8b83068e09848d2849d0e7e042c5f783a3078642a4642856909ee0fc48b4881126ce43f46af8a0f0b06445c689844087e3208481d862523fe43f20a4c38b00d602d40678ddb1af20d441e983e721e645a41f882091386300c7ad91170292363c7ce90fd169215f42cb8b8515ed0526067838b00d602d40a48ddb1af243cc1f88c0304120f9c8b483d306a242148238831177a43f433b840903da0dea601d0a907f241e2204cf5b1922300c186856f18a637521f8c0b502920f9c8b480cf071643cc1e9806b1bb635e41a8885f07fa10242038f5b07e2300c3aa8d889807445c842857b138617fc0ae80d9177a2bdc2cd43f1816a01ac067835107fa3d6c88b8409071643cc6ed86c9023e363c13090fd0afa300c86d89c302a6036435f859b0886379a1c5c0cf029201ac1a8838b15ca1b2483e82051a3a1b24572907d040a042408f83f107f20cda1f8cdd10a9647d43b9438b80d602d406783511bb63544842838b102221241f38bf721fa0d1c2c18bef07863214667914107e21f0c9b38d5f1692377c88b4ccf97ee05147104bef883a106c0a2830d1f050e2e05a90851aa2033c18e806b22d23db488b8bef25fa15ec74886a9199e207c80c8caf1356147c56389f9158a49bc812838b2169333e88b92fd210a2fbc41092370c4a19140f68cce9edb02d48b4835100d6033c6af8f5b041a0e8c07f8d511042189491485b122f2110c38d4ccf935645e45ecc5f91dfd26ae3c5879714022c1c56746a98d2e40e20a4c0cf00d60d4442d8eb7180a309c7228013038e1aa44d5814918a2206c1f38e669357071c5fb881a8d534a944d540cf816a4d941a8923506aa45bc42d8e3b016a01ac9b2923506aa45bc42d83511eda445c8298bc3049a4a3487e8bbf0c622c4c54f8ac509061aa406785fb17b245a257fce2524a11aa62cb8451153e38946318ac484d3216c71d40b580d60d449728acb148602d452d91fb06aa45bc829885b150a3db45938a96816b2b640358351016a212442f9169158209a41e98bbd170a20bc5538ab51b1e42e2134cac115ca2a9c8b292a9105a2b4c3cf8349021640ec03985c3156a03fc23c873f02ee495205ac35100d609a48b480b5021219648e7811b15fe42448a090b903da1aa232cc3e307ca010a084d0f315c902d613480b500d6196408486c923ea09042ac8209231104268b48ad9199e042232cc0b504d201ac08f8658999f2a9c0518d790ab22b4c47592a915810426553856d22d20d440848ad904121f8456990b924c243f43468c9304824dfc1a64659954e15b48b483510212333c10487e10cb242e4930824121fa0d1c346937e999f1e7c2ac88eb0d534594416465995b208248c3426986a201ac40883e717ee43f46ed834715ca042c5538269014a1f0c9b38d5d158109a64ff8aff107e38448fc86e304f902d60358351016a376c1348ae121321aa4021426980d60d444e180b504d22a9c6ed8d7925ca333c8488b83068e010c0858261234a127432c8a9701fe267a32cc6591dda2b0232cc351279613dc32c939fa07643f2667ca85154e376c6bc835115960f4c8798ccf0ade45fc1fc8f5b1fee2a5a7c1cc85067d333e5de8ac084d32b645728f9d21e2363c1f38ac119aa43f4507932d22d22a5c2be8d22816b01ac56c8ad3016a2b941e983e7216a45a205acad306a201ac5658a8514862a9c2418269152e357c7ad80ff041a0f0c6428b5b0886495487e8583019e02d4570426995a62a145f982691e110426829885b1d6e2a146678e4515a6042454b8ccf06fa2a9c8ba8cbe88e7333c1be8aa3273e2af2035cf8325264d941a9923506b245bc1a8885b16aa301471d876b2346399c5d3810b00d64f3c9e68c8508e640241db8d4b0f16176c5678aa327a22a02035c07d078601ac9e944739f064d94949835922de0d4c42d8b550ed629f41a88e3b158a48d48d18ba70216399c60293cf279a321480483b71a96176c4e78473153d468e1f183e500860f6c1f3885b1c76468c6024f8386a2290c514835306b2296c8b78eb710b62f4c7c183e721e60f941ed91a3a7a64f5464d83f72322352c1fc85690b4616948d1852ea7ab08e46428b2f0252176c946881aa7a7216c75b807d07860c348c88c91045249747f1801721993e0e5148a4306b245bc42d835314b60d449e983c31f054f4e5218a2906b245bc1a98a5b174e042c733885b17121dac5428bd306a23adc56993cf279a321480483b71f6e176c55393d1939e11ce24184730b82160c87e53cf802e399c6428d4aa79b4f3c9b293cd25254f3e5218a29279b0d648b78e67190a326a9e5c85f2152107420d81eb061a01fa9b3d351107d1aa61f390e515962b644098a71102243f435486b315822a9c974831114b64d9c5fb52e98b0614ea104c75525d1071e1db83c106be0f6c5f58347038e0e84178820905922f9a0e3d3cb038e4ce29e5c0d5038e008262fc84b18bd4f262eb84a10b994dbe0f2936ea78f34249e2d1f926a141965ff87ab20c94f0e478905ea78311443f6871b0432086c1098ea710e6) (ReplayFast.packedGroup 6 0x333c004473da1e2075a34cc1270b9e06a42da881d0d863e7c6d285d7252645bc88b90c7022a22748348bc51062247c34c45138eae21320ebc25102922074289810b024e047c94980770e923c149b280b504820d0c1a28043009a14c413b813f02820bf40ea81850842106442f8849074618848b4882103ae148436385170715144e40e85d50ba2144c310873d07a619641f386ad22d22e1487e473d84a217542e885130c4219dc40e8f0517f243f43fb80430d6a45a40d48b83246a052440e91031bb644241a49365252609041b5916f218620b410c8d331f222b1c28b873c8fef09442ea85d10a26188440e8f0517f243f43158b83246a19dc0a485310d6645a48818349069e4d9405a836b06d209048b79293009a430c10c8d33158e145c8a3873d9d260dea289c6a70d461b7c46e804284a335e41289085024e144c31086a70baa20743de91691af2094484281270f3e1cf471e4513903a35e41289085024e1ef48b4879f22121cf45bc8d0b21f909469d4881d0f7a45a42da8d7903521e7c0a484ad0e52144c3c58797138a28044178d47105a0f4c87e8695103229b41ea888911761fdc3ab825b222243841b3805904a11fde1ea83d3103a06a49b280b500b648d426292dd2526013474b47479b6643f20a4cbc302921aee3df8b3282932f0c3aa8149258e132c6be805725261d1c84287550fee48d47108c0b12de1aec2218c71222d302e3a3881d099602d49b2875518161e2c4d18a6c98171884842881d1c4a302a745caff0c4138863aa8747210a207440c88130e7e43f48b4879f1a8d1fde1af881d0fee0d241e983f522d220bc3cf8de882932f0c0a48d7d86d21fdc590c6590691052623c8bc30e8e421440e84cb016a4d949498b210c4220dc8e690fd102245a40a48e171a66170c2de8e21241200f406487ed0b0a1e5c3ca821700da40cc38d4b218aee1d545908b9190be1f82590c7f7103a1e7c3de873d1c7a45a23fbc7f7092e11e40858747210a20743aa865916422f5c2bb885f03ca073c37b87eb21ca0c348b48c53273d2c860859085103a09f487291690292170a3fbc747210a2074265875519421fdc08d81c1039a073c09080570e7e1d143cf87bd068645a4590814910592c863aa93410aee1aec4b7885f08b610746b687eb27960b348248e8a8fef35e46f447478eaa12646508747024e1fda3a3c74709961d5424c8ecf00ae4a4c5a685d50ba2445c33b85df0c4218ec5c186cd246a157407390d28e8f1d5424c8b211af21d1c04b82090ada101c3f244cb86ce096612d900b0eaa35f45c881cd008635e41768305099609627b6c059227d144e563879313f226f484281a90e522074417882d07a6144c34a881914d2376c81583d525264d9405a8093098a01348714cad97861e7c40e85310f7e1f0c2ab85591aa245a4656908525b630848d54cad905a20bc0de85b50b9a06dc30588191eda3dec56389bd12f227e453487930f2232b27bdc78b0f2a27145008981192a29b27b6cf7b0f1627145008acf1eda29b27bdc9bd13f22b145348f6da49a223a0dbc81d21fa342c31085d70bc6445c94986310afa165c22881b69a3b212488e4bbb813e334c1b38b8318ea049c0838043093611845dd4bf98d621ab40214bef8fc637443e84aff95fe2fe488b4aff97c20c74361881d15fe3db487e4aff903a2f8405a8bef0ed62f0c9b2875315fe34ec8424bf997de1d4c40e8be1016a4d941d48311197a269c2fe929297df216c40e8be1016a4d9418e86c31ef64a4c68e8811275243f45f790851d322fe27bdc009070642527b6c811001134765f0831d0d8600225fcc9a7222d2fbe310862b246a2bfc5e19053179a4a4c632911695ff268c47f8ac4927f2bfc3a9893e95ff005c88b881d251a43f431890ed0bfa4a4c562836b00622f0c5f7916904862bfc54f4befa22e4a4c42d8b7310262f8491a8bef081d2dce1f38bf706be4f2c1a38fb7216e15d413d8bf8836f445c5628d5121da207487e8ac70f221e4c4fc8979137a1fcc837906903fa0c5c072873110de1de445381b695ff3f4463092348bfb0dc42fe8b728c3718c430d45fd8bf617a42fa85fd251a2bfa605c9f9158e1e444bc8793103a18846998c6d1c4204cc68e91690aba21246054e258d0646c47124e21958e1e443c989f912f22074699806d18da243c68e85630a6a2f5441b932e9a3b27e44de8ac7103a1b34369862b03ae43f4408916920363272689c30d1e952f5e42f8d79214e2bda49fcbd710be3a049a592931a2624fc5e14d13a22e44b491a9085103a12b46d68bef081e204c40c91690a263b7c085836b17d52fbe7c5936497af217c5f784a115ee2f5c4728ccf903a312c0f2849f21e2074c6bb812502ea206a625c3eb21c92fbe5eb85d5024e32843fbcd790fee041a5ebc85f0d461a9c57bcd7924ee010a472c49f0942049c623810688130db42044119893e128408c4409823e2e421f8c059189504ce0a48621241234cc755813303fe0fc2099c1490a424824416864107e2023c3d38bb717ae11fc4c08ac70b0e170c3cb887d1ef62274099811287e320b428b8831071636e40d781b90da6170c6ba84b307e22b1c4bc8ac514d21e4c9818b0512c622ec4658f9726c90fc63c58797130248f21c5c37b158e1e5c95d437b8f261e2c95c40cf90be15bc8f7869d11d2)) (q (ReplayFast.packedGroup 6 0x20b405d88e091cb1fd40de8693105e238687e879f24c21f82426c7931b3642d473089148e7b01946a8846f0cea2fb412f838b13561e9456344f1836e445c40e817b00fe03949c7857b20d2421487e85df245906de7a58fbe822f019440e80b51aa245a423790650cea4d940f4929310be1b0c3fa8bed04be12b40268773022e0bf418683071be609dc0f98247036e1f843cf882d105e308439781bd071601745f4888f124a0c6498741b7858a15742ba856f1dae01fc021871902f606a495c411783d24a4c0328d51103a45a4237906510be097c3f587e317de15d43cf82d305f220b441781bd0716045c91a835f2795009642f830f0e7a07940f58025179e2f0c1e9830f103a45a40f4885f0fea11bc0328d5117da12b402c8675105e20c485a879f22d628046c9917f24c215d42b790fd00fe010c04b869307ba46a40cb93c2804b1cf40f581e5061e20748b481e910be1b0c23780651aa22fb412f81b70aea15dc2b7807f09e22f0c02c8043056e48d4169867520ca21345008ac7004a01946a8881d22d211bc83286750fea2fb4472926121fa417c47080a691cb0c3c4bf934691c320748b4846f17da417c1eb90f506ce2cc2426c78b1b361e8485a891513f230840de8e61111e1fde31b8dba88df01948de41b7861e20748b4885f0fea01948bf87eb0f3e49843b790fd1786351c84281b70de2189423740258746009239ec30f10be2c2c1e9830f103a45a4417879f08ff45fc16cc56f0cb107a642f81ed08fe445c2f781e911d60f647fc8d09061a18942b782d90e7a19641da473d80ca1fd43b988210fc62fbc1d182f9083d0b6623f911710be07a47fc85ef1a1215bc31283d9061a497c0218cb926dd07a60f6885f0fea01940f49351060e0fa41da82d883d3019442f81ed0cee11fc88b85ef0fea20748b4873d105a1e7c0f486fb0f3323a47a541e98bde217c2ba85770ade1dcc4e187e3061a0c1c03f8043039e07a239ec85f03da0c3c1da86958a96196223fc47f0cee04ac40e869521fa10d42bb85f9278e45a405dc57d0c62097c41688310a2e244430a81b50a7a02ec1c546958cee217c3fa8065103a204493086a10d3a45a40218307199a1f8a23fc1ed0256217c3fa806511d610d4408926108fe0c345f787e305f24e6a23fc12b086a204440e916900ca2fb462986f70dea15d42f1807f210a4bf48bc817b0af63a4435489aa886b2f0c40e80651aa22fb487e906d0c6215f483487f30b2e062c060832308a203ac56389f9112a4c0a1eccf4b1ff10b668fc87c50aee1dcc3f142518ade34720ebc373061e0f9c6698c5f26ce0d1c0f290d88293114482983830afa0e144e1903501b21672099c1e510be1f642ba8f50819f1aac62540bb80ba18dc41081810c32185c21a853d0ef213cc4e28f02811315f4033c45112b5019640e814904a202ec842806522d201dc05a93a922de04cc03381a90d2e20c435481b90b06170c87e8479019e3c140214067811220740a48251017601dc05a9365210a01948b4825f0266019c91a8fd51fba075c1ec838b07620b64410867716a6249441843d98fea11fc34a8bc51eaa016c1ec889d11c1075e12f804d022e0e2c23f8bd5097d045e1d880e3104206245bd40678292094405d807726ca20740329169016a4214099808904be0d7c0eb838b00ce045c949804d0e7a08346f98275007e131208bc35f0292094405d8077103a01948b480b5210a04cc42f8ddb03da2f5c8a091d90086045c33b869d106243f43a3c3d3194a40ea08bc1ed10be342437b85ef0c4a431488b4089903a052412880bb00ee02d49b2908500ca45a416980890266145c77b86770d1a083487e82d9246a0d7c39e92931bb6010c5eb80cf0ade153c0bb81168e7b013419b833b0746036441086998312050a16cc85f07620c6c41091170c4a06240c68ff916f64a4a044c0910112020c842825f103a04cc34c885f246a145c33b868d21fa3bdc01682c5043231b4563901b105e0f4c73182d905c629a413b804d25261e640f68cf28d3342141af80910112020c12f86990f261e2c3d48979105e398c16c82e314d209c41db90428d33207428b868d21fa04cc36182d30106097c4c08ac70f2e2c14455890b03ba429434c9293009a350234ccddb1da6010c88b8d45019d075e40e847f03ae1d1a12fc7950f222b1a0ebc47f1d222f5425f9117009a3b4c949406587ce052405d9085103a439433b881121fa160c128807726ca02d479a85bd1f8616fc23c810b00ca1d24782824126a21884904862b1a663aac30b86cd17063cc425992351e6e09d205dc81d0e7a02ec8b490e504be27da05dc1d70e7a02ec093834f04b64d9439d847904a20524093834f04820d241a886991bb64a4a34cc04d04ee42b425f40bb81761cf40eb84a108f2052440e8de500860d3c1a382d30216239408f83510ea61d5c949916f26ca013486384bf02823de428d8bd50d3102ee39e81d7094211e40a4881d01763794021834f068e0b4c08588e5023e0d443a98757252645bc9b2804d218e12fc5e288310282146c0dd8699830a0e2a05dc73d024e0d241b581d7093e1cf4093834f04b64d946bb80bb0292207441886770fee206409290fd01ae19f406c86990c411fde40e916f03ae1cf4093834f04b64d940a488310cee09044148ddb17064a4c91a90c318b6) (ReplayFast.packedGroup 6 0x52688b881d004a45bc032928d21fa18c491a814922d2204c676840e8293445c40e802522de019494690fd0afa18c408b846f10520524310825f0ed62f0c5898d9b158d097e40e802522de019494690fd022e216c416879f0fc215744eb4149a46a2074012916f0292097c1c5c7711b59052640e802522de24fc88b8065251a43f4318905302922f0a12fd365103a00948b7893f222e019442d929300ae219c5e1876b0aee30dc2fb8c9f0fc237e43e84117903a00948b780650cee045c8b4825f222e4a3487e867d0d1a18c43109085127e327c7e88bc3246a36b40a4936510ce4a4a12fc81d004a45bc12f80170c41097e40e802522de045c8b4885b00ca19f434190fd210a09346ac8e990bb605dc0f4cb01136d045e40e802522de204487e8813081e045c0f486210cf22bfc84292350bb649fa0f4c81d004a005c8b74117903a00948b78677102243f488b86310afa045c310893f193e2c4c5e14117903a204487e802522de216c409840f022e4a4c237825f0cf619fc33c8aff210a48d46ac837710822f0c9b280b5009a2d7c36283a307160cdc123820d04e9045e40e881121fa00948b7885b08de019466190530bfa445c5e1878b0c6211cc0a48e8b2469009640e80250c4207a42249293022e19dc1ff879f0a86204442490fd086a20fc315911707c2208487a83a3075245c491a4543822e0ffc2a18449252611bc0f4881d004a18845e1806504be45a49378c690d120e2c3208dbd0d8a208491a90f5031647f4694911687ff045c33b844900ca354423781e9103a00943108bc30cea097c610872f210a11e4240855f22d21cf46348689105e1e2c1c58a0107fd157e9498811086a445c2ee85cc822f1124949846f03d201946a8855f1022045c3a184350f161e7c3e2911725b61cbc06385dd166d157e23781e9103a2f0c0328d5122d24ee423781e9103a00943108bc31a6645a439e80651aa219d45f6855f13551d0e0f4881d004a18843fa80651022212487e862b0d9a15743f087e7061e1dca2afc449252611bc0f48bc310620f4c0dc8d7506d23a74842444980ca354423781e9103a00943108bc30cea2fb43a1878b0abe11248b488c11a6620c44d58f7b1f6620646f048c188de07a440e80250c422f0c3a1844922d231a43c5855f140201946a886750fea2fb433e868921fa26ac930864103b21b1441086d503161574460879f0fca0c3c9b280b515dd230633a8925105d11260128621103a1d0c3c580651aa22fb412f8811109243f405d9085022e19dc22487c3032f0f9c41f411784be2fb40328d51004a188440e881103d243f405d90851bc220841d188490fea1b3c36681d50aba045c409819708924c7c3e187730fc1157e310846f00ca354440e93b90902157c8b4872f1022150c6f086cc8e8701946a8846f03d220740128621178619d45f68ac70f261cf48b4881121fa18ac41088c10e86023c33d8f4691832b1c23781e9103a00943108bc30e7a45a440890fd0c5620841d188490f4a4d9418793948e872b1c23781e9103a00943108bc30e7a45a440890fd0c5620843c980651aa219d45f688c10e861b3a460c81d004a18840f48bc30e7a45a412f881121fa19fc409838b0d8a43d239ecac70f2627e423780651aa22fb412f93b922d6324c48a8d9b216a342c171847d1cc220e436288c089e303cc0ac438f8bce01549738cc503c239946fc804283d307a440e9169004a188423780651aa22fb412f867519c20e3c56389f90f26366c64990b5122a1a241718e6107ff1b14492438f804a188440e81e922d211bc67084ad17da097c3c5879714020e3c0d78b070c82061c410438f98d233841c78689160e221432089091bb90e3e6998cf10da507a6012862100ca35445f6825f103a204487e81e9210a02ee33c862b017507a60328849071e07a440990f5004a188440e881121fa18ac6a88ced246a11243e18d1d223620fc88b83ff0afa377a224d25f109211bc0328d510032010c41f879f0e620904884438f83d2497c2b68043024e13220f4c0250c42207440890fd0c56045c2ae86770d99045e33b80250c42207440890fd0c5601946a88bed04be47e406390850177208416380ba818f1acc95a40bb8b0616fc73d86cf1f4a1fcc30b81ad018e31b41c79120804b009408b8577278a019442f81170aee207449481e900ae009433b87f522d220b43cf917f0fc223a4183926121fa02ec88b8f4b0bd61bec8c081eb008601fc2aa89ca822f00945e18449022e0c3c012867717862074224916910620f4c416879f022e217c8bf86e31615112633b846f103a204435290fd1a2a4212012c85f08de01946a8881d004a204492f90fd08922f0c2788251008600640f2936f107e0e8c3cf882120da3084312911727264212278c46f089220740f492931786009492f885f00ca354417e830f26ca02d4026827704820f9c41f8cad069e1e7c021812718424212224c81d004a204487e81e92526217c2bb8449061a06dc88b86310afa31845b992348893497c42f82510086079480f936e804b217c3fa846f00ca354440e9169004a4d9433a9065022e2f0c2bb84f1061a23a43f5879f24c220b4417873121fa2394123873d00ba18dc224892489e3009408b8bc30aee019440e8d5122d211bc832936503d24a4c42f87f5036e445c278873d11ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21402f8081118a4ae492d89d907520c445d789f116be27d459c835713aa321c4f685830fe61bf437f89fd1e22280259cc3a9175e27c45af89f500c20174041808500be020446292b90a1e27a41888b290e2a1fcc2c18b3913d92ebe4628b2b902a0522462c50f13d20ea418888c513e21df44108625165627d45d78c071bee2ca2603c5ad015a02c41ab89d50bba27b45e8c6830da52ebe06c8df7065d2cae1d488c51042189428789e913e21fd4595835506ae27644ea93bd0bde4ccc89993171fe52ce67fd8f76918b33b4312862b118a27d2595c50f13d22ba4221846b1d412316462835506ae27644ea8763061e217c9c3939a918b143c4f48d0d13ca02ac04280830102018402e805f07520c44594832b15d2083406c84431da23ddc4a78b3913d917ee1aa835713b2275418783e72735143e676858f0c7618c44fa89f10a1e281494688c501b2039c4ea85fb16562ebc4fc4b2b8bf60e144ec89a306a240d46038b2a918b163c946808501060204030805d00be0ea4188832b065e0d445e889d50bf63b1c95c821911892f462c7928d06a6231627089d88a1f18c44f8863b13ea0ea418889ef13aa143c2bd8bd113d9143e46289d906220ea431887f513e21fcc66780e1065e083438a89f9277a143c3934ccf86221fcc041808100ba333c45288c302d208046f84ccf86221fcc4ec8991129a33c443487091cde333a678c7010e0e333e4fc938913f9333638a900e918b18c43be87f50106020402e83a906220d5402d832b22fa3054070859102d21fcc45388c50401331623585eb0b5d32b61a983a9178231cc133831d111a3ce44558cad010e00f41a981dd028132b6361800916be329640889b4993f10ac77a4c538532080a625c30710be07b46ab8420986f1b2483e8e9c80e32f840384c1d80b2372a605c071148a0d5456f4bf98b4e16844c14bdb8e964982191c3231a7d2f3e3ab926097871c0c5c4c3170fe52e1e8488e50968b178c21a4b37830e062c0a1484d8f2221323b2c5710eb311a427245fd8eca2e1a038cbab166e01c40228bc280e301c42fe8759168917f6038909f00e2414c1bb80710bfa399c5d38bcd13af252486645fd86ee0f944eb8dfb0bf9275e1bb834b1fc6252410285f119360ff45e945fd825249d2038cb8914ba29145438b3713ae2f6c5d58a2b1d6e2b545618377179e4c2c5548483009a12fc25e855d0886011442d8c051e4a2b8480485fd029219641f287b918064f4c038807f0b4613ec2974bcf950e2f3c5544b89971201145708bed975605225c4c31d166e2e225edc9d7166e0ffc0228bab1e862b825e7cad5251a33f25e1cae102922e2640b91c896fb03fc4c149d793ae2dee42d824c93af011469d89d71756495a4ebcd3b166e40b45708a9913ae28aa5bcceb72519275e2cf80d901ce275c52e41e98bb62ec40f44b37802e2cda5b9c81702912cde5b98b3710b23f945d78c2725912dce5ca8b379532011457088591fca17842fd8aa91e0228ac9d4928d156e18c459b8a5d17121d7c92b8596966f011459b8ae093af275c4104b4b902e103a59bc63118c913660f28f50859b3a041c181ed084210748a482cd00fe06940d086fb206a13644e14b338222043c579498f8836108c0e1898f03dd2cc64038ada95ff11e46d94ae387a6411a245c48b0e3527ee1e38ff693ef17b45ca427d939e0d24052827c84bf196484880428027176c2f089f71692004c75b825e93ef2d24270801293af0e8c03849cb88961c6a4dbc3af058a39ca4d5ccd51d1a155432c8e9e93070cec11a8b4b067125fe076800b254d24fe1208e8304e90f366b583cd127d256e8638c1d218524fe6b58235067a35ac11a85a70e4901be03e806e923f205c56c48fda0d6395467248e5987a38c2470c63710f911be237918a918301fc7a586f10a5216a2421c80f029121060f2804290070524565446f87ce204c237474394aa2a444d38a228c0332ec9b345f78c6241ba237c40f101e17ec2f68843008a11bc56c8a93144a05243af87fd06a2269c5c48a5688df1d0c40188430bc217b42fd85f7081e180452a804515a6203c25a846e8c03288c548804515a60c744d38353147a1d9c300480390861ef49b3883f0ea61b7c177474386d61d0a3b8ca1d01ce2a2a3a1c7290e0a17b42fd85f7101e1d0c13380450ee21d7c4018e67174e4c546a5480382924aba3b8c8430ff91d0e20785fb105217842f68f0110860dac84d8e0b145a1ff46a58e67174e1d7c98a473d8ea6216c1b5900907ce2df41a389cf04ca20fc09487d7130517f6554836b1cce2e9c4e78265040a042c6ec85c1250e4dea2afc8fd0fa1150e2c1868f022216fa239c6411041112602a93130aee17e46e784e50876056635f91a502b110d635389fa85cb1ccc172872e84bf002440c840e829311bc40e802522de045c0a4825f246a10d45e184490bb617b4842862109062bfc207836b07b633bc1a44449903a0094602916e886b20740128fa322dd097e0a4881d004a45bc1bb825f178617c440143ff90b6391212fc81d004a45bc0a483e1210a045c2378c6304be160c94990fd17b617d40bb8ae284bf04ac12f43e18bb62c0212fc81d004a45bc1bb8149022e216c2378b9d17a6468c1a485db021635d48424149903a00948b78149222e0ddc032928d21fa15f43188d511bbd) (q (ReplayFast.packedGroup 6 0xa4c5f78231044e217c03f8dfd0c0e05c408380d681b70c441d4832f10420634312852101b200ac6a4801902ee143c0a480db0b22030c10080ed06ae04c41a989c915be2b2454a8a410f2e3c44568861f0732398c4bf860b1bfa3ddc7cd497f99c23d9a30fc60f200108061d488210a42006428783111122225c450886f0f2e0aec7618acd073a0f5c307816881b70c441d4832f10420634290802b1a9205dc28787f304020d5c06d89c91f7a2b22100c3110fe605243ba83a9065e20840c685210056352400c81770a1e0c7430f8ac9137a2b3477e835505763b0c4688f11073a2b1405f87090e0e21ac43688a7112e231c1008943a0da03b230fc3a910420634290802b0a1e0c443cb8e6f10de22044538897118e25fc90886310c3d1d6e3618f668c3f0c6c1d488210622164407087f302d206d430f420187aa0f5c10091128c3f45f460a861f04010fa61d488210c6e14842878311199e0fa2300d01122f90fa65ac87f2806b143c1d488210c6e18049814019859a204428783a90622208429083e90eea1e4c0a48019006a2d44594832b16a64c0c036893312861d6c57989b520da26b2579c3110c022a2c2c880e11eca1fca3adc7930a42001c3ad86010b222a2a4a1c2cd07d21dd40a480190fae00d6423831d06a20d54468830f0ec609443f187c500860fac01a47d78b1e1e4c1d4878b1042189429086c30a1e0c445a88b2906562d4c7b380d926063ad42d688b30bde1804003803b133232b410f46018a42143c1d48311118a333c3f9401987d21dd40a483a910421894166881102ee0c44720894306a2211c1f383470c02204456887d70032175c21a90d892872ca4195820d01b23b447bb87d68c031ef43a58600918b1c343c98c068fab1f149a887c30faa010a3ebcb1d15651b7e4e4898515e50066423801926a247e436c86df0dc616b44628e108033211c41f801904a215bc18684051e961bda1f4c843059a05dc1d483e9041a3524407884715ae1f5c1ab81ed14491f5e18e8ad706aa0d5c4688a2507ce0ed21f4c2cd108e1f5c1f583e900864d44128856f0f860c3420287e10dee1be47a587610e4a2c8c8ee843b0ab51f5e1668847103a333492f920f107e1f0c4a187d58e4a1c8442381e5266a20443eb87d526de1bdc37c85a1266d333676882cd108e1a949a891f90aee1b6436f8725059a2044221880f15622a8c5678a810b0641725d7c7631b250a5e0bb89851392143c8be8c15052e058468c4b1d954a3a245684ae986d20f9c92f883f0f8639424dfc763061e220e1b38292859b2ebc40881770a1e0ea440e8311104214843128a0f137e37f442482cd12e22aac6de8ae926061e4c44a88b318da2c74594832b041a3b445578b3d01b2163c89d80c3088611ac2d680ed14f204ac30385b51106003c16d821e963b204418e835506ae234450e8763061e0f9c6c98dd124961f147114ae99022319c166c81102ee0ea44108dfd175e26fc40e8a0f06220c745af8ae906a20d541ab88d1143e2c741f38e9d157646542c18b3d05992ba61d48b5f12ea26e441086370b1e1484287831116520cac162888110fa231c44a8ccf0fe62d640fc8ae9088611ac53d8c0712fe48440268ccd1c91301e75a877f180d333e307845903ea37c2666c4330979319e4078ab0980f39241ce4baf8e22210a0bbc177173b2eac4214b59858a43ac666417782ee01c259cc46d2545268e3a08b58859b203c6f0417782ee005c1664177859a0ea40bb885b17562ae44d18d4916722e7451c4b3986a63dca4d1c20d04322ebc51c417797560ea441086250a4236f45af82cd0a1e0c440a4877513462ab44bc885b1dfa0b1419780d90b6205dc5aa49a382921dd41d488210a4236f45af82cd0a1e1e5c5958971110221bc42d88c7112e268c1068219175e28da4d1c58f07520c446a4832f12fe0d4c5ce8a368c3f02340b4438b9dba2aba166c38b0c3e0b347728bab15710b36166871107160ea440e89a28c3f0e2c16683a9103a187c38889a3902a48da30fc3a9251a2a3c3a68721041a3524257c35110b6319a1c5c2cd251a217430f838b1cea2a3a1c5c61f059a4a3418e87110ea63a041c58a19095e0d4c519461f859a4a3466783a906220d441c0838316520cac257820d01ce337451042cd980e0b341d4861f198633c41a88381165208342578cdd167112be1d4831106562ca418e89a3095e4902678c2cd199f217471d4b39a0da2a3a30fc85d0c3e1d4c740461f95160ea41888a1d0ee23cfc1958a3706a2187a166c3a906220b3459c8a8b155a301c42e8cc3143a3cfc3b38a36998721746134c07903a283c6764b39859a3e1c73642cd859a25f454889c1155e4e0c3c587950f2e143c1d483111c1639bc38087151c92484478d8cf8859b20a41d483110dfa1fcc5df82cd15162ce47648d91002633b259cc21902fa0cba166cced10b615f45df83a9103a0c4418e8387141e183c00983991b220f4c92092c5059a35241a98a18918b0d446d3450f8a1e27a44628a0516722ca41068baf13b208645d589f8975f36443b68381061e17d42f892c09673216c59c8a0d002e2e740ed4b3999862f844ea835313b123161d4831116720364030805d0106021402f8081118a4ae4197821313222534410878b02921c543f9881513e2183c22c88c324212ce6030805d0106) (ReplayFast.packedGroup 6 0x148406d82c5005a143c188886f10fa220445388b3118e057c0ed826716b21fcc0028297000e002c0fa8397073a0f5c0b4400781b60b141d488210a42143c0168881118e21f4459886f114e0c4410f878b242203340b4808d036a1802002c005010e001c4dc821f16be1e2c982415f81b600b41d488210a420b14287886f114e31b401b8311063a1b0c42f81ed02622d640af87f311a20ed41e9917d182a07d4066860f1ece05a40438ea681170b14016878b0e2a48443f988c70b0e16144364037875200dc04581db04ce0a0c10a8b5f13720a5a10ac3a9103a2084507858f03b6099c29080db058a00b42878311143a2aac1ab8db7178221bc43e8215114e22cc3c58544850700dc0bb808b03b60ea441080db041a182c5e78b2b0e221c9c22182d505062d9402c89be8507076c13383a91042148406d82c5005a143c1888a8d14320a0c6de835717824c0c43788b3114e151610f8db925fd0b5631d8c09143d0a0e1d48a1906ae2f0410ac3a91042148406d82c5005a143c18883571b6e21bc4408f671dfa229c4638213242236e40b4408b82ee207401b83a91042148406d82c5005a083400c850f062237f455f87071dca36f454a8881118e022c5208b59061e1fcc1b3829300b22d94564916f04261e2c30f921081170c741338008806f036c0bb808b042a00dc10682190e422b2201bc177042a022c1418a4110be0d9c01b421581160a0c36183a9104204c410a8b5302bd085642f831d06a200dc468415f8622143c06d802d075220842908b590fe60b1444088c70d860cac2c88f67052e183c00389ad0fae4842098c0db058a0ea44108521005a143c188925b02e60d5460a832b16a63bf40af85910261022e36180db005a143c1d48311042a208429082c50116496c0b9835516a6401c77e408b82ee022c4cc8a11052e2f3c50e429781b60b141d488210a4200b428783e911c1022e06d82c507522084290802d0a1e0c441ab89ef1b6e18347b3887d01160fa210ac0db005a05dc28783a90622272451387071566085452087630eae2b24568821b04263ac437e87f30f2a116472488c30f16484210ac17701b61c1c559850f07520c4410c8353159236dc5e087610e960a5c5418ad10a36145410a84810d221eac2a2421582ee036c3838311075208645648ab30a1e0d4c6db8bc1052e1e4410a802d1392083c3a58ad11d6221a4461921102c621943b08a83009a240c4ed86df22fa0b5413b470797b62f3c91c8ac8852f272401682191e6e2b243a58eb115a10a0e42f856f05061b0c4528177139214c405180db005a143c1d488210a420b143838ab30c6e398c14b8ad71dfa1eec10c87e7061e2902452c53101b600b40bb850f0752208429082c50e0e22942c7860d1332287401a86371dfa21f410c83e88c1b036c16283a91042148401681770a1e0c441ab8db71ece18341eb805b1cc60f545ac8675133a1d5c4a748a581b60b141d488210a4200b4287881d06224b3c1ab89ef1b6e26b45458e630c191c1e5ed8b2a850715bc051885f0d86036c106817707520e1c14188210c4a37443f0830f061a1ee42ac85530aae05248db87070e4e01fc23184691baa229431186d701aa1752452c0db058a0ea44108521005a143c40e8311259e4b141ab89ef02e636dc7c48f66850715bc42f817707520c445138283152a3cfc452428382ee0a0c06d48a59e3e2902141c56f10be08343688a4104322b2414187078ade217c6e88727061a11b47a591b700fd1b462b793b285d315bc141c5590fc108060a981570bf2270a098c60f1ecd00de187865908420794494803701db016418240db86220ea4197802b1a92143c4108521031a036c388813101da21bc77e88a7112e08041ab87f30efe0e5c1ce81b5017e250c0b44201862205dc098850f07522084290832f0056036c388818d01da3bf436887291a920d441008a2701ce0d4c54a8a410132343c7b64201825600640bb8adf075220842908311065e00ac0c6850f01da2c1446980db0e223bf40988d4906ba057e0bb83110fe6016c3bf917c81db0c441d4832f104206346a4801902ee0aec761839d036a02fc0768631257e05a445288d502be1c1c56f415f86220ea41978821031a0aec1ce80bf1d8606d4076863102d2228c95f858f0f26352400c850f103a0c741aa88d102be289440a92ce82bf0f4c9da863b0b1e0f4c40e8ac3157a26e4788890305063ee478b920681db0c441d4832f05760e7405f815f1d8606d41e9879301b620840c680d91a92207418e820106aa0d5c46880ed112222840b4860b16be0ba450c93b5141d224e42f939a85d31d8c1c387210e3e089c23280d7234a048450f8a250f76217c174420186220ea419782bb073a02fc7618821031a352400c817715be2a5410080ed1126234c383c05b06b9080606d81770f262b5c68683111d86006456f83d507520cbc15d839d017e057c0da813101b235241a8850f02560d4c02c8a41137e1d8c78882270e3e0c1456884650fe61c2438386df01ae14c409080428263036c18883a9065e20840c68d49003205dc2878591018604c43c982bb1d860e740da860f02d2229444a80ed06ae400456b413181861644388818d0c4a148406c802b06a221bc77e88970eea03b4095835706a62a54520830f0ec616c42d6846508da11ac02c9389060a))) (q (q (ReplayFast.packedGroup 6 0x18414b894f002628140f4833d13a620b405780ab04ee09144c880ad129a187c0a080bd0b76218c397891512561bf43cd433d83d220bc1e980af015609dc12089ed223e275405780ab04ee0904056842d028109ce13989dd078e02ac77d820d015a0cdc19e836301b2050c4ea460d878e463a139c267063a3bec7ea820d1f321c1a0f4ca0d04e607a2257c35f216e2ba49a881ed228109ce5068013140a02bc05584af13ba18341ac89d517ee212428c811f15d2042c12089ed0cee09cc76f820d1abe27a2306c4af13ba283405780ab04ee090428c44af941a001c40989e08027004c34841e9900e2822009c85b052e02b400989dd1f4627947509259088609340f489d51fb227a2009c85b0102020c02f808500ba018414b894f16aa30143b589e5095e0f9c6f58fd1002614de7d289f4895f0204041805f010a01740308297129e2eac42d8b550ed627941bb82671cce2e9c6f58ae507c2275a16ac45d0b510a5e3068a0505aa083429b82971412183450282d5041a3bec1ac89d518d6202c9ae80d901fe27c44fa8e8513d10a5e02f80610102020c042805d095e4ae414b92bc8c1b0a5c02f80610102020c042805d095e4ae402f808500c2020c02e808125761e2c34844af8e9a281475b89dd095e19043a68a050eb60114504860d17611d6e0228a09015a02c4414846f0efa27d431586d48e9b0b541068efb0e960b541a8835506b227744ea8235045a376c7eb8d7918921cfc209871f067210ec35f46df976a0dee935823685ab0b544ee837b0dbe2812383cee91d411b7e1aa805f010a0184041805d01023b4495c82191df50dee1bd8691808a28221bdc05f010a0184041805d01020a5c1bd92ba8c831d4c05580ad1d022cb44ea89e901ce050a1bdc08501060204030805d19ba0dea16ac29705aa282476881488c3f02ac056835902850b5630082d501b202ac056814313aa0f1c828460186a20f1c19b42d585aa409c50442d5852e017c04280610106017404092bb0f16180214bc297015602c44078a0d0a6611e425f89e5093227b46d982d48c1b27d450692091f4a1a0c00989ec8c033b444fc4545902e27822a0c71f0f6a20543c485251c7214ca29bc9dd06aa3bea14bc809052e28241f4c9f51f4a18ac16ac81513e10a5e1f4835100be01840408083010a017414b92b904ce02ac0588753140a0d641aa89d513ba0b542fc85ef13ca27a4268c45109810b566ed81ed0eaa217c8ec9141138634240218e7705aa487a1f4c05f00c20204041808500ba0a5c95c8efb0e321d5475042978e9e27943a68a05052e27741aa83e8852f1d3c4f283e90e9a28141ac829713a90fa605580b11df62e8c2604297852e0d446ed835d0e72098413182d500860cec19c8235076e42a415684fb0f110d763a487c906950b5639c826104c61afc02185030f12205c13786af00fa464214bc73b08f21d3c4f2874d140a203c40a8297141a27c41a8835906aa27544ee86c9068e2b8c4f642b9815602c425f4297815602c477d8ba309750a4e57090b917e90a0e7bf824517e2150424442158a6e1b3a0fac1e50dda060e3dd917e82ef0dd4695416986e62f9a098c70515b5002e1c0885b061e1db45b78cab0526081457a400787520c4418e8177003200d456f8007148a302c004925b06562b3406c800b18e61e0c5158a990bde33144e18e7680170ea41888019006a001c0bb8adf148a496c56680db041e383418e800913a200b4287800b026221f422c87f3118a3bf2098c60b18160cac06c851f0c6a146c0988a992612165a098ca45198a2a1c4e18ed7145602362f78e768017006401a817715be001c522925b159a2adc5ed8e8301b5001e0b4813104ce006401a80db005a143c1d4831115862d7c41082c50a4221bc5ac88a70fe60234003800b03ea484a0b4c019006a0c3c098817715be036c287831110be060c1ab8a2b276a19641e98dd122fa30545e781f505722adc0b281688307006401a80db041a060c5b88acc8307006401a83a901b605dc188832b042a02fc42f830f0262143c10d821302d2060c51593872769060e188850f02ee006406d80350262084c1d4832b042a02fc10d8169041a24a4187812b030508561d483110262006401a817701b6143c1cc8df107a607d415c93b514562f040b4892907a64ed4187820d03070164441416993a200b45e787630eae2adc5668ad51d623c520afc5eb1dfd04c600c803502ee2b7c1d4831110421b140c18b5315860e641ab83d3276a28aa046c3a91042036c8be8c1503ea183c003408b8c9e3fe202dc5ef0bc6134201bc56f1a1100d60bb8005139200dc06d802d0a1e0ea441082c50a42022c02d917d03ea023413382191dfa1dfc06d802d0752208429082c50a1e31b400c8311063a00d43f980091d4e1d6a046c3a91042148406d82c5005a143c43e817713920c445ac83e9000e1fca02dc0db005a0ea44108521058a143c01b8005011621bc46b889702ee04ac188805b16b20d7419587f30b2248aa045c17707522074188831d070e05ec320818316a62afc1cc835110be07b41e99216800b00dc06d820d02ee0ea4188831d10420b1429080050c8218dc0c18b5302620e646f8835111a20f4c0fa830f112626e45558bcf1d3a0a4c5038a9d009629ec0458ab9043e1c9c45a8443121a41c2002c3a91042) (ReplayFast.packedGroup 6 0x160c7e141158b7a2a6a058ce1514a102be0228ab2815b2ea455340ab9b5a002a01bc0c72255004e3218e04800b0014055803713d900160028a05002612c44ec40ab800a281400989d9015617846c840ab802627640028a050eda364442d88050bca1d9c02c800a810b2dac38740838ade010a040c6611d990186187837f140501763188cae800b01744f68005006f109c4fa4005800a00dc4ee80af015602b404089d500c2050c06c80e7198a27a2030c05d13da0014009806113b1020602e89ed000a004c4ec805f00c3279403089fd15d611e415c406189060ae202fc1ed06ce17e43b48f3b00aa3734959811b0eca01fc0d081a32632010c2b58df90de5017600989d906ce00dc4ee80af015602b402e8a090a1e27845f5907f1e91017614b801313b20d9c02e801313b202bc05580ad06923ee47a4405d800a004c4ec86590ec61b42002c05f00c20204041808500ba4ae408a8a0d016227d401b89dd015e004c4ec80ab015a00141ed89e1000e28240f489fd2206042c0a089d5023e27b481d8fc083d300dc4ee83db13c2001c50488570e5219642b7801313b20c3c1f2892922fe152c4f29259163613442e685d713d1001600989d906ce00dc4ee81e91412217c00241e9815e004c4ec8367015602b49da903d13aa2dac0a0857502163d3c79640058026276400289e1061e106c210904903ca15d40c18148822b00dc4ee8813100e27840038a088163144c00989d906ce00dc4ee80af015602b405889d50a1e27840a083db1c9d02c605680b1067a28343698fa507ee18ec4f4403780262764055808501060204030805d0162017c1b08115008e27942608443006e4ae426889e91eb603fc2d883a3078e18944108a08806f004c4ec8361022a00dc4fa8233198e357c30683a313d2422c50441158026276405780ab015a275429b89d5063a02bc0558081015a01740f489e5085a13442da8143028203bc05e8e43022907a64ea801313b20d8405780ab010a020c0408061015a017402f84ad03d216ec4a7854513da050c0a080bd043916ee00989d906c2096c870875d1415151618e80af002602ac0418061015a017437e814301de03644488897067622dc477820d0e361154007848504962fc20f4c1e913ea275405780ab015a050c0a080dd043a27b4213ce2f0cf21a0c3be421d8102020c02f808500ba018400989d902162f8c4a7831d132225342da811516ce226c44f824111623bbc47d8bf10912003c213821d0e35134605580b109a114de4fc907301b2050a0f4c01313b20d840f4442d93aa02bc00989d9015602b492c8f4517c50a5e21689f4815f02bc4fa82970a272824216c42d1c5d112662492a2885b201c506867d1f810a5e14b89dd06ae275405789f506a20cf4506842d0d060fdc4f689e920fe18ec67689e0885b02bc90443f78cee1a0c70c433d80262764187882910924e543be83a316bd0a5e14b88290efa02bc4fa8807141218ac1fb4297802627641a880af052e0cf450489f50fea0214041808100c2017402f83f70c5627c45e78b7725721e2c78e43f7815e14da19ec30f18d60f1c42a903d08460f9487d4297941a02bc4fa801313b20c3c1a8833d141218341e38855207a08bc32c8fd70ad20a5a19ec01313b2011c19e83d315ca438492c433d815a02c47508bbd0daa110c4f6863b225227a214bc7f5002627643f387eb0f3e2f3c68589f0815f0d4405789d506ae27740f4c2970026276442f81d703d22834504833d022f217c187882f105a0f4c60c93cb03ca1eec08b83e98ec6313a19ec85f002627640eb8a0d061e0a5c41783d3230a4f2a14bc01313b21e7c99e89e501560214041808100c20174058805f1d4212fc22184790a26496469792b908a227a42eb8b93013d07a6306822f26b504e642583e703564d9a057c351006e27743fa801313b20214041808100c2017402f830f10be4ed469585fb07a60f6c32c83a3141a27846e883110ec61d5c5e792b9129e27c437e8e0b073218444184037802627644728037027202bc4fc8b77002627643a892588273004c4ec876f002611244ec40af93d227942288ea0806f03fc66b822f217d004e01b89ed03d202b4058801317a227d2009c0810106017c042805d00c20a5c4a781e9006e27b409c92bb22ee27940098a05015e0d644ea81e90102020c02f808500ba018414b894f1b3609ce33b90f68273004c50280af06b2275414b80371012282492c85f903da3bfc312885f06a204e41e98cb9083904e601b8013140a02bc1ac89d503d20a5c42f9259106219dc475403780262814057835913aa0d544ee835103d20204041805f010a01740308297129e099c3648ae5021230dc12083d3040a18045048c931062280433b83e90bc600da057c1e90102020c02f808500ba018414b894f067a1e845008273141202bc1af89dd000e1512057c42d13aa02bc0558273141209dc1208efb041a02b47c289e1000e27741a3834b021604e406c83f6885b02bc0558273141209dc1208369085a27b4364907f13ba001c4f0442d83d20a5c21688310cee16d434185bb13e910b6040808300be021402e8061052e253c05780ab03d209dc19e872d04820f4c415911f13da0da4677834c867b0a5c0f4882d0cee0cf42da8c9d13ea10b44ea85bb90be23ac92c442d8102020c02f808500ba)) (q (ReplayFast.packedGroup 6 0x27120b5c21d139200fc01d87e10fca0bf4203830f133a09dc1aa82b91341036e4d48035138200ec020874b1da21c7c221816b1af2089c06d855d0971036e00c803513821d2c38f84651da225cc06d87e10fca1844187841700fe3fbc11b416b833e006401a89c10e961c7c2328ed112e6036c11381df134205ac86e41df841a006411381e9133a08c403f816b83be05aa06dc03513820064768820d12e616ec4e690a92092268406d89a4844f0834113822d133a07a44d0416b81ee05ac0d341e9843a17f44e4419f803200d44e0874b0e3e169c2d0856b1da208344b989a90b76273410e89c9007e067c4d28b2913423b6c8978fd7133a430c4cc419f803200d44e0874b0e3e169c2d0856b1da208344b98813209227440cf885f0c2226e47f081e9136915ae00c821d13920d444c189a106aa0d5c4ce856b133107a633e8035138216dc41881e9133a0f4c68089b08c2308744e4820d006a27043a58edb046226844ce85fd86aa16da0cfc03513820064768820d0e9625cc2dd89cd033e2f5c7a581e5061a3b6c2118f5113420d4459489a4833f006401a89c10e961c7c2d085a71da208344b989a9043a272401f92a3061e0c344ce89c300fe430c2db819f1a2226622ddc019006a27042dd85fd1a1e21544b9874b16d618069518827061a35aa2fec01910ae198c41385bb003200d44e0897316d516ee00c821d139216ec2fe899d06b20d544cc884f134116ee4de85bb134200fc01d85fd1fb626722fec03513820fd498345bb807600f42dd899918d6036409f45bb909e00622dbc03f007609d229bc019006a343c4e04019803216dc4de4019935a00644ce803513824bf42dd85368b6f00644ce89ad006a270497e83670b6d17ee1878757272116ee01d80411e1915ae01a89c102a31d5c12d807702a244446bc4561861a35a215ecddb052f35e405c40879afe00de76d8fd6803326b497e801913a208744e48035138200dc1ac83551332268408f8d8f02121b2457289b5014a128413083d317662e144dc4037807e00ec13a820d006e26847ee80351da2270201bc005007600fc13a820d04ee0af44d680351382021c01e894506be18344e68037136a363c4cc813f0282039406c833f074642a4410850d0c7621bc7ca4037935a31e48364019807e00dc4ce803b052e26c400c89a10bf626b401a89c10b7626a413a820d0ad620444da857d0b3203643aa8035138215844de87c7138a1e2c81389cc8ac312642b0874f0f9a1d1487492c68b770a5c4d88037133a00644d085bb0bf708744e483e7057116ee4d6856b006e267440889b50afa00fc01d8275041a165c22184510e4a26f200cc8071026273400c89a48a6f2d044d44037806e26e44d68811136a189c29b89a1052e26c42be803513823184204899887eb00d43ab89c0806f0a5c4d889ad006a270401d80410d4a2be44d480370ea23c344de4037935a0a5c4d88537134200d44e086a515f226a401b83f5133100de2f180370f9e3e321fac811136a15f401a89c101ce166c22889bd1a020fd462b4537852e26c401a89c1168226b42b58811136a15f44d485370b2d15ae40889b50c62201c4e64537806a270422184511a0a26f214bc5b5052d0fde42584ae843b0fdc4dc821d050a26c21fbc03513822cb410e8297a5fa26b2142c03d0082170c6ae8683194a274210ec0351382216c5cf8297133200d44e0885b1dc626a414289bd133a0fdc2ed89ad10ce08721fbc85b050a0a5c4cc8bd313420d4c7ee4297806a26cc4e0428586d600d44e08ccb135200ec02093a10979087675b89a0806b08744d88297006a00fc02086750e0a1bf44e289bd0e6a1e7c3af8e710fc61ff41428d390bfa3a6438f872123ba266c3c44297939208744d883f713a20a5c4cc84b186d20f9c74e4297939200d41fb89d10a6e12c414b899c8a8b1acc868453782560d5c1ac89a1133a075c86a43f787ee08744d885370bca26e42dd83d30a8a15ac74e899d06a212c22a2c537043a26c41fb85e5137216ec1e980a50a8a3ee44ce45e58d463e7a2ddc041122a27145c28815136915161fb821d13621ca413384b104ca0d5436489a08a6f151429b899c8a8b15144d48035007e00ec02084bf17e21cd42ae89bd0f3e418a2b5c36d187915161fb821d1362179c57684950a6e267432c8fb88a6f0fdc10e89b109620d4432c8e9c8a2715dc9cc43f793320fdc4ce83590961143e3319356896300d401f803b008209dc5f8873505fa26f43cf87e30fce1d844d4842d8aba12fa1fbc999052f0a5c4d08357007e00ec01e804117e226f409f80e70ec626b468683f713510a5e01f804118360a5a15cc3590571109e1ac8f9f133100d601f8041052e00d44d0803f0076306c4ce84b1084e26a4216820d046a143c38f845f08d201fc7f7835104e9143e01a89a1084e26a4268cd7f215112c6002871110b621544e6884913a2217c4dc803f128a1d845ed89a9136a19f43158c931a66208474982c71df910b601a89a1084e26a439384692321109e01d804107ef3a9425e433d8bb230a201ac0351092274201ac03f008221544e68035134a2f2440b89c485732b944cc421d843a0ae401e804107ee26a419e908913590fde01f803d00821ccc3f68d06867b00fc0208f21052d0ae640889d113721a0c79e429797e226f210ec9b503d3) (ReplayFast.packedGroup 6 0x2a2c01d8b690bf23bfc54d8bbf0cee189474886a91ffe20c428b882107122312057c0311756011440790fc806300c41348aab17562ab41978a8b015e293c1bb912d12062abc7f58a78815f27d420787f5015e2ad41d4831117c228dc5d58aad04d22aac65e835319862872018cbab155a09a4555803113ee2a2c4818a791fa22a6c42e837d143a2f8451b912d074a2aba018c031149d0cbe1348017155500c64f88ab513ea103c1888be1146e2eac5568219074609a45558b29065e0d441a980d90062387c50e45f586ca216489689f706fa352a26cd17f0ade15d426c804284d31b0c5f089f5081e00241348a8b13f228742fa8b0093f301c475b8aaf17c228dc1348a8b0d8625c45e683e114f22a6c6ff84830ff927d63fa80af1756205c87e42698b1e27d45bd8a1d17562ab45f08a3706d6427c1348a79155e11444338a4f1a9608345ad49f58fea2a6c7d18a79015e2eac5568451212e2ad24f8c7f5015d27b640b8ab093d7187c4a349e99052358a4f3c691128d279605280a10d710f3e0d183ce93c348fc32049dfa3324582042cd0d0109277673e87208a831d2c2a049db84de1e2439c907a80df01ec236806f1caa16c234cc18d0d3127665b58c808c033c2c69b8b4d0eaa1efc966408590aa25cc3a58b6b010a18024ebc7550aee1f824eacdfb013527466fa90dc939b081412c49c991f219024e2c04307da3bcc4e280f703420a9c1d049c591fa192c9d584a4938301b447949bf83a232ca4dec1071fc526e604d927d1bf526864d084f2936b026c2d649b3814a028496a49b1866616c24d6d3af0b6126a6335846722b526964138d6b061a21424d0c8df0ce926766b087e4933322542d0498381fe0d8c2ee898287e730fc8c840b387e602ca4c8c101209601fa4bfcc331af232ec021497788da14ba4abcd4d0b9d253e55385d7158108964c6897d0f4226020b4c22502d1065e4248196929b1b144a3c7930f2214da4a2cabf154a456433c88111565250e30e861908b218b42d04925a492173a491c6b30c8124765578c6314f1244e37988a6921b29342c18a4e92070ddc01848fb8d2214da477c7950a6d23ae30f853691cf412420d4005800a3bf200cc019000a4f0230dc019000a186a470c019000a2cca426c0051099235600280191f51052e00280190295231600c80051249230e0028019160d22de00c89129167001449148b1800a006479b48a5803200145f445f7803200142fb489b800a006447342558032001412a4891803200147c94039800a00e200dc019000a006a447c0052409223600293029113001497a488580323222441c0051d891a7e002869e91030064910487f800a006464a487d800a247243dc005205d1a0600280190d01131600c84c490e30064653486f800a0064447486d800a00648b944d3800a0064269486b80320014724486980323f3a432c019000a406a431c0052049218600c800518b1213e00c8f6a9073001400c8afa900b00640028c2488b3006422c47fd800a00647d547d780323d1a10bc019000a085a3e7c005107104de00281368f93006400289ea8f8f00144f3477f80323b2a3bec0191d4d1db6002888c8ed3001400c8ef08ecf006400289028ebb006400289de8eb7001400c8e628e9b00147b3474580320014713472d803225da383c0191c95004600c80108de7006443546d18032219235fc019000a38da359c01910d11a4600c88628ceb00640028af08c83006400288888c3f001400c88848c23006400288708bfb0064002887e8127006400280928b77001443745b7800a2202036c00500d91686002887c8ad700145824537800a31b225fc00513b512ee002801910f512e62d2871e884f156436043f58f160fd220bc06507eb2b2c15cca9725ca3b5438d42858f12149c8ae42778bf24b8a12cc34b275a0d1a113cab5152e15f476a8596843b3d2c7bb41df965e399c61393ac833f1dbc26d416b9fa647da01dc5e7007504ee4248e108117218411c40418d7e0ce201fc0190a2e34cc4ab403d800a2eb480c9024807715dc6848c4b006b1a8c3538042804b07b45ec4019807600941a8808b043a27242dd89cd006a270400c899906b226749c4809d04b626f4051849706ba067a00cc03b0032022c01e8041222a357c8b889b1059e251c4da85830b8100ee0128351011608744e48035138226841aa82591339009601d808b0a6e26c42dd89cd043a272401a89c12006009201dc03b050a26e201dc08b003200d44e08d0f0276267401f803b04ee0bf404585bb139a08744e48035138200943aa87b51b0104ee494808a81b708d45fc8724811726a406d816b1372217c00c803b007a01040ef89b1097e12f42e085c30aba110c2c18677136a193c2d8808b0dee03644cc81d50275077e4d480db02d626e442f8019006a27042eb81df03ca1a9c37a80810b9e17347a58665023a073424f830d083e11c409190a91caa16ba0efc9a901b605ac4dc822703be010a113c019006a27040f4c6a32791077e01a89c11352036c0b589b917ae1d5c4ce8d790032175c46e855d0aea077c36c85a91fea3c120efc21d139226f401f803b0082109c13a8719097505ae4de821d1392006414289b10076010425f855d097a110c01f81df02d60fd44ce8719218607a44cc91291341077e2dd89cd006a27043da819f8f16)))) (q (q (q (ReplayFast.packedGroup 6 0x21b2429d14713d520063158e8f01751fd637e8bf105ca27823a9d3a71da11c1e80181488dcf34cc36688210e0e146c43144e18936435a006c74b0fc10006006800109c11b5636a86350c6225a42b546d592e22a2c321856a8bd302dc1d043af86ae039c6608c1706620c4c34883af0a6d12d625a86310c8a25c44a344b592d212d454544af8bbe12ba13cca4b15ca2a22014c029005a09e2295c3591db1142e0f68363076e0f6c42f841c895f12643aa90e684a332e466341d783ae12ba07cc5770bd6214c33186fb01f220248f585ad03d641ac03f850b135106de2bb85eb23f24d440db86f9061a07941288042898f13a43178614876b0d7c2ba856f0cb24f2a0fcc85503f20ed40f6836926c50ed60fc83b50c4a21543cf882916ae131c187837f0fce108c2ae81d50da9131e02281f9076a1e7c26385e90a560dd44fe91711b0d17a6022882903f20ed43cf84c70c4a19ac936852b06ea0ce406c8599270615f43d08ab08a5720a4004880d23590ed63cf8829078e2dac1de8d270a56199c8d68cf516ae0c3c5cd41f9808a21543cf88290bd21e844138b6b03f20c3c6c987e724c215742ba8ab116ae0ed433e91068bd321542f490ff03f321544148827078e0ef469391ad17362d5c0f681f91d9917a60228f5710aa1e7c414830f18fe0f1c5b583bd1a4e1f8c8d687e724c21d8c18885750a522abc6a88b570bd22a443f985a90b06177455043b5808a20a45ab88550f3e1b9c919830f076a0f4c3f19261170a2ac2373c85504ce209c1e383bd1a4e076c8d646219d9a2762112c7ed232e165c2cc8c9f089a27e43868709159d07e63cf81f91ad21b9c6b241f98bc617e42f881ed008a3d5c4148855044a1e7c4ec850d0aea209c675935719ea1bdc1d183bd24c2349c1878677235a2efc919831106aa382c6a4832b1c1a07e48cb923b0e1627e22fac30f23c517c60f686630bde02048f590a30b5917a642a87f50b1e1b0c3cf8829104e0f1c1de8d27235a00241888d930ec649846a893830fe5131e42a926125da131a2f0c85f175d12d631b8946886f43348e7437d94ae039c51243658d1a1bf43fe894b23b640c430a84851341041640b8a24801710dc0058859096a0414005843710b20df4655912d0b1e17a42f085f506ca1dac59781df219917a621b8b950015041621b800b10b2041405080a5001610dc42c837d1956163c1b2928b025243320f1c1a30df5056e0f1811b02b517962f28042886f10dc3a985f1015e18c43108148886f1d4c05786310afa17c42f4843714a51d4e2f88b2a8c4333b45a545f18ebe4a5400545e99fca002a2d5c16101d61bcc44b459d805e00ac2ce44e19382115a253c4a10917448c2ea42b980461292005cb9d17562f8400580090571002e00580710b1e3c943a9928d015e19f45f0885b06d618ec36781d52282122c3b58bb91ccd122e2c78f250ea64a340578e2b19350e1633e88310a2e338430b81b511890e0e3da814882ff1e5c29b40bf817e05fc0b3437193360e8215ccb73081d0936073861a80173e8c42d800b049a0dc453d8a9d13e20ae43a985ab1c2d0dc600583831686188215cc2b91575002e0058a510b1e34e475b928d015e2d242be915686df2204484400b9756016450f8a7b0016129a15cca9d13e232fa113c3ad0eb504162f08bd2815b041451840ab808a00c67d18030812b0904991403180620dc405589c3012a17a408f8e9d15da39941a592631965025604a82b90be22a5c542822715c22a9c0568cbf1c2e2b4c23c934281571384569803105722a142f88a97044e0e14560932d197e200455340318be22eac02c803101564aba018ceb7044e0ae401885f1152e2b4c5d58acb06ca3b542be86fd091502562f88a97044e0ae4018857d17563b5456592e5012a0dbc957836509150dbe2f88a97044e0ae40188a8506de2b4c5708243154e28341fad08114e10dbe75b85f117562b2c04a8ad923f60fd204ac4e106de089c15c8031150a17c454b8ae115a642e41218aa715c617a408f8e650cee0252571cbab044e2b8c52d85f1152e0ae4018857d1daa3c9c5144ae3941a29c415c81c6941b089c15c8387103525ee54b8a0f1ab50ae62f88bab159628344bd91fb102a0ae2506cb790be317c400b8ac09417205c53845f18be234ec55345f1a7522b4c11383ff14522b844c485b50d0630142f8912517c21ff45214a0597aa2812504c8690e35281630f8e289407115438d4a0180da243a04bc5550696074404b48458d2620d2113c22710891dae1028264844f1dac2378811015e089c8ba8aa70b0621143a98414844f089c2ed918a844f2eac408846f141e089a4fec07f2152068c19c49f193e22fb24fcc0e101d223ea4facce90f1127c640a880f1bfd240e40c8dfe87d70fac925489d8372231228ec49b1b15133e07e84ce89e334dc24c86b120b100463f78313062a1c6c0089032899f0dfc98e449785fe0ea62db88ce874b2274320432f892e15b4271428f80aa0db4197804304ae0a3c03f846709ca14ac2d4438982361472197c05506da0cbc03f84cf08ba0a3c12991a509e10a3e14782cb05210cbe233856709c909ce08f8bbf1536042c13985be84d30dd455a8ab7015e07b4545914104d229e44e184511f3a44dc54d8bbf0c4a166c06c82010216046c2df80430cee15bc6ea426983da) (ReplayFast.packedGroup 6 0x2aac312864507ee3e7455b8a9b1d221aa406083b5242a3bdc33b8af10c2220b465f8f8e831303c422e818919720a3a22ecbbf0212179c24a8aec851f03c45458189043b264c2cc418981e220743128025141d03c61af80af1bea03c40c48a1d0e8a45c45be898307e60e8c2f9846d25c220820c4c0f1155628dc0c48a79043a083422e90a91ffa0364147445d815e2acc01b80f1155628dc0c48a79009a0874106827506b637cc28682d712e20b0424b435b966e11ca10ec04d015e2acc01b835f12e20cdc5f3833b23220e8c53280d90a1a2084863814302161b2c3638bf71dae2adc2218831105a3e4443f872515590626078835f03120cdc19d91910746119c41086251ebe087404d8725029213fc8ad421d95362aac1af8be714ca1b148c8850d025609640f88971048209845578725155a1e5c5f886fd0a6e1684242888517ca1aca0c4c1891ffa0e8c854882108ce323a0c4c0f115560d7c0c482050a322adc1a383d30cb22ef44188a9b0cee446a0c4c33306be37d404d8189038335fc1f9418988ba03c40958aad04721e2c1658ab102f2123c6c5417986be196420c925d0382473a078c35f1bea28dc0bc8f5b1ffa0cdc50e805701b208340c491a700fe026c165821d051e29e422e83b522fe137407893ca851f02bc559835f12b508760578ab306be00dc2f58a79009a430c120915f027d06261068a1d0d8600dc0578ab312e2143410e85eb031229e40268df3027e2cdc0a182bf035a07742dd88ae843b19841068a1d06be02bc559895b178e29e20bcc35f146e0e8c1e190a91e9614340bc8a1d043a03640c485a908ce29e42868189006e01340a181d501010626361858f006e175c2f58a9b14f201340a1813f022220840c486471612077210eca1d0a1a3d2c361858f06be00dc0578ab312e20cec10e820d051e17ac53c804d1be6208416086990e990a3e19d89cd0d2905e61e18f4b215207b407f85ef19be16cc23389c2806f0a3c0bc803715160d440578ab310be09a455b8273143a0d6451b83b5061e0d6a25ac09f0cc20ed442f8ecd0de212d41fd8c750d2b2e944da44b5861e1a5420d427383da17bc0408fcc84d3211c0eb4037851e02bc5598269155a00dc1ac805f983628da01bc179051e0d4450e805f006e2394128c9c31f3900de50e828f04d22ab460d858f177e2a6c02f8a7902f207b41478269155a0944532897107ee2adc7488c6f22161aa442f83b5006e187c3088537127a0eac4108625096a1bdc33b8cbf0f5e20b201bc0af249a145c55786770e96485494f803680bf0a3c0bc8269155a0d4402f8c39153607b42c7802504e618948f6820084d305e414780af156609a41ac885f076a075c55b8a37061e05e442f828f06a20d6e3f381178f3e045a134c81d0b1e05e41478a1d06b60fdc42f826886b728742c78179051e0c741a8826711ca011c1ad8a9b177e29e44698451195e48043cb86d484a30a3c0bc825106a20edc1ed885f183d09460578ab3146e0d642858a1c82f30a3c1a880af15662aac1288a3706b228740bc874515161c4c409907f156e37fc73f8a9a8e2705e4556828f04a202bc5598a3706b21d145458351103a283c555908d163a114453c871308961e540a48797143a25c453286c50a6e22040f88bc3177e400c61b4745955a2874555897123fa03fc8b88d5f238a299485482050a1a14643648ab71bfe34cc3cb8db90a2e1d120bcc0af1566094451b8359143a2aac1478179074642a48458a8b01fe11b446b4179851e02bc5598251146e0d6450e8aab06a2207419c833726b245c406c822d07e62a2c020846302f22cb661b811f02122b948788de70ba9133e65c833684a30a3c5968aad0466133c40e8a0f04a12cb63ca87971556133c545878b15622074507828f06a225c441083a3163a1c4c2288a79008e3c4486a8aaf156e31a4832938b140a325c4614b1d8b2e167c06c929902f9235e82685b0899f133c1478c1b155a2aac3ca8267063a25c409591fd06b6299446b86c50f2e16ea267c28f18362ab43c58ab121aa2adc2679166913b365492144cf955625c43c586c50f2e2ac46dc8f11155e0e2637e906511850a3e1a880af1566293c1aa8357146e287458e8b2d149e22740f0c5f3099e07842f9876f051d07860f08388913b2cbc5558a79000e299483f8a9b10262adc6ff8bbd19c235d428b889c963b02bc5598357143a0d4458e907f16452cce01a8f9e963b02bc5598355146e2cb458e8b2f955e258c5914b2d815e2acc1aa8a3706ae28749da83db1647001c5324b1d953602bc5598355146e20745558a0f163a2ac441092a907462adc187884927292c766769166960f0e1c6b14b01831621ea110c6f3115d030616289710b76225c2b5890b0a6e3154361881d0af6088458087110f161c542cd90fd0fe607dc060888f0d222bcc5838aaf0f6a005453c8b1b8eaa15dc5c84b07968e2c1624284f589ea10e2110c2c50b6e22d4002822103ee1c348494b0192e20b1438c85b7000a22d411081f719fd2bee38486b295eb2ab44088acc95e7166c90080ea95e32edc9c688ea95c70e8496882ae941b0f8c20f49eb87a60f941f1882f0f3e40fa4e0d38b03fe231201fd38b007d26a61878523013d2166187841b16ea364c0e18d788f673c64049893b0f66120c39987f303fa006c4f04135826a)) (q (ReplayFast.packedGroup 6 0x7945cc86f681f30254527813314f224a451b857710be075c413930107460ef450e80f914ca3af454541d7826629e44948a370aee217c31286631ad22a2c1e4830d0fd61d845568095149e08640578ab306aa4df463093b7143904ce04a8a4f02662ab413a8ab507062abc37e81d7146e08641b88663164e2a2a1b8c095149e04cc55681d7146e086413a8ab50762217c41383a3077a352453241d7826609d455a83b1155a0e0c55786fd10be045c3cf8095149e075c41383a3077a29941b88311276a0cac61080d90ee2208c54d41d7812a293c312866303ae2a2c50e83e988a247921b8c13304ea2ad41d88aad10be045c04a8a4f0cb21ee42ac8ab106e2209c1fd83408763217c04a8a4f015e2acc1aa8357146e28749da81ed03ae19649af83408707045c04a8a4f015e2acc6bc838306aa0d5c51b8a1d07ca4ed21c1c1170f6a2ac40998275156a2ab442f8095149e0dc441389d907460ef42ba8a652162384c51b437192e218943318d6915160adc228939d0f1a134a1a0c85f1b8e276213acaad022e1e7c3618275156e20b41a08383155d0d0641781bd0dfa2484634906510dd09d608b87bd0f6e2abc1b88ab0826709d45588133156a201c55b83b106822aba1eec30f07d10d0608b879f012a293c0578ab31846466448a8a9b08f20d041ab93bb14390d061208095149e045c9dd8a1d07ba042c1a08c41146e013409f80d910461dc21a0c85f05f219641a080350a9a17349c0882707f61bda1eec5d5069e0be401a43b1812a293c4068a650622217c08b80af156617ec76880851af228dc1068355065a376c3b8413384ea2ac442f81170f3e025452786c312e20dc455787bd0e962f5c55b81a903ca20b433b80070f2629941ef81330dee1fac312830f061a208451b8f4b0f220e8c1d88a8b0ad6107445581dd1fb20da450e43718e0a045c3cf8095149e1b0c0038a65184646643978481160e20b441781bd05c621ba13ac095048b293c4048406822f02545278245156a045c1ee8ab0822f0dc4557811704ea11742f08a37048a2ad442f8095149e001c532847f156e20fc9b391f90dc61a1223fc7a50e0a419485a8d9b037a23121b8c11704ea11742f08245156a217c04a8a4f0e962f5c3f087e30aea0c3403f800714ca05b41b88ed088bb091455a8149012a293c1228407956a0f760039166861303541a74275848a2ad404a8a4f04ea15d48248b2284eb0e8c1228ab5006e217c08b8095149e1b0c4b887e10fce0c3c2088307146e4d9c55b8821000e189453286f7209219dc01a850d153609d455682190f2e3bac1988dc30e3616543a64275906225c43b0874b14f22abc48e8d751e6a2ffc24187ed0b0e06e425f8732848b217c08b82ed048a2ab46758baf0ec21d2c53c827516d620942ba87e70816104418386fb006a2a6c5578677139e17bc5df8c62848b045c184824501820c2642f80af1566025452783a3077a2dac53285750fce0c3c7b78a3685db217c13a8b6b0cce15d437b84110fcd09d606082458aea217c67589d90fbe3eb2060c85f018108767ae8ab483af215c33186691ad2199c1e48308822f045c23f412f87ba3e8208bc11705da0254527856f0fbe010c67583df16462ad208bc3f9080e025452783db14ca03040038ab481833364413409590be02540eb8ab6812b125c1da8095061e045c8bf4095892e00dc1da86c3146e03c40c48a8b143a015c04a8aaf01822ab410e8a9b177e40c4748910b04ea29e43b08245025e3a942cd412f81b204bc7fe9089215211e43b2846904ed0916122861f115207740a180d909a23ff213ac04d0906006c122c7ad1efa20ba10ec49701e20d7c0c480c1155a02a404a8aaf1516287451b80af156600dc361897108ba26f453c8d4b1fc61094026821d041a042c13a938f12b6050412280dd035e08840ee40c1812a2abc24b80f10312287451b86c30f2e252c060845d0bce29e2060ca8b12e22a6c5df903122162bc204ac49701e22a2c0c48a1d146e00dc18e86c312e2025455685e714f2117454d8bbf2062442c9c680c11dee1e5c57845e781e22a2c0c48a1d146e25c4228821d0f2a166c900801501ba242448588690ad60b1438d4095892e062450e8a37015e2acc1af874b0e4208342f38a79012a430a2f3c35f13d635fc9e5459187ca4f2a29fc30f06e6106a08bc373022d13ee3ca856a892f2ad43068ab508e6215c1e38827202e35a4165822f04524d741af83b5219a35943f5834b0e723f8a239c60d046a4d6a22ec45d0bbe0f8c32c80351a6911761da84af155e0d7c1a38b83051e4f2c120812714ca01f41378473156216d4361845d216a366c5e483d70a7e21ba239c7bb227245fc27d82eb0085117692684af155d0cfe40e89711556283c373428f902e071a10ec0af15660a3c10e83e7156d08761e9804d006e08740dd8830851f0d7c1a38b830482042c86190c7041a03642c88cb9067d087602680af156616042bf87f1006e25c41e983db178a20bc5328f2b1d86190426286b31be607cc295418981e206243f68bbf0d92047c57282411bb62fdc1e98ab7106219dc2ea90db08f21ccc557418981e22a2c147821d051e06244e180af01e20d7c40e8625141e07b41fb8f9d156e217c1da9215122e1072147c0af006e03c4545818914f231bc51b89c3063a25c41d1908d1042) (ReplayFast.packedGroup 6 0x250c3148618892f267c4dc8fe288bb202c01b42c9840e0b220a7c14f24b9109e2938788876714942d8435d902e20345f68030867f2aec3ff8a9085d7103c53742cd80e22b7a122c4ef09d223ea10ec34b12923f8a0fdc56b19cd045e3e38315022d062612581fb001e31da057c3631cb64d649a940958fda1c5c2cd408f8b42224444a8af280bf0c54359403780be293c10e8ab5000e358c10e8ab5048a2ac402f8a4f015e02540c48aaf059a001c5328829006e1ea428b882f1bfe0f4c840878b155a1d2c4bf8c13024e35dc09280d70b9e12e46a94037812a2aac10e8ab5006e0624557805f149e09146de897115621e443c9806d121e16dc46785a1117615ac0038a6505fe0bac0d4808f0d1206bc41886d30372258c2b18a370f163a5c55684b30e96170c4bf8a9a85d70bf4343867485ab1a24671882c848b017c12242cd83122abc16a82cd156d0b5616a82eb03a202540c48aaf00be293c41486b7067e299468081da867f025410e82eb035219dc55a805f149e2aac4b8881715620bf625d882c85ab017c527821d156a001c53282d500be293c10e8ab5012a001c5328aad05d606a433b8aab12e21e543cb8dbd0a6e205c24b42eb8cee025417e8ab70d7a14c41758aad0312025410e8ab500be293c5558971106220b417387970f2a36f42db893b0f161eba175c09505fa1af42ac82eb03122abc2508e6885fb06241668aae85d702540c48aaf059a1ada10ec189155e201c02f8095101a440410e4185830a0caa147c36704b644fa10ec00914c906260c48ab5101a087213ec6fd164e0864228827d009e0d5c7938c73003109f637e8b270426086c22884c1097a146c23e84d313f218f400c859a843b062455a880703122ad402f8a4f14ca0c4404a8aab156e08744048ab10f421c143f9872f1b3649346dc8ce11392443210ec05f14ca062455a8809156202545558705156e00249dc87a11926245485a924d1b72099c3b389e103f611f446f8c768313017c5278b2310262adc04a8aab19c20e1c0c48689102e2ac485a8c93042b0b8c46241c78f221e4c2b5418990262adc6cd89ec8207145c4e040f1858e2364484892b076601a40c581870f36167c228821480bf071c1668ab7043a2ad40818ab1063a02540578f1101e2062419f86771bfe400c02f860905fa17320e3c35f043a2ad418e8095155625c4557827d15360a3c55b8dff08ba3c5c19f86e70a2e0f4c078863f18362ab443f8a65118a0edc0e381a924ba2f7a147c10318cd09f60818ab104fa203c55b427d80be2abc1af821d156a09f41e983db07c629942138aad183603c40c4876b1a9509f610e8ab5155e02545558ce100be0d7c4b88ae5051e29943628db9080e2ab460d80f11a961dac54580a505d642340bc421d8206387208ac0bd0da1040e3ba811521fa02540818a9b15560f1c42a8807104e2adc6ff8625177a1b3c1e981d51769045608a821d022a2adc28c8241059a2abc1f3835f020602548cc879f1836065c0c4827c822b0254081831d1556380408a8ab5067e306c0784115820602545558e0115364aa44168aaf0f3e1d2c042873f177e11e408a41c7876e207404a837523fa0ce45458a0f23d9040e02f8241038e11e417e8103155d0bf61af84a1093e09841318dc521bd071e3ba81c706ba0bf4268441986be2b945c18419024e4972268c2cd10350bf604a805f04b628dc130824110aa183417e8a1d021233543df8d871cd208e217ec60d041a0f1c1af8095015e2acc095835904e20bf44c7435d955e017c120835f012a0d746499199156e1e7c424819707934024063435d823e2b945fb83d3216a2ada02fc35f0a322adc1d8865907a60d2c417879f00be2ac485a8aaf0942448a02fc519156e025455583b107a60d7c7c286c9106219dc5328db90cb244241a5835d155e0f244048ab5084e2ab402f835f012a02bc13380f10b9a02a4304810708be14721e4c531143a11e424d8495020e29e40f883c9151602a455683350fe90d76250835c892f2ac4432882c88bb02545558bbd1535109e04a8aab12e220c434486870d8a101a1e4c3c9155e02545558971101e202440b8ab7156a299412286c51b7233842038aad045a2fea203c79711850f261668095156e0f241e9882f10621e7c6ff90f119450f264048817156a29940038261149e0ec61af8346859b27a404a8807156a0b345278807156a0ec441e8a9b0cee0f9c5c1902b021603c476f8a8a87630f9c87243af837206f476f42f18f6a36bc2a082f1102e0e0e3578ed086e31e3c3c6853685ab204c55b42758a36147c76b41d78aee211c4a941b785aa26d2099c5770ec21fa208bc5870fe503e61b48b86812b06dc31280f9156a04cc53c89290aee217c04a8a4f000e299408b81d71e960c343f5876116e5045e0998a790aee045c3cf90f70bf24f1c33b882d156d075e54580af156628dc1aa8577143a015c3b88c610b3e1fc45df84431982177c27282190ec22ab20dbc1d7155e04cc53c857710be4c0407c8ab5125228dc08b8095149e001c532837104ea06dc0af8fbf03ca109a13aca1d012a293c3b8827486e304cc53c857710be045c3cf85df160e2e643784275815e2acc5458095149e0d5408b879f12e22a6c5df89d31952259c3218645021e22c41d741d7826629e42bb885f022e1e7c3de8d79156e))) (q (q (ReplayFast.packedGroup 6 0x2a1472b8319062e1f14021826321223c141a783631c051f1625e85831312028496e8a29009a322c34885370f462b0433c839a8f47211c9b341d7954e1ef425e8de908f2075c41b8ac08e6f033c3de87fb1cd21d2c65d82610e3e010c21d812117ed16fe2aa90e4894f2f0c18c839b1e6a091426040b381661f3441e84a686ef2384514430b954e385c54b42d18e0a1e8c5ae42b58ec60c2c11587e3056a08c416842b585e60ad2067c4bd019e203c52b893110920f9c528880714b613a45af814907460ddc4588a550e0a1b3c33b85be8d9f0f9c92f819700861e7c09380750e6e17522dfc84907ce1b34367855d03aa47e4921841f018e010c186819700ea4e9c82d437794a2257452680b11001033e1f3884b126221042df80a10d56033c1bb812700ea3d04011826486ef212c1f385bf01424d9c3cf863f1bb6033c52a81e50d56201c52d8813101e295c5268377184629222dfc84b07ce24c44098a47101e295c4ae84bd03be010c52682d324be1f1418385830cee4e6c50985430b7e16f408784791e0a295459e83170f8d21061b3830f19a62104210493187ce21244078a5712ba12f405287c3125a15149b38677149a201c5288a5b1003160c3c88800925b1f0c0cb492b863a0d5c3db80071451025e08f8aed012e399248ec31106550bd636482f515c922ce01188b280070c4c00148598eae216240dc6831cfd1d3e3f790048d8315f47ba40878e9e021a305c60b0d8119c630586708d7b182c40d46b78c161af2339c60b0ce519be305866e8d63182c99c40218c160082283c60b0a0d05d630586b6806f05d401b417182e200da280c501006d195e32b80368cb7196c01b44fd89fa00da356c6b1006d1a8635080368d3b1a7401b469b8d3600da32ac655006d194e32980368ca3194401b464f8c9e00da282c505006d1a7e356803689f313e401b402980521a7a459c36316590a0e00782828007000c459485986e62162486c02313b91f5640387d491f7182c4bd42278756089a25ac373096913c62788ea8857b1d5415e43fd87fa300a472c5812195238697986c691b30da46b348d7a5021b1a469c85526bd23462ee8940916320f485d48a98ec64be2263c57d098d227e1ac8aee912300ac4fc488f86c630da13bc27709b5018e03188e0871f1dbc1c746e98dd24e0243fc26921a910f621e8c0a90bb00b4458485b90ae4d8a428c02f1121208e016888e903300d48e340f98cb203e2197c755065d20564248ae890230d7c8e742098f7e0822405c5eb267d1ffe3b792e68ff71ef46d747e98cd624c23dbd24505d51e6e21d914e8ee7234438940779af201da311c623006d0e962418b031eaa1eac3d683a48ee3201c52e43ef87de0d221b6cf9f006a095c1b644c98baa152426484a486db047c1b6834a8ebf0c1c3f2474d868e0d7c1b380088017002c7ab4745801625123a1c00b1aa5016e005805a8e57002c395473f801635b239ec00b25f5135600584d48e73002c90a4717801624b204cc00b0131197e005865e8bff002c2ff471380162902379c00b157d1b5600589848c07002c30146cb80162b5a363c00b15b91a660058a828c0f002c303469580162a92302c00b0c09182600586088c8f002c54a463f80162962314c00b144d17b60058ad08bcf002c56445e180161dca2edc83307c624e22b8c67d0975158e0938c308a9b206401b4531902e0baa292c02f12d232bc4b644e994b618ac52844d18de6227a0b3c1670c31125e3ca80ba88df187c3cb81610a6d0dde414857706ee1be431285eb268a11bc5368a571526289424b89a688df11bc4ae8a55148e284c5268a4b167a32a418c831701ca274c4f3446f88de28546308a6088df125c188846e892f0d5449488d088df2cf43a1440f902200dc33b80c71c0e2a9a1ffc00b22dd0f862b884de8703184449e4377908e1bda1b5caa722ca16f2155c2ab07da46ea0efc9970a8a01c63e28042808b1a941b3830f07ce317c92f8545108100c62cb859901ca224200bc3d31775002e00580450062005c69c8b2a8017002c00b83e11d6e0dac038803713ee011401889f1063a077c55d897d06cb18ac37341df8016005c1f0836b00e227dc022803113e20c740ef896d153a465437341df86d601c401b887906c9002e00581df002e0c744b48a8d008a3adc018928d16920dac03890290dcd0dae00b8045006234e442141df802e3adc0ef801717c2475c94e8377043a1d7c86641df802e475c42e8fd106ee25240ef435d8746082a00bd3a9002d082e4288826802f216c00b836b0ff5005e00b8811251a2f841ae840f06d6082c327800886d7005c9468be110220d7420785ed0011082e00b8c0d2519005e5d580450062210c00b86c306ba4ac420740ab823e335474685551641005e005820b002e34ec5464017802e002c1ae840f0156001c525420b806e0d941c0846f00e20dac526890d0d1a082a1c0ca5106d70d74207800701550d961b28fa314ea002e00580aa86cb2f341b28a770bb6462c1b28a7700e20f8442d835d081e292400b836514ee2e5c1c081da86cb0d945e6801714f50d965e6804527520ffc5f08a310b6a29fc018896506d61b0c1ae840f142e2eac53e8f250e7a052403887750012125c40a8259040a00dc8c885830c5614341b244c190d612e225ec811006d12ee40a80368973) (ReplayFast.packedGroup 6 0x2486e835f1be9183e60d85f3800e18fa07bcd0f12e61d2c61585f3061e22a461780f70c1e35cc575460f8e9630bc61988db2622010a2f9ced105d620a42f9822d001117ce3a58c2b12e60bac4148009013645b220cc14b0bce088c4b9874b04573b448248c2b083230cc09782070be625fa103ced10e9608ac1038c4700fe05b41d045f38142049416483a08b7f35e43af90de8833343c4b9874b18564124768874b07b626cc48682c9074204940b78d7925aa01fc73485491339088e36582230a9909263828c9323b609240c44223844617b21bcc14b0bce0de422e86f31cf21b2a1e6c8790d290de604285ec86071d4444342239cf21bca07ac54d05d502be33e854c80832034363400d8296179c00680f504460bac02086c70c8e1bcc31d83110c7e0da4950404185d60c4431f83690c8e1bcc1e38c6b0c1a02bc1bc80d9045a010423188b30d2a386c22e42238a9a203407a8647001a04ac36a861b0d8d03d600687f10296179c37986cb0daa088c1e6830323fa18fc189831521021d1440686c70f2618ac07a43cd8446052c2f3800d0a9a0c0e175831106d218fc7ad80ff1359088e00682230cae15341758fcd062218fa111c00d0fe2052c2f3822305d60c441b4863f1bea2df44c185f321ba1a543a286990e96318c2f642238c4a00343f886cb0daa47f431f8313062a42043a2880d0d8e1e4c07a419b8cfa1b9a06dc5730eb1003636583cd0d8e1e4c3f886f30daa003431280db0c7e0c44189831505d6204c2a6819b0599036e00683cd0296179c365831d06be0c0c06d8df521ba27f420c874b0cae0b342f686bd04463e12181c6250d8e1fc43f78ddf0c8d00361e686c70296179c37983030c7e00341d183c321520f1426b908b0c8d135e23689b117f9106660d835f109202cc28c900904ca1dac5fe80a886071b2c36387930fe21bcc36a831106260c5417588130a9a0b34315819b8cfa03d607a82450c2903d63fb86c6801b0f34363814b0bce1b2c1af8ffd066e08b420c9009001a03d48fb83030782066c99086bc86070fcc6bf84631fa63ca426a81270b920c0a07ac35f17d62fdc35e400d98360d7c36a854d05d60c6418b80f507e613048fb809b102208742b487bf001913066bf84631fa613f479484d512e611042e48fe28833052c2f3835f066e08b47fe83cd0d8e1b2c36a884908321af41758319062e130407ac17b01ea251c212869089830d7c19b8ffd0de60fcc26086470c762c52260c22d0136437427e87db113110667fe835f07b62fac1e091f707e6118c7e98d7f0e3e13543ee8418879b052c2f3880d05d60c4431f83c718fe08ce3068235046608b4635835f079a0f3c4fe8fd30a5a47dc38f874b0439052e38883ff02961f121cdd0810c510e56432882e853308ec3e08cba84771ab434f804283df21541e3860d18d6117442c8827034619bc03e8239190a1b248f341638afa11720a5c71107fe1b2c37f878f02961e340b18fc708b905d61a9862882c7058c36541658c7a38ca0b1c6ff062218fc3f886d510aa0f1c413865f08ba18942df414b8e6e1c441ff86cb0c8e215440682eb0296209c6b5830d02c60c440b241638e22191c1ff88550d961cdc0a588271ad60c340b181658c7e45c41af820a82c71c441ff88550d961cdc0ba814b104e1894323880d05d6117432f82cd0f1e1e3436a81ef0f4621544138d6b061a19ac22e86cb0dfe058c3ab92a30fe6180447541638daa203417583a70b420c7442a88271ad60c3422e86cb059a1bfc0b1845d053211643f941638d96058c2768b1882c71b5429b82eb0d961c443ad839f02ca058c30f82d3047607c41228b1883df21544138d6b061a19ac312880d05d6117432f82cd0f1e1e3436a87a303de1c4c10c832906a24dfc20d41ef859a2d8441a414b901a0bac22e865f059a1e3c3c686f30daa0e8c1e3863f0622052c3d3877b073a0e5c0b0875a82970c44166878f0dfe1b5441a83d507ae135c0b0839502961e1a0bac71107fe191c40682eb08ba197c3658737059a1e3c37f86f30daa002c0ba81ef07460f1c31f8311106a0f541eb84c10736052c3c383950c3913063c7878d0dfe1b5426b86130c1e130226bc39d0f020a6425c41ef901a215438886cb104e19b46b5866b061a07bc05180a126ea19745f788e90af21f4c3b784d70b5e23644088e55047507be42a88271ad60c34336880d05d6117437f87111096374447081ef041632441b3863f0bc20c4488d87f311d7160c34a48e1a2e23a3431f8e5f0d29212e42a88271ad60c34336883d8cb244f20bac71107fe191c22e88550e6e05d44138d6b061a152c0e286b682eb1c441ff864708ba1cdc0ba885516d61fa441e86b70142073c9ba81d110963d3c6c9484b8bc22fbc2058348907b152c2b48559061e178420947cd88b216823e2c80d05d513063c386150532162426047a38f4e1ea43bc861902c6058447547378e22201c1ff45bf879213bc30a44a7890a385a1e4c7f312220c5c435426381ba21420ebc4b1032e0d7c4248269079102ce0eb883d016643920ebc813100e203c1f381d704c61f342df8e6884c71f3405284bd02922b2c97286bb0f462b644c48a71154e1e3c3c68a851582160c72b8679094d075e067880f100e0f9c8708813097a1cdc0a48acb25ca1ef456c8a71154e290c3c7878d03ae)) (q (ReplayFast.packedGroup 6 0x7946bc43d98602003442f9049077219841ec801e8dc7196442f82ed16d633443e8857506820abc20683468dbf001c363466b900e204c1348559869e1b1a1eec00d0ab2204c13483dd05d515662c78695060200342ac863f078e0ed485483ff0cd61aae42f86f70e72104467d466b859a217c328852d0d1a340c1528c4f0fc20c1c3e84559859a1a54180800d1c160bac82485590c52007c3128c648ab315d442f80f903da2da42f686f70d32090c3284301801a0c041ff872b0ab117ce46986588b8f196420f455990be156401a83e3060e334c2f989d9104e15d43f588dd055e17841a385df081a3bfa2acc807101a0bac22e885f0d2a160c2ac86590c1607945da83dc8ab32034175856f0ab233649ab83dd9c1618fa180c00d060215841ee81f1900e217c01a83e3060e17cc4ec88270aea07c415785c7068e103476645f38dba209420f456190be15dc3b08d7f0fd615844ec43dd90be117434a8583100e19dc1528ceb05d21c7c39086591082182c8dc81e526ea328436f4301801a1b1c180881304d20d3e2f982ea86030034363834f0ec21d2c2f683dd07c60c1c449885f06021b8c15743018d8e0d3c3b0874b0bda0f74335800d0d360f8c18388930c520ec431f86ab0c4a0c0475c864686031a6c18086bc8cd70b3433586990d961c143accc210d290f7634c800d26a200d4166869507ba010c43c869c87bb21e4350434f801a217c17486590d8e0d3c1ee8043060e224c3f586e3876a1b64355c63f003e152600382ea87bb17b442f86ab0d421a9c9ba82cd0d2a144c1d4c8790d310d3e42f8bd7134607940e78b831aee0d3c1bd8720869f096c4a842a58e960a921a1c85f104e1b1c1758343069e19621a1c2eb10be209c363834300860d3e2b791b707e617ca1a1c85f03ca10741af85f2803f007c2a641f18aea217c1a4834f0816103415781f10ded0bce01983a91f75072e42f83dc803f20341ff800d003e204c42f81cb27121d8c18782c999a62fba0e5d0490aea2034069863f0d8e217c31481cb054e0abc01a86f10bae420c32342af860e0bdc3f342a7a09215d41ed885f1f0a0d3c2068ecd0b8e1bda0e5d0490aea204c166885f0d2a160c34681cb060e237462782a58bda1d8418441cb81a618fc314871306a641242ba881310be0a9437b81d503ca103420881cb02522faa152d04907b6217c0f8840b17d6273c0e782a18e962f5a0f8c575189e1f9c2a5874b0fa1008618382f30fcd007e006880d07fe034c31f83db10be18a4365801f083e07ac0f280210d620e8415282a70eb100861ed885f08360d9c1a8841f03ca07ac0ea81cb03e245fc2ba807f05420e8417d802104820d0c37187e30e961d842f686990e0a3264264869483e302944ff82f3069e0e8406ac02101a9072e38983db10be136402187bf1ba209943b0834f0d32042c7c0401f801a20341ff80d30d8e0f6c36586d5061e0c3418381cb02f6223400f8237055e1c8476883a10fbe09948db834f006a02da00fc1cb03d60c1c06983db0daa07c422c875f008605b41d081a70592007c39087250b4a15223afc85f0ade46dc33b8fb5006a15642f686950a260c2663186988397034c31f830f060e0c341ed885f00fe15d4184875907421ac40e5936a8eb318a41648bfd0e4a191c221875181ce2cd2184c237055e3b4439283a104ca118c18440d387b6217c1af83b707822f9c20e841b067208d411681e5060e0abc1d0854d0042034a39bc56f0d3a1bda307c70b0c1d049609281d28d6b15dc67d466f8b32191a335c00d10be052436586d50f3e002c3a58bd70fc61f840d4830d0aea219403f817b128d14263b1885f061e07946278f50887f10fc284460f8e1a22422dfc85f061a0c1c7a5807f26a207ac37a454990be0c343ef8f4b17fa07ac37d44c390be17d43b1830f175e01645f782f705190ae66bf8edb215d088e2be8d3c8297269c31f40af9092151402080c70d6a20ec8fc830703ae15e403d91491079010692f892d008643e4093826505721752006c041059a12f40a586cb015e00342c185890b16088c34a427b9a1a1d8c1878b390e3d088e2f3881305d612f437988070d8e18ac36a8717129a306c34881f103ae249c28c400d8d9600340578b3d0bd903de66a92231d1902be0a585e700820b3407b874b1da21fec3de871f1cd2088c2a480ae844726743f2827b274d03de02082cd063a02ca057c4c31d4501060a585e7044602bc31f8041045a3b42020c14b01ee191c11180af0c7e010430785e710521d2c38f84430cd6197c3a5871f1866353c35e82990cda12643cd8c2d0b7e1ab401b86228cdb4b1c09388108cd7179c3a5871f0886183c7b8845c8cbf32bc34a460f8de618ec313845d0d8d010607b86470de61064020814b0bce088c3a5871f088603dc2cb8646815f1b2c00680f70c1e0bac3238419015d184e33b86ad04761b346bc855d0ebd0a6614c8c12815f1bcc0578612808318ec02046138fe61ddc416460f83b6052c11193890bcd0de63b18c2e84470de411182ea883315f42a643798d96003407b864706f217b47f4845c86f303dc32386f30d961b1c3c885ed0daa338431d8821044e42d207bc8290296179c379837908320bac07b800b0c1e1d8c64e80090d2a260c1af86bd098337d41f9846d0cae421c2d884c11379183e41486c70c1e) (ReplayFast.packedGroup 6 0x204c53843438b5211b44ec43018c4a40843294027a122009a167c7492246328c7828bb284bb3664083422d8d361a8c01a86a70d4a34342eb8f770b523ca460080f719ca097435e8ead045a2712153c0431af23c120d2cb891101034e03e80790ce503063b5872480eb1d2c4bf401f894a300457385af046a41aa006c00d060201d4323801f0cc63d2c1ff830d0182224c06981a5054b3434332866107e6175c2e78b81086a192c1508f32834b003403a8647003e3d2c186866307fe193c34a85830cd60b3434682a501a20b3c39040d3801a01d4323801f1e96198c1ff8d0d0d32193c180885f125a15bc39582cd11d217b42ab8b810799030603a8647001a007c33183ff0cca19841f9863f0d8e0f6c2a4401f80ea191c180800d10be3fe400f80c101a60f8c32c83fb080a15bc387917f07fe154c4bb834281a7003406081e503d6217c03a864706023efc34c80d3100e47ac17682cd08ba35e446085ed0297175c1e640d3801a03040f2885f00ea191c1808fbf07fe0a8406985d70b9a1bc4794856f0949034e069800d0182079403a86470602217c7fc801f05d6052c021830708361b7c1af863e8297034c00683ff0182079415080750c8e0c0442f8ff9003e0bac05286df0c7e0d7c8c7853f1ffa1dac11689d50699034e365800d07fe03040f282a10bda1c1403a86470602217c7df86990822034c378917f0bae1e7c3ac40d38d9600341ff80c103ca0a842f6870510be01d432383011f7e15bc37783d91e5212942e640c180ea191c180800d10be3fe400f8fbf0d961bdc37a8341076a15bc2eb83ff0cb203041ec87050bda1d2c6818ed1121a46e4575837a8183217c37b856f0cb215d420f8307068501d6180800d10be069403a88270d8e030437b83b50ade18fc32c841d06a20da4314801f134e0baa060c1a5001a217c03a882707fe0c040f581e503da007c17582a101820f9c1f18659080a10045f7856f22fe154c36f863f066e22641f940c183d6163c42f80c10c7e0ed429f83f30eee35fc39c40c190be209c36f4075834a163c006885f0d96189403a86531ad2199c334857d061a034c0f686ed0c5203040a5841b06be18fc073866e829707946bc85ed0e0a07b42c783db07c61004175814b0c7e31ac306822f07e6479c3b590cd0695052e2be8e0a81a7003403a8d69061a194c2be81a510be1b2c20f8c9107b6196431f82eb0e56489c2f640d190be1fac6e886ed0b8d01d631281a50b1e0c04006885f07fe01d4395874b17ae19640f29243083a0da41af86290c7e0344632869481a307943a5885f095e049c6098d77185a0dec393407587fe0694180800d10be052c34c82a700ea034406987eb17de1bb450640d3861e0c344e184d71f3a034c31440d18ec6270c7ce862901a20c3426b80d3895618fc06986bc8957420c36340d18ec61c4c34c89c31f3a18a4026858f10be034407383530dbe0bac1ed841f03aa050a068c63f06be324419b822d1ffa1bac06842a78d9617b4382869509560a9c42f819711d20b3443c84d78ca2195403f44ab90be15d42b786ed0cb2107c18687d900fe065c32a887905990a9e3cf8c2082971b1c1ff81a50602003442f85770ec224a428990f70fd618a402b8307054e1a541a786eb095619643e8841d102609a41a8814b05d512ae49485770c4a155c1eec277088632ba1a7c4e30aae12aa153c76110be15dc3f58307125243dc02b851300ea177c2af41a58602003442f83dd054e40741ff84d7034a15dc3b085df0fd6104437c41a5a03a1b1c0d283b907860d3a0d2c1a5203a189403f86510afa1d7c03a877b07b61af23bdc9c31f3a18a42c78c610eed1d7e7cf83670ec624a40e586e380b2372c03f44d7801a407426b83fe854f0f742c78301001a217c371877b054e12bc4bf83e503ca049c68086f7170635dc609857506f63aca153c77b0dc60f74180800d10be01d43af82a71f3e0d9c1878781925201641828bee8ebf0f8c1fc8bee854f1dec1ee800d10be0a9c3f087e30ade0c1c2058027804e010a153c00d0b1e0f7437187770e260c0403a83a326ea1d7c18382f711260a9c3148ebd05d51d7e1ee8301001a010c74f801f0ebd01d642f83e7107e077c92f80450faa1dac03a477b8dc60f741d1858f060200343a587630ec21c4c4e18f9d0c52007c175875f0cb23af43bbc85f0c7e0d7c1da907707620abc3b5475f85d618a438983a310be24b42b791b70dee0fec2068411069245fc5ee85530c463af431f83c70d791b8e1ee8301001a217c1ff85e7078e2dac1a0863f0aea07b437886290bbe039c34c81631dcd0f762c78301001a217c1ee856f0dc61aac39c86f707fe0fec2088b6b1b3a0bb490185530a5d1b8e00683010b1e0f742b786e3125a0b3434a81a50e5617b400587770ebe40741ff47778ade217c6e887e1061e0c342ab807f0ca214b43468277197e1a623afc76118421a62395c00d0ade217c3df8cd90fc21d2c1ff46e38d961cac38286ab09ae17b21eec58f0602003436583d90e561c142f683dd09af06943a58ed1253e4a3a1eec74b10be2f5c0f28ddb0e7d0f6634a83d90af60f721ecc00d0c8e0f641e390a9078a0f0c1ff866109ad0f6632383d905d6003431f86e30cc61b7a371c63f0c8e0f64175800d060219ac37189d90dbd1b8e32c885f0aea452437b82ed0dc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce44138337045e35a492e814f06c5025e403830f10aa440414481f91012203422e8d51012e0a6c716898d14ba2b34515936914e610f43f9878f18e60d9c10583a316d60ca428682130f99025e18785dd06fe0e3c04b8855083610845b588251d5e3d4c29481450fce262c622429b8f8211744068809051244046698367061e215414d867d1a1620c43cf83d3083610841a48b6b079637bc3c2429b861e21545288abb157a287c6df835719260904145820d06ba0ca20fcc289100e0a6c1c781f915862b345438a991c8e11720fcc29b10120a2488081f90ca6199c546465385120a6c880880903f2420422e8d0b15722aec6df86fd1f8d0a6e1449101100e0a6c4048621861e1dbc42a8d9d16d636ac5f7882726ea0be4975429b900e215414d82cd14ba2a6492b8a2b23ca0d5c073862513890a6e22e88090512440440383710536294441c8a52853715f44fb883914f62c5c773428990aa0a6c14486630bae47ac4358c3511810a6e0f6837f0bc6216c31042899252201c42a82890f82297454c8a2b0ea20d5c073865313890a2622e886b06ce44044948809001a354402c830f10aa0a6c5258d85151e2a4c54889cd14c20c4448a8c9308f209042e682890dd208344dc429b944e2034494800d053627543db831106320c5c529895d149229543c6878f0afa245423e86910a6e18cc589429b8afa0d9c6a88b3b05362b145638a531926382c1208f8514d10a6e2be8929061e27e450e857d1c160a6c87749f993f22a02513c57d26d928765248a55164e324c1068241051527564ea8a56941f0c3c42a8bef1e5a0be42ba8b6b1f5a27623a8ca5d1532495c3a88a2a941b07941f28420838b19740e28742940b0c3c1f84a01825e107a4fcc4510eb10fc61b3840907e127de55c8a8f1d0e28824f8c5eb09c903ee1ba81e701f605724f6c46502e127ae1ab900c93d3196401341159d2204543b344e186be027c3378bbb08c219646f384e093cf0bd43b586c893bb19645c349d586ae28924e6ca1906ae292a4e5c21313e527262a188c490d7334c01a47c9a2f61dca3c2cfed024e138402144ed835a1db47f344c786221a34705933b128a3834263870d0f9215ac43584ed0f0a1d9c1cf49c5a48e209a19aca13145a0cd452449b993661c6a480c80d14d119264808319272e1b442258649195d26d6525857b149926ce38c89b19962209a110c57d1b9104fe026889f027e0774087822092272a4459e8a92817f02fc5878912934325145c683248cff3ac457d87f2812b224404a832c8cf719ec33f416582ca098a214c627003b19f42be938b10c200742cb86150a2e23c421489a089a31ed46d7411389a2044a4d7c6fd19c24e743f9877f0ce918e61418211164d007631c801c86e32a349368d0a817f15f405f432586e21e3c37f939d0649268e4d182f504750c963be87f3062a21442cd832522a126b62c0857f0a6e085c47a877d164e0a0a05fc599017e244245bce6b157904b628b857b0d523bb470b87f31c1219d44628319062e045444488b7140a04b436949a38d92047c120921b0ba9265e313898f93822e12017c51f0b2d00b6017802b005a404c4ae4985975a25b24bfce790a9925ee4e5889a92ef113422281a50a6d25c63c6878f0f061df429b4967862a21446cf871a92a708642be86ff0a760c4c18a878f0e36251442849518bc60d8a4a6c7a1167a0c5c18c87a5122a22941eb8844917f32bc3128e528fff1e8434683918fe62f0c41a83d507ae0e423edcaa114461ffc599436395ca0d8c04b429b8f4215f43f9939d0f1e25143ed83151926091445f829b16311f6e4a288db0fb525162be86332509250e551868d247525065488a8910f229d249eca4d14aa49cc6108a4881cb0394500493987ae0f542be853b062e0e4c30e8779072124c63cf851324e124b654986ff151d249e34d8f9e87db3ee41f68b32842b06f410a42e18d361732065c7c70cea032c46f82e0924b15ec41786a90429248e28f8521195d07f60fe824a9243112c491491b8cee3932486c7f31b3e2c9a475c05f065104562bd8f351dbe3b9c5e1811491c31a8402148db8afa383a324d2010c910e061c087ae89df1114277847b0871061618883a7030906260c48c92916723fc554489395463454540405f8626017a443c8791539212e109871a907f11e43fa483d83f61b4a41dd0150f39208e52e8aa914e62b6c56a8583244d1fee5248a4d10f229523efca3526e6395a3eec3190da107de0fb88228fb71e3c29b439186320e4458c84ef09da248a3eccd47105a19f454e47d58cf219f455447d3970a411c54e425984a609623e2c4fd01351f06404800c8133090464980988017002c49085ec8f4707b42f780808ef70094689939a8eef06f4698475f84c2096233fc67f0ce91d661be859a8e571fc474d472790621e9c173870f8d522312377c5bb12351bae40b800c8d630edc1d086b10a991b7e7428ac083c701fc7eb83390c0a078a211c65109ae42a418681f508450a2e144828b0ede0162337d08f013519ae407800c8aa7178c01a85531249199e685845c8687198c2f783428b8f20b458886cc8abf18c439b407190920fac424830f1b26374403843b987720eec86745538bc6449a255c67d0c5600fa202c3cb2595100632789ae87b30c741aa8772879b1a541ab8a1a869b) (ReplayFast.packedGroup 6 0x25e45298ac7151e0da42be885b004a270c7ce8a9f098e2402072c80d010a00040f68857012e03945498a5714da0f6410c83690622216c01289c315023e742288fc7117e3b82072c085000207b404b80e506a20f6442d802513863e74526903b02160d042f9834881cb0394042410d86d200ea072c6ff03da215c072821912a61c6c53083690622216c4d940e58dfe07b404b8a4b148e0da42be878d10b614ec0128319138629247ce8451164e29342cb84ef0c66085a000c097000228ec51f8a330dfe15f467b87f28003025c3e4880d00022b1c5498a5714da289410c8b8e8003000450c8a1312a62882000c085101a025c3e486c301ca25e45298a8f14d20c44073857d18c218cc3178eb50b363834196876d10ba22ac7e58001021a07747ec40e5812e1f2404286c301ca021425686ff012e1e3c016820b1496291c2be878d0a762f0c18c80310c4a18cc8f585a10a6e2144122823f0d66109421c8479051209f452642898dfe1a342a18865072109f62bb88570bbe40dc2e88035020e37b49bb42598d1a24e4823420b8f1e1bfc10c89530e3629843c6831118e63ad47a685a081cb025c3e4878f005a082c5258a490afa1e34228804d20e203942cd420b8f1e1bfc10c895304b21c6c53a8c73089e082a12cc78f0dfe20744a982190e3629d48618df3089e111c16b82ff0072017c466423d961e2142117d2ad064907be2a3821926f9071634387a71059053e33e8517132d0216042835f100e071463580d90c1a20241e3885508ba053c0f78235104e18944fe8d7f0a5a340c119822f25a508ce54e8abb158621e453d41ef810a11741af81c5029e20344038c6b01b220241e381ef046608f412183d3170a2b3456d8a99274a2a1a121c35f0c1a0f1c42a80970762106c1868c84847b2ae455e8a8d274a29ea119c35f012e1d5415e86bb264a10da0f7c22103de08bc5548e1b153108be6858e8524d907be6a88ab912ea2a745338abd15761ffc561414f810a0d7c0e2860d078e215404b814f104e08cc4f38ddb00e907161e3885522e226920a7c08503de2154042809706be183463583c713ce087486691e7079e209a042c7c1101a025c042880719b502160a781c5045e2024406845d012e090c4038085047a208a121c09707b2053c0e2822f10aa20341218ed10e96340c1068807088609645548a73117e2a6212ccb9b14c6070c5304243845e2024406845d012e201c121422f90122154406845d012e28e454e8a6714a236fc55e83550b062cf455d80851da2340c546820d088622fa0e2c80d012e201c66d822f100e053c406880908ba025c1ec81c5010a343411e898d15b62914539936915aa2a1c59e8e0d0f4a0b44629825918e626ac51542598b12162c36886bf048a19ec25c41c5900e2024406845d012e0714121c23d15b64da454c8fe915a908f65cd91ad1a1508be404814f101a36fc53388071586025c51c897508ba2af4117808516ae2aec6868a7b046f1c1459e858b0b123dfc39787a505a21b444528767108908be4068dbf08ba2a342be81c5167a2aea0e2c855012e01d476883e5024e35dc11b837b1bb601e46f78742829f2034403809719b61174404814f100e1f0404b83d9038a2b344c68adb148a29cc9b486ff12a6086454c89f30f1e17642ee878d150e28ac3b68df31cb2430a0e2c7c1012e11744048807038a460a105c5b7009a233c7dd41c5812e0f6440e8b9b0cfa29a44b08a6d233620b43d487a70ef21e345c28039118a1fc40da861c829f203422e8809100e07140a78acd15522b6c9b492e8838b2ae455e8a9d1b7e4ba20a7c0970faa00245368a630b061c9c3ec41459c1a220a04bc0970ec63cb442a830f1ba20d9c32c841b18922daa04bc1451252053c1b39101100e20246a88acd150e117404b850f13f62a6204bc0971552160c8808ad515b607149b48b3c828b053c04b88071552053c1878367100e2b34880845d10aa20246a8820b078e051429f8a990cb227ec6e8876f150d082e0e2858326d21fca0e1c6831b46385a0a7c09706ce053c0e28809220235440e1892908ba25041178ac514d629fc4fd820a845f053c4049101012e070c494845d128208846a881c506ce08bc54f8a6314ee382c4fd8a4c845f053c4049101012e070c494845d128208846a881c504862a0452f8a7d12ca1ffa105c9410ff60c4451341c3a20220240a78829061e215404b845d0442070c5628abb1522189c5898a7f067e1dbc085883317dd070e0a7880908ba440441481c316ae49bc41c926c8387025c22e820b0386342c443420b8e522024414830f10aa0b220fcc27d0efe21d20e2c367077a0f6c81e41c38ede342c53d414f86ce0c3c04b8809101a11748808d51029e24a433185f123d6143c3fd81c304b2354441487fb047a0a2c12089df24f2397c8d6414f901244046a8845d06ce203404b8145029e29540e1caa11cbe29aa0a7c829029e2a7493c8d0a829f35444148583029e46b47059272829f160c0a781c314a6382c53441c38b06342c4ba87ff14cd053e6858abc828b0c3c42a83c722e2082a04bc30f100e051404b876310123cb40a781c5071e070c31041c590aa11220e1c807028a025c0a787631e5a21541878dd1175e02146bc83031d4610140e2414f90aa1d8c4048baf0bf6283a0a2c855078e0dcc29f8b750386)) (q (ReplayFast.packedGroup 6 0x2140dd81f78afa12ea0ddc00114ba284c04285df0aee29549328a5314b60944133876f03760d4442f830f267a28343dd41bb8fe641946348795271e07dc22184e509b6012c23c8bf1244a27840dd8f79106107de38d82c503ed09460008a1324ca296c3f98a5520ca294c3ca85b512ba1f24516938f0f2e14dc46188f5035e18e4042825104c6413c42842518686165a105c00114b6257452689b51e2e442c354840680cb082c335806505363b3c20482508537082c323806505360cfc39e8340868f1e5c3ca88908683000434a857b0d8e3f7c1a043438c6212ea1a0cf11138615ec42f81ed06d245040a9811b0086165c312855e867f0a6c105869505e60b3214dc00d0417019410584bd019e203c409829b125a29841888e5725562a2214dc29b04150c9600391bf0fe5082e000820b06072a5c5258289000e4caa180c219273a1e5c18d8795270a14dc4288a088593205c534420b80ca0b241058ecf06020942176c00115962a149ce82ec86031ed43ab87cb1a3e154a176c001148647ec4c38b271df242ac7398521058e2242174c6a915e10b26164820b00ca261417442c980020bb4164820b15c22a9c0008acb13121dd47888a4323f60bcc5428987164e03a47758923058e220a179c7b509762bfc6f442ed841601940008a5b12ba0ba609582b18c3612ea105c08505920194158814900022b64204820a85af1a6c2e7420b80022b2c4c48a430416254c99342b1829200040428aa715b24b948ea82b1059307c41ec42b180022b2c36182b109963b544868a84856300045658989148647ec4a9853b0f1a1e3c18988d50e3621f42ca818f196d0196032880f05120a6e25e8813101e033c2be8149048700049728e0b14e1019603282430c8e18a414d90030d3218fc2f38f1110ce1c4a14dc24300190a260009118848b1a6c57c4243800201941218245151e09f654b878b000e4cac5494245895e09147888817000209f45348007159509f613e8007145e28544338a5e84fb00049298a28848b00042578803029209120b1c1630a6d0916000898915b228a41ab80e7041629c4360854c8487000403284af0b6a1ca43618a5b14a6292c5098a4908a21e540428f110f6a28b419a8ed7002a11e429a89090e923c1465188f5176612342128106844b0eec500416381ce257c3be859b0e9e058a104c6eb05d5019642f80650bce18fc323862901ce07c438980ad06a6261c3da89d70d3107c642f830f06ce283403b40ad80020ffa04bcf5909ad019600086c300ca3c443da87c9012e4abc96491cd03e202b45478a331432490453a87970f2a013417940ad80021f2495791cd063602b451d8a21153e29f40738c710af61aa42dc8445027d02b600092af06361f248e681ef015a1e5c0098afd043214dc3548bb71dee187a0f8c001255e294c5258a13149a292451683350f2a442c228847908f623943a4821723a1025e3da8b1a80cb000404b8059051e019495740978002021488c8001012e052456c40978996025a0b1c7f3271e0c4c18a8850812f00042bb875510be052410488dd0fd62b2c5218043061a254c35081e509ae1cfa042c00118b901be94f89fc800300040428473010a058c33189d9010a00040b183430cc6025c03741639012003404b8001010a15844e1845d10ae2034404816303da0da47ce8ddb2282216c11080430682234c174867706921d2c08581f12476493c7038311167a2a820b1c001010a158422e8857101a025c3e48163148e29845178a1514be15f40738c610c4a18cc31788270b360e8c2228331178221720b1c085012e1f2422e885702c628b45198a110afa039c48e83a32082209a0b1c001010a158440481630c4a40746b482b7061a03443a5822515260df41804225812e1f248e6845d1012201c11287f10afa2a6453a8a9124da08da112c0970f92473422e8809044a1dc4524894d14a908961888e0b167a089453f41f188ba1fec3b84163800202142b0809708ba20244038857104e27641d1823f03e20d0420681e507f601d41a382ed04820bdc3b5879f0e4a110c12187312332465c0b18758848729545488ebd144508fe2ba86050d563b340f284110a96182a000c0850002143c11f866926ba025c1218c6b06be0ed432c91e71fa649d466c87bf1fc508fe042935700031f040428001048a025c00080850be21f2411f8a530cc6203453483111012117454f8583100e2b343468a21158e28ec4bc8eb51c163834639870d1c0e043c35985a10a1a276211fc001010a091411f809700021174404880d04fa28d451f937325d109f604b80850be21f2410c808510ae198c406880904fa29b437f871b088616c441380d9074632da13ec085062208643318857136108fe00088091e1e02142f88a13101a291c4048a57100e297422e8245149a160c11f42458cc6175c2d48f7723d617c442b882713b20f2c3f48081118223f420683fb0d46172c600423f92ba1a343ff853b14aa0e4418b879f0f521e9c6d88e0708f2018c6f4847b14910006404800d00021172105c6ff273a25c47054001812e000411f820b100e291211fc001100e2b32105c00105622cc44a9877081cb086437f878f0e363524196844f074e26649154001810a025c00081ed01ca28ec51f86ff06d2216c01289c31f3a20343ef40e5810a00040f6809701ca) (ReplayFast.packedGroup 6 0x1bf41c78f010fe50216014804f00ca0f642658357010a18ec0a18163071e288c4aa86fd27160c6c08687f3042605f43cb8c6919c21da20b1c029009e01941ec8357099602140a1863b0a4a058c18d938b0f2e338446141638c762a842bd8ffe828718ec1908d3e810b25d450f8abb071e1bf48a98085153901460008ae115a628a437e838f22ca47545538e911062382c634870e805300a40278a8d151e12b4144880f1532000454b8a4b1b7a1e544b487970ad6232c2d088bb10ee14dc0038a611b0a28cc9208ef71f760bfc0288271182e21a40a1800f049e3384461868910e100a6000804f00ca00a45658ab901d33b945b98a688053013c03284ad0052025604a84bd101e0524000857d15822b643138e6f0f1e251411e8596812b0254009c79701d24834009816281d31fbc3f88262812b00044c48ae115a62b0437e939d18d202544d787f3202a1a240d7938b0efa3e9c31e8536812b00045708ac119c21fc4188822f053629c43ba85b52102082c5144029809e019401484bd101e204c2be8095064a000429d8ad8812b0004188914a8053013c03282dd00521e5c04a80138fda1c0c00940958fe615f4039c4bb029100a616e8029009e1ca403284ad168200045608ae122ca475455380730616145c73787f31d221aa4219806304a900a6027920d00ca12b401487070f2e4e7408681ef00271c040098094805300049068ac1148647ec9ce8d170652164c660937d270a03a43808e0910d200a415f889085bb013c032829b200608be00087f10fde00b41318ac1045e2b6214dc001130a1fc43f7826315c245945608aa7043720c4748812c80cb29440008a5b0c76033c52e81ff1042294c3cb878b02924e2c4ae881b149a400c52a8c691186187c36280f080ab217c0f691411665013e02785e700ca191c31f829b0d321cf402a405b8976003202ac0010bda1bf436386d500aa016c593821305ba086c18042dd8c8a167a02dc0550afa15ec34a869b01ce18a402d8e648537019402785ed0c8e18fc2f3829b06a20c4c16e857b0afa1a542ef843505c20b5c2488495020e010c1f18b3e85c718a41a982e286270c44104429b809e019414d864685c724a4389429b8bda179c14d82e286031df447742e380021b1c3cb80010d8e18fc18d80010d8e1b5416e85810afe1e542d0939d0d650b7637e87f28537000431f831105d6205c1ff427d922a324c85a82e30f8d098e9ce87f30f2e0c6c4b3425780da14dc48786910aca111c23e84b683771a5c41881b91ae9013e0278a8f0376292a128c7c70fe9092e7378c690f2e1e54003868d0fee411c29b88c3100a1a4421785c48377000413e417f8b0a161c0a1c06d0a6e23cc34884551095021663490650f2e1fcc73786a9062a1f1c46185c10fea222410c83550065013e027880f02920212070c6310a4a186a042c001009e203c0328d51097a15f406780699c160d32029c57b18de3554241831b06ae3c9c08784450d22018c29b89b705c9013e0008085009e2b2c4bc80530256001c30d806880a700045658053144101a62a68a6880a7001c53480e720d21532027c6c300ca02140298069009e1bf40308b3b021a0c6c9ce8e6f07b20d5c00c836d142d013e4be8a7f08a2013c3f687030e020d1c773406980021b0c4c48a851daa2b4c37e804f964e0864109821b121a1fc400c877d00d221cc48484d320e2063c4f7804e80c3018407086fd06362cec0868e6f0af6006453b40e1954225f453f857b08a20c6c5898ee70c860384486886902fd018600091d5150a3b5456980558dfa2432029c065010a014c02a814300c206ec56a86fd131a001c9ce87950f2e0c6c53985370efa1fcc18a885107da0b7438d41bb80c201949ce8b3b0f2e0c6c18081bb0dfa1e5463485b70a6e22f43be824b0fe62fc423c899521024dca0ddc5b502561f6c51e414380022b4c37e81430fe615f434d8f068287000418883f480ab0214029806100ca01540a1406187b243dc4ca8061137e4ed20b1d39d021901569ce8b3b0602015437e810c80ab17e42bb8a3d0ede01541a7933c828702140a1892907b1050e000806515a61bf455391d515c2014c042939d0fe6476c354814304ce20fc4ca414380021bf44c48a4323f625ea029c4ad010a019436180530002058c0dd814312521f220a1cb3b028506ee00081bb145107de2ef8577206e1bec37280348377000456983570dfa177c2da84ad20ca06ec3ba81f7041700041ab939d0dfa039c4c487f3272e166c18a844b00be1b4449788b911ee2db45f882e503fa32dc163879c837700041498ad908f2268417040538002014c0b1cae1131a28ac1ab814280a7014c18d8b3b0f2e050c1ab83cd144615ec78b86a91185050e3cb831b273a04343f687ef0dfa004c7ff8163144504363cb831b0f2a14dc3be89670fe5014e0008989145247545698aa706ae039c37e87f319520c4c18a91b323b640c4225889b00be1b44456887500a63fc40a140858002019452d895d14a6297452a820b021a0214095861b124d021652a8a4924ca4ee45298b27010a08340dd80830f9106ee0008a5b18d21e54162820d0376020e42f830f06ce283414587bb04ae020c8bf41bb8002284c52d8a4908a225743618a2d066a084476b80150bee242434d861f035e49ea086ca5314ba019452a820b021a))) (q (q (ReplayFast.packedGroup 6 0x217c0a285e1138629247b08f9d1426013c0bd92ed00fd051642f8144841702140078a5514ba49940fb877500262934516906518d21b0c1058b5b0886085c4e18a49090621e40dd864f045f006c0748a12842f217c516895d0bd6085c509805709ba11e46d987fd0c9e089633b8fbe8417419463486c30422082c524848317e206ec135886c8417217c634879512ba082c3f9871903f1085e42f90f7122e1dea105c5830b0a161c32786d11f7e1d9c5c541f98fe20c6435487c70c2219d46d9890709ea1b420fbc149010907be0fb8f4b0cc20c340a281f51ea21eea0a2c5770f3207da091d0f7004a1dec7a58659061a152a008c6fd1842274c00840858002003c5218a5b024600043ba8ad3148647ec5ad851f14b6282c0008989010a0512091c00115a61bf4570906518d242e4416882f037a05cc462400f801e203c0008123100501a600080688247048c421800e8247003c84e8001001e02360678a4300a20d34042c3a71edd014640980011312203c56c92e50f1a1e3c2d088ed0b76225c2db88cf019e47ec521871b097a004c2c78a711f760c447058d171d6a4414915402d806a1732007c001001e00b40398ae08073175c091402da2020004007802d00e62b2a016c02d001e021403980010012004c0078051148647ec0008a71131212ec56c878d0072023454290ab0002262402f88cd210228a40268df305823eea046c75509e102160078073000200b4004800f00a247ec5539165105a145c4188001131212ec56c878d0f4e00e43f8870e805b003c016805080971bc47fc86f5093e15d40f584710c9616ca016c01300e60004016864f010a270c52191fb150a02340f7804b145107be32780e8809737cc160827500950236000864f01d202345148cb7009a2cda091c757224e1ed429987cb1a3e437c01a81230b9d07a631585c6831f160c3468d47176e1aa428b8380801f4404007418d8b061a346918860801f0144007818c81df160c0778777208d06360008acb0292060600382c8801f0144007800115c21e2c56d800702c7205c539410390be453401a40e38f2e1fdc3ca85b7119e168447688bd0005003e02887290026163c01680e30fee05243cb8795000e16dc2d088bd119e23b4081800384323bdc17f8271049e003c00187031be6280a081c817145d038e000802d23f6058c0718009158219f4072c1031709038e0008a430e5203940be8a851386038c025878f058200a46f98d7a81c700040468331065a06040c387f10c2e227c3468d7a811b000406c80e3011a28a20bec85f0eaa02142bb93b081cb000442f8a430f1a147c28d851515b21c6c3da87ed13ae185454289c30d1a3b5c6bd404b8002163c44185b70b421bfc467871b1f76110c025817d150a42ac026805f007203943f9417d8eaa15dc4f84163800247ec016852102c600245608a71007219f46858b850fe20c5428b891f0cfa07143bc880482c700040be85210c4a163c3618085150a42ac326816312320b1c475417d831a063c19841638dde1932086c1eb0449013e026804e81df00a44328d4680a3440452e805119b600045b98a5a81d3217c1b481ed0bde450439b815b008502163aa85eb004a460402b8d79065e3604032c30700850146000885f145a294c52d8729002605243c587b513ae29244e18051005212ea030c03703a501465248a4d0bae07a47ce8435054e284c0218479009a10b446e404f8ad616844558895277e03ba014c583208e351c354906105ce0e0200cc57d0cfd004e009866b0002004c3638647009e1bcc31d863f0bce0b3400c85ed00521a6403080510c52420438b405180021b1c31d83e88053006400985ed009e0b3437986470c7e0184014838f00a100a6014863e80c3000436386f30e8a1a542bd8f171dca20c428b870e8033004c32385e7009e006439e80608033004c00c406180021bcc34c86c70c7e425c34a8077059a1c4c0ed886707360baa028d08103b60baa014c6291d82016a00cc2cd001a400c1798694802700041818001009e004c00c89791596294c1ab8a210c362bd40038065210229a200cc04f002600a402883d9010a01dc1ab80610636001c59d80950c76050c7ff801914be420450b4095943e42045334077851e01dc02c40858002004c027802900a20d5c1ec8a2900ee000456986fd150a0d5c5148ac113120184784908104260c7c53881f90fe501de12d807707ca4442028c001019e296c4ae8a5114ba292431d84510f164e2c52b87950b3e20843cb81ff031621ec46180091e222952009c001009e004c5658ab901d2294a009c04f0052014400984bd101e15f40a48001150a3b54972890c80270004027802900a2021404a8451005a004c5708ad315821bf4634890d0fe200644d7863d27150216027802900a2004c027802900a20bb4000830f0eae0fc4788896323aa090a028c001019e296c4ae8a5114ba292431d845116264e2c0a487970f2a20843f685810afe2c9c2cf81ff0316230c10b8a551e2228b2014c001005201445258a9707b23614038c00714c10146014804f00a2294c1ec83570ede0c3c510838f00ca01c4566406580022a7c55c884f15950146000804f00520d4403283d906ae1dbc1878051101e21241f3939518ea3f1450390c880a3013c014806507b2132c1ab8051010a2b0c56a8a2b0286) (ReplayFast.packedGroup 6 0x490e4191800246ca0c4c0012291061e0008988830b000456c418180021b1a0bfc00114b5059e0008a2882c7000454b416180022b4a08bc0011581040e0008ae081c7000454240df80022a9a064c00107a1031e0008aca811b00045214069800229c2028c0010ab101163cb84fa800700040018acb029200040018acb0302294a019c22510590046327885f0bae045c34d86f50de23fe47df81eb0ade3004252906b0b65003e33e81e88007003c00180e30002004c0088003097a033c40781490dfa01a42c18aa71582204c538803302f618b41d38c73030a05840c88a2901b2419c7a9852d0ce100ce0008003097a033c40781490dfa01a42c18aa7109201441f381ab0a8a031c367400380020114001808d000e032401940cda10228aa064c0070dfa1e5c0078b3b0022004c2c7879520ca31a40668dbd071216842db806d0a6e1a240d78895118e241c4188d9b053e0f4c0dc81b501be040c0648b7314da058c51740c98fe2345c064922a82c70d9c7f6842509e612ec3158618820700440078b3b0dfa1e5c003879520ca31a40668dbd07121a240d788310372037c2d088bb0fe6017c09e810304ce07f45f8847d1079040e41883d316761534081413d8c560e12081c5a100be316c74f90ab10e2285206fcd9b10622704369862b03f635d479740cd800e4b62064c21904062d6c60b842b0d21023602280030022003c59d8a51011a1b145b98a4681631bf4832879514a21e5c0588a4d1a660e24061c06d035e06ec74a408d94a229743cb83890d1236e44168a47102e49ca001c045001e2b54009858f001e004452a808d157603244be87950f2e36f42d088ed0a6e22842b58937119622e42dd800714d616d40018a3d019a0d9c1ed90811fda288c97b8425021616340618bc1027a0e8c0ea9242819b19f4685878b0b1618ac28b87af0a7a338c0b340c9801e004452a8abb12fa001c3ca8dbd0f2e29ac2b589370a9a19f43c5862b05aa2182046c97d1576458c5508d330f2a1e5c28b80850fe234cc3cb87950a6e221410983290fda16dc49d851702fe1e2c16a881f0fad02163548402808b0004008800f0026296c5698ae1010a01140648001011a2b4a064c00114e2000456986fd20ca31a45608db90126231c2fe81030fe240542da82670b1e05143ba80df1e461fd414e8479086233542c68a29018603340648bc1027a0e7c1d181d507a6490a06fc58901bd05160008ad320ca190445d8611120e2b6485c8e790311040e0008ad30dfa382c538808d86ce3e141209045102e42e2022c00115c231a45608aa725522b6402285830975011637e87f31cde0c540008ae113122a9c1b586a90f8d0046008880f0292004400780cf01c61bf40468001108e12f40348583008a2a9a046c001011a0042071c00110862b4a019c16322d100460f784bb0206297412181ef0022038c009898d000e29cc0fb8a2b028a2aa42eb8929150e1e540198797030d00ce515820b0065061e37e86c30b42061c73787f3062a017c12b844708fa13ac21c41878fe209220a2c6fd061e217c13385831cde2d1c2a187f506ce120c5068a870f764cf2081c24303de0044071800f00262cec25d86fd0f2e419412d81030fee08f446181a9035e1a4c3dd883107a606e40c388170bae4ed442f8a15027a0d9c0a280d91fda10ec2d74187861e217c1318a628207096c37e906512522924523887903ee2934509810304d6230a081c5d70c6e20841d1818b030e040c4ab426b861e217c0d487bb04c70aac26c425b849e09561d68280849f1e5c37e90650f2a230c3ad80a6848707bc25d80e3001e2b5452a81ef0022004c0038a6b03ee288c3fb879712fa1dd44948a7f00522a842eb82430f2a1c5429b8c1710d1090e0038a6b12fa1e542d081f712fa090c3f9824993961162121c97d00be42ac105c20d010507de42f81f6805b175c669802c83ef17d43d1904883df052407141458bae173401a86e52285037e00086fd13121844320893300be1fcc80a84590426037a08bc5d705c1038e000800f14b6004400980010d86099c56986fd15c231a40718117000224a454284bb00021dd456986fd20ca31a40f7871b2156147c0fb81a90d2605141258831050e09fc1eb8f8514e107de00089890c221904499805f107507be106814586da020a08bc0010d86099c56986fd15c231a40718001154e1dd456986fd20ca31a413381170c9e05145f98a85037618443208933117627840fe82130e36147c41d41458bd64cf48c087ba822f0004553868d1a8e160c3cf933d0829038e0008ad315c2262485c8ad9052620b441784790cee06f43e788df01c62a9c4a785cc81c7419432088bb1a8e092408b4011841607dc042800f0026038c56a8a45000e29cc59d87750b1e217c2a680111552175c0f785e1086a092a008c2190dfa25ac3ca87970b061fdc3f98537002224d434587b081c702140fb820b001e004c59d885f01c6090c37e9065049e1eec0a285e10495093e2eb87970352079435388c30dea1fdc327424b90be1eec3f087e30ade0192121c007102e29aa071cb3b01c61bf483280070486205c5314243967612ec11ec6fd0b061fcc18a824a81c7163c51e80e30975082e0fb820b102e291a10bc9c9208d082e0428a5d0f2e1e540fb820b0026175c21a87bb145a2574361800f0b1e)) (q (ReplayFast.packedGroup 6 0xb5454e4155951a15f408b86311a4619dc03a9081024e1d0a04ac03700060064561808502a200240f78abd147225d408b8a510e52343c53d87f7128e03bc54e8d0f14f61d2c03a80952212013449f415192ea045c52881b9151a0466318857d049a1662042c037022e2944003854d14cd00de00c8003006e040c0bf81bd010a058c74280e702ce053c0a881da810b00dc08181bd0cfa000c00c874b105a1e7c042811901be368441b41199a1e270c04680e312e61d2c6198daf1cd23a8c23c899d00fe4e9c39184431a36059c2ee81e701fa04640aa41bd806e000c00c93890012153403441b9810a000a01bc0190e5200dc0dc81af153226340de8a5c837315340dc41c79526206c55141b9806e071c004800300321d2c39491c903560bb40d7861300ea049c6ed8742806f071c00180190e9625cc0f7822b006d06be315867d095620b428b938b03fe39741c082fd0dcd00de0018019038e07bc0048d0f0e9647245178cdb12c2297c6de8a6d0f221e4c072856b119600dc90c8a6326920bf44188517048206bc0dc8fb11b821b4a01bc74b00ea32d414c81270d5a35dc2e7871f006e169406b41ef8a82266c76841c780324e2400140859a1e01da00cc019010a000c38881ef15aa2a640818ac3131a080c52e8a4523920c6c41082c70646071c56d8791167a1e944a3856b0efa1d74465914483df006400481ef14ce205c18041ef8032002416e82ff03dd0b76042801900120b74001871105e60c52190c0e706fa0c7e23f8a10862b18ec41082c703fe4e2c5d08009145e4a0c523847f1b7a001428f90550b2e167c3f680e7064e25ac39642dd95222984160ca3308fe360a0decec10c35006604280030e2206f456a8a9902062b0c4c6820314ba3b945878a73063620841638323038e2b6c44680191ac5071e3ba80050a3e10642cb407180e2058a0dec08505820e1c6c281bd130a071c55d8a51022e2a748a9831b271a3a4440b8b57157a1e4c59e89250b424a6c02f42d58c62319430d41c7810a0b046c281bd070e205c164863b103607fc5508215154506f616080851b0a071c40b8abd16ae25d408b8a51116e20bc0de831b0f221e4c2dd88af03ba0e1c84092f7012a2c5c6a641c780061d8c16a8161102e071a16ac30f05a90b0616082dc85db2984034881b14c50b765288117000e299a160c08505820b744ae8a4b02fe29545238a570c761b9c3c987910d0e1b143ad90b485bb099c16e800702c206143828db9249a051216ec1ab00d225845358a6d27160bf4343821485830c3c0018763010a0b74160817e85bb1dd416e8007041e058a16ec77514c2083e21484ba838f25fc0c24085838e000c176808515aa2b0c55491c91a1a2a1c47f854c810b0bb40e3800900060c2c04288170591021600181c700120bb418582dd010a2aec53d88870a990216001830b102e41d40428a4d1a4e3272042c3151b7a25f48b18a7f15422b3c51e85171d561e4c17e85370ad602140d781b9110a232c36985c3041e12cc7dd4315862611fc4c08a811546120c0dd86830ffa0e92189ca3f255228d2185d21914d6298c418851717fe343452f81bb11890bb60e3800905da29740bf8a5105e6291a176c1c700060bb456a8103158629148e48d0d150e36f440b8adb05a21e944c68ac302064204515804d0a9a0c0e315885285db071c00482ed03de045c17fc16119c2205c10a818485db000c176881705fe0c0655d8abd08fe28e217fc00305da0bce2a680e58cfa18ac07242ed94ce0b9e5178a6b08fe29b46868a5f05da2b9c07b8a15097601345c28f7d05cd0bb61068ef709760b9e315898e85bb343400142c982c207dc6cd8184838f000c3b1830f059229740bf8a51038e293464e800f0976349a0e3c2c914aa2974528817f12ba0c3c001876305ba291c00786c519c236e49268675038e0b5e25d8a5685930c3c00187630592040c0b082d703ee20b43cf871f0fca3434221855d01c6092425b42d78592040c0018117061e1d8c1b382e708ca11ac82b80f700b20f4c32c8291170a1a7c1a285d5099235ba164c30f00061d8c16482dd102e05bc48191cd05ae2b0c56d8aa910021532173c7630e3d05be3b18c2f1856469407980d70e3e05bc23688a885bb0f6c1b3876318563fb216bc8b705ab003c2a642c9861e1d8c0038a6b14ce29cc670821514da0b0600784ba842b42d46cd8215192504e642383e710821f0c09c422d87b607b43d183692585072603f81c9008500b601683db045a126c82b415f8bd615dc8c080251f7e015c3058555138e057a025c013009600420afc85f0bd63efc2bb815f230200946f181eb0f76015c4058474857f15342a4404b90be004c2eb864f0d360914170804b05ad0aae31f8181000e14c214fc8170d95000e001829e841308248808008853f1bac028429d8f161b2a14dc007030108b697b8cd324cd0006000822c815f000405740d38002034a149c0010dbd0a260008376850f000435e4281800219c213fc0010ce509d6000892a84e30004274426b8002103a131c00111f5095e000894e8493000489242438002105a05ac001016901ae000806a847b000481642258002235a10cc0010d81084e0008ed4841700048ea420380024cc20fec00125c907ee0008f0883ef00048b241ef800246820f4c001217106d600084148357) (ReplayFast.packedGroup 6 0x34642f80690bae19947a58205074603443b189c3011a05cc41788311f3a1e7c33b88e9170215bc00f40d1861a0342102c5d706220cac06c82050ec602340b9882f10620e5c3cf81e90cee0a541428b8083eb01dc000862500220064001871103ea257452e8a55148e2924410809707560eb452b800510be1eec7d7851f0a3621e45d78a4b149a28b47a58ed711d2284c36c8e8c83eb000431281f519da29ca0fac0010022006400381f4840b217c7a585af061a1fac6e886d9226107d642f8625000603a47a58821061a0e8c10287bb03ea45fc16c841e840b0ad41154077800601dc0818a5d14e62ca41068f9880ef0064001801100ee05fc0348d0d02c615f418881610ec2092c101cb3d030901de00c800100ee29540018a4712ba1d84312824b14ae025e41083ad249a213203bc0030ec2092c1014001802201dc00080970ff6297204bc0f7012e06e60b080df10f2038a04bc007012329ac531887914bd000603b80110032000c388885f0122257452e817f14aa291c524924d0002292c7d7906d07560eb442680048003175c7bb85a91e52310c600846d0a0e025c00085cc8123024407bc1b90205024603b801100321b0c0018091030e058403480e3062203dc0b1857d1f8e1c140c2894504961d8c4e1808d1f3a059c0738f27009a227c22684ed13d503de0b080e30622061c42f85d71eee16a47948c4301b2300423685070086025c18381e9030a03dc02c8237011a0cb46498763252103de2eb8f2901ed024600c80770022024409fc00701d3258408c8a608123217c00185d71eee16a47948c4301b2300423680430a0e0b4c04b89e30fee024204bc7bb0f120aa4672409192c229ac4268a6c80ef01dc00c80031a1a1d84008824b004a024452e8a4d24e6351a048c091020629cc51589a7153102460488311000e058406f816324620612048ca63235a351a03bc019000601862ef857710be1bc401a83070d6900462a680610006004400c82dd001901862a6806080db217c0e590490be901860d88011003201b40308a4700061d2c16e8a570122284c0f88a2d00ee343c52480e9269101de0bf8793149a257452589b500ed0246526817f12ba000c14c8a4b136a1e4c03bd38d1d22442c3548af10eb638fa036c01900221b0c00182dd00c201b40c380df00d2061404881630416025c071807702ce0814073831118c24cec5a985b9206204fa03bc06d0006018406f82dd00d202440b1809701c6082c0c28077011a382c70682df0c4a0aea16fcca9195e113430742bb86d207b442f873713b9025e42f874b0aee1aec177804303ca1a8404b86f6840b01dc0464091800602440b38d0f01c61d2c0f89349011a03a61208e83218502463278d0f10be1d2c0f68ff926661b6c39b86a11da2128c1028b4e80db03a4030800305ba1b0c388800700e2261418d8a6d231a298c3c8879300da16ec17488f3115e02443d493bf105e20b41e982df0cee07c451782f3142a31c47ec82ba85e707c442f874b21ee4e6c9a4830d0ea503a60018061000e03a214cc64f10be1d2c7fc86a117ad03a66878a5f0c9e1d2c0f88a2f2692270c12080e9142a222c861406180061d2c619869b00ea196414c81e5024e35dc03042dd8e96150471a838285772c7c22b870b0f0d014e4e18387049226149b8847f15022a8c2bd84831aaa3a44912810b0342014c51241a187b6217c0f68369119245040a9841d04ca06846264249946611fc54940118a9a0042117d065042907fe54090c71449004600881b1820606e452e40118022016a0aac85f0ec60c3c506824a8023004400c81b1045e000c0aa817f02c2058c07180df041601a41248fc90f06025465f90610d2e01a40c3924d03fe19d40468e0d0ad50556361815512ba292c52a8a47149a26d4524910b249a4e342418f170d52341c2fe86750c220ba491288a7121e0eac0d98565096e0aec22287dd073908be0d880110032000c117817f02c2082c03481e7051b489c0c2422f90be000c3b08577045e25745258a55148e29344da910b0d52493457882b70f26135c52b824b03ca1a8437b422f83ce080e494822a83cf217c3b0857704961c840f286a107ca49ac26b86f6836316d400c86c3000612ec0f381b114aa291c5248d2714ae1c143978481045d06c6001801903ce12ec0088203030e05840b180e300d207a40c287050622382c2bf85810e624ee4120828d1386023425f8f9d07ae059c41a81b11fb10a360f3885f0d361d8c187828d03da178c1bf86f51bae135a146c05902ce3324146422f905a20bc92683d710dd080e001801903ce12ec101822b800e29ac517847f14d9080e18780030ec6006442f8d9317de0be417b93b500b24d1a0ffc85f0ec60c3c6c9824b0f3e079441783d31615079e42f869b206e1ad418684d6812b058407180df03d2308c0c24011800600640088d0d012a040c0b08249122a06f625d81848373001c53940958032004432780031a1a1b0c04a89c30a9a06e452e8a55148e29345248a2d249a3c5c24181bb045d06e6686800714e6055625d8150812b006404a800282a3001c5358a5f14c646b46118a6c812b0c3c3b181cb0c9e34341b3808503da07ac371408590be1cdc32c8420806f0604315871680330064001803714a2045c4ba8ac3010a05440048a6703de2af404a8a8d02aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1c142c187a50f6501c61f388490bde1e8c2df939a80db000c00080cf003201864078813097a001c6088a6714da298c00fc679100100661f38849003203440ef40199a1a21241f388b1102609ec057401180e2292a000c011003e000c00c800110be017c1f281e503e21d2c9a4826106f63b42008c0030032000400f885f00be07940f8801103de0f94051874b1afe3d44824830d00fe05b41038ae280230064001800100220b74143405f8e9635e405c8cbb1cd2010c24e90c10fc1014e42f81ed06d2450402980a301f1014e3a58d791ed1007e00c80110002000c0298051003e1c4402f895d02fe292452586310afa1664410818b0c36165c6378863058e25dc2fb870d0009017e00180530d4e07943a58c3300be04bc60981271aee049202fc00300a61d2c00f813f02c615f4034831100be059c0738da90b35017e3a58c330cb20472029c85f0e9630cc57b401f90be1d2c6198af70bae217c3a581e50d4e1bd42e78f4b0e42073493540018002007c375403b8372040a015c12707dd007e000801100321b0c001885f003e2b5452e802b1552160c01d81a90a1229140298a871386120c3458d070216006c515822d0341014e2c181030aee1d846868a990c6232bc6308443145609dc48d90f680772aa42c1810315aa00ec543868b1a0e318c085868f00a62a643188ca9256e03640f6806d02e5014e56a8aa9150e120c361805f033228ac522801b803601341238f2b0e6900ee55485830206343454c8631120a040c6868a990c621d842bb8aa921ee01b4305855507b900ae00f8a5d02060004008801900560f7c040811d1532420c515402b803e000c00c8011000200ec52e810300562a64318857d18c20332015cad510be175c08683b91e9601dc1868adb0e0a34b436e86ed11d21e7c0d8872e803f000400880190006007c52a802b149a21e4524822b00c100ae0bf895d070e0064001803b1492014c1ef8081023a00aa029c17f0006006401d8a4912ba0e1c0a681910057292c509857d20da3ebc9c78862803f00040088019017e007c0dc802b00a603a40d6887912ca0b5453a41ad92da046454440538372000c28481ac8057004405f801f0372000400c81bf01d206e4015881700a506fe00880bf003e06e40008019000606640d6c05f070e1fdc8e68817035a2a8453f8acf01df03bc4a341ada6e211fc551868d1125066642f81cb102e0c3c82481ad0cca07ac8f48198835b072c03f82310985066618787630396217c02188a90ade374c8db405f90be08b200fc0bf0002004400c86c300061c4400f81a90a120f7c040811d0332059c0c380e3011a058c073857d18c23c9c31984450b72017c7ec4199800614241c391cd02320b04548411d8d4e079442f85e3023a238c37a81d30aea066413f40818d4e079442f85d701021bd46898f50803f02fc000801100321b0c0018711003e061c0b080e3037e058c2be8945210201640b380e71e4e111411b808d1fb201342dc89eb035a017e0ee81f500be22b211bc763061e092c0c28c9304824d1a0dfc1610b6a217c36182570772043440b8f4b030a0c3469686dd122a06c623c8b80803f02fc0008011003205340c8801f1446420c548401f8056205c1c3801f064241a20c8c85f0bc607b42f283070d0a47a41d1904d1d9900ae6c286310afa1664015824c829b006442f80030bae0ee40868f4b061a053469686dd0dda45fc15285571701053642f81ed1a561a1420f8043006a06fa086c5d70772217c6218f290b5a010c09784a5060e053408688fc817f006442f8001070e004400185770ec234340d8818702c2058c01d80df0d1a08dc12589290a2606a4046879f16063dfc4e98479017e09dc3128443004a064211bc0030076037c3468d0d02c615f40b0818703d20614494808d167a36cc243848511360ebc41a403b80a200ea0d8c0190006000400881b104570064001885f0a26205c9ba41b19a1a00ec03080e992fa2a4416a8aa080c300ec3b0824b095a217c1c389291262351c551847f146900ee3b0885f00c203a41158057007606c4824840b251108ae03085df1a1a1d842bb885f09c61d9424a827f00860c1c08641b190be43dc0f68685006903a603085df1a1a217c0e5830f267a09fc0f5930d0219007e1c38d85049100060d88001002200640018711003e25740bf8a55148e03a45258631040a29340288a491f5e025c10fc82107560eb4002405183ca217c2bb8050840b18c49c690471e2e089c41040e994aa000c6868a4910f22934068c5d70869007e00080190352004436180030e22007c18880d1000e061c0b081630afa03a407188791f8e037c384894503ea2d140b341f581ce3c9c660832b089a0b0c2b585b7115622d40ee8fd9043d03a6068800701d105ce1b4820081d3217c0f2857700a2037c0b180e90c4a32a463280d902ce17e487b81cf06d2055a074c85f03ca15dc02880df0ec2058c012929702cd03463618d0d000e0584071887901be095c21a401f80d2007c07440518d4e177c37c401f80d2079442f80a30006343404886a70bae1bd431286651e96208418683a3276e197400f85d28003000402840779e96175c42f87bb11d215bc36c804305460a142e6400180220064001800100ee07d4081817f02c2038c43c80df0c4a0344038857d18c216640b380d9190d) (ReplayFast.packedGroup 6 0x3c055869500020d44008804b0162270c05c86470c7e1b540c0800705aa03d205cc85f03da45042f787a302b6057402180fd0ade4c3423a40b180020d4400880b1015600343b085f9004a34340f6824b03ce046c06981571afe4782058c01110be02ac31f8181002608b42a440ab802200041a880ab14ba295405c87c9061e217c05f815503961d8c4ea80b1216a0f4c210841b03d603244948c1c817f000400880b910be1f2400780ab149a284c52e8a550026294c9328c6923b602fc33b868d0c9e3efc25d893c817f1b0c00089291492120c0dd81351ae902e609580ab14ba05fc0078a4d14aa257400886c30002012c3b980b9017e26d4525861b1e2e442c2a686a9148e493433a88a301ce19dc87b8a49090631bc6aa886d0ad622240d9826d07560c64917839881cf02ac52e8a550022003c416926903ce349a05fc85f0256343452480bf005902e6008885f001e02ac5268a5d002602e405fc6770d1a193c7fc40b98156004c52a8011025629740078a4d005a292442f81228157004400083d90096217c18783510156072c13a80b187b6239a055c00106ae0f64055804b90be0c3c9da81ed0cb237442b78763002617bc9b04011801e004416686f30d2a18fc2f68181000e0bac2a6858302790046007800106a200444ae8a5d14a2295470a8a4d0096294c05887c914260c3c3b180b900b229241488483037635d41208831021e1ccc28b868081730004007801114aa02c452e804b14a634345268a5102fe206c4e640b1949a294470a8a5d025602c40168a48816329740258a5314a23434526817f1036292a025c17f12ba02c2008c00f00020d5c0088a1b143e28ac511800100964aa44ea404b80020d5c0b38817009500de54e8abb14f62af45ab8c2280230004007835707b200dc05c80bf0022040c56a8ac315323c040748ada802300040078037017e0b2400083d9006e003c05f8357017200446c280e70a9900460078011000e29aa008c0010022001c5338a6d231a03a60a18b3c817f0f641ab80b9017e2a644c682b1020502fe1ec8357017202fc08b81630eea083a05fc35707b202e440b80be81cf261408c40bf800e0bb453340b982de343405c80f702a2026205ccd0d02de1d8c187871f18561c841bc846d234a03cc11888a910660ab498887bb13ea039a01bc00107b20d5c0078013006e0784055c16716e609d201bc03702062b545618a871552001c47f9328806f0d5c04c8037029102660fb80df02c200b407140378eea001c01b8a6b154229fc014854c806f00dc2a680e50103221c53d403794c6486452f802d83760e92007c00f006e18fc000835100aa18a41a98713005a0554006402d80020d4402a863f0c520d4c389818100020d4402a8013005a012e00387b6806f003c000835110be01543e4830f006e295402580778ec605543c0404b94ba05fc4ae800106a201543e480130096294c016825b0f6d00de0008351001e217c02a87c9061e28341ab816712aa02e43b181cb021a00dc4e6892900b20c146e58035008601fc30d856f0caa46da01bc7631a1a03b440c400f801e1bac00786f300ee00dc000863f0a9a0a6c3db40778102003c31f80770de606048408f1305d501de166908100ee0bac05f81da8103003c37982cd0c7e00041a88013010218a41a980ab006e3e1404c829e815718fc15f818081030d447468cd50aaa020435b81d11d390206746823b00ef047c84085db05d5003e00080ab01021f243b1830f00ee03a452e817f001e2942074c077000202043e4830f01561d8c1ab8a2b143e003c0b3407780020d4405580810f920c3c086876301d2297452a810500ee01643048305047617342e78127238101de00087c90a9a0d44187810d0ec6033412e8076821b094c8f9407780ee08ec2ea410580021f24187876306a20acc02c82910482324c16b40e98102153413a800081cf1eec3f240cd8922125432c9056810302ac000811f210201dc0408a5d02fe294466d8763061e003c05f40818002420408f8077010204ac05583d9017e033408b89750c362a32066c0cd020605840b180d19a161e8421440cd800e039453940bf861e1d8c08f823b0baa02fc6b88658817f0e3c08f823b0baa1d8c82b849b25bd02ae05580b912ba29740bf8a5104e2066a05cc001002602041a883571456288c13a8f850482324c08240ab8156257452e8a5302fe294452a879719c202bc10a82d6815f1b146dc83888157004c040800106ae01cc0b3408180020d4405540779066176c1ec8a4680c318ac54640418ec2176419e846b1ec6068c272857305010066241801a80070134181400180320004424800300821ef43a58e690e3e1e6c3f04041800212f400c80410442203c40980cf00c20584146806880e310840c4819d1151018625e8221101e204c030806d00e20c4403b89a7122501de5118b3d144901c653089bb142901b640a836903da04ec9a840418032000440980cf097a12c4020806d02c6059c7608116808321241f388b102721a940ef8051008101b600381ab14c23ae450a401980060004067801900e2204c0368069062212f406f858302c2203c1014071800600041f387bd0e9643946878e690e824bc2036c0030002033c00c880f102612f4414806d0d8604e46868071000e29ac52f8a6d142a298c5178c230a86)) (q (ReplayFast.packedGroup 6 0x28ba007c00f018e058437e805301be040c03481870066058c10587f317861bf48ed83190d524e5c926827d124207e2019c001001e031c0b086fd00a6037c081806920ca02bc01981b90b061a348238d470bd61fcc0f484b50e56217c312815e8067014c00780c702c2040c37e9065015e193c42f84bb03d200cc04a40af81be01a4081800902c2493406386fd030e045c0fb82c9255212ec2c18db30fe62f0c24280ca802300042f581b6801f014c0088ac5159a29a454f8979015e2a3c102857b18fa49341748793001d02be029801100e600045668ac5153e21e453e80af0bd61a3441680930f3e45ac42f83b511d23d2c0af40af80962a7c346897906ca2ae200cc5eb09690046029801115aa0064047caa10f16063a00cc78b07150046025801100a61bf459d8797015e2aa400c8f0115322f0c3f9879518fa0c6429b8851168e023c62a81a50f1600c4582401980a602bc5548b3b0dfa1e2c56d80c301ce00041af8aa910be0ed41398a2b0a861a2c067800104e628ac42f86c315520c3c1868a451e96057c00c8a8681cf1e2c25d8ada81871e2c56d8ac30f2a02ec25d40af967603a4008c05314d625845318a730dfa1e543c5879714da31a48ed80af018646340088a60818700041398a15042e12ea057ca6312c2299c90c8bbd1a66030c4624083809641b4580906880a7039c029816300d202bc081800106be058406386fd20ca49340c380550106177c02880ed191a15f400988db125219d402b84dd08861c6c90082c50ad5020e0b38161018e1bf483281870d86038c10981fb041a020c0468ed705b6084428d836f0ac9020e000835f02c20c3c041828b03d2064a073c05301ce2b345348a8f158a4934562807320da23c42be80130c620eb41d585970a3e4ae2073c053015e039c5358a910f2e00044be835f00aa288c03980318afa18c48348bc301ba00c2075c30f0171039e000835f015e014c37e8b3b0f2e039c54c8a7300e601542be863114562f0c3f98319006102e600083b510be0d7c50680b90291039e59d80af00a6039c07480ea81db00042ef8435191a0b82075c0010dfa0d7c5308055043a352c02b8127041a2c9c5ad8a5f0886177c64684dc81cf2cec05780e701d3096c03940e780021bf4832835f042a217c1da830f14da033e50680b98f761f9a057c053015e01a40b08103018e045c0b18839017212ec0f440c982c2031c0b18cd3061e03b413380c702c21bf423c80cd0e661fd407181f303f502be0258b3b00a602bc5668ab922aa1b9c2b88148815f012c0678b3b00a616d40578ad515322b0c5398a45047a1e5c37e87950d8a16ec4d6889717861fcc2cc85970632059407540af9676014c06480e70f2e02e4057825b09762d5a067ccd300a62cec0678ad515322b0c5398acd047a0c3c362878b02921e5c022893701d203b42be8e850c362f0c0b2859681db00044d1823b0b9a175430481270ede1eec6c4804281d31bf423c80cd0e5e0b9454385390f61033e000805301922cec0678ac515722a3c8aa924d0d8a36e467088210cea0e8c1d5856b0a3e264c2cf40cf80a6032459d80cf01cf2aec548878b041e0522067c0010f2e0c3c66980b904b602bc3cf8b57134608ec54680cf0b9a17543048127008615b4282855a819f000437e836108f20334399805914f609048da40c9809629ac5308a67035629a46348ce110421e2c078938b0c3d014e02980bf90be00042eb90a1086a02fc32c83e30d46310c8e188c10cc208a48c840bf80020ed41af85d721420ec49e5807d11820abc01a406d8bae193c2d6806d0b51024e25a800080db1a6c21a82e1233e188c25d8d4f09f210fa029c5b500a605840348103018e045c37e8c6900da01c40b38001011a040c0b080c718d2045c6dc86fd20ca024c467864111f2061c05c81e9097619f45c283d3076209047d88bf1009a2db414184890e363ac421782c5072612e205cd045105e029e120807787a61d32036c10300d236e413381450002040c00bc4bb002e2e12029c00100da01c459d835f00e6001c02983a3075a0eac19b8339041a0364058807714562914053895b150d029e2c784ad014d02c60258acd157202ae315819a814f16d403b8ad51586291437e896b0c561e545ad80450b4223dc33d88ed0506144422c861480ef096c0d78aba80e300044f38d5e80db00041b08073000e014c1d183390cde0524000809f08c2147432c8bba800f001c5394053904218ac31b8abb12ea2b0c1278ab880970c74000401387ae029a008d10b05d1003e25d8ac680131a5c75d400781ca299a000c009000e00040f88773001e45ec0ba863e801f0004003800903e2217c1a8805303da004c8a0817d0bde1e8c4e1815d02b603f46bc81c88013002433580090412001a004c007000244041ec80cf0002001c88083d914a205fc3b983590f920d440048a4714ba03e47c290b30f7e09848d2849d1cd212ac0394007801e001c0678001027201b43b983d902e9003e0078001000e203c067801107b20032008c00106a221241f38813061e01c49ca400f800e203c00680070002203c067835707b2002c949816680170c3c42484b1102a0fac2a586b8800f00041a88011015618fc003862906a61c4c187885f00ee00440558007001e1a5416685e700961a64155800a809718fc1718000800f) (ReplayFast.packedGroup 6 0x4e2406d41138292043e000875506be4c9429986bb052e124c082c121102103463aa8499000230cc33640bd800a00046878755014e42a42b981490f6a104a053c001057a1d541af93251a1e4d348c786bb04720b2c0bc40a19876000200fc00106ea274200dc00101fe31448e2400580020014134801f00360012029cd0d01b5006e0b08053101e0614036800110920d7c28c900904ca1dac00d894880db21fc000405380022fdc258881502162794135401f80020014134806d000a203c567897d097a2aec00f8053154101b6000800504d201b204bc61b143101b604b806d01420012001c2d10f4a000a050c0011092306c407835f07ce146402990090482273c132819716fe1e7c3b089de812f0004002826900da00140008375183612f428c84b1102a03f433b89e504ca1dac85e8d5f01b20884834920a80db210c0024053800221241f3851917ee075c093854513fd006e000884906be0f9c28c8d5f048240248cc879f032e075c4e7401398360002007cd0b022d001600281610026003c00d8053020603dc09281b880a7058c08180d1022d006e0078065000a040c00981170cfa003c03e80df1a1a160c0da40138002003c0028069007a004c0b083b5024a047407a80e307e6037c10580528027040c0b084bb03d2061441780a719250016000806d0026025c54c857d0c622b540078c1b148a29cc4c68711000a1b0c07b812515522a1c6578ca909061114912868b1b62355434780bd0036044a04bc01315aa003c036806500fa2b0c5548d0d0faa160c6318a8680db0004009800f183629145398ad50e2200f400280f5020a0ed408e8aa91e022a1c1f980538ca22f2c39c400580022a641af898d047a20841d183ad07563ff419b8b1501b208342cf85990a3e327c3f68537000a3afc440403d821e008602980f8802701b401e800f0042046c09180010236217c1af83b5024a004c03dc00100f601e40f583c503c5004e000804b023604941da835f10be0fcc009852d0e7219dc41688310f3e0f4c3f0871d06760cdc06c823f20d204ac13c8a91005a29d2009c00107e604d4009811b024a0ed460d8711210e02844a1813b0c4a025c0c68aa08277088439c852f0cee139c41686150c6249b2050c50d0eea0284312821e826b26144b440a180020ed41af87390a5e13fc2a886590c16028409091ca824b00041da835f18361d8407e8057024a01ec1e28fef2796117c32c848f09bd04960e080008247003c032c00110be0d7c1da8df507e611b433090870b6214bc04d84f70e4a1964199841d08360794032411b8fa61f64415811b0002306c06d822125de482c5d08082823700043ec87d310560d7c6fa83f30a1a11b468684d50c4a20841d1838d22e218648e6853d044d041608e811a8197048c0828125000211b4232871d01950496000864f0e4a16c44c8809b0aea13f444c41238002193c0f583c50202069c2d8902313d9041686e800080430004036800f020a217c1da810f023a0fcc08d86510e7219dc34e86a1105a1964021879f060e0abc01082fa823b000442f835f00f607ac32a93cb0e6e196208dc001183603f402b84bb0ec20ed442f83f30d6a144c3288469060e0f84297854f0fa1043e00083b506be37d432783f308da421c29787c50b610416000800f183601b401e80f901b612ec0828985021d04666ed87ba821f00dc40d863b038e025c550410d80020d7c5bf80fb07e61c7c231815881b71d8407e860300ae036c000876106be42a41f98d991fdd04165448a8d24da327207ec00106be1d8415c40f980020d7c6fa83f308da195c68684d481db0eac29b8005044e0e52074c951000101b6074806d001e03b407bc00118360d7c1da8055015208746a589bd024e0a1c12587bb0e3a45fc28e806481db000407b837120da0e8c07640f780020d7c60d80f7015226f407c91cd078a020c7fe910f151903e600091cd01063f4c5468e2b1ff903de000835f15ca04244f387b907fa0cda074c0e900da003c07ac00118361a6c1af8927076a08746a580a9137a08d426b91b707e62f7427e862281d301b401e800f0002306c1af80ab01d229fc55d8a91147a18ec41083a31ffa0cdc06c820d13ce256c51140e9800202ac1af8c1b01d201ec07980a9137a118c27e8fd3097611047fe8479074624548f840f3800201ec17a810913ce223c6ed823b09f21c9401186d7185a188a074c001249a0d7c85483f31ffa05ec9ac80d9043a473408584bb109a07fc51f40ab80020d7c60d876116fe36644de406d815601b2067c0cf000102ae03e800e8107012c055407d8002306c1af8df507e601f42369087137a30ac14384ff0a3a276c32c83b080db01b400780538002306c04a835f098100f6025800f00a6298c0418a61271a03a401e906c81d3298c0418a61271a00ce0008a6114c6442c1768a6714d6306c0198a2f056e11fc26b8a6d03ce493c33b83b50e71020e5318a6b1e2e0c2c0418d0d0121020e00086c314c629ac200864f14be2c3424181bb142a00045358c1b003628ba029c96100a62984074802f8c6241b42be82c7005e020a078c00101db443c7fe40e9801e00045358c1b145e039e23f93a280a70004007805314ce033e2eb90a1219e01f41f940cb8136474a04ac9830001014e0008c1b05cd00ce000896114d61c4460d800508fe))) (q (q (ReplayFast.packedGroup 6 0x4c46ef401d810e005400280730e2203e401980c505da12ec0e38791003a0d641898a3c8067000400a808700e603e406d85ff13861c4409580fb09760fcc2868033006e007609a86c51b7200fc3418687240e007201fc03f105a18ec936405d8002196446c8811167e469200ec0ed104100560008015000a017404e801d00fa013c05580c510420e8c7fe80d91d0a25a40418a9881570004002835113ce133a00ec00116760074095807115ca186c1e98a99170a2a3200ecb3b0162031400e808306b2291204ec00100ba00141a8809d018a01cc01e84bb015202ac4de86090196196403383b1060e09040bc83a3104208f43fc863b2325032e34f8d8c818b28e41ac8a1e813b000402e80710212279c09f84bb029203cc8c8405d8002005460d805d1676021c05882550166020c04e8a871c8e2a62059cabb049e2b0a04ec00119a6019c60d8b5f02920e8c3dc84e11ff9021e0008c1b00e501760008cd300ce306c187876f00ba0522033c00124ce204202ec56d0f721f9202cc0010bb2027c2b98467033d00764aa8a231456287c362824e802b29cc0008a6714d6005460d8a2f01ca039a00aca6701ca01ca003c00104e607b40b1815301b20862002c00701660012004c0010206002406f868d0e8e20c2004c001225e040c00490f107a620bc5c2879f059e045a004c00106be2e0c1d88ae5021609041128c7b0511001e002800901860a1c0028009002a001c081874b027a03140b1810d01be070c08b84d700b900560048005013a000404381332712343c06880da8013001c063810300d2001403381630012038c00e8263018e038c109857d240208647238faf030e1ca400a80e901be09640c740158426038c063818702ce016406e828f011a0054484890b10d215ac1628b26803b058c109801d0002217c1af805d0846189432882430b3e42a4641401d82c6038c109801d017b045c0638103030e037c0fb81151779007607180a7023e049c0b380590c120a3c0468d1b08f20a9c34f85cc8013001c0338163018e040c0348005001200740b18187021e12bc0c2825901bd00762be80c7022e19f4313801d170a1bfc39587f28013058c0638103030e02f436184bb048a06140fe80df0416424c18b8e91001219243b38e3f0ce902f60b18117018e040c0c3810f03fa034406f81f70435019e0038103000a019c00d80bd170a411c08b80bf01bd006e00083d320560d7c1d88b8304c2042c00d899f01b2089205ec00700ce001405e800104e6059c327885f01c60d7c05f91010ebe02344cf80d9044a227c08581d50e6e204205ec001000e040c03480c700ce038c08b8db9030e001425d81850f1a1e3c0e29101011a02f406580df03ee2ef428b83d3098a0ec45c18241003614ac0b340cb80020d7c08b806911a2029c0b3810b009a07640a040bd8a6e1d6c1ca40a78bb608ec0444067800a044c033809d821e0a1a033c0010eaa0d7c15e8601013a029c3af8057238a42a489a809a80c300042d885ad0e3a2c92003c001000a001c3a58b7f00ce0014003874b0196041439480bd009e088c03040bd817a032c002806f000d04163a5811a80cf217c15081e500020d7c0828d2480bb0174033406f80021d2c09e835f00de00043a5871f23ba2dfc080810d020a3ff40ca86230e821ae409bc1cf10210416000874b0e3e42a4624846308261efc0828d78821b00041af8c33196a009a080c00106be4e244e1874b021a277461985fe8197000400380cb0009035e00080cb92e642a43a5813d00fe04047fe40c5800225cc854874b027a01fc08090230196196c2d883390b5a11941ba81710c0e035c61985c90cd9030e3a5813d0a8209bc2684007800e0522044c00106be0d2c5c185d507ca3792033c00106be0ed439c86a10d3a097a02ec0010d36217c1af83b50dee07946bc805d004e4f2c27c8db480bb43c4245403994be29840448a68800f001c002880f09761dd405e872900720884022818f005229dc0338a9e808b2a6492b805d155100a653a8a9900522a2201cc0050072001c0a18007017a001440784bb0eea1ca402281af0c561f544c68acd150e2aa43cb8e07026e030c60780c510d1050e000835f1bea1ed442f8273076a1d7c46e88e9238a0ab403f809b09fe1e22022ca9d14f600a4561403980021d5c4d44007800202f400280450072203c3da84bb06be001c42f83b500aa23a43f388dd02860cdc7db83f91705050e23b82390f12158c8ce8042800f00143948007009e208416380610afa167430d80310161018654c81af1519013e3188060808b1ed43ab830f1866348429192d6807312ec002880f017a00e400089ab017a163c002872906be02fc00391cd0162013c41083a3075a011419c8337115603641068143150e29144ad8a2a828706bc9df8a39143e227c53d404f8096473431586370c6a28e450f8ac314f61e5c02740398eae0c3c01c8c331a86148c2bc40b3809602ca04ec001013a027c27c84670ace195c297413f8d3e3c1a09ecedb000104ce00087551db635fc03f865500021d5476d8d7f00fe07ac257885f0226048c39b8d7900860c1c099413b8eaa2f5a091c85f03ca1a8439f4113925205f205ec0bd000a044c02fc00110be0d7c257805f1afe164208dc0010f7a0d7c5fb81972132073c9a79058817b001405e80d10226) (ReplayFast.packedGroup 6 0x1c0058005101e02d200ec843000d002e003806d000e04e4005401780020fcc03c8fd6802b1efc2b487e4800f000400a800506a2005c42f83b500360094003874b027a017c03d807f253e1f8439c87bf026e35e2003c025002a00141a8801700364404003810301020af40228086800f009400a800506a2005c00d9101000e1d7c02b801d012200b409a8073005200e41ac8797006228ca016c0010276028c1f288112796048422d849312dd001e0128015000a0d4400b801b02560af404380290002058c15e8213000a0d4400d80df010e08844ee87bf014a44044e183b5000e166c65780d90c4a1ce49a78ca3238900a600a8729007204d412a861b151229d40778028804b00540028351002e006c8808065028602d200dc00100aa02fc01689e901461efc25086a300ea328c8668088802f005400280252202005c0818ac301020af400d81011e85006e0009171074642a45af8973097602d200bc015004a440400d801701b6030c143806e802f006c00a80252202001400b806902c6007415e80bd01c5005e00a9101000a005c00d8025025604d403980278c36020c546401b8002005400283511bea006c4b983f2803700548808025000a009c00e81f7057a006c4184027a202009c00bc0170189009e000910106a227746ed80ff1abe471423b8261233a0d2c89c80b4804b00540028025005a009c081898d14e629140408a9906b2047c30d80a6804f00540028351005a00cc00e8015005a001401283510066031401b8609007e009c1e990f11b2e20c2013c001004e0ec45c180cb04c2041a01bc0d1002900ce0008e9d1bb61b2408f83d3106219dc86d402d8eae2d045024025a20204344d5874b018a007400b8080803b02341ac8166802f024401f878b097646bc51f4015800a0d4400a802502ce0d64046802d002e000460d81610206038c00e8163061e217c50683b5030606146498241051608340fd401d817e037c43c8001013e198425a80bf061e217c50680850dc200cc419804309f2188c8cf801c806704a405b8dfb23ee0ecc31140178002005401680e302c20014012816706b2023460d80c70dfa040c034811719c231a46dc8145002e058c13180c90179005e0008015000a00940b38359011a058408b8c1b018e1bf40818c6900d236e40a28ce1002e02ba016c015000a00940b38359011a24a4016401980320002016c001002a0584002802502ce0d640468c1b018e1bf40818069030e045c6348ce11b720514016816310720324019402d800200540b0811702060014012816706b2023460d8ce1015e033402c4025802a0584002835100d200940718103005a03a4043887901bd00b6000801502c200141a88069004a04ac081811701321b24572824107a6324c5c281bc804b00040958161030e03f406386fd005a09cc61c90f7004a021c0b180df041619dc31284a700961fcc654891106320c5c2d5402d8002058406386fd0206061c08b802d02c620e44d18ce10067037c0fb812d177900b60008047020601c48b88d5f03ee0f0c6428077106100560338033006e0014024808101160054110802d06b228d43469378802b0124019808b006e00140408067002a01940488051011d022e00280330092020402b8067006e00541a8812500222cec04b8359147a28ec12d8a2e802300041da85eb00223d2c33083c3279646447fe86590452169c98d809a8023000442f8fbf0022008c6f1880b2152469c7fe4049800200541da8067006600dc42f800506a204ac13981ed0092022c03d83f3005a2b545548a8715320274296872501e20ccc100810b1aa9027637b8677197d022e022802d81c22a445448a750d1a00b2024c00100ce00dc00a8273044207b4019885f16d203f433b804915aa26345398aa9159a2a6437e84a7004a18940f6885f16d219dc3cb87950791012601280fd03da217c5b48677000a02e4000827301a6217c1a881ed016a01ac293808b083a0f943dd80490f11022e00083f9105a1e7c3c4826f076101ae000827301a627f2033c001006600dc00a800506a20ed408e80870102022c035806701720fcc8bf86510f3e2e6439c406b800a01941a88087097601aa045c00506a2005401b81250116019c05c409194760d6451040678002021c08e885f060e0c3403384d700fe1cfc0918411008613e49aa86228117000432785eb002216a42d68467234d021e00083b510be07b48a080670dee194426b90a9061a05da033c69d11c101460488b3b04b500de0008033002a217c0028351076a02fc01b80f7006a178405a80b90fc20c1c3dc8066806b00040748057017e177c0288c8d09ba00d4069852d215209fc04591de806b00042ef8051191a03a402b84dd10be40dc62180350cb22cfc9e5845b137902065228359145500de05f80f500e500ce0008c1b061e02e400a401d899a3ff200ac015000a0074019803700a602045438ad511662b0a040c03f01022aea01fc4ab01060d644ac4037967600dc3ea862b01061b3456a8aa9159a146c37e80ba806f2ae45338255016500ce000801d002a306c0198ad5131a2b0c5548acd0dfa125a019c001002a007460d826700662aec55c8a6712ea2a7437e85830d1a1fcc4188f1717860c641eb83d504a100ce59d8082803b000400a800506a2007456a807301f23c0411e8a990976)) (q (ReplayFast.packedGroup 5 0x640a58698802f02fc00ac0070002000c00282cd0027020c379400f8002016a005c8170013000400640078002000c2f384bb0539001600086d480070604000c00510260004003800300160004002854d1a1e0022005c00b00060004002810300ca003c40b81e8801700f400040038002001c0018001002e00141c38013010200b40328051018a25cc0728020800f001400f8017004e00b4027803102d62faa001c00700060004033874b027a001400f8017004e0f6c0278031032a2b8a003c001000600143a5813d12e600b403f4003800a000c2a68017239a00141c3802e80070014000802900ce01b4005803d000e005c8e6806500a601a411980030039002e00080050052019c0368017239a002a001c04d002e4734041835b15aa000c56d400b819e00140148007002e015c00f803d0096009c02780690082083406c895b0039001e00b8005070e28ac511831f144900060028813002a005c0008005000e002c00d802717d61d7c01f400b90be010a003c00b020600040b18005070e045c0a78006802b002c0b08067030a002c06386fd020600141c3822e8003001c01d8067002a0014000802a8077001440980070016019c08181e9008a005c02a8057017e009c008803a80ab217c002801f07b60182022c00b001d010e002801f00bd00ae00b8005003e009c02583db17d611dc2f44001803e00b4013804b07b62fac01584770742000406a401b804e006a00ac005003e005c3ab8055008a010c187801500be04bc42f889d15c501b60028387153209245484069948a020c51c4067902e0012000c6b10001018629f800080bf2164000405984e6000202ac169000101461f98000809f3ff4000404ba31e0002024c3fd0001011e04d8000808b027c0004043877e000201fd0cd000100e619d8000806f47140004033a3220002018c0a9000100b61e0800080532d8c000402786be0002012c3370001007e1db8000802f00144098001002e00148fe816306ea0edc19c80d9000e142c149401780020dd400283b7067203648fe812b000e142c00b906912d100760028387150e28c453f847f1501005e30d80271531002e5b98004800f1534002c001000e09a401280070016001400b8351000214644249009003a02a40828264803b000428c8df507e625cc23680c0802f00040058007097a00a4000800b000e0fdc00e84b1097a005c0278519000a0d4407e8101102a27943b584ce802f000400e800b000e00141a880ff217a000404a80a101fe2fdc28c8017003e469423680610a4e110439d8265014a12a200ec0010016001c25e801d00532fdc1fb810b023e045c6ae80de804b) (ReplayFast.packedGroup 4 0x800d000a0bc4001800100120014056810f0e7a191c00386310cbe00040048005015a043c34c85e70c8e001c00d8e470de5002600280d7000219ac00086eb0002002416680050e52002c34a800f0eea063c25d400f800202b2005c005004e27a405187bf0942328c01b919f008e002c143851d0a0611843c484770065002e34f80cb0a02168c3114009a2020016000866b0002003440b80010bda0024007800b000a0004166801500210016004800f001603dc002800300020b34009800e802b000400186470c621d84111400b80020024686800f059a17b4005801180020ea434a400b801e01f4004c00b0002005400385ed059a0bac0088647002e1c4c00c86950d1a32fc34c8009003a000416686950d1a17b42f386470afa18a4253801f0b7a121c4a5903b1efe018a00fc001000600142f68695059a1a342f386310afa1eac3d6903b0b2e0444229846f122100762bb885f2602034c08c885f004e07b48a0806b084e0ab4357826f0046017401c80250092051a00cc017000e004400a80010006179c323857d0c62009c01a8018802f005c00a40198002191c5898698802f03ac00140118002005400382cd002e1a542c1868d003200042f6805900ae1a540138011061100660008007059a00542f680010126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458667 : (runProg 6 (evenMask 217) (s2458667,get4 s2458667 0) p2458667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h64 h91 h96 h120 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458667 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3102 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z4005,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1619 96),Z2271⟩,⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z4108,Z984,Z984⟩,Z1752,Z2387⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,(R u96 Z1191 96),Z1889,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z641 6),Z3929,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1419 96),(R u57 Z2074 57),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z4025,Z870,Z870⟩,(R u96 Z1638 96),(R u125 Z2318 125)⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4126,Z1032,Z1032⟩,Z1789,Z2412⟩,⟨⟨(R u91 Z512 91),Z3754,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1272,(R u54 (R u6 Z1925 6) 54),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1475 u89 89),Z2154,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z3295 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4045,Z898,Z898⟩,(R (R Z1687 u105 105) u113 113),Z2345⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4145,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2434⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3866,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u91 Z1354 91),(R u7 Z1977 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z939 91),Z4079,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1724,Z2366⟩,⟨⟨Z431,Z3609,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4167,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1849,Z2468⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,(R u91 Z1403 91),Z2022,(R u120 Z2685 120)⟩,⟨⟨(R u96 Z771 96),Z3987,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1564 96),Z2255,(R u120 (R Z2906 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1623 96),Z2275⟩,⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z4113,Z998,Z998⟩,Z1768,Z2392⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,(R u96 Z1200 96),(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z648 6),Z3935,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1429,(R u57 Z2081 57),(R (R Z2749 u113 113) u118 118)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z4030,Z876,Z876⟩,(R u1 Z1647 1),Z2331⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨Z1043,Z4131,Z1043,Z1043⟩,Z1797,Z2416⟩,⟨⟨Z522,Z3773,Z522,Z522⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1944 70),Z2594⟩,⟨⟨Z686,Z3955,Z686,Z686⟩,Z1488,(R (R Z2164 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 (R u96 Z3299 96) 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z4051,Z911,Z911⟩,Z1698,Z2353⟩,⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4150,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,Z2444⟩,⟨⟨Z557,Z3897,Z557,Z557⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1522 96),Z2205,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z4083,Z953,Z953⟩,Z1731,Z2371⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,(R u71 Z1139 71),Z1860,Z2473⟩,⟨⟨(R Z602 u5 5),Z3917,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 (R u91 Z1407 91) 96),(R u120 Z2040 120),Z2689⟩,⟨⟨Z778,Z3993,Z778,Z778⟩,(R u96 Z1569 96),Z2259,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3143 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z4015,Z849,Z849⟩,(R u96 Z1627 96),Z2289⟩,⟨⟨(R u7 Z297 7),Z3412,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4117,Z1002,Z1002⟩,Z1774,Z2396⟩,⟨⟨Z481,Z3697,Z481,Z481⟩,(R u57 Z1223 57),(R u6 Z1912 6),Z2541⟩,⟨⟨(R Z656 u142 142),Z3939,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1439,Z2124,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z4036,Z884,Z884⟩,(R u1 Z1655 1),Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1803,Z2421⟩,⟨⟨Z530,Z3816,Z530,Z530⟩,(R (R Z1295 u58 58) u154 154),Z1958,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3959,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,(R (R Z2168 u105 105) u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z163,(R u96 Z3303 96),Z163,Z163⟩,⟨Z925,Z4055,Z925,Z925⟩,Z1707,Z2357⟩,⟨⟨(R u65 Z396 65),Z3555,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1105 u118 118),Z4155,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1837,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,Z1375,(R u71 Z1999 71),Z2677⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,(R (R Z2220 u105 105) u123 123),Z2858⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4088,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1742,Z2379⟩,⟨⟨Z450,Z3639,Z450,Z450⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2482⟩,⟨⟨Z613,Z3921,Z613,Z613⟩,(R u91 Z1411 91),Z2048,Z2693⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,(R u91 Z1573 91),Z2263,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z4021,Z860,Z860⟩,(R u96 Z1634 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4122,Z1022,Z1022⟩,Z1780,Z2404⟩,⟨⟨Z504,Z3745,Z504,Z504⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R u54 Z2560 54)⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u54 Z2775 54) u56 56)⟩⟩,⟨⟨⟨Z88,(R u125 Z3241 125),Z88,Z88⟩,⟨Z894,Z4040,Z894,Z894⟩,(R Z1661 u161 161),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1821 u44 44) u164 164),Z2430⟩,⟨⟨(R Z548 u140 140),Z3823,(R Z548 u140 140),(R Z548 u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1968 7),Z2627⟩,⟨⟨(R u7 Z703 7),Z3963,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1509 96),Z2185,(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z189,(R u120 Z3307 120),Z189,Z189⟩,⟨Z931,Z4060,Z931,Z931⟩,Z1718,Z2361⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1844,Z2463⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,Z1395,(R u71 Z2004 71),Z2681⟩,⟨⟨Z752,Z3981,Z752,Z752⟩,(R (R Z1555 u27 27) u32 32),Z2251,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4104,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1746,Z2383⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,(R u71 Z1156 71),Z1880,Z2486⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,Z2059,(R u54 Z2703 54)⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1615 96),Z2267,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3103 u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z4006,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1620 96),Z2272⟩,⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4110,Z986,Z986⟩,Z1754,Z2388⟩,⟨⟨Z468,Z3665,Z468,Z468⟩,(R u96 Z1194 96),Z1890,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1420 96),(R u57 Z2076 57),Z2712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3187 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z4026,Z872,Z872⟩,(R u96 Z1639 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4127,Z1034,Z1034⟩,Z1794,Z2413⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,Z1275,(R u70 Z1935 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3948,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2156,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z4046,Z899,Z899⟩,Z1693,Z2346⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4146,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2435⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3868,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u91 Z1356 91),(R u7 Z1978 7),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1518 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3318,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z942 91),Z4080,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1725,Z2367⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,(R u7 Z1127 7),Z1850,Z2470⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R u91 Z1404 91),(R Z2034 u56 56),(R u120 Z2686 120)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,(R u96 (R u91 Z1565 91) 96),Z2256,(R u120 (R Z2907 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4012,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1624 96),Z2276⟩,⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z4114,Z999,Z999⟩,Z1769,Z2393⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,(R u120 Z1202 120),(R Z1904 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R u57 Z2083 57),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z4031,Z878,Z878⟩,(R u1 Z1649 1),Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4132,Z1045,Z1045⟩,Z1798,Z2418⟩,⟨⟨Z527,Z3810,Z527,Z527⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1946 70),Z2606⟩,⟨⟨(R u7 Z688 7),Z3956,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R Z2165 u105 105),Z2823⟩⟩,⟨⟨⟨Z141,(R u96 Z3300 96),Z141,Z141⟩,⟨(R Z919 u27 27),Z4052,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1701,Z2354⟩,⟨⟨(R u1 Z385 1),Z3546,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,Z2450⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u71 Z1993 71),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1523 96),Z2214,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z4084,Z954,Z954⟩,Z1733,Z2372⟩,⟨⟨Z442,Z3633,Z442,Z442⟩,(R u71 Z1142 71),Z1863,Z2474⟩,⟨⟨Z607,Z3918,Z607,Z607⟩,(R u96 (R u91 Z1408 91) 96),Z2042,(R u120 Z2690 120)⟩,⟨⟨(R u96 Z781 96),Z3994,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1570 96),Z2260,(R u120 (R Z2911 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z4016,Z854,Z854⟩,(R u96 Z1628 96),Z2294⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4118,Z1003,Z1003⟩,Z1775,Z2398⟩,⟨⟨(R Z495 u27 27),Z3699,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1225 57),(R u6 Z1914 6),(R u54 Z2547 54)⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,Z2126,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z4037,Z886,Z886⟩,(R u1 Z1656 1),Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4137,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1806,Z2425⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,Z1312,(R u7 Z1962 7),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3960,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1502 u32 32),(R Z2169 u122 122),(R Z2831 u56 56)⟩⟩,⟨⟨⟨Z164,(R u120 Z3304 120),Z164,Z164⟩,⟨(R u91 Z926 91),Z4056,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1710,Z2358⟩,⟨⟨(R u65 Z399 65),Z3582,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1839,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1389,(R u71 Z2000 71),(R u120 Z2678 120)⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,Z1534,(R Z2221 u123 123),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z974 u52 52) u148 148),Z4089,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1743,Z2380⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,(R u71 Z1152 71),(R Z1875 u5 5),Z2483⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R u96 Z1412 96),(R u120 Z2049 120),Z2697⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1578 91),Z2264,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z3155 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z4022,Z863,Z863⟩,(R u96 Z1635 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4123,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1783,Z2409⟩,⟨⟨(R u91 Z506 91),Z3746,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1237 u27 27),(R u54 (R u6 Z1921 6) 54),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3251 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z4041,Z895,Z895⟩,(R u65 Z1670 65),Z2341⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4141,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R Z1822 u52 52) u164 164),Z2431⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3824,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1971 7),Z2630⟩,⟨⟨(R u7 Z704 7),Z3964,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1510 96),Z2188,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z190,(R u120 (R u96 Z3308 96) 120),Z190,Z190⟩,⟨(R u91 Z933 91),Z4061,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1720,Z2362⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,Z2464⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,(R (R Z1396 u27 27) u32 32),Z2005,Z2682⟩,⟨⟨(R Z760 u32 32),Z3982,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 (R u91 Z1561 91) 96),Z2252,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4105,Z978,Z978⟩,Z1748,Z2384⟩,⟨⟨Z459,Z3647,Z459,Z459⟩,Z1158,Z1881,Z2487⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1416,(R u57 Z2067 57),(R u54 Z2704 54)⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1616 96),Z2268,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1621 96),Z2273⟩,⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4111,Z988,Z988⟩,Z1760,Z2389⟩,⟨⟨Z469,Z3666,Z469,Z469⟩,(R u120 Z1196 120),Z1892,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R u57 Z2078 57),Z2719⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3194 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z4027,Z873,Z873⟩,Z1640,Z2329⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4129,Z1035,Z1035⟩,Z1795,Z2414⟩,⟨⟨(R u91 Z516 91),Z3757,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1277,(R u70 Z1938 70),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2158,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4047,Z902,Z902⟩,Z1695,Z2348⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4147,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1828,Z2437⟩,⟨⟨Z554,Z3895,Z554,Z554⟩,(R u91 Z1365 91),(R Z1979 u167 167),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1519 96),(R (R Z2196 u59 59) u171 171),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,Z4081,Z947,Z947⟩,Z1727,Z2368⟩,⟨⟨Z434,Z3611,Z434,Z434⟩,(R u7 Z1129 7),Z1851,Z2471⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,(R u91 Z1405 91),(R Z2035 u56 56),Z2687⟩,⟨⟨(R u96 Z775 96),Z3991,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 (R u91 Z1566 91) 96),Z2257,(R u120 (R Z2908 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z4013,Z845,Z845⟩,(R u96 Z1625 96),Z2280⟩,⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4115,Z1000,Z1000⟩,Z1772,Z2394⟩,⟨⟨Z475,Z3694,Z475,Z475⟩,(R u120 (R u96 Z1204 96) 120),Z1905,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,Z2086,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z4032,Z880,Z880⟩,(R u1 Z1650 1),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2419⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),Z2613⟩,⟨⟨(R u7 Z691 7),Z3957,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,(R (R Z2166 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨Z161,(R u120 Z3301 120),Z161,Z161⟩,⟨(R Z923 u27 27),Z4053,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1704,Z2355⟩,⟨⟨(R u1 Z386 1),Z3547,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z565,Z3899,Z565,Z565⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1994 71),Z2675⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,(R (R Z2217 u105 105) u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,Z4085,Z959,Z959⟩,Z1736,Z2374⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,(R u71 Z1144 71),Z1866,Z2476⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,(R u91 Z1409 91),(R u120 Z2043 120),(R u120 Z2691 120)⟩,⟨⟨(R u96 Z784 96),Z3995,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u91 Z1571 91),Z2261,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z4018,Z856,Z856⟩,(R u96 Z1630 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,Z1777,Z2399⟩,⟨⟨(R Z500 u27 27),Z3703,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 Z1226 57),(R u54 (R u6 Z1915 6) 54),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1442,Z2135,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z4038,Z889,Z889⟩,(R u1 Z1658 1),Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4138,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1812,Z2427⟩,⟨⟨Z535,Z3818,Z535,Z535⟩,(R Z1316 u89 89),(R u7 Z1965 7),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3961,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1505 u32 32),Z2170,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z187,(R u120 (R u96 Z3305 96) 120),Z187,Z187⟩,⟨Z928,Z4057,Z928,Z928⟩,Z1715,Z2359⟩,⟨⟨(R u65 Z405 65),Z3583,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,Z1390,(R u71 Z2002 71),(R u120 Z2679 120)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,Z1549,(R (R Z2222 u105 105) u123 123),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4102,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1744,Z2381⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,(R u71 Z1153 71),(R Z1876 u5 5),Z2484⟩,⟨⟨Z619,Z3923,Z619,Z619⟩,(R u96 Z1413 96),(R u120 Z2051 120),Z2700⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1579 91),Z2265,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z4023,Z866,Z866⟩,(R u96 Z1636 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4124,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1784,Z2410⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,Z1269,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3253 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z4042,Z896,Z896⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2432⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3825,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1974 7),Z2639⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1511 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u96 Z3309 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z935 91),Z4062,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1721,Z2363⟩,⟨⟨Z425,Z3603,Z425,Z425⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,Z2465⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,(R (R Z1400 u27 27) u32 32),Z2011,Z2683⟩,⟨⟨(R Z763 u32 32),Z3983,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1562 96),Z2253,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z4106,Z980,Z980⟩,Z1749,Z2385⟩,⟨⟨Z460,Z3651,Z460,Z460⟩,Z1163,Z1883,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z635 6),Z3927,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R u57 Z2070 57),(R u54 Z2706 54)⟩,⟨⟨(R u1 Z806 1),Z4003,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1617 96),Z2269,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1622 96),Z2274⟩,⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z4112,Z992,Z992⟩,Z1763,Z2390⟩,⟨⟨Z471,Z3670,Z471,Z471⟩,(R u120 (R u96 Z1198 96) 120),(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u57 Z2080 57),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,(R (R Z3210 u118 118) u122 122),Z35,Z35⟩,⟨Z875,Z4029,Z875,Z875⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4130,Z1041,Z1041⟩,Z1796,Z2415⟩,⟨⟨(R u91 Z519 91),Z3769,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1286,(R u70 Z1940 70),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,Z1487,Z2161,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z3298 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z4049,Z905,Z905⟩,Z1696,Z2351⟩,⟨⟨(R u1 Z382 1),Z3524,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4148,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1829,Z2439⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u71 Z1988 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1520 96),Z2203,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4082,Z951,Z951⟩,Z1730,Z2369⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,(R u7 Z1130 7),Z1852,Z2472⟩,⟨⟨(R Z601 u5 5),Z3916,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 (R u91 Z1406 91) 96),Z2038,Z2688⟩,⟨⟨(R u96 Z777 96),Z3992,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 (R u91 Z1567 91) 96),Z2258,(R u120 (R Z2909 u118 118) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3142 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z4014,Z847,Z847⟩,(R u96 Z1626 96),Z2283⟩,⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4116,Z1001,Z1001⟩,Z1773,Z2395⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,(R u120 (R u96 Z1207 96) 120),(R u6 Z1909 6),Z2511⟩,⟨⟨(R u6 Z653 6),Z3938,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1434,Z2117,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z4034,Z882,Z882⟩,(R u1 Z1653 1),Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,Z2420⟩,⟨⟨Z529,Z3813,Z529,Z529⟩,(R (R Z1294 u58 58) u154 154),(R Z1952 u118 118),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3958,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,(R (R Z2167 u105 105) u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z162,Z3302,Z162,Z162⟩,⟨(R Z924 u27 27),Z4054,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1705,Z2356⟩,⟨⟨(R Z391 u137 137),Z3550,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1835,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u71 Z1997 71),Z2676⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,(R (R Z2219 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z4087,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1741,Z2377⟩,⟨⟨Z446,Z3637,Z446,Z446⟩,(R u71 Z1146 71),Z1869,Z2479⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,(R u91 Z1410 91),(R u120 Z2045 120),(R u120 Z2692 120)⟩,⟨⟨Z787,Z3996,Z787,Z787⟩,(R u91 Z1572 91),Z2262,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z4020,Z858,Z858⟩,(R u96 Z1631 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z4121,Z1019,Z1019⟩,Z1778,Z2401⟩,⟨⟨(R u91 Z503 91),Z3743,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2551⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3240 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z4039,Z892,Z892⟩,(R u1 Z1659 1),Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4139,Z1057,Z1057⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2429⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1967 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3962,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1508 96),Z2181,(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z188,(R u96 Z3306 96),Z188,Z188⟩,⟨(R u91 Z929 91),Z4058,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1716,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3585,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,Z2462⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,Z1391,(R u71 Z2003 71),(R u120 Z2680 120)⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,Z1550,Z2250,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4103,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1745,Z2382⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,(R u71 Z1155 71),Z1879,Z2485⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1414 96),(R u120 Z2054 120),(R u54 Z2701 54)⟩,⟨⟨(R u1 Z800 1),Z4000,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1614 96),Z2266,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u54 Z3178 54),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4024,Z868,Z868⟩,(R u96 Z1637 96),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4125,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1786,Z2411⟩,⟨⟨(R u91 Z510 91),Z3753,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1271,(R u54 (R u6 Z1924 6) 54),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4043,Z897,Z897⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4144,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2433⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3854,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1321 u122 122),(R u7 Z1976 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 (R u96 Z3310 96) 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4078,Z937,Z937⟩,Z1722,Z2365⟩,⟨⟨Z428,Z3606,Z428,Z428⟩,⟨(R u7 Z1124 7),Z4166,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1848,Z2466⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,(R u96 (R u91 Z1402 91) 96),Z2016,(R u120 Z2684 120)⟩,⟨⟨(R u96 Z768 96),Z3984,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1563 96),Z2254,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4107,Z981,Z981⟩,Z1751,Z2386⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,(R (R Z1187 u32 32) u56 56),Z1884,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1418 96),(R u57 Z2072 57),(R u54 Z2707 54)⟩,⟨⟨(R u1 Z808 1),Z4004,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1618 96),Z2270,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458667 ok2458667)
