import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2312438 : Store4 := (node (node (node (node (node (lf 548883) (lf 35737416622121) (lf 16174948553) (lf 132507192107185)) (node (lf 1253401) (lf 855786745484361882) (lf 6241869901) (lf 17249018097)) (node (lf 14966595743) (lf 5033730115) (lf 1892579) (lf 3285391)) (node (lf 26940786663433) (lf 128107132035269) (lf 130857723052202) (lf 139654083887216))) (node (node (lf 630813) (lf 1080969475564880044) (lf 5503483924) (lf 811059)) (node (lf 50031738724379) (lf 139101174472861) (lf 1826911) (lf 3260685)) (node (lf 12953329821) (lf 55530505183301) (lf 1062977070778040484) (lf 117659019165736)) (node (lf 102816082665643) (lf 13893198019) (lf 16175177933) (lf 102816082665643))) (node (node (lf 1812127763) (lf 104465954029718) (lf 999917328870719638) (lf 2072701)) (node (lf 1286173) (lf 106115691405471) (lf 17114587343) (lf 3277089)) (node (lf 1351717) (lf 56630687883331) (lf 132506789404901) (lf 109963645616186)) (node (lf 7315234853) (lf 14832771277) (lf 69826572574823) (lf 7315234853))) (node (node (lf 10201768082) (lf 136901614182553) (lf 122610379350227) (lf 140203773386943)) (node (lf 12684861589) (lf 292768064666533936) (lf 14564335777) (lf 3162439)) (node (lf 56628003266595) (lf 1035945575865450695) (lf 136905372803241) (lf 126457259802696)) (node (lf 7449485359) (lf 16040730831) (lf 16040911055) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 745555) (lf 141303419363537)) (node (lf 252219172996694024) (lf 68723839311931) (lf 68725718605853) (lf 9482770506747171700928)) (node (lf 12819095703) (lf 13624713411) (lf 1859747) (lf 92369177608216)) (node (lf 252227970163589128) (lf 8560226109437932765320) (lf 68727060930661) (lf 252227970163589128))) (node (node (lf 1679517) (lf 3959840787) (lf 51682885648454) (lf 1859763)) (node (lf 87421711769747) (lf 1135011022429847708) (lf 69825364451359) (lf 3211535)) (node (lf 2617548835) (lf 125907571876035) (lf 1892455) (lf 1523770)) (node (lf 12550774955) (lf 1679437) (lf 15906676909) (lf 12550774955))) (node (node (lf 14161191059) (lf 66524816023593) (lf 119311441666201) (lf 140754468831452)) (node (lf 4093911069) (lf 140200686117039) (lf 122610245099679) (lf 3211559)) (node (lf 1315106069726666786) (lf 12027736550504854511682) (lf 136905372803303) (lf 131953878499386)) (node (lf 12684992683) (lf 15906611405) (lf 69826572574767) (lf 12684992683))) (node (node (lf 47830433718291) (lf 279256166205636634) (lf 121510733439131) (lf 140203706269886)) (node (lf 1302559) (lf 292766964886405152) (lf 1153043565163184288) (lf 3162443)) (node (lf 11342766243) (lf 44535120453641) (lf 9150666052579048063144) (lf 126458199326806)) (node (lf 7449600047) (lf 14966972615) (lf 140203773452495) (lf 7449600047)))) (node (node (node (lf 40134926082057) (lf 132503030849709) (lf 5839151123) (lf 141303419314385)) (node (lf 101715631349897) (lf 68723839311901) (lf 14832853197) (lf 3219847)) (node (lf 1318945) (lf 14161600707) (lf 59380406698020) (lf 109961363914776)) (node (lf 128105521160357) (lf 1486230763086635074) (lf 68727060930605) (lf 128105521160357))) (node (node (lf 1433759) (lf 12550824099) (lf 122609976631495) (lf 141303956185273)) (node (lf 120407060603027) (lf 69823350956091) (lf 12913288357382577569822) (lf 3326223)) (node (lf 3422904355) (lf 1026932878649893058) (lf 56631426072614) (lf 1785946)) (node (lf 12550758563) (lf 7315529805) (lf 132507057823949) (lf 12550758563))) (node (node (lf 12013756563) (lf 12953526425) (lf 16711884953) (lf 1153060608667254972)) (node (lf 6241624093) (lf 17114325179) (lf 140202699579551) (lf 3195179)) (node (lf 125905692598437) (lf 127007486189767) (lf 128108608430249) (lf 117660629778496)) (node (lf 15906250925) (lf 6376005711) (lf 17114734831) (lf 15906250925))) (node (node (lf 118207768879251) (lf 103916399648923) (lf 122610245001371) (lf 17249067257)) (node (lf 4228112411) (lf 141300197630113) (lf 6913040483) (lf 3342673)) (node (lf 15503532199) (lf 43985364615176) (lf 9150666052578913616040) (lf 126459138850916)) (node (lf 16040468655) (lf 1712209) (lf 62129856946225) (lf 16040468655)))) (node (node (node (lf 11275534473) (lf 132504104607917) (lf 14698569923) (lf 9445818464107209818288)) (node (lf 7969822186296669536392) (lf 139101174472891) (lf 139103053766813) (lf 3227913)) (node (lf 10805829789) (lf 1613893) (lf 128108474425541) (lf 1376296)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 13429788193594314162220) (lf 8560118005452542083208))) (node (node (lf 1204243) (lf 12416508055) (lf 999917878962176198) (lf 140754200232120)) (node (lf 120409073901723) (lf 69823216705567) (lf 14967070879) (lf 3162395)) (node (lf 12013854883) (lf 1630279) (lf 1071984270166999206) (lf 2031736)) (node (lf 3288703013) (lf 13758980293) (lf 139104127590605) (lf 3288703013))) (node (node (lf 1946329107) (lf 16711622809) (lf 423388948615282762) (lf 8523726910)) (node (lf 14832345243) (lf 17114325151) (lf 14832836817) (lf 3277119)) (node (lf 1368103) (lf 127008023109831) (lf 136904835899593) (lf 138551351017536)) (node (lf 8707709976289488486564) (lf 7449731143) (lf 132507192058063) (lf 8707709976289488486564))) (node (node (lf 10671546515) (lf 855787295844221098) (lf 999920078253801626) (lf 17249050873)) (node (lf 6375858207) (lf 9445602264933327044768) (lf 6913024035) (lf 3318163)) (node (lf 15503581351) (lf 114912455614601) (lf 16040681643) (lf 131956831289446)) (node (lf 12819226791) (lf 14027448521) (lf 62129789599792) (lf 12819226791))))) (node (node (node (node (lf 548899) (lf 62125695688745) (lf 1080978823360118984) (lf 141303419363561)) (node (lf 18143619768329) (lf 1548349) (lf 8389369947) (lf 141303956250817)) (node (lf 10671579287) (lf 5033746499) (lf 15504007363) (lf 3252619)) (node (lf 31338833174537) (lf 128107668906181) (lf 129757540335786) (lf 139654889193596))) (node (node (lf 630829) (lf 1080969475564880040) (lf 50583038361620) (lf 679987)) (node (lf 32437673615379) (lf 864795044787617948) (lf 69825364451415) (lf 3293453)) (node (lf 12953329817) (lf 6778593349) (lf 1044961022799544484) (lf 125355600674856)) (node (lf 11745468587) (lf 14698537163) (lf 16175177901) (lf 11745468587))) (node (node (lf 3422740499) (lf 104465551376534) (lf 14564384969) (lf 8389492828)) (node (lf 1946378261) (lf 12953575599) (lf 17114587295) (lf 3178789)) (node (lf 55528088969251) (lf 56630687948871) (lf 136904835916005) (lf 117660227125306)) (node (lf 7315365933) (lf 15906513101) (lf 62129856897103) (lf 7315365933))) (node (node (lf 10470203538) (lf 1116998273120665752) (lf 122610379350219) (lf 140754603065566)) (node (lf 14832345237) (lf 292768064666533920) (lf 1153043565163249872) (lf 3211591)) (node (lf 1324083581899038754) (lf 1035945575865442498) (lf 132506789159081) (lf 138551887888456)) (node (lf 4228243499) (lf 13893198023) (lf 16040911023) (lf 4228243499)))) (node (node (node (lf 1597603) (lf 62126769446953) (lf 680003) (lf 132507191877809)) (node (lf 252219172996677640) (lf 68723570860077) (lf 8389369933) (lf 3162371)) (node (lf 14966579351) (lf 14161584323) (lf 1876069) (lf 1245208)) (node (lf 252227970163572744) (lf 8560262142083443769480) (lf 62129722662989) (lf 252227970163572744))) (node (node (lf 1679533) (lf 1532083) (lf 51682885648406) (lf 1728691)) (node (lf 102815008792731) (lf 1135012671898615964) (lf 69825364418639) (lf 3244303)) (node (lf 2885984291) (lf 125907840311491) (lf 61029808136231) (lf 1572928)) (node (lf 102816082649251) (lf 7315497035) (lf 16980484301) (lf 102816082649251))) (node (node (lf 10403111059) (lf 66524816023577) (lf 136903762043033) (lf 140754468831420)) (node (lf 6241394717) (lf 140200686117023) (lf 140202699612367) (lf 3227943)) (node (lf 95119098552483) (lf 118210990497987) (lf 132506789404873) (lf 138550948364346)) (node (lf 15906218155) (lf 8707854109071898132676) (lf 69826438291535) (lf 15906218155))) (node (node (lf 47830836387863) (lf 279256166205571098) (lf 121510733373595) (lf 141304359002353)) (node (lf 4228128799) (lf 141300197744801) (lf 1153043564894748832) (lf 3195211)) (node (lf 127004935774371) (lf 43985364631620) (lf 8855486620552901755048) (lf 131955757547606)) (node (lf 11879702699) (lf 16040714439) (lf 9372026984762097385646) (lf 11879702699)))) (node (node (node (lf 145138219417609) (lf 132503030849705) (lf 14698602707) (lf 9445818464107210014928)) (node (lf 6789122479188201341064) (lf 11658630518499585654812) (lf 16980353243) (lf 3227907)) (node (lf 35736342749209) (lf 15235342531) (lf 55531914428452) (lf 126454038577176)) (node (lf 101716705222793) (lf 1486237360290627659) (lf 68726792429645) (lf 101716705222793))) (node (node (lf 1695903) (lf 12550824083) (lf 122609976631447) (lf 136904835801273)) (node (lf 120409073885339) (lf 69823350956079) (lf 14967070935) (lf 3277077)) (node (lf 11208532131) (lf 125357748953282) (lf 60480052314150) (lf 1867876)) (node (lf 837765199746654370) (lf 6241755205) (lf 132507057823917) (lf 837765199746654370))) (node (node (lf 7748434236364146507923) (lf 16711688377) (lf 136903761928345) (lf 2089087)) (node (lf 10805813403) (lf 140200551866543) (lf 14967054545) (lf 3309867)) (node (lf 94569275629730) (lf 127008023060679) (lf 136905372803301) (lf 125357211287616)) (node (lf 12684992677) (lf 7449747535) (lf 16175194319) (lf 12684992677))) (node (node (lf 10671562903) (lf 103916399583387) (lf 120410684874907) (lf 17249067249)) (node (lf 6375596059) (lf 7121298999747529801888) (lf 6778806339) (lf 3195229)) (node (lf 11745419427) (lf 114912455614661) (lf 16040960203) (lf 131956697071716)) (node (lf 11745452199) (lf 62127843418185) (lf 62129856716849) (lf 11745452199)))) (node (node (node (lf 13423018121) (lf 132504104607913) (lf 14698569875) (lf 9445818464106941382832)) (node (lf 7969822190145161576584) (lf 139100906021037) (lf 16980353229) (lf 3178765)) (node (lf 10805829785) (lf 4899512387) (lf 130307766132933) (lf 102265856147496)) (node (lf 8560118009301034123400) (lf 13758980291) (lf 13429788191944442740780) (lf 8560118009301034123400))) (node (node (lf 1543675923) (lf 104465954128038) (lf 999917878962176150) (lf 136904768684216)) (node (lf 120409073868947) (lf 11732417495893935505438) (lf 14967038159) (lf 3195163)) (node (lf 15235080355) (lf 47833655337027) (lf 1044962122311188646) (lf 2064508)) (node (lf 4094042157) (lf 14832738507) (lf 139104127590573) (lf 4094042157))) (node (node (lf 1946361877) (lf 106115288604825) (lf 423388948615282714) (lf 8523595838)) (node (lf 10805813397) (lf 9371810785588751483038) (lf 17248788697) (lf 3309887)) (node (lf 25841275035683) (lf 963883583378350274) (lf 136904835899561) (lf 139650862661696)) (node (lf 1433647) (lf 7449862223) (lf 132507192058031) (lf 1433647))) (node (node (lf 14429642899) (lf 855787295844221082) (lf 990912328639266970) (lf 141304224751809)) (node (lf 10805829787) (lf 9445602263833815416992) (lf 15504023779) (lf 3342687)) (node (lf 1035923583082487970) (lf 128107668906183) (lf 15235375275) (lf 138553901154406)) (node (lf 16040452263) (lf 16174948559) (lf 62129655382064) (lf 16040452263))))) (node (node (node (node (lf 141841429446674) (lf 62126769446959) (lf 1728595) (lf 132507192074449)) (node (lf 18143619751945) (lf 35738222026797) (lf 6241869853) (lf 17249018049)) (node (lf 12819095707) (lf 3615931174303144902723) (lf 15504007331) (lf 3187075)) (node (lf 252227970163589156) (lf 128107668971721) (lf 130857051963562) (lf 252227970163589156))) (node (node (lf 147339658756124) (lf 1466419) (lf 1761367) (lf 6577340466)) (node (lf 10404224882845128286226) (lf 1135012671898730668) (lf 52232909938719) (lf 3326221)) (node (lf 864779649745649816) (lf 6778626117) (lf 1062975421309026468) (lf 126455112319016)) (node (lf 102815948431523) (lf 14698504387) (lf 16980484325) (lf 102815948431523))) (node (node (lf 5570224147) (lf 1515577) (lf 16711885015) (lf 8389492796)) (node (lf 6241361947) (lf 12953575583) (lf 122610245099727) (lf 3195173)) (node (lf 55528357437477) (lf 12027664488512367419458) (lf 128108608659657) (lf 125356808634426)) (node (lf 11879686315) (lf 14832738501) (lf 62129856897071) (lf 11879686315))) (node (node (lf 10470228117) (lf 1531963) (lf 122610379350171) (lf 140754603065534)) (node (lf 14832607389) (lf 292768064666468384) (lf 999920078052524192) (lf 3227975)) (node (lf 1324114368627269666) (lf 1646665) (lf 136904835670185) (lf 139651399532616)) (node (lf 4228243495) (lf 14966972619) (lf 17114718415) (lf 4228243495)))) (node (node (node (lf 13020446866) (lf 11216124826914795126824) (lf 679955) (lf 141303419347177)) (node (lf 101715094462613) (lf 68723570860061) (lf 8389369885) (lf 3187075)) (node (lf 14966841503) (lf 15235326147) (lf 59930162520133) (lf 102264782405656)) (node (lf 128104447402149) (lf 8560262142083443753096) (lf 62129722662957) (lf 128104447402149))) (node (node (lf 13691617436) (lf 1466531) (lf 47834259308566) (lf 15168323762)) (node (lf 120407194837147) (lf 1564735) (lf 69825364418591) (lf 3260687)) (node (lf 3422855203) (lf 125907840344261) (lf 60480052543558) (lf 1638472)) (node (lf 11745452195) (lf 5436448837) (lf 16980484269) (lf 11745452195))) (node (node (lf 12013723795) (lf 66524279021593) (lf 16711885001) (lf 140754468700348)) (node (lf 4093878293) (lf 12819325103) (lf 140202699612319) (lf 3309863)) (node (lf 125905424130211) (lf 127007083520195) (lf 132506789404841) (lf 139650460008506)) (node (lf 11879686309) (lf 1695823) (lf 69826438291503) (lf 11879686309))) (node (node (lf 1252017190694215698) (lf 270248416591036442) (lf 122610245066955) (lf 17249067261)) (node (lf 6375612447) (lf 106115557171377) (lf 1153042465383121056) (lf 3178833)) (node (lf 11745435815) (lf 40136872591368) (lf 9150634525732254580904) (lf 138552827412566)) (node (lf 11879702695) (lf 16040845519) (lf 1974385) (lf 11879702695)))) (node (node (node (lf 145140367032329) (lf 132504104607919) (lf 14430134467) (lf 9445818464107210014896)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 14832853149) (lf 3350935)) (node (lf 35736342732825) (lf 15235375299) (lf 59380406452260) (lf 131951596797976)) (node (lf 6789194545579406164104) (lf 113813212455107) (lf 68726792429613) (lf 6789194545579406164104))) (node (node (lf 1695919) (lf 12416606375) (lf 118211661586583) (lf 140754200363224)) (node (lf 102815008776339) (lf 69823350956063) (lf 14967070927) (lf 3227927)) (node (lf 11476967587) (lf 125358017388738) (lf 128108608413863) (lf 1884262)) (node (lf 1417261) (lf 7315497029) (lf 139104396091597) (lf 1417261))) (node (node (lf 1220629) (lf 12416524441) (lf 1117012018962432152) (lf 69826438225983)) (node (lf 10537361557) (lf 140200551866527) (lf 14967054497) (lf 3211569)) (node (lf 125355869642914) (lf 127007486173379) (lf 132506789388489) (lf 126456722931776)) (node (lf 15906218149) (lf 6375989323) (lf 16175194287) (lf 15906218149))) (node (node (lf 118208171548823) (lf 105015911276715) (lf 999920078253867210) (lf 17249067201)) (node (lf 4228112407) (lf 9445602264933595545760) (lf 6778806307) (lf 3162463)) (node (lf 127005338427555) (lf 119310502125765) (lf 16040960171) (lf 138553766936676)) (node (lf 12819226795) (lf 1513254010252525640) (lf 62129789829200) (lf 12819226795)))) (node (node (node (lf 13423149193) (lf 864788446912544936) (lf 6174687300) (lf 9445818463007429755056)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 16980353181) (lf 3195149)) (node (lf 12953329823) (lf 6778560579) (lf 128108474179749) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 14698520779) (lf 16175177957) (lf 8560118009301034107016))) (node (node (lf 1812111379) (lf 104465954128022) (lf 972895731106496662) (lf 1153058409375531192)) (node (lf 837756402579759250) (lf 12953575611) (lf 17114587351) (lf 3277083)) (node (lf 12013887651) (lf 56630151028807) (lf 1071984270166769830) (lf 2080894)) (node (lf 7315267629) (lf 15906480331) (lf 9298240007367613317292) (lf 7315267629))) (node (node (lf 1243008891927830546) (lf 136902151184553) (lf 414381199000682522) (lf 69826371108926)) (node (lf 12684894365) (lf 1581121) (lf 17248788689) (lf 3350935)) (node (lf 56627600613411) (lf 1035941177416278210) (lf 128108474212521) (lf 117661166649416)) (node (lf 3288719399) (lf 14027448519) (lf 140203907735759) (lf 3288719399))) (node (node (lf 14429708439) (lf 855787295844155546) (lf 999919527894007962) (lf 17249050865)) (node (lf 10805829783) (lf 1597507) (lf 1876195) (lf 3309933)) (node (lf 1384489) (lf 128106595147913) (lf 130857723248842) (lf 139653412798566)) (node (lf 16040583343) (lf 14027432137) (lf 141303419363565) (lf 16040583343))))) (node (node (node (node (lf 1335443) (lf 62125695672361) (lf 712787) (lf 132507192074417)) (node (lf 252219172996694036) (lf 35738222026781) (lf 68725718605901) (lf 17248952513)) (node (lf 14966579355) (lf 13356277955) (lf 1859779) (lf 3219847)) (node (lf 252224121671548936) (lf 8560262142083443769540) (lf 1941613) (lf 252224121671548936))) (node (node (lf 1417373) (lf 3959840803) (lf 52232641372183) (lf 1859795)) (node (lf 10404368998033204142098) (lf 1135012671898730652) (lf 69825364451407) (lf 3162383)) (node (lf 1335331) (lf 11953940561512800755778) (lf 1062977070777794724) (lf 138549740404776)) (node (lf 11611234467) (lf 981897982156300482) (lf 15906676941) (lf 11611234467))) (node (node (lf 12013707411) (lf 35737953443865) (lf 14564384921) (lf 8389361724)) (node (lf 2214830101) (lf 17114341567) (lf 140202699612375) (lf 3227941)) (node (lf 1315075283132653602) (lf 12027736546106405347394) (lf 128108608659625) (lf 126456320278586)) (node (lf 11611234469) (lf 15906480325) (lf 69826572574799) (lf 11611234469))) (node (node (lf 1237015) (lf 279256166205636650) (lf 121510733439179) (lf 140754602934462)) (node (lf 8117414157133615939732) (lf 292768064398032928) (lf 1153043565163249824) (lf 3342663)) (node (lf 96218610196643) (lf 44535120453701) (lf 9150666052579048063176) (lf 125358687682646)) (node (lf 7449468967) (lf 16040714443) (lf 17114718383) (lf 7449468967)))) (node (node (node (lf 1122313) (lf 106114751783085) (lf 6107619411) (lf 132507057856721)) (node (lf 119309428007061) (lf 68723839311917) (lf 12839492372788972978204) (lf 3195139)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 59380406698052) (lf 105563317338136)) (node (lf 128105521160359) (lf 1663051) (lf 68727060930637) (lf 128105521160359))) (node (node (lf 148439304618014) (lf 1466515) (lf 51682885550102) (lf 141303956185305)) (node (lf 102814874558611) (lf 35738356244511) (lf 12913148743045081579550) (lf 3293455)) (node (lf 3422871587) (lf 112163609419970) (lf 60480052543526) (lf 1753174)) (node (lf 12550791339) (lf 6241787981) (lf 139104396091621) (lf 12550791339))) (node (node (lf 14161207443) (lf 12953526441) (lf 14564270233) (lf 139104060407996)) (node (lf 6241361941) (lf 12819325087) (lf 140202699579599) (lf 3162411)) (node (lf 125905692565667) (lf 118211393167559) (lf 136904835915977) (lf 109964048269376)) (node (lf 12685025453) (lf 5436465223) (lf 16175194343) (lf 12685025453))) (node (node (lf 10268893331) (lf 279255615845777434) (lf 122610245066907) (lf 141304359002305)) (node (lf 2080595991) (lf 141300197728441) (lf 1859683) (lf 3211601)) (node (lf 127005338443943) (lf 43985364631560) (lf 9150666052579047833768) (lf 139652339056726)) (node (lf 12819243183) (lf 8781650092566125297862) (lf 62129856946257) (lf 12819243183)))) (node (node (node (lf 110512261243017) (lf 132503030833321) (lf 14430134419) (lf 8892402629997261095088)) (node (lf 7969822190145161576596) (lf 106115557187741) (lf 139103053766861) (lf 3178761)) (node (lf 1297054836638056472) (lf 8338874188302428700867) (lf 130307766132963) (lf 139648178307096)) (node (lf 8560118009301034123428) (lf 120410416455883) (lf 13429734148748914294828) (lf 8560118009301034123428))) (node (node (lf 13825851550) (lf 12819308695) (lf 122609976533143) (lf 140754200363192)) (node (lf 120407194820755) (lf 69823216705583) (lf 17114587355) (lf 3277079)) (node (lf 11476983971) (lf 125358017413317) (lf 1071984270166999238) (lf 1966192)) (node (lf 7315234859) (lf 7315628109) (lf 139104396091565) (lf 7315234859))) (node (node (lf 1677893651) (lf 16711622825) (lf 1794139) (lf 8523726942)) (node (lf 12684861595) (lf 17114325167) (lf 17248805025) (lf 3277117)) (node (lf 125355869667493) (lf 127008023044291) (lf 132506789388457) (lf 131954281152576)) (node (lf 15906349229) (lf 6375989319) (lf 140203907735783) (lf 15906349229))) (node (node (lf 14429659287) (lf 105015911211163) (lf 999920078253867162) (lf 141304224751857)) (node (lf 6375596055) (lf 9445602264933595480224) (lf 6913024067) (lf 3211615)) (node (lf 15503515811) (lf 128106595147973) (lf 15906463915) (lf 139653278580836)) (node (lf 16040452267) (lf 1513271052884099148) (lf 62129789829168) (lf 16040452267)))) (node (node (node (lf 368669) (lf 1080961229026328744) (lf 6174687252) (lf 811091)) (node (lf 1269787) (lf 139101174472877) (lf 1135028616763637916) (lf 3244301)) (node (lf 10805813401) (lf 5167980613) (lf 1062977070778040516) (lf 109962437656616)) (node (lf 1342097980676988962) (lf 120410416439491) (lf 16980517101) (lf 1342097980676988962))) (node (node (lf 3422724115) (lf 101167016493206) (lf 999917878962077846) (lf 1153058409375531192)) (node (lf 981871590655615122) (lf 106115691405487) (lf 14967038111) (lf 3211553)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 1071983720075411622) (lf 105565599039546)) (node (lf 4094009381) (lf 14027432133) (lf 1957999) (lf 4094009381))) (node (node (lf 86321931657363) (lf 136902151184537) (lf 423388398255423514) (lf 141304358887615)) (node (lf 14832378013) (lf 35738356228145) (lf 14832771233) (lf 3342661)) (node (lf 56628003282983) (lf 1035945575462789314) (lf 136905372803273) (lf 125357748158536)) (node (lf 4228259887) (lf 14966989007) (lf 17114718439) (lf 4228259887))) (node (node (lf 963857191877664914) (lf 846779546229620890) (lf 1810525) (lf 17249050817)) (node (lf 12819112095) (lf 4765294659) (lf 15369789603) (lf 3342701)) (node (lf 26940786663461) (lf 119311039013061) (lf 130857723248810) (lf 138554572243056)) (node (lf 1450033) (lf 16174948557) (lf 132507192107217) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2312438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ae47f8497093220aa47ec48111f924862e785368817102c206868a923f0ac432d45998b32247601286fe923701dc21d491982be05743c749178a46147c0ea8152922b082c170418b80ee08f20b2c18b031204a40b24913841617e2488c25f0c7d243e1f5835a921b13ec2a18536921713ec28f4909840617e2483c2b9056e1a72482c0670479240e2a7863490571e5c41548f991f20292480c31d068d23fe324864d05430a843cb48fd864a107247dc4f3072123e635d878c91ef1cac124871891eb068c2c043df87be0fa41c548f383622282478c24d0022062a477c1f703f604fa476c1750a7d23ae0d888c70afd23a6463857c91cf00d41f285850de606ca472c54b0a6d238e08380bc91c3180c306857c91bf042c03f48278a0614da383c1c50afd1c1632185890e6516f62be86f30b791c0e2bf85250dd704d43754701874a0c5a37cc5590c751bce2be81cb0b091bae0e381528dbb05143df46d18a06209a012c6dd004900be37c802e8d431c0435046938e021a4a002c70300091b1e38186c68d6b1c0c35a46998e061a62367c7070de51b1638386ea8d5f1c1c36846ad8e0e1b12352c7050d9d00be357802e8d431ab401740258d4a009234fc69f00491a4e3508024800b1a4c002489d845a2272416c50510591ede28087b691bb156c31d48db80560aaa46cc3a308e9235e1ac853e91ab13a4271812308a9234e1d1857c91a30fb41ef861a919f18541f0861c919b0e8c28085e10af9232e1d183ee9193005c04e48c78b42168c01648c58f2e192a461c1a904f11a9e353802e914f0cfc45348c1878a149245fc4bd0ccd1a8e01286f90d4522f6251840f085122ee30f850e9173038c27248b78c5609ea270c4e10c391a3e34780049017202c13c48b5827204dc13c48b38bbe19a2458c1b104f122be209862c914f229c29648ad8ab618da455c2830c8922a62b2863a914f187c21648a58436158c34384010c35228e196851e91430a0413c80d70f4120262d988088dc31c14370489f82e208ea44ec1770485226e23a81d701ae0eec0164899867e10ba44bc4ad0cb520ee282883a912b0b3c3dd47d589361f52449c02900560a8a448c4f11061223e2b082570c6d223616c86669117104c23b46a78e0a1a9a444c2510125221e10585fa846f08dc31c488584160b9a2bdc57b0501220e12782fa910308bc05e487f8bbe198a43ec4f10b1220c243dc22b0c5921e62df865890ef150c29c4875881e20ca439c67909d521c633c863490df0e9c2c1486d85621962435c33f100521a62aa861c90cf151c28f46ab8d5600ba432c5870c85218e19f842c8d6f00bc35687010d6e01b2430c3030721217e2c486428f7314243dc485d855a17dc2df866490b7161c28748598b82195a42bc3230a29215603b82510135214e280857c90a3101c419484f89f618b2426c2830c8d212e0338849880e10aa423c20b0bed2116203841c9087106c05e484184ae08fa41fc407083d20f60bb853e907705dc29d483989261932190c3210a1d20de33e86488d1f1c1c347469d8d3a00ba41ac1590a5d1a6e0b882428d1b1a6c012468b8d1a1a2a419c33f085120c6191850e8fc3104c3f046e98e0a1ba2153c30907720cd2152c2a7004e0a922dbc3ff0b6d20be0b8819a8fa70a843e9482d8bb605d429c482b8c92192c24e87d290270d644094829878a0cba413c41506ae14dc22085db0bb2209603e803690470f1419a481f8bb6186a40ec81d0b7216ec40f482189f6148a40fc7a5005a0a84326481d8c92192c14f87a49037004404547a589321e92163c2c70ccd206622784ea902f0d4429b481582d208fa409c5d90a6d20460e9802c901f140429b47b384b21eca36cc02f05761ab438086d8901b0cfc29643d387a20f4a37ac7050de91ac637d8695805e1a54358480b8c5215fa3fcc4130ff120262d8802c900f172c32b45b78b6218722dac5b50b6d20162e0880389e214b2400c4f10a611ffe27885c10a5d1f9e15e87e68ffb05c429c47ad84561eb23fdc1f9006d0f4e1e986568ff312cc21d45b78b6e00b23fbc5c10cb11fd62af86348fe70d4c21f46b98e0a1ae23f8c65b07b6196235dc7070d751fbe21483d90cad1fb62e386568fd7086c17c47e9896a0e8c23c47e7845608f23f2c5c90cb11f8e14486468fc313141d1847c8fbf16ec01647dd8942195a3edc4c908811f662df85388faf0e9423e47d5893a00b23e9c29f00591f4626384408f9f0cf429646cb8e061b2a3e6c2530c6d1f2e12986388f93169432547c7868610a41ed852c8dcb1c0c37247c58a921f0e34086348f830c8c28947bf89e214423d9c4510c710eee1dd87b2878f148c29083c70b6600b23dec5230a420f1c19747bb87d61ed23dcc1b10b091ede2e785848f6b07f401b47b3877a1922138c62b04e211da3d8c4ff0c5919ae2ee866b0cc502ae055827a8f5f02ec23b47ad85a209ea3d5c32308391ea616886688f4f140431647a5892e00b23d1c29d0f2d1e862bf858503ae1e7e1de802c8f3b0b4413c46a9845609e234ec6a90d230094348869c8d171a2c002479b8a0e0e942c14799800a009434587050d351e5e2d685ab00591e561d184cb08e91e4e31487848f230d4c21c478f800a00bc34787070d511e36354802e8f170c34184857c8f1305ac29d478780ee10f23c2c1710a75) (ReplayFast.packedGroup 6 0x4243dd4a9783f600da460c07d08750cae283832a81ab035401643958b3a2302195c3950655239e1f688e69477176c51d48ed8a0a23b2521c50914852a562ef894e938f093c4e3479d84561e724a1c1f3128529de1f18a76945b04d45164817902e00da50bc04b142d2a4e0a985248df3096437c429985321932548c2310c592a3e0df81bb03091f660ac87d8951b06c42bf47d188261f42545c16904752a260038062950f13d40948510950b173432c81e514fd2a0e33d87ca917722ec20e4a818f1e0d8c1c5420d8376083253fc4f10a5d29f612c807e94f708ac4574a798b1a1a3253bc30f06b929d62cf864894e7032c1714a71881e128c41944898912121c3484a6f8cb603d42154a6d8b7e29ae156865894d30a442468646863f122c18f841c946b081451a4a678b2208242fb49c388b2190c1c785870af90c9e4e1832694cb10643164983851e260a531c5910c8a06ec2fb4a61849e227a3d7c41b0f5d297e15985cd0cb129762c48a4e94b70a243224a5987a20f6c2fa4a57874a11d23c2c5470f09217642e82e094ab082c17441bd837a0b820c7c243031e08f2529c59f106d294605d827e949f120c3214a4d861a0cd2101c0bb08f5056e101815b0311292e1ad853694930e2c1b1838c948f00bc522c6cd02c50cae2d3832b0afa0fac18b4a438362160a3f2c1df0fc9290632186470b1e0a343464a3f879203940164a3d844e189247cca3d093a1f542da829b0c9503c622f845901e2031447c4a3d8c9a192414e85b4947715340b785388643164c1904a398596199a46fc4010d0e13b2027c04f11bd0186315823b047e042403f40498092018251bc383105128d6104869c9467039406c827c9463128c32b4a2f81ae02f2516c1c7036528ae06d82f68cbb12b415a865c945319b43244a27885a0f5c215429f8cfe0a7a512c14502861e62511c24f048128862af84a4920711344814a1f80fa08f250ec5610c7d286e28085e3138928662ef866493d7004449389eb06d9285e081807e942b040c05f45ff8bfe13a2509c679094b113431a406b80d61294424439387560e4a508c33f12bf0c8c4af4a0f8522122432349dd82f607ec4ee4a0d881e128c2154a0b8d2e004a504c2b50d39281e251865a940b101c43146378d0218da501c6790c912806203862493ff101c21649fd88ea27ee1f6857c93f31794265866881d703ac076865a844307bc11049f78cd2180c33349f584a201dc3f349f380ee111c3fc49f184a201fa4f7c47f0c8527b608e84e483bb07940ee82e08dbb13f436e49eb879e0fda4f4c31b0f3126ee19189bb1061279e241864693cb1024241841e93c706e417049e1835e0a024efc3d70a5927760f9857e93b706bc169828093b3196c3f886b08c7b1a0c31e49d78506275623f864693a70ecc32149d1807a029236bc48b0c850a4e34986d70525273e3368662875f0eb41d78844939b272c17180cb018e20fa4e5c0d1019a20fa3f6c4ab0fd9272625b8666938f05b41618240938b06bc2bf49c38c861894286841c8d87048c17d466b898219aa205c40b0d86051a4e0c4f309ea1a2a4dfc20b137b17042fb49bb8c3e1082317c4e90c5e13924dcc4f10a1d26de192831d0f3126d62d485a700591e3e2af838c86830d041a1878e9023192c324852101ca20421b1c30706c526ce13d81c9050126be07d84e48203040409249218a0224821b3c4f10b8214b42e0865707ae0d9c32c89af01f213c42c485f50d4e1bb428783d7075a0fd24d8c69113590d9e2e084f10b1217d41b3850e935f07943ff49ad87ae03e43c649578d06255a4d5c4a7100d26a62e78538934f0ffc27649a5843218624bac6a312e9268e246848b120d26862438489120d267e06e81d7054526761bb830706611ac635884ae93370c3c1f1835a93331a143e549978d0a11343e548ff8dda0fd214fc8ff093a0a7a4cac4bf097600da4c9c2b70fc91f7e2dc87de93230c7c1b548558246215214fc8ff118a0a7c3ea498f87ea0094378498d863e120420e4855888e21524c5c3d307ae0dba3c8c4430f212626296861f0851261e146864692b308b44ac49858516260e2c88644930313e40ae852e92ff0c241dc833092fb0cfc1b548c189fa230427e85250a42180c2aa878b065d25ee27d856e8df3114c37c49798a4214942ac832e92ef081c2c885f692eb1bf42cb4973880e10a231dc2590c7525c6116800c92df00f413748e391c611ea4aec95d08e925b60e4857e92d714944b4c6eb0b05259e20d8965845e18b24b1c22d12c3142431647b1845a1ec24afc01106d92576083847a92b705e429f495982e608ea407c80f0ee124262d2864e8dbb169429240ef8b922422053c5950db901060778041014d10be07a80eb011101b60f1819e808b10bc214804500d9104601d84110855255e2a987cc92ab13f4292495388220104215463d8abe18f23f7c4ab0fdd25462558806929f140429f494d8e6e252e2e087349293016c045494789ea13cc347494589fa14824a1c13703652506203876e927f08b449ec22f001924ee03b844906a610f249cc359006d24de1918420926b07840f38184926717043aa49318a12069c2bf492f80220622496c03d014d24ae357878c924713ec2ce8922925313f42d48524924f00441b8492589f6248e2a0852091371934324889b08ed)) (q (ReplayFast.packedGroup 6 0xccc153802b0afa160c47081b30ba62d6c5734b5f8a122b9c2bf41079046041a5aec103016e090c09b800c820f036c0834b5b89722d52083c335054e00a4015847508f6041c4408aa715b216044a1824296b308ec0068173006d2d5e23c89af01792d561c1838109c52d4e41182a708e925fe3a282b10ea50cc64bf8331078a11d25a1c4b507dd09de0d4858281b709dc06d830d166d232e28c862c8cc318a42848b488997132c2f288ca898f131c2ee40db81b609dc18c88230a32198247acb350352239e2bf8583074617aa330c47f14f62d4213bc0db11ce146459a866100162d0c13b466181b628dc33088e70a322cd423f831910520ddc2a2855511ea17745a8c8450e5d23d6231857d07da17aa330c8e70a32036c47a84630cc215f247ac8e70a32036c23f831904ee23d45a74277883209da5a7c93f0c5909de00483a504ed2d3624a802c9663180c20e481d827e0032337c66f103923d6202841c91cf036c598846311ea04341e28823149a002c4738036820b0424082800d045e014a5a5c2890e552d26029800c968f1d143f1875283df07f40f74b3181b6208c20c82a7001209de13b847c905721143b6427781b2041405e40db9662146459a882b01b62d1c08683e504ee0ca40064277968e04344158b310a322cd45958276968f20ac06d8b4594ae1ebc0064b319056036c1538b3104062d145a3827784ee0fb401b42778afa1604313827708f52d1e0fe878b00192d1623a84790c4e09dc2c14b3f880613a2415c82b0a322cd406d8b3f1687239c5a0c10d006d2cfe4158519166a036c52b8b3f11b3003420d88d9006d2cfe0828b3d801a106c23b4b3996562ce41974b3b81a61392415c0db054e2cc447a803705d611d447383ed149a00ac4154b39805606ca47ac1fd11ea20aa1f2c03707ca080a59bc22b14c9080e20d820296570ee4184832e964b1d1c2e0874892cb259405e48e3860e0d6a1dfc04b00fd0bae20c841b00190b561c083bf066d07e6105875281b7036c00582eb11c613fc28e82d503f200dc05c810d08f20e740d8832f0afe15142aa85ea83f308c40fc81ab027d0b5616982d5006d238e59582eb8016001c17586270a320cd4153802911c611d2175c0db05d60e041c18b35164a00da59ac1fd03ea15fa599c6870c310bae0058333065e13fc28e802907720bac598c10d020a11e2175c007006e1fec05e81f508f618ac09f40db87460baa04cc0990136036c03145dd882610e2175c2eb096a1772597c7d30c9d180e20387428bbb00cc005800708f214d605e802901a60cbc1c1838109c90e5e265847885d712d417586030bba155415683970a6a2cb62df8b278cb21cf22eec555099617741cb85348c0712d400582eb054e0cd41df833307062c9c30184e296570a9c52142eb896a0b44595838307020bac5214b2b80160cbc1dc8a42872f13fc53d42eb89c61394175839682d305a409f4b29896a11d229ac51d09fe08c4005832f07720efc23c83ef04ee0d7c29a813e964f0cd419983bf06ee0fba1cbc39700160cd42ac8adf0d112c9625c80ff09c92c8e1df832e9643091411f4b1f805200ac15449d18d0e274258ec2330501295e20c8a56934f1a1c4d34b1b85860be240cc40110312c6627d8547029a1ef258bc4fb0a8e14e248ac24912292b8627d8ae0962b0b642618668962705b412047938aa20d343c94b118982273a587c2d900f2090a586c07304810d661ac8b0b859a2c2616780368f0b13ec3c244ed89da12ec2014b07857a09ea328c7d30ca107be0f78618960b0fb408687b4929304544a44b0380f6105c2204b018bc6178401b4aff8bb2176c01b41d18c36184c0e8821c8d8f1b1c34f4afd874a06ca57dc0dd02492be617e839095ef00641c54af58bca19a2579c5050a0600320c3c24d0022061a578c53902f2205a577c3dd06b52b1e25c8ac693230ebc4c84aed82e208fa575c47708ea02cc1ce802c95d3189c2c286f31285230e14d88c2820313b408084e280c301840b4800c8f3309bc135822704520a341458798921f1dac2e08768891314e4487853a84cf264c13384891343171c253865689130ae44c289a10d4e2902133c993130a196c3f884a90d4e1e342448a40840b0b84102820b0be2058c0cf852f0c42099a573c1ad006d2b9629f85390a8a0d6a308c61109cd2b8e14b829500592b862a2881695bf193c56ec29d053600b247cc67d11f12b6e15e823a837b070c0de49e3837e278a56cc5d30baa00da56bc50900192b560e1829295a7152c2ec83510a792b460e98154959f139c27583c1080517fe3cb857e8bfb17f42ff4a99847e14ec54c8538959b104c23e87d108ea2b2e06c8aa68367160c2be81f703652b2616c8036905715f42c0850903ea06ca33dc67b1055287612e868314392b1e1ce802d092a02b423b4ac580f6090a561c14d11dd2b06004807e954f040c5534abf8a8214e255ec32306d52aee16c8ab985ae00da4e8c12309d5116622e845901e6274255bc10900a52a062c383f10c25064e540819300312ad608e80369567100c2714ab186ce1cda557c1c504392ab62228438955705e429c41318262067a554c3a3074a0d6a3c7c78f07160c1c4114aa7809602f2552c6671532198a551c25715430a0409b817a953b0b5c54e4a9f8bca198a54ec5e70cc92a6e2f882e09533) (ReplayFast.packedGroup 6 0x151428c830d04e20f1423f831916560cbc0048419060e11f406c8b37154e02f43ed8b5081b709c424980da834b21143b440db834a09c41e283350832002419b838305aa0a9c4ce830d08fe036c18c847d092a1e2c263851d017a03ec275867510551e2e13883c5034a0cd420c830d092a0a9c23e8009066e0e0c16a8a4d0a3a02f401980fb09d62384440451d84e20f140d28395949a0a9c24a8b288663036423e41a584e2124c0d28331060e0c2420c8009061a09c41e2847f01b611f406c80bd005a03ec1ca8acd0f3607240e2851d0cea0bda28ec31910550e560d2833106121064186847d001209c406c80bd0066146444081a506620c2420c830d08fa002413880d9017a03ec1e2802d060e147423f80db06320e543c5879b0c0e072417b8b43105720ac59887e313e12d0e06c8aa7088122fe31584691365131e45f84db098d06961868271078a036c0d2802d0166039413d862b046208cc23e83a50019069628c827101b62d0c19481a4968714645958276965309dc0164a2f87f62d0a0d2c27708d6069458f89b29197154c2af8336904707242c1446195c609f2186c461061a09c42318b670c21069611881a50501118613880c504561184465882293fb131426480368c2312d425c80368a6b085417b43e58c221392138c27106120c3420c895d0a6a2d5a139cb1f0c5909c61f280db018a09c45948a2f13fa09ca594ca4308e227ea139c27315ae15ee31484710af509ce153827287cb031406d83e5116308c445843e584e2031406d8b2915ad0efe139847113f62c7c14081a9035e00b4070800d077e0f9259cc881165311c413d8b1f8466003256bc203001909ce23d82730b0527ee11889fa877f042c029427193fa031406d87af08ea11dc57583a3035209c413c8231001909c60d480b90f5e09c40e98ad7077d295632a8532948b140443d483d8a0a20f251bc3e907da14fa517c0c513fa146443d48d58d0e23524fec41b001a031406d8a430c5611cc4fdc1b1050127de542869c870302e41c049c994860032440c57d16ce17aa1bbc7e900fd0cce1b38744820305e411d40c5818a0cc4199838313320314198833307060cd401482a705aa208c06d810106ee08f43f48aa708f211ec25a841b16b10cc606285590a86154c28c888110520cc2080c63104b20402440c0db05de03121bbc62b08f6257444042ef8ce22722062c0c5105228dc23f831906ee0bbc5a849f1908a1d423e9c64703c72d2c394410780e600da062c0c5020e078c324864f0fa619fc449832e93db17044364965805e13e45224933923e088c32b47d38a8a0cb42aa87d3125b1cf4495c7371296247639488d990da1caa046c23b011a090a425c413096611d2025c04b00191f6e20987da903b1d1c15887548fd3042c0818478870312e423c41e3820e078c2aa851901b62cac59c857d0b0604dc2e98ae7027a2d741c082428a6b0e8c4fe41e3818a041c28c81e30662078c083851901b623345958b3916b6160c116889d16ba0e06085847885e30e8c4fd422392661d5a0f1c223018a041c28c831907060e043f4893f07020e0c28c831903c60bc425084b3096a1cbc203853485e30e041c181e3065a14745aa84e502420bc401681d90346069c46c47e98d12138c25c84b3096a24fc3978407094214d6424842100ce015439e84a10cae16fc2be8b5f08da11c45a4433196560cbc59c857d0b062d9c0148007066200cc2f54223820e088c2a285348447088c29acb1f065d088e06282a5020e0e0c1bb822305df12cc2ee4223927e0e0c1c081e301b60c64111872f0856101c210805505dd10ae1d18b2885df101c06d83830702078c111855d0a3a146429a8007006e27745b382ef016211dc02984a110950bbe06d82a9039215fc2df842b08e22a9c5aa82ef048110ae23b80530942019c32b842b0edd14d61df8ae700190efe2bf8a971039088e20d8a2f0fd218ac5ac89f10221078e25c89ec822300dc5b5800c818b28a4083851d0a32142c06d831908ae14d401880e9099a259445989f7080a18ac209841b0cce19a400685bf024e19d41df83830702157419684e504462da4088811901fa04fc0168159036a076411e8283048a03143bf872714aa1d62062cb6d018a1c6c3a48a550e7d03163228647076e2474062892d0a5e14cc310834304da09a403681e3125524b63aa8a550e4901b6136806d04d10316062868d08421ae4496491d8b2e2d4c48e4b6d8e421dac52a875096d315e40d38479015a00b21dfc1070a32036c59583bf0b0527de0838519169d259626680db13ed14d6083851d0a32036c25b8965083619a45b4853508f20f9c01b4965896e041c28c847508ee2cac1c1838109ca034c4b24b6b8c5605cc1214b698c5623bc1754a2b81c228aa5adcb2b16af2d9c01b46c78d8e051a5a9c421019e10720fcc1f90e4526be01b88ed0019041e08386270836208c19a833305aa0a9c014802b070615f42c181b3066212e45ab43bf96ba11e2198c0bd15ce0fb423c41079046041c25c833108ee0e0c1c089ae820f041c41180db16a612d42598b5b0ad200dc5b48629054e0efc23d4b69806e0a9c5b3c57d03ee160a5b2c167027d2d8e01885ea96c302dc0064b5b8a0223344118335054e00ac2c1895d15ce06ca1dfc16d0476090c12a83be820f041c3138823066a))) (q (q (ReplayFast.packedGroup 6 0x131c55b803682d302f415d84a1010605a41c1802d14ae1ebc57580b30c4e00340d889fb14da15fa0b4c4a10352085c3cd856d0f5e0034284814b046205a22b6c1a90f3611fc2b6873a8bbb189c23382768adb21340ec82f10296003215dc3ff106d079e05d8233098e1f8414084c9035e00da0efc509046223ca041c0830e71069652188b1073a2b8a0c4c233098d022615989be810b172c1a1852c81071cd44e280530e66020c029856d01121c9c27881890e3a100404286570b7e172c2e689a50cb612cc15d87208313195c2e585cd0f16021c32d415f842a00da044c083031212cc044815f09e2201c32d82bb0e5d0626029856d010602240af84f10802021432b88070cb616fc4d285dd05761d42044c089014e1cea044c15f100e196c39d8087830226fa041c9c50105010e021808681072774029856d01121c94041877a830b24d432c81df03ca0612041c4a103121d541248082831310040428687134a16fc30385d30baa196401b82ad023a0bdc4eb84e8810b168405e8836810712841b285dd0f1629a43b484ab095a101c0d2869113461afc371820105660b9c32c811703ce06240428083084224044ff41a5864a122c0d2408993ba014c2b680890e4e100427884a108ae036c41b8865150a060425084570f1627c42ee87f113461c82432c71d0d0e26944aa85bf036a27c432c478b8b2a0a3c32245dd8802110c3fc807d15b217742d1860d10c91c0628387008bbb104c2ee843b069e0d2c03d878a8113014c2b6808913b9057e0af85cd14fd2696200868712aa168c4d24955805a04841ca48378b420e7424883ca8db70a4453986468303164c4e989b881131cec22b80a713e219642df87f109e2255454284a113de268c07580f70e5e1b6c47b8a8509e220dc221872b011214c419c85dc81130b9c0c089f301121c2a4f8c4f112aa2a1432a80f90a5a0f5c4f7c9a30d6127760298732938b124c52948a7873a0f2a42dc48b108a0ed432146db8d0e100422188a709c6168c1c140db8632216c06d42bb9092280420380f5008610a401783410db6089c15d4837896620da4dfca691411268e256878d133a1a4241bc687080220dc221858713de138a4cec48d1396191a4aac3250b26143a48cc68702462062473c0fb11c3034c09248ab8802110c271483788ae109445385bf106d229e3438401088612cc4d288658706138a41bc6570a5a19641eb80f90d6116be033808884071d24436875680a71cf423882030b4a13f429285af04e2014c41b814d02a206cc3d2839d121200b406b894d0cae128459e483788e2080c2d284fd0a4a014c14f85a509fa1bac2bf87db8b7e2472029c2030b4a014a2d7c2030b5e124c41b420384061cf2198c48d09161a32120c06f0019080e101824109fa0cc439488a70e761cdc39788ab080e0adc15c87ef130a1a9c4d18a4082e727743ed817311cd1466220837b08750cc612088ab08e2080c120856f10ca0cc428c8703929a195a28cc17d0caa1cd439687030e5d0cc627e84130c5a24fc1d28519062e26d4470833108e9238621b84a113fa271c499486582fa13f4238874b0e821d243a385c10cb2195c07c84a110ca1d0c19f880d095614cc27c81e5148d2196209862d045a08bc0068a570a3211fc432470389561c0a455c94d0cb1229e209844309661774316834b127d0906120873c8aef02c423b433d8d2a1bc42bb42418406167427e830d0aaa155c238824081db03dc0764241867a1ca439a82410e311c0e19f8659101a14cc15b82b912c9090627e8703048120ae03389fe8fb704dc4ee42418cb20ab415c82b10e5a1cac397833f101a2544453853309ee019c0ac8919048201a4128870a867b1cd4209842509fa115c39484b313e61c6419e85bf0afa0e9453b8b03088201f43c5cb5f00190cf632c833d0e590dbe126870a867b0adc15c870b0022195c35883d3067a0dba381c5bf0e0503b607680888aef0db41b783ad07ed145e08a869c88e3146c06d420380a6161c28b84710b4e26d42d480b30456118c2bb855d0706080c141878b0c8a1e0a3c5c6450ef61c9c3ac89bf0efd15de059846314f608ac1c1873d0d121e2c3bd87630efe1db42e0833f131212842bb478b8166161c45582028aef02cc23c82950746037459f420384fe15dc101847b0c56106413f85358362003214acaeb08f218ac2bb827e83970a540e5827888e31674029446395c608ac58343bf81ba13a2178c23314a109c620c851880a713f4138805305e20efc59a8b40877f0bc444083a508e211b4231839d13f60efc59c405389fa09c40298419083627241d1847305d606c44fd857f166a17aa029c0bd04e2255427e851900a6272429a839d074606c40a7857f15d600b42f58b351465014e11980bb098e1ebc23e88f5166a0e741d1802d00a600da29ac0bd0a32003228ec38315d514661d283170afa0fac4404399883211dc23a80b3073200b2263c0bb0f5e26cc1c1439587060e16274838509cd09c605e855709fa0c341ca803701720b3c4fd85250dd609c40a940538212038c02943958baa27121c1c49116990cd622389d0861b0e8c2e9857c854f0afc29a427183a609f2062c419006e02e423e40bd861a09c41e2847f054e267419a80c500121064184847d01b22a9c05e87db06322d4219ac2a704e20f141ca42a781b6) (ReplayFast.packedGroup 6 0xe8c2f582c312b224f411d471d8e3a013417786710eb3198c16c82d70bca00da393c5890a21187e32f88028a5b1cdc296861f0eed1c76190866f8e6e1cec337873c8de7170446c466f86ce1cca32fc77f0b821e0a2bac7730b821dda2b4c03316c5159e3e9873a8a5b0d9c43e87648a33019c21643338e9a0ccc3a443218e6a01342a98733009a157c041855f0e5a1cbc34085610f660c821bdc56106431c2c151ca110e31020e22284130ff210e453b8082827f07340e982f681f7212c09f808388ea2b2c23e405385ae19a2026c04d0106014c07d85690b4a124c51440fb809a014c07d84710b4a13f4296866f0a4a1e940ec814d12120a8c06b8b3c81f7013404180530ace19b42498385139e17942f380fb08f215cc51443178e6613c439a42c987d60f9c18b800c81b7161c288408d8cea28e2026c05306f6179c06d84fd010601342b7832108e200dc164808d072b26d42b984950de5023620c841b001a18ac2f384fd0a4a28b40a781330b060e0c1ce8473005a04641ca86750cbe0a94073808d00910b2627e862d059216a449481c70f3624fa1bdc05301b613f4041804d0ade0dec190c5e507460fbc1c18320827f136c3fc40f38bca234a026c0db0aba13f423880530a5a0e0c52b851906ba0134079877b0ec61db419f837b0b7e179c299803702b20b24315841b001a053409f85750a490b261c18ac708e903ce02980db09fa11c4296838314ae1464079841b0592179c01b800d029a14944da85730de702b423c42c980a6036c238851905921bca079c05301b611c4296855d0706020c28c8475073a2b1c201802d01e619d437986fb8bce00da379c6690c1e161c2da404d8706295c20984410c5a01344b8451988e200d42f285190cc6161c33a873b0b6b14443944579838e1e6a296c1511251146627e85b485930b2433443ef87461bca1cbc3ef0cc5036e02980db072e0fbe2f2866703fa2b220d3c3a30b79036e39d80530cea020c06d87790ee21d543a3818f8b12296a06dc0530cea1c7404185670ad20e5c32f85e70ca6115c1f780db0ee61d143b38753168e26142038a69091611fc0128a570df600dc074893f031e019c4248191944e12c206dc5e70b7e13c453f80db0a5a056419c81ff006e24fc11d818f161e06440068509027e15e40d383830fd10fbe20988250a310e5e029871d06f719a4165cb1515710b2616482cb006d0c861fc803307de0e5c190837b16751c7602983a30bca020c01987270eb21c742de475980520f24190472781060e8c02985e50afa1c76313879508fe1cec380c7050e6d19fe0c4800c861b13f4186465189d203ee07d80368c1f13f459a85b58afe28b429242d385a6077c006451196961912150c49314e90a562bf8629050107fe20c870080e301c4006408380a619cc2e884b70cc5014e39e851100a6020c2b485670b6a1dc43b985c1052a1d4c33f860f0b0e1e5c15085f7024207fc441460f8cfe124c05e860f0ca10a5624987710ee6170443687450e3a1e5c2d687a301661f7414a471d892602f43078ade8c3f25fc3fb44998f2e12643d1864c8a231cd404180530ace16d430f85870f2e030439b894d06ca13c428889b90bee17d4402832503720f3c4c7461f8e6a02f402980830ace187c30780530106159c2da80bd0c3e2cbc307864f15ba1cdc2e0891c85e306a41784497892e2b7432546c38176003235fc7970c9d187e24985b48c1f0ff445345b58b6a1cf2306c3f50be9018620c841b00c1181e0d8813e8b6b1cd4029873301062ac439d45998efe1d644f6874a8107020c39e45778cfa20e226fc2cf0501102e118827e877f183c1df85b487b707d413d432188ea210c23c42bb95c60afc17b4083938a020a0d1c1bf0c8902de1168a8a810f1ca448f872a810702dc02980830ac61cd404387330e6a1cec39684f1100e0604418865b0b2a068c39441e78642187c18f40878ac6021c3af87750cae196c2df82ad03be21443b381e7001a141c1d286f311d215f42c280b3035e27f435f40878e76158c0c68a85100e195c32d872d0b7e0ab427887c1106207042c380870e56086c57186871666202c17b83fb035e2ad20d1c907091a261a0c6c5a1017a0aea0b4c5bf10d9052e2ca828b0c8902de05b88c70b46183c30680830ac61284079c38309c613a408f80d31116115205bc0530e6602dc05e81690106158c0be814b0c0e1d8c3bd84f10f8207042f68457057603cc01683b7018216620a5c169016e020c2b181d9017a128415d8383005a068c250800d029602b423b84130e6a1cb40c6872e82971424186814b006d0766005850715f9068e20d8576831b0c8c2788181150a12ac28989b90382268a0a5c5d516bd02de1ed81690106085c01384a10296106c23b842b154e02dc02880370346271c15281d9031a064411f414b8942295c10b814b0d0e00342848931061a18142ea8ab509d1052e152800d0296069c0ec43db82d2020c39d847f0fa6085c137821708fe1f4c34386470506220a137c11d09be2b64599412b84b61b0a094c507074a1bca079c77b0ec61d2c27883230f82211420e8623081604a40958a7f0caa0f6c2e6826f01e61ac20b4c4a100a6020c2b181690b0e168c46380b30d7e181c3ba46bf8b0e190c322847f05060a52303c77b11221d8a2b6c0b307060efc14a44c78466)) (q (ReplayFast.packedGroup 6 0x1fc12181f303da09e414086150166075a0e8c0b706f618440e8821d0c0a16fc22882ad0d021ecc04e803707ce09c423f8659072e1dda10ec0b708ca18440e8868104561ecc04e803707f60d7c30c821d039e009c0e2827e86bf0fec34084d484ff049413f862f08d611a4517887b06260d7a228c0b708ca18440e8868103121144302837707020e0c45f822b0f6621ec03f8243027605ea228c0b708ca184424c43818702114427144d58aca231a24cc1890d0208ac3d9809d093200dc03f83fb04860e0430c817b064222d20e8c0b708ca1a0404e803707f6174c0e84499843a07140e7827888cb02dc340888e87e307540aa439987060e621e1c00b122d0e0627488e7024a11dc06e88b686f702dc2a9868107e102de05b809a841f083c15d41a78d0a266415e825309aa0be41bd81ed006d02de05b84b5034e11941c1822b161626ca169c4fd035226d42c141a7845602dc25a830d1616069c2bd850915ad0b2633c8498834f02dc25a822b10f6259c186846f05a506961c0879f0a3d02de1e18299034a02dc248838315c60bc431f82c1057e00dc0d386270a120b220d3c2ad0cc2069a31fc38305e222c445f82c8816f06941e186850f5e295c00682bd04a61f3405b856a834b06941e142c9801a141c1d28a5709220cdc2de81ff05920d8209bc22b050206ac09b836714fa0dea1e1c22b05320f0c186863d0c4e106c00681b10c7e0ab458583a30b0a19862df86590efa1dbc3b2886b0eed18fe20d800d13f622c4059847303ae272231ec22b061a16c400680bb031211f42eec3a3161517163158b590222096450b43c389fa0f0c24a8383136a177413b88f50b8a0e9433f43c38f5e295c1e1863d016611cc4da89c88c7b295c3d7847907460b4e58582d28787295c3d785c500190e0629181d50a3d0dde06280b903120b4e4fd800c818b00c401980c4813b02e4018822b059e0d9c14089b3031201cc1c1809d06ed0a6633c849310720b4c14c829d15ba0f0c1dd84e909c60e0422881248c7719bc39a463783f6161230fc21302da066a2e2c4ff15210f6e1ed827e8b6308c44b045af84ae22a22ccc257115915de2d7844083af075c155453580ee205224cc49905a5069627e82bd0456094c18689670476003445a81a5052e26d224bc5b11145114e29280bd0a410efe12b88dc86f708ac11d42d3892e1922119c2d3046602ec4ed40c5874a0312169c5e7035e0b4c28383a50b090d9e115823d1546090a186c50714c902761d285348137013425b84a10e7a026c381809d0619026e02684b70e7a1cd418684b509721ccc04d873706ce19ec39d409b8e661cbc39a868500c6026c396837b0f990c3602684b70e7a128404342a38d0e08542ce85d50c29097e12a8b12813b154c186409b80c6157c2268401143a006452440638d0a0a8c091825f08a2114c2b0801d013a026c037803700c608541618a2a84bb09741df8a1c88a7097c229863c8adb2614520452d8a0e14b2117c22f158908160de8204877f1a1c1df44c78176131a2b2c0270ad9058627c8160872b12e41ca452d8c4e1982219c00b16310b4e2f382d2811b130c046440389fe2b0a1c2c17912710dfe28488ea809f10cc027432183ae28fa0eec5a5128905862e281610a5d02462e281dd0a5d01360268091064219ec33c849310721924449879701ae037431a847909d211341b1c3a30805064e27e85a50a3e064c290432181220a8633b82a0812302440268332861b0a8c27e859d03660c3428f844d08020d8c57b8683143a086c1bf861c836706cc1c2426188a20982048c7290e560c8404887350e6e27b439e44e188a218ea138c4e911c211e2048c091009a1a0413883f1911e0e1627e859d0a3e1484595896884c3098431f42718d0212920d9c4fd0b3a147c2908b2b02a205340d941939656063e5b38a2d0b0502460c78091070a104c5568339088a1dd43bd804d0f86187a048c04d0666063c3b6877b009a0fc43c185990eda1dd43bd8681012209c43b140918d02113431f809103250fc60c7877b0eea013433886630b7e18d4226886b0ec50e16209844508762ab43388aa4831f1cd40c7844507e1063e026818f06671a143e642a38d0a1144488418f8e660a8c026818f0e8e0ccc3a186710cc616fc4358741089a1d1c1c28332831f0a8c0c784e105461594338852c8acb0a8c296875905dd138615184e1031f1de40c7875489c311341f8c2a307e219c433743858ce218d2151c681009a0a8c222863485471cd43998681009a18d4397838504ae113412c870b05461cb2048c6810802206427180910f1d064e340840109d6138c06f8383024a00cc0c984718b4618721f8c04d0c690efe10d819b033a04cc568815505f607542704385809a18da138c4f1064621ac4be850f0b7e2a02030c3c907821872026c04d04e20184041c679092616943244061809a09c403080830bda0134138856b0cf2124c2268839070a1f2c4cf86488107013413883bf00c3159412b86790926020c03043bf809a0efc2af8736877f09c4026856b0cee15dc24983bf0c910e5e3b289410f5501863d98061113509c639a804d04e20c86338839684e30c8438e82710e6e1ca4379873c84e30134129855b08e21cf439b894d04e2161c2d489b50706048431783f10be909c627e852504e205cc37585830afe) (ReplayFast.packedGroup 6 0xd4447243698a0226a217fc44f002e0bfa02ec05d09c50d9e13f822f02e21e143dd8109047e0d5c49f41e98cae07a432d425b84b61faa1b0c03709822a7a193c3c510210c5622288708313193424e88c481fb19e453a859f093612743ea84930c96073c0e4831503120cdc39e867914ea124c398859f0936127432587d5039e072418a85cf0e6a174c2ea84710c66157c39680fd14e21cba07ec037053e2654439811b11ce03f4032852d064e21ba0c4c6790c0a062218ac5810f42186418a83fb074d0cde33c8a750faa167c32581c9092617443358a290afe160424d8507074d0c9e20a843a86231224188853a861b201c2e583d70a650a262d284fd12d5089e14482268613103c25180f110c210a217fc4010ac60e2a144c7a305110bc6251885885af009c0d485fe8597198c33284c105950abe22187f2821710dc0858136845f1e141ab81710a8e13ec04d827f045e0034116889d08062092143c4e309d6017606f8124807f0c8407285070a4a0f1418488230059009620489e70c8610740e180cd076a1a4c01286b30dbe1bfc143805d000200fc1934287881210741da83230b2d09861ea839083f70a1c13041f383e607ec05b8a4a83d707ac40f429b8e921d1440287468533162c53c42898c9a16b43ea409980ee02620dcc2ff068905fe3df85f7150e06e40bf86c684670df400e42278c96192414d87d484030b8417182010a2d08964a18636840b1a543738407109210a435b8001068d076627d87fd0f0a0b143dd4191869a0ca41c44139805a1f7c451412989f6151428f40fb87c20fb427540f389f6150c04d825c81b704e43158629013614e42f1857312ba00da048c57903b101b625b806d153e0242051c5a30e0e1852048c06d153a0bc2036c6730cea19b4036809101461d243bf80f30ead028e03683a3012203ec1e686750ca6115c14c80a30ea21cfc06d875505561bd419b874f07f2132c19c89ff061a25ca06dc0db119903ee25b841301f5028e0368299014603ce52d87e30b0e11fc07986270f29028e036872901230e8c2f284b70f720bac28e847d02521b0a036c6730e6e024433a806d0e55024625b805304662094051406d896e014c0c8872905320b5c03682250c42188c1138091048a00dc58a82d90b7e20d411d40918512296c4c2833114d21cbc04887c70d3e1a8c34686cb0da61a9c157820480db0a24329845714d21cbc4c2840700da0aaa16bc4b704661cd214cc66d0e750a561d7835f0be908ce45982d70531064625b82330529028e25b87f90fa2110c26d8a5706b901b637a86a50d72189427b84f90d1601b40208953014606421afc3b5076e2112178c2f1006d0cde428830d14090cc62c786d6861b03dc25842f1899a2232177c30f06b50b562d98616859313ec2a0853685572614198856c85332b24459429585a227e41bb8036850b17dc2fa83af146909fe0b88b1684e713ec55f4271946a1a4414282e084c30a14348425d89f62b92029c5e700a5094e2a88196843b0ce41b4857683ab1f7c016864f03a614820cec217033a075430b41fb8a0a003205ec51b017907de571827883e70c3c41341f186b604da0f6c17104ae2a6444f41a78bc6161203fc04d0a0201fa062c82d006d01fe062807f009a21ec3158419082611bc0f681a7021a27ea0d3c03703560a040d381fd0a9e0d6c47641ed85d621ea0f5c1f103da14e20e8c1f303ee14e2062c07f009a28dc43d817705d501fe0268501009a01fc0e883a30bc20fbc175838308e901fe02680c500fd062626c8634818b1a042a485cf124205ec28e8399082603120bdc1a90b4615fa062c635089a0d6a03fc04d00fe2c2c062417386e61392062c37702e501fe175804d02f6150c14c807f0a3a03140c487af05e200dc1908a1a831304ec00683a50b7905ee14c804d05d601fc28e81eb034e06240bd800d0b520e9401b85e30b7907ae17580c5818a09ca0ebc02911b507461d185e10f71069e09b87fb0f7614e20d0c3db098d06361f383e3107905ee1bb8a1b006d05ce0ef813b8bc600da09bc53b152e14da05bc3e707c614da04dc53907d614ea031c32d15b9013603184b7009a0b44177407f80561244575406380c612cc02684130c79018e04d807f132e018a04ec1eb04f101fe031844d00fe1a043fa407f80fe0b3416782ad006e12d431e83a305d62cb43dc407f80c601fc0188035045606bc1868281017617142d8800c80ff11342d7822b016e0b2404e8037096a0fe40c4807f06ce090c05988e702f622d415584e5027622fc43d40b7889a16bc11587b304b219e411d823d013a05ec45a806f026e04ec05981d702e5027625c809c80c7026c0c682bd016e06340d080350062018c12981a70fce062403f41a1816e06343408957034208ac12987b30fce08ec50b8aa083431a042b0825d04c2006a0c6c1d1016e1a040c681f703fa07ec10e418d83a20b340d081d1006a0d8405b837b0d0209c4269818d0c6909c60e8803506c202dc1bd868105aa06360d7818d04fe232c14a80bb04e10b5630d861303d609fe2d088c7066e02cc58e8270843b08ac3d98243142e0a020d0c1d1059a08740e8803506c202dc1bd818903420b5413841a180621a041c083830342084430c83210d5108760e8821d016d09c60ef81ff0019087601888f90d0208ac3d982cd0312)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc0798a59096203dc2168a0501c903ce4b9885106860396295860c81b7101c3f780db0e8e1dec4c98331130a1a74483889681b7101c3f785c10fee216414a85f50bee03e40f286a70d561bb434686cb07ea081c19f837902c5034e023806d001616942ce80bb136a03042c380d301ab1dfc3c087790e921914321828b09161a341cb876b024a241c058c8970d4d011e2d48383136a104c42584b3008e11dc1d280b10019034e069800b0e69034e03685a5017626d4060858701a61d2c3a685c10cae191419885f70a6619640dd87e51361034e036873d0b82196403685870b3a169422b80d3136a030415b85c10cae0cc44c289b10a65034e3c1865f0bea195c52c85330cb2264c15c86b10d4e0ebc19f88fe813705345b2404789fa08b4457400b8136011c1d185730016034c209896281a700dc0ba80f28017011c2b983a30136002c2d48ac7082605dc12e4047813616942ce806d008e16a41c180bb136a169c27e884b01b603942c2894301e600cc25a847901aa034c29f8539162e2b8419c83dd046613a4272872f0d1211544ff8067111103ce005825c81cb17841ca803681b706b40d340bd92b600da04dc5a9070602ec27e809b001a295c1d28611094212cc11285e3017a0ce44b9872e817b07fc05e853c813713f44b340478b520e0c05d89b50b4a13f404d8009083602c423b842b096612e4026854303e218b448180470d0a135c15280e6813716a41c184fd0136003452b83a50c2201342a181d1034d026e07285a9070602ec4da84fd015a01342a180db0c5a11cc07985e115d2026a072c5a9070626d427e87b1082601342a1812708f20e8c2b981f310ee2434072844d026600dc410811902e5049e25c84b508da03ce01b8ae7034d0396005817501e502ee05d89b5016616a41c184b9096a00dc07283a502220b6a072c0e505d611ea072c9fb160a1ee205dc9b5016602ec4fd839901ca177423c40bb936a02cc1db81110b522d1405d800d0642038c20d81a081772d1417583a308fa036405d802d06560032092c4070fdd04461188b1e81ff00dc2f088168133120c3f1405d82e214f2027c03507da18ac12c804f0a6a0072027c44b082e096404c4035888a26642098417082a00d402784bf097603fc18a805c81ff00d425d84bf006e013c1f6862b01fe059c42040ff806a12ec25f804f0826105c20a80ff01fa017207fc035097612fc22281110ad6073c07f4111806a12ec25f804f0862105c20a83ed135e2c1444e40ff809e104c20b841500bb0eec5858110806b0bec1f68627024a05dc093805d006a100c585405d8a920fb40bb84450c56227411d843500fa18c441e82c701f60f8402e40358a920fb40bb84450c5600d407f8631047e10d403e87b5107903fe16380ff159d049e09283ed02ee0bec313883b0a7210d42df889d055a2c9a092c44505f604943408679024e0efc31d412788260bec1dd81270e1e1c5438987170e12170410585f70b0e075a093c2fb024e1cea0ebc413082e10541f6862b0c4e075a093c41307da049c14341d78362290c2bf840f14ee0e9c2f581fd03ae10fa143c7350e561cdc398872d0e7a1c64241820b07aa08de2c889bc82af1c2c39582470e31049622284150c72095c1438237087e01f41ae82c701fa111431c82570c6a1054143843f00fa08dc1ae82c70aa600dc20983ed0c56189c092802702ae23bc19b4125824a0f9427583ff093d0b1e56782c702490d7622284130c560d7427388e715f6193413d83bb8e76159c241873086bb111431a84130c560d7409284eb07f60f042b581cf093d0d7623f849d01b2039413d8566850f0d741ee8033050d0bee17d8671088a12f43318abb07d608de11b843e866f0fb457383ee85f7105c20a82fb09a2133c027811085f719c433342a18bca1bea0e7c1cf0b761f7c2dc80fd0cf21f5432680dd09da139a0e7c627082a19e4501864b09361f540e9897882ab073c33c8154839f156c18a40fd866e073c2af872d054219dc07e42a185421cc439e81cf0a920bec39784a310661cd217dc2a105f50c9e22287ca81fb111407e863885f7102439841cf8b3e073a03cc0790019073e33b86490c96039431a849b005a073c26c861c85e70c9c32442c7959e00a406f8ab2843f048c34382fa8397155424b41c587920c840e5409d84560bcc04e81c504f10276115809d043d094e10a8b1a811b0b1c046825286f313e4312812f0a61094e260803682ab055412943738faa28a2144c37316450426260810884a713f42d287c90c92039401681d3007e25e20aac5ab0c920eec1e282888213130c01b406f82e2153444f8aed02122a6457f8af30a0a14f403d806f04a62bbc00d819d02aa0662129c1710a9a14f456980370426187c129837907e2185a21bc25516190f0e04d853b0912238c1e144298cf21eca20cc3ed109d103e313840b8afe0f9c2c144038bc2235a1f7c627082a104c1dec57f0b0a0ef41d343ed882e105400642db859a278201ac033006a0b6a0bfc58d02fd0f8e39688510e5d072e13d81cb01b200b20ebc02903ae285413d43d58812279420e831f00b6015c4f443b788321f5a1ccc1b108150e5e2e682b70cb1042e2818357087212ec21e810b08710e46160803687132b8c16082f6870305c42a6836886fb13a4273840108a90dee4ca844086a3) (ReplayFast.packedGroup 6 0x8b615f8390844f007442a422593261a9c15541ff803e045a0f6c06d0e6107363f7885b0d39070e1188606830f2bfc13941598b9e185a0abc159030d04ee221813a82ab1644547864482a30934497413b86a6152c41d810b07da01ec21e412b84320e22093cadd121205440ee40fd82e60fb2060c21b025502c60de89e30f7d02960f486d88147096c4d586a6812302dc177407f841208da027ca310ed5013601b83fb09760cd2024c04d0e62120c204804f00921ccc3d5872c809b01fc3408049009901fe02780c10e7a1904048807f0e52052c05840918e62013c2418700809b013403f87c50a92111428085cf06d22484051894315521eda027c0910e62030439e80a50a86154c02780d7839a1cba027c049014a154c112804f0a86030439e872b129a21b427e842c814b0244398848300920ccc052804f09fa21ec3e940a5866613840488731014a120c2cc86810e6e030439e872b0e5e0bc439a87e309f607b41158728814b0244398848308120124060873d02ae1cb438c872b0e5e1c2c00881cf12921f8c41f805709461fbc224845b0d760292048c0910093113406b85af0091035e11680d70e5203f439987270e6d03f632086850182240c31d40d7845a1cdc03f873109061c12048c04d09f60242061c03d01860292048c07f001607fc59583ac8107070c4ba4047851a241a01ac73b076e114411380c10e7a1ca41588083006a1cbc21a82dd0cf203f4249804d1072280c449879701ae0374023809109d20d8c23c409185d61404093404788f60e9402340358cf2111431c82570cf2111431c8429006a0c5407e856b06561e9c2808091046a04ea041c0c101061cc40aa873d0e520ac4229ca070e5d089e113873a88a31cac14f873a876f1cec2268a830cf2030439e8227076d112e05a827a8893096c0f4878c886b281c398416782ce00da0e6c94d1461066e35a86aa833306640e6819a8863171c3c6442d90f61ca2215c1090cd107fe00581fe883714042f08584882f05dc18843c7837a25d211cc93f04722d2216ac02705aa07341e3441586720b22201c52512f6149a1f8c6a711fd0fbe4098aff07cb2aac01b43e1927e08fa043c0870e790f662e087e50bed01c6038843a8277100c09d41ef824611240f788de8013002421e43478dce0d1a1e4c9cb15a907be20089d103de2652163c123058d0d9e127836685b70d4c2a882db0f2105ce12a81728783148c18387bc877f189c1f681330a410e561fd80368623189c18842f38cda0bcc09443838aae16da069c0af01a50d161158ada864304fc0a9421f8b3a087a0e4c1c90fa9057603e8b00812f26040ae880107b20d12049c093012e113c00e430187f6233c30d88d1064217f2152c6730ba20b2a10fc501072907be10a86870246087c17c832103dd05e61f6893a829f08ac24a838305a606a423583a307820a0208cc4f514790016349869f0d7a00141808458819301dc121889d02f2032401b41078202041c11e40c9888e0fb4195408b8192033404540918a02111433c86390c5a2d3c11a8357129d012602485590665012637c83c90ab213f41df804d00fe002c04882a508a604a402482eb0dd6053c0c7832d0afe00b423984670bc6039c08c80fe877f156406a84fd077d0f761fe832d07190f564428720877f148428f86eb065a0ca41df43c98ab2284a1e2c3ed0c590f060b38b0886bb0d742bf43bf8afe160c1f383a6876f08b4252854f0e521cdc22686f3076d0eee5858278844f19e411343b78eaa1de42d78725041610a433c81570312089c141881d05c10eb62a1890a872b173c2bf437b8aa220ba1b0c5510ff90d760e88aaf0c2d0d0e01585b915250cde24183d482971cdc0a587370e661624329863b149e1cc420984b308720d5c023414b8e66162422184470e5a1c2c41882ab066e26ea058c7370e521cec39985890e5e052c3228705051a122c15587ed120e264c058433780ae2702012c48300490cae25f88c0864f0474343860b07fe0e2202ec54d00b90bee19c882a85b7189c3c483ec858f113c46f42c3895a29ba081c2c3058a00da025c219005900260048103000d0026025810300110a5640385cb13bd0a1e223878684bb172c3e7425b89520ad432d425982461a1c12d40f581ea196a123c2ad045d0246005804701221482023c501008d08ce02b8420845b1a0451042258d0a0c9a100c4830fa507fe0c7845283e716340a2885682a305443ea41f1891a016e02d841e83af06044fb41cf856a225a0ddc5c905661962069c54703b22982012c02513c902ee33680d3017506b6223891a8343091c100417f804605fa0bac3ed06f505ce116853482171054085416784560b6a05fc5df10a502be3c9893e801b02bc00640a98152003205ac0b5001901ee03d800c80bf017c006405180a2003201cc0390019002600480be800f001c05f40f788122632079c40909020eb420e408d8cea2a7404640e584521a3a06dc65712662c9206ac5a50e76002c2c38a4f0e61030633880c101a72a7416c8360818319c405dc6670cca179c084404792ce258c006400b808e01b400585a50b3a02ec4da80c10b0e0354069876d0ede1da43a185c10cae29641988985120e1962069c5870b3a16944da80c100da02ec005804701a6035422b840701b61d343c1877d0662261415586910dea)) (q (ReplayFast.packedGroup 6 0xf1411f8adc881f0c1c16c809707de0e9411f80b315ba1afa206c9cd084e264413844038c4225bc4a343f985b2193a1f8c409094e241c242805a835710641178177035622721f7c30705b2025c0a7430387ea244a11dc4a902fe244c0dd83f0835708ec03b826281e308cc0d5400180020c0c078439b8a0e0e6c2be437f86fe02e456c43e78e5e128c04343df8e56092c385406d84aa01b2155c86d022a0aac3a143d18ea20ac43a1439f940e1fdc3b440d781ae1cf2096c12d0d8d01a60348308822b1e04158874882270b84171811302290e763c08a070ed506360c6841a86e70e741b943918e22092c3a7419789e2170c3e74115822a28d20cac287029d006e0ca81970ac6006a1bfc0b3061e0dfc1cf430f849a141c2be4277835209dc116839108c1070e27d8866829b05340b581c280e3111c4ca83ed061e01c21e2cb67148600dc1198351029d0df614382d314860df21e1c5c908610bce28085e105e50ef61de857c82f715f40bd83bd847e00b21dcc50f0a2a13d40df86c6875b02cc1cc80e70466017c12683ac8763005c2ae83f9089e23241ef88b8874313ec409437d850208cc1bbc28706e70c4c0a7430f888e042a179c2870af90b464828a0c81ab0b6406a41018202209411e41ab873e0e9204dc62b07da06ac5b5895900ee026c13142a189f615041f7428185120bac016427d82060bda13cc171144508c6343823084c3084c01b41a59656069212fc68701720d4408e83a5012e0df2109c3fb062613a20f6c2a7006d0746200886882df155c343821b023a16dc1c440bd822200dc06281d101790436368837707dd0356119814e817f151c27d85db02de084c29e86170336147a05ec39f050102ee1bb825f006d02d62a580528133015c4db4035801600d42818099162a02d42c380bf061e0e8405e40b58176023439d800b0a22191406a8729050609e40d7879c8133177c00540358762002c05a8733006a177c13f4035821a161c04680b50e661cac00581ed006a098439d80990bbe09f439442618a8a13ec1794035821a161c05a87330bda098433687c914520dcc41481d3006909861b1808d0e561c640868587001602d439984fb0bda07b439d85df017e15fc3758261074e0ee401a42618bbe130457a82ad122a09f40f1410d816a1ccc046872b0e32082c1b188f703da04340bcca4f0e75043633687c90506217206ac00b011a1cac1688abb0e5217a45888a5b0e7502d600581ed016a297439d40b58bbe19b4588810d1431014e1a9883b02f1002e05d800b0e660a9439b873b14ba07b2005c2a500a61ca405d873b00160234395873704fa0a8453382d103da102424189e714d20cc4141868d0f5a22c4374809f016a116c22e82fd04c1014e05d873b011a07b45a589e6801716fc27e800b0cda16941b9896d0f91002e39d80d509421cdc2df8363011a1cac33482ad04fa014c39481e300162a6c28840d589fa16fc0f680d50e5e12f44e7873b04eb120c20489c281ab09d42df80d509fa15fc0f683bb0632211423f848314521cea1ddc51f0a4a157437542758e6a16fc06a872d03da09d443a872e84eb13f42bf857d097a19a4595860f04ea062c1e243b1854a1cda0c3c7fb030d03ce1e883af01e61ac20bfc5f7076217e207ac4ad01ea226207ec99501f9007e00f817e813b0af404e42d3804e0b4a1dbc457093d001e22b8006874f115c1d343ad88f61cc21d2c4770e610e8e5b08730873f1b0c398439d873e1cc21c8c46b0e6102b60568730816702cc39840b981721cc21bdc46d0e610dde264873086a312e43984313896a1cc2183c4b30e610bae24a873085b3124c398428989221cc2143c3a30e61097e2628730849b0e94398423f873a1cc2119c2eb0e61025e20987308007000c04b422189f60f0a04ec2510139011e1458046841f103411941fd849a206a07fc50101fd041e0818106813713fc04d41f58bb20d420c8c545032107662a381d8805700ac107419b860e0a220cccaff00b901b600b855100d9053e23a8730821311e439840af88fa1cc2022c33f131201142e585cd033501b60b880af06f60664110889e8017002c395873b00da1cc408487a9029d002e005873b0e56092c385824500da1cc415082d900e608f4115814f81321ca2005c5bf11ee1cac125870b00de1cbc39e86590cae21b451882ad09421ca43988377006e2b641d1863b0016053c5218b4482e7158c2ae863a80df01dc0b983ed035a0a1c4ca816d04be08fc0fa81fd0c5224fc187858480bb15340b8805d162e1ff4189862900dd08fe03b8255047d00d601a840286fb00d41be4385806a2352131c03504c50e0e01a845486c700d439c4359806a15ba0d3c0350ae102460488536821b01b4280887f021a04243fd81f5152a069c18783bc86af158c00b844f14910b2e088844a84fb08ac1688237085509e608488b28093175c1654035809200d2004c1a904f209f4314811104ee1e6c1878008838714240e142398b0615fc1f383ba83171424546408f80ee023c1f6889d06b220f2047c0770456246c220835706b2062c121889d011e08e405a8384866713cc1a4432b83ca1b6218ac3ed0362103a178c0eb05cd03f607e81ac85df28b449242ab8b821fb419f880d12ca14ca12bc6a714160cf211bc1af09fa2282083c2510456041a118c21b0705) (ReplayFast.packedGroup 6 0x1a603480210605005600a805990da1d0a00ac36510da073c32b86590e9212ac15986a70d2e1bb4063802107ea244c2fc871b002a0b7c4a4805880cf000400680670ece15d43b885010ee617243a2897f0ea616fc0e7891f07861dc43a9806d03f624541b0872280db1dc41af80f30bf60d840fc40678e560004033890f039e036c25184ab1296101c3a4877902321734278878d0c4a1b1411483410d1e0c7418283931371019e2df8001001a1404033876b00da09241b0872080db1d0c15885c90b8e16fc036808f078501b63a182b101d60d841ea4067801a019c1ef806d11ed021635386ed0532035419280f3010a1452033c737080e073c2e485c70d4e0f0c39482b10232019c4e68298810b143c27a809a80271e34353869105320c944dc400184ca00043a98751019228c4009875509e229fc04284070cb20b0c19540c98eae101c13282230b8e17240098a0705861b62000c73300021cdc397800d06ca28c400980c881a308fc1e540c98cba101c09281bb005e1a9c36686ed018e00845a983f50bea244c286862500d21ffc39a4069825e058a000c73704ca00341b285c10b8e172403487670ee2101c00984a312e6096c503869500020d1a034c94d0b92171c2e0826506ca004c12d83c30d8a1cbc12d8a07094601a204fc0970f21026e2fd88870412051a033c6ad139a09c40118325075e10ac28a405990da01b438640518dda07ca006c00d06c500e620b82328027140416c806700b20d4418982d7073200dc14e80b3035e0f6c2c2824d0221003639e872b0e6e004c15682b1001a00e4028891d09fa16942df85c10afa15fc3a38b2b045e1bac36e40518072003427e85a500260ab4115809a807300342d2801305660ac415a87370c8200e40c987430e821fb435086ab005e1b0436586fd00a228c41fc8283013e14a4155817d06b1027e28587470a8e1c6c124820b108e05940bf82e90b3600440ff405189fa16942df85c10afa15fc3a38b2b133614fc36e81c7128500e615982b1056a0f1401c8a310e5d00e61e284fd0b4a0ab42df85c10b8e0f0c0ef857d05ae1b1459587d50dba147c484815315ba151c1d4839b0ed200e4184400d80260acc15882b50e6e0034212809f01921d143a0832301a2044c028874681930ab415a82b3001a1cb411584250192030c39a873301a30c8c0cb81130835032611588c3022e1cca061c5e30bc2040401b80c904c601f434d409f8e6e004c00682b305620ad42e085c70caa0f0c35386bb0d8a030c3a287410e8e0c8c04f8051860e0b6404b83ef074a258c3d3824d00a1030e39b8013055a0ad400685bf0b82171c1e1865503be0fb406880c3148a1d82068c1df07da29143b840c38d8a1aec15982b50d4e0ac415683230456230c0d5809f881204f449b8b5301860a6422f88fb1061003615982b1056a003404f87450e8603443a0409f8e5a04d439940598bc6178404f8058826b0c8c08986570942019c06886b1032e1da2068c323080e034208bc32302261f740c54113881204f432b8b53094e1a9c51a82990bed03463f68b530d4e031e14c8284813f0d4401b400d8b7e17042e3865507861a9c35d86c5013e00343a287430e82180c063409f89de14043b887690ec20c8c418840716a60a62006c2ad059a00343af875d00d304f4102806910910036204822b03be03dc006857d071e266c22f81a7018624da006c7970f4609ec04f800d15f2117a063c323126e2d4c20882990779004e009865909fa16942df857d0afe2cac36e81c7026a25340e181528027004c32c406785b2140402c82d7031501662f185e1006e02e4084823f0ae62b7a009c73700b2004c399405b859e0b2a009c4250b82016c12d8307012e0fbc12680eb035a24fc03383df00260b9a033c7a70ec1004e2e385c100ce1b8c370801280cf17cc2f88abd066620c2009c69705e20c8c2f985f104160dc441889bb0026015c4a3405b8b92171c35086c10d4e0f0c21285c10b7e016c033824904962764068839100de1c7a033c6a7084a019c3a0808f93b2102409e81fb04e20b8c24280c7083d016e35086c10d4e016c124824b084e196c25080d10ec2023c1c840d188120c8c07b8b530532045c51a83b905c9016e34a86f10d4e109403387610a020b34204865b0942023c388813d022607cc068805a83e70a6406a413d881223f206ac3f5146a17ea033c32313b2102407b8b530d220a644f1885680b31cdc2e385c10b7e01643af87710ece140450382cd05b2073c3a283c3123e12840d38339133627fc06a814f0b0a2ba4033840d027a2c820d3c771101e253c0b881a680b31cdc20985c90b8e17042df864107861aac36786990dca10a40f982490496004c396832306e20db42f783f3106226ec45d84f3128e01642478a07069107ce0f986af0d4e101c50389cd053210b43a0811904e2008c192819f0842100c287442d8d9e1ab43d5883110ae123c27a89e307e610ae44381468853114c213c2cd0a021cd20f9c1f30eb9104e0e7872e83e70c8c35389d9081203dc5a98a350d220a6417081f307710ef64a3883087331e5c1de42cd85ae08ac0c58351062600dc0d782cd114106ae183818b85b2104c11f824d15ba00b407880b30731026e43d81ab062a0fb404d85eb0315106e358865688271ee406a43c589fa16941be82d907f2))) (q (q (ReplayFast.packedGroup 6 0x13e448981628007000c00f8035000218ea00fc0010e76000c39b8589003e217c24185110c8a1ca41418a45046622c40d8818d1615007e01a801e8047101c092804f01de015200fc00100060b7431d873b0e661cf439b8589003e1cb4191885f0916123441889bb10ae191427a84f3037e0ee4348868d052628943528993029600f401d819f0e5e21244ff89ad0f31007e00187370e66000439d858910be120c03c800d0c8a0a0c000873b005e1cbc09282c3044a1ca415e8a45116208ca00dc6870246215412980fd0039000e1b182a50005003e05988c706fd000e00080490bda1cec399873d0e6a0214001800f0102009403d400f8e6a1cb418b825d0e661f0439683231372161c0a0800f07be006c01f400f80021cec3968a85064626e42c98587038205042f6800f02fa006c395808914d21a440eb86d501d6008a00dc6870436093c036801b15b205b41ca8b32801f0004385873b0e5a0c8c38c801f0286249c4f583370dda0c1c04b86a701d60872001c7330e7a012439a80850002110c39a83170e7a1ccc39d800300ee016c037872b0906190c2ca829504b629a40eb40038886000c202840900b2016c1a580508007000439e870b0886100439a83170e661cec001817d02e6003c12283df0d0e086c452806d15b1003e3128295150a06040f8804306320e341c3800f067220041bc8a4701da0266217865a8087144c4dc81c10259000e000870b062e1cec3128735052a1ccc0c08443084a00fc38c81f1014e1a340eb86e101d203ac0018ad9013e026402189b6813f26e420e858709060c3c04b805100b50216000873b0e5e00344a8899d0586075c2ca81a30f7d0126152804880ab0b0c0e6404980021cec3998049010217b4012805500f70c1c04b81ac80ab00341c0871900021cec39e872f058626742f68081004a0004397873b0b9e02143968323126e1eac02a847f00f6161c46386450a2a047c1418145075a039c0e681e3015a076c343826080f70bcc187835b127e20f403d40858b9e14042a588e506d20d340bb893f00f708cc3d3405b860e025c21d404980b619cc0244079860e027a02dc00100b604ec21285290bda1cec399870b0e5a0c8c0f383810a02173c38c801f124e27ac19c83cf0dda256c41e86e102ea0d2417e807a80d30a5c034405b80f20d8c00085cf0a020e0439d872b0e661cf4385872f001a1c64042878b14d2073c092885b039a152c472808903b60da41a681a101fe05dc141805b03c501e603c836281371a1c10d824f00da0662047c0b904be26cc14040798702173c03c808580021cec399870b0e5e1cb438c801f03ce267419183390676083c4a78a2502ad01e62e785010d0e152c20081f511ca0da4555861302060d340bb80ff0b0e231c0548079023a043c1a8817900030a7c000406f84a207ba036c11d058a0be2034c22d05ed019e27e8277050e0b4a031c097017606541d280b9006d00fe1b78718804307940a8401f8e161c644af872c801b101c3974001806a0002001c00302861f02004c5bf082900061b1873d0e56000400f88f9001a002412d873514be26ac051878d0e520ac41f380130d5e10243998317027a02c431281fb02621a34050826a803f007c000400d8b3e19f40064015848a0f7c47b8aed00e60662006c64905b2167c33e88f909fa1f243248015112600343ea401f8b3e173c280857f002b19f453a81c9031100360e9840b0b0600fc1d340098cfa0b6453a400781720d441d24001804200040068007125a110c2a2810b127e019a003c021000200342d284fd002a007c2b48007166a21ec18a85ea800f018c1e285a50886001c48488b10faa12741f68008800f13f456e829d065a0d0c00389fa80cf15141a9883b08310086010873c80c713f42d2855d1146049a027c3af131d0086000800d009e00840318067073e036c25183d080cf13f42d28545025207741968329031e02dc1d340638eae04541ce4021809e0004006892b05b2169401083f909fa151409481dd03aa0ca40c780dd127e1e9c119837b10760dd40cd84e4809f000427e800d06ca08ac1e2801f0b7e013c51886590ea20ab403188c30aba04e4014812680c71c8432b89a1041608ea010c3fd065a034200fc4fd0b4a0b5c2bf87d50776018c4844015800213f42d2800d0a8a04a40ee832d06522b7409381110dd608e2009c3df00de23da000c737001a00042218425002a1d6c3a9802f0eaa088c27888050ffe007c19c80670e7e264c4998659052a128415c843f0d62004c03b802107e21c3a033c265081e268432c865701f20caa02cc097060e10e200ac0150e7901464b1807a805f00bc03385e313290056028800d00021cdc00a897f0cb21fdc2df802f0ee100560dd8443084a0d9402c886d0cae196425082b500ce1d1c14d833907ae10e435886ab002a1014372848503721072033c02f02ba0aba02cc5bf129a00be280802e80a31cf4000840f001a1cdc02887330376268412d86a70dda1aac36583651296102439a84f10ffe0054034862480a300040068501045600bc2df8a6b018500be1a9883d12b60fb44ca879080470b9c10682e2802b1a9c009802300a1000639e836300020034033872b002a25fc32c4015802a080c02c836510da073c32b81bb0fda101c3a3878d005e1a9c27886ad0d9a1bb42978625010a) (ReplayFast.packedGroup 6 0x1ef41e0830b104e18b4300823500d900660018001002e1a1c00e8027023a026c00c8401032224fc01482c509f6072c1c48ae3043202ac0164029800601dc00040278a8213ec57f8af115560b241c1803706aa0fa457784e309d6184c06f8808803b026c343812304a2094c00e8033058a01cc03682f501260864070810700b500762a084fb15fe00dc29c82c907f605dc1aa86130482202402f8092802f000c0008541002e00ac25f801d004e00a4368826302220b3c50f4029804e000c000802b059e08ba013c0030002005c015801d0a8212fc01780310da2098c01480270b0e16d4034402980fa0f82013c03104c60efc03e8177127e08f408280650052009c19781530a4d00c639e84fb0ffa16fc1238658805f1004221835305b62bda00ec4bf0062150427d80b5088e046c03a8071087e10cc1e0801d026602541398a8901c601ec273402b8542000a00bc0070002000c00b80390a1617b4034872d0906102420f8647019a0c7c0418642802f1a1c2a083a109f600dc09b80c503d628ec0cd8916801f1554200844f01520bfc00b825507d60f740ce802d023e0ec2000c73d000200ac132800700d21cd439584830812191c321828f0522297c4d5825b009e1e341da83ab0d76116421140018e7a00ac003800300d21cd4000872f14e200bc396400180d20b741328003001e1cb401d82c10002011a01dc0690006003c39682dd04ca00ec023c70b0812279c52780f7007b07c456a4001897e0474343844700ea0cd4273810f07fe0364000403b8d0e111c091804d042a0a9c15d828313aa269a007c039001d00be01782c1000605bc08e85550d0e279c52782830b0e0bdc10c88b10596054c1948526801f1554343800f007600f400c81ef008e2b8c1768060807b003c221855508021a1c1c583dd069e000401b82150079011e343891902460a9c4ca403b801e110c343823104362294000812101f600f2015c73d00d21ca401580070006142c2f6803a80571cf401580070006142c2f680690e6a1ca424180470e5e012c01cc11d0d0e100401c40478906216c5038951008e191a01cc4bf088613aa015c069007200ac23f80070006142c2f6872900971cb4321864705160a3407b8974807301a4015847f00721f4a01dc72b05621f8c36d8487078e296a015c02b000e000c28585ed00d21ca439680f7149e279c145828d12e900ae001850b0bda00ac01c873d00d2029c3944039800600be2aa80508057000c003800f040201a2007c44308021a1c46f84e302422654404821503a1001e001800f0a8213ec017809f00960d4405c8007007202da003c0030056100400382eb0502202401d8541042e0562003c007046616740a6803a8097027c2a08aff010a00e402582eb0502202404880b3006d00e62a080388097021405685410626012a042caff0a8213ec20080b1011e0212058c1f50161021604280bb006e167405f40bb95a60c4c1b9816b01e102de00380af05d60692059c2110c2a137430b40b1818a08ca056caff09f615041f24091813e150427d83fb062600e4025808f85aa0a02025c4fb074a053c05981a4805700ac02582c10456023a025c6870a822bfc0568121009500ae343809f0a8213ec091802b015a0244144812b0501024605c8351070a04241938090815b1a1c2a08aff015a012e40486130c2a0ffc02540ad8d0e0bac14b821303d9027e2a084fb012e204c086809f000e0bac2e7859d02f5027e2a084fb030e02f2017c73d001e000c28585ed00d21ca4017809f014f1cac0f182b10e5e01a442d86450db60f1a04fc077000500be034872900061094150802f01d21cac0f1891d05620b840f089d8805f150427d8813060e0a84081810d023a01f444e802e80ef150410f859d05460bba007c73d013e000c0348735014e1cbc006899d0586010c3958a5f039a06d414782810c8a06f4156800f015a01da053c09f014e000a056c9fb046502a62008356814f167400784fd060e025c1d280af05d60a04126817b0352044426f8ad880571a1c48c8123058e0c4c1a88281005600da021c4fd0b3a003c1be822d008627ec56c8233000e0a240338280813f027c39e40a38d0e155c10d806d00a1027e04f80a300d217b439a87290e5e0034396899d072e216c19f89510586218c350878d0d2a01541bc86bd0de20a2c02083f70c8a0dac0db831b01ca09b2051c09f014601a40f187350e561ca4397800d05621b6c3228397037a0152051c00301431a1c2aa840109fa16740288521023a0d44162813f050213a204fc0030a1617b404f806903c61cac39482b10db61f8c322848b078d027e001859d013e01a40d9859d013e13f43438097014218b423f8281127e191c10c830f050609bc2e9827c8143155c2ce84fd012e0c1c1bb814f074a2cac29286eb0afe17543028650813f1a1c18388ab03a2086414040518b3a0142042c21f0dd6248a021c00f13f615fc2be817b061e06bc1438297008501ee30484e480ef001c007837702cd000600083b680df00040a5406980021cea031c0010ed9016e00082a880b3018c0a781af057e093411f811103ed01463438ad90c2618541fd815e809f028c507868c8093163c243864280870b2c01b403d824201a201dc5cf0a0210042a5835c805f0e8c087400380061cca00fc0890d220a541e9830d0d92)) (q (ReplayFast.packedGroup 5 0x15144ce802312ee1f640aa4011802e004400a808b0c8e032c06781fc802b1fb4008801500361a441e1878d0cb21f94010401b895a026200cc005000613ec00780190e7a1cbc25186570b7e09d200cc013001e1cf4397800780021cdc3f6800500321ca400382248033094409187e7020e02741a28ae302ee0a24120823306e5004e007800105ba004c39b873d0e5e1c2c3f68019140e128c133806b0149006600280030a8e13ec0b880d303b21e142448a230622266c50b8ac106a202ba009c005000605c413f81d9086e2c02007c001000a003c00c803f0e7a27d4009806f0e51006600283670005005e2c882070c8a06fc47840158b1e0fcc32183b3124d003e002800305ba0d9c00780130e161cf438c801504ce012420489e7007a293a00ac70b0006142c21280790e5a004400a80ed131612bc35886f70b9206140ad86ad12ee052200ac1e90cae196c2e3842f044a1b62009c367044e151402940099342012434e400580d2003c000801300161cd439e894d0fee195c07c800901ae268402487f704ca0b744fa86d90e1605841ec8409090627942c881f1083a015c00240098e6a003c005873d0fee00044a6865701f2004c0018015095613f4156826505ba08ac00486d907b2161c00b40158fee0ab4001872f045600541408289038a019a00bc37d110200dc11f80b908c50056183809700b1004e007800100161cd439e8729129a1fdc32b82b900261cbc25582248027000c007873500161cf427e8001129a195c39482670fee0adc15c8425012e1ac41e68a590b0e22041268b4e801f000439b400984ca076c11b86d910f1001e25682b90cb500061b180010012001c122872b002a23dc01a822b00ba1cf40b487288013001c000809b0e3200241b783628013001c00e8002800f0a941b18001048a001c01f800907bd001e39e80070e5e1cd400085ed0102005c39588f70492000c007872d067e03d400984ab14be095a00bc0810e7a01a4003872f0e6a00042f680170e32000c006802512a2267402182c30e520e5c3c686bb0032128448c872d067e0c7c502833d0d221adc0208183051608a452a826880331cd400380a107c5005e343821b04b2030409181030602155c001401381ea0112003c363000209140098007007e00260518002800f07bc00d4001854a005c000800700060064013822b00121cbc01482630e7a281c15682d0805308ac204854109f61ff40b88785112a090c19c85188013000400b800701021cf400185ed004a018c51880091179009e00c8017000e0f9c39e40198032005c00180010d0e007401382c5023a026c2a084fb044205dc1908917124a) (q (ReplayFast.packedGroup 3 0x34534898300a9000e0008737006a1cf4002872b037601a4534800304b6279c14780088007000c38c800b000e025c522400b806a1cf40008737000a1cac0348087123a078c32a89148007000c005872f0002001439b80350e7a1fb43958069000e09fc2df865914c60cc4044400b800600d439e8007000a09fc3ed827f0f0a2254117400780161cf40348001000a1cd43958737129a01fc3fb82b3066229a400f400586c60234034873d0022003c00082dd0e6e1cbc002803f0662001c52789e704ce0f22002c72f000a000c0ec878505f609e2008c73d0032004c002800309f6003c00087370e5e1c2c38c80110e5a) (ReplayFast.packedGroup 0 0x1b180030e5e000439b80350e7a001439581bb00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312438 : (runProg 6 (evenMask 217) (s2312438,get4 s2312438 0) p2312438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h44 h52 h53 h58 h59 h61 h64 h90 h91 h106 h112 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u117 := (R (R (R Z4058 u26 26) u53 53) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312438 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1168,(R u112 Z2054 112),Z2889⟩,⟨Z527,(R Z1480 u125 125),(R u42 Z2334 42),(R u112 Z3307 112)⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R u121 (R u117 Z2525 117) 121),Z3823⟩,⟨Z957,Z1837,(R (R u117 Z2750 117) u125 125),Z4164⟩⟩,⟨⟨(R u6 Z262 6),(R Z1213 u72 72),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z590,Z1523,Z2382,Z3376⟩,⟨(R u112 Z781 112),Z1705,(R Z2589 u122 122),Z4038⟩,⟨Z1032,(R u117 Z1890 117),(R u117 Z2782 117),Z1032⟩⟩,⟨⟨(R u1 Z379 1),(R (R u91 Z1373 91) u123 123),(R Z2222 u123 123),Z3158⟩,⟨Z633,Z1563,(R u112 Z2416 112),Z3472⟩,⟨Z845,Z1760,Z2674,Z4078⟩,⟨(R u6 Z1076 6),(R u70 Z1946 70),Z2811,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u90 90) u106 106),Z1421,Z2303,Z3257⟩,⟨(R u70 Z676 70),(R (R Z1609 u64 64) u160 160),(R u112 Z2479 112),Z3642⟩,⟨Z911,(R Z1797 u67 67),Z2691,Z4107⟩,⟨(R u7 Z1120 7),(R u71 Z1994 71),(R u117 Z2844 117),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1178,(R u57 (R u42 Z2070 42) 57),Z2893⟩,⟨(R (R Z552 u44 44) u140 140),Z1485,Z2339,Z3312⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),(R u121 (R u117 Z2532 117) 121),Z4015⟩,⟨(R (R Z976 u52 52) u148 148),Z1848,Z2764,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1235 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨Z607,(R Z1532 u90 90),Z2398,Z3384⟩,⟨(R u1 Z795 1),Z1722,Z2594,(R (R Z4049 u26 26) u90 90)⟩,⟨(R u117 Z1039 117),Z1905,(R u117 Z2786 117),(R u117 Z1039 117)⟩⟩,⟨⟨(R u65 Z403 65),Z1393,Z2258,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u6 Z647 6),Z1569,Z2421,Z3500⟩,⟨(R (R Z870 u2 2) u26 26),(R Z1772 u3 3),Z2678,Z4086⟩,⟨(R u70 Z1091 70),(R u70 Z1951 70),Z2815,(R u70 Z1091 70)⟩⟩,⟨⟨Z478,(R (R Z1451 u61 61) u157 157),Z2309,(R (R Z3263 u123 123) u125 125)⟩,⟨Z686,(R (R Z1613 u64 64) u160 160),(R u112 Z2485 112),Z3661⟩,⟨(R u91 Z926 91),Z1806,Z2695,Z4126⟩,⟨(R u7 Z1130 7),(R u71 Z2002 71),Z2849,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨Z161,Z1193,(R u57 Z2080 57),Z2902⟩,⟨Z570,Z1497,(R u112 Z2357 112),Z3320⟩,⟨Z739,(R u65 Z1681 65),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4020⟩,⟨Z992,(R (R Z1875 u5 5) u53 53),Z2768,Z992⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1260 121),Z2207,Z3096⟩,⟨Z613,Z1538,(R Z2406 u48 48),Z3390⟩,⟨(R u1 Z809 1),(R Z1742 u66 66),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4054 u26 26) u90 90)⟩,⟨(R u117 Z1048 117),(R u6 Z1921 6),Z2791,(R u117 Z1048 117)⟩⟩,⟨⟨(R u65 Z411 65),(R u91 Z1407 91),(R u112 Z2268 112),(R Z3210 u122 122)⟩,⟨(R u6 Z653 6),(R u91 Z1573 91),Z2427,Z3519⟩,⟨Z884,Z1778,Z2683,Z4092⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),(R u117 Z2834 117),(R u70 Z1099 70)⟩⟩,⟨⟨Z504,Z1460,Z2317,(R u112 Z3296 112)⟩,⟨(R u7 Z700 7),Z1633,(R u57 Z2490 57),Z3696⟩,⟨(R u91 Z933 91),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2699,Z4147⟩,⟨(R u71 Z1146 71),Z2011,Z2863,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1204,(R u121 Z2107 121),Z2909⟩,⟨Z577,Z1511,Z2365,Z3353⟩,⟨(R u112 Z769 112),Z1693,Z2570,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1001,Z1883,(R Z2777 u53 53),Z1001⟩⟩,⟨⟨Z368,(R u91 Z1356 91),(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨Z622,Z1550,(R u112 Z2412 112),Z3441⟩,⟨(R u65 Z832 65),Z1746,(R Z2642 u123 123),(R (R Z4060 u26 26) u90 90)⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),Z2796,(R u6 Z1069 6)⟩⟩,⟨⟨(R u42 Z428 42),(R u91 Z1411 91),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z668 70),(R u91 Z1579 91),(R u112 Z2472 112),Z3610⟩,⟨Z898,Z1789,Z2687,Z4100⟩,⟨Z1105,(R u7 Z1977 7),Z2838,Z1105⟩⟩,⟨⟨(R u91 Z512 91),(R Z1476 u125 125),(R Z2326 u125 125),(R u112 Z3302 112)⟩,⟨(R u7 Z706 7),Z1638,(R u57 Z2503 57),Z3756⟩,⟨(R u91 Z942 91),Z1832,(R u117 Z2742 117),Z4154⟩,⟨(R u71 Z1153 71),(R u112 Z2042 112),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1170,(R Z2060 u72 72),Z2890⟩,⟨Z532,Z1481,(R u42 Z2335 42),Z3308⟩,⟨(R u71 Z723 71),(R u1 Z1653 1),(R u121 Z2528 121),Z3854⟩,⟨Z959,Z1839,(R (R u117 Z2751 117) u125 125),Z4167⟩⟩,⟨⟨(R u6 Z263 6),(R Z1214 u72 72),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z592,(R Z1528 u90 90),Z2394,Z3378⟩,⟨(R u112 Z784 112),(R u42 Z1707 42),(R Z2591 u122 122),Z4041⟩,⟨(R u117 Z1034 117),(R u117 Z1892 117),(R u117 Z2783 117),(R u117 Z1034 117)⟩⟩,⟨⟨(R u1 Z382 1),(R (R u91 Z1374 91) u123 123),(R u112 Z2254 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z638 6),(R u91 Z1565 91),(R u112 Z2418 112),Z3488⟩,⟨Z849,Z1763,Z2675,Z4080⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),Z2812,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R Z1427 u90 90),Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z677 70),(R (R Z1610 u64 64) u160 160),(R u112 Z2482 112),Z3644⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1798 u67 67),Z2692,Z4111⟩,⟨(R u7 Z1124 7),(R u71 Z1997 71),(R u117 Z2845 117),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1181,(R u57 (R u42 Z2072 42) 57),Z2895⟩,⟨(R (R Z553 u44 44) u140 140),Z1490,(R u42 Z2346 42),Z3317⟩,⟨(R u71 Z730 71),(R u65 Z1675 65),Z2541,(R (R Z4016 u26 26) u90 90)⟩,⟨(R (R Z977 u52 52) u148 148),Z1850,Z2765,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z279 70),(R u121 (R u91 Z1255 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨Z609,(R Z1533 u90 90),Z2399,Z3385⟩,⟨(R u1 Z798 1),Z1725,Z2613,(R (R Z4050 u26 26) u90 90)⟩,⟨Z1041,(R u6 Z1915 6),(R u117 Z2787 117),Z1041⟩⟩,⟨⟨(R u65 Z405 65),Z1394,Z2259,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z648 6),Z1570,Z2422,Z3501⟩,⟨Z872,Z1774,Z2679,Z4088⟩,⟨(R u70 Z1093 70),Z1952,Z2823,(R u70 Z1093 70)⟩⟩,⟨⟨Z481,(R (R Z1452 u61 61) u157 157),Z2311,Z3292⟩,⟨(R u7 Z694 7),Z1623,(R u112 Z2486 112),Z3663⟩,⟨Z928,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2696,Z4128⟩,⟨(R u71 Z1139 71),(R u71 Z2003 71),Z2857,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1196,(R u121 Z2102 121),Z2906⟩,⟨Z574,(R Z1502 u26 26),(R u112 Z2358 112),Z3321⟩,⟨Z745,(R u65 Z1682 65),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4026⟩,⟨Z994,(R (R Z1876 u5 5) u53 53),Z2770,Z994⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1261 121),Z2209,Z3098⟩,⟨Z616,Z1543,(R u112 Z2409 112),Z3417⟩,⟨(R u65 Z821 65),(R (R Z1743 u66 66) u106 106),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4056 u26 26) u90 90)⟩,⟨(R Z1051 u69 69),(R u6 Z1923 6),Z2792,(R Z1051 u69 69)⟩⟩,⟨⟨Z417,(R u91 Z1408 91),Z2269,Z3211⟩,⟨(R u70 Z661 70),Z1575,(R u112 Z2466 112),Z3524⟩,⟨(R (R Z892 u66 66) u90 90),Z1780,Z2684,Z4095⟩,⟨(R u70 Z1100 70),(R u7 Z1968 7),(R u117 Z2835 117),(R u70 Z1100 70)⟩⟩,⟨⟨(R u91 Z506 91),Z1462,Z2320,(R u112 Z3298 112)⟩,⟨(R u7 Z701 7),Z1634,(R u57 Z2496 57),Z3743⟩,⟨(R u91 Z935 91),Z1826,(R u117 Z2729 117),Z4149⟩,⟨(R u71 Z1148 71),Z2023,Z2869,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1207,(R u121 Z2109 121),Z2910⟩,⟨Z578,Z1516,(R u112 Z2369 112),Z3372⟩,⟨(R u112 Z772 112),(R u42 Z1695 42),Z2579,Z4034⟩,⟨Z1002,(R u117 Z1884 117),(R Z2778 u53 53),Z1002⟩⟩,⟨⟨(R u1 Z370 1),(R (R u91 Z1370 91) u123 123),(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨Z625,(R Z1555 u27 27),(R u112 Z2413 112),Z3443⟩,⟨(R u65 Z834 65),Z1748,(R Z2644 u123 123),(R (R Z4061 u26 26) u90 90)⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),Z2797,(R u6 Z1071 6)⟩⟩,⟨⟨(R u42 Z434 42),Z1418,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z670 70),Z1584,(R u112 Z2473 112),Z3611⟩,⟨Z899,(R Z1794 u67 67),Z2688,Z4101⟩,⟨Z1110,(R u7 Z1978 7),Z2839,Z1110⟩⟩,⟨⟨(R u91 Z516 91),(R Z1477 u125 125),(R Z2327 u125 125),Z3303⟩,⟨(R u71 Z714 71),Z1639,(R u121 Z2516 121),Z3757⟩,⟨(R Z947 u67 67),Z1833,(R u117 Z2745 117),Z4156⟩,⟨(R u71 Z1155 71),(R u112 Z2045 112),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1172,Z2064,Z2891⟩,⟨Z538,Z1483,(R u42 Z2336 42),(R u112 Z3309 112)⟩,⟨(R u71 Z726 71),(R Z1661 u161 161),(R u121 Z2529 121),Z3866⟩,⟨(R (R Z973 u52 52) u148 148),Z1842,(R (R u117 Z2752 117) u125 125),(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1216,Z2170,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z601 u5 5),(R Z1529 u90 90),Z2395,Z3380⟩,⟨(R Z786 u72 72),(R u42 Z1710 42),(R Z2592 u122 122),Z4042⟩,⟨Z1035,(R u117 Z1895 117),(R u117 Z2784 117),Z1035⟩⟩,⟨⟨(R u1 Z383 1),Z1375,(R u112 Z2255 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z642 6),(R u91 Z1566 91),Z2419,Z3489⟩,⟨Z858,(R Z1768 u3 3),Z2676,Z4083⟩,⟨(R u70 Z1086 70),(R u70 Z1949 70),Z2813,(R u70 Z1086 70)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1428,Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z679 70),(R (R Z1611 u64 64) u160 160),(R u112 Z2483 112),Z3645⟩,⟨(R (R Z924 u3 3) u27 27),Z1799,Z2693,Z4112⟩,⟨(R u7 Z1127 7),(R u71 Z1999 71),(R u117 Z2846 117),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1186 u8 8),(R u57 (R u42 Z2074 42) 57),Z2896⟩,⟨Z556,Z1491,(R u42 Z2348 42),Z3318⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),Z2547,Z4018⟩,⟨Z981,Z1851,Z2766,Z981⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 (R u91 Z1257 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z610,Z1534,Z2401,Z3386⟩,⟨(R u1 Z800 1),Z1731,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4051 u26 26) u90 90)⟩,⟨(R u117 Z1043 117),(R u6 Z1918 6),(R u117 Z2788 117),(R u117 Z1043 117)⟩⟩,⟨⟨(R u65 Z408 65),Z1395,(R u112 Z2266 112),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u6 Z650 6),(R u91 Z1571 91),Z2424,Z3505⟩,⟨Z875,Z1775,Z2680,Z4089⟩,⟨(R u70 Z1095 70),Z1958,Z2824,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z1453 u61 61) u157 157),Z2313,(R u112 Z3293 112)⟩,⟨(R u7 Z695 7),Z1624,(R u112 Z2487 112),Z3689⟩,⟨(R u91 Z929 91),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2697,Z4130⟩,⟨(R u71 Z1142 71),(R u71 Z2004 71),Z2859,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1198,(R u121 Z2104 121),Z2907⟩,⟨Z575,Z1509,(R u112 Z2359 112),Z3328⟩,⟨Z751,(R u65 Z1685 65),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4028⟩,⟨Z998,Z1879,Z2771,Z998⟩⟩,⟨⟨(R u71 Z313 71),(R u91 Z1350 91),Z2211,(R (R Z3099 u122 122) u123 123)⟩,⟨Z618,Z1544,(R u112 Z2410 112),Z3425⟩,⟨(R u65 Z824 65),(R (R Z1744 u66 66) u106 106),Z2630,(R (R Z4057 u26 26) u90 90)⟩,⟨Z1057,(R u6 Z1924 6),Z2793,Z1057⟩⟩,⟨⟨Z421,(R u91 Z1409 91),(R Z2273 u106 106),Z3231⟩,⟨(R u70 Z664 70),Z1576,(R u112 Z2468 112),Z3546⟩,⟨(R (R Z896 u66 66) u90 90),Z1784,Z2685,Z4096⟩,⟨(R u70 Z1102 70),(R u7 Z1973 7),(R u117 Z2836 117),(R u70 Z1102 70)⟩⟩,⟨⟨Z507,Z1465,(R Z2323 u125 125),(R u112 Z3300 112)⟩,⟨(R u7 Z703 7),Z1636,(R u57 Z2497 57),Z3750⟩,⟨Z937,Z1827,(R u117 Z2730 117),Z4151⟩,⟨(R u71 Z1150 71),(R (R Z2033 u8 8) u48 48),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1210 u72 72),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2911⟩,⟨Z579,Z1517,(R u112 Z2371 112),Z3373⟩,⟨(R u112 Z775 112),(R u42 Z1701 42),Z2583,Z4035⟩,⟨Z1003,(R u117 Z1886 117),(R u117 Z2780 117),Z1003⟩⟩,⟨⟨(R u1 Z373 1),(R (R u91 Z1371 91) u123 123),(R Z2220 u123 123),(R Z3103 u123 123)⟩,⟨(R Z627 u69 69),(R u91 Z1561 91),(R u112 Z2414 112),Z3446⟩,⟨(R u65 Z835 65),Z1752,(R Z2645 u123 123),(R (R Z4062 u26 26) u90 90)⟩,⟨(R u6 Z1073 6),(R u70 Z1941 70),Z2805,(R u6 Z1073 6)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1419,(R (R Z2301 u61 61) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u70 Z673 70),Z1587,(R u112 Z2475 112),Z3613⟩,⟨Z902,(R Z1795 u67 67),Z2689,Z4103⟩,⟨(R u7 Z1116 7),(R u71 Z1991 71),Z2840,(R u7 Z1116 7)⟩⟩,⟨⟨(R u91 Z519 91),(R Z1478 u125 125),(R Z2328 u125 125),(R u112 Z3304 112)⟩,⟨(R u71 Z717 71),Z1640,(R u121 (R u117 Z2519 117) 121),Z3816⟩,⟨Z951,Z1835,(R (R u117 Z2747 117) u125 125),Z4157⟩,⟨(R u71 Z1156 71),(R u112 Z2048 112),Z2887,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1176,(R u57 (R u42 Z2067 42) 57),Z2892⟩,⟨(R (R Z550 u44 44) u140 140),Z1484,Z2337,(R u112 Z3310 112)⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),(R u121 (R u117 Z2531 117) 121),Z3868⟩,⟨(R (R Z975 u52 52) u148 148),Z1846,Z2753,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1234 57),Z2188,(R u121 Z2942 121)⟩,⟨(R Z602 u5 5),(R Z1530 u90 90),Z2396,Z3382⟩,⟨Z792,(R Z1716 u2 2),(R Z2593 u122 122),Z4046⟩,⟨(R u117 Z1037 117),(R Z1900 u69 69),(R u117 Z2785 117),(R u117 Z1037 117)⟩⟩,⟨⟨(R u65 Z402 65),Z1392,(R u112 Z2256 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z644 6),(R u91 Z1567 91),Z2420,Z3491⟩,⟨(R (R Z866 u2 2) u26 26),(R Z1769 u3 3),Z2677,Z4084⟩,⟨(R u70 Z1089 70),(R u70 Z1950 70),Z2814,(R u70 Z1089 70)⟩⟩,⟨⟨Z474,(R (R Z1450 u61 61) u157 157),Z2307,(R (R Z3260 u123 123) u125 125)⟩,⟨Z682,(R (R Z1612 u64 64) u160 160),(R u112 Z2484 112),Z3651⟩,⟨Z925,Z1800,Z2694,Z4125⟩,⟨(R u7 Z1129 7),(R u71 Z2000 71),(R u117 Z2847 117),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨Z141,Z1191,(R u57 Z2076 57),Z2897⟩,⟨Z569,Z1496,(R Z2353 u48 48),Z3319⟩,⟨Z735,(R u65 Z1679 65),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4019⟩,⟨Z986,Z1852,Z2767,Z986⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 (R u91 Z1258 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3095⟩,⟨Z612,Z1537,(R Z2404 u48 48),Z3388⟩,⟨(R u1 Z806 1),(R (R Z1741 u66 66) u106 106),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4053 u26 26) u90 90)⟩,⟨(R u117 Z1045 117),(R u6 Z1920 6),Z2790,(R u117 Z1045 117)⟩⟩,⟨⟨(R u65 Z409 65),(R u91 Z1406 91),(R u112 Z2267 112),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z651 6),(R u91 Z1572 91),Z2425,Z3517⟩,⟨Z878,Z1777,Z2681,Z4090⟩,⟨(R u70 Z1097 70),(R u7 Z1965 7),(R u117 Z2833 117),(R u70 Z1097 70)⟩⟩,⟨⟨(R u91 Z503 91),(R (R Z1454 u61 61) u157 157),Z2315,Z3294⟩,⟨(R u7 Z697 7),Z1626,Z2488,Z3690⟩,⟨Z931,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2698,Z4131⟩,⟨(R u71 Z1144 71),Z2005,Z2862,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z187,Z1202,(R u121 Z2106 121),Z2908⟩,⟨Z576,Z1510,Z2363,Z3351⟩,⟨(R (R Z761 u8 8) u48 48),Z1687,Z2568,Z4031⟩,⟨Z999,Z1880,(R Z2776 u53 53),Z999⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u91 Z1354 91),Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨Z619,Z1549,(R u112 Z2411 112),Z3427⟩,⟨(R u65 Z830 65),(R (R Z1745 u66 66) u106 106),(R Z2641 u123 123),(R (R Z4059 u26 26) u90 90)⟩,⟨(R u6 Z1067 6),(R u6 Z1925 6),Z2794,(R u6 Z1067 6)⟩⟩,⟨⟨(R u42 Z425 42),(R u91 Z1410 91),Z2276,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z667 70),(R u91 Z1578 91),(R u112 Z2471 112),Z3602⟩,⟨(R (R Z897 u66 66) u90 90),Z1786,Z2686,Z4098⟩,⟨(R u70 Z1103 70),(R u7 Z1976 7),Z2837,(R u70 Z1103 70)⟩⟩,⟨⟨(R u91 Z510 91),Z1468,(R Z2325 u125 125),Z3301⟩,⟨(R u7 Z704 7),Z1637,(R u57 Z2502 57),Z3752⟩,⟨(R u91 Z939 91),Z1828,(R u117 Z2736 117),Z4152⟩,⟨(R u71 Z1152 71),(R (R Z2035 u8 8) u48 48),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1212 u72 72),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z580,Z1522,(R Z2380 u106 106),Z3375⟩,⟨(R u112 Z778 112),(R u42 Z1704 42),(R Z2588 u122 122),Z4036⟩,⟨(R (R Z1027 u5 5) u53 53),Z1889,(R u117 Z2781 117),(R (R Z1027 u5 5) u53 53)⟩⟩,⟨⟨(R u1 Z376 1),(R (R u91 Z1372 91) u123 123),(R Z2221 u123 123),(R Z3104 u122 122)⟩,⟨(R Z628 u69 69),Z1562,(R u112 Z2415 112),Z3470⟩,⟨Z840,Z1754,(R Z2646 u123 123),Z4077⟩,⟨(R u6 Z1074 6),(R u70 Z1944 70),Z2806,(R u6 Z1074 6)⟩⟩,⟨⟨Z448,Z1420,(R (R Z2302 u61 61) u173 173),Z3246⟩,⟨(R u70 Z674 70),Z1592,(R u112 Z2476 112),Z3641⟩,⟨Z905,(R Z1796 u67 67),Z2690,Z4106⟩,⟨(R u7 Z1118 7),(R u71 Z1993 71),(R u117 Z2843 117),(R u7 Z1118 7)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1479 u125 125),Z2329,(R u112 Z3306 112)⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),(R u121 Z2523 121),Z3817⟩,⟨Z952,Z1836,(R (R u117 Z2748 117) u125 125),Z4163⟩,⟨Z1163,(R u112 Z2051 112),Z2888,Z1163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312438 ok2312438)
