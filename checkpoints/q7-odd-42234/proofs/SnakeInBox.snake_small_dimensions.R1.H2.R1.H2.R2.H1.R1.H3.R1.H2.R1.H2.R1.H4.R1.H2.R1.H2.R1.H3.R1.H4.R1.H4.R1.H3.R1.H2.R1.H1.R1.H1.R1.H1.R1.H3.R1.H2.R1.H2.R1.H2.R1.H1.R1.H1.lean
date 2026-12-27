import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (lf 1044931881714614408) (lf 13356277955) (lf 15504007363)) (node (node (lf 954862087519248530) (lf 3539287) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819226795) (lf 7315529805) (lf 61030211084387)) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 3422871587) (lf 119861129461846) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 68725718556749) (lf 2081016))) (node (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 125908377182403) (lf 128108474425509)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 1695823) (lf 131407411962059)) (node (node (lf 6241624093) (lf 1474612) (lf 6241624093) (lf 6241624093)) (lf 8120639541) (lf 122610110881991) (lf 7315529777)) (node (node (lf 29140078338083) (lf 138553766936676) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022027194524) (lf 6376087639) (lf 3383707))) (node (node (node (lf 3422773267) (lf 3408193) (lf 3422773267) (lf 3422773267)) (lf 3288703013) (lf 127008023044291) (lf 61029808365639)) (node (node (lf 10330428900450345582600) (lf 3441009) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 6863008549520194945170) (lf 16040714439) (lf 59930565189677)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 32439015923739) (lf 1794139) (lf 25233924152)) (node (lf 1368103) (lf 69823216672799) (lf 140202699579599) (lf 3326223))) (node (node (node (lf 46732801187861) (lf 3244363) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 5839151123) (lf 1067481769849749676)) (node (node (lf 14966841503) (lf 1753174) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 120960977551514) (lf 16980484285)) (node (lf 127005875364007) (lf 4094042145) (lf 1859683) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15235342531) (lf 8634112179769926238370)) (node (node (lf 47830433718291) (lf 3490139) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 100344827939109294114947140) (lf 58830516477995)) (node (node (lf 981886983952629915) (lf 1245208) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530086) (lf 120960574849172) (lf 140203773485231)) (node (node (lf 87650737709102135901454371) (lf 136353804124246) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 125358554259650) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 3408231) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 5302214727) (lf 1071986469458690250)) (node (node (lf 12684861595) (lf 125356405981236) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 122060287959238) (lf 1657385143260282928)) (node (node (lf 1315079681447600162) (lf 138553901154406) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 4228341791) (lf 6376054863) (lf 3326217))) (node (node (node (lf 10403094675) (lf 3391811) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 126458200121538) (lf 13208364209916567371846)) (node (node (lf 119309428007063) (lf 3391859) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 5436465229) (lf 8389501005)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 12765570287955625001034) (lf 16712016057)) (node (lf 56628540203047) (lf 140200551866551) (lf 1144036915530088606) (lf 3227925))) (node (node (node (lf 99516071190675) (lf 3342675) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 1744981) (lf 7449960551)) (node (node (lf 2214830105) (lf 1917034) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 6241869901) (lf 210015244632158)) (node (lf 15637733541) (lf 1441185969377509408) (lf 6778806307) (lf 3277083)))) (node (node (node (node (lf 2162697) (lf 3440941) (lf 2162697) (lf 2162697)) (lf 58827831877675) (lf 46734412128323) (lf 59930162520101)) (node (node (lf 47830836371475) (lf 3408225) (lf 47830836371475) (lf 47830836371475)) (lf 401455) (lf 15906480331) (lf 13355929156955920744490)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 855784546461073558) (lf 52232641470487) (lf 1144045712696983726)) (node (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 47834057990211) (lf 1062977070778040516)) (node (node (lf 963857191877664914) (lf 3391851) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550840499) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 14832378013) (lf 138550545711156) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 136903762043093) (lf 811059)) (node (node (lf 99517413499043) (lf 139653681234026) (lf 99517413499043) (lf 99517413499043)) (lf 8523341879) (lf 69825364451415) (lf 3260685))) (node (node (node (lf 12013756563) (lf 3227973) (lf 12013756563) (lf 12013756563)) (lf 12684992683) (lf 58829979639883) (lf 131407277777123)) (node (node (lf 119307817394313) (lf 3539315) (lf 119307817394313) (lf 119307817394313)) (lf 11363464594523139899412) (lf 1712334) (lf 130307900350669)) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 12765570287405265141786) (lf 2072701)) (node (lf 12282290339) (lf 140200551833759) (lf 6376103969) (lf 3211543))) (node (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 1053962173398221003) (lf 8121032807)) (node (node (lf 10404369013426501156891) (lf 3506557) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680295) (lf 51132995510293) (lf 8523735143)) (node (node (lf 10805821592) (lf 117661971955796) (lf 10805821592) (lf 10805821592)) (lf 4094124061) (lf 68725718605909) (lf 17114718431)) (node (lf 15637815461) (lf 5033730115) (lf 7181459523) (lf 3522851)))) (node (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 1459212463857246274) (lf 13134550210374361710628)) (node (node (lf 10256777031044749778962) (lf 3539297) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 14832738501) (lf 131407546245291)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 1540282755446358038) (lf 7449976913)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (lf 851282596235411612) (lf 1135028616763703452) (lf 3449251))) (node (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 1468220762757849154) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 13893198023) (lf 7315742797)) (node (node (lf 8117414157133615939732) (lf 116560447045686) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 136354006221012) (lf 1851570)) (node (lf 15369347237) (lf 34638576148511) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 46731190509587) (lf 3227975) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 12175328519692063703115) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3424633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995733) (lf 5704933443) (lf 139104127590605)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 122610245001371) (lf 1711436585126035516)) (node (lf 15503646887) (lf 1144019321196232862) (lf 193520355475488) (lf 3375385))) (node (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 5167996997) (lf 16712016103)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947558) (lf 1531274456545656852) (lf 61030076833871)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 8389369941) (lf 140203706269886)) (node (lf 15637815433) (lf 5570617411) (lf 15772459235) (lf 3309861))))) (node (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (lf 1044936279761125512) (lf 13624713411) (lf 15504007331)) (node (node (lf 954862087519273109) (lf 3359067) (lf 954862087519273109) (lf 954862087519273109)) (lf 16040452267) (lf 6241755205) (lf 59930565173291)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841239) (lf 120960776315076) (lf 131407411994831)) (node (node (lf 6644097059) (lf 125358687682646) (lf 6644097059) (lf 6644097059)) (lf 8389107757) (lf 68725718556701) (lf 2064632))) (node (node (node (lf 647199) (lf 3522869) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 5436465227) (lf 131407411962027)) (node (node (lf 85837127663781805736280084) (lf 116560312827956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 122610110881943) (lf 7047094321)) (node (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 6376087631) (lf 3178761))) (node (node (node (lf 5570256915) (lf 3440961) (lf 5570256915) (lf 5570256915)) (lf 7315267629) (lf 127008023109831) (lf 61029808365607)) (node (node (lf 84122774184073) (lf 3457393) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 16040845519) (lf 8389501029)) (node (node (lf 6375612447) (lf 128655075131446) (lf 6375612447) (lf 6375612447)) (lf 94902964506261946789871642) (lf 51133398278219) (lf 206716307046456)) (node (lf 30239724199971) (lf 96114251522628260181950494) (lf 140202699579551) (lf 3522835))) (node (node (node (lf 10182836931263069331474) (lf 3260747) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1433647) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 6107586627) (lf 1135037413930401964)) (node (node (lf 8191210140627843104918) (lf 1785946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 122060489179290) (lf 16980353213)) (node (lf 1035927981531652258) (lf 1441185969646010416) (lf 6913040483) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3260715) (lf 1597603) (lf 1597603)) (lf 32438747504683) (lf 15235375299) (lf 1876069)) (node (node (lf 30238650343447) (lf 3342685) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 981886983818403986) (lf 116558433779736) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552530070) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 121510733455517) (lf 3219847))) (node (node (node (lf 1695903) (lf 3473719) (lf 1695903) (lf 1695903)) (lf 129204361715875) (lf 1026937276964839618) (lf 130307766132901)) (node (node (lf 118209782145171) (lf 3424615) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 6375989323) (lf 1071986469458690218)) (node (node (lf 14832345243) (lf 126455917625396) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 122060287959190) (lf 1657385142991847472)) (node (node (lf 1315106069726666786) (lf 139653412798566) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 8523341883) (lf 8523604055) (lf 3178765))) (node (node (node (lf 12013707411) (lf 3490115) (lf 12013707411) (lf 12013707411)) (lf 90673421238059478307651620) (lf 126458200178887) (lf 13208364209916567371814)) (node (node (lf 119307817394325) (lf 3424627) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782372) (lf 663631) (lf 8389500973)) (node (node (lf 4228112407) (lf 1523770) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 12765570287955625000986) (lf 16711884985)) (node (lf 1324087980348203042) (lf 140200551866543) (lf 1144036915530023070) (lf 3277077))) (node (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 129207314768067) (lf 1908841)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 51132995625029) (lf 8523735147)) (node (node (lf 270365) (lf 2031736) (lf 270365) (lf 270365)) (lf 1548349) (lf 8389369947) (lf 210015244632126)) (node (lf 15637815463) (lf 1441184869865881632) (lf 7181492323) (lf 3391773)))) (node (node (node (node (lf 1245321) (lf 3440943) (lf 1245321) (lf 1245321)) (lf 32438747488291) (lf 55530505150531) (lf 55531981545509)) (node (node (lf 47832446984211) (lf 3440993) (lf 47832446984211) (lf 47832446984211)) (lf 401453) (lf 14027432133) (lf 13355938164155175485482)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 47834326425623) (lf 1076488969238724782)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 56630151012419) (lf 1062977070778040484)) (node (node (lf 963870386017198226) (lf 3441003) (lf 963870386017198226) (lf 963870386017198226)) (lf 12148170915) (lf 14027448523) (lf 1941613)) (node (node (lf 12684861589) (lf 139650057355316) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 119311441764505) (lf 679987)) (node (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 69825364451359) (lf 3293453))) (node (node (node (lf 801725406134829203) (lf 3342661) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906218155) (lf 58829979607107) (lf 128108608643239)) (node (node (lf 119309428007049) (lf 3252619) (lf 119309428007049) (lf 119309428007049)) (lf 11363464596172608667668) (lf 1712332) (lf 130307900350637)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 122610379350219) (lf 208915598770268)) (node (lf 15503515811) (lf 860289795624386718) (lf 6376005665) (lf 3227927))) (node (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 1053962173398212802) (lf 8121032805)) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 1531274456545771588) (lf 7449927759)) (node (node (lf 10805805208) (lf 119860995244116) (lf 10805805208) (lf 10805805208)) (lf 8389107771) (lf 51133398294557) (lf 17114718399)) (node (lf 15637880997) (lf 5570601027) (lf 7181459491) (lf 3178789)))) (node (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 1459221259950268482) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3309923) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 15906480325) (lf 130307900334283)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 3825655833) (lf 1540278906820018198) (lf 7449976881)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913260) (lf 1135028616763637916) (lf 3482023))) (node (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (lf 3288703019) (lf 1468229558850871362) (lf 1892455)) (node (node (lf 18143619768341) (lf 3342703) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 14966972619) (lf 7315742765)) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (lf 1116994424628740248) (lf 119311374647448) (lf 2039929)) (node (lf 15369412773) (lf 69823216705591) (lf 122610245099679) (lf 3244303))) (node (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 120410416455883) (lf 131407143526599)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 5704933395) (lf 139104127590573)) (node (node (lf 14966579355) (lf 138550948364346) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 122060556427466) (lf 1711436585126035516)) (node (lf 100617059360931) (lf 1144019320927797406) (lf 1585318752055590944) (lf 3408153))) (node (node (node (lf 810733705035423890) (lf 3424599) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819243183) (lf 7315497035) (lf 16712016101)) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947542) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 3422855203) (lf 136353669906516) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 6241820701) (lf 17114833145)) (node (lf 15637880969) (lf 6644359235) (lf 15369789635) (lf 3326245))))) (node (node (node (node (node (lf 141841429446674) (lf 3162411) (lf 141841429446674) (lf 141841429446674)) (lf 1044936280432230536) (lf 15235326147) (lf 15772442819)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 7315497029) (lf 61030076801099)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 100617327796375) (lf 120960776315028) (lf 131407411994799)) (node (node (lf 3422904355) (lf 126458199326806) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3162371))) (node (node (node (lf 647215) (lf 3359031) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 116561924366530) (lf 130307497681061)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 5436465223) (lf 131407411765419)) (node (node (lf 10805813403) (lf 117659824472116) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 119311441649815) (lf 1657385143260479568)) (node (node (lf 55528894275619) (lf 128658296356966) (lf 55528894275619) (lf 55528894275619)) (lf 4228341815) (lf 8523604059) (lf 3211529))) (node (node (node (lf 82814444134824463330082835) (lf 3522881) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094009381) (lf 117661570228418) (lf 56631493189671)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 8781650092566125297862) (lf 7315693645)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 51133398278171) (lf 206716307046456)) (node (lf 56628003266595) (lf 105015911309487) (lf 1144036915530088654) (lf 3178773))) (node (node (node (lf 10182981046451145187346) (lf 3342667) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3288719403) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163571348) (lf 6107586579) (lf 1135037413527748780)) (node (node (lf 1318945) (lf 1867876) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 1810525) (lf 139104060407996)) (node (lf 12416508069) (lf 1441185969646010400) (lf 7181475939) (lf 3195163)))) (node (node (node (node (lf 13020446866) (lf 3309867) (lf 13020446866) (lf 13020446866)) (lf 58827026571307) (lf 1017924579749298371) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 981886983952621714) (lf 117657945423896) (lf 981886983952621714) (lf 981886983952621714)) (lf 828762948696850582) (lf 1761367) (lf 140203773452463)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 139103053766861) (lf 3227907))) (node (node (node (lf 1695919) (lf 3506487) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 125358554316997) (lf 128108474179749)) (node (node (lf 118209782210711) (lf 3457383) (lf 118209782210711) (lf 118209782210711)) (lf 92484965266054652776169490) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 10805813397) (lf 128654940913716) (lf 10805813397) (lf 10805813397)) (lf 12416639129) (lf 118761685827734) (lf 1657384043480219696)) (node (node (lf 12148056227) (lf 136355146301546) (lf 12148056227) (lf 12148056227)) (lf 4228309039) (lf 6376054815) (lf 3195149))) (node (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (lf 11879686315) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 119307280490633) (lf 3473779) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608782356) (lf 663629) (lf 110016824868412175078228012)) (node (node (lf 6375858207) (lf 116560715481146) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 12765570287955624935450) (lf 136904835801273)) (node (lf 1324114368627269666) (lf 140200551866527) (lf 1144036915261587614) (lf 3326229))) (node (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 981897982156300482) (lf 7047274597)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 51132995624981) (lf 7449960527)) (node (node (lf 270361) (lf 2064508) (lf 270361) (lf 270361)) (lf 4094124085) (lf 6241869853) (lf 210015244501054)) (node (lf 15637880999) (lf 1597507) (lf 6913024067) (lf 3490077)))) (node (node (node (node (lf 630829) (lf 3457327) (lf 630829) (lf 630829)) (lf 58827831894059) (lf 55531042021443) (lf 13134568226422340206660)) (node (node (lf 47832447049751) (lf 3490145) (lf 47832447049751) (lf 47832447049751)) (lf 11879702701) (lf 14832771277) (lf 131407546245347)) (node (node (lf 4093878299) (lf 128653061865496) (lf 4093878299) (lf 4093878299)) (lf 3825655861) (lf 52232641372183) (lf 1144045712696787118)) (node (node (lf 12013854883) (lf 136354072559706) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 1135028616763703500) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (lf 1053944578930204834) (lf 56630687883331) (lf 1044961022799544484)) (node (node (lf 963870386419859607) (lf 3457387) (lf 963870386419859607) (lf 963870386419859607)) (lf 12148170899) (lf 14027448519) (lf 7315742821)) (node (node (lf 14832345237) (lf 102266795671606) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 136903762043033) (lf 203416228479026)) (node (node (lf 125906229436579) (lf 139654620758136) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 69825364418591) (lf 3326221))) (node (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740197) (lf 5839167571) (lf 139104127639757)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 122610379350171) (lf 208915598770236)) (node (lf 12282355879) (lf 1144019321196298414) (lf 6241787937) (lf 3277079))) (node (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (lf 91277957943850287122169894) (lf 1679437) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 1531274456545771540) (lf 7449927727)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 68725718605853) (lf 17114587327)) (node (lf 15637717129) (lf 6644342851) (lf 106993846205060452603936802) (lf 3195173)))) (node (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (lf 10994736881380318609451) (lf 117111747289283) (lf 130307766132963)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 15906611405) (lf 130307900334251)) (node (node (lf 4093878293) (lf 100067638165556) (lf 4093878293) (lf 4093878293)) (lf 8120639543) (lf 1540282755446259734) (lf 7449944113)) (node (node (lf 8338730055520019054755) (lf 128658162139236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913244) (lf 1135028616360984732) (lf 3514795))) (node (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (lf 3020251173) (lf 118211393151171) (lf 57731273482279)) (node (node (lf 10330428900450345598996) (lf 3375473) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824099) (lf 16040714443) (lf 68726792478821)) (node (node (lf 2214846491) (lf 119858981978166) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 136354006220952) (lf 25233924200)) (node (lf 125906229502117) (lf 69823216705583) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 129206509478091) (lf 127008828350631)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 6107619411) (lf 1135037413930598604)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 122060556427418) (lf 1711436585126035516)) (node (lf 127005338427555) (lf 4228358193) (lf 193520355377184) (lf 3424537))) (node (node (node (lf 954848893111279762) (lf 3473751) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040468655) (lf 5436448837) (lf 136355080093924)) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (lf 11437233557518980268054) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 6644080675) (lf 138552693194836) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 8389369933) (lf 17047716088)) (node (lf 828759099600830600) (lf 6644392003) (lf 15369789603) (lf 3162407))))) (node (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (lf 1044936280432214152) (lf 13624729795) (lf 15772442787)) (node (node (lf 30238247673875) (lf 3440987) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 7315628109) (lf 61030076801067)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 6644129827) (lf 128657222615126) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 121510733455565) (lf 3187075))) (node (node (node (lf 148439304618014) (lf 3408183) (lf 148439304618014) (lf 148439304618014)) (lf 129205167038635) (lf 125358017388738) (lf 125909316706469)) (node (node (lf 100615985488019) (lf 3359079) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 6376005711) (lf 129207851638955)) (node (node (lf 10537361557) (lf 119858847760436) (lf 10537361557) (lf 10537361557)) (lf 12416639157) (lf 122609976533143) (lf 1657385143260479536)) (node (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 6376087583) (lf 3227913))) (node (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 126457663250626) (lf 61029808136231)) (node (node (lf 119307280507017) (lf 3359091) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 1712209) (lf 7315693613)) (node (node (lf 4228112411) (lf 138550679928886) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 52232909905947) (lf 16712016089)) (node (lf 56628540137507) (lf 105015911309471) (lf 1004422578034032798) (lf 3195157))) (node (node (node (lf 10182981059645553156114) (lf 3457357) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3288719399) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 102157552558725185994768402) (lf 1957999)) (node (node (lf 270367) (lf 1884262) (lf 270367) (lf 270367)) (lf 846779546229620890) (lf 6241869909) (lf 2089087)) (node (lf 11208532105) (lf 1441185969645944864) (lf 6778806339) (lf 3244315)))) (node (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (lf 58826892337187) (lf 1613893) (lf 59930162520133)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 3288719405) (lf 14832738507) (lf 13355938164705535279146)) (node (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 52232641470535) (lf 1144045712696983758)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 13825851550) (lf 3522871) (lf 13825851550) (lf 13825851550)) (lf 129205167022243) (lf 1630279) (lf 130307497435301)) (node (node (lf 819742003801809042) (lf 3359083) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282405043) (lf 7449731143) (lf 1062978719843958954)) (node (node (lf 12684894365) (lf 136351522422836) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 122060220711062) (lf 811091)) (node (node (lf 15369281699) (lf 138554169589866) (lf 15369281699) (lf 15369281699)) (lf 4228309023) (lf 52232909938767) (lf 3244301))) (node (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (lf 11611234469) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 14027440332) (lf 139104127639781)) (node (node (lf 10805829787) (lf 117660227125306) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 12765561280206010400794) (lf 136904768684216)) (node (lf 11745419427) (lf 140200551833775) (lf 6376104017) (lf 3162391))) (node (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772796967) (lf 46734814781461) (lf 7449960495)) (node (node (lf 10805821596) (lf 2080894) (lf 10805821596) (lf 10805821596)) (lf 4094124077) (lf 51133398294605) (lf 1720444884026638398)) (node (lf 15637733513) (lf 4765294659) (lf 6913024035) (lf 3391779)))) (node (node (node (node (lf 147339658756124) (lf 3227955) (lf 147339658756124) (lf 147339658756124)) (lf 58827831861283) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 10256632915856673923090) (lf 3514795) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879694508) (lf 15906513101) (lf 131407546245323)) (node (node (lf 6241361947) (lf 136349643374616) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 1540282755446358086) (lf 1144045712428351662)) (node (node (lf 15235080355) (lf 138553095848026) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 995415378645057692) (lf 3416479))) (node (node (node (lf 3422724115) (lf 3522875) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 56630687948871) (lf 1062975421309026468)) (node (node (lf 963870386419851410) (lf 3309933) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550856883) (lf 14966989007) (lf 8389501035)) (node (node (lf 14832607389) (lf 1490998) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 136903762026649) (lf 1859763)) (node (node (lf 12148121765) (lf 139654889193596) (lf 12148121765) (lf 12148121765)) (lf 34638576148527) (lf 122610245099727) (lf 3162383))) (node (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740181) (lf 6107603027) (lf 139104127639725)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 121510733373595) (lf 208915598639164)) (node (lf 15503581351) (lf 1144019321196298398) (lf 193520355475536) (lf 3326231))) (node (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 5436448843) (lf 15638257893)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 93694038668630720082395158) (lf 1531270608053633044) (lf 69826438324327)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 6241820749) (lf 140203773386943)) (node (lf 15637881009) (lf 5033746499) (lf 15504023779) (lf 3227941)))) (node (node (node (node (lf 13691617436) (lf 3473717) (lf 13691617436) (lf 13691617436)) (lf 102816082665643) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 6241361941) (lf 102266661453876) (lf 6241361941) (lf 6241361941)) (lf 3825639449) (lf 12617996332616565440534) (lf 7449747505)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 1826911) (lf 3547567))) (node (node (node (lf 5570224147) (lf 3375425) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 127007486173379) (lf 57731273252903)) (node (node (lf 10330428900450345598984) (lf 3408241) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824083) (lf 14966972615) (lf 59930565189709)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 33539064422427) (lf 136354006204568) (lf 206716307046456)) (node (lf 1026919682631049378) (lf 69823216705567) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 46732801155093) (lf 3195211) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 5839151171) (lf 1135037413930598572)) (node (node (lf 14966579351) (lf 1736788) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 999920078253801626) (lf 16980484317)) (node (lf 127005875298467) (lf 4094107681) (lf 193520221159456) (lf 3490073))) (node (node (node (lf 954862087250813074) (lf 3490135) (lf 954862087250813074) (lf 954862087250813074)) (lf 11745452199) (lf 6241787981) (lf 1925227)) (node (node (lf 120407194820755) (lf 3506559) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 119311307415701) (lf 110621361574202983892762670)) (node (node (lf 2886000675) (lf 139652204838996) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 8389369885) (lf 2081020)) (node (lf 1044936280432230564) (lf 97322144410151951708749891) (lf 15772475619) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8447a8afa976705b42ec4bb180be0b3a5d7c3b115f60be45d6c8fb1053236c4144bab91f62ea646d88aa974f23fc3ce84f2974b17fc3544ba386da0d1a5d0c87f112e20b25cfc0070012182255ac87911d6232246cc32502da1d042ec8ab511b1283e5078b8c973b2bcc46a4b9b811e14625cacb9505992e6626a84f2972f0cbc5934b9595e620625c9c6eb0ed12e462c4855a971f0cbc186461b8d6a186a44fc6730bca1cf446b8797113e1ad430b4b8d89aa13d258bcb170c2d2e2e3398745144a185a5c4c1df0cd12e1e1928740970b11bc2b14b8387562e060b683e48e870c943a14b7f8c121ce2422c90107ca1e7e3cf884496fb1bdc3244b7b8dd62de62d587688eb713542bc84f515aa1d6a5bbc2a305f52dd63a3820693b7276c4504b7386560abc1714b718cde1cf25b7c6f70c952db626f878696d705b405e4b69811e2d9e1d282fa96cb1af42bc875296c71acc2b2876496c31af43aa4b5f89b2136c4ff46bf8bca1afc20b8614904b209447b87d896bb0a8c39a4b5b8bca1ad4339861496b300143ff878991ca1e225abc16d07d52d5602e816901791eb63d6802696a709145a8c24107c52d3e217851a93f7005c4fd87fc969b091412083ea96970a6c17d4b498d261a3423d8454968f059c1d783e8968b0cd41034a9780be2a5a5a1c36d07c92d06042852e967f0c8414e836d05952cf60ec83108f571eac00b4b3b93ba236259cc79711d22cc259bc4d5166b017c27a4a0386461d02438c8710c291e1e3c38a029667237c3ce84f496630e043ab4b2f80be0b32596c211042e152c2a480e701d62cae229844f13fd2176471885c873b100c246842a87370e7400c839a9653013c0574b2783b2081224bc497092618c2592c49908492c8e24c842a9643260c3368984963f2634298897e963b158c2ad852f009a163c0824a0b8b1e282a58dc5330a592c661908740962f289439e4b1595521cf2589c6b30c612c462d085d8961f07641864b0d87762b0a585ca7511ad2c261d8876a960f17fc3304b0594da239a581c5350e9d2c06318875f0a052bfe359872895fb16ac57dc3b10ed92be65618af794ba145a57ac8db10f5283e507851695e723dc43b4af194aa227241dc7bd117220ea3e0c5f90e711e5601387950f812bbe1f4871f0bb92bb61bb834695d713742d0854a95d31cdc355486d90da23ac4484ae78802111a572c65d0e712b8e195874e95c3040c1b44adf94da227256ec28507b12b6e3ab8ad993b6207256bc5e10e712b564ed886e95a71bc4568c5e30c912b3e3a88acd8ece1dfa565c5e30de22b26336864a958f07643314ac5856e0f241b14ac38b561db2560c1d911452afe2ec8abd8ed22aee536888e9573206c3ed4ab7850a00ba55ac79911252ace2b585d89563210440dc8eb10352abe475889e8fbf225c3ef4a7193aa1bc45384aad904a2aae47b883e95531e6446c47e391c61f8a553c8d911b6210a552c2b106c51f9647287e495471b0c3368a52954311ac2b04a9f94de1db254ec7a111ea1db254dc38f06c52a66211801e952f135427b4a95855e0cac1854a9386e61d5a548c5b708d2158a547c41d0a052a3636d801e951723ac4744a898ad61e5c4748756950f29b440c4a858a621d3a541c9f910312a062cf852a94ff16ec2974a7d94f60b2a411c79f104529ee40d879714f3235c3a048a3855e0c9c186479d8f3a21ca438c4f7114623144384a77912e208253ac8eb10d929ce19a874e94e31dac537c8d514db23dc47a4a6b8c9229a652a88d494cf236446d88c094cb1cdc1714a638b7214ba530c56b0ead2006469880090631e844184a5f886e145c258864894bb21ec46d88fa90b3234c42c45af89ba16bc52dc4370a2d288e511881a94b30abc195830c90171fa445c880a94af0a741bb82ca94ab23dc4534a538bc6185a528c1370b36123c24e86ae949f14c42954a4d853623d447d87a10f32206441f8829059a0f9405d82fa9497099410c4a4987e211e422a841b10ba238c4264a478c6a18cc24d8424948b13045194a438e1a2906260802e947f08bc3584a3d8bca1ad43464a3b83a628e633c8664946f179435e868a946b239c457c8f7115d28ce144802e94631244129801e945f08a41b44a2d89221582515c3550ab928a610f8364944f17f439c4a25913e288e47588d69443025404989e2943f20ac456c8c511592876165819f0c6d286e1e685c30ef128661b18a1782c2157250ac1030ab91e6e3cd88a29427023c17d4a0f941e21da508c5ff0e71283e3d0886a941b19ec31849fd800a069c4fe4a0b8b1a007a504c39313e5281e35586b104be1ee6248801e8f5b1ee43c5c0170f161eb2502c6e90c95280e3c280049403181423586ae93ff00144fec0170f0a27ee47187aa93f323dc41249f78ce6185a4fac42f0a2d27ce36b86d5003d27c623489ef8b7a156a4f6c73713a527ae1dd876a93d31b0c4f3c3810ea92796232840c93c7071c0e489e1800a009c3c488e50f71277e3dc802693bb1d4c4edc79911d9276620284030d51275e052852c93ab19c439f49d383b219924e8c6730e7d273e2108506939b06b417349cb80ee141a4e4c31d0e81271e338873c938b19c449549c3937a06ec4df49c18ce225da4dfc31305c626f618e8321123926ee4dd899f0cda269a4ddc6730ce2266a4dcc127003d) (q (ReplayFast.packedGroup 6 0x172c014815f0e2e195429648f780521732475c6070b930acc39c45c58b9200ac2e248e58c0a1ce2471c15f0161236e300866091a70acc468c73903220b8a467c6b70d862672466c5f9084211ac28486a910c6158436889b89197243c047893c9193002c0cc846d0d61231e462859b0a05231628381350a05220e2c38882917302ac185489b88061074442489797a61d4c3618928911b2b643aa488980360412442c6a910c61b92441c5530b16218c00f487f88d6118c2a984270a0521a615c82bb0019219e235840c90c71aa412986b090bf19b4569483d84ee32b200bc83d002d001641e8004901f20f440747fb907a1fea3ebc83d0fad1ea641e87a88f9b20f43e64027911a009a3c8c88d0f211ec645c87b08f2722e43c9478f91721e3a425c8b910c50ab646982ac8f1b234c3c647f791a61fda3e9c8d30fa51f2646987c88f4f234c3d3484991ca217a403c8e5100d1fd647287f48f8f23943e3480591c620123fec8e30ff91f3e47187ce8fdf236c3f7484791d623221ffc8eb07fd06264758188824723ac091483791d62212419c8eb10651fb647b87ec902f23dc44147bd908e1ef2022c8470089205642388368fc3211c3f047c3912e1f0a3dac8970f69204e44b88889023225c43f4489918a122213ac8c504e91cd646887348fe3233c39a47ef91961cd23f6c8c70e691fae46687348beb226c2fa44e790d2139a244c86709110ffe42483fe8f87212c1ff42ad902e0ab213ac81504e91efe40982748497204412541898fde06223dec7f10311048e3f581228f6b1fb409140458f860112013c7bf004d1ec63de8026802f1ed400b47af8f5e005a3c9c7b1002d00163c980048f231e44002478f8f1e00123c6c78d0009293618b8a4c996b01445dc4c3b8bc630ea647c5f9191d2d5618f8b54988f0ae46234a9b85622a6a51dc603147531a61278c68949708ec5254c25891a3092659c67b0e9d2d3e17f82fb03821ccc5a78666996306b40db8232995f178c2f685ef0f0b00140d5878511c61fca656c24d052d32ae15b8c4a995305b418f83e4994f04dc2ce8ca5803a0e82651c4690ab5328623486ae993f110c3344c9d88d21aa264dc2f9175a1daa64cc4690bfe1c0c3544c9788d2131264ac4010cc922d646288b499271a7c2b0481d91b62072648c2bf06c522c647588b0991f1b44354848d0c6123a63a088e911ad32360ad83629917089c1b047b78f6e009a644c253046515fe2bf83870ead321e139827105f11ece00b888d0f6532162d884dd0a2d320e397861499032c544604c7f8d6e1d5263ec56b12e531ee14d808f062e0bf45d0851c989b31343924c798bc625d241dc83b004d1e263c4800498ef15942ad4c758ad62f72574cae906c12146469885098e709a413382f898e308b41b04c6f8e662e6a427c8e5109d31b635a897898d70124093808098d306340df4c67832a064c1b04c6584660d8247ac8f50e4d318e2b5875298c307040ff4c5f94ba2e6a474c8eb11d21d5262ec24f06c1316e0e385ef0c95316637b876898af08bc1b04c55881e18625fdc2bf17f52f262dc8778914f2f244534c5388ce1032628c4dd12e5313e3938c4d8eaa281e54588be8dbf0da41b08129140d1b7636e801d0dbd21564718854989707641844c4985460eec1a34c4783be0c42555c01b00321b821ebc15d02c2293a1eac3d700520f5243bc31b02da2e6c1f28aab10ed311651182ca9887164c2c8801e988316a42ee84a50a2d30fe00d801d073130f60b083d8987719bc39f8a690c9930e617382e3026601f261bc37312ad30d61518c33874a0be2618c2990e7123264648734985f0a7414d8934985b14c42824c2b82ba14ba614c009184f002c5fb4b5d8bc617944d24ab596ba2ad45cd47b791c61eda612c40308dd308e39a8ab50a2d308601380970f7a22e43ea4c1f87461de260ec29d0595306e14d8a1293bb1af43a948a18c2a27744504c099812192260cc66d0c29305e15b831090df236c4374c1586be1ce2609c4f313ba21ba3cbc7250f2e22fa608c2b70e71303e46d88a08fbb236c3ee4c0d8d4e158a603c29b16620c546034c0b8e6613d2604cbcd0ea5301e476882905f520be423882e860b0c1439c4b41885e2d025c2c009009a2e12602c6a706d1300e0288104980317dc5fe4bff80121104057852e97fb0abc39c4bfb809a0d8a5fcc16d0bbd21f628b8649115a21f25fbc2c10e712fd63368ad317561db25f9c6790e9d2fc633a866290f7236c43d851694df29bc39f4bef881e2faa461c8c511852fb60f2863297d71cf458584f297d30ad439c4a778bee06ec33b863490e721cc53b82cc97cf0eac3b54be5811e0c6c5cd83b117420bea5f1c5e50c2d2f8633b863097bf0bec51082f88f771eec0134b3b96761cf255dcabb0bb1225644b889497bb1adc3a94bd78012040c5c24a35946a1a323cbc79717ad2f6e0dd82e897b311ac500835f0ac52f5e474875295b72b6c1654bcf82da2e6c5e785d897ab0d4c3574bd386ee1d5a5e8c2b10e712f3e579888e979b29544734bcb8e62192a47ac8f5179323dc45e4bc7960a1d5a5e2cb050ed12f0e2ec875717832a2c4484bbf866203725dec6e90bd6192251fc607147d2eee14d82ca9637029458d4bb9973e1ce2455c6a306d11e66455879911f61da25dbc32f0e9d2ed635986148f43) (ReplayFast.packedGroup 6 0x1dac134864911522ea454588c10eaa0f7439342698de239bc3b582690ed219b42f186c31ce2230445f8c0f1516294c30a87530eaa120c0908245114d39ce19583089ce31bc47378769095a1dac134814d0cda178c36187250f2a216c73886150f3623bc2e787529ce312b41f785ab087139be33685e30d8623ec47c8c0f17522a2c529861515961d4c3aa824502ee120c09087b30ff2279c0d44e658a6214a2453c78b1cc909a6378866d0d8609bc1348acb114e1c9a736c5c10e161de2735c157015d39a63008e678c060032732c4ad029a277a731c2fb04de0bf2730c1d9065e080a72fc05705420b3254cc5050a0e04dc54c4a058bd62812667c737199d397629684bf15cd396e20785029cb316c44c14e5789ae152a72ac04700f5280e02f8a031447288c1664e5382f208f410d4e5182fa06aa727c05b0f19393647d8af51afd392e47388170a91392640a88f29c8f03ac07380649c8b1e743f84e4385220f8a597c31f165d390620084269c7f1da45c986f1134938f65ad8e3b95be2e4a71cc79b0fd52a3636c8a8c9c6f17ac4234e358bca1ad430a4e338c921cbc28b4e318ea21dfa6edc2b91bb50de61bc8e2f8d961d52716caf510de35fc05d8b8c9c5705b41f44e298d8e1c9a713c4031c4b12342134e238aba38866ec85089c3f05b403241438bae050c2ef4e1d899a12143924e1b8be21e3270cc16b023e176270bc0330131385629985049c2716242824683830e1a0a56ccad917a5384656c82cc9c1f137c28b4e0d95162a02705cbd31782175a704c56b17a5381e33a874e9b0b0c7c6c24e0589aa145a701c0a706152efe0528535177d38063548dff8ebe156a6fec817111d27d63f785e113ea19926efcddf0ab537ee3e480649bf315ec0308b8c9bef11040064df58bc2192a6f9c4cd0bad37c615d87389bc715b46f14def92021e7c6f6c3ab1bd70db46544de98572379e30387389bcb0ae45134de381ce152a6f0cdd90ac1377e0ad85609bbb177423f85d89bb7076c1844dd9824e012403d4dd7824e14226eac6cf0ec9374e36786369b0b0a746c24dd184121aaa6e7c3790eaa08fc1a24d3d854634f25c0c3731701373605d85d898fb15e463e4dcb960a1db26a5cd4b08ad37260a2803b01dd371e0a685a913bd29ee53d82cc9b8b00d40324dc391e222542ec4dc18066138428c46838d06086a6dfc7370cc536f649c890b1b6e25c26ddc4e1007614626dcc4210a0536de29a8d5e9b6b136c02d84f49b6722b43f54db1895e145a208c7b70822277a6d7c6f1125510463d584110f1136b642489de9b5717a42f387889b5316ac6bf4da789b2136c3c44da5881e18d26d1c5f90c6536862fb8d330882291a6cfc193046136763c681450fce03ba540c82711f20bec3b68085150136161b68d849b3713544c64d99874a2522439c8731719365e221802e9b2b03842ae4d8f8e82235c53a8d8e9b270fd44234d918f6e277c3d58d6b082e13e26c7c7b70f76277c3d58d6b08221e346c6c4db00b633f2208c4d9082213ca3e9c2fb190e1f4c04c4d8b80b613da6c4c5ff0d55202e077880b0435361e2f289869b0b017c6548d8395620b326c0c607044a1aaa6bfc4d50a3135f61b68d7b82ce0f926bcc4d50fdd35de14e83751aeb0184166447b8d1a11ec3494d738bf21b4c31b4d718d8a13343924d6f8976309267ecb330e8115be2b78cfc9adb20544804d6b8af615dc3c54d69859e1cbc27786189acf136426d87869acb167c0428a4e9ac713943c64d618a66357e052852a9abb17c46adc4e3108d35661b682cc9aaf1edc4264d558a66140a6a9c19f167d3546052830a9a9f21544264d4d89ca138c07489e09a9721743d54d2189aa23ec47f886f15ea34843f74d49912a175a443c835110e2cb41a247d58f1e1f526a3ca5d0ed135162b384f49a872b0c6548d418f3e240269fc67512cd34f61dd82fa9a7717ac37b88471a7323e43b44d378f8a019269ac4c1088934ce2fb86750cc134c6210840c9a5f1aec3c54d2d8bee18c2695c737061534a6032878f0f95349e3c688090435349607589fe9a4720dc2a58d150a91348644a85171a16175a68fc41b1a3b00144294d0b87f6129427a84f300b611f46854d1b8bc617944bb870112f1346614e88469a2f33d40764d158a2e14646868145108e03b4689c29f1a231e343f34d0f827e00ec08880ec9a1b178c2f48d049a17106c42688550f0e17bc21d47d38fa61eea684ccb71a0f211c47c4d038bd2179c2f18b8d00b6340a682c4a91a0710ec680c00510b533fe2bb8cfd882e13ca67dc78d10c133e649385a1124933de4b985a112e133d63f289de99e7277c3e3806299e3137428c4ced99da33be2d285ab130133b64c685a1133133ae15182f899d308843564ce78a0e10042964ce58ad62652671c5c119c3170c0174cdf801a102429646df845e1b7a66ec4cd09961eb266dc3a5068d3366047851c99af056c0834cd585060a1c0ce4cd383ba19a2668c02d0976333e35888630461333625f84bb081912de25b84d096df17ac5b74ccb8ad6264a65dccbb19930eac3b64cbf997e331e4d886bd1345331665b8b931285330e374868a9983056c0824cbf936232e44d14cbd96ba1af430a4cbb95f624d265cc5e50c2923362fc8883119932de1dd876c995b25544a082a307760d12569c5c50986))) (q (ReplayFast.packedGroup 6 0x101c6675019810a3c7a41cc38f0ec90e2641c8388a02f10cc3245015810a298a641ca75155e320a809c1d106112dde1d28b769907320c27942fd85360bf245dc5e902ee185a37fc8bb0dfd404633c8662a01f01541b582e4a01b1ad4393500b908e21e2804c40f0c29401e2f286b50ce640160cf8b16a007002403d500197561dba7ffc81b05a53ff63358ac69ff7178c3254f23863e3c8a7fcc5a50ed13fde1578e729feb1af42f28b610c2e0dac0cf82e29fe71b1c3d54ff1840e08140c581be9fdf169457d4fed880e111a77ecaf51df93fae33c86609fd30e047f3c29b0599226e210889a9fcb052c28c4fe389aa2faa7f0c5830ead3f7e18e82fe9ec30a447b04db18d960a4c39345b5811a16d428c44b1896236c27eec1b505d13f6e02f8fd996622b5477f44a7894e12c43924fd7833e294a7eac3b114253f4e235855a93a719dc4e94fd18cd207b433047218e4217723d3c7af0f4e00427e7c2e7008e30e27e6c409088d1c6e38d83e69f9701342ae4fc984860f8a7e3c6b30e361d941b583e29f8b0c440f6830a9f871cf451286189f83040c1b34fbf8d7a185a7dec06b0a79228636188a09f7715e4609c6b718253ee63a5820496eb1d2c5ba4fb78f3623bc4f44fb59e1a0f927d9c16d15753ec62bc8bdc9f5f040c2b04fad880a109a7d5c4051eb93ea60ec83da9f4f13746838f209f4b013c39c4fa383b219a27d0c4450cc13e7e06f80dd008e02da7cec40f16261d4a7cdc0770a093e661c782b106c13e5e35a868a9c4b27647124f95826a2c94004807c9f2708bc3574f8b85ce0b8c0998f8a9f230ac4171838d87160e3400f4f8f856617f47c6c2e705c618cc31a813309363e2e12f801e91771e5445d4f89857a3e1e15f800c9f0b19e45394f838ea61d5c364837b0f5538ce52a8af31c653e0607d81389eff204c47f4f7d8bfa18da7bdc5bb01fe15727bcc5310a053dde24e8137003d358e2718d629eeb0ac47444d178aa215240a381171a2d3dce0eb86629ee33c1c152878c9edf27445128b5a9edb01c403c81069d1f3a3c2ae486d80c23d9c4368b8c9097115c42587e89d930a6c7644f6b85360c5417c4f69899a15dc7a14f6782d615ec2ec4f65826601ea7b1c6e912591d36100874d03f93d8614987ac9c1f0fbc70748e987020c544744f5f826e04ac1b24e9b9d362e327aec49b084d3d6e2d887689eb312442374f578bca3d56761873c9ea712342364ec184a23b027a8c257052d2e1e1928b869e9f04a40824f4d849e08c27a5c12b020d311618c829b188a1cfa7a4c5ff0e0219a27a3c33505c93d162da83b50edd3d0e2d585d69e830e043ae49fd882e10544fe4f3f94be10d422c87c29e7b146c25685189e77069414f82ce9e73023c05e4b0b961613da56ccad914ad3ade2ff87051d6d3cde0ab80b09e6b16c45c94f3391da279a798c4dd1077168428b43c390760f0a6a2c05f09ae3512797c0ad06213c9e26e8f269e5b1bdc3b54f2b853e1e1a794c28d07c53c9e2d885189e4715e47914f2585223372791ced90e662cd2790c5b10ed93c7e26e85a10a313c762bc8b989e3713544234f198bde1e3278bc55b1e2b130c3544f138e0e16f43bc4f118cbe14ba787c27b052d3c3654588409e1309bc7844f0b830205dc16549fb93f6072a784c26707c5374e2fc8dd29e0f0a9c26d88468e431c841f54f05811e35fa5a7c82915ea2d3a781c38f05d13c062b887569dff135c2b884f49dfb23ec57e4efb87960d825acc43116a32d640e647bd86fa2d44165421d8f7a0df410e4ef983ae199a77bc05b00893bd61bf816b1dc13bce29985069de315e45984eef845a0da2776c5e10fdd3bae3fb81aa9dd30a241ed4ee7845a0f2c1b44ee584660d9a771c29b062a0ebc04a82fa9aeb0dfc6ba4ee18e822a9e55383e496870c541d28b429dbf1bac3b54edd882a1e3276dc5a117353b661c0805f0af23b5e166881d1dab23b45984ed38d861d72768c6eb14793b3e01a80ec9c5f0e1471743c18782022c17d4ecd973a146a765c5a50eda152c1d180e106c520e63c988389d93178c6114a8385f62a0c1664ec787e21152762c0950a313b0e3f688d49afb0ea46be447f88fa11fc5cc411b9d860f9408d811917193b0e090811d17193b061a982309d7f0a4464387269d7b0dcc3aa4ebb80b60b3275cc1a706fa0b2a75bc22d0d553ad62c485089d670ec417c4eb194ea211c30784f29d5f05840ad8364970f05b41f2884315522e1a756cd670fe606a2755c5e70bd21e1a754c203040e09e414b4ea7965200ac2234ea58a6a3a8e19c874e911b22341664b9589aa017c5ca8b9a9d43037c06d815102dd398633c8e609d3f05b459b8e9d90da176274dcdb5034e06940308e99882e10544ff4e978fda239a74ac16f029e05542ae4e9382ca1762748c703199d3a3e25d85609d1b05641e9415582aa05ba5f1c1a717c53a2e36986d1003d3a2603b82e49d0f10d421b89e09d0b0e541cb801e9d0720bc39a4e8181f6158266cc5a919b139fe1b1825106d1299e3928a670e7d39f6135817f0431322655283670502322273dc1bb0c65396e2f08e5b0c2939e617d8e63075e1eda73bc731059539d61958a590612011c1e380b09ce30f241b04e6f88f2106271cce390c2927f60d289fc914f0f4405843dd8bd20a7c42342698d86178c33686f11cde) (q (ReplayFast.packedGroup 6 0x34928a4c129021144b67348668a257327c670c5c10eea1dc467085c30b8245240f0912d0e6e0ae4895512d83c20c44896852719a5452615d802f03c2421a64fcc9f224245241e783d11b2d452689082bb0ef2197c8434c9f993e1de48858c471bee14ba64fc3cf07a21dcc64f8d97001a180489983070cd1451e7248346a28b1014281514383aa0c428a0c3d1005d44fe28388c500f544f60528d61065a44ee671913983aa0c3a89bc509018a140a89ac32d225d42de89085c3216d44ce017843d221144c66c28912a25f0f44050830ea21702b488550b7a16e4482896cf2f210e442c734912ba24a0032797c3d11e5d44a61c083e493a717dc4e9512790b21eba892c4410cd1448e0558e689467130c0b08a32a24302ac297511f8fee1eba788c5c3015a3c4288ec46b046141968328360a2370abc1938c4a993f077c301802f0e16327a544c37317022a244205119826a01f288bc2050406095414b51158e0e1de2889c2af064e3b22888c6010019443e5458c62896b12d4222510d83c20f3c184510b8e161c34017510999c614ba83ac3c90ef12af60bb826b047a41d22edcabd0bb5441e0ca818f040144160478b6a984713546114ecd89aa3b3439e510389ae159c67e5101985a3de4099849b003d43fe2ae855b01f6118c00f5075839a41d40d550fd90521fbc2f68bdea1f70f8c55882ca99170e4464550f9864e0abc7c550f7864a0c7448250f5864a24525b7c3cf21051e6637b879916dd34d63318d350cc908ae115802ea1e7171c3bc50f1872a0ba2877c8d710362cfa860c5eb218143b646a89c6a1d7111433450e98bd6430a873c36702b2041a872c76521c70e4c870c391003d437e33b8662a1bb113c3d650db876224ea86cc6c318c5435e207850a9f9309247e450d5820e007c0ac839121a7088c1b050d186ba422a7a5c1591e95433e26a8ec39d861d02866c66f034e294c12482caa197178c3378614a193162c2c3801ea18f01dc862c1310a09275619089d4a1870a7419090c19d862752071c7af01c61eea7dfc5e51f7d42fe12d81bea17b0cb46a850bb863e397a85cc5fb0bfa0032833c5bd20cd42de2e0802ea16b368418850b3893612742844f8d83763e32858c3b105f5287e5de8a1f05f542be09b839ea15b097c12e82ea9b87059c2d68dc2a15727cc35550a9803e282c22f855a9fab0c343328fd50cc5429e25e90a58ac6298c2ad90a38256412a850c941138e251284fc52b213b011c057509b87960d841418778991b058464650998ede2eac7fd50018de2400456550978b0e158284ac3b10edd2f962d58be484631abc3548283046138a61498e28a11b1aa484686aca1270e94848c31d17bd423e3e387d0a11b181c845c2810461422609a82e481cb12e4203846c808b1e2c3c4805901ca0112843c0ab062133560d78cd4a10b0af400650838e1a1de2825c157209542060b081590ab941fe07d8366a0fb1bdc4964af989aa2be283dc3731e0141e62658724a0ef06a40e590758ffa1fca839c3d120e30f3c017506f838e06a21c1c38320db0a4c1f14ecf83521e443fc41498a9e15240a48ecea0d708241305069815200321ddc3bb05460c0204dc09b00192f165e287528f431e843a950678b7e00ba832c2090d191ed60e9820286f715e44ee88ef116a28f451b88e7102e230c4768c0f11e21af42f288a10d7e185c3928727082a05e411e84cb04ca33744ef88071092369c3c48a4b08aa03ac02c8de306f6174c3da4b05960a3322831ccc9123d418648f82a31239417e247846ea0bb16842eb505b862a2d9a82cc5e30af21b0c82bc4d520ab3a5c3a9505382ba0f4a828c5630ab604ac082504f80321672826c6c312a5412e0268104a0932474481891f1ec70c6c1d28b8098332cc449444cf8bc63062259c66d114112567b1892a8917122c2b1855b025612542ce448b8966122c2675047873a158c2ad812b093216726d9cdb317793a760b68e9d16693b260ea830896d7017c18f8b6a904704cc1d0421d862a0a6c26a866d0bc63b2439a87eb108e20bc21b8435104622b443c83a5075a0ebc6bf87bb004e024c510878d101a3fec0d286e9043a0b2a417c4d518461cd421b8435105e2f7a822cd851231410e35986a9119d410613d82049fab05745224f97833e2a8a6d0c287005d342e76c8904997b31f43a94c1b8e5e342a501c32314052f8e18d8fd4972b0a6c5ca48b98cea3682388c67f19790c5e18b8c1a8d831b045f1470f857622e22ccc70f005a1c422cac5950036166268acdbb1a29348e26e8d229ee31cc47b84c4f8d86313a73ac2b71ce92e5618b8b949137101444d48c98e6e23227c9c5e51f2d3b6618f8ed89a0b0fdc6824d0d87fa3432668c4c319a12df62f58b7c99a7180c6694e718c0e3e4a737c3f11cdd1a0e15b8e70847f08fc3414d318bf634c26cfc27f1b3d40fe25c8fec9f57188c7d54ec183323b027a6c18d1e9939ae0268e6a9e6f013479b503d877633aa81dc38117770c545dd5039857a1ce2640cc810e4940de29a83370e9d40d615b83c9061140ce15780a506520c32818c00700f540be1bb888c96732ce443c502d8cf63a8a815c3b1149a2bea814c077204f0ccc173502580ee14f23d0c7a111cd2d160dd8b44a0470ddc3aa5021985a011c5274ea38a6e3a8a80fc3b11ed540760ca8738a037) (ReplayFast.packedGroup 6 0x464290ec8892432486e00484031945486644492178932109a90ac73d11ae2a2c3ab8b871231484e0158159184a158a908c889241f126421651b7a36e1732906ce8517ed481e4ba8fe3133d2296452879b0f3a237439e897b17322622651c8e90ac528ce15190ce91d304ac0ac8104911323a44448ca31466187c8e19207084242049069203001948362ae835b0f81482e6ea839107260d3c00f848d0d5d481e905816119462224519861f238647d4903520ba3ea156a712c38d05d128ce65191d31112389c5198e24a4130c7439f52079c4a476e261802e9c4b1ab41ae85609947389484088890c3e470c1ec90811112389430f87752386328c0174e259c4a42048ed83d8a37b3eb41184e2591120a24712828919d24232444c889237a187c8e09168a40b2eac7965203805e12ec7d75201942a47a42ad51ff80d614128fec7570af231fc4bc51fb8a5e14a429a8e6aa3f3134c26251f5891a100c21251e38a56478c29451eb8de225528ded1bd1112187c8f583d507b200b461291f50eca15840948df1020947de4ac892f053a0d1a8fad1eb0efd41168228930a3e70abc7e7830ca3e31adc4ab51eb8eea47aa8f7d1a7129e2e6c48351bd805630948de4ba3853a2e8a8f6c02d07a547ae444861f11d21ce42ae855b00a247a28ddc1b72331222644488e9237645a28f4c4030019222684088890eca45a409481052096002471384270ab630fc3ba83d907aa0a1445151e7855e0b9a83ed07d125547968c08504a3c702ac8eec43d00192226444908123b60f648ee802d0b9a1df4616918122d147760168c2523ba157a8f0c4010889477e02680b0a3bb222401491810a0a476c3a3877ca3b71dd48e951d992ae254c7b78958a3af0ccc17251d39c4e156a8e8c561239f040c00651cb91f21db28e0c35b0e712226444839d11d215848ddc10306b646ec00651bf86420c544a251bb880a1ce2444c39d237a22241ec839d237a27bc01751b19e9e1d92444c029073a22242b0518382521d928c0c04923613eee4bd89b3131213547dd4fb7919e1d5265fc86f1e452b7e65f89b6911310a4216800911112a7e249842c94e3006c00e839e91d34604840802f14e22a7c8e588e8953f17f431691ce91d329c48c09081005e0f2c8b483510eca30942ad859f057a0e8c20788e922fa2a7c8c8866b15be26844db89af0eda1ad48c64adf919e2b7c3b688fb11f2303c54586150eaa331e1c0892895bf268c4998fb7197d2a7e3a488d291d329c48df916906a21d948c08c250ab6167c840802f078a0f2c1d1840f0cd646ec56f8a9f11d229be1998f7491d319ac2078adf0b3e23a44db89470eda0c7453748e9881e2b7c2cf91831266252466388e8953f470454f89b6a38343dc8e391c111aa2a7465f51bb94e22bb615e917c953f2a7c8e34a71a30246fc840802f05020a248e885fd0c5a1aac8e98c2522d2156c8dd80e102521d943a38ab7005e0a042fe819d0512002c8ea8cd305660a6413d83a30eea17342cf866b0a66004c0fe831315da26cc4db8a7113512bb64b5873d11ae23544198a6d0eda25745768932a3ab148422251d1a39647428e9c0070a0a46c48b451d18052002c0038427003604148b451c9919e47244d051cb8c0e470a8dfd181001646fc8e585fd0c5a473c017810102c2157c61284630849473e15e8285045206728e6c3cb079a00ba8e5c00b0851472635a89aea38f43dc39f51c58eda1dac3789192a3870a2414086aa95bf2b7c4da51c1913a1e6c53688dd0eda1cfc4da51bf8016109400d848d237746ec8dec16102b2157a8ddc007020a15828dcc02b236f00b41ec51b1824e04128c0c02b230200b41ec9181005a00ac2de855b08b646c28dac29d15d946c600584270bfa46c439c51b3a03a19a28d8c2b907a52c2e585873ca35f036c06e812d010146b62f5864aa35725544958deb122546a64bc85eb12ed469e4a784d5129946962bc8974a34716f42af4adf935a267c4d389b31e5a2b7c38851a1936a26dc39e8a25197d460e3b688fb181e2aa439e89ad0e22267a8c0c2bd144e0af48be8e8f06a21d948c0840f2306167c25d8e710cd6467c4b648d1866a23428cfd191119e25bc71f88fb233b303c8cdc61512c9466619a82e2a32f464c13491958b56260a8c9c5ab130946465ae899d0bd6266a7ddc9ad1f7625ea8c7c5ab1311463656f8614a31722743cd8a6d11ba1cf44d68edf1369462617182e9066601f28c3c5e51f8538f64db89b3135e38f44d051859312260c5ad8986a30316f48c087830cf616f48c1c2bd0ab61ce422d8faca303460422d90e4a303157c1a88764a2ff19f48bec6030e7145ee41388d70e7a251448b8317131145e6497891d125a24a418e8f6ea2ef0ac46ec517593c60be283fc38d20fd45ce14283daa2e3055c02680b6a2df19bc7fd8a690e7d0ee615f8368876f0edc1dc89dea2db17dc8b5c52d0a5612fc7e64db38bd636ca781c2b11e0545a67478c250ac129ee284805514f5459e5cc84f309ae26023dac1ad0f69459615587eca2c71c043bc51618e72457e159915d856a00328adc73705cd45662fb86770cc11f6645787d8a2af17dc33b9155835e291a8a9c40f14ed45462998f9aa29714cc8a580770a0a12646218e85229f06dc175514d8a5214ac22180a3005d452e03b8ef2a1bf17dc86f4d2581ce)))) (q (q (ReplayFast.packedGroup 6 0x4b4e35492830e2d23de01688f6a33f4974282519792de25b48cb919ea5a3078418452cfa4ba45a4612802b23014b2630f873883e307c496492c71c4e109c24c925d0e8e1412966c9db0c294b2e1d28940a59310a4963c67b03e14b169618976a51f4a3c4c552c38af226a2960c2e905c60cdc03e52bf8ac2377c60141f183e21e0c2c48b24960b2c1454952bd95164ae295dc6f117cd4ae63ab83731662247a95bd21d1792130422352b586e60e0448f52b392da4ac63ab87530d6e30da0f8c1f10f014abe1d5894aa55b26bc4c38f1d12f147063b691c10dee4842955c52b255312fc2234cc5998a2e4c4ab52a780aa02f2952c04d001936666cc895ca31f463c4da52a382ae14ba6cdcd9b12fd4a8609c801e824b0494601529980ea141278bc4691e2d08ae115922e9e2b11a478a5293855e0c9c171528d8252300a917c6ab1b4248ba0f8c1f10c3e1e0c3b2929925264a7c094928ca53f15742b085bd18494a660f887830eca0dac316861f0cd615044f892990b7e1dc439c92650d521aac14c848d041220f41288e85003e367c006810f00620aec21284e9067602e44b5922b0e8a4a7c0328a2312414a7e46b88330f8a1f8c4a5929d86924a6e1a2814701dd4a664f8867f03e21e0c3b2836b0c3e182c335855d0ab60384094848d003e3a1411c927d005e03fc006873902ea0a64434896b24561d144a588d7103620cc49b831d12420b2c0d587f3100a4a5219dc013067607f294bc9851736244a121c72b04861c9294ac349068e09b410d52938b7e00ac612855aa52300bc07c927d003d4a3e2bc8970a51b300c39c528ba23e06a2944c3a512714a1e1518846a31700bc669800c83e31e0c8c581f11c4e377a942c1c923df024c7434a2394461cfa8bfc60724cd0e768f7893483e319f41ce867d0f021e0c8c591d301ae16f42dc8c250ac2497421487651c2604a429e8771180600bc213917f0e72075c00e8c3f046a0ccc14581f122b54a0e35482830d5d4a063848ce8a4ff00a438b527d8e1208843554b2381fe0032215c6c320450e7664c85ff073a389c21391db0d52425c382815b005d0e762ff8c99164610ac1ce801d0d5e377c1158230a4f700bc8efc1d506120c4419691dea4f31c340eb8668a4ef1de4938855aa4eb06dc1715273a37e45e292bd1d322d2495c2825271897a3092937d1d322d214142df9180a4db0ec449a526b86ee0d22934c52d24cf011c00652658c0e08ac35552638c0e089435752618a5a1ce4055925f8c0e003292ec55b24ae1582830d18105d130be6179060a4b7261c8e08ac2a4b345a4709925782b6460292ac4350a2d494e058830aa4a3078418852438b6e16ec387802f2467376c006522b863a46fc48e52198a22211a908c3ab12a9476e71384270932156a8e0c3ab12ad462e2c48b22953f488c3ab89dd186d035e54f867b01ad222637886eb1349035e06b918b23b6484c2028403111248442c491c10efd462e54f867b24312a7e06b8889093248cc201840123b6484c54f862d2316282c1c89207005e134c3c0924d2455462e9198a9f0842035c8ed92130806222424c866b2315481e140827b04c1470692691c0a3170e8c2ce80fb0ac6167c92692429dcb0f1415b8ee495bf158c095859c953f035c91991db242610142008403111212642b283a3081e19ac54f84fb0b12134c33e925124a62b7c8d0918b0b5646128edc40508061abc8e189d906ba158c0b091da953f2a7c91984010806035c9098781079600bc2de922a914b2294903897512f62d6c4bc5207914a46149038fe31c6a26b2929d23f0a5149461e5802f0b7a1c2c262524f8c2a2abc45f8726a49b0f2c2de802ea38347042b1524b844e1aba924cc1107b5491e2d58986a48b0f6c909c161242549067c487389b0f361c4c152358e6e181c9125233911245ec9194c978b7a1c1c64b521d8b7214a2712c2b11c4946de8e182270d561abc234871699431adc4a14b8786b20d3413040d7a43a19ec06b87808eef0a741a540d7a36e487430f88890eee19ec06b47778aa61ddc35441fb85c60bac15a807c81af22248db8ca31942487430f91c30aca48cc28084fb0b1248d491483a30cd60f4c8298b8702a6035c0fd80d8a46b22248db8ca3243a187c8db915d8e7223ac8ae4ca1a36e487430f91c311121ce46518b2509f64324295815d009e32840064ca3801211ac65151b7a43a19ec8db521b92fe24cc74e891aa36f48d490d8161236e487490d8161111218b42db802f050209ec9208a0b0ec60982921c96b0e7a2354536876d12dd490691a877ca47f05842db8ab7005e0a2433452358eea486a8f8d23f23e21d4a90dc889243648d291fcbd3247b2f74496523b85d20b8c194807ca47304d409b82e8a46f0c9c8f352359112487430f9233245218b486485890b16484c1e9802d050209ec61282610ac60e6c5f48104a4672c944445231929a469c5f5522f833a0032916c32923cd48ae3b984c4a45321a439c4ca1844a00bc3038ca0a44f05740ac800d0576014a90ac37717a639241a2517b8b121e0a5c3d17b12b626cc498891906da2e1a8bdd17b120e256448f8381170d45ee1b98757242a2a2c8bd892ea44b014c00652239526254a56fd1c91c7a1d4c47688e7181e29b43b68adea43b2224908921d244316243bf521d8eea487290fc5e10cd2) (q (ReplayFast.packedGroup 6 0x8ca3aec25b074108ae2048738823b035c33c822b09321e0c2c4811d0859187e01781010ac507c68ca8f16823b19dc06bc1f101ae483c11540d78cf6047496384010806002430f81f10eba08ac2b280d7081e19ac769858f0ac60384082802b00521e04852877925921c4c14c8a01041222dc5fe896b24621cf446b8833126e0e941a548b792d648c439e88d710662484366c36d069112061d58d98823b07c43ae822b0932392408e91f50ef62b7a08eced30456282c1c882391c921d44316861f0c1607c43ae84990aca035c207866b0a8247d421283ed0ac6040460887390ef20ac41af86e704c20a3414a802f09420cf44b3896b0e7a48ac46b88dd11c229d445888c3115a1e7c393872b0902257c5f584f90e5e192c366811d02320faa366c7b3002e203445b88651cfa1b3422a86929da707c43ae822b093247d456f4e498cf61e0260ad1ad12d107c63ae822b0aca035c33584fb0b16140486485892476465c3bc87490dce4b7460a81f10012100c20285630e7203848258105053200ac014814f0e260364500801304120944126824f05d607f40e0896d2446493c495895507023924769524f9ff64af445452239252254c9118e499c9249aa60ac75d0456126496e919701ae1de43738589219214042b2866b259a103c7138fad0ac6305439c8c1106aa0d7c927828d04c2067c4b6892123921d4c476893725c3207481d524fa39246449278964a34306dc17351978eba08ac96e85890b161594207866b232e07c40048403080a158c082802b25a646444b688a112c9465e91d875d0456126496e8e411cca162406b840f0cd6465c86491a1044e280296ec67b24754b3671282b1049e4b7291dd17b0455468686491a10e6e181c8e78e7ea343492c2ab92e0a33b19d42164b3b84a21aba3aecb3b25f21dec115849924762cec33c92f9234208ac86485bf0b7a035c2aa85530aca103c335875d005e4a048e49191233a4aca3aece7f0e6e492c207866b005e087c1b2836b239246444b68965259a1d7297cc22b09321dfc2c4923b885a468633d8b3aa1a709441454b3b967616e43c04f158506434a59dc22b16761594207866b12d6257c7f1896094530e445144e3d855e48ea59dcf1525f21014200822b0aca103c33584210b1219f42cf8b3b1c7749e48334b3ba392468471e8b3b1c753c5697c84050456154c78a9283005e16fc3c052f98456035c0f88499084a155486492e18efa3e1c73f477d857a088c1b4422b84560024201840524de1df497052f7a3023d3c7a352e78a6e3e6a937c7650ac2377c39c83551e9d1df61158403080a08bc3be800925ce1dfc33d929f1982006c216874724dd4bd62db85bb005d4bc62618714a5cf08ac2018405045e1df4207866b0cf619e49738bd112414b9e4b691912392279c8ced19d11d94b86201855a8efb08ac201877d0ab546c619382e4a0c33d3c830477d8456100c004877d0f0615846ef91b0a55b0e944a951c1a3821da23bec77d045610142018561255a1d9271dc9ad133e1ad471d50e18eca10748704fbb925a25e45b589148efb08ac2018405045e158407d8ddf08021df42de85b9005e3eec93c867ca55b0d5439c4fbb881e18b4210841f003e087c3358fbb0e7a235c53a92ad151625b414a8c7f06d6098296ec38d06c138ee4d6899f1c7632e262ecb9318b9434e13f86689e2f2bec49f4e35843e4b741304c5d95f6250a117cddf1e2e4a0c017422b845e08ac33d91da8457434c115822f03e2167c6b78faf0ac20d5462e877b259200348be8e34a45f1ad44b24e358cd6103c4b4896f11121da447d8c0f1c6a259262ec1f121a608ac6b7856106aa03ec62e92c9194a109a869c22b03e2035c917920125e20af4869522fa5c20af41b08a2b83361ce2115c1f1245e4b9c50a855b0aba43fc515810104b611a4006860704554b9e06b81f125ea474471380d703e24bd47c387c0a5cb2854006525f86be1aba917c0d703e2315c91792e4982b3054357522f8cf608be97381f101ae48bc97a822f25ee497a117c0d703e24b9c91792f5045e4bde60291d0845f08bc973922f1e2e4bdc96987710d514bde97380d703e248bc97a85591f0e0d8a97ace710ab2396a602c7370ab2301262bc2bd18ad497e97a848d25ea156472d8f8706d2089c116801f0266003492f9202a5eb15841ab86ae9cb70af472d525f82be014a917d2e703e2035c2ad855d21fe11a411392f5044e040450a8a2b04b6497c91752f59f120d820e7c1cf05154b9e973822f0cf91c464d689b30e22267a979c40f1edd4b9e0f8861f20724b9a978c55b0aba123407d801ea5df0ec44a152ed875a1eda973c1f124024b866b791d0845f07c406b92e119323adc97382bd045e4bae017810106d14ba61c88764a5cf19dc0f892e59c4e4742971c2bf0e714b860f8916902064b7e576800c91eb2e4c37588f4833b088c0ce4a358d6e28d463f52dd83d20a2a96dce1b0f754b5e1d88940a5ab0e0463f4e5b845e0da262ec1f101ae0ac496b8e5b09321404864838d18ba389272dd2d50e8e07c496b92db01ae389c282807105621ce40068839056219ac738819b06c225b48e4836b12ca396c3cd88ef1f6d4b6e15892c8a5af2c9496b52d9852e07f296bd2d708512d862bc897893b72a2c7db47118e22276c5b052d78cf64b560f888390f05) (ReplayFast.packedGroup 6 0x4f843bc918107462c549c8c1bb246d2c5658a894b106a2fde5d18920846f1e0c3c082370cf9188600585fb17ed08de50586db260a19ac0dc86370ef21d8c1d19207046e0a340fb8621162a252c4219197a67a24820f5c78117924e440f5855d0ab646049119197209601348f68e6b003604a485c846f0eca1ce481f800b0c56487416080c905d507ae0f58780a32f2f249f280ab06063b4c513800c83d71d8c3af858d14162f2498281b90c6e4f3490387370bfa4efc8cb823723c607dc0f5852506194fc62c49382a7df2dac48853ed913e254a9f5c31d12854f9e3748984a7c725dc4b893e327cd4f365058bc927221d7c9e653e995561d929f3c97712e22f7c49c51ed805647b29f2c3cf0ef14f8e21b8bbca7234e445e453e187a21de29efc02b001211940828562a01b24a424a900ca7bb37542ae825b0252007a9edc7830cfa4c1436785f91ae618dc50581bb1baa0e64094855c9017118c2ad426587c60f94132813d10154f66325899aa7af24e448e8b3512094f5699284630d5148c62419230a7a724a42f1892aa7a30a8486753cf92a625544a6894f0bc6433a835c29d167e0db499e819f068a0a3483553cda40e0f4a9e5ca0b0ec64f260db9292a78f0a446c753c5865202c29e1c4c1097a103400653c1805600a438953b98ac6498c5914c9d8e0e3272962c8b115162d848f850a78982429a5b0c565258a2d842ad86b727712e160268b850ac6123c2ae53bf8bf63f3423790a4a567235c54592b2a77b3f4c7249312a777093c500531388d63f4c989911c9ae706e46b953b9889a330a6e3c5ed0bde1e247438dc70a2d188639b862105c54e862fc93a0a5234994948800c998717ac66153b788d2218a11bcd730c6e08dc1304bcd979a3fea9dac46911094ece21b93b1886a2882849c2a3212541c606e90711f3d03760a9815d01b94ebe3a9875706e641328e9d1d327054eb624e855aa7570f34995800ca75304a41cf53a7891e158a9d2c55d0a1205648c05383a706157211bc5fd046d4e8e2fc91c327431aac7a68636a73f0afc827535f88d24d7a6e8c373151620cc75e83450d6637425b2c97116ca262a827c555209d4e76004846ea737193417987ec96c32d844d7538f930624fc9c78910a733251c4c5938f12314e5e4af896112424e5626a934ca7273af44a953918b7205740ac92230ac54e3e0b68f38a71b0db4190829d14f54e2e1e593898dbe00329c1d1810a1108be302846b045d30360818c0d1f814b1e00c92c681b70ccc9c180daa70f25b497e9330a70b0ccc06f938383ea0baa9c0c09f001943463ba90d10ac5099e45688c30dea3fec13387269e7f3cfc3c341438dea1c640a189de8ffb1ff43db8ee303954dfe02d89fc99f733ec22a4f2da4ba1422680cd01087121164228f2ca6fb1ccc6ba537b8bc6294c4fe86149a73135469c47a98f52214a9bcc2271f814dde35a8e3f0f3223d447d81c1051a303c7eb81fca6eb09fc0c981e29a73346469c4bab9756217a9b9c3b319b94dc6235800ca6df096c12b81fca12b16ac84a536d88c6438a9b5c5e3162d2c265f38b0912694da64f98764a6cf0c8449553658dae20f414a90ab0d5e12f438b4c9381f6324c83f41fb836e07ea9b1c76523ae01cc4f95361836e007a9afc86321fd4d7685690c8a6b70b2430c5359a66a432218cc31916954d5e096812f05c94aee95d8906a6ab09a44c54d579aae10629a9c03900c94d463d591659ace45943c3419d857a067294ec001055205e494e534f85020d8a9a6c29d0fd94d2e02a8b8ca693087c1b0534789aa24e27ffcfff11ad35a6557881b1ad2211a9a2c00700f94d0e5cf92e2a683282c2a98555267f0e44113924b0e6e0d9a99ec36d06420f8a99dc94f053a249299cc5ab12c1404e15c9012a66f075401744f989f213cc0308b5ea66b0e2c0db82b105c54476005860522394cce5498954a6632a4c4a54e7188c639c283fc2b120fe007a997d2d70ed548ae08182bf24562a441b485bb265b08b401746df8c0e0af436f532b857e48aa87fd0c921fd4ca61558e86a64f129432453259d0a1d92433c60510cd48c624386149fc3282c87f4bb588c6127a1c3c3871fc1035e335840f176a035a6bdc78b071235ec4ef4ff582d6177a255c4ab1d8d12b65578a8b1fe90fe6256850f07f210e24eec8b1151627749188a36a1df43bc4ea532380e21422990d321037a282c6ea532184b61b3c2fc81b51d0a118c118531f91ae4c7645889690d164c6e2f58966a6332f9c48f53178ba60faa98ac2a31746416c0a2803b13c5160e45a88fc8b03160c2c087aaa627158c0958e8aa6230274006530f80e60baa986c5ed0c91139e00284e69c434bfc8648e20a6172fa400652c780f24b1a984c0f90ab94c1e1bb829d06894c1631480d6a6071db43b486f125ad4c06444876aa5ff43242ae52fd92da15e44af5203a406285297dcf1713dd491e5368a9d23263cb492352f9857a0da414592dd820200ba7e0c2bf1f814b2641c81bd14154b1e864850895bf0ac40818adf1429493e0dc90c8a47715742ad80fb08be007a918c565089a156a915c103142a39fc1b18563219204dc247859ca44740fc2974385870a1d5a812c503204a14228cbd1212171413e73f90c89e2f11940064ed388ca00ba724c01d209d2b7e2b1848f071a22de55283670502))) (q (ReplayFast.packedGroup 6 0x24e2273c4e7283e50ac9989427112e507aa15c33909cd225e2bc8313065e50ac48f90491e1a225aa15cc2f0af250aca1bced9120d50ae61785e306e62f4c47686c30cda1fbc44684ef1141509e19c942aa83f25344ba892313d20cbc19c88f32512509c48544e7a83e4f6c29a84e7285725544bb892b2856244a273d41f27b614d472f84e6a663254c494942b1221397e2bc8e5f11da4cc272fc86f12423c8c48444e7a83e14342a0894d12ea248c1b986c30bc619b44f4829d286e23b44858c0f103a1fbc18f8e5f154618541f984e6a83f507c4b3543989aa25826bccd7911f550de06d8b02a86b332468c88f8a867036c3a78535283650c6157855d285f1ce4a16915b05ca06dc9d4542d8092049c03e542b853a3b620fdc92503f624c274fc91b1b0a24ca693c9070b563a7a582c31b170107ee2d58b0481b7036c69381fb0b121d1c282855d0a06049c08e89f3259d50a64a789711b0a24320fdc0db1a4e1dec0fd54278f3e37aaa12c9290d6a24b2a10c0090d0e158a0fdc0db0cf607ea898c977226224aa9ffc94d12464a244858be706da29320fdc0db27fe07eaa01c9531252268c4ba891107563612a00c9771256244c6f7d2111b0936f64a689231b7a37bc5f341fb92ca07ec4b3896f1ce71bc4490895f0bc634e64a58961267234e20fdc66b1ce607ec9d989669ce739cc4b353b392ca4dbe4b7894b21f31bc42f18be711f62bd45d4895f0c92192c99c8961126e4ecc6bf41fb81b60cd4693941b27b616342c78a0b0a6a3a140fd4e7381b619aca008e731faf503c8c882c312ca25a44b79403010a252c35a8be711f623e46078af5175222c44af864b147a22ec1088a532672258475685189ce7349c9e58fd30852259469380db0cd625bc739894a9017202c7424e738bc64f2c15786f117ce23ec6078ba90c96070452c8e7302ba0f6401684d1262a1acc36a8fd721f14c565da93249a4f259c06d867b01b64ffc4b6896528421dfc274936f0cd615042f186c3284a30bc693894f124a24ec1bb875511da303c3f79147154618541f9804309cf06942734d27929630bc36185e30cd63af447688ef11ce20a45d487ef04ce20c426f84e11a4e19243258937124210dc1d293149a4f23b46078aa311ce20c437386e90ef20e8c4909307034a069c6935425a6de2584176866b1296508e36185e31d7a23b447788e7181e2ea413388311546248414e81a5034e1fbc26f84e10f1a1e2440487ff039619343258a05095e086c3dd83a9260d50869b7940112da507e4b2894b0d86178c75e939711cd506e2ae855b207e47eaa0bcfd30ab61ce481f860722420032a0ac28503c549fe015927ea81b1274372536fa6de19ec06d540991f222c466153fb8bfa17229b7d3fb01b60cd4a0a940d27f6502406d8335282a505c8e491a1258e0b0c3358565219208e43a389cb0026506400683ed26de0a644b2941b12d9507618d8a1ea83746443a9905511da239c6078831129624dc5298373074a451c1a2804302f23b3a9b7d4190e7249d4205936f0ac6078c0148104a8330acc4698739032e4dbaa0bc0db11d60cd4a0092c72342504c00654159c4e476c08e855b083a1b9428090aca3434c8c15a807123424322a09c86727be112aa08d3c10ef1503e44486e91361502606d867b281150363a38502a8130abc06d832b27f61dfca00873928121b745cf811d258e502c30481970322296473991e707a201dc058540b855e1ce49ef840b20e6428c54a5409855e23ac47291db0e8e141ca03c07100194fee06d867b27f550160958c02a807296454a81c10746481450253fba7f6500606d93ff8e8e4f6a9fdd3fb12d94ff69fa9056a7f7036c4a58965066a178c4b0895f27f613543618ebd11da4fd43f753fb92be4fe62bc93af11da303c4378aa3171a067c02a91e6a7ef14c49ed418b831600329edd3db0a554f8e00480aea7b714a481f90a2a0fb41f449946f792f21bdc4bf40458546178c26a87eb0e6a38e44568417082a19243258c5b086e0724510804513bd428e2ad90a30ac5036e06d896a84c306e413053cd8f3e1cd2591cfd3164615729c2c3a51b094c7e030937ea51b21943fdc7fb03512a0e049805b1505415e2bc9056a28f0a8c1b98ebd074a451a878c2910dea313a315c6db036618da11bcb3f125904964a6891f16d6241a06dc7810f064f6c33e930501b64f049f886e70cd608dc2ae855b0ee603848c0844d097a1c4c6d0827d0c5614e487893cd03764f8c39b928d024a18dc9c286b321ee4c7c3a253e3a7ee4efe4a59171874a24da878d27b0e7a4a343b286b3263d18ae3c0855b207e1574911921d209614fc06480c7025207f43158764846f1e0c9ed867d260a036c9e0866b141616342c786db037218dc39b85fb0d0e158c0709181046e43c49e64237a46e08da343c4bd08dd08de33580e120962c541d18fc483d72a343b2863704b60e6206dc781046e156c22687830aba4f6c33e81eb0cd64efc3bc93050cd603849e690250a7206ec8b883a3210246049fb873705320acc15a928d0c6e003406d86b307da43dc3a288d513f2252c34393f912851a1e46a89f911ba22b446b883306964c7c34393e7219e4f8a9fcc987142624529fbd02705d243dc1b5874511ae20cc4a5834727eb0a8c49b53f382da24529e6c94b126e0e9458a53bf81c2) (q (ReplayFast.packedGroup 6 0xc6c5c151bb9752217c3368af509aa10dc21a87ef05460aa4155890512861e242da86b504ce277a7f6c97112162c1449c4e8389ce299402287651556087495f855f285a3d1a6bcc98d12ba246c6cd89491a4f0a8c7418b0494cb01142738a650aba156c65a8be50032412c082852f00563fb2532cc3909ce46440228d2711122994197855d0ab632d45f28019209604140ac830b053235e47d9c955129e469ca204d799a4e50a4a134be5843a1d94094839894cb349c6178be5284e12046bc421d89221b82022c4e71872036c50587630ebe0874022833727962c0c7d981bd14ca18ca7d9c33712de3ecc4aa894f234e255c2d58d3b036e0a641714fb392de22248c88be711f6257c64189851282135415187ee99074ecc3368964808b0874273875f0ec6282c06d8045037a18cc39b9198808b08742738a0b1872036c022894b12de22244b38ab597ce23ec5d489651596217c0e0842f0a521d2c00981b7040501163b18a0b0b1e15940228fb3156a2f9414c91ba956b22246418ab49f670cac157873905ca2e7c03e4c8389022f9c47d88f910522ea44588f97130a2c844c3893b121a260c7fd885f0d6a3e4c151831b038e0bec04580870392320c25483f113c13e5e5f388ff112a23ec5d48af509aa16ac6d48f430bb2145c265816d1cbf244c48289110cda4ec47fd4ab592e2242c4bc85ab1f662dea022d191141608e44d1898d12fe26ac4ae891b1362366ca07866d0d6a01149e58948808b01142d68ab4843b0874273875f1416036c7cb4d2792fe397c4ae421d843a30e48c88d271b6e24844b788891a72257a693cc39043a0bb42b28d270a1a25bc4a58889263336f4490829d06da2f9c47d881d165e2422693d319129a253c4ae8d27123d4c66a138e5f111250dc4928903263216ac7d95437a3220a74a14c3ab1af32f9c6bc8c029cbf263448d93a9126508762738a0b04721d7c2c68c3901b6397c10e81b90c6618e42fd8424843b0ce4581942926de25544a68953129e247c49a85ab04394dbe4449191185e2f9c47d87ef26de257aa14d191185e268c4c6897f135625744d889331b322524a07866d0d6a0c5441785ad0089397e273875f1416036c72f8f97837218cc31c85fb1649397e2b28c392322397c7cb9402a6df13544c289830cda4dba7cbc96f1296222461c848117ce23ec47c89010fba2ea4458879f2356217c21791fb0a5e158c042844d1f263eea72fcc2f17ca509c2408c0309aa211c3f688f910d6471427a891b00be24ca5f2c94f234e25744838be5126930e63bd84e6980750a449248979bd62ab418b44e789ce30e43a593da908b05b442244e78efe225c61c84e701b61d3c29a8f971805225e4b68c3901b6225c3a785351cbd4af6a1b892096c3111c531489792fa253461c84e701b61d3c29a890b12ee2d84a0d88970aca4af44204b6d89c22db27c7c1b51f1d510e24c8630a87f50fc48a544192ae50fe2d58d3aa87b0c5418d8902968b0e940b6808f06362c1441688290fbe210c05f83e9001e0a345a24cf590e60f8c02d8cf4a7530db414e84d502da017c18f8d85165e21cc1d483a71032208440d8af3112a210462083eb13be0a4c6b54c39987225b267ac0ef052233d261cc96718721dfa962c06905c947f6318863323ea06e40d782309873139c06d91fd258a0cac157874f0a764c4c2fc941f1872460491682e5037a4ea2989c2af1f194b164a584e723fa257c2bc92b911da4b142f089611242135414e87eea58b4b142bc92b911da258449084d5053a50ca8fed1fd12be139ca1e833701b64c4c39b85f9283e30e48c081bb204d4c4e06d93130af2258495888ed037621bc31a840f1e3950f68fe80db287714ec53951fd9296257c27380db23fa17e42a0867f06e615e495c88ed11ce23cc437881d105220c43cf943b1276249418a83a51b6a2eec6bb8b5319d62e8c98381c704c950ee2bc92b911da21bc78e840f0c6a067c95c88ed103a24841b98bbb126d47f61b98c2f12c247f426a88ed28671fbc2f58968a62706ec73d8a470da64c4aa18d2831e9a1abaa15c0db0a762eda61ccc390ab9509e4b8897f1246508648583ab158737b46a08ac2a77b17e45fe4b6196c217e4962d3bd24512d86491831f02da0a741b9897923524b148fe86b70dd228d410a821110822244477902f1afa22d402e8b6119ba177a857d1ed0ef1300e9fd80db283e42bca178737056a300c00d801902561b8ca10855aa15f15742b18e49091e167485786e3026a0b9439b82b5284347a4318541f80564f043bc8159242615742b18e49091e1b8c23785fb0c614ff678993f98e1200ba998c3a5120942260c786329f2f17e49de915c8c4315742b1848f08de50843104b69955a2c16151831b16d1139e4b684e7066a259427380db0e9e2c1429a895f12ce178c4b086c312964fe49fe4b0592ce2c144a54c398ac6392424790af21121672582cb050af2139c9d788ed11e6303c3cf8c392866392485789091546067c7b182e3055e24da61ccb050af24ebc476886f181e139c61c82990e6613d402a8f9705cd30e65828579275e23cc3cf88ed181e178c27387ef09aa2a8c486819f1ec624ec1579431233239248574b0589ce25344bb890b06e61b0c3aa88ed11e6303c3cf8aa3033e225c1579293246e30e4538806d0b3a50c244bd289160a) (ReplayFast.packedGroup 6 0x16d62da89a2a59f1dec4af859f129625844b685e3259b1cbc16185792572382c476886f15ea306c28b4b9586da2e5295dc77b135149364a5920d12be167c926896109aa50d44b752978cf61f62926d24d24d71dec4b65259863e2412694c31517760b340d28d28a4af1ba44bc524d9296257c9268960a4ab0cbc187524d89aa36f21d4c3a91745490e030857b09e948fe67f92150f1635ac91ac06109e9485636381a714a54836022896a9b8f1cbc6e34f8386f23e0a905d2430a5147f6367920aa1ab001c86a51578b12455a8fbc6d7267d433622090cca3bf181491a514b8666452a77bc2a11ded3d4e72f8f52a10f0aec8434cdb8e66336a8ead2570a0546ee871920c9927324c00f51b394024ee28c9c29d2429435686a810aa1e319b487842678cda099a45bc2b1116d463e01491dea2af496479f51318c0646ca436c57b10d932261588c88838b17bc0e25101803a4b3287cc501259d4336300923ea14b002c8ab505d865a036282dc56720b940be2dc90a4a02f0a748174fd78536416a77ac3211de93bde26d8ef69f671c249c54f978c76503a7cac29d24d5328e6518fd29eef058492648d1856623427a9c25f22012e263018b8899ab17f466a4481867a1202315c5fd0c553cfe2c48502895711e42554ee1897e4752763c4791d8d3a0e2808f949ce7100c7a94e5f84be3dda6f7c78b0f56277c0e287869b7b0a742bc8e9717a5368e3d58d8f0f0e16b492a4d959c3a106a6bcc241048e2d342e9872c9adb0ea40b38ee087f3271c46b881b167e067c19088e10f3e35f446f889511ba22b4557829d0ce20db4511806100b6235455a8d27130632b44c3934d177a281426c84ed1e161e2442b89df07f2132c2eb4d278ce243349bd81a50d8a363c3d586f3202e1e1a67ac6390c6a2a342fd85fd0b1e4c240064cad8d9e368a641c0610af621ca630d01303a20f3c88b4c5f8b5a2d7e0b385d8838b1bd40e2864a956b1bd4784864a8f871bcc4ef445990221f0c28b85a908b11bf602d84d519fe43340d2937f002e1eac4328f3e87670ecc37e876e8e6b269c4bd8989125e26d48c784d5053a0db41d58cc911f623e447f8af50fde20cc44a8da90bda17bc8fb8f671b9236ec68846fb8df607248d644e7806a4a52044ce97257101164a584e7008a036c5af8b7b0112317ca0d8a0b0e6a4f6c29a896701b61bc455a4c5f855e4f2ca0b4b5f92961cd404493db0a6a50045af82ed01124f6c29a87350a1a1bc498c4c39a55e24845c1cd8512112d7e61c808927b614d439a848122621bc45f389010f3e202e4908ded121102264b384e7008a1cd406d87d916be252c0448b8327960abc40593629707252c1f3c9650cda43e2044c4e7008a30e439a80db0fb22d7c1f3808896bf259c2dace7312c902262408089238a25dc4c29193128223ec26a8af5252d0f9e273804506560abc9e5855d0ab650b42318e8505c902263788be7090223ec47e890110522ea4461879f1fda022449d8b2113062e0c1518c5b1ae2178c1b7837116be1fba044c6f117ce24043cf88ff112a23ec47e8f9715ea13545d488290de216ac6d48f690af6145c21b84351cbe05b458285b5011224fc2f1866d0fde0aa4743878d0522099c3d7824907cd300e1b68bba96f717e436793210c651f662fc86cf23f91cd661c896e808b036c3ec8ea50fb201142738c3901b61cd41988b7b10ee259c4b2866d1fad2dee61c892112de2224022894b1b2a29961d58be71ada2e8a39acc39008a25bc444873512aa25dc4c29211232626944a08be709aa0a8c47d88f911fe2bd441988951b52145c7b48f67012a024c2ae80e1068e0d2c1b78215042e1ebc3d684310f1920568c888468e6b205406d84e70fb21cd419b804510ef06ec2ad91f50c6a18e439b86d91f15205661c8c828e6b30e42a08c2f0e6a3ecc2a08c390e6a22249b7848117ce182c47d88f9103a20a44198815125625041b68f6b17762af465648158a8230e439a888917ce23e44198481008a20544928d951745205661c85410e6a22245f388fb185e257c26a94328e6b30bc4c6897f135625744d88d9b1b32252449985eb062a0db4417934d0e6a16a42d6886b107e205408d8b43068e174467a47d9808a139c61c887714ca14342ae855b283611341769223010a412c026812921721d945fe86b30fb222246de8b7b180625525bdc88916f6300c6f7892a98074abc3b588fb11f21f744588cc31f752dee489891528124aea3ecc97f1356246c4d8893319861f645b54a65a85630e45328b7b12b9299661c8877008a120453291c512021e7c6308c0317060dac0dd833518bd318661c848114ca471447d88291fda135449b82a3160a50fc4894c5f85d650b42ae4a65931a26ac48d89b11b3625242f58d2690ef011453288770aba156ca16941b06560abc8f38739035a102c304487794ca011443b832b055e15742ad8739285a102c304819105cd21de2738c3914ca464402280db1af222245bd8be710ee23ec00e8829264a3fb412e825918be24fc4888b051305317e5f388fb175223f462f898515960cd46304c5f95ea13548dd4b7b929e469c483893512ae16ac62f8b7a90ef30e48c88d79111212045f388fb11fa24044148af50f3e3a0c1b58fed1706135443b91bba376464ca13d297128121de49f8911232a21da5c1c93b121a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c02947a389aa0a6c18a863f0f46246a31fcaf5105216ac759863f0a2d4bb621a930c97831cec0fd83b312be3bb45d48af525da0adc4b787c11b5230540428bc0a5db257c776893709aa2ea414d8c5b12de16ac1d892848f5300443d4841a9ddb3bb449047a382da2bd441487dd09aa50f40478b9b0a363cf405f85ad0c7e004417f92ed0f453bb63bd896d0766257c39d81fb10de15e478e840f26e619ac26a938b06723bb4a07538b8ef62bd443784d51dda4f5c15b83c9065e30441858085217235fc2cf932a9ddb0e0440e829b1776067c7768634a6e721bc2bc8f1d0702103c4378db50e7607ec26a867b27160ce49b9940f926e0adc1e4830b1822027485c538b8cf62ea4437937327ae37d61979035182207046fa537397522bd4414881d1dc62eec0cf86350bc219243258a5f086a278a6d7c949178307048d24723863e05b42ee872307d60fa41be837f076a4dca2bec4cd0afa175c5e08f40940f38a4017475b8d9213342be8725140e3d021d9c73b03f61d6c9c5892b124a248c49493d3126619b426a8daf0b5621f4a0788931ece0ecaa07c435086e2bd45d48da9159602140e08a21234a24729c5d38b12c905a60b485d8a7174e2c4b04e7188c639c48e8538ba716259a7facff50f154e2e4af875b0e7607ec9c5896f0b561bc443683b2a71719b42f184d515ea2ea452f896f1b52217c5658085086a070451091a5126d48f65578a75247d469615b8b8e9e670a6c1d8831517bd1d6e3bd875a9b872e7c6f84a4985221c9a3adc73b03f61d6c4958925124624a4498826912663ecc495866d0af224b491e84951b860dea3adc77f12da1cec0fd854112be3ccc4c191a509aa0e047d988cf133a3d0460988ed14921d6a7d9d3b31f6529264ce92d511de23c445a889518be29227d9d1cd1c5200bc773cfb3057e040c7734e298202396ca044a4995ea266c8c88a490fde00942d4829f1c513cce4af89670d864e2c7995409805216fca0093aaa71725842bc886f181e13549218db527155006235861e9f671c241168fb30c0a4fd623586b0a76716f478984690e0e27bc2b18e49281a3d161ae86ac8ffb19b42f186490c96230421b87fd109938a628b8dc11d0d230633685e30c9235c421a84188767178c26a866d10fa10dc44988c111f63da41d98f450f6e38a43d54a49933a233c5248cc2a7171b0c336937a9d2f0a6c74b53879c9250329bfcba910520a6c77187ef09be1384743878d0c921bcc3dd536f8dbe4d56472800ca50b0c544148af51dc63dac17d92850a2d4cfe3b6876907461b9c36f4dcb9b96279a999d35513054c6604a91eea59b19ec73d52c38cf629ca684c2a31a113e762bc8a7515163e7478e528783763e3c8df52818d9e4c845bd93050c6d4836505855ca37f081c101827903c546a65058763036e0b8c103820305660a540f14cf382da0c6c58288251e7116d62a98a0b0ebe4a020fdc1fb12d50f9e6f8800c83f701142cf85b50a820f9c39781fb12ee26144aa892b19e623dc4d58c3d199223ec47c88ff15ea20cc44a8da90a2e3da47b3808507f62a544a080931b9246fc4cd4dc98bd23aac3c687ab0fce0dbc6e48c4899e7167c2de85bf005e098c3bd92c313524ccc47688f110de2bd444a8b8d1afe3d9c62f85d70bb200cc265816d19e507ee4a583e70bd6178c022859f0b6a483447b8c3d03f61dfc4b2867b16f646a44c389b1238223ec57a8da9010a2a548df41fb924607ec9e99297125948363bd80450b3e25844af896d20c717bc2f685e306e615e43ab88ed11e221bc57a88951e3a2e346bf85d7006611fc68f482f86564c4a1f3c0450b3e16d41f38977130a255449584d5105e23dc4d58c3d199223ec47c8af51b52021454a9287128120be4bb8955008a167c4c289a725750f9e4a585b512be0f9c4b0882f008a23dc61e8921152a021426a859f0a322bd447d8cc912dd0f9e2da895f105e0f9c49291bf16424eca1f3c5b5008a257c417906307ce46fe19a804511ee19ec0dd8f8f03c607fc7a8829705c6096439b8e7a87cf16d44af882f07ce25ba831c4d50b3e24cc6178d0720c520be3bd882e974324444d9893e9527288450249b397362e84582482f808a16fc2de882f13662a4c49849b3808a16f42df882f13662494549c811005d26ce022859f134f15e426a8a9311da23c44378af50fde225478e8b8d1c1e0aac1548f670bb21e1c0b687c500c520be4b084d527ea1fb4473938683f724cc498857903f520461e791128e6b3e4c35f84548b6b16d44d388110bd626b42f1899f0bc2256414e897b13121354906859f0586150439a836d0b7a16fc833870904c626cc367926524fa447400680311be225148df83a5105e20fc40c87bd195e2eea4d9c959259a26ca417c9f915e63b8c7b58517038e3a1a408c5b512b248342a082c30e6a419c2cf897b1312269c4ac882f09aa0a743f888111afe02149d489170eea49361969138905f0a744a291bf074a20ba705c9a30d9e26c2597cb2f122116d6906859f0a82493439787310b6a25dc4c289551c160db43bd89ab2422332443688fb11f22bd44198da90a2e0d1c1a283fb1b7637240c38d109c1716d44c289770b3e26a496189550e5e2cc44768e0b259a21bc57a8517094a340a967c6cf195a3d3435545b5a59e0b0c2f585e30efe16d433d87d912d1) (q (ReplayFast.packedGroup 6 0x148c23780530036020a8b6c58f14162c945468f59837218e255cc103065e02ac3878053078a0f1c041858f24052a1e2fd85fd001a027c8b647dd818228b403f85fb0bfa003408192470b6e16ec017859f0e6e285c33d8cb306260cbc19c88451f5e3d643ee484594161d8c10f8fc08fbb040c7d78765184a0dac1c986390106067c02980850fba24cc4a4891b17762ae45b547dda4de23ec3ee8a87251a0a6c495892d12060ec4422528d923a2dac4824a87a51a2a1a937cf9724de4b5a946c829216149be7cb8c5925dd2a1e48e89431282241462c8a871761491e294852b170a12e42b15105a4de1d947c0c45f21c501fe0608739057e304450b867b220a14d403f8f892456506c2dd8171248a2a341c98f80a48b18c43b2841f21c548ae2c78a0b151a46de0dc8632a2e71d2c88b51058cf61ce415f82bd182232cc006833900fe36bc2dd8171015e14b42008631151a1d843af8f809b5f14a42958407147f39ac2b14a2d818228fc15888eb0f821ce44728c93001a48ac0818daf152216ec87e802f1dd208b47e0838d0716118c51686aca1fb0f141e3802ea1a314a481f855aa13309f41024dc784be0e826dbc49b085928fe0608dc7147e1dfa5dac76321c6118c7d74a3f818228fc6db86070c0a004c21490990e9600340818a9109a23f345da852d0a523f040af932ca133181c30287371e4600340818a9109a22ed47e08c0d06c631a441e85bb22e607f25dac76321c61d845da507f8e8e445a6dbcdb70e713c8e15b8c11065e2394303800d0e1e040c05583c71522393655b830c9b8f1dfc29a8db70e722394303800d013e040c2968a91088d36de15e82bf001a11ac6db89f30ebe3a026dbc22f26822f625b2c5351b6e029460885b71f9a14b251fca3f0efd2bfe57f924a9103391459a4797874642621bdc4d5173622043f0910484ef393462c40c18e7607ec2a080c105860dec4b889851b8e09dc59089830bc63c8c4c3877b23924f9c947898b16ca1e5c47688ef114213342658c0f118622d420a8aa31b62330c51e845502f24a327d9c1bb23313b7643787ef179713cc15382a51db9296e5e582f8895711542558a5a86f70dec4af4eed8792404a1bdc73b03f6030477682771b8e1dec4b292fd0562259c19a866d12da25a425686e91122317c1bd4e4f854e1e326e3c77f1b8e1cec0fd8e4f0181371e3bf8eed04ee371c304873b03f603041c79191056246640cf81b7141620e491d86b311ee32c44b78f990746491c44e89650c2e19b44b34f9791121dba6d7c103181a36bc2b14a0f89aa283a776c2770e7607ec7768f238ef63eca776c73b03f603046e386050c0e1dfc649c38f19264de40064e4f871e23426e3c73b03f62f440604daf88c60e32516c6e5281a28b2649ca0b10721b5464942779b5e1cec0fd80c11c9e371c776867b04ed3bb60dd80c084ef17f439d81fb018242e408182b123320cd41c58adf0b7a16fc3ba802f06d209dc13f81fe9dab17ec0064e71803600643714dc781821cec6e381fa9c9f0ac4641c5f91905386e1c6801f01f622da6e3c2b1190536be060873b03f6285c3bf4c838cf60cd47c64bc185620e347c882e5037a01cc00f4a1785620e3c3bd8bc11906285c3af858d0b1e282c96492c11f22040c7e087491536087c9228638942f0e3c41c8a8d0db21b6c07d907f153632241148a1707b5320e5e0838f05620cac33d8f8f05c64b2454680fb19112f062fc86cf25922de631b811d0c6528fe2fc86cf147e1d8c5058227249646dc57fc55706c928fe3678dd5045e39c487140c192c203044b34a078bf23b9c43983cd005e1c1c51f48998b5216b43dd879510ca3b1c347868b030e386a439cee70e373c4c503464f9b6a3484707857d853e347a242c56507c60fa41b585d515fe1d921d9c4d505360c5477187ed059a1eec2f685ef1c9d030639d81fb076603045bc895f1782193c39d81fb0dce182c374871b090a24b42fc8ee720ce3b9c3bc83cd147e00ba242c6f30dea15e43738ed510de20a457a8ee31e3a0a6c1c08579062a21cc02d8c830f762144242859f0ef20e8c7b581c708221b2c1c18f0d1e811216707841b090a15f238dc6e90e7607ec373871b125a24742fc8dae8e3715e426a8ed510de3c8c6da8ed515ea1bcc37a86e70e3614642cf9075126d1c6e1c08c2102ce317c0a5889111322a2c3cf871b1e81193e49886e709aa1ba437a86f3135e17e46d7894705360c54327882915ea3b8c87e87ef0c82371c049851a9c170df466e464f926223b43274daf856e0f246f8936e97830ecc060877f16f31dec373860b0dd21bc47cb8e0b0bf21aa48fa8a0c947f4edc2348a3f21a21ac254bd0b918211ea673f82328183030449047a3875a0a441f440c1818223b447d864f16f225ba327c77b12da4bf4598463f9ad6173c12140c19242257c26a8af510de2f0477683b30c161cec0fd80c1067218fc4b785ab1b52145c0428435126e0adc8d2830b03aa07441d183c718221f0492385fb12d2223c0068d3b1ed200c4901829f0aca347c279463f89aa0a6c18a863f12dd03064af8bc11dda2ea457a87dd10de0ecc305873b03f61dfc3d1930d00be0c7c0b68b3716d62a5c0608577010a1ea421a83f51c1e193c2d58daea61b246c4828da9056e0cbc6088085061617ec2fe83c5078e003490181030b1e) (ReplayFast.packedGroup 6 0x2b401791c912ce4bec8f18e490e8e0a5c103819f12ca19b45298af11be93ee62dc921d0e4614ac21e93809dab030403f85b9008a3b546f3877b0cf63a94391801320be3ee401681e322e53ee601783cb1792368413e8fb8a0bf379c0159409283d3b566f3877b0b720f24608932b1da93b264958933126209a44944e4d893a1b8a71ac0a5066239346a84de78bfa40e26d7d34f06cd3316056802e987347ec2b14bf5857a379a181c93f12220c0c4944a3f947e0cbc15b91a50a5e488c18581d10ac60f1c55b810323b928fe19787dd25e91c8e294852b207e28fa181c29b1db1035e598891c80ff1dfc181807f008a167c06b8bf50e4625bc49b8cbb11f623e447f8daf12cd1c8e03f80450b3e0c0c06b872317ea004c25b8c3911d60cd43a391a9237e067c4b7896512ce19b4635889d14da33244a54c6b8bc6294c30c86b3081e4c525fac013252e29945fa4bb992160c6c49c4a658cf60cd4943472381ae0c0c060807f008a16ec2cf8a6518d61c8c217852d015e2ca45dc4c6b99660cd45facc6b198a24043cf8b7d121624e4491894d02da2d0a532c07f252e035c02284b7060603042dd859f187229cc4b78967121225940b6894b19920eac5fa88ff085e225429685d91cd62ca42b285610e721a6c5324c39987231ae4ae8d991d3e25fa61ccb7d12ee24e437893fe96fb30e44a540d780fe0114181859f018214d419c8b03196619ac06b896f24de24dc44488fb12ce2ea45be842f0a5a021454382c312be222493788fb1752316c8c88c0f11f2252c151896912ca2ae645886b5147a294c1088ead108d099650b892281af19ac2a0867f04ca23ac06b896e94cb047498a40d792ce252c66483ab11f6303c4b285e317ea10bc296809f001a035c433426592de259c617894b199223ec47c8901103a20a45d488330f3e24841d586f106da29941a2893716863f5c5dd8c5b062a05ac01d8b5304c90c0e3bf832f0606030403f80450b7616dc2cf8c6b0a6a148c0098e350cd619ec55c8e9591462adc54a4e35805e0754820830e98d70cbc03f8303018201142dd859f25ea32cc3a781d5232225bc335888912ce38fc47d8ba90c9210bc29680ab014a2ae49e582af23e61ce40d6860925ee102c2b04ab9802625bc4b3940326ee25a2181c0c100fe01142dd85b7065e0c0c2919337061a0c3c39b82b905760f64140828927ea0032181c32f018201fc55c80450b6e167c97a874f03aa31ac18188eb055e228c4728e1b81560032181d40312de386c18189769c370c0c9088913125636144aa43038cd61bc42f1876911f6303c5d480d70c9210bc433852d24c20c0c9054c6b814a49342968281051240fc7e686b0957317e436787d9260a283203fc07f0efd28b611983648103158c82f855c80ff28b403f9343010225bc55c80c1126e259c29a8c6b0b3e49bc47d88f911fe36be60788951b5d2ae6516807f01824d0c0408599157136be009919112ca25a44af8f071ece19b435a937726f60cd44904c6b818214d49a1941b0b1a163c5058daf21c601f42178c6a9b5f24dc4b289670cda25a41d8819098d714d400991fb0a5e02bc014815d06ca1df48808c69107a078c3a64ab998220cbc3ee8c6b25ea2ae2635c525081246940e8800c95730cbc3ee8c110a6a004c29780ad005e1154205800d03a241fa22ac55b098a16342694081945a01fc060808108aa2ae42cf85bb015e14b4217872392de222493788fb11fe24045d488950f3e2df45398722970f25dc42f89748e4722248c8872312ce19b43244723933624a448887230c912df68c8866b169719244b34ab98a5636bc73580af0ac61574015905e901f1acc3b0906488ab03046088a2d065e1d3c33587dd25ea11544b747dd856e0f1476444558a5210bc204800d20260e8c4b48967032348145be4081945a01fc8c8833d0182150419c8b030cd62d944b7888901020ac41c788d323ae1ce48cc800d19be01cc0db83ed010a282c70d90a9107211d42cf86b324de1f7447d88f911fa20a445888c312d21a3449b83b10e4e1c9414984a308aa21944078e7d149606141804081945a01fc0608339160625bc5b2859901020644005840919be14a4042859f150f49bc47d88290def24dc1d88ab8839f1d9424f90e283231cdc4b785990c1206440cd86f70b3e16dc2dd926f005e3f3447d852d1052021454381cf141615543b1875f240e39fa0e7c56118d603ec0b780df03f2073c1d189371573285c4904a878b3e49bc47d8829232211342ac87dd06d22114a1283a3142f0c545a54845927e1ad44a146f78a5214ac868844701461d8c01683db06c1020644480c106722c0c5b291910e720af400686f70b3e16ec97a926f11f222c442286b315561d7c3ee896901023a54226868d01be158410481f903de0d6c1454845867244142c78a0b0aaa02040b78a29052a2e1c0fa80de8fbb222493788f911621a2c4b446f7857a0034294852b21a2101c21e80a3005e163450591bb0ebe158c14a835b1c6901fe51680c1142e01fc39b85fb0bfa480c0068a870fba040c4bb897f0dee491c2cf876912021e7c08192470b6e16ec017892312162ae449c884507623ebc654846f06d61b643b2520380fe17f42fd8737142e28b40608535001a480c2c6858f14162c948718a8d1f821d1c1278638a407040c50a8faf0b6e))) (q (ReplayFast.packedGroup 6 0x1156022819d08aa16fc1e691630ef62bb408083cd0b7e00a43d482b10aba319c7248a2c88ab011433c845499a7002c01784450e1a334a22ac19d08aa16f42dc804503ba4bbc004802f0e1a0f2c570827f088a199a0eec603057a00bc8e6870d03b94bbe0ce84550b7a0114017870d24b300343008f7288ab067402292c908aa19e492c52eba6ae05ba22ac045033a4b240038103142a00bc2b1846908b61dec22a52c98796420a92cd259005e0114947c60303a6481a92cc19d008a39a47d4c00d03e22f64841802e83e31c2c21f8660833b01140ce81f10c02180c2ff8fa90202058476a4fa99f52492633c8044a32b20a450b50cd87b61ea27d4c04503e2180c3008737033a3ea425f800d005e173408185270a4236bc029874f05ba04cc19c80829f5301140f885ff0c06180439b819d219a00b4261800d0cce040c7d487a8a19b433455b82890ccd4336866802f0cce0034882c27f15c14336978828315c2003276ac029001a0afc3d44bc7978e1da2768c93b1daa145a550c4bf098619820f8c04515da01143bf92e3232a0674866810102c20034550867903e12a8657f8aa083e31dfc608819d232a43342dd804525c6003439c829917a2167c14384071bbe48ac2b2858d21c63abc104896f18ba07c447c88b11da225a2866c045033a4b8c908800d005e17346fb90cd1e2a44145148365141649248715105808a4b8c2aa8559220a10348cec49b2339492622f8560a42317346fb92228f531ea41b4520584fa09e43315195833a011425f84c31fd540e64948fc1930624fc18b89109d6f26344998949062e246a59bc961166e2422653cfbf12d132963758968910b0034235888497af040c5eb8a1498cf329c2ae4bfb8036329222ace490b3a08cc09b8fc0833b11545fd80450c06180400681030ac612e425e802d005606741ed867903b2199a611c4bd09722e22111c22306cd2fee0ce8455005a00ac9244bd7a74e2f5a22ac4550efd2f669118ab7148a198a22ac04517b217fc22a858d18452f660ce804515da2f62144c2890e29160e34585830ed52f669718679001a1ce43ae835b0b1e158c5ec8407050d287e059817302c51d762ad855d0202488c203800c896b10fc4f24455942a39a4022419d808a48140ce84b508aa4cac9c390471cd21d7464c8a1e8ebb01140ce8455265639a49029047096a4e1c3ae8a1fa07239240068df7081a123c2ce8f5f1e2a08ca3aeca1f1d6e00ba22ac045033a12d4902858d21c61d74221852f17f639a422a475d8b1a1d742ff8c2397ae39a23aec58d15fe1ce45eb82bd1bee19e414344b5942a1574734873918220af46fb91fa833b01140ce87370c02180c00681032656285473f8a0a83e325d44c19195125234840f8419d98464814022819d08aa4cac25a843f25bd157e7c4917c896b481422a8045265600b401592111da6411c2064455808a00b4015858d085a1ce415e82bf1f124f0c21f8ed308a906766119205008a285492c9297001a10a463386dd033a4a3c25a84b9093e0e34468419da40a011461192590dba4a5c2148a15001a3e2494784b50972127c2af80fb003e088c1b0875d03a6067294bc02d00563b4c2ad4c67808a308c50a9205001a10a494b84b50972073c33c8c66a58324a414d893e98cf481c3b08c66a52f2854006928f9476011292cca150e063f4c9c44c2398461dfa143c6650cc20a1c38a52458cf2075c33241dd8cc607740c992ea95ff16348718a0b0b1e27cc1138afea12b0cbc6554c23808a308c2ff8e6917ae163450a4c23808a19e490292450aca163c2c6842d18221ce414c82bd057e0ac40068bd91846282c20385570cc228a438a4c23808a19e430f840d03ae10bc33186e7126e42544af89690bca25bc4b093391845425649489751306268c8ca8d212129491e35a896897b327cc5ec52458cf2285490e855b0aba101c08092238cca3684330521d888a484651d800ca40b48143bf520b897a12e433052078cc613043325205808a19d4901c5f7214a48ac50a800d24761b6c92251e3a87a49628eec56302060d6c8ebd0b90e7146ee79b830a8fbb0cbc3ee4c39987224628d4c5eb0d1945ce22f849ea2030a6c6834dc79ce2371a570c2bf15c141fe88b81e3035e319c832cf51040d417e104828a9f7309740df421f942a08a410f923b0019030615b8c11152e17ec08180c11f5d3c8e2fc82271d161aba060c46f1cfe03023dccb650f7218c276ad347127538a62488a0c9beb4ccc4c24c39922609a44884b658c6a09743184a3f85360c5476b4a1f93ba04049958e5b00192776014802b280126a619c8cb28183006c1d04045818201fc2dc8045147e1dec57889dd2836392401682971daa4ecc9a18b651daa030403f85b9008a1dec4ee93b3147e24dca0d85650cd61d1c90e87231f7226a481f843d066e234c2b18351256d26a62dc921d0a5610bc21e8085256e0e8c50f892b180e26a250fc921053625a418a8a1e96cb00b42dc8ea50e46004c0578a63244644cc2608563001a2f241ad874b0e72065c10249dd818201fc2dc80450ef62bc451f941b1daa00bc1e58ee7179246444b286e70506259c7af866d0b3a123c61c842f0c9222a44b489dd12d92bc60158a1b079a38a49e04a3f818201fc2dc804516ca004c83a86e70ef60f249958ed5065e28fc79190130fba) (q (ReplayFast.packedGroup 6 0xabc1958bfd0bf6003403891e705ca06f431392c7073d0bf600780570e360bf4416874b00b920b61978cb285fb003c02b80c10e36004c06d882d0e96281c00780570e360304416842109f6156c434844d0e72178449082fd11d1281e71081b9040e096431c48e993ce23bc47988b50f3e25a4453c68b19861b9c60f91aa905b036c5db40c1801e1dec1e482b7152e040c9958ac50b7a413c060916926451c6e007853706621d3c98285030a0e01ac54b80db0b7a16fc3ba8553089600bc698923280af003c3bd91c90dba015c29b839b06621d3c490866b023a140c283856500d63d044768ba90e36036c83a90350dce070460a89668e3716f42df87750aa6112c017901303aa003418481058e6e103202bc00f065e017402b907507920adc9a193c124a5015e007877b00ae2484197805d23920414226896713ce23bc45a8cc312d104162ad85630b1632d44749411020901762de85bf0eea00bc0ea830f06120aec4714057801e0abc1958739173e015c0cb800d0816075420292c720ce502c9ac855a80af0cac1578a59114e0c22007c77b12da003c02b85b90ef62bc441685310e4643441cd85651352399402e8ef300aa1c6a416cee717ea20b238dd1c90e35225e1c08a3e8e3724dc49083811e820a6c18a8e1080bb10048ed4057801e01743bd8a0712ce017438d8921126e40b402b82fd8d6e25a202bc96112d20a6c18a83810bd61ba496a888d146a23b44848057103a20a457a87ef011e0b2c7718e6309be05e4743808f19b2278c17e471b87364dba256cc0f15450176007877b00ba12b47738bf50e3620b601787db8b7a1c1c234935f0ac618148e7475b82de04b4862471b80565022256c39b124224dc18a829b07021b748e4853706721d3c08e85030a0e159402a80679c223d0202ec00f0ef6004c02e8ee717ea078c0338ee7126e50f44848961124205b4047829b266e0e8c38d406785624cd419a87392192445c3a393330a0501764b3877b239224dc033943d12420a6c1c0890912c225a44b2816d011e1ba43369337111a1d6c6278c4d075e01742658f60817b06945b64067926e003c99a90c9066a0ac43bd91c9002624244b0896912ca05b418d808f0dd219b425687db115222fc05e8a050e4e01540e0828d0a0a1d1c102400f80ce036c751806727ee019c06d877b16ae256c4a3891913160e940b6831b160a023c44b882d168a1f7c05f800f20824d3a5abc01300ce036c650936f20861de45ab93c10bf21ce480e856325fe1a5c8db4b5780ce036c0098ca120861de49b793fd0026036c490838123c6422401684bd0ab641442b290c9000e2cc40dc81e311e608043cf828d16ae2422844c0db2132368438986210e9609f48c08201249e1412821d1ed2086056497f81b9211217e43698632a113056490980810bf62d92821d1ed07a62adc05d827b0e9608040dc92ff2192479280ec5f901ea03fc745908905813286009806701b632848218779269e47fc01493c124ee476c4a58c2f06e63af447688f3103a1e7c82491e3111a295c02a819f0a0e1d2c88b91bf032e407293bc00900160b0447251ff80ce004c9a7877901b64a8418991ff0ef24d5c9a0802f0aca1c2493b9382a6af36840099315033e080413e802ea69f1de406d8335254200a49e0911711d6078a950c77901b642648ffcf13097a158c65a9050a13300bc6d09098a087328406d83a3208230bc82181590aba15949a088ed11de23cc40e88290f3e41248d5838123c632a41658fc1120a24340d285e30cda099c9bf5043985e47b41d183d3156e02ec13d83130402067c98a8ebd129e24d4483891f011e05b499b504181b60cd405d802902b2445c97f941903c502ee8f683d3156e4102033c77b0b7a16fc3b88067017625b2674c221052a0a2a05dc39b0a6e02ec67485f90e72220c282806b00ea0b04745926499d3252c29b887f126e4a84359802f208649946748605001a43248ff52a190fe451c0708561212e220c30386051f5a413600689cb80d6141a05dc39b12420e0405d8936873714dc7cd8077066e4d7429b8337139604743a740bb8a6e0ce44d4874f0dba04748ea89cb0a0e15944908055147d019e3bd896d129616e43bd859f0b7a16fc3b880bb00ce17e44418739119a05c482686b324ca1aa423185590b7e16f4017930b001a49f41cd804b254141360098909126e3d8c421884110522a2c582902314ca2492033c4e90a8241344ad89471232262c1d2816d160a225c4d98cf3105a0b0c27088950bb2377470c858500ce222e3e6888aa09b4d3c650d04d0d8624444c18b69127d02ee3bd896d0b721dec9ab8c2f129624848f180bb19421adc1d28915130e4fcc0479336a6af4d5c9b7c01314c94d5e8e4896d269f252c75e88f30f3e24dc7b1890896d32da47b15315985e23b4479881d0f3e4c54824489792b6251c48c8931112e262a9a3ce2726721ab29a0cebd1e82247a99cce271f561ac299ac33526694cde17d8aad22514cce7d5811ca62b0e0416540bb929625b449080bb0aca24dc18a9147202e038402a930c8177252c4b6837312424ae4479879f126e2d0c51f83a5180e02ec484530da53e14227b9c6dd02391c163828f72a5ef1c0c9da4fd5888a488a625c1d9065e3f5462552efa416101c911519d808a467408e4c6788d64142516c7050d61) (ReplayFast.packedGroup 6 0x15e02b86290bee1ce460a805d001e156c2ae8051274a4e0c28485030ef2195c613800d0a7a2edc067912e984f002c0c78687092218da314c629023928de2ae9025270603d40f549af8ab600b40148c252705015e007917b00ad26868e48a8b116226847db8c37146e4e4a4d0c9af1f262682328d3a50ef1015e0078783001e30542ad8e27204a157402e8f3f1d6a474c9d2853d0092033c5f2802b0ef200743288057184e11ba60ac5bd182a419c50fc70d03ae198c50f8666982b003c3358c150aca162433b8c4fa39231364b5873d11ae2a2c611c75312d930562de85bf182a00ba60fc6b5190130562de85bf19a601740078c150c0217dc99991d5001a3ef42844c1580ce01748ab82d524f12ede0048421204a0b0216acee10802101c92e8eb480bb0b5402e4b918c0212d4017465987964e7c006461f8c0210342b0865906be0a2a02ec00f0c3e01742fb8de722f61ce415f92c90aba4bec96e405d8c3e01745db811d1c4e2e4436e4bb7801e2edc8bd861f142a4b7a5dbc61f2592003c30084b5005e04048bd855c8c3f017433b861e8ca72a343b28f81039d187e2de805d0c3e47849998e3a8c3f419c00785bf0b7a334c8bd861f001a040c9868fbd0a05187e00783cb22f6409402e81d70e1a12dc33583ed0c0249e420385610f061ce40e78c1105320d7c359828b052a1b8423a896b137a259439e88d7155e13a44908a7b06fe25a465c86c10f5e214420c405d80ba2e7c329861e973f17dc2108b579bce3e1c39c461fa592476c713861e8ca701742de85bf1ade07748f092230c0217dc32991d0968b156c50a887295e318040f8405d80ba4b2403385890aba156c50a8101005e21ce905860325f5134e2df85bd0bee488c8338a4303ae437a02ec06700ba3cfa033c00f0f050176007853d0f0616242de85bf03ba1424035877124b200ba007c00f00ba16e45278e650886110403382fd0bfe1c048b183d7156e404217ed0a308de020400d904a80cf003c2dc8e650882110c57682fd17ae003202ec00f00ba019c2ff870105fa21cc2de85bf09a600bc8f08f151a664ce435548738e021f6e2ff9163147e328c2228fea89a7019c17e800f14221c042ff85bd0b7e220c669850924ba012c9b842fd801e0b565088bf51dce0afc3ed800d20ce5002033c05d001e0bf403385f70cea1ce426982d5084221cc51f808100a24872439c5bd0b7e3f5216acb650c6a432416a818f0a12012c16044d3801e17dc39c867515da1dec5e882bf001a10845b28631219240b42848e7100f5019e439806705fa017400784d323b6002400586010e720cd416044d385fa019c4398e27001e16f42df91e10ca6134a439c0671c4e0bf4007874910e64b248ed861f8c0207c430f487385fa019c3a4800f15da389c2de85bf23c2194c7d791112445194e2c385891f5a1b7408e922280cf0bf419c88730a0e019c17e805d001e194c51f8af1227e3764004808095e30b5c03888258e7245f4888465390e60bf400785bd0b7e19e419a913f0ee2002401784451df1019e17e83390ca621cc281850700aa159479f91c905fa0c4c02e8335227e4cac1d18067128e262c48c8931062e20949cc4a9f82d60f92033c93700ce2482439c74b05f9194e17e874b0672140c19a913f0eea4e7a1c5c2b11c4a0e2c127836685fb003c17e86530bee19d470384210e7213ec8b48051001a065490391e10cc9194e17e800f1c4e194c27d8ddf0ab616f443946538e9e1dec7b942fd801e194c17e85f70cea2d9431890c90ef61424371849124b90bf6329805d05fa1dec4b68a9f0aca142402a893712c22424679894a953f2a7c479879f126e24247b1894a95471de40ac80810ac62a5e20388da947f1c2c8574a1f8c021112471c6010e71194e329800f0b7a16fc439c67917e61dc401781d72022199c3008ee08ca7017417e80130ca6003c96486790ef6445c0e988e3001a21cc30081f10b161d72471c009057e040c9d580b5142a13f40294873801a18047d483cd0202287a329cbf3001d019e14d838100cd01760078a0700ba17fc3808df118220034235886321921dec44d8f2c80bb0cbc02e44d38e96467a02ec00f140e0bf400984d30bee19d46008df100b9134e00782fd09a6194c71390f910e613ec8b4855b1bbe27bc79b874723c2488c3ba8d2a90e71d3c7098f728ca7003c17e84d30026194c43985bd0b7e1d1c3ba8771005e07846df92d090e7003c5b7874711d1194e007874f0a0e21cc32985bd0b7e238c74a913e940f0ae48be40c181824142474c1d9222d21ce007874f118a141c329913f055e502c38dd17d0019194e15d8df1008e194c18644d38792304415b86030616443479b87a885fb003c29b8bf281833b4c611800c80af2dbc3858657225e00ba007c0570b723994298800f27ee0f246088409256d015e3bd896d001e0cbc060871b0026003c02b85f91be24ef46f4800f0cf6017602e8a0708420032060c00f065e015c17e800f00ba015c007877b01820bf4439874f11d237a426982af23424d52474d1db09f63f4a269c00f0ef6030417e887300263184710801d0032134ca098449192e41cc95088691c060032439c05d01b50bf63bd800f018214dc198874f01b616f42df87750ee221fc017919f03aa33a486440c1879221ca02bc00f0ef6015c0608de505fa)))) (q (q (ReplayFast.packedGroup 6 0x16fc2de85b90b3e015c007887308c6220c29e8f3f1c2621fc2fc8dd50c5204cc32c488380ba003c02b859f0b7216f42df87710f7221cc231846b0b12259c4418e270bf2375436786290c661ce41b59265033e003415d8937124219c462248839d6a01ac03a89f3003e360400648738b12467c29e84e90172259c4b08921129600bc33889c706420db414e826311aa237c6b68a2315e6225470c8dc100ca1f143db86f3086e38ca3dccee720cd1df60db82008ebb0ebc4f1405d80ba003c4b54651836e389202ec00f22f601722c3c92b174625520d9c5fd036618ca0eec66f12c9033e066820080bb194402b805d0ab640fc2ae800f019e43442978533009a055c0178e6b25f63b4c25e88690f0641d45138e2727e1033e0078783001e194402e855d01c2156c02b80cf01b607742c39271184a100c246802b0ef20e8c1e988690e723eac9928b150e2319c44b34659951a007c3b2825b0c65077671381dc819f017400786510aba156c02b8a1501f6040476990850cb21c441a887390eca3eac54690251d6a3cfc33e86091bb2065c06780cd222d1c461b090e308b600ba32cc35714621d92329c3cb0ef119460078783005a134402e855b184a00a42ae8057001e3ad479f9383024e01241e5821f1f3201ec06780cd0ca2194c54690b9001a06bc31b4651879600a4016867d21321de22c3c5090a06497429e807500d642e43dc42d596e208a651290ca83370af40178229239a0d8202ec00f00ae01740cd85652192161c2c482d50ca243e44b592b313921d0449b8321037248dc490465192d64acc39e87410cd60c4c5b281b90e6e18e47c5832113890b560cd8555219216f416a91cd0ef90b5602b85b90b7a112c02e819b0aa634c42df8659005d07ae1998f8c8337019c007896b001e16e402e819b22ae14f40f591690846108416a93fb264a003407c8a8c85ab003c2dc805d0336455c29e81eb08421dc43ba85bf0b7a0b54006802f144e37940ca8199137a0a2c146894b126e1d041d288e10f3e465a16ac00f0b7201740cd91570a7a07ac8b480e108461dc43ba85bf0b7a03e40178a8d003e1d941b5825104ae0a2c16a894a89a7271c4b342d592420a74190874111ae20cc1a383a503aa24da0f5d0250a1201d403590b903d5066e033805d096e16e40078de7033635bc21091d083371424281853d00ea01ac329800c80bb015c00789bb033601742df8057001e134c20791690c4226ec8c882d48c4332d47a793e91981134e02e85b9001e0776812896b12964e34490405d801e015c4dd805d033715942c48c4e80bb003c02b8f771376017439b90670336103c202860904520d841b581dd12da1c4439e89db11ad077600780571eee017439b906703361014304822906c20dac0cb8fad08ea45a420789bb0b7216fc2de859f09d23e643b8896b25f21cf414688d711aa238493d8aaf15e61e7c9399179126e461414d8c4507d6288c02a8dc10232141429e80b900ca1f2c3c981a712c9066e02b805d001e3ddc2dc85090a06015429e80cf019a140c29e91370e6e0c2c4b590250e6e26ec33e873d126e26f446b881b12420a6c16682cf06d6067c1b0819b237d01767bb8771001e015c4dd919100ba103c0ee82d5a39225ac39e88d7155e466a0eec05d22d203ec6b78faf081e003c02b89bb0e724214870835f20ce107435986e104b20a2c0e0896b23221cf446b88dd155e22b430a899b140a267202ec00f0f06015c2dc85bd0896003c39c8eb51e7e4d0c29e908500ea419c206855908be28a400f405780ae01740ee85b905aa2edc8b185ff13e215749d281590c522f6216ac05d00ae16e48b1888503bb1c042ff85b925924d7c50d802e80bb07742fb80570b720b5402e84d3219216243108a3716ca428c27d852a8c43015c0ee82d50e1601742dc84d30b12003c86485650bee19ac3148655205e14bc2ab910b0c4206f431b86b31899134e2fb87390ab615749388c2700a24e0c6fb92a285ab077402b805d176e2f242fb87390b72156c2ae89af274a0564028802f0c5221ca02ec00f0f06162402e40c18b7200b42218a3f224203020eecbb705aa077402b85b90ab6157471393831ef6055c7348a7f0a56110400685330d0e007439c82b31c410b560ee805705aa16e464084d315e2476c9f8806689a716e4640800f005e1e0c2c489ae83bb015c16a85b9001e134c3858bd71cd245ec2ae875d02020772269c5b92592003c50d8783005e16245a242d5801e45ec02b85b90ab61574713805d05aa195495191d285ab16e4328405d8b7215742ad92c9142a040476992de80af0b545db805700ba134c8b18ca30e0217fc4f893a5088a18a433044d380ae284438085ff0b7a16fc44184d3119a11148c586290096142216ac05700ba0b548b188859946476c8b18bb727490b562de85bf19a6015c2ff87011106419c02e9279088a0b54004846b110a158400d8cc085ab111420082d51e7d015e02b8066946f17dc9058c250c6239c43dc405797ca17dc02b8c1500ba003c2c4855b146e482c6124c97a1ee1d025f2cbb717c932060158aa2986f1de461b83cf03b200bc25c8666986f0f4c51f8a1e97cb017460a8057001e156c71390250f06156c713855d1d6a4fc45f2804900560074237800b0c02101c39c89ed0581015e02b8bb78b12019a32bc73d12d5) (q (ReplayFast.packedGroup 6 0x40343258d7125da3d9c14988bb26a10cee39e88df11aa2bcc46e88ad11ae206c53a8aaf23220cec4bc8987133a26944ab82371bf20c841b6829d0dfa288a19dc73d11aa27e446e88ad1186464411a833b13064e544a9433b8e7a237445688d7103629d455788d5113e2d6c360833b129e4c7c14e83211ab10cee0d28af309aa35fc74d9243269a35ac4fe89550ffe024c0e58a04852b098c1e582198e7a237c44a88d515e6237445688c311ae2abc8c88219124624b424a9425125624a4492900d0c9635c49768e331ece10dc6bf82931ec222ec3d5828b81221e1a10cc73d11aa2bcc46b8a75155e08644bc8987133a26946fc84d51c0a35fc90a843719fe10d43d587ad01220f743c342198e7a235457989f911ba22b446182350432260c4cd8e051afe281421b8435010a28840e08c17127d086639e88df112a237445688d7155e2d6c36086bf082a06844c293e7177a307c7b384cb0f56215421c41a1913e069439e88d7155e1ad435f86c116b60cf446a8af3116229d47028d7f263e37e44fe87ab0122201442e8d9104321bb40d0423592e225d44bb8321113e3dbc37481a50ff908765ce8b18831327f444f40cf801e16e40c480cf03f61c444a5873d11aa25a44b385eb272d033e00785b90b7a033c2b2821d0b7a16e433b8a1e843b25ac0fb866b143d07de452896912be259491785e512421cf446b8a7512ca2c5c74d8960819f1e0c0e78775019d073e2de85b9143d033e33b85bd0b7216fc669870d0312003c0eb81cf019e075c39c8e690c021d9461f846f0ac203e41cc829521a5033e0eb870d0b3e1acc5558155019e0a2c1298234819f19ac29c81f703f244347cf80cf125e25644c4897b128a2e5448b40cf985e1cf44de88d711aa2abc53a89f915e6033c1ce8969124232e41b68fed144613c459b41cf8e6e19a422284070012158495f8f4f27d106263b8818883431a3c43f8cb883130f2c00785b90b3e1e0c1bd821d0312040c15f8ae11f5e36bc104844d06d61ce42f0896b0e2206820c4c3cb0f060dec10e8189039e0cea1bdca0b0aaa28a20e7c5b9043a16f422583cb0f06062425b800f0b7e167c2a085e10e6e42e44b589bb0e7a235c46e88d511be2abc4588af3112a24844b4896512ce257c7b3837b21c61d8421681cf22e61564517800c885b1014214437b8d821afc3d5885d100a0cf43b2819b0d6600343dc861726f60fb40d2896109b612ac5db433b8f060cec2b0929f0e7211341e58a290b72003c131859f05320af415b800d08be438c00f90e50dc20d9408786b30c6a08244b5819f137a24dc3a088d711aa237c40d88b113f22bcc44a892112d20b2c167868f06fa01549f3813912be3b8c0b284d51bba31043d6433b8b7216f42258783001e156407d8739057a0d540068765081a2a346db421d8b7a16e450f81898f0616fc2de85b90312334c15e8a270cf906261e587510cd612dc00785b90b3e15040c4811d21ca007423a849f22e611342ac800d07720afc104883d04fe36bc1b587390bc208744b581a18e7a235c46a88b115e624844b4832112be06840428d7f27ce1a4a0d0c053188a01540d08936843b17842fb81bf12d60afc39e88d515e60874188808512be35fc4b0421d8e7a235c55788d515e600c419d89bd01720dec10e805500a6021421684f11afe4612216c11f00ca222c2c2421d8e7a235c40d842d0af608744908a2305a61ccc96089fd10e110b649181a112710dee39e88df112a235c45885d712d21a4438c8692843b509442281a18536288a0c4c3cb0ec206240818c9083130f2c3b0800f001a0624546821d0cfa0074514825917ca10b42ac861e83130fb4359866b0796003c2dc82630b3e2aac07d861d0ac20d8c5628365089a101c14c820904fe19a44b5873d126e26f446b88d511be29d440d88b113f22bcc44a892112d21a3c9f38ee312be13546bf84b113be0dec0498d6b0f120df42f981a11e1606221bdcb8d00aa3a4c09c421d8cd616e40078539079616fc2cf8a8d003e19f410e849b1cd23044412840d016e187c21781f703f225ac8d7873d11aa2bcc768892112be25841bd8908994300a401691630bfe2f62640cc270ac531ae1198682989f0f343bc4c4d855e31120edc3cf03b60ae418840cf819e24a2114c2290e79302636185e3181131161e79142984f12e4203808080af4f0402b4c15836a3df25f2c3cb2691087e10f8efa976f1ba413382190d1d2c561e681011cfd28c6960893f1336424437492ec944b05b418d8f3893b717dc39c49af879e0c4243fc4a91d8d02f62f280bd2699120e241847d0bad095e12b825b040d1ee630a8ef91375033e49f92ad1f81019e61f876480bb1ba45028727048241ba02bc1590ef1003e067887f00ba003c02b80db11d6019c2c48b230f71233607f8562910b3f4c2ae844702ae298a067c87f00ce015c00780db00ba16242ae855b0f72118c07a8b2301fe007c4f986070eca06cc12b825b1c4e1ce42848503032a033c03d487f80ba003c87f80670b121b5c97447b98b124fc47e991db08464f74656400f801e1ee44b5487386f23c341c147b9801e1e0c2c484b7001e16e402b805d0ee21ee44399025081e21fc4dd8e2712ce49748cf853d0e7a235c5578965099e31ac359819f0d521cdc813488386520c2a43fc62916f521ce02e87b90b12) (ReplayFast.packedGroup 6 0x18140068ee703f61cf446a8af30e6e12bc2cf8d7f010a3112257c00f0b72033c77381fb0e7a235457988df112a23843cf89f911ae20cc40d84af12c2003c2cf85b904c6033c77381fb104a00c438484d51afe02147b385bd0b6a15642dfc437086a424c49b45598b3e2504a1383a5054601a402980e10ab203e44f987650d5a0dac10483428b7b35fc61789bd0b7a10dc21a90930c3d16f64a0892b074a025443f8c32895f003c2cf85b9019e3b9c0fd873d11aa2bcc7028960843b033c77385b9001e1ee40fd87090b7e16f410e866b13761b3c5bd8cad24ca49f488e89c5033e282c00687391baa37c414c836b137a29f210ec51d0f72087406784af17fa003c2cf8ee70b7207ec39e88df112a23843cf88dd115a235c40d8aaf04c6228c445842f079e1cf446f889511c21e7c46a8af31afe02140ed88c1086e24bc4ac8313227125667b382ed04c626246be89589313277c61088d902da15dc6b58f6106de0faa4acc085011a4934481492f89aa1cf446a8af3006237040068b0b081e219a460c73d11aa2bcc6bf808512564ea4926891291471cf446f889511c21e7c46a8af311ba22b446b881b155e3814445c985124a3d9c190836d053a2cfc6be8a23033e016c43889830d9e32b4314863690e3178c693421d819e003c2dc87b90a3a12bc2da8bfd0b3e3b9c0fd873d11be225446a8af311ae29d455791a712aa253c10e891f0a323d9c21a808503b621c44a985e3242a33fc78d87ab007a3caa438c6cf045e0f9a257c8710b722584217800f0b3e16e413180cf1dce07ec39e88d515e62094470879f13f2235c40d8aaf0e1212bc21b84352126187c94085b5127e4f542f186b30c2a103c433915c8c3f35fc61789bd123a0db450182cd1afa370461044af8e7a237c44a859f1ece23545798d7f11ae23843cf89f910361c241318941063a0e941518ceb0126025443f892b0b6a4f54359861f099612bc533487f86da1ef47858b591b1d21c6007859f0b72098c0678ee703f61cf446a8af311be225441288e10f3e27e446e88ad11ae206c5578e051da2261418e83a5054633ac17d8f67038e21c449292811306178c324887f0b6a3f1a43fca53099e2d4c241928a90e30a8c1d2831d06da2eec1668d7d0f7a00cc6c78caf0de61922412d1a712aa253c49a85170a320c7404980951d0e17bc15290ce8ff724e4944831d05461d1446a89f915e633ac17d81c7012602547438e330a2e1bcc26f90928f7325ac06785ff0ff61ee439e47fb8a3a16e44b080cf11aa2bcc2ff859f1c0a10bc93c47b98cd61c1228ec00f12bd10b646a8af30a2e137c397851d11be22544fc88d7155e1854216848310a61062278d063134d08764ac91a7129e247c10e8516819f003c06785b90b7a073c02244db86560abc88641cf8cf2287a067c96b0b7225840e78711019e136c30581cf0586003c131859f09e225e439e89a509aa235446f8af3112a14647028f67010a10dc21a86fd189a250a37ec73d11be225446a8af31736025404989df0f8e213c0318b0b0906106a278c1cf019e167c278875d26361bf23aec4d50e7a23545798519010a313237ec1cf09e2167c39e88d515e62374456861c8d2710d437484d50e7a235c46e88c3108e0aac15487871d0e1f14426808d00c63654585461f89aa1cf446a8af30a32024c04a8b9b1c0a277c3dd87c710b2018c21d8e0f1615187626a8e050a3224dc4b38a5f27622812278c1cf019e003c2cf89770dd2187421b84350e7a237446a88ad13f22bcc50281c10c3e14640428a2109e224e230fc4e1102224e2270c4e10e660c743ae8bde8c3b38cc87644db8b72073c007859f13761cf446b88dd11be2abc46188ad112a136c4c28971130e4f9c4c191851ece2ef460f8d710d6a1054265872708720a4c89341a3886a02540498def1d0e1b1c0d18b1689e30abc4d744db839e26ec007859f073b098c1ce44ab9162136c42382ab05460aa4002894110ca12ac66144db92aa24d452f8a92896f1cf446e88ad1186235c557897912ee25d435a889f16b61ba450288c10e4e22ec42982930ff50e7639e88df112a235457988dd115a230c46b8aaf232225944b3896912be13547028d7f1ece1afc52f84350d6a1ba450287271176288414989fa839f25ac1ce866b039d0e764b480cf073a1c342dc873d11aa27e425b84f1129e18742fb8c010e7224ec14c831d074a136a30ec73d11c21e7c46a89f911ae0b0c4c18d870d6a227c2c2893b079e446a2c2caaf063a0a8c1d2884705f22d4c45d8eac89e3033c1ce84b70e7a2354579859f1c0a10bc0f085f724f1078639e88d515e635fc04284d512961cf446b89650bca211c151893703c2228a25bc00f0b3e16e439e88d513f225c44a684b712ea17dc007894d0e1a300439c893925120a6418e84db85f2070486f44b78e7a237c44a88d515e627e446b8aaf0c761ad45ad84831c1e1064426885309b610b425b83cf1271136e42a88d515e6235c45885190a3a2db421d82170dda12a434744b7810a10b449c82af24a110b618e82a3074a024c17c88bb00090e761e582b10f062a6c081882486f710d421b84d5062a39e40e38ee3109a3a1c6ca8d8a86770adc39c90b9220a0c4214ac26313760a5439e88df112a237445688c311ae2abc46a91910676248c4968495284a247c4958929124a))) (q (ReplayFast.packedGroup 6 0x5600a878283c31cf446b8a75155e26944cd892b0b7a068200ac1e1019e0cec06d801503f616fe014802d0e1217e43678c8f24fa4474948920c83f7003c28681e10a3a0cec0fd80150c16033c06d826312ce271c33888d71036252c25585bf033e06ec11b45bf8a3a00b40678cf5081e309463b8fe2895713544e388d515e6237c44a88dd115a230c33885eb0dd243a45de8a5f25da187428c8f670d25068e46a89f911ae0c741d282a318660bec42380930be217cc5a840158a82098c007850d03c2147419d80cf03f626ec0d1870927ca19fc4b3873d11aa235c4fc88df095616b42d487950f7621942878937000716a41d2909300060052287ca7509aa14344a989350bc633fc18e93cf1e0e11661528f711d0e105422c44ab84c6003c28681e10a3a07ec067870927ca135439e88d515e627e428b85bf10490ece44589de852b26f461784d512aa250449583a518663b8c1b68d771506005443f8516834707848c8800f0a1a147426a833b03f626ec39e88d515e6237445688d714ea098c014802d019e15041d98a5f0956255c4ce8cff052a068c2d689df0a1e4f946e18da1079e18fe1578309278a0c42287d3eb12860e9443841a38586135446a8af311be22541318029005a14647b381a3010a250c9f283cf055e42d214ac4d50a1a26ec39e88dd115a464446a8af314be235c53a8aaf04c6256414a44ab8a3a1354007850d03c20cec0fd89bb0e7a2374456919111aa2bcc2a080cf0766297c46b88c3155e098c502863f058612ac2d680270f2a1fe440188650a1e254c9f686b5117601740e544ab8e7a23744568bbd086a28148c888d711aa2bcc4fc8aaf09aa14643ae84e1108a24fc30a86bf095518fe28689bb0e7a237445684d5232223545798a5f11ae098c14a85ad0f2a277c432850f12a648f448f43b3a322135439e88d511ae22c45578263134a25544cd8b5b269a1ad440a892b05460aac4a093e50eba1b9c44c433b867625aa1cec2b1071e087a19dc1e10e220e74067865305061b9c28e81e10676259c39e88d511ae29d446e88ad10360f2c7cc8ee70a1a098c014802d0c7e24b42d685a91bf22624496832112860ecc62d837d1b1d18fe39e88dd118622b497684d511aa2bcc30582630bd6297c30ec5ad0f2a277c4298d950c7e3f8a19dc1e10a3a135439e88d515e627e446e88ad073a0f2c067865305063e643738ee704c6146428b80850676259c30e8943125a3b8c62d91ee8c3b147439e81e109aa0f2c46e88ad11aa2bcc28c839d010a0cec4b385eb0c390e7628e83cb1dce135428681e1001e098c014802d1376464439e88d711ba23545578a75115a2bcc46086e705063e641ce85bd14be256428a8989856e49ec1b4495989aa267449685ad247e277a28ad1910e7a237445688d7155e29d426a88d515e616f4325864914be16b44de84d50e7a235c53a8aaf004e277c3dd87f90a2a24fc91f891c8a2b1cf446e88c30a2a22b497684d511aa235c53a89f918b63dc4497837b125124be39e88e10f3e237446188d714ea2abc44f923f1af206a22dec9a513361afc2de48c187961ff60678778876727e44a183b3125916f64d2899b125616b42d486c11bf21eb22dcc31d0e8a237446a88ad13f24bb4849450f8dd21cf446b88dd116222b45de92ed0a1e2d2442382172651087e10f8be5141508a64bb89790dd225ec4e089750e7a12dc44f86b511ba23540d28229118622b44fc87fc89c310d421b84e1144214620f0c70d019e420c1428029259216d42dc81e10b7a25aa438c4d511ae238453a879f19fe222a2dec5a90b5a00b4286870d050a16f426a83cf0746098c2a088710062005449a893f13be19cc39e88d711c229d43cf8cff11160c4c4de90f7056a01a450882e7200e250a445c11b114500562d485ad09aa0c743a088d711aa238453a883313f21e7c08d87b113be1edc3f480ef11160a8c675823b160a00543d5423b86de0f8c11d8342802b1ec43e5874111ae206c53a80150aee33f4208806302ee2cfa451cf610f160dbc1f1488b8e8223843cf88dd1186235c53a89530ce633fc6d5878b1af21b1c58b4871805a14340148cd300191ee61b7878a8b6b0024300861f0cd107862dc850d019e420c1e782850e1a4b2401685b5001216f44b584d50e1a1ee449a893f0ce61cf446a8af31c0a10bc7a4921f12864d340f0891c8f731c3418e874111aa2bcc702842f1e92487c18e8a3312951c162ff86ab0dfb42ac3af93088c3f101c82845b98a1a033c84183cf05020a141d1870d2592003c131802d12f6253449c82a3063a16d400480310b7a25d43a085b911ae23542d685a913f2277c17d8dab243116f62fb90ea8b730c74151860b0ce6274446b88d513f20bec2dc842d085e144c7a4921f108d16e635986b51b1225e22dac50d0e1a420c1428e690cd24b24014802d20a208762038444819f419c067821d001e01142acc5ff0cf21c120d1c9c711aa2bcc702843509aa2374456867114be35fc0d186fc895f135446b88d5108e2bcc2f78e05263235fa10ec783019e003c2dc87b90a3a087439b85f91376181c302800d095e0f3c2cf8ee703f61cf446f889511c21e7c46e88ad11ae206c557803104c615644c2894f13063d9c2da9113124916d614e8321167e35f44384559819e003c2dc87b90a3a08742fc89bb0c0e) (q (ReplayFast.packedGroup 6 0x24fa0e7c937005e04ec0e783a51295073e0e780d3124225a44de874111ae206c6178d7511c21e7c3de883312960a0c99e836d167e0a441a282cd19ba085c02d8d8f01de1bb43f38c1f1dd5073e4de8c2f0e8223544fc8971129a25e4944893912ea248c5828ef505f619cc44f836d017a024c69b8a228177033c00a80bb20ea0adc385802f02022c5490640bb819e003c0e780ba843705b448441cf8cee480a0c4c6b90d760e22071c70b005d02ee05d896b12ca003c06780d301c60e8c4af873d11ae23843cf8a75137a073c0188a150312159445241cf879a033c00a802f031f073c15e818f001902ee05d801501c60f3401780d3019e2bc4947800d168a2b7c081858d036e3e4410f838a8177003c29c80e3079a005433580bb05620e3c10d836719623c0c171821f80aa0ccc32b88df0fbe258449b8a251211086e15880fb020605bc8c481f303ea0b947cf942c83ef3c0c17180550666289448540bb801e005406780e30cd607dc2ae8565017506264b089691242046c0c441f7879a040c1ad802f039f1c6c0c7c00f252e483c5c8412387ba106a071c0cf0ef21c2c00a80e31bce17dc01781011daa15742b1864108061d7c3b18637049e0d92071c0cf002a003c01781010aba2a6c2b280bb01a716144b540bb83ee25aa00ac0cf001e0054022845521061c34140877b01a602ec2ff8ca123861ac433a8747270e1244372852b0aba006482540bb802a033c069800f008a00a4386845521060a142da83cf005a0bf429587470a6a1d2c00980ba81a7003c00a8045005a073a00ac96b0f061a4c067802d043e038c38493e50246036c2df89bb002a2f241d18ca30c3e034c10d839d001e3f349ed853f013e298a069c0cf0e122f24651828104f60a141d180db0b7e4f94014802d0c0e499485586b3021e1ce44758299137a1cfc46a88e113f21e7c06989bd0e7e235c40d88d513f22abc0c7891d127e0db475d937a831f00b42c340d3831e0a644a091ab05f6441c0ff808501a614aa349c21f1295194e0db82e88c3f003c4a6893905460c7490488d513f2161e17d808516c1129e34d8dfe873b1c243bc82810dfa470a10dc02918ce0032091c0cf01c61c249f2867f043e098c00790830bfe32841d18281194642ac355866b0e0a0034087858f0d6605d439c88eb0aba0a6407089bd0e7a235c470879f11be225446e88c31066252c4af823b12420db46be83431b1e337410d84a7101a175c2bb87b281c700b401480cf043e005407183cf27ca36848439051184a0e7406d858711ae237446f8123103622b43ef8957134a19c430f8cf521722ff40cf82368c3f26949f286e7079e003c8c88649085e298c04280a522263eea2c3c73d138e1d044dd936709df42e45fe4123805a00a4067821f002a038c1e793e51b42421c8288c25089a1b9c1ce80db001e235c46e88ad024617ac3388649085e13ae5318529014a14fa091c8b1103625547c9899b21722ff431a8d531255038e10f8015019e0e74014802d01c6255c4d293eb12860a8c4e383a511aa27e417d808514c6187c22340e3873a038c4e490a081c7087c00a80cf073a038c4dd867112aa4b2c2c340e391ba22b446b88b1019e00b406d802901c6048c2778587177a10bc58e8a63089a3094275458791aa27e446b8833005200b44a082a3063a0bec0428a630c3e020407091810b0e0d1c8b0836b0e6e2f6a30fc0090c3d13be46e88ad12aa24d45de831d085e194c5318299170a475a091c8dd115a235c45880db005200b41d1877902464b2c5de842f163a298c226927109d72e1485c8b131985048e06d8029005a1a4c4aa40e391ba22b4067802d0eba036c13180290a8246444a5881517920e8c142827b01c62ef42178a630a522e1405780c701920812071c8e10f3e23544fc88d7155e25044cd882505460c74783889f1ede1afc376884705f22d4c0bb841509de13ac6b3878d0f56038c0b5837102452056067802d0eba252c8c888dd115a036c01485410dce20544128693977a10bc5318529170a1a4c057482591aa27e446b88b1155e25044cd82a3063a3c1c44f8c1f1ede1afc7c982f902ee132c20a8cfa902b237445688d711624b2c5de842f163a11346618f93255a21123aec00f12ee253494489c112720a8c18e87450ca7237446a88ad13f22ef417d842f20290e7610f8029005a033c00790830e1a0e8c1e782850b6a020486f895f12d216141ce873c8b0b19cc4b2439d91ae252c470879f11aa27e40708283058624dc4b285e50d6a161444f4283937a1d0446b883317ee252a13ec5eb07f109860ff82010666004a10fc7830796033c9648ee7067a098c014802d001e0e7428e865304c20bb483a82b70dce3684141821f06d240d41888ae10ec60e4c1c88313010a42a400681750e82235c46e88df155e29d445888ad0fbe463c39c80a50ab6379c2f08fbb089a26ec32581cb0ffe369c403827d16d648fc488427d918624a4a12900d05262eda130c653019e0e741e58ee7005a26f43a088dd115a00545e48bd7050609f43ae8de7001a19041c886db04c11d761e58bc90dce00b40678ee717ae4b240149191137619242178a630a5202bc33e8693818e032484c4015802a2582329c0cf2592259a320ca0b247516f62d486710bda17bc3c480931d9a190430e433b8c3a13820fdc5ad1d89) (ReplayFast.packedGroup 6 0x6ec46f8f0305c61f7c02a8333144a244a0a5c091017606841c782b11386003c3a288d711ba22b446a8af311be1f7c0fb84d511c21e7c4fc88c314ea182c161833d0ea21d9c17f86e90bd64bb452f81e10296046c1428021156a062411442858e8a235c53a88e10f3e046c46e88c311be225430e833b02ce0a1219dcddd07d20a4c6bd42ff871e0ac44e1800f0e8a235c46e88d515e6237c3ef81f709aa23843cf88c314ea0b0c19e8751002a033c4a0851303f6128417f833b023608a435c86bb07123d841f1433b871e0ac41d1837b1536043c08181bb23110bfe26a874511aa2bcc0fd89f9071e0ac416180cf0dce1bbc4ef87bb0f8e20043bc83a3043207340dd82a505c6284c199891284331d1446b8a7511c21e7c08d84d511aa2bcc0fd89f911ba230c17c82ff054e3dc4047806319fa2c2c2b285771c1e3f1c7b085cf0e5907de1c782b1127206ec0fb41a1812202ec00782c3096e46441c782b1043212840d0831d137e2114802893e83431cf446b88d515e627e446e88ad11862abc8c882c303421ba450281e1108a24fc5c582670e4e22ec149907683c31ba450292ed177a13540fd8c5b039213844ef81e10c3906862a0838f05621d444cd889f0342067c1d18f031536049c081918884330054067851283c31fd4497409181761c4405d89bd019e1d0446e88ad11aa27e40f0851d15e6235c53a860b11860cf400a87670a26128410c83e1012224ac48e8bbd25da28140e4833a81231d0446b8a7511c21e7c08d88dd1186128446a8af313f222b440d847f128217ac976809104521ae435d8f611bde12146c640918e82235c53a88e10f3e046c25084d511be225446a8af3004216b40b38c5f1afe37741f4856501220a4c50a8da302ea4bea23fc11b09aa07ec14d8f6b04521ef435c878b1ec2005c4ef872b07d2121442981c30ba613e47078d9487c313540a581fb06f615ec9218b8d1256016497689e31409052e4a092ed140a09bc30e8d7f02960f0a1bdc4d503f60eb4142c9df04521ae469742298e4e1c9423f8f608433033c00a80bb137a1d0446b8a7511ba230c46a89f90a3a144c25088e10f3e237c44a881b0dce1ba4377849512820a6c7718df913be1eec40082190ef20e8c7b587bd039a35ac66e8f0b0bbe0f8439642198d02433a0f0c00f137a1d0446e88ad017626ec114800f137a1d0446a854113f2237445688c311ae29d43a88015019e144c25082850746078410c899b127e4b044948bbd25da28141d68a2106f508664de874111ba230c35a87270522145410c41e184e61ba40f042858e8223544fc88dd115a28c40d0c74111c21e7c46b8a7502362abc19e889f0d7e0a145a980210b5a06846bd45138e26313c0174229937625dc49c897504521ba40e7c1c91ff502ee05d896a817b0abc30f40bb817a02ec60081ce846f274c0ec80c3226a290a05dc0bd039e02ec06780150a2600bc38580c383b2437a05ec1cf002a033c05e8325064208dc1e88921018600ba11bc7790e1600bc88d8587120502f600781cf0176033c00a85410e82235c46e8aaf14ea230c11b802f02760f443bc86e70b0a02f42df85b48c3f028444145bf8e8204ec46b88b10b7e19cc7b78c1f1f2628f42658ec7042a36b22dfc3d10e82235c40d85bf223624a22dfc29d06da161c59745b5930e16d488d892c8b6b4ea448a858783b244d205ec74111ba230c46b88b112f225d405e86731ede0e9c7c98c1f1ae20fc42658d568b0b25348d3895712a619cc35a86bf183e1c9c265911b1ec2490c48f4237801e073c05d80cf0c760054250870b0ef20e8c2c280bd046e030e0078ac12796030c94b81ad1f96003211bc74111c21e7c25088d7103629d42c38987133a24b411b811b034a0a746be87bd278e4cf22c3c74111aa161c6c393968b0f12843a088e10f3e235446b883309aa034c490829d06da35f45d1933d269a288c01a82910be217cc4f040bd8e8223843cf88d7106623544b8897912ea19cc44f819f017a248c061c2af1582076491b9293064e3f3c0618f5103f902f614e8ef506da37ac05e8ba314461f146e245858e8223843cf88d515e6235c53a894d234e253c4ab895323b24fb467f811b050a10545a980170b5a216c21d8e048a231edc3c380931e79073e05d81cf019e005451f802f0a2617dc33b922b1cf614442ae45138bee19dc915855d01ea2a3403386588a2303d454644b1957a0d120e7c1cf12d50e762d48e04839f003c05d839d039e25a21d9c2a3074a135464384b1076510b63398f56839f073c120c31d126d073e00a80cf147e00bc09d81cf058618ec2a0874111ae23544708a75106627e43cf842d0dce09044c18953127e087c28842418e82237446188d7116219cc35a889f1ede307c39384cb04820a443dd87950fee21940d48ec702f21a3a216c74111c21e7c46a89f911ae20cc53a8015019e28fc017863b0a821de41d1842d1306254c49f851189aa046c15182fb05f2068c8678093042a070c2f88d9d069510b61d1813b12c20a163a088e10f3e227c5a988d7155e19cc35f88d515e623744618a7509aa046c142878b0dde12c44ef439d92e225344bc9289127225d4151831d0ce627442f286b511aa1fb44fc82fb0a22144c21641cf801e033c51f80150a82073a142c6b5183e3c94393428392ae0e944a1421fa55a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c29c905c847300940018707019e11a42ff8e0083871ddc4904175924637ac485400392c200940678219002a000c0ba800f0236036c3ec4193929a25dc877892282eb000c0ba8773004a033c00a8003023626ec39e88d714ea147440d821902ea1b9c0c981c3047209f46f483e68473005401741c38e7a235457988dd115a135446b881b14ea046c7e9860503861594505842f171a08e45fe851b0c9200cc2f193d312a632bc59f4193819e005408d8955005e266c0c9823b04fb181c35084a716464ee4505423b87ce2ff44aa892b20264ea4196891283273f4c302856517322ff44958e9b167d05d606780150325046e8a09162800700940678219001e046c38080db0fb2009408d87011376003c10c81750dce19fc2a08003126d070e7e988670aca2fba001c73d0386135446a8af303f6000c4b341c389aa1cf446a8af303f627e446e88ad11be235c4aa895301224bb47fd827d13c60a9c8484175801e1cf446e88ad0e021b9c4a6893912ee25d468d8649086e16e208dc219004a005406787fd0a3a046c06d81750bf24b3a0bac9370a82003c10c8025019e26ec00a83d31d1a414c39e88d714ea070c470879f11aa2bcc4fc88dd1186158c226813b19460e8c33f831d129633ac00181748387477c84080550aca2e320bac01507a604ec40d8541047605d40e1930b0529046e10c8025002a17fc08d86cf259e18a49d0411b804a17fc28e84d5019e1ff400a821907a6328c1d18285126a24fc339873d11ae23544708a7515e61e7c67f82ff0cc619842178e050b52046c4de81d32615046e09d811b1ec24cf48ae891c85ff147401280cf04321ff41d18ca3050a24fc339873d11ae29d426a8445019e009400a821907a617fc6518f4902a6003c0f681d303de14e48389081261615949eb4285863a1d0446a89f90bfe0bfc151828485ff0c743a088d513f217fc2228f4903823dac8ae891e850b30cc0e090ea80070c7439e88d515e6024446b89f911be09f467585b90392191c0018e0484fb0e941d689df0f762124287423b92aa2504965899b063a29d408d883309aa33fc1d9823b0bce10545cc83ff090a10c47b0423b85460bec049878f03ee1fa4077823a843308643c142618e0e098210cc2190049098623489ef1fc21d7c11386ac8433005406782190e0e08d68e6802f13ba040472d800d142a2ed46068afe8433033c00a8c4f0ef200bc23489ef0ac61d7c7a241f78f5e1eac3c685110126398a0f0c0ef0691072e0349390834301549c840bb8ef20f4461b89ee804b1e0c012896a80bb0c9c9e592fb035a07449498f5103fd009601282ed0176003c00a80cf0a82017406d81e112e2261c9f38985129e271c13e867111ae237446a8925155e22c446188ad140a068425081cb279607da0e5c671130e052c2f58983230a1ad444f841511763ab40e541f7864e21da0f0c025019e02ec02e8967002a068428e89690a820bb425089c711ae237445688b111aa19c426a85eb0dd22814976894b03971fb415582a90f1200143ff8865169208540e541a18e26064e9f0802e80bb009405d8015019e003c83a83c9056e1b9c9e0819300ba24944b88987130a275433888dd11be22b43ef91ad038240d4188808516d60cb4486405d801e02ec01280150792033c83a93c10326259c3738671138e237445692ed0e26128425e82b700ba25e44968321034206244e388d714ea37e426a88dd115a2abc3389191133a485467f93d11bdd017600780bb004a00541e480cf20ea4f040c989670dce19c44e388dd115a1c4c25084bd056e0cf42a08a05038240d41888313010a07840d089210ce2271c46e88ad0bd6230c0a592ed11ae29d44708df904521ae46f787ab0fc601720f0c00f138e23544fc88dd019e248c0f081898e7206242b141e1915a230c11a89750d6a099a0c9c38f1f322a6c07d81030c7e38f40c981a3849e08ca0d0c74111be225462f856513dd0096012896a8313040c85c40f183760ccc171405d9bf203c477b40258176003c0128979130e250c9f589a50e822354579805d012310dc1ce405d801e25e43a088d513f2237445689a50ce2150402e8c5b25da02440e483ad14b5024626a88d515e607ec46e88c311be235c4d289df0f7621243c48f7101223c1c257860b0b790176007897909aa1d0446a8af303f6235c4d28671019e1b9c37a89df0f761f1c02e87790746086432386430a360bcc423409194ea13544d29191133a211c7838cff08b101763a088dd1186235c53a8aaf0ce2135414d923f219e16f425740258176003c06785410122036c0128971129e24ec9f3898504fa0a8c18e8671138e17ac49290c111ae237426c8aaf118622b462d8bbd140a2ae46d381c11306215c0dd8261051a1cac2658438804b009426a805d0ce225544a092cb05460c7486787410be217cc46b88d511c2068c53a883313f21e7c01082151cc6046c1a580931a2203ba02ec4d50e7a235c46e88d5155e22c44568af312ce1ba42f592ed14be017449a884705560aa43c688610e6a2d2410a84aa80bb1cf446e88c30dd213542f588d515e622b452f92ed140a235c0fd81c91442277c6bf87f50c3a1ad444f923d00b900964bb894d1272270437485b9004a16a43fd4091812225820a5c2930d761c9a048c0bb01220ac41c7814b137619c44e189410e82) (q (ReplayFast.packedGroup 6 0xd12001c00f019e0054001804508aa036c02991630e0217fc1d18ca301fe19d464780bb02363a3482980c1117245842ae852b084a067c2b285350c621acc617817503124af475e8dd1262a21048f19048831325345dc8ad9124505d64be904512b503fe00180cf001e011402987010bfe458c06d8455002a03fc74690530312157429581750e8e198a0c4c00f00060054067804500a6036c07f80c082eb39249c38d9f0d5503fe2ff811b08d232649d692f68183003c00180cf008a014c38084550fb5014e0678003001e011406d845500a619d42fb8a370e72156c2b180c12809038e97088ec8177003c02285f70cea2bc490380bb148e37c40c540c1801e000c02280db00a619d451b85f7019e156c2b18e491c9a03d4a21801e8177003c22a8a3f0089014e05d87730182003c067800300a600ac02280e301fe0204300817481ff03fc73481758cf227b462540e38006014c0078045019e197c640815724a90306007800301b602ec37389370ee6014c0158455008a033c060894b01c6038464085630aba11344d088270102117c20582a3074a167433281310382058c0428300824b0e9418a82f681c7472449b914712d903060079249000502ee0018053019e00ac00780450cf22a8a029c00f00061154022801500a603040174053801e000c022801501b6033c8238b910916115407183d30ee604945c480bb005e21a4262800d08b6155c2ce813500a60c1c33c8666817700bc0078455008a19e405d4125801e000c22a80db008a005406790471722038c1e98445097221a482890a3065e000c0078045061a19746f840e38006003c0228015019e038c3bc40db8ef6000a064cf111e5d000e001896a818b0404040405d832e080a001c783019e000c0e7805d018a03246f2802b002a036c58e90b71e2d036e0678003039e017406280c90182036c00784b9087a45b42ad40c180560302064d075056e12f40c440c5839e000c06780c5214e47b45e440c58006033c0e7805d024a14a453180151bce031411a80c70192027c85c800d08ca27948ee862920fd049626084b923ba2f22062c4430e16456202ec1cf0006033c00a805d0e0e11a454889f11e26098481780e10ebe0e8c11d84430d5a26ec104873d11ae20cc0e1894a80bb003c0e78003019e00ac00a818f137646440628265214e036c5e483a304fa113425c8a63216e0214052873d00ba235c46f88e111621f7c3cf81251f7646ac0ba86e9114e3e4c11c427d9b864142132c0cf018a073c001800f20ea130427540c5839e000c067802b002a031485383d3179103160c78003019e031411ac00f0a7e1c8a062c0cf0006063c4dd89370e7a237446a88ad13f208d41d1826514c614a404280c9018a0c64490838f05620b92132c42f12d22ef44b34235839e000c067818f13761cf446e88ad0cfa464400a8bc90dce13044b3864b14c614a40e080c70192445a0c7c1cf0006005473684430e16298c0c790b7060e44b20c7c003019e073c2218a63010a39b41d1800f0056005451f818f015e39ac594909d192e28542b188d711aa237c505858d0ec6113445889f90fbe0e2c1b38ad71f7608240ee928d0632509434841dd84ca24e20c7c44314c600ac04f818e839f1e0c0e780cf002a000c017823504fa0774651815d16c107760678015039e08d413e80db001e1f6406780150006073c11a827d17921b9c4dd802f050a02b4531842f0a56003c39e82fd11ae20cc14a8fcd207e14fc2b186af017a038410487390532259c0ee86cd27a50a1613e81cf019e26ec00780031792005411a802f050a40bc53f846b010a028c19d90f7238e30bc46a88df11c227e43ef879f024a0d0c5b3928c86874a240ba433ba2ba23ac35088cd00190bfe96591aa85fb254c4aa85e304310a1613e8285039d0a5634b8dfe850b003c00180cf002a08d406d802f27b63f3481f8447110a14fc004800b14161d7c0f191b30e723d3412682c1066607fa13ec0cf002a073c11a802f22c617fc08d83a31946420450587630ebe45744de894b0e8223843cf88d7103620cc835892083bb077410cca6b0e79073e00180cf002a00bc0e7815d02b2320453141cf802a000c0178bc90e26073c8858f1114c6311c8438df6839f00540018bc9019e1c4c10c802f039e0bf40408a6301c203fc32d8df70b9226f43a088d71066252c49091711745073e00a80031792033c389802f001e11040e74239a7de509210cc0cf00060054007802f0202158c61381cf94fe14a4051853e8007000c4b5419386f216047c140258dea073a001c783004a000c0c985f90d9e32720c9c0cf002a009410c800304761c1c3bc91ed001e08e406d89bb032609f44a78983124a26142f183f884fb003c06780150476128413e80cf002a12843838779074608ec39e88d714ea23843cf8833103615044908321053a37e41b68b3f1afa4cf43de8a230522016c6c789df02f21f94077834284fb1cf446b8a7509aa235457988dd115a2abc4aa8953123e33fc19092151bf21eac9e783dd0542368c3c386f525d908ee38384690ef247b46518869005608ec25389f10ac61ab43b191811e9a0ba211dc4690e0e00ac9db86b11be2282c7a690612345064e4a689bb0e7a23843cf88d710360e8c491819302ea0c8414e836d267a067c19682cd07ca0a340ff805502ca) (ReplayFast.packedGroup 6 0x16944cb457b810a2b022b1ca971cce482c7d04557931615ac4c04539961e15742b0852309760fe228ec565131615ac4c0923b25c9143e2d5850f15f9145657e8bad1609143e47d882915ea143a288c2b322f9143e6378be289f32aec7f744d98b562be21f0cd9b00060af615e83e112e112066cc848124d912be465898089173bfc4b643d9876224f215ec3e118a108ae5d9890c84470dcc3ac41b989fe489a0d7c29b0445053e1c0888c825f39fc4118362815304bc0a7816e813f2bec1d8919511f5013e3bf803f8a621dec01f874f1d4a29cc189832f013e02a40d785910b121d8c02787370c02180c7d6850724ce49a452784430b963234617896f037213e2027c5310e72013c55085cb02be14b422084270a0e012c89f404f8a6239945278441009e109c89f41b9926e20fc5368843105232ec6b290b0835f02a401f8ea50ef614c43a7832f013e004c5398f79185a389c26c81af015e100422184270036007403d90210096172c014829715ca08020d9cc2f18ba23ec48088290f3e3acc0aa40af8a5a14a40af80ae835f07940d784271f5a32520d7c01b003a01ec00381be815300fc752877b0a621d3c197809f002629cc11585f7084610840d98c2d0152293c29684bf057a06e40d7801f060b01bc00642bd884217dc65686331ade2a3436d84d900de276c2e5800d220e00a414b41b398861d7c8db40a9a4ce42740d7928f03a600a4656871521bd027e298803f0e9e0cbc1898a731d4a1dec04f822b084212dc0548c2d032312ac84e40a99cd6021462187630ebe06e40d98633195a003439b80a9032236bc86641918322246c499894912ba05b45a18aad1fad06464448b0911f62404414879f032108ae01f8f7918861d7c7ac422386da360c5a1409f807e3a942988a730e9e0cbc04f4191985e06420fecdaf07b506468588155923a24146f68934813f14c402384af096d00fe3bd85310cf61d2433c8191229600fc0528d61163612dc25f88c51e7e05542e58bbf07ae07bc187403f8cd61dec01f8c431ef230b425b807500d6021400f849b083a00340fe809f12dd07f65fa8066813f464437b8889105620a445688fb24de167c732842f0c924cba01fc77b0a6200fc2968529010a027c051859f03fa2a1c4b741fd803227cc0fe811d1e7d07f600c89f319ae172c25d91f703f900fe00e877b017219ac217903f1c82122c7798f7900aa1d7c01f822b044625ba115d263249610240064223a3222224287876b076224da0e1c2bd044500fe00e8e411ef21d7c81f842f0ef619ac286803f03fa2224115800b088e12fc52780852322070c47d88291752192496b892b142e25020e1c76917ce070a115c00d058208aa0fed27724c6003201fcc2f134626ac499895d1b3225242f1836d062a0b3440f8819103622b44fc87ed108219247eb803f1afa1bcc3e941918cf21d2433d866b0ef614c41828f79008e3cfc62187630ebe4cd40db927525261cdc0c88a4f0a5a167c569842f207e1aa48c8896f111214420c8c3051ef2310c33c8531008e1d243b1927505321cdc0db92930026506499a8f3f118a19ec335877b010a2ca4014815f03c639940fe842f26ca46441ec891b1226241c48a848103210f661ec88890a22070c5f388fb17521924289c5a51321144665d850f91f62ea45a543d9935626c46cc941d12910c1633c87490cf612dc2578305055e0f64621876324e90f66298877b0cf61d2433c84b7015602b41ec8529055e30b403c850f1d0a49d400f450f8936107408e8839001a172c809802d18790f66720840115ce00342c8849b005a404c41c83d8860b19e425b867b095e02ac1828e651c82006c2c8807b18590c16298867b1c4e136433c84b7095e02b43a4877b0b3e2b4c2e5802d060a14142c8875f084e3eb44ec8c1112de4704480879f09f3202c4a543058156004c03d801b0032109c7d68297001606fc18281fc89d735046f544d99c2616246f044b78a62397452744af8a6202bc255c02b02be2b9c73240afa13a02bc2828009094f164421340478a0e44fc0238009092b293c954852c891714dc4e544858d8a3fca23fc9b312910b4e0cf82d282d315b40b4446592ea159c4c7445b98fa265c2b3897c88b31dd489d44378be6211a06ec2af066201dc29b90290e9e07a40fa830901ba037a218c5ff0cf2312a212cbf303b22c3c33c80c7222d037606e92ea87ff482c23743f982be0f9e2e380030b990ece1f083b309e90f8626b84d513010f4e63e8756876731f42b38996873b37d44c6438b835a074410140b7801202da1c4c19f2862178430c437b80f20cdc29b90c701bd0de62ad8ddf24210cee26b8998860306dc50542fd92fe263458f8f790e9e381c982428592922574499850d06da0e9414242f785620b947c8807904ba007a14ac56b179d009e0e687ff10061e2401384df0b5210c428b428592663adc48d8829108632a213ec7371f4509964a89023124d098626e8eda84771dc43b981628473000c3588199199e422c016802921e508d6294852d0b82170c027800d005e1c2446441cf8e0e1c0422341c38b1216944a8418fa77644720a0c141027e0bea0c4c5f1108d05d62f286b5231a2e4a08dc0030f0103fe18d891681b706f431940cf8e124f92060c6771cf502ee94e81aa80a717dc8b040158c9229a4904400f842e))) (q (ReplayFast.packedGroup 6 0x2bd441b88951b6a490c5cc85171cae1524707848305ee3454425857d1a7516e67ad8f2107460ec474e8899065e32ac3788912884b0af44918903124e2494349816d123a0f6e2ec82b70e35048e22a859500da248409184550b2a1dec2b2833d12be33b44b08963126e22944b7427786ce0d840ac83da8247048c19c8455057a16543bd8565056e1f74212895f19da25844b382b712c625bc79a82771a7623ec47f808505420a7c4378af5112a46941858b991ed207041d18e0f2002347a091c455057a16543bd856502460adc3ee895f0b72109619c84248b7333b419e896712c2258c4b7884b04a71bc47ad412392be11542ca877b057a33b43af8565067a048c49e893b1292250c42585b904a619e42ff86e70d52198424780e4909721b447d88f911fe21bc57a8837112a2e646da8e0f0fab395c2a48f690945048e22a85650b2a1dec15e8ced0536048c4c08999062a21b41d891cb14ea206c5cc8afd11f623fc480882915ea22543cf85171c1e3da42eb87bd094a3ccc893843a824711542ca877b0172048c47c8fef12dd048e14d84550b2a1dec15e8ced0aca20dc091898d062a027c4238e570a922ebc01d814501320ff40c187d482470cf422a85650b2a1dec15e8ced14ea490c6da8b99106e0a6c4238e570a920fd423c84a3112620a477181228947317c2eb80ed0946212a452c29b1fde1974436809f11f623e4690841501262bd46914899927a247448284d71d39048e41b88471cae0fd407687e710a2048c3c6488f924e3a7448748818bd60a6c440488b8b4a2f12442cfd325c9220e3879354876721bc1d9895e90ff15ac7258c6290ef17b46ad4871a22e00a484c415182a204e242ccaa124451d662ff87010eb23d2240fc5ff0922039440f48458b4a25ba41fc9a30b4a263a41ecdf70cd22adc415c161185520962ff802f25de3a423f2c4dd0fc9208e069873c903f1a5c33040f581ea15822b8c97b0ae22652132d1c923e215ac132481580062602405d0d91831200e8468778900349748bb85608ffb253c151893a8ff70ca46a847f79e42297479347e58b622bdc79047b9893204dc2cd47599b3e1ac230fc0c30c3e07644e98a4502ba0c34220886884a725247ad893a849f260c5d0895280e3126c281406d871e0ac4127807100d902f601683da80db02f43bd824f0e5a1d641d187b9000e50b4129806d13e620e42b2896f0fca1fd62d289628fcb1db43edc8ff0fa722543e3c21b0bb1094e158838f06ce22dc00c801d04a6165c41c47b985620e3c7a34777953a223a3aec32b05c91cb61278009000e1dec0ce872d142a3ebc9918c931add1d6612782b1071e2a6c0248f4680e301c47a34723922a264c4a184dd179d0bde7b3856720b6317c2a58549094a03b41fb87e710b210ea127c0bd05620e3c127883905ee1d7419a82e500fa50b455583670d3a1ce217bc24f10720e3c3918a8d0db201e417b8f030e9618bc2854723a66a093c41c82b1071e1d643bb8723003e01e47a3472389363cfc3914777907a02f4158838f0e961d1c17182f70026063436a823304fe08123acc24f10721dec05e82b1071e3e641b383a302b20cd417282f71eda1b54248849b0ab63de479f859f11ee17343a383db25e212fc4698739001a39d446d85e1038225bc4448f9711f62ea44b38ac912c91cd62818505093626e2127c0bd05620e3c12793351885093e127807d1e8d1cb62c4819c849f04d47a340bd85620e3c19b82e500d20b8c7ba845500e61cb40c6800d049e007c3bd80bd0c7e1d646768777005208cc4f984610c0a1aa4373876905620e3c19b82e500e63dd422a80690e5a0b8c0c6824f0ef602f43bb8029046627cc41c85650eb20af439a47778562041c6d783db15491d66158833705ca01a40398f7508aa14d400682b10e72337c30280a3020e22da396c2b1071e1cb231fc77b12dd02f63bd896f05620e3c19b82e500e60b8c7ba845500d21ddc127801f031a00343bd863f19da1d643ee82330c0a27cc9b184610d521b9c05e8aa507461dba05ecf4b017a041a3bbc2b1071e3e641b383c7020d1d76158838f1f651d6619b838f1eea115415882e30c7e0af439a838f066e3dd422a8963066e0e3c7ba87498ace257a31fd03703ea18fa39ac8fb10de0ac41c7833705ca015427a895e8e5b439c7cc472385620e3c19a88d124ea0b9417b807100f21b546448107005205641198f988e372244447883714da3b2a389d0370c7e07bc8194705a48e259237ecc6d12e91be624184f28d4319dc35046f784b20a5a366ca8d0db61b3c1c98c648d4317dc332469b9e4e16c46a34693811e3bf46d446818b422f3a32ec4d7174e3fba0c4c4df031119665a387a31c160faa32bc507093230b2323c92109d2242432080030ef6258c4b692fd1fb519064b7892109d224245be819d12c6135c2b385a51d3918fe19b82af177e35440a992ea8c5319e41578ac12246312a30fc9d30882076433b85f7240e030c843800d0572311c66a8cc48c3b126417492390a02165a2f8c4510df21a2a2e7ce5f026e181424c84031676007a2e4c4210a12397c31b45c78b5616844a48003127916fe61685070846166a2decd4911fd16e64a089490de23fe22dac4990b3516b60f288b88b5300642cd459d8bfe2f422c6c2611221161e10a83448b0b0dc43dc4581936e) (q (ReplayFast.packedGroup 6 0x95c1cc40f98b1245a421080130eca3eac546862f0e7203e400681950405040e03d858922d2389c6ef855b0c42162403d90f91c26389c2ad8c2d1bbe0f9c26180032372167c8b485371e6e1d2c3a380e1081e13a455085e10e6e3eac7d6830b0eca0dac61f915b033e040c4d88957130e245428a89428207000c240810312ba2c7c23f891b1292336c18d808f169e20d2081cc5d11f220cc081824f12a6336c49f410391f6303c30d407b92d21cb42c4800310b214c429b81031d6a388c6ec88f71d1e173484082bf00f63d94417801906ca379c11942bf8b12001c15f482f80f63d949f4410390b21d1c29888430b12000c207916901f6040c080882f1c4e156c2cf88f707ce4bc425f888715da236c006485990861624281840f22d203ec41788591c4e156c2cf88879c7e23ec60789650d6a2206267896690b3162428191690202040c5769201001a1804200867910b1210e001896e905f108c54690e4857f000c08182bf142a3a3c47b85cd21021ea2410c3671b5e08ca40ccc7d1fb11e7661c891a8cbf50f48f1891c8c8323b495c896c892f24644a3893112fa4e144ad43b98e0e4fe219dcd45121106ce320895e831700fc4af8081031617ec33d8ea50026191c33d882f14c9062e01f80810cf63a9432f85b903160cec3238976831706cc33d803f0bf232b40c592e30fb10cee19d865f0366020433d803f03ca50543b3867b1d4a020432f85b9036600fc02281e3001a00b4014827f088e172c8fd83b916fa125a19dc0810cbe16e401f80450cf63a943bd894912fe266448d833b136224cc2b388808cbf1dec4b7832f03660744006870f07460aec3e0808111121dac47f8895007e020402289630cf63a9401f85a50a43257c208c5670f8d06ce33d81b31d4a0cbc0098205222e09ec6ed9087001906ce208800d036624da208c03f068719ec0f2c5fd22a906ce33d8ea5010216e4a1e81e5092e30bc01f80450062004c3ec81b30686067c52382010bc20a34490841113ca241c998836d279a0f8a208c16d00be10440d789508823351426b8e44868730bc20888430a422064410879d123e0e9417f83430bd6272c3f64521985e1482208c86f103a247c20883a51b0a24822dcc67b1d4a4dba24bc03f12bd079601f8081008a19ec752812300da2d5c2fe85f9001a1dec24b81e512ee2ee4491890b127225e44b9897f05360ec47f78a4d0b722ebc47c836b06fa0dfc04f81c911621d940458a030d66330a24bc0ab234907960368646836724544c9892d09ae159c74e85a50ef626c2040c03f0bee020497181b3214a00320d9c0810ef600fc33d81230bee3a9422088db182249140d985f7119a1b3c20f84971c52127a0d9ca130e2a00ac5ff40818bee19ec752803f010234cc92289d31476004c3ec80c1142614bc6148fa50019020601f867b1d4a17dc2208a47033e06ec040844317e2004c4388313065e06cc61781e50a4310445d88920882324144818c03120d07964a581b30dce1dec0f24343903621041b68d7d10421e7440c8831103a37ac87d83e5068a243c4f2891505220a4c0b582170ace221c2d1841083cb206c420881914da120474f89eb02a906ce491894d06da0d0c5588c1c810300fc2fb867b0882291c0dd90a5001a110c75281c103b2197c0f28cb30a4226e43bd850d0e724b8c02884810102287c5be8bb913e206ca48fc951129a241c6a2891e943f2c7c74f895c9427338c9784a0388a243724fdc90912c6351449049f18b4a25ca4f7c96313db135c4af49e59216135c48740af8a5214b4057815f213a141a4f0c93b09ba24f2275c481129e2434492893b09d62bea23fc95d08fe246a32ec5670cb9272e49384d7124511be4938f21124901fe03f85610aba12ec2378601185105560aa8948814f029c006433b867625fa4e3c9850b6226424e2ce59131d26f633c89ec925f0acc49745bd8b7a33224dccc8f119926de4928cf90b56000c49940c18bee0cd40dd80c1040e09640dd8ea880a7110402949af9efe15224d5c09d23ad269e2fb81bb01822a343b0930e93430e5c546498980e626224c6c06913130ca4172461d8c3a1d924acc0030b2d036e36d80da925f0ac415a91e90461245e33d8013250d233633a87d90d9e438c465c1230ec9232633c8ea49183002c3018d34914f189c28448a58cda1bcc9938724817b00ac05e44138f12104c3c5489985620d9a449c6ab097a1aba447c6ab0d6212442364883a2022bea42fc4990a0d0f161e28eee8b7701d409b85048b6f16dc2dd852121323be4017484b8cf250ea38dc9ed161d1a4e2f18415082e2ea426b8acb0de2217c3f78769030223e441b88b11cae152402084a90f1a202443084570d6a23d451e8b2d149516e63bd85a512fd15f626b89628917224c448886f1516122c8078f00884b1d9c490806d0efd0f6e4b6896504d2259a091c4550b2a01b449084550b2a01b44af81230c8d0bde59a89088247257c09184550b2a1dec2b283390a6a32cc5f982f70fea25ba17bc45512de258c28682f70eda38fc98183a3267e0adc44142f789ae23e441b854911f62ea44b289670bc6217c1ee87ef09520fdc1508d00824711542ca87630ef601b42b28ced057a048c90d842505ee25cc4b8890b179e05b41ed893885ef33b444782f71d3a243217bc33d0b7223ec47c88ff10de) (ReplayFast.packedGroup 6 0x141a129c5a50ace135c336825311f621bc34984f2905f50c45bc42338a6e1d3a08ec537056a013411985891e7e384c8cf89f3020604746568e26904b0e6c022473b834a1cec1ee4823a2be0ba23fdc6c706fa069c73b89f68e771cbc3998d68882736ac30b8615034a104a396c673127d161e34786910dde1bb496d43b785461e343c487bb076e161a275c76709d51c5632f9314846b000c11a42ff85fe2552387c29b266d1b4e2f188a48da3002c412468790d24982340c73b104506be18a81ae80af056c02b45f18ce6307a160c7010581170e02e811a8687002c1a145c18bd617c2092c29d024913be07e8ed4878b19b490a41cb855e2622012c66d0049042e15b83c481ef1c045d2400d81ee003207ec0fd001901ae035800c80d301a4006404b80960032024c049001900c6018800c8013002408541078012041a086c009021902ce00480b2800f001c08340b1800e02c2055c0ab0b86170455b84ee815702ac0e584ef8e1e13ba0e5c3d1156d02ae0e580ab09dd072e0e58013005a0abc29581bb05c614fc3a3906483970abc3fd80a507a20f3c89993fb0396003231cc56716bd16de29c86cf0f05033e016802907ce033a29cc6b30d9e3a2c087805101a20aec33f85b712be14e4310c9610b42258a30dc9970b42262a29cc45b184625b422d82bd11da21bc27a84f311e22254473881715ea182c2eb848312c224844b185171b82383c60d85390a9636f425145b78d9e16dc4b645cd863e24222e3cf0d209116de33d8ea50bf21acc02880d105761ce414c895f124216dc63188ed197e24222dbced9121d0aee33d80d100a21b442fc82bb1d4a14c4023882d084212dc02787391d4e08d215dd02d0b6e17e4608867b01a201443678de50e720aec00684210c6a067c4b1896d124224244a5856b063e2b622dbc0510d9e25844b184dd073225b22c7c4dd0d01162e3b48cc923d5038e4938997127a038c7a0456399c614a22a9c16d123114e643f89628a4f3e94059439992c6242449b856b0d0108e649b8519011f023c48440d199060ac415783990da63a2c2fc833514ca06ec48b8cb30cf616e406880c7019a0bac8168635025247d411c823b8e121c1c11d802e8a2b0e94544447f92fa25cc4a68a891215117e5f4935487ff16c486d43998d9e1dfa1bccf1514590146367805086031c3c809800c85c33e243e042d38eca18e41b582d2858317fc4318758857f215421d42b580ea162c282425b80ee48b2127ce27049d095e2b5888a849f226c7ae86a8846714dc02685891c2601d49b441e5866214d46af89d7088607940b082330e6e38d20f2c70f03c908ce29a89d70886357c0b08e35148a0ae415d883c83cb37dc2938c46837f05845ec4017909a214c40287b70f0e005c52585a709ca378a0d8c16b0bb906761d88dca80cf19e41978066813b0ec449940819206143c492407f8b8e24ea03ec53706722fca037c679065e281c00980679cc22c9c12a81be80bb0134028c0030efd013602e804d141601440338395036e0cd48cc82eb056a4462033c84300a2000c02e819d16fa257a028c339009a282c02e804500a20e540338737258a39a2033c04d141601441ca805d008a0ce4469873917d2457c037920f00ce14d46fb85290aa60412037c67501b5019e02e804d141601441ca8003033a163c022873922be159419c806700de0bac03e93df090219e4143896f085e257c26c896080fb01542cf88f725e219e4330842f12be283c4b0406f80a20c040264067855e2dcc4c681b100f90146026858f141601740228003033a019c02886750bee1b6c3188b2508020a1c55093de80a3257c4b4896f12ca1bac2f28d3912410136026805d008a000c0ce8051140e01bc6f887390cf2076400689bd240e101c1bc406f8662000c39b8e69013a0c2c119830c80cf23240224051809a017402288c900ba0144a1c895e80a301740288003033a25bc4b4806712ca12042f28d0700dd019e49b82a312950146026805d008a0ce4001819d134e17dc0f28739058201442b0806700fd01be76f925a809b017402280811f0a0cd433c8003033a01bc004915f009a004c29d85b70aba03840248f4706d612044b7824f1dbe25a2127c8f91066252c6248936809b000c0ce832b049e013433c853914e5093e0018a9514b208ce8408adc836714ec0cac32f17e5020602e80030365019e248806680df017402281951cd201bc02e80450cea02046ef855b15420f9a0f2c675001607920cac06f032a2aac3b281290ac1065602e80451cd201bc02e8003033a4afc39c40f980362aac992407d91c60032037c05d008a000c0ce80f90eca0654037801b08be30fc03e800d22be0cd44e6419580ba492207cc05d008a000c248867900df01bc54b8e6707fd01ee22088da80df12f438a8687005239a4977405d8006162403d80f91e7e3de475a85370e8e4974226805d0eca1acc0ca8a8d0db601e40378e210b3e23dc978856312de222471f931d11f1065607c8f3f0a6e004c03d87470b1201743b28eb524ba1244370825d0e960964103405d81f23cfc29b80130b1201ec75a925d0e961d1c3b081030c720654991932505b2117c39c805d001906562c4925d1bb220bc61f8e8f2739040e099825b05c20e6207cc07b0b1243e48b48e130a6e1d1c3a580130206108c07c8e850252)))) (q (q (ReplayFast.packedGroup 6 0x15d4811848710660a742bf88e284db0ddc14e83471f2a09b472948e38856211a3e4c5e3130515fe2a28d6302f23e5225eca8b06ee29840018a8b06ee1d5c08b8ce501770c844718a8b0afe0ddc3ab9023090e206c52b82470f561f8c3d987f9106602ea08bc117097a2a2c81186c31c12263a215c247223e184208bc003097a045c4d18a8b085512f64dc8a8b17a6283c3e4893d097a1d4422d85310a6e155c5b4890e837f2a840df47c995160ddc3a890230eae31fc359845b199617e45068421245112f640d8a8b06ee1d4414e867b0e9e0c4c811875714ae0b343598565033e015431985f70a0a011422d431f804203ba08bca8b166220cc1d591b5022e279c2439307053a373c40d8377097a00d43d987af0f561fe440687c90fc627a450a8c1d063e019483d84ed01de008411f8846942b05e40d544bd85a205e43d989e90979284e4049294941f2a2c70446118c2239421f9c3f31b25272e1fa85491c0a11e468684a9138f106c6a7843a938b1cf446b8a751b6a2fac9218e98932343248278e7f1cd6293a173c1b7055e0b9c4bfc8e5280d23de001922091730cb479b483f858e302a265c4cb0b46175a1bac3752529156e1f8845687cf377c1f3855a8f7f18c45b286e28edf10ec6a784188c73169c31c46ed8bd217c615487ec8b9f132c37685f08b03141428385cf084d12f63fc81aa88d323843cf8aa905223c241d386ef042a1efa17ec73705322872142c7930f5e1fa43c683f1029103d609b813301ea11ac912418f8016181c25e41558bf22de400181550efe162470981030ec9055629885f90a6e004c5bc943108c611a40c784e900061dfc3a587470b124c849ee87390eca167c47b829910d23b0435586e710e207040aa828505f9055632f84810ede240464d879f02a915868e7856126da26f21ecc76907b21daa134c39d138a271c2d88269132d0ffe41f85a50b0209a44c843d987fe0f62327c8ff112a23ec57a886f17323da432744ada1b212b4476479b8a0a140c03a89f321c1172603b85c88e3b14c4732852d02be25fa38ac06b0a091a1621082e08c530944356400782b2001a25ec6ab0d5e12f423645c7a1fa0d82102c02d00520f9c964414f829e2584507877b12da171c4428a0f040a000c31d8969126e258c35b85a118c61a1443f88ed054e0a9457a8d050a2d171e0a78a0f0006258426e8962840b1b9c4e58885029e081412ac19512b6076412a853b0e6e031c5c74205910a272c37382050afb0cc411942559cc2256c0ec832f164e1cdc18482551e1d06be2fb8e7a829f053c0c5896d110a272c373807b035e053c3bf89b1150a000c22d88b9033e2c0c00992b10186030438a414f939606bc5428a0f00061dec22d91c9029e1e6c4778c22829f272c44281af150a053c5818a0f00061dec8e485c7124225a422d895f04ca1cdc2be896d09ea1d4c02a88f305ca0b9c3cf836b0c52067c49b890912ca0c6c0b68fbf0e3a0faa2e3d1c908b6171a0a7c9cb035e053c3a7433b8cc2110c295877902ba2f620a7c88513961b9c29a81af150a01ec509805d141e1dec39c91c908b60a644348f8904ca197c24b8921029e257c19d805e942722144e586e70b5b01ec8b041af835e22144e586e7142617dc2d6866294270cd450a8a13000606bc22d8339239224842e3c26512be154e2be82f684cb21bc4768c22835f284c50a800306720c4c44289cb0dce01ec50c87370bee180c32480550092499ca038a4f0eea3384097894b04ca154c49881af128d09968e490170b8e0992324c531185a19242834a199396285444286e70cc6286452781d719c5286644289cb0dce01ec3318a1903a6499a50cc531142a22144e586e700f6198c5098003185a141c24c859b084e39c45f64a158efe284e3bd8a0f994a25ba4f2c6010c06501a102c32f12b6076406180130e6e180c10182050612019c0db8f0e939b266c374899c939719e4442437b866e0dea442c9670dd225a2085c2b711ca30446f48885239e042c2b08e8f005e420460248a58cea34b230fc61f114926f64de8daf0aba158425d802e937b040450c46eb8dd63e4a4dcc0031c61172627381bd1532141c172842122bd139e17385c905d50006032800109cd26c67c489da8ebb0abc3ae49998cd20c4438591408b931cdc2e4915e8c57310c1ca862a907b17f441e462b8b26310c54681bd0c560ba439b915f114f108431b462b988606f42c98a8d0a0218aa30ec2b1114e310c2c4875f037a1874174862b8c6e18ac41e48a7856220e454686d900f238944538738932716846e68f1e931b1b1c4fb43858ad60e12264c5a30ad213242eb49898bf6386a4bfd09d27c6109c283497d824e055a4b9c29b076238344f3495d82660d923e1c6f50f85017e487805f12e5256e33c8ac68d0b15ac26e887f0d0a4152324c4991f5909c632682710c9125461948e8892930ccc744491f9f6a1d5a48dcb891c360c1c3008668923313742b58b390a2d245e5d68b0c886f0a9421b437b80ee14dc1bd8ea082af245c0ab8006922f4a940ab810682871bcc38c8ff5028500e601c8e1e91c72a2c4f448db87023c02469c42f1e61233602f8818914b18a4037461f865e187a445c32b055e077c1848a5901630574058488991d6501a443c537200506860d084f490b34c4c9c88f8f107b17eca034693896e) (q (ReplayFast.packedGroup 6 0x2dbc0ec819511d2004c29b80c704aa1dcc187415580a205522d5c5ab0b4225bc37dc00312c50a2e37d8e8681f72dc446f889511ba0b54133848308320a2c42640438b124da407d8e81008626f24adc36b034a0b2a289c6f10a252546072844709821aa240ac43d18a51b8e7ff873e83871644621858921c643540e142258b22310c2c48225031d0cb6196931106190e764c58983073a436440a4635820e012200bc6e9198646a46b88727002e39ba033ca0700cd12de7bc8c2d096e093c44d917e83233de40c88c2c883f14c47bc88c50b3506be3bd8cec819b19ec1a1833503764b0c13c8013019a06bc813915b05d6457c966863504be107c06886e2928f14d44d4482d8a6a20b213cc1bb0cf60cd4101820704f203047a88b73237d1f6633a85f718962b1c4e981d9056e130418787d9051106160828f88830306040c282748a371ccc52a8af30a3524f66f18dfd02d124ce07380e9126308541088a028323064425b42b9897e427a058c2b90161249e298882c895712ac25b45c98a6e0cdc2e446298c524232487ceaf0b9523de03b8c430ec622e22d4c01d0b51238e0d6923691830abc4a848b98666453a42cd4070a0920ee3af929913e516364c7858d127d208e2fb8b97240a23a2366c2b7151a1b6c3b086cd001a3b9240fc4211f110206040891c8f93310c27d8f588a1f143c5e789330ad6000c49347b39fde2eb475941d383a623023cec1bb1f0a0cd453b84ff09cd1e5e2fc94310c6d1d6608186368eab01d409c45c3976624422aec1671ec10a2e14587b689df05b41928aa70e8913465fe83271a55040615b8101005d118e26886dd093d031606285c282c34bd46408e64818b03144ee846b0c0a377c86482272496097c7574101878e1ea207ac8cf0ea5031608080c511ee1572062c0c51f1205840af904f01ea377a062cf89005603140b0810106d228ac27740f582020d8c73f84631cb603d400f470f861a0c2c0e087968d971bd452446c98aa215346b1856d0f5d146e9cd851a8d7b20dc545845b17ba1d4c3ab854b0a921b2c364811507ee12a46a5466392de33b498188fb15ea0af44b087ef11fe22544af851712c6159c265892111f621bc6818d208aeb15d44b0461b86fe2a7a308c92509ba249a2e3cc7912ed16e63e489848b6b078c88b458f8bc63e9a2b8c571073915fe0ce8ec88aeb143c48445718a1e1e72058c30d01620c220f6d15f0cd201ec0f681e905d5121e300860320d107ae0ab852c835f0cdc70386750bee07ac0608a77035e06ec4d382b1019a47d424d90ad090e1dfc3ac86e28aa7017c3bf40ab8cf63a942dc8335037603bc05591f289db0a9472744bd87e2213c424841b0d7a115a257c56712e1125e1e6836318ae239407e44318cd618c44dd4277805200ac2e38276877f0ef44b0433b88b6154a18fc3d908aa2c22071cc691f721aaa02fc05f0cf217fc380866303a6156419d405f863e19e438083390ab217fc4ad805f00fa1dec001845b0cc20efc6478bc101ca03dc3598487033e25b421880e2890f18d42008a46886319e42ff80030e02256c2ac805f063e01f43bd845b06720efc6478bc10cc2039407b86b308621d9c1f0842f0ea623b457a883a886324ec4c08971124a318c18a829b070223b456d886f033e36948b343bf92da25843b383e10bfe1c04330842f00060ef42cf9163079a00bc5789240877b145c43c8a8b12c643644b2431f8cf217fc380877b0ab2256c331805f03821984217800312120c7c4c589970c36251c26e83bd136624c45e8894a863f242433c87010bfe256c330842f0cc607042ac805f00060efc4c084af127a2da44a5831f17a2249a18fc16d18f60c7c2cf842b8746458a1dfc9090cf21c042ff895b0ab2017c00183bf13c201fc2b5816d0bb2224454588370a92113463186b301ed0efe48486790e0217fc4ad855900be15ac2c78960877b168463d433b8bfe1c04331866100061ce4667881f01ca1aac00e8d9e80bf17fc380866100061dec03d8ce31b2e458c19d8a1b07460f5c29a894b0e72457422d865f092e0a641b989210c823b5c23f886f05ee135c02f438799c645321bbc2b708610c8e1d887f6863f0c5438742d18ce21ba4533426d8c56142421184211d0a208a11fc83d0a11078641e863483270c2445c8310828f406c43440db995a036c3678631286212348fa8c432649046e44e88e70c2e1d540cf836b2331045e19c80771d123e6c1cd85070b7616d2077c67b10b102ee2358ddf0da1010e2358f888003045c419881b15160ddc14e90230eae31fc7178487008613a405d85410aea03bc60e82d10f261ecc3e5880d00020c8c67240ef817620cc545837718fe38bc3ab9023090e15d43d9880d04da15143fc829d0c22211a05dc0bb022e046c4ca40439516045c0a384bd12f6064c40287e3070e26d42b883770eae408c419881b053a010c16884ed00b603bc42381e1068d051e2b880ba80872a2c81186c306ee1d5c2438e2f18fe20cc14e87930f6610ac3f487f9101a211c0d5826d008605e494d40ef95160e1c1bb8757204620cc14e84ed00b6211c0778147063d07861de83bf047e078218fd307236a0c7c11f457195160ddc08b87572046121c7178c7f1066206c14e85411e0215d42b887930f661ebc3e5880d0afe30741688323000115fe54583770eae) (ReplayFast.packedGroup 6 0x135c3a884e90b2a15e433c805f0182233c009807b08861104214847304ca079423184f5066a3e143da915f00aa14947a39225071a50ba03dce3100be03044678091000601ec0f2c5790ea209944fd407b9c6201ec386870b005e338c2978487012201040018963126e2f4427c894a80f719e404884e91c62017c06088cf0082000c4b184d70ea216542bc807b0cc2199c21485e10e6e075c0a786dd04ca338c07a84f506761de429788ef11e20154490882b156e414c46188b5112a3d1c25089690c720e343458475089a127c26385df0e5205ac7b040c19c6217dc02f86790122000c4b184d70af213a43a88013018228dc0f289b100f61104206870d081e4424279808510ea21bc3f088ed1f623eea0f2c0411c62000c4b1894b124230bc27c8d0a812319e4718805f1c6218ec020800312c6135c2bc84e90ea23a940e98621012207944c089611f3a21e449b892112d22cc440c829b0d6e304c4738dc120ae205c4e541e58c76135c0018579119e03d41df81e510fe274c25483f7057e1f120f2c4d7000615e41df8961126e10bc14d86610e02233c07a887f20ae23b447884a910de2bd444a8d030879024631d84d70bc218042fb8031119e24dc4b0887f20ae0ef41528d04808338c4020809104261dc40f284e90cf20952109ce31008202440f288e881230104718809119c238c40208c9f01210606221891b0a5d02460208e310006258c2bc80911e021d4c1b586b30302136c5b9897d1e9a4ac43808d88830315e471880910006258c1978180812315e447888950c4208ac2ec88ed1c5a2422020c04105ee0244274853a83033c0495c836b056e0f248dd8ac4812338c40488003132a0e04490409185ee25844b380b90c420bb4718800312c6135c2bc84e90ea23c045e188ed11de239c4378af50766205c2798d7f012237042a4847907e204fc04b8c210fa2213c25e8267083504f626b85791e022f0c47688e711e221bc40b889509ea13cc2a4854b0996120c01a83f1027a106c68f884d0fc621743db811308ae1bbc1098a348083010417b836b1c621884001896309ae15e40c0886b102e152c0708ac506e6252a0c0c36b0af20e044b08b8d00aa1d7449040419c620bdc310800312c6135c2bc8f0111da239c478886f15ea205c44a854b03020c243f680410a4624841958cb28a47182c310829f12c23c7470784831a3d0c260c0860b1c620bdc00189631e0223c444a86210af223b457a886f061224844b0843d9c0a306c82d43099c62000c4b1857905ee188426b87511e02239c40b854907fa23c444a854b11da21bc2748ae31a7e0ecc4b085eb178613cc24180350232418c25141818af20bdc3108e310006258c78088ed15ea21bc184818127a616e41578ae31afe2e340428055246e07a45c741819c62000c4b182f70c42135c78088e70fda0c2426b85791e02239c40b854b00821524478889511da21bc4778bc309ea13cc2658483022204f41f889d31ec21f143f1885d0f6e1e1c08984570dde0e9c0c043099c62000c4b182f70c42135c2bc8f0111ce205c2a5854911e222544768af510de10f46de87ed12960a641e4832f061110f62dc8e0520b636ec6868c1a86130c2c04284d70af23c045e188ed11ce23c4607886f15ea2ea440b889509e636d49218f1f0a92152c265848307e216e44c28983164204f41e28dee85ef38c4184882d0006258c26b8579087a248417b8ad511b510f6197874f1c62000c4b184d70af2265478088ed10de13d402a923711c607a452c8ff71c3641cc1e7843d0ac50c264168e310006258c26b85790ea20c2415782b71242190443782f6861338c43a5882d00261d1c63086470006258c26b857909d21d4418483c9079e0f449d7911711da0c1c437913305ee13d44908055285e4892184c74b1c6220b4323857909d20c2c18480ad0a4607540179115119e03d44c488ed1242303c7e7819f12ca259c3368ca6931338c4001896309ae15e427482f710de23b465e482d9c62116629a80a5066211646af4647905a38c4055864686870f2415b832f06860c2c4c48c1093af079430f49d389ae23b447388f110de205c44a84f50a962ecc7b3803500c526f64b0864f1241014602285f708aa0142089c035022603b2417c903124a24747ce88791e090146028882f23ea229227cc90906360e94544896d02da159c3bd896f108a13e24dcc12d02e522be45787ed0d161a341548453089e08444ff49b58dce2c1c0a749b391f220dc47d886f0ae613d4089854a922f245c69e49a99abe275c2cf842f17561da23f5c46d0d5912de33688a9117e2b4462d86d31a0112ae33685e3108e1fac6d987f11c7222a445f88b504ce0fbc4098c5b0da6052c00b441f8a62000c35991c9083e1c1c384802f19c612ac7328f79008e40fc7e685a911d62f44118441fa3921acc00184b7083e14c424c848f008e141c35488eb0c0a501a20fc41f1f5a093a303c9a90c921814303806a935326a412784ab077126a6001841f1ef20074247940d0d524a0c3838ce3005e028c52749a3887e45624cbc5fb17a10ace1598fdc905f014441746338bf214e4319497d92fa1d724cac36b06e61d744a5897d87922b144be8a948c4326e4310498f8b4225824c5c2b1116e0b941b0812700920f3408349818f3a0332030c05b00c227fa474c679065e))) (q (ReplayFast.packedGroup 6 0xcbc15b83c708b61d5c4768af5159a25bc1e48343061640644b843c7806a0dac1c08fb3124505d64b7806d02ea182c0c58ced1c7e257c4b1856713790a4e21a8d1e82eb258c4b785a5078e25d44bc89770dfa19b462c879911ea05d447d88f911fa099c1498c0f106e22c446188bb06750f1e4b789630b4a053c03689670ed223ec43783c713f6259429a89a8880b275c1e3c03512da053c036833d12c6135c67689611eb623ec47c89b310de2bd441b8567137a2e642a58549082a345449043b582ce0ed41f242778e721014080c503110e1422066c04d0ef633b44b78e3f11f222c441b85c50b32053c15b85650ec6164c2c881c30e721824204840b019a36bc8fc8100819b258c07081070a9609dc26e8209130e28f44c140078a8201b4003876507260f1c0668708878f1d941c990e30722053c15b896f00da23e447e88b1118600fc3ee89690e4a33b47a884c7078e01f48c889650d1605d4226840f093d0f1e197896f002601bc7f886bd12ca1d1c86b8174800f0adc4b7854100da2aac3918ced0e1223e44588969000e25940ba840f0db9001e3918ced0ec22aac0a782b712de01f429b919112ca1a34407817504120f1c20783670a16001c31a47098a8233b44b78e3f00fa1c22391cf7918223eb420e8f5c8e1325bc676806f1c7d1b7603785090d7b40c48018b7e8ccf3d8418a83eb0f460df43d64659907a09b22e8c5510ba2153a0e6c2a311ae23544708d5d108e27e43cf84dd09ca0be45bb87890fa21ffc0e6802118e638ac04c446388c61412323c3211d71190e3778a48823f37742ec87ab023e18be1bf82cc8363175c0d892310f5509b6284826d084618bc99246418ce21bcc83c40ab806e02aa2cac05517b508fe3158423047d16364cb92a48af306ec78145618e5e184c58541cb85620ca41e481cb158a055c1854525810a2dda291c483083113e63b2836b14f513c64d885f708422f82276c5fb114d136e2f686430f0e1c9426687aa897b1d7c5748227188512de150878c89531a0c83a822d19c5070e2c981c28917130c93f85ca890f4d6c58544798bce3722239c329153650b478144638f3601aa221c01b084614248018dd900960d8a214ca8f10b10ebe1d789de883722ec15282f886f338641bc43bf882a184c27687ec877b23b4473882914da1db475b422f818a08bc7c491cf06d23a3c99640438b12010c7c485608767211c15588ae873b207c17e437999ba17720f0ca850a62011c28382df03c10cae400832a808716240218761045d0cee66185c108a6005a195c46b0bfe3f4c2848cd108020de40174319855e2842184c1c9075a0be20a0c8e10f3e23544fc83af02820f92181c31d0536235c40d82cd11c21e7c46a89f90f7a0c6465487af006637ea045c08b1cf104862ea83eb0242196217bc70919c50b4e4bb803525750aee29c92cc84cb0a6c731421d899a15a45fc42138a120154169420f8cde3f245a9936a82930114485893913e240aa09fc02f0b9614ac84e8e6b0a0a141c3dc8dae827b108c2108003057617e439c8951046903d64e782e0819b30b46b08e55149d0306905821c815700cc17d407b81c61aa437b82068083053c5e680f4806b0304286807b006a0104718800312c602ac4b28937019a259a06bc457029103362f1813c818300d403d86210182252c161896709e22582060c4e90ea201ec71882b1008200d4310800312c6135c2bc8335019a122c4b384cb0c7225841df893712ca10d486c86c320b213b447782670f7501ee490807b0182251c09f807b008238c4001896309ae15e427480d71de223b433d829b006a38c4001896309ae21bc40e87ef1a8a40ec2f5819f0c66245206bc0d715aa4f5a09fc07b018200d4020894105363b644a3891280f700d44b38e310006258c02080350182143409f807b09ae15e44cd893f2582202c18a88971db223b447388f300b620a43f788170f3e17b42f787890f1a1f443f3820f0a96084c0a083af2251084e04c8fd70225083e3e885a30b4e277c04c8e6280f7178c03d84d70fde079614d8936827f03042868035008238c40018963123a24ac9e98929027b135c2bc90d90d8619b425688ed11de2a2c82a88a102f62ea44618267054e105420b80050f121b4c25b886513be1ba42d3845710fd030601a80411c62000c4b184d70af21d4431080c1027a04fc48e892b27a624a486c86c320b219b447688ef11ce21fc57a8edd04ce146c25481fb0f7504fe26b85791de223b447388f110de2bd440b889509ea3c746da8f1f0a92152c2ec8e0f03ca04fc3f78dbd1a26044a0f2ce051b6a343421e413d927624941ce85b91d2d03064b089210c42182c718800312c6135c2bc84e90ea2246459883810d7a23b409e8879112221bc21e40918b1a260a03dc8ed21b100d604884e900f618840208e310006258c26b85790ea219e401a860b0bee260441788cd1662241448688ed11e20a6c4378af5112a10f43f740359c62017c048807b0c420104001896309ae15e446780c10586053c07a887f11da23bc47388f110de2bd445a8817112a13d4279854b04563d9c24183f113a600d4391858d0f8a1f2c51e8787041e1e4a060ce3100be0244274807b0c420104001896309ae15e418180f511da23c4437881d112a13d427993d71766240c98f903a80f70244718800312c6) (q (ReplayFast.packedGroup 6 0x1ce42ff93750f8223941168227001a01241ab801f1e8e31a409184990a0e14dc085412380861b7c39c85ff000e2394024806b044e1f041ab8f4718d208b49ba81110a0a042e009874b25b103161168227018a43fc864802f09763a3c8e8835f11c901ae02186df00d602f439b93f51f1102f647291cf06d101ae02186df00d602f4072c8e500920da205ec0bd00d6010c39b82b11f121ac420185030a6e400c6ec895c817b01ac0218f5f01ca02f44f9859a817b1b7c57486ab071a438c39b8605009204ba035c0bd00d6039624e848f0d5901ae02180bd1ebe01aa05ec5090d0a4d1a035c06b248242ac44d859b0a1101ae021801f0e6e17e4645859b0199010e003804306b60d740ac88e517ea473c024800d0f82048c066806b0ef627cc2c880bd0fd501ae021835d17ea0d6c47280490f82001c0ac8123019a00348e7806b0b36117485986ac819b4d1c284406b800e010c1ae835b11ca2fd48e78049001a0564091896d0e7217fc3e08351126e47344b7806b0d5a1acc859801f04ba0ba476483ff033901ae2368e73091e1422021cbf50086001c03588e50c0a0d6406683d702461ac420384671cca47342e540cd80d623941ac834d05321814085804312c60e8c003893701ca1dec676896f017a1db447c883702a603342b2875f23861aac3578717089a101c2a48611062a1ecc0e08a38819b1dec4b780070eda23fc44a88f9106e23ec414881d11ca0a6430283ed126e0cf49b48dd502721d5402a865f027e020416682cf048a057435886e7019a08aa0aec44d081615220a9c1530eb614dc0b8413f821e04e43aa80550cbe40e417d80810ad20b3479d82cf048a1ebc3c68093010e2432072c06b11ca0d64302804312c6001c4b680e50d621abc37381230d660f344b7849f07b103964b6806b11ca0d64302810b0086258c1d18007126e100c23391cd12de039428185070aca01542268963112e249430885b1135e3c82072c00712de25b419e85370c421db41de88ff18c6225435986ab0ad60204373822b070a0332035c10b0086258c1d180071f120b8492085ff02ba1a9c1b380e5038625b409f8bfb079a11b425d806a83870dac92085ff000e24dc3bd90e30ec625bc2468111238a142432f88fb00aa020440e8fe681cb3e24920815d0d4e0d9c07290e30ec612347bc40e58a623e24920815d0d4e0d9c0858043027e2fec1e58ce301ca14a20aed2410bfe0b847c4810b0086258c1d1800702ba0f343bd896d0eea01ae2b5896d126e070c02a926700d6225c5278925136e18442878902838725b42f08937244a021432480b50a6e41342078c07125612cc494415d84ee49047c48007017a04fc8fb8c43038600bc0ae91df060a27cc9b4834f0d59070e1408daf14121ab209fc007017a3e240858043074625b40e181fd0a620f5c09f41fd92c625bc31083bd0ad62cc404041c39f12001c0358111244a16a40ae81c303f909de92085ff000e048c1e6927e82af04a405a853710be0442094c5310cad042e15888e5000e2fd45e88889244a0574085812302520d3c7a3412991321ab4859838c82470ee4774410b8d4e22641c6848f091a1422021c00317ea010c3bf40078246001c00181292442042a094c05d000f0adc00383c9065e1f74776830b04ee1ea40ab8019025231aa13bc96304ee25b400383c9056e0cbc18580851dda239426392a526221884562836b0ad61d5c476840511e109de3bd8006838704dc1d04007824638c44b6806d038601bc00341118a6e1c52037c07d00dd03362d284dd1eb623fc40985490a96225434d85d90bae044468784770fc61eaa003c1c3000e38c44b6896312de048c15b83c70a6214dc67680cd04ee15943b18c43044e322c1b383a301c2471447c88ff106e22542a5840b89ba08aa13bc1231c6225b415b800703860f1c29880cd11ca1ce413b93690eca0c147d5850884ef048c1e38e3112da070c3a3874b0a6e004c03687dd0815033609182b70e7201b430480cd04ee0e4c9f443c7838638c44b68123056e001c39c803f078e18240669144838738c44b682b70246001c3e087390bf617dc036896f124e33b44908e3f065e1f748168cb30cf623ec36687c9103a1d9487184230b9a084a003c2b7144e074409182b71c6225b40e18963007e0cbc2e280b10afa19ac6f4896d02461c14003450b891e231a263c2b711ca2fd470d449fa21e23e2204c8fb11fe101657a88951e3e08aa1bbc8ed11e22bd444a8f2704550d0e15b8a1082eb181434e800d06cd048e22a832f0fba0d0c036812306ee1dec0ba84090e8e10140c58ea50026102c9b4876500321bdc7f8440b87223d447f844058686048c1bb877b08aa33b40ba84090e8e25bc03687dd065e0adc29d840b061610142db85f923fa18c2205c2b7018e445c1838c8b052e26ac7f8440986860ddc3bd845502ea0f1e4b7832f056e32cc1e38ced080a02144b189670de21a6c4b04405865e2e3c18581c1074625948008966878f30445fa86051c364aac3434377865e11544b182b706ee275c0ec9095161e40d41d1808512de1fdc2028970868725b401a834312ea1b0c22a845b0ea623b457a8ba90efe25b401a834312ea0f2484a89770bc619b419782b707920c2c042909512ee40d40e087dd08aa258c32586e720ea338c78f8970868725b401a845512c6) (ReplayFast.packedGroup 6 0x258c038806b0dce15942cd877b12de33b42a68f7f0ed101ee02180a311ca0d7c03d8f5f13e61274359807100d61b9c4b685650c42166c5e2884280f7239415880a300f614242818127110d01ee35988e505622fd420e84211f7201ec4f9801f04b202f428280550562028c0708071000e24dc4b686210efe000c4b18c6311ce205c2b5854b112e184205ec53700262dd203dc06b01460d7c0388043000e24dc03d80f30a6e0ee405bc57512dd028e035804302ae239415880a30d320d9412f8e5f141202dc20e84210dc902de28485030266221a051c04300d6055c4728bf50146039407185070a1202f429b80b681c71074071801e816f03144b680710c42001c302852711ca01ac37380430aca13ec2cd8a0d08c24a0c0c284c108961c044b780b702ca2afa07ac5050a0e10742cd40e597ea010c0358157018a258c05188e505620a6430283ed00e21b9c003893700aa400c29b80e512da188407a810b044e1a9400f8475083a06142818a0d085e159408a8701112e24a4495866d1811045621786e712de24dc26e896d0ed223ec47c8bc5178e2bd43f788370492331c28f854b0bd2024c08a89fe821718141b286af14a2100c28140c5818a280207ac07111ca0ac449280430a6e03944b68007126e155c44b40e58f3602f63b18c43044e0d92051c04300d6055c3028bf500e2001c0518133026a01d40968365045e1d94293822d0d4a039421080bc81cb010c035815711ca01c40c284c1089600bc380813e8147010c03581570146100c3528f5f0a11028e00c804300d6055c47282b10c0a01c43579283014614dc00980e501ee1c1c2258d3118d2042a072c071000e010c03581570c0a028c29b852717ea1abc062896311ca0d4c94186e712de171467680e50eca04e44b681650ed204bc47f40e589f604c40c281631481028e5fa804300d6055c30286af018a4a0c00c8071118a141407a840f0aca310c09880a3017b08ec05bc96f0b8a058c017870307b5028e47282b112da258c3028071000e02dc059802b014603dc40588ed181e2594361888081470ce43a7867925a501c60358043000e2fd403880bd014600340ab40a38a62231400d86050842100c200871d250614b429482b50ac6028c26185ca817b01c45fa806b008602f400f812901ca048c0abcf8911564902091cbf500e202f400f812901ca01ac4728605083a11841588185102a4a0c84b9003088200bc0518a4f05ee122a072c04911ca1814230925e817b01c45fa85310086089c05e8503185a0394071c7371f12100c92540bd808614c4038809b0722089c00e80bd1cfe3e24500859a817b010c298807101360e44113801d17ea0d5405e859a8137089c1b083650e6e3e249258a01080e07aa038c53100d6010c00389370d2a01c434c86971ea61ce45e8924106ca01ec00f89f31d1625b404d856501c60614283844100aa376430388971d91038e29884010a5215542d4409b8a62140c200852905ee1dfa03dc0191ebe1cd2035c00700d6089c04d87371f1201ec29880e300e2007c462842108021c7403a8e151886093a038c49d00e1038e35489d908c2231400f407b80d6026c7c482b10e6e010c36f822d044e01ec35489d9141a1184071801f118a14dc009810b8e961d1c14b820680f701ac04d835f06a63e2439b80430dbe03141168007021600bc03d840102ae1dec25e89f30b8a1424091812d0a4e058a0abc09b1f1201ec200806b045a042c017835f0e6e010c36f80c5000e057428485030a6e112c29389b902ad057604d8f8900f61004035822d021600bc1af873700861b7c0628227000e127405a801f0a6e04c4225852702af058c02f85c480f701ac34f809b1f121cdc698810500f6093a09fc5c502c504be44a8ab280f7026c7c4806b0d3e34c41138105083a007c116810b005e0d7c1a982b10e6e010c36f80c5000e1dec25e85c50246149c0098163025a14143a5874700f5048e29b879a8217042c359809b1f1201ac1138043000e24dc0918401097e14243bc8565188625bc4b686210f41048e035869f01363e2439b80430dbe03146988105083a048c3a8824e824725b43bd85c523f1042e035869f01360d4c7c482b10e6e010c36f80c5045a089c003810b0ef612f436789f30daa0a5c2e280e300ea47e4200843f0026140c9ba874c821701ac34f86b301363e24158873700861b7c0628007126e25b444d8ccd030a1de421f896f0a7209a42bf40b58a06231c24e848f0d51026e02186df11ca1ce43e0810b06c6026c05a88590a063eb45fd80430dbe1ce42ff800701362394088806b016a0644224850524ce0c143e085031f5a124c08586a7018a08b43bd85c502e613140b1802e816b010c36f88e501360444085836300d6001c39c85ff26ea1f041168013016a01b47a88c690e9902d602186df11ca042c05a812f244902d6298896d0c42010c36f806b018a258c00388e5013604441138085016a057c3bc896f000e24dc191851d08122bea04dc04302160d8c1b586df11ca01ac0628963045a089c2b281371886007c4b68123005e04fc9128129010a026c1fc86210ef225bc1bb875682a713748058518827f01ac02182271886042c472812e8247010c36f806b044e310c0858363026e007c47280070056048c097c889025d048e0ab9224821701ac00380430dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c49b83b1238a23ec414876719da0a6c7b581c72509012605e803f013a14c402489210562045a024c0bd007e25b4024800d00ba258c0a7809d119e13a401d8007126e318c47688ef11ce303c5d488c3116a205c041892d125224ac01284cf0cda36c462d833a810723cc3cf88ef116a012405e803f0076003402e896312da020c0a788cf2322001c49b82b1266a02444b4868d1212082418d816d018a0dac1f283a306d2015c7b640c5866a0034468898a810700340a7896d119e020a04ec049001a01744b1814f017a00fc4b68007126e0a6c161803b119e14c48c88c63062a0e04477809d111a22d402a81290a0e14142cd81310122109c75283390802037c4b485290ac607bc0fc868d0ee21dd482f40bd92be00d44b6804901471dec0038937006a25b4006806d08aa258c26b803b12de46441d8892122024c02024c049013f062c0384049a05a14c402484210a0e23142fd8bd1200501266f38048813b00ec003896f0a62003449b897320fa095a024c0491f1214c4006809d24ce141404f8019026e208204fc09d24ce027c298803f0b7d027e04e938124ce004c29885050a0e01247c4803b001a001c982899102c21ce4a0a827b0c4e080204ec53100761252024c5310076379c02492a50d25020e12b896e80f70a6c694403b8076003403e807b00da3e143ce896d0a62233c02e862112c6443c2b5808191221f1a03dc07b0efe00ec041807b12da01f4003865f001a24dc001896315da02044678c6311da2074490809100aa3fa2048c5310252141c21384010e39020e006805d013a00ec03e807b001a001c49b896d12c6233c63188f1112a23b4310808312c6184449282951205020e14d8af512c615ac048822b15ea020a04ec67903a602062fb807b0cf200ec03e800d0efe26c45cf81f1114a1efc8e6849d1b8e110a03dc03b00fa001c32f8679001a24dc026803f029e1dec4b783d911f620a4040829b1d66070403d85f721be1a84903801323c221c43a58b0080f7001c49b865f0ef625bc006814f009a0f6447d882901020a6c75989010f3e23e44588af5103a258c048807b0107137413087ef0bca245203dc29b130e243451e86eb07621ef430d83c104d6280a01dc95f006a25b43bd896f0cf2257c22a803512da01b4006814f000e24dc1d8876b11fe22544b184d7067a159c2d28bb3013a00ec75289028087248c18a81dd0c3602ac6548065211e0262006c00d008601c64b6803512bd010e00680431196028c00680710ef625bc003807b17ea010c036836b072602f492085ff013e020c981409fa702027a041c8f9106e11544b180070106038472b81491245027e29a916a81073e240419225010a001c49b809f084902f6871860508c22f5439c40a38c7e003422a87f480f701c4286804300da003422a8963000e24dc2b2876506d60e4c871877b08ea25bc1d8807b0eda1dac37385130bfe1ce41a990aa80f724043cf88fb105220741d8856d0ace248c0ee829b062a1ef452682cd076a1e2c3e88e1680e3010c036800d08aa001c038807b0aca1d941b5877b00d7258c2578937057a25bc57d88fb15ea20a428c8093012a24043cf881d0ace248c14d8bbb062a220c80f806b02fa3c24013409d88aa0af44b18007126e0cf401d892080f71dec03d8071001a115415e8963000e24dc19e896f00770a6c18a8afb013e220c5d788fb11f2060c40e88370a96152401d814507fa1e343f381130c5e03b203dc071001a115415e806d12c619fc0038937067a248c492877b12de027423787e50fee197447c88ff1366024c1f78837112a1f52038c00d08aa06ba035c63b0cc5010e5fa8a0913e60314367806d001a1154003877b01ca3e24021807100f636dc40a404381ca3e2414c800d08aa258c3bd896f000e24dc4f9810f0d9e2824359806d0dce1a5c34c806b121e03f4079927f017a010c2d9842f0ed223ec47c88fd12022ea441b88c30f3e028c5c340f3888203ca07ec007001a11543bd80e51f121a5c373896312de1b3c18f88fb15ea03cc2178c8512c103ce6db810480d70a6401584c309821c0c03540e597ea28244f980e38e72031639b817480e327cc08786cf0d660034038822d005e04ec920877b00da1154003807b0e720a6405e84411fd502f64b1896f0b4a24dc98188fb11f223f44808c0f105220dc461879f0146248c4ba8977062a0c2433683c50de2337439240a3903a258c26b87ef27a6259c4b185ef0bc611941d8809f062a2ebc2a587bd007618f426d407b92de258c49b807b0cc60a6c9608923124a094c495407b926e3fac217896107621f92038c00d08aa258c3bd896f000e24dc504806d111e243c358844d080e1ce4038836501c247ec15e8ced0aa220dc47c8afa80e30a6422a800700e220ac7f5866280e30a6455b866900d7198c021c5290a5e14d4594400d80e201ac373804317ea028c03d8f89248200348e780fd0d460ee41b080bd0aca0dac4b78ced018a16445e3896c818b438c2cd40bd80d62fd4051807b01fa0ee44b792410bfe0b840388007126e044405e806d0ae102f65fa807b0222028c02492410a0a004c03580431f121a8c1b080070bfe0b8485f874b0e8e46fa03dc0a300862394302835f00f61abc20180bd1ebe375a05ec0a311ca0d7c302807b0d5e100c230844d17ea031415880e10202) (q (ReplayFast.packedGroup 6 0x8544b389650676133a05ac049011a02f4043c04f010d02360208049029e01744b180a712ce25944b087050cda0232053c335002619ec7c78278811f1884677804d12d902368c882c3000e252c2d584dd10fa10d4484896912ca24f426e808d05520aac3c888af0ff2227445e8617029606a2046c4dd02a61fbc04688b3011d01ce4b68073006a2ee2020c0490082031405e8087808a258c003894b12de029c2d2856712160eac0b68777010d029e022896312de169400387db0b150106020803f0092259c0248041018a1dec05a800712de0cd407782af11ca03442c588ff112a004c37892af12ca4004336870f0f8e07042b280b11fee21641739407014e46e4845874721320332068c59f19de476c4448eb4816b25bc2ba893680831dfc19a80490082034429880b481a3001c3a780d1036e06b406e85070a0a389c24c940d2379037616d897e81a3000c00380d10bf218b4a18850b0a0502d60018963018a01243a380b501a217e40da81bd0c6224bc22f40b592da18842b58007016901064b6800312c615ac00380c50092010429887470c4218cc05ad3af0fa623c2020c003018a012400380dd137201e406f8b7305c6010439b915f0a4e002411d889b0169037e03c8003000e29c416c839f11ca3e2c128818f280d037627380de818b001c19b80c501ba0dec119853700ee17243bd81f501bf0bac538858081bb02f406240cb82d61572062c0c50bf2012415d40c5800e252c4b78049104a258c2d280a3126e1dfc05b80bb13de342205dc9670bc6259205bc8f725cd017e02f89628147012441289630e26037402fc96f12c2257c4b2825312cd0126024805f0cf21b9c0a785ff0b59020e36485690a99017e02488c90106017c02689630092028c003894b0c3e1dec49b896f13d6169447f88950a41017e02480130146001c4a585ff066a19e430f805f0ab21ce449b848112de445c14c915f13d6070422086d111f623fc64d8829112a2ee41dd80850a5e29fc2cf841112c5028e024803f0105023e34689310d1501260248960810701244b0867912da00d4003894b206e275c19a8a850efe242c9448bb900062a244b1407392da00d4003894b251211fa036c0030a2a258a024c06d00e21434036884b00da143402482bd12c616ac003894b0ef625bc04189370902332468487e50fee23ec47c88ff0bc20fec2178093012a20a44198895010e19e433281c1207a01cc14384a107be023c26685691e85023e1518c49068a061c3c68d2504161eea039c04912c61dec4b7806d0a1a001c04184810fee02142d5894b199223fc44a808702ca1f9421782bd126e34242f083d50b8a1ce419b800722be3e1433c85590cca1b4403980d502c6079c004839705d5021e3a485d880e701cc065800902c5020e3bd82af142225bc0248963029e15ec34d404980061dfc2d5800312de001c4a58cc911f621bc0368083009a17fc286873922be021c2ac80490aca282c3b1895f269622e2043c04d08d617fc8ce8867096a19541f388631415020e001896f0b56001c4a5877f010e020c664408786320132041c8ff112a23e441988fb15ea20a4286806d000625bc2a085ab000e252c49b8fed006a13546bf8f051ed23d9c4b68d09012611e402685e1122219d406d406d80da000c003807d00ba17fc288873922be48842358ddf065501b6041893700fa1434036877b016d01b62a9806c810701b42ff807d0a1a0abc445845e80db01f40368085158201b4047893680db258c78f887915ea2a2c47d814f12d23d6c4b7877b18ea25b2024c0070175011e000926a80770bb401d89610083000c0038531007e01040c885a900920244a0681350a02166c023848f11d622243028230809314c433d813d03c1010601f902d0c0d00ee003894b0006258c1518961029e25a401f896d0ad61adc1d28373044623bc47388b51062330c8d48933068d00360c681a2800f001c01a896d0106021c30580a2800f020c22a896300920af4043860b00760034003893712f225dc020806d029e248c37e80de80830124041803b12ee00344bc845512c60af40438b5d0c16001c49b896d119e053c3368cf708b631d4887887f0956228402088ef11ce210445f845108a60a9417882ef039222d440b8383002d020e0248961010e0314006805d0cda020c4b1814f09d200ec5ae8007009224dc26e80e512da188407982b102362bcc11c8537022d03ce26e866d18c623b447788e7181e2ea43f788c3116a099c40b84cf25da316c14d8db10da6005c49640e580da021c006805d12c61374041814f018a13a4003893712d2037c4904083810e182c00691c9018a012435a8987010618fa06fc29b0955031601d8966810f01244b0808712de000c4b180c50ef625b44b28007205a13741cc40c5810e25bc05ec95f013b00d493540878076001c024800d0ece2b3c4b6804d00da021c3318acf12da01b4003893705362482043c049007600345678007126e0ec44b691c512021e7c47d8829009a1d9c6768963029e027414d8f6b142e0c5405e89851306261c18481c70bd6186c816890d19520f040b6808706d60df45958cdd0b062d8c2ed40bd800e24dc567896d013a012401d83b1238a23ec4148317017a00ec4cd902d122502f6567808312d902760368920810701b4490800d009a258c26e80490076) (ReplayFast.packedGroup 6 0xfbc3b740c78666269a062c605102903062fc80da817b180489240bb864e0e2a05bc737125d02263968088816b4fac04640a7a1ea0232039c9c100e5028e1908920814317ec2fe8e1a813f19c4325409d814a4932000c0010861025600080d281230004812408f80024762046c001135902260008944810f00044b54081800214f203ec0010a7d01ce000897a80e3000433e406f8002267a036c001137501ae2ff8fcc80cf115c2a7403d99e2137401e8dbb0fe2204c2a5405fa80e216490b850680bb23ac0018327055e239470d8889244a0c2c1728159229101460b692a6809f0304330404d908e21dc2728ece808f338c3ba8c70808b179c2f481f68087000487b80ff12890106562942d056500fe0018f1f12c500ee0f481f3206900d60008782804f0e3c30e40078f02000601f805f126e00044b78027000e1dec4b6803512e201f401d8984800f009c01f80071296017c000896f01020db449b83a5121a010c654402780be24dc0408315000e252c0138829008200044b7800312c60e94617831709ba0bec0498045008e244c3bd896d0ad621cc56c8caf0fdd011e02280071296017c49b83a501020c54013882919d600044b7800312c613740208c2f008e1fbc322805d05a5011e2d5887a808b001c4a5805f126e0e940408315004e20a467581c1000225bc001896309ba16ac57a8041185e19e44fa4027800e252c000896f0006258c040836d11da2984935400180be24dc040800712960db41d2803f008230bc000883511f60d148e28be7041219e4373814f136a17fc06086b0800300fc4b080810002017c49b8315000e252c1b6881d183a06941d28829008230bc16680ab1d6600fc2d5806f161a23e4480879f0c36009c02784e91a52137c2f38d18804f017c49b8081062a001c4a583a506da2c34480879f07c60a345a18165103a000460e81a710523b8c0208c2f1d663c2430d8cdd0b56070469e8085033e0b3402a8767007e0ce406c81ff0a6e19e42de804500d500064b2805f126e001c4a58027196e000447d4027807e1d9c3108ced011e25b402380508003017c49b8081062a01040038c2f10523acc0e0881d0002252c1b683a5007e32dc2758901009a1e7c794400180be24dc0408315000e252c1b683a5007e010461785ab161a245c47d88f9120202540498baf103a20cc000879f03823c241a2896d07c605fc146804d009e011c4b184dd15ea009a027cb0d12021e7c18a836d1e1223ec57a8917012602541d2808d09aa009a026c67b000e252c19c81ff033e3072023c00702aa0132013d285004d010e0238840807f010c01f809e8087019c3bd8007129600fc027863b008a017c49b850d008225b422d8035256a0f4c944892311da23cc18a889710521e7c6be804280cf001c01f804f0c7601144b1805f008230bc4b785a5197623ec05d89ef0fdd013e4b380411242001c4a5805f007e013c24088c91706257a027c03f00be000c3bd88c900e500fe286805f126e00fc31d803b009d00fe040803f0c161434033896300e2001c4a5805f126e0c541b683a5008230bc000856b0a2a247c4138841112e2b6c8c98167070605e455e81ab024a1fcc3e78e1680cf000c0c5877e807f017c49b8041000e252c033892b007e23244b6804f0cbe01b4481406780be24dc18a800712960db41d2853109d20104617803f12da00044208a811702186c4b7800312c615ac530889711da239c02a881d106204a42838091236a109c03e80eb07da34a44cd405f80be019c044803512da062c043853508b225bc4b386f113522592043c067006a25b402f80890ef6021a044c9d700bd019e02f80670112275c4bb408980be0224895806712cd0226027805e80e300fc4b6406780be0104003894b12be019c4b692b500e20cbc3bf8a851242259400189630cd60a7400089e90bc643c425686c30ad6022445488bf11de239c45081a5034e1b4c6b188b51062205c6a6833b142501c6493805e80cf00fc02fc05f12be019c4b38961006a25b402f8067008a258c003894b010216ac31f85671992094c327406780be257c02f8041000e00d44b680a3066202744b7867903b2065412a80a100ce031c038830f085e196c2608445074606fc1448ca312c61f944b040a1832a076433c83310bee1f6490380c701424262051c05f03650236a108970810301044904071865e19e438d405f8082017c490406f8756350a02fc00712960a7402f806f205a01c44b7877f023a258c4b092af0b1e2592038c06f1d4619ac816805f05da0104003894b0ef625b44b2942312c101be037896f000e252c4848961255e2b0a037c0071296000c4b1877b12da18842b580010101017e02e801312ce0cbc0208679104601ba02ec07d12cd0126692808280830124046804512c61d24024808d008a01040a7805d000e252c038903712be0af401a896d0ef625bc02f8ced0ed2259c1d585bd0c1623ec47c8969099a25844378e3709b22e6415482ab052501c633d808d00e21dec024808d008a27bc020919112c60174003894b12de028c4228d09126d023602e833706f608cc29b8077073607d405b811705d6457c2dd80f480bb0104024800712960cd4046814f014e464402e8963010e02d4274803f150a25b420f866b0ad6088c47688ef11ce303c46188b5102e25a43468211042e))) (q (ReplayFast.packedGroup 6 0x141c11d89d880d7007c31580130086310c36b822509fa501c3028bfd00f21ce406e80af05ae110403891be8057029c079852f005601aa03ec44101bd010e00f8c430152007c3158007012a021c161807d00860abc0248ad705d2067c58b8964808701f400f862b188603bc043805d058600b4329829922be02ec0218937232202543a288d513f225944a58967186a04445bb40438b2203bc021844109f602ba05dc0810a0e25a4979896480fb007c62193c900f2007c27e8e830c56164462180ef00fa01c40ab407d93ca010c8b04079810e017400f862b012a1d1446f889501de15944c787c6808704f407e802b09762ffa016c5910ca2310a013c9e31875007e00f8dd5000e00b407180270c0a2ff2016d1510122007c6ea87650d660254043805d000e1d1446b8aaf081e00b44b290cb12cd00b66ea87651eba10047138a6f0581009e37d936900f2375407180bb01a2142430284010e720354884802902e203fc09c401f810e009c3b280950d66007c1578ad712ca2c5c0cf9292803f001c3b28027012a03e4043805d00fa010c8a8874511aa27e4016840f1eba023c20080af126e13fc0ad801f0ee21494297402d8d66454437d8509020201c40bf859f002600b439c915f05b60562016c01302aa00b40148fcd213a14ba0bfc095232225a43a288df112a235446b88b112ce1f1c3748cc30ada252c2a183b282031bec2889407027a124407e91ed1cd9010e3b28027010e017402180770122126c0bf86e080871acc04a874511be1f7c0688055008604040a8c40f0121040604a874511ae2abc65c896880fb001c01380f90eca0ac40a891510e72004c03e8fab00e21424080815582aa0b7c0d685b482031bec01680291b5e066c080860882ab1bdc100819703c505461588765004e021c02e8949012a1d1446f87df11ae2abc15886b301a201540218ad72012024200cc8110031038e3b293691eba01e428440d99d0a0e3c36c8423047e1d64284404f81ee1c0402740d59cd6054459440bb871e0ac441c93690daa01e471281ad01c502a603b817e803f142403e849b1eba100400f8fd1215901f67d589e50a11009e31580d90cb2009c03c8a8d264a1d94211875880bb0c4c0c0818d015202c40c685910626060404380a9000e0abc39c86590bc20074161807d0192025402e9113052e062c0cf8b17064a244202ec0a90302063400980070b220c4c15787390cb2032403880bb0df60f241e883cf00ba035488b8155060e44ca06ac01b055e0612058c591010202c421440d181021412054c18d0b220604157831304b601dc46081ad0a1210749889225015203540f380d0831f004c038818b040607547a8418d83020abc1898e8505ca0b8c03c93608317004c03882068163074405841858a0a142420e88e30602386c0dc80f324490606120808682ff0e5445c414d829a3f920bac6310c6e19ac0cf86e282c7169c4ef4161875a0eba0afc32111c21e7c30d830282bb2bcc4fc85a109c1056e4b2806d23221d1446b8aaf0e0a18520abc1b72296004c05781571f9a111c39c815980160b5c8df415780560ae20aac04b16fd033624180cc82a717dc5f0414f89ae1cf42b38b3282931e1c24241458e7a227c16a88d711ba06940d388371162230c133833a827f17c48b2413d8c0211042064137a85a4d1445b413590d2386c62291088193030c064412f88ea04bc23d4133804e0e3c17282e3285a049a097c20921c60d82096c3c9217904a635d86b90f55049e44c8daf001902b61c78a9b285a46c2053c15b01e502360b581670f5901be19482af11ae235453a8af3171a146402a8085245a0c34034c1e701a90126046807d12420abc036812d014e01a4193804880d301bc3a2874300d22442053c06f00da0abc194873d009301b48c886fb11ae237446a88ad15e63c7c042830d0616070483983c9094201244e693d880932bcc79888370b42137435a86c70d8a26944ab84350dda378c6a5804880fb248440889210d66006438240698d6a029a00ccce3055e1bec03488e51bd2222470d922509a214bc0ac907307921dcc25c80f30032200a034c2af00d20ee43b980ad064e0c2a034cce30ef241cc83a82af1bd21ce43028e1b0a5e14ac25c807d0c52200c03488b8818741cc3858ce103010236093812920e61c2c061870480df023435a806e825b261c35a89828253446c49040c999c239b43bc9083019200ba093c3191241025e25284dd0876216c3eb80971b76152a031c43b00c61f3442d41258bfe30c2091c8b1106e1ccc39886910682153a08ec47d02ce17542e989df0a9221242ad411b8dea1bcc33787c30f6e213c29190cb0d8e1c640d8411793a2237c44a88dd115a19bc881856717d6105431c8439022a216c42a80590f2a121413341158872215c42d8789038a1e52088c2f5009b274446b884709ca135c43b88e10f3e23544fc8aaf0cde0be40e38787109a013452986190d8a1062026c2f9038e2d4c026410da07e1aa2022c72f008903962d080e48087010c9c7410b8e62146a084c70b1345041e00c8f22820b15042cb40098a820022080c541020d03fe2a0810c81fb150423840f58a8211b2079c541021103be2c48962808b1cc402240e58ace10f206fc73703d9036e19087fa81b318ac13640038006072a069c66f26d50346434832c819b) (q (ReplayFast.packedGroup 6 0x5a018d191108e235c012c06d0e7d006e00480a3003e001c49086fb0c76009433f803112a60a741b6801b2256260c3a084dd0b42235c46a881b108e2bcc59f82cd02fa3cc46e083fb007f1e442fa401b8012001c4908031003e254c1b680250bfe028c37d84e924ee087c49f803f0e72006c025809500d613bc488403f93061d042d088df02be22542b48df28063001c012801f006244ac2ff8701019e284401f827c805b179c75587910f8a2034016929480630094004801f000e00c437d84e309ca30bc33f80a3124213a433989d111ae206c419864700cb252c1b68b3f144606946b1878710121f1494a85470a8a23647234031804a002400f800724ee19fc05189210df613a400d8031012a30bc032406b9de6129c70a40658e7e235c40d864711be225441983dd108e179c75587910f8a2034032894a803728442ff87010df6066489890ab0d62006c25c80f480cb0db494a82cd005b349410e8e46804b18ec00480a3003e001c49086fb09d200948958c2f005a254c10f899d127e0db43a0804311ae1cbc419800f0399010e1b6874111ae235446f814102be206c41984371aba27e444a84c9059a285c01983b6805b248437d84e901461d04617802d09c6139446b881b11c21e7c46f889511ba230c02f895712860a0c1b6804280bf19cc27184e5113e173c7b786b5034a190c6b187870f7621342d385228087186c654807a805b1d0446b881b11c21e7c4198847085a179c4ab894305060db430d8ca900572e8c075807a804b007c00480a3000e248437d84e9004a00b2005c00b10d2180c37d8f311e3e10bc04281db005500b63a088d7103623843cf88df112a2354579898312a626742d0806909ba0a7459f836d269a0624166817d1b821e1c3e2806502da2d3408f40258012007c00389210df60094051874111ae206c470879f129e4cec6c38987167e35f41b6884708d2173c01640258012028c003874111aa2bcc37d8f310b42237c44a863b09d20092015c1df133100964b48f6f0b9e033200fc08712ca00ac0048043000e248437d8025003e0254274805e803f14cc5fa883b08c6310c2c985910ec6089c04d801f239a03148264025800e0254004802b0086248437d84e9004a017c1e482b717ea131c472831103aa04d467181cf20e9009600380950012028c39f88d7155e00ac470879f11be225446a89f911ba22b440d80430a1a248437d89371212259c06d85e3004a01ac013c5a70b46009a02fc9690e0a05144b3402b92ca001c021802b056e0322015c043000e00ac50887011f12286c22080bd03ae338c2b1853317fd00ae00480071242028c04a873f11be225446b881b00861bec274805f0a6600ac1c3859f04c624dc14d864712d201c47b78565081e355202fc0950e7e237c44a88d70df607944b489091ede227c2168d5d043a017c20c406b80e205b403585dd15a21c7c09040798ce61d04470879f11be225446b8aaf1f861854162872080ef19cc3a088d710362abc06d88df112a23544fc883705360c24423887700e215a42b685430a8a1ebc0418851034a148c7e140718bb2175c26584cd011901ae14d816d02d2177408f8cdd094a022a02fc4e5034a347202ec74111aa2bcc28b843511c21e7c46f889511ae2abc08d814d02ce2bba013c6730e82237445688d7053621dc7aa84e5022a009a021c08712ca002400380a3012a010c490805d00be0adc39c85e112c21cfc46f889511aa2bcc46b86fb09d213747988f1f00d20f7442382a112ce16bc21a814901f5017e4b086fb09ba24dc14d8f550bc6259a02ec007040a017415b834318220f2430186010f524a9459e405d800e002405180951242258402f873f11be225446a8af313f2235c40d86fb09ba3c7c0a683dd00d2017450885ff24820a641f68647108e24dc04983ad008a1e2426489de80d305ac2b68b1080bf1cfc46a8af313f2258437d8f31085e01747a481c11ed624da02ec6fb09ba24dc4b4829b0859010e003898f0df500fe6f481470e7100b63dd81a51ac500ae294852b0882157c9c040298a1210843119228803f389c7d686ae8013017404380091d0a0e5c2c880d9003e01dc8a88007012a1d1446b8aaf00520abc12d8329033e00ac042802d13062ff428485e118a900b604a874511aa2bcc01f402b86160c341e8816f00d100a602e800906d6021c742859101b2007c0038095071e00a436a839512ca45443a288d7155e01dc048840f1c4e02dc1c49026805302548a8874511ae2abc014821f050605445ad4029812a45443a288e10f3e11d41f183e50052261c4c185cf019500a64a586fb09ba025403b8509126e1074151915f15ae3d5200fc0091d0a164406c838f010e017400f82af000e1bec01580290192056c207850902060b740c7402b8012007c7428327016100a61578397071e37a447288890e72386c0159224803f00241c7805d010e0dac742859101b24efc04a874511c21e7c10d83e480273cc45de89868013007c62180a9000e010c00f8c430dae08943158009055e0064472808100bd0026035805d003e021c3158007012a1d142c981730026010c62186d7044a03bc01686530e6e457c004807900fa01c4053802903c61df446a89f9049a1aac11d8085126e2ddc4a540a78e6e2ca41dc9133044242aa03ed15f0e0201f203cc0810166) (ReplayFast.packedGroup 6 0x3afa00ec0070df619cc39e88d7001e135c46f889511ba230c55788d5113e1ad45ad801d126a173c1df804d8c8618e43dd401d800e1bec00784d7085a0a6444f819f071e3c0c4df80552205003e00480070df60b0c339873d11aa27e446b8aaf12f21bf449c85e5113e0c740cf800f129a0e94151804d08360732007c009000e0e3c1588f0305c6003c41c923912b200741998136801f0024555800e803f0a8c00f834701d62d42057ca751b6a29d426b84f3082a0f74688808a815305ac1b883e4814f1ccc5e5409b8aee1be2048c83709ae1524045845300621f9a045c4d714ea022a047c9c9126d01ae557806b0d8229d42f2873b1ace211c1508e9909ee0b248c3408d91ae211c46e88ad11aa042c78384370515022e41b84f50226395a041c29b1d8501ae35f806a81034df4921407d8f5a3d84121837d262d01ee39e89c9011101d67b387ab0aee37ca035c6c10f55019626b85732469013e1f78114809717944fb400f871e0ac478182e30666003a021c31d186900f67b084850e4d00e626b89d111c21e7c46b8a750052161445183e50ae6046467e402989ae15ba00bc0950e0a185a007d345285a3222004c0870072002400389210146005c00786cf0bf200a4388873f11ae2354470881b13f21e7c618803d0e72252c1b68a2305fa10842118869008608d40e7810c8087248440d8b3f01461bec27489370a660e9405582ff00561ef4657403d8e221cfc46b88e10f3e235457988330df600f44a54029802e003c36780070072002449080a3024a010c1b6804b2256276c93b8a790bf2206c41982fd084600a2025c5f90cee013a021c039129500a637d870101ee1aac07a8209097610ac1a2400f8072002400389210df6028c00b84e9001e1c4439f88d71036010c4a5829d06da2cfc511819f00aa00a44b38969126e17ac1d2802a80531bec6f2802909da21a470d922500ae03cc2c9918280531b6c621802880871c4439f88d711c21e7c46a8af310661bec4a5829d007b0db4016801f144625842d084dd1e62370442389670bde3a1a007c04b002e17dc01c8009000e248437d80a309d21ce414c803d2256252c4b48937074a0db43a0804311ae237c0a0815f09ca138c41988950992003c1db403d8bee1ce414c863b0c161d0446b881b007a48a421082fd06da252a01ec74111ae206c46a89f910661bec274806509ba252c4b4803d126d01964a7893b06da2cfc1d284b119d5012e00b86db18861acc2fb80390012001c49086fb014613a439c8299009644ac4a58969126e0db41d28a7b081e1d0446e815f089e15a42668488809717dc39c82990db6310c546804b005248a403a80811b71012e37d84e9129625a44b0893709ba00f61d280428073005c00480070146019400480170146001c01c804b12421bec4b389690ce2275444285eb11ae237446a88df1036230c4568af30fbe2254035814b0aca00f44b08bbd085e1bec03d80710f8e098c299856280f72ef4217859f0a5214bc2998085121205b45aa80bf0bbe13343d3403d8b4201a42d792ed18be175c01e84cd1bdd01ae3b2836b21c60e74211850909f2084c02a829b02ea24dc2fd85fd0792499c7e2404b867a2484359896712d219c44ea88850bd60b4446b88dd099a22c446188ad0296012c5024039802e13c400380170ebe2a3436c803880cb248403285f90d9e1d941b590e30846142402a817480cb17e436786fb1886164411381071ae6224c21080f480971acc546868d021e39f440287aa80731bec4d88421021236e428480fd00ea04f40404031853e12da016c0e90751007e1d38e428037104c4ef4017810e007c004800712421bec27480a30036005c4a9899b053a0db4036873f1446235c46e88d511be238440d883310ee230c45689f915e622543cf8b3f1afa00b4018803916a62d34123823d074e05b432083490f621f2c72340398bc22cfc02a836d0df600e439c8869195e42ec4888533014a339a01cc9830b42370465740319afa0db414e90c3156a13940188d630f0a1eec1238640806313744c1817702f219341a4842f0a8e151458d85c2805b254c40d8b3f053a087c49f802b0f7a02ac657402b86da0a7440d883310ee211c59f82cd17460d14272854701ce15140bc88d90f1e1f2c9a94025853a358c692880906ea1eba00bc01700360024051801f000e248437d84e9004a19fc036873f11ae235446f881b10662bcc44a802b053a0db40188647059a17a42f1802d01d642ec0198ba312263c7c1d1913d0b7100ae00f894a804b24848c8802511ae00ac018c92106da0a7437d84e91036211c3238b3f059a139427181a51ac61e3c3e58039004a0db446f88e1112a1e7c6be83e5074e1eec2d1837880571bec274895712aa19bc39f88d711ba2abc41b88b1118622b4360802b0d6a22ec502402b8cde255c04786b50d960cea00bc01f001230bc00d80a3000e248437d84e9002e19fc036873f11ae238440d88330f3e191c015884709ca138c032402b8bc6179c4aa894105fe4b2c1b680b90c3600aa00bc01f001230bc00d80a3000e2484018802511ae206c37d84e309ca13a4470879f002e0db459f82cd034a1e3c3e58039168624da01cc16b0071005e46a89f911ba22b4461881b0c8e22c441b8aaf0df6138c2748957126a2554184866f16b61ad437485c118b6)))) (q (q (ReplayFast.packedGroup 6 0xf240018683158a01040998473001a09fc2c68310803b004c600800e802b159c27984f50b423cc478f905b1326383c04b4013800e1bec01b84d7001e004c00a80c10cd6159c5f5840f0376374a00ac0070df600dc26b800f00261b3c1c782b11072270c2b2801c802700bc2698033005e001c009850d0df6005402488d711ba235446f88e1115a27e444a879f09ae29d427a84f3003e250c05a89570506269431c84cb186a0a8c05583f313c5007e26b8a7509e618e401c831d003d00e649a89410ce2132c5de8e3707de0aac08a401f803e38dc15386710996013c5de401f92aa4b2c02180a9003d00762ca8cfc80330acc4d08c14802700cc01780070df60054024800f0c160b0c04784d711ae29d427988df112a23545798013128624d403f893b128217ac71b80391ece383c09f81288027237c44a863911ae23843cf88d515e627e446e88ad063a007400c898712ae19c4009815d0085006646b84d71c6e1ff433880188067005400780070df60e3c15889c3220601542bc402f800e003c00a80490df600bc46b80c7192d00be26b8a7522a613ca00ec4d714ea13d4279801d074a0a8c61a80a90156211c1f98183003e00fa00ec94f0b42132c7078046802b0124003800f0df61d9c004897912720c743a088d711ba235446f88c3115a27e43ef8895003a00544bb802f1c6e357418484e512ee25e40399257099628140a589e30b4e01c2017c00912ee0a64151894d071e01cc50282f3037603c47818051121500560038009127217dc00a894d186a2ddc0e0808500a614bc334870d19c5007e1518d5d116220dc4198437108e007c1b7802f01d603a4692833f16561ae42c3402f8a9e1a241a5401d863a1d04470879f11be225446a8af311ae20dc55483e112e210dc2d081fb1e623c7c0348aeb0bae152404984a508a62cac3c4878f13be05847e48b53041a1fa4147824b06de03b200cc5eb0119005615889da801f001c37d8009001e0054157801d12ea135c340856711ae29d427a8055003200240038015003a25d434088df112a1bec2b384d713061684588802f0b85007600a82af000e003c37d8049006e135c34088d714ea13d402a801d003300643b091b0803b00dc00386fb0092003c00a868111ae237c44a88d511ba22b4461801d05da0c64036804b09ae1bb42658a7509e6105427a802915e620dc31c80330bc6459442382ab0f12277c3e18271007a01a408a404b89ae235c53a84f511be225446a8af3129e1684588899302ca01bc4834033930a16847988f1f20b6264c04b402f82ca01ba00ac007001e19fc37d8009002a00cc4ba893f043e254c03d84d70ace0c7415188d711aa237c881884714ea27e444a80ab09e633ac31c84cb005e0fcc0c1803e8067005400780090092257c49b80070df6135c03d88d714ea13cc46f88950c7213d4470879f11aa27e446e88c3106619fc02584cb0066178c0314033863a10544fc84d712aa010c5bb83a501521bb400f803306de3a62025c31d000e1bec31c84d714ea13d42798029155e19fc3b3863b0ce6132c03187310c1e184c75f804b0f6e1bfc02c803c80c7135c53a84f3082a13d40148837108e0a8c05387e710c2044c033404784c23cc478f80690126018a00ac01512c900be39883f522e9005601b8007001e1bec26b8049071e0ac424b83b9002a1434023859d21361de4036802f07461cf45f584a111ae237446a88df11c2105c20a8a75115a27e444a879f09ea015478182e5033e0c4c31c80751282045c2f180d3041e050c10c40758562015417283130942011c05589670bc6278c3268b411fbd012e30b87311b5602ca00ac037000e003c37d84d700920ac41c7867f0ece01ec46b88dd11aa237c5578a75118622b45798895005213cc27a8639082a015478182e5033e0c4c025806d002a01fc49d894109963d9c6e085e3131a37ba00ac06d09ae13cc20a802915e627e4056860f00ea02c426586c7022e050c00a40b195e63cc482d815d0e3245ba03ac98509961b1c2d08f31057e01d2056c06d0c72185c06987310b723afc03484cb0dfe08a2025c007071e0ac424b83b90df617fc4b088d31fa1012601b80070ace1bea01bc00912bd003e0038009001e00dc4b240398ace0aac09182a9089e114c68f403792d2257c34086fb09ae235c2f2884711be225446e88c311622abc46a82c300920bb401b86ed0556159c31c812308a611443c489df042a1bbc34640378ce6012c2e7814f009a05ec01b82ac803b0abc0038009071e0f2400180ac801f001c37d8009001e25d44ce893f00f6135c2b3831d11ae235446f88e119fa29d44198837116210dc4fc88950f3e13cc31c84cb003a087c4a980a919d602ac1518e371aba007c3c4878706de277c0948b2b0dde0854347401d8df6159c18e84d719fa01544ce838f05623c0c09380e10a9e395c22784530b3e426c0068f99074602ac68f400f800e1bec339873d11be225446a89f911ba230c46b800f09ae007419e86ed0ace132c0588943016a0a0c31c82a300723ac4059cebf13bd02c633984d70ace2fac20a84cb0d6a10b4155878d0099007600386fb0ce61cf446b8a75001e00a426b88df112a23544fc88dd118620dc00e8943016a255c0a786390ace0e3c158805517d6132c7818415024e03842a7845710ca21843ca80a71d62) (q (ReplayFast.packedGroup 6 0x16c279840f001e00444a184cb002e357442385f30f121e1c4ef812905221bbc39484cd1a3d005e00386fb00062484190874111be22542b384cb11ae29d426b84f32206016c31c806511c21e7c46e88c3116220dc3b382990e6230bc14e829f107e024400982910dde0fac1f185d307461ca409786bb0509004e6c783c320d90046881805b0e82235c46f889511aa2bcc4fc860b001a25a2007c00b0d9e054a006c29b0c72159c53a8d4509ae357421b88470f121e3407287d10fce02647eb8e63001e022a005c087000e000c051800b002200344908013002e1d0200cc5670996135c27985a11e3e383c04d8c21038a347a00bc8dd11861bec46b8a751336237c44a86390ace363426b84f300da132c00288e10f3e22b446a8017003619fc00c40058bda17bc3c480050f86214c6ca401b8df629d46a2891109ae211c8618299025a254a00cc8d714ea135c2b384f300ca237c44a88d515e620dc4c1802f0b422bac70790c30136128c2a4401780da29d426b856709e6266c032899d139a46449a690c1140a024470e883f1e1201f2009c0110006028c005800712421bec3a088d714ea019426b88df112a206c0368567220618e46c684f313fa2cfc00980170c8e007200bca7509ae159c27984150052019441b8031015e1f9c43085a301ad004e53a806500d5004600480030146002c3a088e10f3e237c44a87df11ba22b446188d71066206c00682ed000e248437d876712ea171c4bb866f00261ccc1f084e509c6191c02f8979002e00440b5856d0c360dfc2ec84cb156a0b2c2a3800f078606944039294802f1bec09d85a702ce00b41dc811f129a12a44ad87868023002400386fb000624843b383e100be25e440d87330c8e138c33788330022253459f802b074e06946b1802509921eea008c009000e005c3c58010802700244ba800b12ee19bc2e3800301461d04470879f11be225446e88ad001a0bb400389210df61d9c009816b0ada186c1bf85d909962ad42d390c30785004e004800700062484051800d0016004c3a0401788ea35c487186e7095100461e482b70f4a1f0c7fd81c106220214052890b02da004405f401391ae237446188d515e6237c44a89750df62abc4bb866f1036036c0098971002e171c470879f106e0f7400c884721860a8400d813b0042008c2d38167077201e46ee84a90f560dac3c383e507e2345a00dc8d707ba237c44a88dd11862abc01386c509921b2c00d402791c21e7c46e88ad11ae20dc3d5878b0fc61e1c3e180ed1ff62b4421983f71ec21edc2e8826f07d1004e40d8aaf12ea036c4bb866f0b8e1bec2d08f3100d2017421a8d710f5e00c4009401792ea19bc4bc86fd0289002e00682ed0006028c00386fb001218ec013800b002e1d0446b88d511be29d441b8af3112a18e400a912b1305005e0058009000e003400180270146248400b87010bfe3ff449086fb01461d0446b881b155e036c00ec74111ae29d40328aaf003a0f747aa82a11d32121a00bc0270df61d0446b8a7500ca00a440d8aaf01b61eac2b391031b1a13cc98f8eab002d002e0048007001a009c0058974804f1d9c89583e08017002400180a3000e1d0446a8af30df6002c0ec8f49085e3cc44b880c319c2458a005caf3124225e42f2842d269a0a644a680c9079207644b882050326002c3d4400d8006001c004800d0146248437d874111ae235446f89f9112a00f401384d700664b0449f899b0ace18e426583091b1a1eec43b8f19108d00ce01384d70065009e3a088d7127225d42e389770536211c03b84dd004d00f637d89ed12421bec3b3803d12bd00fe2b384cb09e616847988e0f0136271a01ec0a30c761d0446b8a7500ca23843cf88df112a23544fc883711ba19fc01992c1127e159c31c88471b1a13cc2658039012a0fd44618e1d1ec2199c3958d1f023a060c0c383ad04e900e664386fe80671d0446b881b155e0f7400e8847053602242b380db138900be46f889511aa2bcc46b8a7501ca260a00ec7310e82235c40d8a750052191c1ee85e700c20b3c3068560801b001c37d80090ece000c490800d003a00bc2868032803b028c1f0801d01461d0446b9191108e028c960829b1286250449d807f163219bc436806b11ad003600386fb001a00bc2868003124200ce051874111ae29d403280330e82237c44a88d513f2235c53a84d70072267449f85672206351431c8d5d086e132c6c6878d0f121eec3e88e1704c900e63a088d709ae211c40d8a750bd2179c014864700c2440a019c74111ae4b0414d808900d6250a017c0030146001c49086fb001225e44ba801d0e82237446f88c3112a017a006c63b0006028c00389210df61d9c00483e1003a00346c380a30e82235c46a88df155e29d440d89f915e6225403280e50bca00a44a181fb01b60112006c74111ae235446f8a75106e211c57988950536003449d401d92f224e44ba85e5010500662e3897721862532009c5c7108d003e2d181628007021c0078013055e1f0400e84d3000e003c009802f0006007415786fb11ae29d401b84d70ace13d42798055081e00645fe85fb0142489402b80f3072e04ac17486250ec900be00e84d30012001c37d80130ece0f8401b800f11ae29d42b381a0803f237c44a88d515e6235c41b8a75130a003631c801480070abc0038009071e) (ReplayFast.packedGroup 4 0x182c00a8003000e2484190874111be225437d80370ace003c46b801309ae132c881805b14ea206c04088dd118626946ae88470be61e343c381290e220132002c003000e2484190874111ae29d437d803709ae159c279840f2206016c46f88950c72206c040801311ba230c007800b0c161d9c006867f0d9e17e46e98001033e0b2c1be80050e82237c44a85670996235c53a84d709e6440c02d8d4511aa2bcc4fc88dd1186250401f8039002238743c5400d8e82235c53a84d70ace13cc881805b11be225431c88d515e627e446e88c3001a00563388005800a211a006c9a5001a2502009c003000e2484190874111c21e7c46f889511aa2bcc46e88ad11ae206c53a800f0df61d9c14c87310e660a6c14e829f002a02048818d450ace18e416380170996004c1488f0907c60e8c139809f122642f400f40178c72159c4a084cb002619c455a40158532002c004897700e600543e08978802b001c00189210536002449c829d129a0f2414c800b0df628140e08311010a3c7c4b880a10e71003e007800722560bb437d800312420c843a088d714ea00dc26b88df112a235457988370c76002c6a28639002a08dc48640118fa2277c04c8264801f001c37d800312420c843a088d714ea00dc03284d711be225446e88c30016182c88185670c72))) (q (ReplayFast.packedGroup 2 0x375400880190076253c3cb8907014a123c082812b026208ec9d186ab013a3d32008c00700062484190874111ae206c0058a750df600dc26b856709e6103c0068dd3033e2cfc2fc8005001e30444aa400d800e000c49083210e82235c53a86fb006e135c2b384f32206016c46f88950c72004c46e88c30016) (q (ReplayFast.packedGroup 1 0x2bcc46e88ad11ae206c53a800f0016182c37d8013006e135c8818d450ace18e402d84f3081e0014176800d0d9e17e46e980010c62067c59f82cb06d6) (ReplayFast.packedGroup 0 0x1a80870012000c003892106421d0446f889511aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h44 h48 h56 h58 h59 h61 h84 h100 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1000 84),(R u65 Z1670 65),(R u121 Z2528 121)⟩,⟨⟨(R Z472 u66 66),Z3724,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2701⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,(R Z1348 u59 59),Z2161,Z2843⟩,⟨⟨(R u1 Z806 1),Z4123,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),Z2346,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3569,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,Z1727,Z2571⟩,⟨⟨Z506,Z3778,Z506,Z506⟩,(R u57 Z1226 57),Z1958,Z2738⟩,⟨⟨(R u6 Z653 6),(R (R Z4051 u36 36) u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1388 32),Z2201,(R u56 Z2875 56)⟩,⟨⟨Z850,Z4151,Z850,Z850⟩,(R Z1533 u96 96),(R u48 Z2383 48),Z3341⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3615,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1069 6),Z1786,Z2606⟩,⟨⟨(R Z553 u44 44),Z3828,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1263,(R u71 Z2003 71),Z2760⟩,⟨⟨(R u7 Z694 7),Z4071,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1445,Z2276,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z898,Z1553,Z2425,Z3390⟩⟩,⟨⟨⟨Z440,Z3665,Z440,Z440⟩,Z1105,Z1884,(R Z2641 u123 123)⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,Z1312,(R u57 Z2080 57),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z732 71),(R (R Z4103 u36 36) u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R (R Z2327 u105 105) u125 125),(R u128 Z3199 128)⟩,⟨Z942,(R u32 Z1601 32),Z2488,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u65 Z1682 65),Z2537⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,(R u71 Z1156 71),Z1926,Z2719⟩,⟨⟨(R Z630 u69 69),(R (R Z4020 u36 36) u100 100),(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1370 u123 123),(R (R Z2168 u105 105) u122 122),Z2847⟩,⟨⟨Z814,Z4129,Z814,Z814⟩,Z1506,Z2361,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3575,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1041,(R (R Z1743 u66 66) u100 100),Z2579⟩,⟨⟨Z513,Z3786,Z513,Z513⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4056,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R (R Z2217 u105 105) u123 123),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4156,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3359⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3623,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),(R (R Z1796 u67 67) u100 100),(R Z2615 u59 59)⟩,⟨⟨Z563,Z3835,Z563,Z563⟩,Z1277,(R u48 Z2013 48),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z701 7),Z4076,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R Z2297 u61 61),(R u128 Z3096 128)⟩,⟨Z916,Z1573,(R Z2431 u112 112),Z3415⟩⟩,⟨⟨⟨Z450,Z3706,Z450,Z450⟩,(R u7 Z1118 7),Z1892,(R Z2646 u123 123)⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,(R Z1320 u122 122),Z2117,(R u56 Z2807 56)⟩,⟨⟨(R u48 Z752 48),(R (R Z4108 u36 36) u100 100),(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1480 u125 125),(R u48 Z2331 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z981 84),(R (R u32 Z1612 32) u64 64),(R u57 Z2497 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),Z3530,(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36)⟩,Z1013,Z1698,Z2548⟩,⟨⟨Z487,Z3759,Z487,Z487⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1941 70),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1374 u123 123),Z2183,(R Z2854 u120 120)⟩,⟨⟨(R u65 Z828 65),Z4134,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2372,Z3325⟩⟩,⟨⟨⟨Z368,Z3589,Z368,Z368⟩,(R Z1051 u69 69),Z1757,(R Z2588 u122 122)⟩,⟨⟨(R Z522 u67 67),Z3803,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1249 121),(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4061,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,Z2252,(R u57 Z2927 57)⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,(R u32 Z1541 32),Z2394,Z3376⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3635,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1091 70),Z1866,Z2621⟩,⟨⟨Z571,Z3841,Z571,Z571⟩,(R Z1294 u58 58),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z2785⟩,⟨⟨(R u71 Z717 71),Z4081,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R Z2302 u61 61),Z3158⟩,⟨(R u84 Z926 84),Z1579,(R u48 Z2439 48),Z3424⟩⟩,⟨⟨⟨Z457,Z3712,Z457,Z457⟩,(R u7 Z1129 7),(R Z1902 u69 69),(R u56 Z2652 56)⟩,⟨⟨(R Z604 u5 5),Z3878,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1333,Z2135,(R u56 Z2811 56)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4113,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u32 Z1484 32),Z2335,(R u128 Z3245 128)⟩,⟨(R u84 Z990 84),(R u1 Z1647 1),(R u57 Z2505 57),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),(R (R Z1715 u2 2) u36 36),(R Z2565 u58 58)⟩,⟨⟨(R Z496 u3 3),Z3764,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1216,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R (R Z2193 u44 44) u59 59),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z835 65),Z4139,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1528 u96 96),(R Z2378 u112 112),Z3333⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3602,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1057,(R (R Z1768 u3 3) u36 36),(R Z2593 u122 122)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R u56 Z2756 56)⟩,⟨⟨Z682,Z4066,Z682,Z682⟩,(R u84 Z1421 84),(R (R Z2270 u100 100) u112 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u84 Z884 84),Z1546,Z2420,Z3384⟩⟩,⟨⟨⟨Z428,Z3645,Z428,Z428⟩,(R u70 Z1099 70),(R Z1876 u5 5),Z2630⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,Z1301,(R u57 Z2072 57),Z2796⟩,⟨⟨(R u71 Z726 71),Z4087,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2317,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u84 Z933 84),(R Z1584 u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3432⟩⟩,⟨⟨⟨Z466,Z3718,Z466,Z466⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R u84 Z2682 84)⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,(R Z1344 u59 59),(R (R Z2143 u44 44) u58 58),Z2818⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u48 Z2341 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u84 Z996 84),(R u1 Z1655 1),(R u121 Z2519 121),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z1001 84),(R u65 Z1673 65),(R u121 Z2529 121)⟩,⟨⟨(R Z473 u66 66),Z3733,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2707⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,Z1360,(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨⟨(R u1 Z808 1),Z4125,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1496 32),Z2348,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3570,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,Z1736,Z2573⟩,⟨⟨Z507,Z3780,Z507,Z507⟩,(R u57 Z1229 57),(R u7 Z1962 7),Z2739⟩,⟨⟨Z656,Z4052,Z656,Z656⟩,Z1391,Z2203,(R u56 Z2878 56)⟩,⟨⟨Z852,Z4152,Z852,Z852⟩,Z1534,(R u48 Z2384 48),Z3351⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3616,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1073 6),Z1789,Z2607⟩,⟨⟨Z555,Z3829,Z555,Z555⟩,Z1269,(R u71 Z2004 71),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z695 7),Z4072,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1449,Z2281,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z909,Z1560,Z2427,Z3410⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3666,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1110,Z1886,(R Z2642 u123 123)⟩,⟨⟨Z583,Z3866,Z583,Z583⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R Z2803 u120 120)⟩,⟨⟨Z735,(R (R Z4104 u36 36) u100 100),Z735,Z735⟩,(R Z1477 u125 125),(R (R Z2328 u105 105) u125 125),(R u128 Z3200 128)⟩,⟨(R Z950 u67 67),(R (R u32 Z1609 32) u64 64),(R u57 Z2490 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3522,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1006,(R u65 Z1685 65),Z2541⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,Z1158,(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R Z631 u69 69),Z4021,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1371 u123 123),(R Z2169 u122 122),Z2849⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2362,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3577,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1043,(R Z1744 u66 66),Z2580⟩,⟨⟨Z516,Z3787,Z516,Z516⟩,(R u57 Z1235 57),(R u7 Z1973 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z668 70),Z4057,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R (R Z2219 u105 105) u123 123),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4157,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3372⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3629,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1079,(R (R Z1797 u67 67) u100 100),(R Z2616 u59 59)⟩,⟨⟨Z566,Z3837,Z566,Z566⟩,(R Z1291 u58 58),(R u56 (R u48 Z2019 48) 56),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z703 7),(R (R Z4078 u36 36) u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R Z2299 u61 61),(R u128 Z3097 128)⟩,⟨(R (R Z919 u3 3) u20 20),Z1575,(R Z2432 u112 112),Z3417⟩⟩,⟨⟨⟨Z451,Z3707,Z451,Z451⟩,(R u7 Z1122 7),Z1895,Z2647⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,(R Z1321 u122 122),Z2122,(R u56 Z2808 56)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R (R Z4110 u36 36) u100 100),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1481,(R u48 Z2332 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z984 84),(R (R u32 Z1613 32) u64 64),(R u57 Z2499 57),Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3539,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1015,Z1699,Z2551⟩,⟨⟨Z490,Z3760,Z490,Z490⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1944 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2185,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z830 65),Z4135,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2374,Z3327⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1053 u69 69),Z1758,(R Z2589 u122 122)⟩,⟨⟨(R Z524 u67 67),Z3805,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 Z1251 121),(R u71 Z1988 71),Z2753⟩,⟨⟨(R u70 Z676 70),Z4062,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1415 84),Z2253,(R u57 Z2928 57)⟩,⟨⟨Z878,Z4165,Z878,Z878⟩,(R u32 Z1543 32),Z2398,Z3378⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3641,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1093 70),Z1869,Z2624⟩,⟨⟨Z573,Z3854,Z573,Z573⟩,(R Z1295 u58 58),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z2786⟩,⟨⟨(R u71 Z720 71),Z4083,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2304,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z928 84),(R Z1581 u96 96),(R u48 Z2444 48),Z3425⟩⟩,⟨⟨⟨Z459,Z3713,Z459,Z459⟩,(R u7 Z1130 7),(R Z1904 u69 69),(R u56 Z2658 56)⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,Z1336,(R (R Z2138 u44 44) u58 58),(R u56 Z2812 56)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4114,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u32 Z1485 32),Z2336,(R u128 Z3246 128)⟩,⟨(R u84 Z992 84),(R u1 Z1649 1),(R u57 Z2506 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),(R (R Z1716 u2 2) u36 36),(R Z2566 u58 58)⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2732⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1381 32),(R (R Z2194 u44 44) u59 59),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z837 65),Z4147,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1529 u96 96),(R Z2379 u112 112),Z3335⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1060 6),(R (R Z1769 u3 3) u36 36),Z2594⟩,⟨⟨Z528,Z3825,Z528,Z528⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R u56 Z2757 56)⟩,⟨⟨Z686,Z4067,Z686,Z686⟩,(R Z1424 u96 96),(R (R Z2271 u100 100) u112 112),Z3052⟩,⟨(R u84 Z886 84),Z1547,Z2421,Z3385⟩⟩,⟨⟨⟨Z431,Z3651,Z431,Z431⟩,(R u70 Z1100 70),Z1880,Z2632⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1303,(R u57 Z2074 57),Z2797⟩,⟨⟨(R u71 Z727 71),Z4088,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R Z2323 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨Z935,(R Z1585 u96 96),(R (R u48 Z2459 48) u64 64),Z3433⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3719,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R u84 Z2688 84)⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,(R Z1345 u59 59),Z2154,Z2819⟩,⟨⟨(R u1 Z800 1),Z4120,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,(R u48 Z2342 48),(R u128 Z3291 128)⟩,⟨(R u84 Z997 84),(R u1 Z1656 1),(R u121 Z2522 121),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3517,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u84 Z1002 84),(R u65 Z1676 65),(R u121 Z2531 121)⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2712⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1362,(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨⟨(R u1 Z809 1),Z4126,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,Z2354,Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3572,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,(R (R Z1741 u66 66) u100 100),Z2574⟩,⟨⟨Z510,Z3782,Z510,Z510⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z2742⟩,⟨⟨(R u70 Z661 70),Z4053,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1394 32),Z2205,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z854,Z4153,Z854,Z854⟩,(R u32 Z1535 32),(R u48 Z2385 48),Z3352⟩⟩,⟨⟨⟨Z391,Z3619,Z391,Z391⟩,(R u6 Z1074 6),(R (R Z1794 u67 67) u100 100),Z2610⟩,⟨⟨Z557,Z3830,Z557,Z557⟩,Z1274,Z2005,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z697 7),Z4074,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2283,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z911,Z1571,(R Z2429 u112 112),Z3412⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3670,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1113 7),Z1889,(R Z2644 u123 123)⟩,⟨⟨Z586,Z3868,Z586,Z586⟩,(R Z1318 u122 122),(R u57 Z2083 57),(R Z2805 u120 120)⟩,⟨⟨Z739,(R (R Z4106 u36 36) u100 100),Z739,Z739⟩,(R Z1478 u125 125),Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u84 Z979 84),(R (R u32 Z1610 32) u64 64),(R u57 Z2493 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3524,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1008,(R Z1687 u105 105),Z2545⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,Z1163,(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨(R Z632 u69 69),Z4022,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1372 u123 123),Z2170,Z2850⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2363,Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3578,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1045,(R (R Z1745 u66 66) u100 100),Z2583⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,Z1237,(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4058,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1409 84),(R (R Z2220 u105 105) u123 123),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u84 Z873 84),Z4159,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u32 Z1539 32),(R u48 Z2389 48),Z3373⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3632,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1086 70),Z1852,(R Z2618 u59 59)⟩,⟨⟨Z568,Z3839,Z568,Z568⟩,(R Z1292 u58 58),(R u56 (R u48 Z2025 48) 56),Z2778⟩,⟨⟨(R u7 Z706 7),Z4079,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,(R Z2300 u61 61),Z3098⟩,⟨(R (R Z921 u3 3) u20 20),Z1576,(R Z2433 u112 112),Z3420⟩⟩,⟨⟨⟨Z453,Z3708,Z453,Z453⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R u56 Z2648 56)⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z2124,(R u56 Z2809 56)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R (R Z4111 u36 36) u100 100),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1482 32),(R u48 Z2333 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u84 Z986 84),Z1640,(R u57 Z2502 57),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3540,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1019,Z1701,(R Z2562 u58 58)⟩,⟨⟨Z493,Z3762,Z493,Z493⟩,(R u84 Z1190 84),(R u70 Z1946 70),Z2727⟩,⟨⟨(R u6 Z641 6),Z4027,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1376 32),Z2188,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z832 65),Z4137,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,(R Z2376 u112 112),Z3328⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1055 u69 69),Z1760,(R Z2591 u122 122)⟩,⟨⟨(R Z525 u67 67),Z3806,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u121 Z1252 121),(R u71 Z1991 71),(R u56 Z2754 56)⟩,⟨⟨(R u70 Z677 70),Z4063,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1416 84),Z2259,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z880,Z4166,Z880,Z880⟩,(R u32 Z1544 32),Z2401,Z3380⟩⟩,⟨⟨⟨Z421,Z3642,Z421,Z421⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2626⟩,⟨⟨Z574,Z3858,Z574,Z574⟩,Z1297,(R u57 Z2067 57),Z2787⟩,⟨⟨(R u71 Z721 71),Z4084,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2306,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z929 84),(R Z1582 u96 96),(R u48 Z2450 48),Z3427⟩⟩,⟨⟨⟨Z460,Z3715,Z460,Z460⟩,Z1132,Z1905,Z2675⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,Z1339,(R (R Z2140 u44 44) u58 58),(R u56 Z2813 56)⟩,⟨⟨Z792,Z4116,Z792,Z792⟩,Z1487,Z2339,(R u128 Z3247 128)⟩,⟨(R u84 Z993 84),(R u1 Z1650 1),Z2511,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1028 u5 5),Z1724,Z2568⟩,⟨⟨Z503,Z3775,Z503,Z503⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2733⟩,⟨⟨(R u6 Z650 6),Z4048,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1382 32),(R (R Z2195 u44 44) u59 59),(R u56 Z2866 56)⟩,⟨⟨Z840,Z4148,Z840,Z840⟩,(R Z1530 u96 96),(R Z2381 u112 112),Z3337⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1063 6),Z1783,Z2598⟩,⟨⟨(R Z550 u44 44),Z3826,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2758⟩,⟨⟨(R u7 Z688 7),Z4068,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R Z2274 u100 100) u112 112),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z889,Z1549,Z2422,Z3386⟩⟩,⟨⟨⟨Z433,Z3661,Z433,Z433⟩,(R u70 Z1102 70),Z1881,Z2636⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1307,(R u57 Z2076 57),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z729 71),Z4089,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R (R Z2325 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨Z937,(R u32 Z1589 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3434⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3721,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R Z1346 u59 59),Z2156,Z2824⟩,⟨⟨(R u1 Z802 1),Z4121,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),(R u48 Z2343 48),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨(R u84 Z998 84),(R u1 Z1659 1),(R u121 Z2523 121),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1003 84),(R u65 Z1679 65),(R u121 Z2532 121)⟩,⟨⟨Z477,Z3737,Z477,Z477⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2713⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R (R Z2167 u105 105) u122 122),Z2846⟩,⟨⟨(R u1 Z811 1),Z4127,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2360,Z3318⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3574,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1039,(R (R Z1742 u66 66) u100 100),Z2577⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2745⟩,⟨⟨(R u70 Z664 70),Z4054,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1403 84),Z2214,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z863,Z4155,Z863,Z863⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3353⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),(R (R Z1795 u67 67) u100 100),Z2613⟩,⟨⟨Z562,Z3833,Z562,Z562⟩,Z1275,Z2011,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z700 7),Z4075,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2289,(R u128 Z3095 128)⟩,⟨Z913,Z1572,(R Z2430 u112 112),Z3413⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3675,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1116 7),Z1890,(R Z2645 u123 123)⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,(R Z1319 u122 122),Z2086,Z2806⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R (R Z4107 u36 36) u100 100),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1479 u125 125),(R u48 Z2330 48),Z3211⟩,⟨(R u84 Z980 84),(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57),Z3445⟩⟩⟩,⟨⟨⟨⟨Z141,Z3525,Z141,Z141⟩,Z1011,Z1693,Z2547⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,(R u32 Z1165 32),(R u70 Z1940 70),(R Z2724 u61 61)⟩,⟨⟨Z633,Z4023,Z633,Z633⟩,(R Z1373 u123 123),Z2181,(R Z2853 u120 120)⟩,⟨⟨(R u65 Z826 65),Z4133,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2365,Z3323⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3579,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1048,Z1746,Z2586⟩,⟨⟨(R Z521 u67 67),Z3801,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1246 121),(R u7 Z1977 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z673 70),Z4060,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1410 84),(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u84 Z875 84),Z4160,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1540 32),Z2393,Z3375⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3633,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1089 70),Z1860,(R Z2620 u59 59)⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,(R Z1293 u58 58),(R (R (R Z2061 u72 72) u112 112) u120 120),Z2784⟩,⟨⟨(R u71 Z714 71),Z4080,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R Z2301 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u84 Z925 84),Z1578,(R u48 Z2437 48),Z3422⟩⟩,⟨⟨⟨Z454,Z3710,Z454,Z454⟩,(R u7 Z1127 7),(R Z1901 u69 69),Z2649⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1324,Z2126,(R u56 Z2810 56)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z4112 u36 36) u100 100),(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R u32 Z1483 32),Z2334,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u84 Z987 84),(R u1 Z1644 1),(R u57 Z2503 57),Z3479⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3557,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1022,Z1710,(R Z2563 u58 58)⟩,⟨⟨(R Z495 u3 3),Z3763,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u70 Z1947 70),Z2729⟩,⟨⟨(R u6 Z642 6),Z4029,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,(R (R Z2191 u44 44) u59 59),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z834 65),Z4138,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,(R Z2377 u112 112),Z3331⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3596,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1056 u69 69),Z1763,(R Z2592 u122 122)⟩,⟨⟨(R Z526 u67 67),Z3816,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1255 121),(R u71 Z1993 71),(R u56 Z2755 56)⟩,⟨⟨(R u70 Z679 70),(R (R Z4065 u36 36) u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2265,(R u121 Z2943 121)⟩,⟨⟨(R u84 Z882 84),Z4167,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1545,Z2419,Z3382⟩⟩,⟨⟨⟨Z424,Z3644,Z424,Z424⟩,(R u70 Z1097 70),(R Z1875 u5 5),Z2627⟩,⟨⟨Z575,Z3859,Z575,Z575⟩,Z1298,(R u57 Z2070 57),Z2788⟩,⟨⟨(R u71 Z723 71),Z4085,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2311,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u84 Z931 84),(R Z1583 u96 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3430⟩⟩,⟨⟨⟨Z463,Z3716,Z463,Z463⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R u84 Z2677 84)⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,Z1343,(R (R Z2141 u44 44) u58 58),Z2817⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R u48 Z2340 48),Z3257⟩,⟨(R u84 Z995 84),(R u1 Z1653 1),(R u121 Z2516 121),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3568,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1032,Z1725,Z2570⟩,⟨⟨Z504,Z3776,Z504,Z504⟩,(R u57 Z1225 57),Z1952,Z2736⟩,⟨⟨(R u6 Z651 6),Z4049,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1387 32),(R Z2196 u59 59),(R u56 Z2869 56)⟩,⟨⟨Z845,Z4150,Z845,Z845⟩,(R Z1531 u96 96),Z2382,Z3339⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3614,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1067 6),Z1784,Z2604⟩,⟨⟨(R Z552 u44 44),Z3827,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2759⟩,⟨⟨(R u7 Z691 7),Z4070,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1436,(R (R Z2275 u100 100) u112 112),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z896 u66 66),Z1550,Z2424,Z3388⟩⟩,⟨⟨⟨Z437,Z3663,Z437,Z437⟩,(R u70 Z1103 70),Z1883,Z2639⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,Z1309,(R u57 Z2078 57),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z730 71),(R (R Z4102 u36 36) u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R Z2326 u125 125),(R u128 Z3198 128)⟩,⟨Z939,(R u32 Z1599 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3437⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3722,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2700⟩,⟨⟨Z619,Z3885,Z619,Z619⟩,(R Z1347 u59 59),Z2158,Z2832⟩,⟨⟨(R u1 Z804 1),Z4122,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),(R u48 Z2345 48),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨(R u84 Z999 84),Z1661,(R u121 Z2525 121),Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
