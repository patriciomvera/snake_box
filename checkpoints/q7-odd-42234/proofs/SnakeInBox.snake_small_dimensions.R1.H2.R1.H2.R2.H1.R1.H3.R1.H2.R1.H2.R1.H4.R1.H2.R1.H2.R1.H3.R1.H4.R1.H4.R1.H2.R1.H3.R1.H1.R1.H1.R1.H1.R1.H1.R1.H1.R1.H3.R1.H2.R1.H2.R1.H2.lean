import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2473539 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 208915598770236) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 136904298930377)) (node (node (lf 385031) (lf 3195157) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 14362001425) (lf 128105521160359) (lf 128105521160359)) (lf 97926681079912863791333380) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 3195197) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 6510223439) (lf 68726792429613))) (node (node (node (lf 1089541) (lf 901182) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 105565935583390) (lf 14698504347)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 12986944728738600452128)) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 125357748158536) (lf 106114751783081) (lf 106114751783081)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 4228128799) (lf 3457393) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 1745091) (lf 7449960551))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 1220755) (lf 3506473) (lf 1220755) (lf 1220755)) (node (lf 3020251173) (lf 12886278184) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 119307280490633) (lf 3424597) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 14564368533) (lf 131407344681134))) (node (node (node (lf 630829) (lf 3178765) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 99516071190675) (lf 3424565) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 14631206964) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366241058964) (lf 128658162139236) (lf 103366241058964) (lf 103366241058964)) (lf 7449731143) (lf 1941613)) (node (node (lf 123708011454617) (lf 1187845) (lf 123708011454617) (lf 123708011454617)) (lf 11658900734477227950108) (lf 999917878962077846) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 141304224653533) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 1785989) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 9150593986187843240136)) (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 15033171985) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 1008928926708973774)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 14362869846) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 1612349146651181094)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 6510223433) (lf 130307900350637))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 10200743943) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 68725987057749)) (node (node (lf 663569) (lf 3326241) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 10330428900450345598984) (lf 3539273) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446778294416) (lf 138551887888456) (lf 864788446778294416) (lf 864788446778294416)) (lf 1679437) (lf 136904835915945)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 1761427) (lf 7449927727))) (node (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912598055) (lf 1785863) (lf 6912598055) (lf 6912598055)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 14631108648) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 3359063) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 15034171488) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 121510330671253) (lf 202317522370640))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 11274616849) (lf 26940786647049) (lf 26940786647049)) (lf 1630403) (lf 1826911)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 128654940913716) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228276263) (lf 136354877866086) (lf 4228276263) (lf 4228276263)) (lf 14966989007) (lf 7315742765)) (node (node (lf 8265006124671490523280) (lf 10201636888) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187741) (lf 123709622509769) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 140754468831452) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 516155) (lf 9150593986187843141784)) (node (node (lf 1695889) (lf 3424537) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 15435874321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 1004422578034032798)) (node (node (lf 118208171532435) (lf 3260741) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 15436611686) (lf 16040452263) (lf 16040452263)) (lf 1486246156383641666) (lf 128108608413863)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 123709085573321) (lf 139104127590573))) (node (node (node (lf 1613957) (lf 141304157634784) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 12080021511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 3293515) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 34638576115755) (lf 1744981) (lf 7449960527))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 15301640199) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 3490135) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 16644784248) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 3473789) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 188022797295686) (lf 202317522141232))) (node (node (node (lf 1417373) (lf 3244303) (lf 1417373) (lf 1417373)) (node (lf 10920724715757726105608) (lf 12482723857) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734412128323) (lf 6510338127)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 119310502125705) (lf 128108474179749)) (node (node (lf 1286173) (lf 3195235) (lf 1286173) (lf 1286173)) (node (lf 1396149973103820838) (lf 138555109113976) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 119311441666201) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516127) (lf 14832853147)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 16643981329) (lf 1400875) (lf 1400875)) (lf 8412670170696942895236) (lf 53332689952801)) (node (node (lf 963857191877664902) (lf 3211591) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3288719401) (lf 116561655005256) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 1008921229322158224) (lf 1135037413930401964))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1572871) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 12839492374438441746460)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 136349643374616) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 9445746397716005191888)) (node (node (lf 88520954912905) (lf 3211601) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 1049465172316979368)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 186922681532436) (lf 131407411994831))) (node (node (node (lf 368657) (lf 3178761) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 15704342535) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 12886376500) (lf 15906218155) (lf 15906218155)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 1270031589472165906) (lf 3277149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 130857723322538)) (node (node (lf 123708011454623) (lf 57349) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 1540282755446259734) (lf 2039929))) (node (node (node (lf 253969) (lf 3358995) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 13422362641) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 12913153249393488019486)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 8781650092566125297862) (lf 7315693613)) (node (node (lf 6644097059) (lf 1572997) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 123709622493337) (lf 1153058409375531192))))) (node (node (node (node (node (lf 286727) (lf 208915598639164) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 123709622395033)) (node (node (lf 647175) (lf 3227925) (lf 647175) (lf 647175)) (node (lf 128104447402121) (lf 14362484822) (lf 128104447402121) (lf 128104447402121)) (lf 97926681115943859833552900) (lf 123710025162911)) (node (node (lf 5838675991) (lf 3277117) (lf 5838675991) (lf 5838675991)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 53331750395977) (lf 110016824868412175078228012))) (node (node (node (lf 73733) (lf 770110) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 1187847) (lf 125905692565667) (lf 125905692565667)) (lf 105565935485086) (lf 999920078253801626)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56629748359235) (lf 1585320401457250336)) (node (node (lf 31337759301653) (lf 3424585) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 1745043) (lf 909419))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 6912548903) (lf 14228185172) (lf 6912548903) (lf 6912548903)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 109962437656616) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 119309428007061) (lf 3473749) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834773) (lf 128657222615126) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 59930565173291)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 14832803989) (lf 131407076245678))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 123157382692916) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 1603340847750594628)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 7315742821)) (node (node (lf 7084274890716363292816) (lf 1089553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11658900734477227884572) (lf 123709622509781) (lf 25233924152)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653501) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 15033171973) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 8265118743802991411352)) (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 15033573472) (lf 128104984289417) (lf 128104984289417)) (lf 125908377182403) (lf 1008928926708973726)) (node (node (lf 87421443301523) (lf 3178821) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 1786048) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 1612345298024710182)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 101553310987325458780586000) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 10201653272) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 53332555767837)) (node (node (lf 1187977) (lf 3359011) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 10330428900450345582600) (lf 3162443) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 434227) (lf 117661971955796) (lf 434227) (lf 434227)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 1794243) (lf 909391))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 1785991) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 8486466154191170060422) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 3408215) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782372) (lf 15302606948) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 104466155389082) (lf 990910679573102740) (lf 202317522370608))) (node (node (node (lf 1286277) (lf 3326221) (lf 1286277) (lf 1286277)) (node (lf 31338833158153) (lf 11275477032) (lf 31338833158153) (lf 31338833158153)) (lf 1663171) (lf 53332690001999)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (lf 128107132035271) (lf 1603340847750348836)) (node (node (lf 120409073868947) (lf 3473761) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228276247) (lf 138553901154406) (lf 4228276247) (lf 4228276247)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 136904298930391) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 140754468831420) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 14967087323)) (node (node (lf 1302663) (lf 3473689) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 1843297)) (node (node (lf 711652314142883974) (lf 3293509) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040583343) (lf 15705047146) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 123709085556937) (lf 1135037413930598604))) (node (node (node (lf 1105927) (lf 141304157634752) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 12080701492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 98531217821735768159698950) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (node (lf 483379) (lf 126458065109076) (lf 483379) (lf 483379)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 51132995510293) (lf 7449960495))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 136350717116456) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 3539287) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 16913219708) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 131407546245291)) (node (node (lf 123705863954589) (lf 3506557) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 188022797295638) (lf 202317387923504))) (node (node (node (lf 1679517) (lf 3260687) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218145800) (lf 12483436602) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55530505150531) (lf 6510338079)) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3228003) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820822) (lf 14966972615) (lf 68726792478765)) (node (node (lf 6644080675) (lf 12482723845) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 136903762043033) (lf 140754200232120)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 16643981317) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 16644186232) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 963857191810515078) (lf 3227975) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3288703017) (lf 117661166649416) (lf 3288703017) (lf 3288703017)) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 8117414157133615939732) (lf 3375473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 1008921229187940496) (lf 9298226494919463764140))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 1572999) (lf 2751782947) (lf 2751782947)) (lf 106115557171361) (lf 12839492372788570325020)) (node (node (lf 10109040946669330530323) (lf 3408169) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1053937981860438178) (lf 138548666662936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 8302034753247350751392)) (node (node (lf 101715631349909) (lf 3342673) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 14631485526) (lf 3959840787) (lf 3959840787)) (lf 100344827939109294114947140) (lf 1117020816129196200)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 1531274456545656852) (lf 131407411994799))) (node (node (node (lf 630801) (lf 3211529) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 15704580202) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3326257) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 109963242962996) (lf 11879686309) (lf 11879686309)) (lf 1477220814650114056) (lf 59930162520133)) (node (node (lf 1270046982769180699) (lf 3342685) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103366442524836) (lf 136354475212896) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 1105925) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 14564384967) (lf 3080313))) (node (node (node (lf 385041) (lf 3490067) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 13422960712) (lf 92919941079177) (lf 92919941079177)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 1677910035) (lf 3506491) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 128107668971721) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 1712209) (lf 8389501005)) (node (node (lf 6644129827) (lf 13422362629) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 136903762026697) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 14362386518) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 136904298930329)) (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 1785873) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 5838659603) (lf 3309885) (lf 5838659603) (lf 5838659603)) (node (lf 12819243183) (lf 13423345736) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 5436448841) (lf 139104127639781))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 1105937) (lf 125906229436579) (lf 125906229436579)) (lf 105015844126878) (lf 1810525)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 1585320401323032608)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 797232803100295312) (lf 128656283091016) (lf 797232803100295312) (lf 797232803100295312)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3506545) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 1794263) (lf 909415))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 14362001415) (lf 56628003266595) (lf 56628003266595)) (lf 141300197695649) (lf 121510733455565)) (node (node (lf 1237139) (lf 3162411) (lf 1237139) (lf 1237139)) (node (lf 7315234859) (lf 116559507521576) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 101715631349897) (lf 3490133) (lf 101715631349897) (lf 101715631349897)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (lf 14027432133) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 121510599237829) (lf 7449976913))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 1614019) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 125356405981236) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 1603340847750594596)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228325415) (lf 138553766936676) (lf 4228325415) (lf 4228325415)) (lf 14027448523) (lf 8389501035)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187765) (lf 136903762043093) (lf 25233924152)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 9150593986187843240088)) (node (node (lf 1302673) (lf 3375385) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 15301640209) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 1008928926708908190)) (node (node (lf 118207768879251) (lf 3195205) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 15033958496) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 141304224555201) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 11274616839) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 68725987057741)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 56630687948871) (lf 123709890961569)) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 14631469140) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1794195) (lf 909359))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 15033171975) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 3424599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782356) (lf 15436824678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 10625473221738958618640) (lf 3416479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 1761367) (lf 1657385143260282928))) (node (node (node (lf 1417349) (lf 3162383) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145828) (lf 12080021521) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1613893) (lf 6510338135)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 138550545711156) (lf 3288719399) (lf 3288719399)) (lf 114912455614601) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3422871575) (lf 136355146301546) (lf 3422871575) (lf 3422871575)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 123709622509721) (lf 136904835801273)))) (node (node (node (node (lf 1335431) (lf 140754468700348) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 122610379350171)) (node (node (lf 1433735) (lf 3490073) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 16644571256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 130857454854342)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 941365585509941392) (lf 1135037413930598572))) (node (node (node (lf 73735) (lf 141304157438144) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 12482723847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 12839366271999003951132)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 141302345441441)) (node (node (lf 119307817394327) (lf 3457357) (lf 119307817394327) (lf 119307817394327)) (node (lf 417827) (lf 128657088397396) (lf 417827) (lf 417827)) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 186923151433796) (lf 7449927759))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 15435874311) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3244337) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 7181459491)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 125359358771296) (lf 103916265447589) (lf 103916265447589)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 3539325) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 188022327394326) (lf 811059))) (node (node (node (lf 1679533) (lf 3293455) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218129416) (lf 1572881) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 7822230218758660702340) (lf 3359035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 129757943210180)) (node (node (lf 1946378261) (lf 3309923) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 16040714439) (lf 8389501029)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 123709622493385) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 7449862207) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 14967070923)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 16912449553) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172896167501956) (lf 1585320401457348688)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 14631370824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3408241) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 1761493) (lf 1135037413527748780))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 13422362631) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 98967321215016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 9445746397716005191840)) (node (node (lf 119307817394325) (lf 3375445) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 1531274456545656852) (lf 131407344877774))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 9298167940976811344076)) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 116560312827956) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154248) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3211615) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (lf 6375989323) (lf 129758144315562)) (node (node (lf 123705863938201) (lf 1089543) (lf 123705863938201) (lf 123705863938201)) (lf 11658617006051033448476) (lf 14967038151) (lf 25233924152))) (node (node (node (lf 647185) (lf 3522835) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 128107132035209) (lf 129757741613220)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 53331750412361) (lf 8389500973)) (node (node (lf 87650737709102135901454371) (lf 13422862408) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 119311307448473) (lf 68726792364093))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1785861) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 136903761928345)) (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 101716168319113) (lf 1786001) (lf 101716168319113) (lf 101716168319113)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 5838725143) (lf 3350935) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 14228652116) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 1612349146651181126)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 6510223437) (lf 130307900350669))) (node (node (node (lf 303109) (lf 7382745150) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 1187975) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 53332555767885)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 12886147096) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 10330428896601853558792) (lf 3490121) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912544912) (lf 136352864600136) (lf 864788446912544912) (lf 864788446912544912)) (lf 1053955576194228418) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3539313) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 1761475) (lf 7449927759))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 14362402902) (lf 6912532515) (lf 6912532515)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 1269907) (lf 3195179) (lf 1269907) (lf 1269907)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 7181475939)) (node (node (lf 119309428072601) (lf 3539285) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 121510599237781) (lf 7315529777))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 126455917625396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 1603336999258325028)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228325399) (lf 128658296356966) (lf 4228325399) (lf 4228325399)) (lf 14027448519) (lf 7315742797)) (node (node (lf 8265006124671624773776) (lf 10200743941) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187757) (lf 119311441764505) (lf 141303956185305)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 9150562459341049888920)) (node (node (lf 1433745) (lf 3408153) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 15302008932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 1008928926440472734)) (node (node (lf 118208171548823) (lf 3227973) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 15302393956) (lf 12819226791) (lf 12819226791)) (lf 1486230763086635074) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 123709085573325) (lf 139104127590605))) (node (node (node (lf 1351813) (lf 141303956119745) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 11275395112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 68725987057693)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 14630977560) (lf 129205167038635) (lf 129205167038635)) (lf 98530627489893313900199942) (lf 141302345474257)) (node (node (lf 84122774184073) (lf 3244363) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 123159530176596) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 981902380739608722) (lf 7449960551))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 15033491552) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 46731190509587) (lf 3522863) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 126455112319016) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 3473751) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363446580124630417428) (lf 15705260138) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 10625756950164884652048) (lf 3441021) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504365) (lf 52232641372183) (lf 1657385143260282928))) (node (node (node (lf 1679493) (lf 3211535) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 12080783412) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 12886425658) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228177943) (lf 138554169589866) (lf 4228177943) (lf 4228177943)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 136903762043081) (lf 140754200363224)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516143) (lf 14832853195)) (node (node (lf 1695879) (lf 3522841) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 15704662122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 963853893275631750) (lf 3162439) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450033) (lf 16913006716) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 130857454854310)) (node (node (lf 14832345237) (lf 3309933) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 1008921229322190992) (lf 1067481769849749676))) (node (node (node (lf 188423) (lf 141303889002688) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 12483354682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744801) (lf 12839492374438441811996)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 141302345375905)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (node (lf 417811) (lf 136353669906516) (lf 417811) (lf 417811)) (lf 7315497029) (lf 1117020816129425576)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 186923151433748) (lf 7449927727))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 15436144742) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 46732801155093) (lf 3260721) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 1477224663142154308) (lf 106993846205060452603936802)) (node (node (lf 10404224882845128286226) (lf 3195229) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 1540282755446259734) (lf 24831082546))) (node (node (node (lf 918828892453732484) (lf 3326223) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 1573009) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 6376054815)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 14631256122) (lf 7449468971) (lf 7449468971)) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 16040845519) (lf 7315693645)) (node (node (lf 3422871587) (lf 1572869) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 136904298930389) (lf 1153058409375531192)))) (node (node (node (node (lf 873787397950718084) (lf 901214) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 16912449541) (lf 125905424130211) (lf 125905424130211)) (lf 105565935583406) (lf 14967070875)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 1585320401457348640)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 2214846487) (lf 3441009) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 1794261) (lf 1957999))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 13422878792) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 9445746397716005126304)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579237) (lf 125358687682646) (lf 31339638579237) (lf 31339638579237)) (lf 13758980293) (lf 1925227)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 14564368581) (lf 131407344877742))) (node (node (node (lf 630813) (lf 3293449) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 6644392003) (lf 8265136760400524181660)) (node (node (lf 86321931657363) (lf 3391797) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 117659824472116) (lf 15906250925) (lf 15906250925)) (lf 1477224663142137864) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3277151) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167217803412) (lf 126459138850916) (lf 101167217803412) (lf 101167217803412)) (lf 6375989319) (lf 130857655943338)) (node (node (lf 123708011454621) (lf 1106053) (lf 123708011454621) (lf 123708011454621)) (lf 11658900734477227950124) (lf 14430036119) (lf 25233924152))) (node (node (node (lf 253959) (lf 3178773) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 14228267092) (lf 128104984289447) (lf 128104984289447)) (lf 97926090784102505085681668) (lf 123710025195679)) (node (node (lf 2080579607) (lf 3178813) (lf 2080579607) (lf 2080579607)) (node (lf 91277957943850287122169894) (lf 128655343566906) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668906121) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3506533) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 5436465225) (lf 68726792429645)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 136903762026649) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2473539 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c3f986070c0a31bc4fd8a0b127e21344908ccc98df17fc67644d9943613646858d31194227bc61e89e713ee20ac50f866d1a5e19b43fa8d3518de27ea69ac7271a22284a45dc9cd1175136650d8c3d13ce280c2f984d89a17282c41789f698df009c012832b18de342a699c9d712ed34c661e89e71a570e844fb494d937a2532650c9f71942334c61e89e7197f17fc303860513fe27ec5058cbf19552f065e085d09a53275c4a44ca193ee34a461e89e7073603e44f089db004220bc4158a0b143e19b469787f51a5627ac6508cdd93f601540a8814f038e03b466e89fe9a5f17fc30389ff13f632ac3148d2d8b12250466d869c997f24fc4268d0a99431c9c65f8ca09a571cbc3948cbd141e284c4fd8c391996342a694ca03187a279c1cd85f30fe6136607c89f7105e20ac50584d9143d320e39787291a52283c509836f0d8a1e946418c389a032ffc4bb4ca18e5a1c9c6808ca09a531ca4693cc53142534065098d01141d34962bd86be9a47163c2a84901938e2402690c6cd09521c1a68fc647103134760138025065631ca2adc5590ab5346e1e18d19856e2df264dc029004a326a68bc3cd06b521de1f2835a9097022c4258876908b21cc422895f0cf134561e983b49a2716243514d118f4a207a687ca131872283a686c37b0fe5337601480251056287c314858919ba16f2685c921199d342634d84de89b300a401280231a1227ec2c4859d13fe18a42de893f109a24844b384d90d3a127c33485e09a1300a401380250b3a27fc31485bd128225144278853139e23943ff8775141e1cb43fa839513de341e195834e9a0b162433486a29a070fc440c4d0199ca30e267fc16b0795230e1fd881490ab21544614cfd8f6a207a45ec9bd117933ee679880299f3319c5fd4cf78ce2209261cc029004e30e267ac4910de933ce5c188e099e31e94677c6c50e0d33b665589fe99d71b14674c7a50e11339e336882299cb332c45d4ce3897e1c52670ccd1111d337e187809e99bb25043528cdb909e25a266cc49f0e0d335e33886a30ab7156c40f4cd591fe0f8a650c02700461ccc6504cd3872a1fca668c9cd11bd333e0148023199b162426f4ccb939a25e2664c12b198f2704662c96f1129330e42789ba9133271444c4cc1909e26ec3ee4cbf8486284a65ec73318ad32ee0e184229973208c2b18820996f189465ac3cd1029226e4e3889a987b040c61e4cb38ba2158440f4cb18f56207a657c67d0a42188a656c3f1078932ae01480250b7132a64df8bd70e11329e4718271194b214445f4ca38f2201da650c27113d5327e3948c9d873e1fc264dc6290b7932664dc8c97939a272a64ac84d1396200a649c5eb192320bc3f74c8f8bca1fd2646c5e50fe5322e39087f499130e543f84c878bde1fba642cb9f11b9320e4bc8709190321344c24c35986a22fa615cc2b11d131fe3cf871698fb30241a54c7b90aa239a63cc93f109a31de4dc87de98eb0ff403b4c738fc231c64dc8c6f939a237c1a74c6d90a62512635c82b0fe531a64bb89a990ae26a43eb4c678b7231964be89a31285318e2dc8c61869e317e4a28c5d92de239262dc92118b3273449f4c5787321fd262acbcf11c5314e3d2882098a30e44627c3e51899311e3628c46989b08ac1ad4c4b8eea283a60bc029004a305c3f04c3d987a280a624cbff136d311e01480270dce31165f087e098871f44620c9bb187f26f44cf4c3d8b4a281a61dc4a70e0d30e636286e6986f249461ac9a3137d30ce4da88b698630ecc47ac85711e930be60d88be985b022c2a9809e9857215c614c9b70fc1309e1968c25804e00941a74c238922142a608c08b182221ba610c7210fdd307e4298926983b249460dc851137e1f9260cc7851025305e4dc859d109a27fc49f85b8982b17ec3f74c13895a17442b18706982320fc44d8158981f12fc38d4c0d90e2302e4da891a98131f845efcbdf11bd301e1fd8452919726644654c05865a0f4c1a54c038d9e1f5a600c8dd17ff275c4c14bfd8a9601da5fdc47b0dcd2fe636286e48cc7066433185410a9e1d725fbc77b0efa018a5f1c54117c52fd637d86f70a9a12525f4c57517d12fce15b875e97e31b1c3b1874897df093c394871a97db1b1c3b5874697d727244c7c9d7131d2fa6189809e97cf08e41024be58f422d5a5f1c54310212f864bc8bdf939a26e25eec7dd16b52f6e083810517a92f6655880d715c52f5e4d1898897ab091c1248b8b9716002a5e9c0c90b6d2f4610386fc979f21444be4bcd82060dca5e5c47b0b692f26121837097832f044a44bc78a9e1d5a5e2c84d11be0d325e1c83d00152f0642b893c977f1bf437a872f045d2ef62d685ab003d2eee325807697730fd45c94bb78eb21d7c172854300ed2ed64378bb380c62ec641f8862975f1e843844bad907603445d5c83900152ea6291875c974f002c0318839174b27144304ba38fc20dc45d0c9b7173f275c4744b97972e21b25cec9491737215c5ccc9b70fb52e5e4e28936972b260c3834b938f1a1e2c03b4b9187ca0f125c7c41110412e3623d8b1e9717022c41e89c710dd2e2641f8b8790de022a5c2c7ff1707213c4e74b819352275c4db4b7f88c61d5a5bec5a70b52007a5bdc24f0e352de62d085a301da007c5bbc21d06bd2dd65b98b75070a08ac5604b7586f60d6c5b9c38115b1) (ReplayFast.packedGroup 6 0x16dc37080c906be0d846cd83cd100a2a7a6cec6c71446278405086290c562a7c0318861107620e46cd8db308ea36726cdc1431b360d826e4c39314ed371e31487fe9b8b03040794dc38c4a20626e0ca831b7f16945434dbd8b3a2a0a6ddc761103136e6121870a9b6f03242dc4daf87f629da3b6c6c70eda11f43714c3f92f230fc6d74db591d2275c4464db38b7236c6064835e9b5f2f0c54b4dad953e36ae3b588009b3b002c19b87d69a2f288c4f080a1019a03545d34c3f819e29ac370821314de272c4d58207152e1b1c61f8d1706b62a7c6cdc3f11b3329cc6c4c3330fad345e68b8800987f0e5453b45e3987e2242067c207015e02ac0678a930bc62a6c3948297073e29da2f1c5e3152e25e45e1c6c7108f1d8c37145e3819e178c54b44d38baa134c09345e388da2a4c2f18a8b108e36245e18a7a907b271c41e4d89816202ac39584bf0a092f0e3ed89bb109e267c3708ba58b121e8c3e448478bc61f645498207015e02ac423823905220a343958bc30c21211e54187db136e215c4a488e908da1f6410380af015a02ac42380f90206299c5d2837b07020a5c0a48a6f0e5603b43044ba59506081c23687db136e215c4748949108e040c53380f90fb2237c5d283711b122f0e1ce8a76907f20fc23a8bc2976b2ed40454d89881a02bc05680ab052e052439580c90c1203b4537834d079a112453b4ba5840e0ccc1958a7314de0e5c43b8a76908f211c5338a87174a0dec1cb8375065629ba5d2c0af0156289c4f2828d049e2ef2423ca830fb202c4055811d0c221cac282874d893e17522f1c7db1382214c44a89bb109e267c4db8857129223a43708a9304ba26444bc86c714462784423872b14f6363423c8a7f0bf2178c5338a83070e040c5d28375065617543a684d1058e1f4a5d2c1031446278405081ed0baa134426987d30f92049c09482c705e205ec1258063174a22d2423c46d040e02c405780ab05220a5c11c884708f629ec30185e90a0a299c5418b95893e244e08185d48e9b07c41998337042e22b441d8839118a002c22c87471b121d32423ca7f06f617e42f18a671506040c1ba832b1b39033e54b86c70ec61e8412e8979040e288c4f080af015602843718b9515361f6c4db89bb1382215c42788531306267c44a87090e0e1f243e5823903da115c29784d10aae0b1c14680cf06f629bc10b8397115a22bc4598a67107620fc4238d9b1072216c489800b009a11fc0668126972b11b43808d9914f611ec53f85e50bee2a0c54584a90b121f244cd89d71729366605880af015602440478a270bde1ccc1488d990a09033e12e893f11be288c4f080af015602843ed89b71376215c4278983133e1c2438387c90f9608e422b852f09a20a341bd8dab107e20f4431890d0016018c23f8331019e0d340c285b69b570bb405088d3063936a619583729b4f0e6414b4da58c8e2a1a6d1c0d3069936862da8a7e9b3f035c2dc4b9b9736260a6ceca6f072229da6cdca2313c2028407d80ff17a9366612d801d0999365e3208a869b2b21840314d938cd21afa6c8cd7910052e165c289ba9b1f035c2db4d8d88f61b8a5c4cb8910c5362e1c687de9b130bdc14f4d87881a0f0a6c2cc670dc52eae41d8baa9b0712a42e84d81970a25026bfc7db01ae35ee6bd89c09afb274c6bdcc6d0b6d35e666089ce9aef035c1a64d758dc635ce5c2897a9ae31d946b7c7ff1adb350c4e54c6588f61b8c63285b4925727144954d6b88c614fc24d4c7587fe31d26b4c5490a8a1bd26b3c5a50b3a19926b0cd611acb19543c788109ac3328c6b04d6383be195c35e4d619022204c32b8c749abf2f8c292479b8a9e01dc32b879a9abb152c24a4d5b96aa17ac59f4d599ab22c7c2f58b1a9ab317bc3008b3c9aaf152c24d4d55815a02c45418a8b0bd61b026a9cd3b0f1e1e445dd80771aa30ffc40a4d3b9022204c1fe8bba999f0e2460dc04702552eee3268bba96f30e740f081508fc713645bc89eb070a1f8a60bc3fb06b922fe25e87148fc7136469d84d9183630f44f384d916f21f8c4fd8d2713fe03e401089db13c201544fb839301da053c2fc8a0b124a333a3f1cc3d13ce27dc26c8c171406349c4ff85fd072603e4076814d03c2282c5bc89eb004e008c3f189bf10a222fc138836f19cd305e26c8b7913d60e1460b84d8917722ec46f4d4f81da17e40a64d3784560d7a5bcc4d916f227bc1c08d3716f31364014802516f235144ff4b7996f2136461e89e706f60e5c69d4d4d804e00946834d4b97c21f6a68ec3811a39352612682929a8f27fc01480251a8b16e449f8d43909a35064dc87da9a7f330c3ed4d3d934624925bccc3d13ce276c0108b789a6f34dc4f74d3b9a3a27ba69cc7610de934de68e84d89a6b1e7c40f4d3184721c7a697c49f0e3d34ae2088ce69a4f1f7c6558d0d98b226e2685c2e100ed337611c8716997f0e6c3f94c6f87361fc226cca1b09b231bc61e89e7197e3432641c85712921742637c4d9143631bc66e837d190627aa66ec37b187a279c4fb882f1056282c50f8cdd140619b469787f499bb0dec61e89e7194317cc3fa4c6f943613641bd89ef18de27dc4178a0b0fce0dec61e89e701f227844ed802106ce320c66e87271a4d31be61e89e70fea18142f98a0b140627dc4158a1f0cda34ba26cca1b09b230f44f38d2b0052)) (q (ReplayFast.packedGroup 6 0x38c2745c17d0d3d36663668d989d1337dc1b948f3921223ca73bc40d089d04de20680af015a10445398a7707d6112409b8e769d0f035c2de4e858d8a1dd46c64e838f3e1d62740c47b0b7939fe1ce84489cfb1f7473dc37b070e37a2735ce6b152539e620688209cef023451381131ceb030c1e24e7384260d3a738c5d10e0e39be5eb894e900b02bc05688049cdb093c38b4e6b8f4a1c1a734c79f1041399e39087169ccb1cb46114e639b961f92611c0b10156308a730c9a31341397e2548e5d8b12135a72dc15314cd39663ed8e579a1a16d272ac22b18bb1c9437d4945928a31741a64e53895233ba728c7631b89393e6f98372980f02bc0568395180d16be00c801d0b5d39365cf893c9c971c9437a4e4986de1c32723c871011539160818e4389521752720c40d089138fe4e08e3d8d4a25b64b7896c9c771d943ff4e398a0629ea5f5cbeb0e9138de3858e3597b61752719cc99100d38c607c83729c5f1dd43714cfb99f60d2a716c37b074236cc1b94e2b8ec21bda714c3d31005389e07c85d2909b21344e587fe9c4b34a44b248579306215c4e487fe9c471f743ba8b849c432ffc4e44e1f8faa1c2270ec9d71335386e07681529c332e143ee4e178d3e200c70acc9712cd384e3d086cd0e0d38462278a769c1f1d844094e0d84262fe2699cd3311d1382e3b086e29c1312bc606cc0d0115381e6fd8e0599b61f6a701c0b10156380625f87270bde14226ffc5ef0fe937f606b834e9bf7162434e4df984861f5c3848c81990226aa6fbc9bd11d9261e4de898698ab084c1a58c5517f537d625485890ba2252442b89650d3937ce4a88df192de23c26c4cd8906e226ac4e688ea9bdf26dc6f6c32b135137ae4a589cd135537a60a88a669bcf0dec0648d7b9af61f7a66dccdb137537861e6880297832f042db485181ae21442db4dcb9a5226da6cec613150d33e603289e512fb030407b48519ba624f2427c8571292174a135cde10699033e67c826b019e2a5c36380b1015a372c54586050c0217dc5338a7b14fe035c23d8bfb14de25dc4bd897d10ae213c4288949139e250c2da86251b9a19a435f87eb10520d746ce8a9e9a872a5c6a18de590762a2a6a1cd430fce033c54b86c70db201a403386010bee29ec53f847b17f625f442889430b6a1e5c31288109a872a5c3f380cf0d8e02c40568a9f0ed61b944bc897b109a213c4ce89cf1a862a2c3d1881f0ffe19a431286be9bc732141b94de19a52237267cccf90c02377e6e58a8a9bbb1e8c40f4cf994f62a5c0678cf914fe17dc54586c70ec61b944bc884d133a350a6edc9771ba7215c4a48dcd8206174a67cc6c719f109ae0678a970d8e03241358a671ba629fc6e6860714f633e623d8cf89bb3352c5fd4dcd9b9a2a6a6e9c6c70bfe2a6c6d7c7db137221344bc87630dc935f66be87fe8b8f213c4a085b684d703240678daf0b8e374c1358a9a9baf0e643f8426b952e1b1c067826b15162a7c372897912f62134427899d139e1ffc3148a7f0bf629ec5d28a969bab018c287892b10c1374e54b86c71b9f352c3724b818fca2f8437248398fae2e043f045c7823a20e46e7806513ca171c40a4dd18c8220526e7cdcd153620ac53b4dcd9a9636bc0678a971b8b1b1c3724daf8ec62a5a41cca9710721dac54f8daf1b8a2a6c1e680c9019e373241ccdc515360f3406480cf10723736537838d18120d4a41cc3cd152e1b1c372897b109e273c41c4dc5823a01944f28dcd150617946e24dcd952e1d8c6e645c78b8e37126e6c0c9019e2a5c3638dcb04d62a2a6e5c83b152d37264bb86e49b331e846d5483b8f461ba6336881e84d718042fb8a7b14fe11ec63386e8819f29dc41d8a9b019e0e7c1ca8a6b042629ba067ca97019e213441d8a9b133a09ac3f8882f1516350e3b187a30f92207c2c4866d14f617bc541426b952e081c36380cf109a261441d8a9b1a8629ac1098a6f10ee29cc4ce892111d602bc05687e708a611441fd840d153e1dac6cc872714f60ccc135837106e6097c4298a8b0bd618145418db38206299a135c26b0706299c2ff860514fe2a2c666c47b19993666067884d133a26146cc8a969b57090c3844d9995261dac53586c70f421c2412f87ca9a8702bc055828d052e08e43948baf15252e0e5c1897a987f16243e448538b121f4a41dcd43019d20162068411089e0fac53940cf952e1b1c4d580cf14d6084c537880514ee0f946cc4805819e29ac41d821314de20146e48a66900b033c535821314de081c1b08c3f153637040678a6b10760dec3f089c110a622544db88571292201406481031b5536b623c86e29b570dec093804714f617d45458d9b8cda174a41dc0cf14d6084c537820706b60f340678a6b042629bc4e588399b5e36b454b4805987e37040678a6b042629bc1058211139626ac4bc893f040e2a5c53f876d100a20e441d835a90732a5c49f89ab1396033c53582110416084c5378c3f1b8225e453f876d100a1b1c103806513ca20e454f8d9b1b5637141b04dab952e081c49f89791396033c53582110416084c5378c3f1b8226ac53f876d100a20ee41c8daf153d20e65458a7f0eda1b1c51189e1014201944f2876b0dc6363423a8a7b0c06299c68b85b70c66018c430883b1072002c05980f306c236761e68daa900b1b1c53f85cd040e1a4c3068d9d0b6a) (ReplayFast.packedGroup 6 0x273c14789bd047223b41ba4f2f8c0e1fd278bc2d507853bfe3d2882f1e5913f6781872b0e662ccc27e828b09ff2cdc3d28f2d0fb620b477f8775167113f63998b370e562ccc78185cd14861e94796882d16723c5c3ba8aab02320e1c0e081b30fb6388c77f862509fa13fc35d4f178e662cdc3958b3314fa27fc02781e10c063b5478b87dc9e5b1ba45974f2b84720dd2794c81316713c461c087dd137e268c4c487a51e4e26844dc89cd11be0cac4108419082e3c42793c2470da21c2278fca7f14020f341f583e907ce0d2c78f8b389e4b29f452088310d26207c410855b0b1606bc20b8b969e47164c35d4f21889207640ef83c50b4a16a40b74f1f80ee081c24788010df31d8437c4f1d95560e1c3d287dd137226fc4e689a3139626847838b3907d6112c18b8e0f0f953c6e3d7881e972f2e5c0454f19856e0f0a77dc3c51df6112278bc7a50d8a133c12e89b9137e3bfc4e689a30eee1de44bc89a1131233ac67882390492127c14682070dce11b422b847f0a06243c2bd89b50fa2235418e4f158b4a05ba789c0bf07893c463d287cb0fa21df42ad808b10de271c43188af17ee0864069834e9e1f0f34786c20706953c2e0dc83c49e0b0f342208f049e131e94783c7750f96200418b83cd08953c161a58207051d3c0e5958f018b4a2cb277fc6c5137226fc4e689a312f226844c486e50f961c2410383171dfb08e41464ef3893e3bca77dc1b1030e079277cc1d902d2071277bc04f03c2180c0a84ef588da3bce2bd85029de31f2c103831705193bbe39787f09ddb0f344004eeb8eea2002774cbbd16593b9e3e48e1d9c3a260a772c7331bfd3b8e39987f69dc31ccc3fa4edf87ca0fa407b4edd8f963b6e4008c9713393b6624786f49daf0f2c1e1818b176d3b561bd838115ba0f942244ed3811638dc42c4ed18ec21f4a767c7610eb11e564c188e90e121c343ea85cf06e91e4e3c980750f293b3618e808b1c6e2342765c9c5122d3b2637286eb0d9211fa763c33308220ed2762c07300e21e5a210c4bd0e35107e2108099083d3b0e25487db1b96175a745c9cf12d218bc74588029d83106475fc67710453af632d865900ed3aee32a865700ed3ae633586a31d6f155c2e84eb580e601d42024eb38b121e84758c7650f913abe3ee8c490e153ab61af835b032a03ca5facbf500621bea632c6c518c93aae4d587d69d53134434e4ea7843e1bda66fc04119bd3a96525809e9d47188c23585269d431b143638b66990312a43eb8c810e0d38de4e2886c9bd7118c2934d0196a217ec58e4c138e0e34043714b9d8fae37ac2e84b958b3e2d4a49fc91b153e033c54786250eea2a7c6b78a9a92372a3c5ce80cf15362a1c3208dc10c8e29fc2e680b1015618943ed8e59123626dc236847b14ce18344eb8a7b0a0625245ca491b9b822a1c3238a7f019e19045458a9b0c4a1f6c72c89b9137626dc23d8475139a26f44eb893f12d225242db866d023a288c05085d10ba61a7434f8557033e05ec258891b136a22940e64b9d9b822a1c3238a7f019e2a6c5478a230142278431286c5173a1f6c72c89bf136e11d44d189d718252e760678a9b173a127c53b8a870c8e033c6e085cd0c82189454d8a8b1c6e1824306870114fe02c405680ab0cda1f6c72c85d3137211b407c89cd0a0a24fc2db80c902920e7439b4e9f865a0d2a71bca8f14fe1b1451180a113c21f6c72c89bf136e11b423a89a313ae38e4609c9891292304c71b4e979cde174262dc47b09ae316c2da49418ef21b92067c0cf15261e9454389410c823a5654586e91b813a4608f85b69d1f1dac3ff4e39816202ac24f84a91c7139963628e2e9a2f0d5c37d49419282253e2cf8a8692832a7c6e080cf1526367405880ad00ca01a43128a7f0cce3a3436086050c02299c53d84a912821e9438386cf0da2253c4e6894b1225253e49f89cb0b6a16dc3ff84770efa345a4a0c9891346253c48940cf819e2a1c73289e5144e2ef430b86191d1e29cc4a08a8b1a563702747c2b70eba203c1e44e6592822a1c03280691d2938463cf86e892f717ec73249419b3a02c4056894114f6180474749419b8236745438641153e18f453f897b0b9a289c0488625099e3a5c3cf8e9b151e3a3405880af015a1b043028a671d2225044de89cf1042200c20683cd1c213a464f28a270b6e16d406b846d1d2229ba74dc7751d353a764de89409d2f1c542d584c692f72a1c31287210e4e2a3c53d897b153e1dd474b8a8b0c7a29fc74dc47b1d3336042da4e9792f601a454380650d263a562cf8666909b1f24426899c92f71c9c53d8721151e370454386250c82191c5458a7f08f616d449f89cd12ce19b46fd40cf950e189454b80cf0e421c9c5478a7b0d8e1d8c4bd864718ca29fa4bdc7630d8e2a7c54386250ffe273c4de897b0dc611ec749c59f14fd350e2e784dc819f033c3f78a971b822a1c6a18a7f0c7a37926a1ca971a8601a403285b11d1a199a6a1cdc1150e19046f240cf9b82350c0674ddf937a25ea067c06900ce377c3cc8dc1011e019404887c10e2a3a4c33385c5019d3a4e6e085cd144e024430084c708c2033e37a80cf151d377e6e08a870c82377a748c6fb044a2ef26a1c7211a862a3a6f8c5a5150522464de8890924f37c44934e8f8d823a364178a7690af1dd442b8cf0924726f44914e31881a))) (q (q (ReplayFast.packedGroup 6 0xdfc195873102323c0c7778b370fc226e44e689cb11be30b477d81c71e3e1132616c4cf04ba29f452089ff1dbe2aac781874d02323bbc59b8c4f15ba0dfc3f089c112de2254081832b1372273446f8731136e275c474837504720a4c103834b079a11340e38129009a21644e2886d06e60be46428321148629fc63f841903b230b2642c74d189e2b7476f8aab06fe3c0c08187310232112c22883cd038e321477d8eef166d3bee3f08cc71e153b7e50081191dbe2cbc027874d189e2b7419587311e06290c53f8eef166e0e043f089b9139a237c45b832106463bec78781db03aa01dc04f848f0b1a141425e870516653c3e22684ff1e0b0f34064834c916f112c787829690e319dc40e808b06ee0dcc4388335136a22dc1254ef7938e243276fc04f1dbe3bda77ecb3912fb0fac409474d966204647818a7f140225f455581031dfa0c5c1918f05166e0e1c3f089b9137e26dc4e689a313ae272c4d089491e262ccc3958c7f0e9a3c1c3e58b390ec23c961f58ebb102d1d363cf874d0e293c4e78e8b369e0b04647154efd9e0625f455581030232112c22883cd07ca071c56e832b06fe38ac59b87e1137226dc4e089cd13ae25bc46f88e9112a0d2c1ba8f0b040e3bf2715c7330fe125f608c8f03140238ac1908efb1dee3bfc599872b1e66113427f83e507d225f277fc7a51e593bee08c8ed3009e3c0c50080f91dbe3cb463f87a50e562cca76fc60303c2054c76f844c9da71ccc3fbc6070fed38ae0278b310232112c1e683e515ba0cac7158b3707021f6c4dc89bf139a268c46f89890696081c14b828d0e5608e46758b329c571ccc79748e78f3e207447348ed817e062407b48e78bae127c38c469b840208d227fc04f029109ee0e384488233046478184cf04ba29f44ff8a4104f60c5c1908447088213fc5988731189e2b74195869b166e0e043ed89b9137e26dc4e689a313ae237c4d088e911ce2aac0818c7f06ea20b411c8b391e222ccc38b879f0f961f443bd8f2491cf313c56e8b3707023bdc56e832b0e62290c53f8a01009e0524064834f040e0a4c38e825b1da6006c24384b901ee141438a80730ad6165a38ec20307851a6e3988447099e20ac417871d16722cbc55588e704ee38ac34d48e78e621c144738b328e0b1e9437444ff84f60c5c08c8f03099e29f4520870511da2cdc3ed89bf1346268427f8aab02060e1c63f8693105a2ce43ba8e230fa61f2c76085310ab6162c3d68b9698ff3cb43d28c7f166513fe781811904f61c144768b370fb626fc4d18989148628040278ef7165e13fc11c8ceb1666093c7744ed39e26007a63fcb2f0cda2cdc3ed89b713ae252479685d712f31e7c48bc49f0e2913fe33684ff166634d438b48ed888e133c415882f16722cbc77f877516661c74555869b11cf31fc374469b82060c5c12e8a7d13fe290411c827710ee2b74195837f06ea23ac4778917139a268c4e589a10ffe1a6c3e9471d809e181c0a8470584f63c0c3958733051613fc599427b9e0629fc50088ed0e62313c56e832b1da60f341f583e908860f9c59c8077091e25e41958731105e1fd459786071556040c1bf8c8509e21c1411c827b06ea1bfc47587611e6d1c16336832b051e081c1a588e711be24244e6895311d6175c37483750e0a1e7c38e4c8586560a5c14a820704720d2c64283749da723b46278add06561cc408c8f0314fa27fc53f8a010892071c7698b3707021f6c4dc89bb136e27044e689bd13ae25bc46f896911d222547858297052a081c114823906960d3c1ba81810206041455580dd1dee076c4418b2f00ee26d4294886500c60f6459c878f103219b4312869e9da70cac39884cf04ba29f44ff8a41105e1fd459786071556040c1bf891706ea08e414a84f10dd21e7c3d2871d8e3a2cca48bc1030cda23a44eb8965111a1a8c09486e91d82160402687ad1da523b67818b311e62245c1e683e507d6110c56e8b39065623b44bccb371daa1f6c4dc89b7139a275c46f88e906963c141038239052e0dd40278103155523b61958b311e5e2aac3ba810306fe20044e789bd11c223b41a58375040e08e4147491796623cc408c8f030892071c77d8b370fb627044b788951e160a5c14a820704721f6c4e0896f112a26dc4eb894911d226fc4d18989137227344bc81c7099e097453e89ff148233ac59982511e662aac081838702520dd402687d510b21b9c2e985d5138a19d422b891709613cce5218a7f1dee0754597809f0cda12f46ee8b350f721c5277dcb311e6229fc4178f2f1df53cc63998b370fb626e44e689cb1e620f341f58eeb16713cc67818733166e1f6c4e0896f112a1cac5998449038e13fc785c045009e2aac0818387025113f6027850a82333c0c2e68a4302321104785411989fa313c56e832b0e6203e478185cd14863cc459b83810fba26e44db89cd13ae237c474837504720a54782804f089206cc08c4f31948617343fa8607018a045a27ec4fd0882290c78185cd1e1739d4785811a89fb2cc427e8f030b9a3cc459b8a431e0617347998b3914021dd44188f35023206cc3ed844913720f3479bc9cd1396200279ac04f0c0607840a984491dbf02f476f4f3387d6112473a81b302353cc659880f9148628044158b390eea3cbc55581170232006406181b31722112456e83cd07ce0cac1bf8801046a) (ReplayFast.packedGroup 6 0x16247a08add06560e0477487c90fa20c5c3a6844b08a20fac0e38b390d4619c45c44ee993062cdc08c8b190fb626fc4d189a10b123d0456e89b9139a272c349827b14fa27fc5208a7f14021e7c3d687ab0f462cd4774831706461f4c3b0875717122ce41f58817089a064c2a08bbb0cbd2e266978f0117113ba65218a7f1402112c1f48bb7056e3ba27a0c27b148629fc50083e50896113418b832106461f443e98b910f3e1e8c3b081b1030e2cd404f80770a2e1d5a79dc2d905753bf61958aab14fa27fc2c487c90fa21d84165874d063a234c4e388631dfa3ce65be8bf69e4b3c9459c4f2b8656290c53f8a01089611441e681e106962aac029820702063cac1464f218af61a8a78fc53f0df93c36167834a8907137426f845709053c0631783db10053b5640087ff07b60f6431680629ceb0bf417d83709a5f10645d8c673104509ee4c18b3702322c6412e8a7d13fe290413d837b073a0e445558add0656362c4dc89bf136e27344d189d71396237c4d088e912923c04595810306e60dd420b8419047234bc4168b3916fa370c40f8bb10cea2e265c48bf69b87105c12e8a7d14821e943d588709a5f040c5978f2d0cda1e7c3d285d71a5e2cca430c821082e10645d8877d16fa2fdc4308863138a271c43688d301160c742bf87d096fb034c1ed834c8f2b105c5da427b93062cdc08c8b1904ba29f44ff8a4116fa2cac3ed89b9137e26ec4e689a3137a272c46f89a112d21e5413d882d16723b04410881f082e19d4045886f10da271c4e2886311a23d0c3ba8bf71662313c56e832b0702346e1ed8e35100509ee59788310b1219b41f587d10d460c5c13d479593062cdc08c8b1916fa2cac3ed89bf134626844dc89cd11be272c3ca8a7d13fe290453f8a010f3e1eb43d587a3166a346c349882d16723b04045886f138e218c4ab8dc3062e0c8c73a87610eea2fdc3ab8b3102e2313c03b8add0a7e0cac1c083db1e1a1bfa73ac8010fa61ffc0c28f3a9b8729f43d58a410f5a260c59b87db1d82022c43789c710c61e944db89d7129223a44dc89cd11be272c4ff8dc303c2112476a83cd07ca20044018add17ee0cac71ac1830699370e12e8a7d148221c45554d1b93062cdc08c8b1916fa2cac3ed89bb137a25a44df89a313422cbc41885890cda0fac71a4b7d93062cdc08c8b1916fa2ce41f5882d165e16243ed89bf1376268c4de89a112d2300c6e14b7d93062cdc12e8a43140239d43b28775166a2cc46278add06560e043ee89b9139a272c46f8b7d1a352116422808a96fb1dd45218a7d13fe28041e6886903d62df273ac79513061fec4188111166e39d418b8f3e9e1f08041e14e759e723c82088ca4314fe28043cf87a516661c5438b84c509860944127809f003e1a0c0ec8165022207123cac983166e046458c879516720fac4168b2f0b121f6c4df89bb134626f44d089691cea370e3e487d10ec20c5c22481c71b861a9273ac983166e046458c87db137626f44b489bf134626842c483eb18062cac3368e359c0e1a8c31281c708920c5c6dd87d298071e8c78f8b3490d31df4401834b069a08640c188b310d22fda5d8c8010f923c3c1ed83d90b0a2ec24d5c06310d32584434479593061fec4188b3702322c6412e8a7d13fe290473a8b2b0fb626e44df89b7139a268c4eb89cb135626844a48ec11e82208440f84170cea022c43689c511a23d0c3ba8b31189e1c9456e8b3306560e042548c031c6a1e527a1c8010f960b2418e4f418fb63b044db89d7129223a44df89a3134226e44e689cb0d26097453e8a410f5a1e943d58b3301161c944378b31138e1dd44ab88010ffe0f340c288711556078422483170fa63cee2c2863490e3040c1c388710ba53ce61e6844310023b546bc4e7593061fec4188f39166e3cec18b844708820a2c73a872516621dd479fc7cb1e2334fc4cf4e7593062cdc08c825d14fa27fc5208a0116661cd436c8c4f15ba0e0478887dd155626fc2f689a316f2054c4d08e750fa2207c07b857b0cd23cf60cb86ba9e77260c3fd88311e722cdc12e8a7d13fe3c841e683e508862b7476a832b0fba26e44df89cd1346272c46f89891002200c1a5834d0eea1df40c18b3117ee1c944328b33136a3c9c45882189e73290c500879f0f462cd468d8d19948629fc50083e91a322eda79ac7610df93cce59a8f318eca200278fca431402346a787c7cb10020f6418e4f099342268c4b5498393063c7c64e4983940229fc1cf8f1f1e1e2ce47808b2b02322c64397872916622ccc2548cf1130a260c4e689d71396266c7844f1f9e022cac4178b2f0dd21e7c3d28b330e521c5c1278f1e9e5f0cac081837f06ea37cc2eb4f1f948628047744f13992e252a787c3eb10262054225844d05be153c0c980769e170dbc0924edb9db61f2277dc0f906e926b639787f491cf1f244cf8895937a26b43eb411982320e7c59b839d15560e4456e832b04ba133c1bd8f0302061f844db89d7129223a41b98375047229044ff8a7d138225bc44a841708323bec473881e9df719b433a808b10e621b44cc89c5114e216402681270252034c0e748e78f4a2ccc39588e69dbf12fc39587149d572734755483d907a002a642c70d01f2127c2f04c7f82ba0f12616c31d1763018c5d888d2921f26d4487474d85de0bb41b841198e9a313c56e8edf1556)) (q (ReplayFast.packedGroup 6 0x241e01089068d3700bc34d405580560152028c02b00a1014e01580528097028c025404981460122026c0a30099012e01a804a809300d4024404d806a013204fc9df013d005e00b809e802b005404f40138026027a00fca47003d2716521801e936b28ec00f49b394c6007a4d8ca4f003d26be52f801e9347296c00f4999947e007a4baca33003d25ce515801e92e3295c00f496f94a6007a4b0ca2f003d255e51b801e92a3292c00f4935944e007a498ca25003d025604a801e8127024c00f40438086007a020c041003d00f601e801e806700cc00f490793b6007a04bc097003d00fe01f801e80c7241c031400b920e002a46dc90711b522a648388a881172584045492d92c224c242fc96110bd219e4cc88669093266442448439332210a488c9991221235e4cc88d690f326d443c4841936a2102458c9b5116122264da8888910726d4441485d936a217236bc9c70dad24264e3895691fb271c49648c7938e231a457c9c7115d22064e38880918b271446248b5938a22d247bc9cd11ed07f64eb81fc90d7275c43542ff92120bfa05dc9090175233e48488fc912f242444b487392de21ca455c96f12a114ee4d1853a8faf26cc3eb487d93621f5a43dc9af0fad1b5e4b886d690f325cc36b487592ea1b5a29dc9350a750bfe46782fe83fb22ac0fe40bb90fa02ea439c87b017521ae43c80ba811721d4045486790e6022a031c86b00c5219643280629093219c031400b9092002a421c84300152106420800a98271b146094bdb806e2f6a5eac03917a938de3628eae9a431e846904e0f87463b4a210c723084132763978c9c9ac720b46b14109806e04220e6c0a50399073e05281ce81bb009406e431d814e0c7210bc027042d08660138218849700e412544af807612ba259c03b096512c601d84b0890300a4240447f805211fa2c5c0a90b15012e011804a8093008c024404d8046013206dc02501b537ae3968dfe8d370b5434d497d905625f26e1c39510ed301e4158c069abb00c46ae4d578062355a2ccc0b10b31133602184cc898f010c26344cb8086132a264c04309911266018849880ab00f402a459b8162166a2cbc0b10b2d1656058859481e300b407840f5805a03d2079c02d01e503de01680f6864b02bc1924329815e0ca20f1c0ad03c5014601e805083d302b40f44053807a014a0f2c0ad03c92fa60218be8822700fc0894115807e045208bc03f022d0966020825884ab010412a411b807e046a24ac03109290c9e0578326846f00bc11b41e7815a079a12bc04104ad096e020825a893700c424d44978062125a24ec031093908d60178234846300bc1184233805e08ca117c02f045d23b601688ec9ad714fc6f54d1b806235aa68cc7870ded313e0cc8667180701d42054bf7809e05425dec5210eb9272e1f58dd09343159c38a41118222290c53f841b083a027c4d08e78937b131438f49bb8d7e1ae40f0860e9343290c500879f0f462cd4596852117e62ef24cac2391745264629887c8931314843dc87569307339c7814949855e1d72492c37f179923a64d18994837b06f43ef48e1882e208246fc04f02a521be4de88e090db08a437b4869939a2642431c66d1e5d218678087b1011621bc4e388631daa1dcc3b8806284f71e1c3ab853f0de906f679b89b8823306f41e2411193062cdc08c8b1902220e74555839115ba362c4db89d711d226fc4d189a11372273446f837b04f6097453e89ff148229fc500886910c22ce41f58efd165e21b459a88b703be195c2278817062e1d843e5486d94fa29046ee8821035e383c19587cb0f921d342bf808b10da2714468831d121b0b24163834a916f2e4c4094871855e0f0a430cd8b137e268c4d089b9139a237c4e5832b10c121a63d18b350f3e260c59b8111073a2aac1c88add1b1626dc4eb894911d20cac1bd88691656346460148698206370c1b9411193762cbc4c18b3704f6046458c8a7d13fe290453f8a01189e2b741c087dd137226fc4e689a31396237c4d0811110d20c5c19187d10f9615fc3b08f2507020cac41084170832022c43789c710c6346c5fb48698222260c59b8c4f15ba0e043ee89bf134626244d089b9139a237c4e5832b13762cbc13d811904ba290c53e89ff14fe28042258451079a0fac0f08b3900a63c1c45b8801166221a43928f27166504466278add13762cbc13d8a7f14021e8c59a8e370646044459c83eb1d76113440b81df172504464dd8b2f189e2b7471b832306421e9459987ab0f5a260c59b83810fba26dc4eb894911d226fc4d189251372273446f89cb065609ec08c8b1904ba29f44ff8a4110e21f143ba877b16621c940888b2b1d82022c437886d138e2714431890d10b23ce4024848290e31e945218a7f140220041e6844d03be07640f08077013e21c45554e378f462cd43cf8983166e0e043ee89b713ae23a44dc89cd11be09ec08c844b1e5634645954c4f93762cbc4c18b3704f609745218a7f14020f94627844b089a2cc418b83210646077c0ec81e1013e01dc5558f1d0fb626e44df89b7139a268c4eb89cb134223a44a488710f963c1c3b08f2890e32ccc2c7855314fa29043cf87ad0f462cd4438851716561a042628578971338dc04549bb93062cdc08c8b190fb626dc4eb88e9137626f44b489bf134626844dc89cd139609ec53e89ff1482) (ReplayFast.packedGroup 6 0x81c109904f2092204c40883fd019e2eec0188a110dfe1c843d28a14a09f084c769866d209e415e81e878520ab16943d18b42a09f084c1038b0f209e1bda829c7a5162141466ee8b12a09b204c40883cd0c4a4132827c7a51fa1413606b834d11ca31b46c75049a096412454787850f462a5a825ca110f0a1e8c50c50499aa2354c5c990478f462d8281bc66d206d41163d18b12a0871b1c5a150418e5a1fba81fcd53207b169459f4d518c9a354281dc81310220f341fe80cf069a2eec06b9039940a3f4c4f450378b4a2c2281ac6071f0540ce3e587c906323d2a818c7610c9a27e45dd8b930f222c4c58786c704261b92817c6d3112940a6814866d205b1694563502b855a1d62814c81f158240864f68a6b0f464082813c9ed14d608545668d5315814096315902381b216da810cf7d15a1407e19683d101b20d3280ec0170026010280dc34d02ea0ed280cc59d1671405e02382729f671bec37a81ff1f65405605b8158a0271e2437e5011808e137a807c7770b0e1f22806c7852017377454b50098426302474f50078ec211b437550059996400e10986ea9feb160c7fa90018b3e2ce27ffcfe316d53ff63d28b6a9feb167c7fa4ffb85ee30427facff51ff319b47fbc5a516553fd65008a7f160e377459a8f7d9ee6192c3268f7c8b072b842c18b489fe71b3c7f8c6d117153fbe3d18b8e9fdb17cc3f983a116193fae3908fe18f4a2d5a7dfc46d0b713e7e1098f66911f0c5c3e845839f5e3da4564858307163e7c3398671165a281c5248a8516a6223c5a587df1372270462c8cd112da3f845c38b8911423f9c7f48d8f0b6a16dc06c8bb30a5e3efa7f4c62b0c4e2eca7f3c38b1f630cb47d84f9f965a207c4478b4b16a61e7c7cf8f7b9bba2d3a447c7d91ef5160e5a9832d1da619cc3388b2d140e29245428b51111e2d2c7f08b8717123bdc7f48aaf0712035c7f58fdd1b1e083c4a189471a7a31ec1a683d11b2a3f9c2f78b1d008e11dc2c184de9fd7035c1c4832d0d2e18ac3138d95079e083c1a988dd11ca26a46368cc50b72333c22d84809fd317cc7f3c7ef0e423f965a68fe38f4a2e3a7f0c41310421e7c3d98f9f169d224e69e8892911f0cb4109888f1fba3f82447c6971fc2084c5428a49140e0cb41c480d71ece0d3c44788dd199e26a458e86c50bde3e0c5a64fe1955e17cc7efcfa30fe5317e62f85bc9fbb0e24630c0d718c2363a7edc2010df93f663668eaa9faf1c8437d4fd58c4e3ee27e9c5f31eed3f46587872116213f3e06b8aa09f9b0bb45c44fcb8ec2214a7e4c9f914ee2c4c40988150cb62e4a7e3c0471c8e137426f8c0b08ae12ca7e2c5e50fdd3f0e5488a5517693f063d78b8e9f7f07343524fbd848208f45c54fbb8fb62d427dcc5830d393ede10386f69f6b1bec37a8fb385c608ba7d8c3cf041e0d2a7d7c59d1ed1357e3c28d5f1d7a20427d6c5891649357e3c8881305c20b5c37e87590eba122c2b88d5e9f5724ac6ca4fa9879a206a7d3cc83136d3e7e3c287571022204c5f18f9e9f4b11b410386fa9f470e845854fa18f0a204440986f50a963e7e0cc865e9f3b09547cdc01d03fe2fd27cccd1116d539c636684a91ce13e5e390872d16453e561d087f89f2710441b94f918aea131a7c7c7210e293e3618c8bb49f170c643e84f89882a104c5da4f8787161f727c2c5ff1eed3e0e39387ee9f0302a405286a29eff3dcc32d86591efb2e4c63a88129d4b2a1c7524f7b940e29245428ac916a2084c1c587df1ece26e27b8c45d0aae16dc2da80d109a214bc7b84f79865a3aaa7bbc3a10fe53dd67b48af69ee7204440a83ff17253dc6240890b1d962eac36884b09edf22247234f6d8ec22042005c6cb0d921b1401d85b50b6e11ec068800a9ed7073442488a6801712c4005891c9ed33d5c7694f67865a31646688eab069e3a7c36486cb01b203441e78bab1b2a3d963138f6388fa16d2497c841125d3d8645081cc9ebf1a7c66b862717693d76560838b15b13d6e3ee8f59870a0e0455e4f5796923d563368b3a9ea70ccc1b84f518ad215cc2844f4f856e3b5a7a6ca1b16b6297454c8ab90d3e1a740e581c91e97161c2c08bb49e93174c0818ab69e8f03bc1fc835c9e8b040c2eb4f43870e0e145504f41871e011c13a4f3989261bf279bc30d06220812795c2530e3d3ca67698aa49e4b15a42cc4f1d8ae613325d7c6cd175d3c1e7698aee9dfb1e843a34ee9934625bc76ac6c70dc53b4e20888229d5f162402384dc9ac30264347468b805e00b41af46898d16026c3444be5812e024c3474a638382046a52fcbe516b10156055805494b71d943ba8b6094af040c5574a5395ee20041e98ae0949f0c9416f82d30eb1292e076814c948f0f4c3ba8a2f148733cc4004a3f8086010438f4a3b8d8a3aaa51bc75713be1e72519c7590dfa276e10089da945f084c6024a2b86be0d741708230944f17ec512c7270fe928862fd89e58e5a1fd24efc75705b21d7a4edc2d5045d275e5bf84930a4a1d5a4e6c6a11e121f4a4e3c82d1ac1007e502801e938b28044e249b593f226d24d9ca21136526c650689b0935f28744d749a39432268a4ccc9fd133125d64f8897492e727a44b94971942a25c24b7ca1112dd25864f6896092af27d44ab49519412254204fc9e5013d24d64f289349263278c498403d805600f2019c9dd0065)))) (q (q (q (ReplayFast.packedGroup 6 0x42ec5c34c31865a30c2869ca7d13fe2cdc1c587dd21a30cb41e989b9192e334447b8e291e020ed4411862d0ce642fa7dcc62d1f71433e5c18800a19b02d42e950c9976643245c350cb8f5e2da22bec8a3170e07342be86a2a19319c4827855b0c5a3dac35147438e860a8261ec025004630f409350c78b3e29f2862c4df14f1430e4728cc5024d218647c8e290c5a3c042098415065a0f4c74f8fb1217e08245d989ab07722e1c46686710542218440f50b98826105485c50c184122e9a85cc7df137233447d88bb3170e19c485c50bf865a3ec41a68849016e227c0ac50b992d2228c85c8b86a17b30247f350b98ab60734351509f83421a7a75cc1cd1d713fb62c18411213e2b2c85990b91fda0e245868ab11fa63afc59e4fed90460cb41e981a90cee0ed459e88f910de0d3406b8fed156142e685c90bb8f5a208285ccacb149a282c544837d216942de19689cf139221bc44a88f5076a0ecc0fd874505420174107815901a20d4285accb9215f0cb41e988671712227c8578e29100218c43198d9518633ec41628c3111b942be19689cf139221bc47a90af076942ce565832d07a62d6c1c58bdd1372325c47b8801076620843b0874105321e7c3ac8b58a1571d14150509f8c5238a44e488230ce219cc41083d3065a23d41d982f7076a274c4b689cf1d3a326c854909f14d228b4433889f2155427e1be909ea16303641a8509f9d3a42a4411867310420bdc673886f1d3e407c7d882090b4a427a853c6710ce618a471489cf1986429c7ad8ad2a15f0cb480f834d215b03440ac50a78c5238a44e78e9d214e0e2c52e8a99170e226c85490aba0460562854c0d10b6d429e3148e29139e3a7464d89d312da330c437832d07a61f7c74f901f1f620d3452e8a990412034484550a597ae21ea659c6751965428e2b085d0a14319d467e509f948a2a04845509d87160cb41e989b9136e325c66888f71c5220047f38e9f203e0d3429c820901a2365443288411352226446286d302b20a841dc508b9116413e338904e91172e248458b868b07160c445909395c61044849509b8f462082849d093104542663638ae8a12f1e9457350958f462ba2849c66d0b4a2b7a848c81510261e445dd508f88f6136a846cb89170e3fa46bd80d5019a422e6ca84711079422628788fd170d421e25f871e907f3d9c4d486e7067220fa7b3c6cb0d9220f2445c58311162d745658f67161942162db85350b713d9e5458a0d065a354c5aa82131a763df43b08f6716b1420e0d683729087158c33b89a90d961b2442150818f462d62445c5831116419283ecfe91b1d419620890649a1323946628c6d11c634f406b804708f62f2c6848ccea0ef1c846298b6aa0df080c15c506599ce16945a34ff59a562d1a7afc7df137233447d8901f138225b4104906920ca1054209881d1ebd222e7fa888b0b0541563039040a06325142db4f678d8e37264d48dc89117222c7b390311eb22b4a818c37d1ecd3e7e23d85b89ecf222c19690311ece41bc83b87df137226fc4e08cd1194a25b4612901f1f620d3c06b8f9f20d641b483f841508263d7c338907c9ebf41540e68f5ea0ff0cb43ef89b919a20d3c06b8fb1203e30944e0896d137e329441088230ce619c4839907d97122e1c4508d951fd207342c386a4a0f721740254f9f865a334461290791f3e00d401c8270a0f3028c0538274a0ef104467390758b4a2d12839c2f105f609b2838c2f7176941be19680270426082410790210fbe26e44e08c5919a225b480f906b20da4194834881d082a104c7af9055039a035c82b855b19fa1ec434e8627135621d675585b908b621d282bc7df1372316482b506d93ba288c6a98a50a0d31f7c41186710ce620844dc8cd1203e23dc62c8209004e0cb483488f718b2083c1048213004e0cb43138fe913562e1c75587b30f6e0bdc43a845b07660d242dc506b93c602846a98a8ca0d3418c42185b5204f116c75548439086210444f8e4702b241a2810ca1d1536354c5b14f6794d229ac4f589ed145a2b4c6a98acd0fbe26e47b38a6b13da354c5668a2d13d629a4813820d20424192834c2f70775419e5c48b871b2a3fa423e85bca0cb1f7c4dc8cd1203e316440f88210ce619c420990579712391c5c38d951fd211c48318840a063222c56090310ce619c43368b1514ea28e44fb87df13722e3c40e8f9f20ae1f7c4dc8cd1203e23dc196881310220f3431283b507663fec831c0d11af511c623885b4a0c30cb452e8a9920c223745cf88f506e63dbc05c83b4a0c30cb480f834d01a2297454c8f6f20c223aa7b7c3731cea3dbc084506191ee0ed47fd83b2a09b16d423686fca0630cb4411841508262c5453b8a75147227dc3ef89b91382332c668896d203e3ec47af9055039a035c82690310699415645088a317123fa4827c55b0d3940a63ef8b14911740a41be888a9be3259c6fd488ba0522e3c82790371da619a433986710cda20744458df1065a415440a83cd1d3e237447a83b502aa188c2d28be3140a31d282ac62520aa28147e98fdd13d141566a88b9320a940ee2d28b4291170cb4409881120760f341fe8625019e23745dd8b9f11ea27744f183b507660bdc433888b06e602e47ee8108a06f40dc82c505f88f61baa82ec5ef1f05416e4fc8b93208940c61e69031102941661d68f06a09f) (ReplayFast.packedGroup 6 0x406e4158b0a97bb07245da48618ace165a3a2c0b70775001e003886115a60df45ad83d3065a1d142088b370c5238a44e488f5076a0ecc410901b10451d165ad8ad30e8a2d42430c00710c229345058a8915960e2c8388b2f17ba42cc20a8413213941c62d8838b21b9406e17b90a690c30e040038861145a27ac5348411104632e433987dd20360f4c4dc8c971c522004316907090c3001c86888610822434a868c62921cd2186003874510c21f745038a8521a11d16208901b0b6210443a2510f8dfa44364ed875ca217276c37b5109833e0dca883cb6d0d8e2d8a87ac69f0d3a067c87a51039f0e2dc287bc5891bf605fc35147678b0a1d9c3e44007800e3b4a85ec1cd10ce229a85cc189017e03c2816c59f15913fee2c48f5f8f921f44165831c800f001c7a6c59f0b3a3d5a040c32d2059001e0038b5d16b6020476948758e46338a040cacb07162cbc5448a0b149a0cb487990bd1f0e02044dc86251996334447b8411104232e434b83cd0f462d6487e8b5504260d3c06885b31d561bac36586c90a722e9a34bc32d069a0ed41d980d103523fea040cacb07162cbc5448a0b149a0cb487990bd1f0e418c4dc89b7173e10444108cb90f5a420c47b8c5911162e1c44d8159077607ec7554007800e02045648697165a3d345a8862b0c4e21d234bcb2d10461a5c3158627140e29245428b5107163e1c66190b88d2f2d447c390f7138225b47c040818ce619c45038a49150a2b245968b51010242f47c390f31ebe270420990d912da219c7f488a7039a3d2c3524007800e1a5c76950fd8f0a206243ac0d70712208c2098415103e0cb46c590bd1372270462c8cd112da309c1a78f810426082487e89ab19fa1ec443a502d87a238d234bc66d0d2e40b2830c3bb076a0b0c17b8ff79fd22e1a34bc66d20c23fdc1c4869701ae440c0518a990256331c7c351038cda020483a50618cda3fdc336906121ff1694540507d893e1372830c66d0ce219cc83e8a1b14ba10441be8b8f20c20f3c7f4907f8f5a2e1a003ced3065a19cc338866d000e29a45168ad3158a3d643ef8411171e418c4dc89b718b22e7c6c78f6e800f19c4339832d000e0e2483f8a7d14822cdc6c590bd08222e3c4dc89b719a223dc5cf8da306e63d4c73a80fb04762e1c44d88c70f46056487cc2a1077541fe20890f8810319c433990fd08260202003c66d0ce219cc196907f14fa290459b838b08222e3c3ee89b9136e33445cf8f6f06e63d4c73a8005000e02d41218b87069e3aac3d182130dad41fe83f866d0ce219cc196907d14362974208837d171e41841e883cf0f5a2e247a588a1039a1a944b48e9d1bee42a47b7507d865a3e1c4db8b9f08223d7c7eec03700720de27afc38b1f0e26e46688c271ebd3d361c488230826105440f832d01ae43fc8818a5d0f5643647a6820f1fb93d3650d838901ae43fc08e8f4d12d23a7483e510584120d3a881c38901ae43fc6c590fd138225b482751018f0a1bf26d1c32d07a2368a87cc38901ae43fc040866d20e941a687c83b28103035c1c486710ce60cb46c590fd137202046689069069d43fe05480a501461a94095889112d143f606b8389065a362c85e89b9138231646688cc5184e0d3c104908d006e00d409350fb847226fc5eb870ca1f30a643ac50f7904610541c590bd21e63e1c4dc89c119a225b4613869f0d3a43d60e688a30b0e2eca83fc0a9014a2a643528cdb1f0d3d7e1c58f5f20fd43ce1c587df17be407a85ec38b2179160e2c1908aa1e30f5440082c5076543be0d28ec69f171eb47c550d9882a104c5c3509388220ccc1c18bcc9f270ccc7c94ba384862e8a845d09315c13fb65378013002e00544ba4fdf823e1a7a2c1cfed15920df42c14f618c522cb22c1cfed15923fb45a48fed0b0610445038a8521a21f745a88a851492281c80d908b1ec22abc86c88229ec317fc7ef4d799f02413c34f8cc1971205ec7b0486196a235e45428a49140e30246608860a1170cb41e9908b140e29245428b2d0c5238a44e488f5076620844118cb905ee19cc85750ed939e330c875c7df16a1422e8458b2ca1d31e94599508b865a0f4c3148e29139e21bc6128e9f203e3ec41a6820901a218a471489d312da273c74e8413082a2924542908a834b069405c8158a1cf35e471450e585de09ca7fcc1ab034204a20d3c1a7217d3fb67f685831ff22b2c208837d18232a245058a4d065a0f4c61889cf139221bc47a834d076a20844118cb902ea02dc3d681a9182130c619683d31c52200429c8c3121c605e40c183b5069a21bc47c48bb865a0f4c71488010a7222ec871817f03062df4670812aa1c718d442489589177083c7d882cb117609d286ecd7907a62a24505832d1c52200486e90e18306437e604834ca1bb14e431a895b217a018a7fccfed08223fe286dc01512c141c619689b919a223dc74f83b310420b3c83850d7802a26ba7fcc59f1ff1378e26c8de31849406e19683d320351d1619683d321ae273c4e4886f11ea3a7c7d8834d076a0ecc4108823041202dc17b867302b2227c46582a10e8a225286bd0c71046435c68e8a1aa1af434486b87df14b9406e78089cf139221bc47a901a9ff33fe441150d98ce219cc19683d321ae273c4e4886f11ea0d341da83b31042032c7fd50d78ce219cc1e98e29100218b46188bb321ab)) (q (ReplayFast.packedGroup 6 0x1eac5898b11226a2c3c80483cd07a23f247c49155160d18de17d832d21163b4c31b8b71153628743348b510c82167c8108b37042624443018ab90712035c1a788dd13521b1c7be8b6c9223084c54d8a1d1ac61af435c81e10b262ae463a838901ae205c1a78b9311ba2db436389a88c6f19a4845838b0fba26e44df89b718b2334447b8ca5122210444108cb90f3e1e8c3d287ad16de2dac31b8abb1ce607843018b470d8221d42c885930b4a169c2928a3692230e2c3ee89b919a23f9c1968c25137e329466584cf2116244465a901f22ca40fc109915520f20d3c5d980d710b63aac02586c90d9609c401c8baca07f2844547903f169545ae7b988b707fa3aea8b2d08b0cd2457c2f4916722ca45a605680b10d81459e2d28a08a2cb358c4e3515f940a2a0c6a98b3a996b0e2c3ee89b9199619a465a821320120f348ae8a7f14022cac2f48d63116e394459a515d8ca2205265accb50cd2457c5984cb58cd24572488c38b065a1f744dc8cd1184a26dc69489bf194a332c33484cf0d2632d475589110426455436486cb20f22eb48b1c03b006e1752488c38b0fba26e41968eab19a2407c62c891120d6256c8368a4892b7104484d895aa0d741ac542495b8cea19dc1c587dd137233441968c25136e26fc65288f718b2104441087ad12b5458642c804a9223035c6c785b908b614d424086391222256265ac38b22ba457c5968b310c8232d28afc5f50ca2167c35c8a09150e164c63a8814a2bb457453f8a011aa62cb28aec5f50b3e358c5048a87138d456e320867b0d7941ee36c907aa2b3162c8abc063127542c619683d121612eb61968fb1203e0d3c5d68d94a2ab11f43bb9002a1f330641ff89c6a0f740845a85059a0b232d665a9008a0b32d845088a8f1efd0bee845907b05f620cc36bd08520b22c5419686930fba26e44db8c5919a223dc5cf8fb1082232e44108a7514722c143d187ad16261b5c841d08310891b5e51c8a75065a309433b8b87161619042cf8b07203e1a5c5d983cd08ee43f42dc8b0f01a2210a17dc32d105a298454e8b7122062ca41c589b9137e26dc4e08cd111ee398469e8b9f198a3ec476990b303f610441b98f53171e08ec65c81ad05f61e8c0458f6f119a02e487c41fb871633447d888f718b2332c5948a1f153a298419686770cea2d4c208882118a61e8c3d68867170e227c2cf8b39203e3aac5d9858508ee396426b85b90a72128406890030dae05640fd83baa1670e2c7d88a1f153a298434980471b46350c5a39155216620843d6859d1672035c66781a310ce229c0e751558ab6157c26e4d439b46011c7d886770cea42cc41087ad10ce2e1c4539071039e16146a18128a16720747c485850f9214dc808507ba1163b4c8598833210a40a683d8c7b138640a2842c38b162941ee208907b10421e7c3d29029136e2e7c5889085161141ee20888210cea19dc8aa8411099e1e8c3d68b0b0b3e40a41968c25137226fc4db8c5911ee329458a8a7514722c1c4adce4720f6256a8aac389082240a44dc8cd110421e7c3d187a507120cb48aa8b0b0b3e2c1c06b834f04262c3a8aac32d22aa19042cf91571aee0f3487e8b12a2af2cd489a8b32a2ab2d3c89a8b4ca16720b45b89103071626e44df89b718b2334447b8ca5173e104465c88210f3e1e8c3d287ad16d618dc7398b47210b12fc859871e9ce7287c54e8a61099e19dc7238b5310ba012c800895b970e231c44d8fe707160cb480f869713522ecc842832d06920344138815903f243e231bc38b065a18dc5a3859d10ea2ce45b280d71ce518de1c58da3143e2a7453086930cee212c5c3895b20e2455429a8d9f0c6d45565a98d8f2001454e13384de9d9f3b3c3e95151a28a45346ca914f8c5a1dec3ff514d8c5e452e1eb880297bb16246fd8fb90d4618bc5ee51498efa451e18d87d2a28b0f548a1c77d10013a464a68e9d1d22174a8a0c7610dea11b42da4fdf9d3a25344b685b71fbe174a89fc3d5100144f639086f6a0c30ccc1b98f6f016a02e48308d7aa117001c845513b95be44e62d28ae0a26f1b4411e8708a26b1e143919133a2161d62898c72319e944be70a86a0a22b445426b512d8d3a068c35251238b0e14dc3e44feb96fe1252608c4a10ba1001e4c18583000e448c5ae83d315962a24526832d082230445978823197220847f589c911ea0ed4895c1a9216d3fae3d18b590f3e0f4c40087610eea2d543ac8feb221542be0d490ae8e8707ec3a14c1186fa16c460851298b161f3a893c60713c9069e4d588cd07a60cb40d3512390562c324c1c9830822339c81bcac70b4a2b227eec31d0fa5260e81b912308220f4c19688230ce619c433689830c5238a44e78df710423f7485b90ffa1fe2a1285bc32d139223d41d982f70116219c466889f216d444e37b86fd0e5a12526bbc3891aed33ce679834c834f30140d39112a24b167c58551239e9a3b4a890c31b0efa1f2a88fc025004e0d4288ec77b0f91446e05387d0a2330a643cf87ad054223344d587591529445e0548f4aa22b34a448f5113877208241505037800e160c81b9065a0ca2d4a888c3a11449439e24f85d0a1bb16243d287c88967011c25950d38e4e338a81bc82b206e2c2a512c607144942ce11c8f52a14f1174258509d8b121f42259d01109ba11be23784b2a0e30e246d18fb11765) (ReplayFast.packedGroup 6 0x69c54c8a5d14360f4c196869318624164744c1a9035a0ed474488f8a0b3328c85a503f87a60cb447a83b5194632e48574fa78eea1f220d3c3d3065a0e2c3ee89b9137e325c66888f71cc238a44009145223e0d2c65180810ec21dec3b28209034e0ecc88c8820834f020419683d3223e20747f381a68e830ecc3a088209ca30e2c80f86751f0e26e447b8697104135567d387dc9377233c4ea483f865a422c1d681fb107e2b5453589ed1052355433489bb0c0a17dc3008aa1158a2b0c06b8ac90c8239446a98f73159a2b4423d86c70b7231b443e49bb8cd220a41d6903f13762b2281fc82913da29ac31b8fef15a140660f086bc9aab35545605009905219442e586c30d7a15a42a287ef09ea16526aac82913da29ac31b8ddd15a120fe0fd908b1da620fc58b8669075a20a46aa8601161639463208811102a3ad417284050316064431186bf0aca16526aac8290cd20eb458589bb8c821af440888150322224e1728404907f20bc6aa88931ca22d9410989bb168e2d9450f8a9d14c220bc1968fd30fe62aec1bd841120120d3c47188dd179e2e7c1b98ca3197216740d680fb170e20fc59c500981ae40624ddcb530cea19dc41788931ca22d9450f8a9d14c20cb4208837d137623745cf8373194643e26add0c1170d26ee50f8a9d14c2167c59c89bb21a9224e50f8a9d14c21a4c30285f70bd6180455d8b39168e2ca406b86770cea328c5c38867114e224c4728c6d198a363c667817f039d224e06b8389203e41c40e7858508ee333c44990109aab20bc334832d0d2641dc30285f70bd640fc8048d551ab62ab45958a0504260e2406b8637069e2d0c4718bcf18c5402681f90770c0217dc302882f0cd219dc33a905906fa1a4c83d87a320d6238c4728bcf1cc232946368cc518c63f9c8048ca315662cc45908b8701ae363c3b38909199e05fc31c506b865a30943d18ca3104241ac1098c631d3e25dc1d7898f17e141ae5288a8d15662cc45908b8720e241ac4cf8766a0f741ec85988e518da440c55b89e90c6d440e88186371402420c4fe5103966a2c94841c0d71f3d40fe417866920b240fa83bc37d105e1f6483b841122062eb46518b8f19721e8c841511b81f620fa841d07b04260cb434990b311c623746528b9f20f240248415103975a0cb42088de3220542ce83d90b304260f3474f5103882219d433b832d19462e3c3d1907b042642cc1e68e9f11c623746528b9f20f240241b990f9970e0414860cf67135142ce8598dd1169d42ce31b9085902a1904504507b942218dc5b05077905e2eb481f506b808e035c1c4832d1d3a224443788950b72049c1a78da31f6211dc22d80fd21814106233856d098d40f632b8814a0431af436185690b29394620890770fdd36de59f85a51695318e1098e5098ab11ec6314911905e39cc3c280cf1021239e40f8ddd0f4a2d9a36bc601208107ee0fd8ac103f62b54845882d15a61a4c76986d7206d205e49b858a8daf28b44f689eb14d629a456a832d0cee19d45648d530b3e2b3456287db137231646688eab19462e1c4848f6701a242a42dc847d0dbe42c431c46379ee6195c8b542fb88da36da0fdd08b0c6e07ec36b8b1683f718dc17d832d2116205c5b8910316523b4c1c589b9137e26dc4e0866919a2398469e8b9f198a42cc55d81fb03c22d1c2f686bd0d82151c20883730b2a03e42b385e0902f0cb48458ed3102e2c9c4738b4506fa167459b907b16c6084c4888b6d0f461b1c5fd8c5512ee263c5f88d9d875e2082488ca9b143a24445a849bb84260cb47d8901f069e2ecc06891551ece31a2488c6411ee5239e54d8a1d0cd217345a886412042167c4dd857b1ee62db43d186c70ec6239a421ce610f91205e4218fef07161f744df8ca520d641b44dc8d9d12220e2c3ee89b918b2332c40b5009806a00e4528821304e1205e6ce838b1e06205c8428b4a902f0e2c320903d201211ec40b50f381ae333a488c32d19a230946658a3d16422c64109915512223aaa6cec38b1b3941ae6e0903f9fde40fa7f3c0a92235328e20990ba92b71e3c65148439fce210c7f7895a9ac711ec5e1484387161f744df8ca520da26e4668832d184a26dc47b89dd1422282410990090b3e0d3c1e88a0108220344421882092b70e2c3ee8fe70cd241644dc8ccb12b6358c8358b61169e2cd4804847b0c82205e1e68817200541b683c8213151941ae334905907161f744dc8c59199641ac8369085a01211ec5e583cd2006189440bc761102d41b67be8b4aa0d73df45964d638b3e358a4adc38b0fba26e4668832d147a29e458e8b210b3e084c58c834f01ae256a7f3c66920b20e2c19687dd1372334461289c1198a26fc69e8e610d261b64835903f0f463f9c320906d1aa620444fe87610f92350c2bd89e903c21afa7f3c38b0fba19a482c903f0f46208436c906b0cea26e46688fe7065a30944e08cc5137e34f47308693163a29243b38f891a8643cc5578b2d03c217e432886bca0b302b40588a870c821afa81fce73169e28646a95029983e23927e4c19f039d39ce87c8785005e00c437e4d9d8ca241626b1cf7f169d2eb65d69168996b00b40188a010ca2172a5d6c0ad0162367436149118d921b2c5d6463785f6422c31b8b17210a40a458a90850fba27dc53a8a391372332c6688fe71046207c6ee879f0f4a))) (q (q (ReplayFast.packedGroup 6 0x459c00f51f98b4a25428fbc7070e1a1b3c5ed51f5805a00ac1d08148a3db00b401791ec9953090c1c28ca90fb947ce1f583c2a3e300b401791ef87f60d82345c37b07021a2c4f851ed872a0d7a5ccc9a9173147ae1f283c2a3d31e843668df8a3cf0c1c19251e58e5626625d8c4151761478e1c68a4699ef1eac67b51e18f5619d441251df805a00ac0f08603029547764168dd0a3b714bc29885b4a3b306148ebc1810b6d47563d58671103d474e33a8cb0a3a3278c01081031b9a0dcc74490af0ba9473e4168814a39b0f4c0de51cb9ada20028e4d1030d2a37728e3ce75170d47165c391c3882e39d441051c1856a1d628dfccb9108946f664b86db0ffd46ee1bd8011001e00341c8839d12ea25cc06b834f13521b7c2dc51b9a006084c8dbc5b3069d1b6e62c8eab0db616d28dac1cb0d4946ce1c582130d8e2e028d8c213170146be2f591ad905e334a8c9d193102946ae36486cb175534261098d09069d46a6149829706060c9a62ac21318a9469e2f991a587461fca8d1c7a51db9468636486cb174d467e35f87e70d75290e521834ca33b1c9c50a519b9156244a8ccc729232f284442b8970a32b0554763426b81ae09ac6e651938c8225428c8cf1d0a051f1e3e38274a31f00c4015806f231b141c430850a9a5b11ec69685b4a317191c4a851898e2e1c7c8c3c727098d46168548215041a03648c1c47d08ea2e9a8c0c629100545fe4d489c8a2fb0044007800d1422412c390878512e239c450c517b938a45e62cf8950a2ef08546e251758f121e1c03b517384861b3c1ba8105108145c6076835ca2df1754737870aa2db11a42b384cca2d712ac2568b8aa2d31004201807697fb204c408840108062ff2685c81310221bdc0cc8d0aa26b0fcc1fa9134a2cb23cc3eb51359d7a01dc2a688109c9b0dd472685b8a257273c400494581ae25142dc511f88c2133288cc373178b2f14475510b878a0b5c1e54ce98d8a3834121897717fe33a2881c7c921ff31043ee50f9878a0f241858f3aa1ab08ac37b50c599962672634c6c718d2318a861c53121c542fe6ef886f0dca42de3ea834aa0131944408881505ca402403b85490d721b0c21d81b703c540260c88195201142d663486e2a16708ac3c4878706b60d7c0ca8076a1632a2c00a8013136142b61ec87811001280e365832f1d55215e3ba86c50f4a20848568a030e0e304c42b8985130e00a429a8ccb192e267c5fc88011fce1f2c0c282cd13562364482831d1c1a10441ee4a038f4a20843628a03133e261c6758369112942be01d90b294071e9440f855f140600ec41090ad035e1b143ba8fe70f922e244258937123a42bc3718bcf13a21ffc29886950b1542be2af84570a5e12bc336858a94071e9440f84a921fe19a425487a50eea42d43e490b10af6162461c8a0b14062f3c4df89d10fb61ffc50d862513ee17ac85750b580761e943628775133e26746ef8c9717f21b8c61c87ff100220841668479030a42b4859cbb31f6142c601d87a50d8a1dd43e487cb0b0a13443718bcf13a220843ff8801215a3ec40c282c9176542b63d2877505f20bbc6758e1d0f9541ae5cf89a906e60dc436780fb01fe2f5282cc39310ed40fe0dc81129f63157c75dc1af170d3a261b982f906e9128625085d49cc7032c198834c9bc71cc402785069a871bbc378855099c3005400b803e986307840a94bdf805a00c42e5495f8c822a1c4af4a098152028c862495f94123aea41fc83f000610445168a6907a60cb44af8bdf15a6208c651882119721e7c3d187a515a22b3c67089cf139221bc47a83b3076a06a46184ce187a620043b08775159a1d64390910a97bf257c5168a6907a60cb44118bdf139e272443788f507660ed46518821197206a43d18c31970e226c46388bb06a242c48564bdf945a27ac53483d3065a38a48a286310c662ecc69f88f9076a328c65c81a9170d291e06b8d8b17be0d324afd02d158922ee0f782c10541136625885d4834f210c4e8408783e60862041ce630ba5000e41f832d21161a4c0d387d91da6104404186050bee17ac300800313ce0e2426c4003865a0f4c6708003071228a45558aad1a8619dc8354003865a0f4c67088bb1a86000c4e789c910de23d46bb83b5104228a4895400387a60cb400188dd1aee28a4556867720b1020e1be8a471862378c1e9832d01063ec46188de30006237404340039c5218cc8a28631135623341e988010eca0cb447a903f0766328c00182a0810f30c47148633228a378c318884912be0f4c041832d0d263a2485f90590cf20ed401d803711f225342ea4083810e020c04490b49863378c5238c309bc71f641968de2948f291c5468c5315223084814c82f14e930c61e9832d0d2632e46188fb1939e27244378df711ea30147d883b3076a328c410820903521e8c15088cd011600dc1b94d5981ae049a6a1c6750abe15646ac8aad008e35dc81484dc91770cb41e98ce1155629045958b19008e22ec4e789d1112221bc4918e611a8542be41786b8a0f720bc7c2474191f21d02670c0a514ca29f46708a7889b3009401184d9184a430c4f350778d26438a838c7750fa5069e41f908b034e3b4a835d06b216e2082835ce29228a18cc3188bb319462e1a670c0d71aee338466741a786fa10440d38a9914ba286c5a8906b139240fc2cf8b36a0d7) (ReplayFast.packedGroup 6 0x2df450086310c6611ec8dd8bb32106216c4f4804903c217b426f8149140a156c07c8ec11d122e1a5bec6f913fa0974008800f001a17e46828972948f1be44fe8011001e0034618897306560e043ef89b7173e30ac4dc8cd116fa26fc7308c970c4a278c4ee80211b962f7c5008631148e2ecc3fe89f50f56471a6e5c3d92285341619583810fbe26dc5cf8c2b137233445be89bf1cc2325c4f189dd00421dd485689f50f5639d45c38b891766234462ec5311fb930ae20c80ff06e527d64f189dd0042207c41087c9035e105c2bf858517691be6008800f001a27d461586f90e561cc48cb46f9870200c40158011001e0034017850b0a0e15ec24f8c5d003e12fc4b888570f4a284437c910298bb317465b4c31873a30c265bc7df196b372c2ea4c5d81f2040c8ef89e898570e041958011001e003430185e90bea1f7c4b98a05140226dc52386310c662e7c69483d923a127d6008800f001a27b6506920912a1260e5cf837502061a2e8fc801e8b070bdc1c08031005e388c50887dd1372325c79a87fe85ef07ec008800f001a26cc17b8973001a003c00883ad22f60e043ee89b919a2316419580d7148e0d3c16685828b371a9409585890099160e06b89e3004235fc2dc81850a6a10ce1f1884912050bde1c087dd0022003c006839d05ee28340fd83eb07020cac3ec89e300da01ac016802b004200bc4df89b7138239845eb8b9f1a5225b42c18149029e071c0ea859b062e10cc1908447078a0f0c15d809f183205bc2a9852114221a2c149898312e21cd436287a519d61c1c2f88a050cda12ac5ed85d293071cac3dc89fd1f961d5a345c317006200ac008800f001a09fc12d87b90eae1d843e9857b0b12266425e85048b37003c0068a0d03f60fac036806b005601bc017828d052e08e41b8840d078a0f0c0b783090576027c12d85210e561ee438889fd0b3634142bc4583936e2e7c0fd83eb07020cac035800d01f20dcc20683c503723c5408d42f783f60fac016802b001a20b40f08c31089a05242f6841d023507ee4fa82f70b0607ec4f48011001e00344d789b323e225d41c0868b1306283461581e1105a003c006801123e225d41c08411066600b4015837301f205240a5839d0bda258450287e11372334420889e313ba0044007800d1da639444a883cd1ba1260e20889e313ba00843ef89b9136e23dc5cf8ce71762208465c90608d17003c006801123e225d41c08411066600b401589c50d1628344c1839d18560dcc07c814f0bce339c502468b801a004400789c50bf232d20fdc00d001e00444d991f10022003c00689af12ea1044018802f18a61a2c0fd8a1518ba2842345c38708220ccc4f189dd0042362c4dc89b7173e3b4c4108cb906e606b473a80fb170e3d9c7554583801a003c00882f713661a2c50691f112ea20ac4fa83330b060dfc1be89e9207227b43368c9f1c1e25c44fe84a9173a32743628a108b070034007801105ee26cc415868b141a25442cf8a0123e225d44fa84110b0632dc06b8ce7207134b640a88130c4a1fc43368d2d22f9160e007800d00220bdc4d991f110561a2c4fa87f3073e160a824c02d005600341d08fd302a6053c0ea811a996f20ac007800d002247c44ba8951066642144f490390c0e27f482488eb18b233442db8cb70699412650683a1105647c42088333005600bc1b9837101f208e48fa9049087e0a342c150498cda20ac40a88130c4a209c6969048a10b20ac007800d002247c44ba895108220ccc868834d079a20543128d8f210a24f2868c00f001a00444a8841106662374842cb9f06e6040c488c5a5003d1a2e007800d002247c44ba882b13ea104419990d10d1624442f58605140a25cc4a8810301ae37441b983cd17892446007800d002247c44ba868b21a220ac34b897301ae24444d488dd069a0f3484249118d16003c006801123e225d434b897301ae20ac88c89a3122228443628a15193e3e0c4b08c5513f9446636386cd1422308450a4697874230c2345c011001e00344e285f719690bde4fa82f70d2e27c434591ed14391a2e34b89f10d16104419989e313ba1f7c4dc89b71986325c47b8b9f10423b4c65c837306e239d40d6808b119a44628ccc6310ffd4466199841121e200b4008800f001a00bc1af836107220f344b08801076608ec3a082a08d2f1a4c008800f001a434488c89af07a6104419989e313ba00840de87df1372325c66888f71c5243c44108ed31972020429c869721c5446686883d308220ccc008800f001a46642f585f70c0a281450089730206035c88c5199905e0cf4008800f001a1fcc1cf800312c130c6016802b18614346016802b06f60dfc1c089e9143a181461842f793ea104419989e313ba0044007800d141a481c4ba83d3000e25449048e29171e273c4e4886f1bee23d46978ce719720ed41d9801f05ee2e1c44d90d1143a0e7c905837f13d217cc3fa89ad2331482e1a6837302ea0692868c68b21a14826008800f001a18a42cf89c4a40f27d4208833313c627740168011001e0084006802f23da0d7c1b089af06f60f343ef89b9136e325c47b8b9f1006453487883b31a5e32e41b8862d1b2a0bcc5c4520586be109c1b0520388b2143a900c8f306e947fe21786bca13f19bc84f51fd820e174a868c011001e0034868917aa3f7212448183dca2cf)) (q (ReplayFast.packedGroup 6 0x20842ad852f05ea11640d790889e2b24cc2874f0b8c9a25426dac00d126a2e4c3c2878d0ec236d2728c79f0f4a28fc4b84e4d86ba0d841cc82309b6b26d42018db5135e0e544158815032e0d726dac7db001a010402189b9199636d44ab8e1d971e1e7c3d2871f12e136d62018db5072208c41b08197031220542188cac9b6b0034201896f008200f41ae88771e8e065c0c482070462271440a8cad0dd62fe421a847b12e2479414a4637801a18da6c9c00d012a3cec6becd87104135e61dd8d6783ea092a696c66d0d39342617c80209a0b17542af85d298ab09048398708834704042e981a3024927762e989dd024918de416863698633b045c44bdf8422082c5d34b7d841a0cbc1a74a6382060492523c6011f05284606b8a10943b1eec8e04a1188f6319c5084a198c021fba1a9cf210a05034e1ed80d306a52856418844c9423084c62a87d517f528363d78820940b12ec2824a0190561fc24fec5770ead27e60d081a3104527d670e87d093e30cc475549ed83b21aea0fbc1f703da0d2a4f4c3371d5527760e38d9293070fc41b0400d801a27e205dc0d1017524463148e2889a722c410c44a58abe1c1a0fdcc33049501be15a875e80db0c4c211406b8cea12942e840318d922102017c84912b218e2016c7290fe900ae8df8822804320f47d84011861a0f2a007c0d7128a0d3446e88e51a523314269400d8022003c00681fb00da287401089b307d620ac8c981fb001a003c008802113660fac0368a1d10562054312802f1b8625d45068031209225cc016859d00562812016ca0d0c4a01ac008800f00de0034500865f005a2442018ca0d07d620ac40a800f001a0044035806f0062007c2f285a50cbd1a5e06b8d0880630fac41588150c4a003c0068011005e370c4ba802b13d20e842ff8607140234b44fe402b8022003c006802d22f50086007800d002245ec007800d002200bc0fd806d143a370c4ba87fb06560084508802b12e60dfc06b8697141a20bc4c189fd006219a44ee872f0e4225844b880470486278c07c8103003e17ac035801100de17846b384c90ace1ae24f1c1271b6a0dd24eec9830b6200440178bf4806300c401786fb0022003c00687211a2225c24c1c031005e1cb437d4697801e0034008802f03f601b450e8dc312ea00ac4b9862922ce00b6336885080570084508806d143a277408e8697141a18a401586070be627f4502866d1a5e339c20b802d127a25946bc85b6805b00c40178d291b063f5c50a402b80da287434b8a0d0742003c0068011005e07ec6e18975065600b4015814f02a603e40e381d502361fd46f589ad0e4227f44b089710b120df412186a506ea2e7c4b242f78c5216d2010c06d143a00844f482f713fa3a6c3148a0d0d2f181434b42f78c0e1a5c8c7885723390086007800d002200bc0fd806d143a370c4ba8857142a260c4b0877506560dfc06b8213069e23745cf8c2b10de273c4728cc513c6277401082f7215a290c3ff823f07b618a431888491766229c5c381cf1e1632e24c1c0d706fe0cac015802f073e1ca414982390eea35f43148a0d105e1fe42f58601140a27f4081847b1c990bde008800f001a260c46e406d83f600b4017806d13e20f941b041578f462fc204fc2550e3d01b60fd8011001e003417b8961013e2844036815713651ec63d88b8888ff156c2c5415787020cac4f189dd006200440078021001a00bc3ee89b9137e26dc64b8e61173e1be40ab8a150df61c8c37e89fd0ec2372c3ff880107b627d43d58e75170e2ecc318917a82af0e043ee89b7173e26fc5eb89b9192e0cac4f18031004200bc1218371082e1bf43b087ff10020f6c1ec87a52206207c3868531215d01b619583810022003c0068961013e28441f5806d00d600c4007800d005e1bf437d87610f0a412c50c91e922062854391882113fa10342c483c3078a283415d882d1ba202640b7409f875a027c0ab8955126e23fc450821307020cac3ee89b9137e26dc4e08ccb19a239846528b9f12da0d3c1a5818107c6018416482d104ea46c480186c90df227b4506847f1e8211ec26a81cd0c761a9223fc90b10b2012c06b847e93db1a4c3e9855b09aa162a0abc00d001e004410983810656277401087dd137233441a7834b02ae46c436586c9175603448bd41578302278c01082d107c624143bb89aa813f084c1c0832b075a278c01087dd137226dc4e18ccb192e33445cf90ad069e0d2c1ed86db1b2a226437c809f0196055c52346f988320dcc0d688228db71dfc80185838a6a1ffa04fc09f07021f744dc8c9706561ffc36d8011001e00348bd409f93d20e04109832b0fba26e4668834b07b60f341a78c97215a27044b689b7173e332c4f189dd005a00ac008800f004200343fe91b12372400c36386cb0d92271429a89a317562ecc05a83731d1210348648b8707860f145068553056a07842fc809f0372052a17bc011001e003417b85830df227b2523c32b13ba00847558a030d922eac07d80cb01751be6008800f001a45e417b8583148e2df450886f90c4a1f64008800f001a254453185a50c1d298e0fd806d006200b4015800f001a00bc1ce81e10bda052408d8a63037e02640b483cb0c460aec3aa86fc96fb0e043ef89b7173e26fc69e89b919a2325c62c86f913fa097419589e313ba00b40158021215a) (q (ReplayFast.packedGroup 6 0x2a4c035872514d60e143f289b918b2134407c80ab015a040c533814b0192308c53d92170c4a48542db8a7e97fb0e145fe4db3882e1eb44124bfd811e0234048833514ee0e4c8828fec85ff105c3d68319047e0bfa035ca8f0fb626dc49f9217184629ec2688d291046207c17e81ab144602840358a87970e288c4f0810506d6430231ecc2314f638e454984d101f22ff43ef89b918b21734048863d151e24fc90b8a8714fe207c3cf87150b42131a543c0f9015a02ac23d8db28c7b308c53d8e391526134407c8bfd0fbe26dc69489b9192e288c050808f13c239ec54f863d242e208c40f840d03561e7c17e8a870ec206f43ff83cd030a3fac53f863100d617445c3849f17661c641ec83d514de29cc53b871d18a209527f5c5a10b9a024473e4a87a42e17340488ddd152e2a1c37a848b1cfb131c38a4a8780d23fac37a463d9cf62a7c6118a7b09a203e45fe87df1372325c62c8a230142278431287ff10060b4431e8823103e06ac17e87ab242a1dec5c38a7f23b22eca31ece7b153e134407c8bfd0fbe26dc4dc8c970c4a1ffc3b08a871a5219b42e78a8b0c7a29fc73e921988da1bd273dc08f011a024473d8785152e377433692171d4a19045454e7b89a203e45fe87df1372316473d50e7929e29fa73dc6f508da03e405680ab129e29fc6d9c5b90192052c6d94bfd815a02ac73d44d197fa29fc26887db011e023404889b9136e316464b8d290ba6366c90b8ea51516189449f86410b6a2a7c6f4c46d1a721ffa5fecc2314f648546f444d1811e023404884d117fa29fa268ce391526439c3928a6b184629ec51180a1011e02344f080910fb626e44df89b718b2325c7308d290ba617546828d9b0cee485c7528a8b0c4a190472c8a9f08ee134440187ff05a247645d98f8b170d48563128a870c7a2a2c3368e06a1cf24fc6f4d2170fb6213c4db4c23984624fc90b87db136e34a42e98e391526308c90a87db136e34a44dc8cd118b2332c3958a6b015a02ac07c90e706f60e3c6f450e781f22a4c3958a6b127e485c54780b1015a02ac0818a670296486423690e70a054866064808f011a02442dc8a7f01da3fb41099210a42b308c49f92170b9a02c40558509093e48546aa5217816202b4334866d0d762a2a90ac0ad015602341bd838714ce396e0a88153017a046a611ce39152602c405680ab0e46308c284850b14fe127c2368e7d129622ac62c89c10b721f7c064837b070e396a73ec0b1015a02ac2e885d50cd219b407c8a8b0d7618942da8c59137239f271ccd110fb626dc5ff866d1516023404780911d4a02b433480b10d7618f453f8641153e189433a8677144602844f087db1cb226e42368c59192e38e42db87ff1006060429b82d117662e1c3db870d05f22082909c24f0521484637387d5069d447e284911f0a15483e392879ca41b0ffc5c9520b87e20f0a904c7630e8d481e6cc8afea3eb006c07951f1856e1d728e8c35f06b606548e851ed86b647961f683ef00ed477e1af835b0dee1bec0ca854d23a30b9403b51c78cda207c2e885610961470615a83c306261d6285dc2ef217546fe3948c56a3771ffc401877b07ae36528dcc399073601428cec3e902c6066a8cbc60b00a214128c9c313084a026c3e0518f8a9e066403b518b830e05ba8c2cb93080620526d6c77f1b593e3688191210f961d9c2bf8f8ca2fb00a401386eaa2f727a419a8840a2eb1f745f08bc29a6310445c783710f3e34c28b6ca67002a005c0098972a2d3161c3138d2ca2cf142c8b68506a287030407a513589ee357288cc35f01823ab2868c4570ba12ff62cf8ea4801b00345fe50b3801a44d2848c00d22d133860068ce092b700344ad5089801a45d245bc00d116d3dfe0068f7ea10b00348594d0b801a342a804c00d2011420e00690909efb00347be4d3b801a34ea80ec00d20393dce0068f729abf00346af4f4f801a3d3a04ac00d01292f960068be481270034049403f801a00fa04bc00d012d01060068040808700340214a3f801a28fa75ec00d1d793b5e0068ed69d5b0034756479b801a1e6a6a9c00d1aa5271e00689c698eb003463a4bbb801a2eea5dfc00d177d01de0068076976f00345db4b93801a2e4a5dcc00d177141ce0cc818d078d41868c285b69faf2e6c6904e1d8a7e149216ec2dd064d364e0c5816c8d17003404980950d16255c2128d931c3a3c2c7eb8fef13453f5e3ac8f218f3e2e3a785c2d5057139460068e509c3b0fec70e835a9b2738741fd835b001a38741fd8095126a36d4171835d1e4225bc115895b064a063c224468b9c3a3c2c41689b107f621dc1ae800d012624d46c98819032e3f5c2068ce70d153f5e0068cad078605bc16a8bba9b2736d46c987a3134538760068f0b07f602541c984311c3a255c7eb83c3103236d479d4fd7801a32b404989351fae06340b783c317760b541b04e1d801a01040218e1c9faf065c8c580f29e170fec40a800d07f63c2c49a8fd7116e204c4ad854f20971e5c824c2e306b53c2e1fd8395135e3c2c40950398d8e20e27ebcd5112a13f2e0c981e49e6b06340b74c7d87020cac63e4ebb8ab23aea790c6d90f26268c3d188210822255c4da83eb1b253c2e006880f0a9e36d44d18761126a00cc4988f0b12b601dc4b782e30d8e1e8c1ad837b0fba440c4dc8ccb10d23ba45f887471bba) (ReplayFast.packedGroup 6 0x253c53f80ad07f602bc716844906f61f7c4db8b9f1372332c1c880b114ce1b6451180a100ce278410382311b9e08043ea83c31a5e29cc5c7841119461eac1b9911b170d38b6058894f14ee0fec36c891b00ca230c218835d1c0703040794dbb840e373a058c94f14fe29dc1fd86d9123602bc0568393089210341ad835d040e03246dd81231516201454d87db1372316466580b101563e7c3758bf914f611b45498ce7150617c425f85029b7b0e4c8b84cc1900a2a6c0358dbc98031b6448d8dba900b201487349258656249246ec5a1092d20160918a8b144602846008a93100a2a7c3ba86290ffe273c4e98e9d12da2f2c53d8e03150619b467386e90b6e1a7c827909f05fa3a44660480598022a4c53b882b193e29ac048808f011a301c7f68805015e02b446e845307d620fc53948dd8426048c545837b0742299c19586971bfa29ec46e8e03173e38b45414c0194ee023c04680910f4a215c54f8c071fda3db41bd839f074229ac53382430656084c6004f6d82462a2c048808f011a29dc42b8a9f180e3fb441587a50d8a033c05780ad08a60fac53987f1107e1ccc53d8f6d1fd530066fe8c0124a13c4e33686290ba23c4c3ff52518d8a1c22927c23704094936103835aa49707fc11852498246422a923c7791b2949162d685ab1269490e05780ab052e07fc14a5241852e0a540ff8234a4731eb43e84e9381920d340768a6e9b2f17e470d4c23812201a42cf85a30b4214945f989348247023c04680911d4a048c7494bad803205b2091c123175a181454d87db137231640918bad0c0a2a6c2f68a831b2e2a7c53b860314f61f6c4db8cb31372325c61192390c6649043ed89b7196626fc6528e611372325c6658a23014227847609225170e2ecc6e5877d228a29bc4008a73079a0b2416687d320be2a3c628835d14d603242dc84d5070a09d2920ca230142023c04689e101220e4c7f68ec1244a48fe6e58bb4a473048c5d685ed150648e433a86770246181454d8c231b2e2a7c51180a113c21f6c4dc8c970ffe200c16891d91b2a48945c452399b2e2a7c0918bad0bda2a0c3028a9b1846288c05089e10fb6474c4dc89b7192e34a43ff8803103e208c2e982d123b21eb40d58bb4975b29dc5d6882f24722a6a611cd97153e18c491f87ff139e3a746e08a770246365c54f923b14f6180c6118bad105e2a6a91fcd970ef62a7a91ec633100548ee31884770b6948e60358dc0a46f02b40558065246b054c0a880bd01ed389e7138150a14711ec72c4e778e421fc26e9cc83123d048e5338dc11b2e2a7c73b8a9b0fb626dc6948101196626e464b8c590b62048c5d685cd0c1e133c34980b1015a374c33486bf0c4a48d43ff880315261dec16891d90f4a428a91ac625127e1ffc2da87231a7139de6e08123175a299c05880af015a033c30086bf14f619a453b8e77072a1144919c40d104539de05780ad011e02340488fed02063734195837f12a6003c47983cd1cee2f323e3c42304060f2a091c7c702461f6a918c58b0fa548963d688e0824726dc69489bf1cc226e464b87d91b2e2a7c09186310c66370453385cd0b621a4c51180a113c201ac659860f099e48943d68101170e2e245d989370efa11fc400922b85921f4a080c1010cee174a912c9bf1cc226e464b8d97153e1a4c40f86772146486e3be880105921f2a851c9bf1cc2288c05089e100c62ecc49d8b8708fe42ec3e84e8d8ac6428a659cd29196539ae11283608247048c3ed87c79d1a2a6a091cdc114ce17346cb8a9f0b6202844f089b9137e26dc62c8c97194a34f45eb8d290b6e16d46c788030ffe0354236853714de0b443b0877500c62a3c48a86fd0dea081c1158a6b1cd6133c09184a915261c8454d860f00d5048e02385d509ba048c3e34e6b951e29ec240872308b6115c73552158eea35ba69cc46d1a71403607983609ce316947524ddb8ab2158c3e44d97a44a365c05880ad175a1afc334922b1bb62a6c738837b070e299c2f686030bf22a0c53d8a7f0fb602b405589b9136e316469485d301f205240648f9f201a2a3a738c0b1015a365c35f808f011a024490a8e712435485691580b1015a365c35f8669201939c66ed8a9b151e30a405880ad1b2e1afc3348a879a52174c51180a1103e208c3d687ab03562a1a6edcbad0bee29fc2f58a830c0a299c3008a7b24561d8405880ad1b2e1afc33480af0156023404886911ba20f347388a8f08f648546ed86e30dd61b149188207152629ac3948296a4630f34047808d01221f548828fed245f0e244a2521586f6376c37187d5128a4852738ca7b1506023c04887850f822a5c3d18e7115263e3c916c5ab098d48ae6cb8810a453023c04680911d49486e90d8a82a44f072434f5225905a29da5f0c7db17c21b9a6d0c46d1b41488e0b583c8a4431dfc3ff521f84b60a3290ec7db15352e163ed86291709486e33d8ea49aeb1dd46ba52178c523a663b28e98a42b29bc882cc0714ed43163148e3aa1833acc314899d192e38ea7f5c58908f61f2486286e29cf70ccc8524e399d5623ac5e64cb18e3a09525fec0c5023518f631490e689a30cbc882406b9c722a4c31e806b0e4a29ac26880f9184629ec51180ad015602844f08103020e04141c28a670fca05440a589b9136e03246688d2917fa39ec6088cb11b662e2a73dc63d1c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d27fbc7611fbe2a5c7888123174a2a2a7efc031151e1d843c28fde81e300640784ca7808e329c6fe4cf98f523fda402cdf7152629ac05680ab011e02340488fed06fa0cac121880506ea299c07c85f319f2052a7efc63d153d36c61e68c7c9b4f048c54591d512d2288c05089e11d161a8c40f8bb313f241fa403c5f10a1518f6933863d100e29ea31ec63d150629dc8038395129e29fc0918a8b0c5200c4547912714ce1ffc3368cc1939e3f7c4e9480782462a2c4a78a7f0c7a2a0c3148589100e25a4696480782462a2c2c490071b4e29ac31e8a8314ee0e544a78a7f0c52288c05089e11d3a25342db923b01920d741e6880713a2274c730896d10a61f246fd86a506360bc4746866f02f62ed231ec94f14fe048c5458cc11536401c53b83950c5218f44e78e9d00622a3c49f85b7044a36c2922cbb31d75401e803894f14fe048c54586290ffe274c4b689cf1d3a49141bd8091011e02347f6894f14fe048c545862906fe299c91b86070be629ec54185b50cda3aa4789526b81f2366a922c091011e02347f683811535401e803894f14fe048c54592298c523602803d24515360244047808d1fda253c53f8123151618a46c78a67245216b480352698c523862933ca9b1983253c6608a7ea4cb0f4c521526381ae0dfc1a6500794ee0e84032c06501ee02b4055808d200d49861bf8dfca00f48dc8038148a4870a54921825a9b4f00c4547872f015e02ac6d3525f8ce233f292ec0ed24b70e5c1af521380622a3c39280af0156087c9094da78456369a92cc3d31001495e1c08feca4ab08ac1c8835aa4a70b34164826ca48b1f744dc8c970c7948760ff8254931b0cac900898c900b090c19581231516162402388bd1bee248c139827106ea404426e83190412115c2538804a38b18a474d5171a0be09a426f50078be6046a7b6c2010461336666c85029e9702d406e4f05856e1d62766c3cd23953a4e07683609b5f31642da4d79803203da6bad2451d4933a61cb85fd01da237a31ec63d0ffd335e3ba8ce89983048c5c28a8a8c7b048c31e8a8a91b7236c18e4c118eea1ffa600c01903fe3ab249fc5a90b4e24d248dc32b06e922d63148d74900b288c05089e101fe03ec5c545e7849622d4468831c8b371b2c0f686e481631b1c6d740318122023c04680b11fda166c53588051536179c533838d12362a7c01887d50eea46c2018c9e10142201454d8091011e02340588fed02462a2c2f38a67071a3db44dc8c9712362a7c8568f011996166c53586db10ca280c1098cd114460d3c75580cb0061246e36c891b127e201454d8091011e02340588fed02462a2c2cd800714e629ac10985e714ce0e347b689b71a5226e46688ccb14ee288c4f083eb18220d3c6fe80c9019629fc60088192362401c2e586c91ece167448c8a830c22133c8e34c1194ee201454d8091011e02340588fed0246166c0038a7307d629ac2f38a67071a1f5460091b092370244047808d01623fb4091859b000e29cc5358f6d1372332c53b86d91c1a1d8442b8a9f12361d361f588188b37166c7b689b90122023c04680b11fda0cb451d81231516201454d8f6d136e166c3a685e714ce26e46688091011e02340588fed071a368c5d8832d04ba2e7c47b8a23014210445c783731ea639d45c38e47113630cc0d28d788e9b048c54586711da5166e0918a8b14e647544028a9b0122023c04680b11fda048c54585e714ce3db44dc8c970b362a7c8568f01136e2e7c05089e118221dfc5d9874c98471edc41082f924a11d361c68a2301421d32608c12315163c041c68a23014227843ff862d17661d361958c2b2389166e12e8091011e02340588fed100a2a6c2f38a67071a3db44db8b9f137e39844dc8cd102462a2c53b86d900ce01a448d83eb065630ac2cd80d714fe300440c8a870f2e30443e5874d042a0b241a54c118f3e308a2cdcf6d136e2e7c048808f011a02c47f6832b100a2a6c2f38a67071a30ac0918a8b138225b466289bf1cc226e46688a23014227841a7834d042a3004543874d0f961f4c73a8f4b1c8e05f40c2885d0b351d3651180a10e9a3b32543c5810f56440a2f3ca770122023c04680b11fda179c543832b14fe04747b689c112da26dc5cf89b919a2201454d81231516288c05089e1070234bc608839d14d6084c1a780d901a23aac7b38887114604240e68e8919ae2e1a608c80515360244047808d01623fb41c08a7706563db44db8b9f1372334405780ad01563044103821314d60a3411c837106ea103407c84491e0a0522543c123151619b47b68a87136d179e048808f011a02c47f6880515360e042f38f6d136e2e7c4dc8cd10122023c04680b11fda201454d8a77015e02b4055832b1822081c1098a6b051a08e41b88375081a03e42248149079a3a4a608c32b015e02b40558c7d069e0f3406484491c6205222f3c123151633042f38a830cda201454d8f6d136e34a42fe8a7b182216c408e89c112da2e7c4dc8cd10122023c04680b11fda29dc51180a113c20e745358213065631f41a78181219a037443f8881175608ec1b88417083215f2058c0b121cd446e1668bb48163201454d8123151602c454f909f8c5248527b6c805243938b66b68802816329dc36c891b07f6206453b83fb129e38b405880651c060d82716ca770ec2201454d81231516) (ReplayFast.packedGroup 6 0x5c4b840af806200540098017136902b645f80ab8062004c00b8015147d02460188cde811f005480e408d8c523642035cd9b168d01a60928065912e251a018c091011e02343068fed00ca00c41bf8a66806301941bd8031151e01a453d806b224e2a6a032c091011e02343068fed00622a3c0348a7b00d62a6c4bd8a7f0e5a29dc0918a8b00ca0e84533832b01ae02ac54f863d0c521d8437b86f5040e11b462f8dfc815701ac54d8a770156033c4158a7300cf0fac40a4065815600c4547806914f601ac54d872d14ee01945008a9e80cb0244047808d0c1a3fb41958031151e01a453d897b14fe1cb4033863d14de1d844a386f718f6081c1178dfd0032019453340ab80622a3c0348a7b00d62a6c4bd8a7f14ee0e7c057872d01560a5c1038091011e02343068fed02462a2c541832b193e20ac8938a9f14ce18a4630406ba1ce0244047808d0c1a3fb41c08a7700622a3c0348a7b00d629ac3988a33153e0244047808d0c1a3fb405780ab152618943ef89b918b233440568207052e1bec1ce846d1b3e299a056c091011e02343068fed065600c4547806914f616c4056834f069637f406483cd14ce43f41ce9237152e13fc3d1813710412a4e0188a8f00d229ec3988091011e02343068fed015e02ac3ef89b9136e31645cf8a93040e0a5c37d839d08da3a1c5334a9399a20244047808d0c1a3fb4195806914f602bc0568a93069e0d2c53380c9079a0e7427f8e31089128ce0918a8b00622a3c0348a7b0e620244047808d0c1a3fb405780ad015618f431487610fb626e44db8c5919a22e7c519832b16fe299c1ce8297052a081c11c834f01923bec27f4b7f8122023c046860d1fda00c454780d71bfa16f4103846d0dfd2a0e0188a8f00d229ec39880af0156023c9214a338122023c046860d24ad01ae0358a3315062a7a549cc590122023c046860d1b1e3fb2541c123151618f43b08a8314fe18a40188a8f0dea11b472b8091011e02343068f871fd92a0e0348a7b006233d45474a3384ba28cc539ca730c1a4922519ca7702462a2c1f58031151e01ac048808f011a18347f6838b00d229ec3ee89b918b228cc5498a970f8220ec43a8a82952700c4547806914f63f7c87e86f5226218946d04a3380d609743068031151e023c0488a930f86288c54b8fdf2265288e3d289358d9a32a2035c091011e09740348a7b00622a3c39187c31b8200c4547806914f6048c545860d107601ac54b84f71fbe28ca306c93515361834511860d06f601a453d8031151e02bc055822b0e620a5a511c38514d524d60188a8f00d224d453d460d80622a3c0348a7b0c1a24d63968a77180e2a7c31e87611aea1bda306c60d00622a3c0348a7b0e462a4c3d28a228c1b2a6c53b806914f600c454781231b7e2a0c0358da70922121c53f8da50c1a24d41c987df044a34345bf4da782462a2c6df8a830cda00c454786f51fbe402a6d2ca9b150629dc0918a8b015a02ac03587df0c1a26dc1c980e11a5249ac0a44c8388223d4a537c63d0ec201a453d8031151e1bd4537849114fd2dfe0188a8f0df60bec1af4a6f80622a3c0918a8b0c7a18a48a049e18032089475649d7819216f22bec4650b3a1252050c66d0952374c26b406994ee15f42678031151e019c03480a113c212544eb8fdf0dda1e6454b882b1f8a379454149d78142033c4eb8a9714de320c54f4a6f8eca18f24ebc57d13c201a426784950122023c53787c300622a3c04889d694df15f403484cf13c212540188a8f01421c8437b8a6f16fd320e415881096ff00c45478721126a16748824a6f8afa01a426789e10b4612524f0c4650af9275e2cf89d681432a6c0918a8b014229bc2c487db1382330c4b68b7f13c22a7c31e877b0efa369c3368dc093c300c454783fb21fa27825bfc123151618946968dc081432a6c19e80a1153e3fdc091857d099e023c033806913c2288c3cf87a50eb22dfc54984951b4a20641f58a730572484c8454a2382463a524f0c12315162a5c6df883b150524fe2c49102900b032c1a740a182462a2c54d863d144602844f087db137226fc6618c971cc23c042c4877b0efa47546d38d950ce62e2485d92388afb320c5418ee7152600c4547857d0dea201454d8123151616243b086fb0fb626fc73087c90f3e1c5c0ff893e9dcf00c4547857d0dea201454d8123151616247ef8a970ec21e844a7cf110f9120160918a8b00622a3c2be86f51fbe2a5c3b086fb19062a0c2ce894f1dce2e9449f899f044a2012773ca8300622a3c10f893e929f320c541857d129e3b9c909893e9dcf00c454786f51fbe1bec04780911f6a07fc3e08716929f019c0348031151e15f44a786f49907133c2be85cd19062a4c0188a8f20fe1bd47ef80911dce00c4547808f01221f047c75105812200740ff84c70e3537960918de4a0ff048c5458031151e15f437a858919062a4c2678a9b0ec2173404887db137e39843e4879f0e2a3b9e23484c6990715f40188a8f02462a2c37a87611fbe2a5c2c487a11dce34824a7cfdf220a1e622bec94f153636fc5418031151e1cbc5358721152612a40918a8b0b12288c05089e10cda1e9464189651336247c87b86a30fa21f2426e84d706320c6c29b8047176615f40d08824929f048c6df8a83099e1f64035894f0c11401e23585249aeb023c0468091044a)) (q (ReplayFast.packedGroup 6 0x4c6e19591e8a6331bc400e84950a7e151431185790782132c98bc71104094c563ff8b07262718a458653118b3e126c24c854509ca15e2987c515003a4c362cf849b0e5a4a1c419530b87ea01da984c67f036a1aea279c4f30a8a1252835c2c921c53fce83589a9082e3fca983c2d117694c1642b896e9fbf47947ef5303861e108a980c1b90186046a97fc6c721694bf6039807508114bee0a989ad00a931266249250a07b08ac1c88362938f20b481e89c6a5f3072434f81ad0251317e3668c5ea5ef1dd46e752f580ee4aac95652f3843a3aea624cc490fc14bc638a871f0e4a0952977c72525db087c5fa4d399cc234f43e48d3909ad4bae1138362a5d31c9438b52e79a361412972c9b9137e325c7308f011b9640ca971c3d324b226ec1da52e1902a0ffc4ad52df87a63cc296ec32105194b6e547871aa5b31c9438d52d78b2a1b0a96ac57703860c4c00a52d38f761ee467052d191622192967c01300854b3600b8013002a007a965c19701e54b2614a829305b60c9a963c073031e4b162ca86baa5873ab407992c180e208c2663c38f008e1f946638126a57f0b6c19252bd8ace131a95dc22506bd4ae602a8609029d4ade11691d10df94ad625d85e08d6b01540a781490d6a1822959c30306494abe2a7882b255e113c0c9807725630b641e152af8a9e0b7c03b818d07891ece1cf844b089a0c8c0c980768f631ecc3d84cb5996a1f6a956c0e906b94aae1fc83f700ed4aa63af89df0c794a9e2d585ad12e121c61f98870974f0e1c55343b785ae0af219dc3bb076e0ce419d83d707aa2e9a952c72714014a8e10f86faa54320ac7bf529f843a0d6a7c8c7171f221c6a94ec82f0fe54a6e11286fca533014428152978566005294ac22108020d82949c6cd10714a3638f87170e46131a79cd28d0802100c79c528d86c24a342e1895b10314a462ce859f16754a3e1e481bb02dd4a360778360a5170fa41f38076a5131c8c056528790324a161fa83f300ed4a0e40a881107ea256a79cc07712b63ce2940cbf30eb22ee417285430f3949fe47b8ec6a4fb0aac1e1520d86f60d7c7ac4031806248328c7c031231d46e601891b8a3a300c48e851ed806247b28cbc031232d477e01891de8c6f00c431b400d80620032859c03121654246018909092b700c44ad50898062422245bc031116d3dfe0188f7e9ce700c4739508580624212685c0311a1540260189008a10700c4841505b8062416a7bec0311ef934ee0188d3a9ee700c47b94d5f8062357a7a7c0311e9d00560188014802700c400940178062005a75ec0311d793b5e0188ed68f3700c43cd4d538062354a4e3c031138d31d60188c74977700c45dd405180620142029c03100a52fa60188be880ef00c403b4bb780622eda5c9c03117252ee60188bb8a4f70b448fd4f3587920f0c0dd8f34a4f308545fc82d1069549de018808f0026005c00a80430e3149d601886490c8a01da939c5a10b4649c61af821d007d49be1708234a4db062c0b7526b8062424440982e306c1435e018801721ad499e0188ebd0f31495e018822b21aa1bec2a691d0a4932ffc5cf8db90faa0dd2921c24316ad48e635e86c10a8e165291bc5a90225479601891e4a4270b941718362a41303a41c9835c85fb1f6c4e0896d1372325c33686290dd23c0434f8d7f209e208c4fc82fd14cd46c601887270a0a14043038050a30b00c45c98758a1b700c41fa83f3077a01dc5dd851d0c453356018801721b5069e3b281a71c7504660e1811898ab104458b8dc3160509b61be82430d8a084c373897713022ffc5cf885518f64944385837106ea3154136834b069e15840d582c903022e2466a517f862209528bdc0310c9e194c03b51778f4a20928b5c6e5169545060188013002e36d2899c75d0eae0c3415c511580620054009801712ad441618582b8a1eb00c4325864d212222da873c031230a204285ec03110563df22ebc4a91a4239bc2eb507f8ada119c292506f803a147c15d503f8e521c5a607c72b181d407610f8f369b4f06e46d3500b8eca2ba27fbc7230e2d3f7e0b183c89f870abc3ac4fbd95ca215c5764e4f88220ccc7274fb188220ccc1bc4f0b8216024a77dc5950d713b9e748869e9d77093c1494e9585c20f0a743c10322dd3a1623d8c138952304a72ec33315ad395e8bf87fe9c632bec55f8cd715f9379657d8213157d370603886669b7f1dd457d4da7818605b26d2c47b1cb9368656e8ae71d0a2b6a670c031002633826bac6c50dc534c67b08b489a1b043407b815289db139c276855099bf159429e859698bf42947094c07874211325efc4a908f6162488a8d8293bb0cac08180d706fe2f3447588f118b2331445585b70c4a27725e2cbc517992dfe0188015002e004c4d94a9f899a2a6e28385090a8a126a54bc04f052d2a4e0278294951f0c44047c031011d2a2e7b087fe95070ccc698400384ba000a34bc3890d2d001e19e800684d70cac13547bf8ede45da3dec031031201da330c7bd013a1efa32ec65d00e6198253fcf8121e929ee3ea917a94ef009c5ef4a73807645aa41fc33d107d29be01c8fbc94d70e2c8d8426b86fe09aa533c0a5217928ce5098fc292f71b1c90448bf81523aea3a1c03b1f610b1616287428c7b0c24837460d84023c2a09bc0c3207d048e28385670a15033e01880150026) (ReplayFast.packedGroup 6 0x10c436053ef840a02529f6caf3107e2b729f5c54b2226189423692170fb639644df8b3516662b145eb8d9898f331e42da53e99cb22c1a90bcb0116da2b4c90b8b68977b0ab45de8014a7cf0f4c56c53e59eba2c529c4d30f0ffe4e244e753e38b3e4ce41e053db90563f4a9e7cb311cb22d8a4bfc97f179e31b44df87db0b6a2cda99cc5ab1aad432e19988388e9b2ce472c8b708783167c99c874d27b64df49e790cb081a16ac2d683c127b2025c9e0872327c3314c06753dfa3ca0d829edc59f27b54f763ba8b0ea7b74f3c3a6840d1a364e141e053d78e4e1f0a1e0c62307821d729e7c59f26721d349e7937d219611b42d593d109ee13d4247872d27b216b49eb935b13694f662d68092a7af27144d98097135e396431490b10d761ae421b89b4a7a34f049e88494a79f432c3a6859f279d4f565b18b7110ae2da29e9c38715654f3e68d9377279e4e6468d801709364f4603a9132a79f0c4c3ab53a5934628344b8474da1961d349ab93a5081a16b42d593991346010c4108a0d0f3e4bc406753cd96fe42c49a089c4a5bf2c045b68b7125be2baa3a0ca0d15fa0cb41e9874124b14f2e5b78b6b1b322b52799c8030c523cca9e4d3c9065620fc57f8afd23d22afa9e4cad715d22af490b8ae6a5c70cb497153c79eb64efa9dacb3716da4ed45b8520795fa481c55f53c58f8202aa9e1c7a315fd47fe21891fea78314fc2318494a77f2c0441f8aeaa77b2d5c5ac8d9915954eee9558360a7732c0c41f8aeca76f2bd441f8adea76b2c9c5ad90c116d14ece61e89e6a7631d9457f53af937e2f5c9d553ad95ea373455253ab96262c245828d2116214ea62d585ad274f26cc4e289b1268226ba9d2c09b1ad64dda613cc2713e54e8e5898a0d16211d362cf874ca74335ac23180969bcb379456b539f96422d845d28b54a7372bfc57a883b15f14e56272931f88c2131a774cb6f0f5e2daa2ebcb2116c22d7c59f85d715651d3668d9377272a3ba4408874d1056108a3a6d39b1a363ba49ca90cb0e9a4c7c408866926ee20dc33e939e813f1ca404f4ee9a1964e54774539f802e004c6ee89a29dd3346c9bb846d2732005c0098b7f0932268c4b7876b1dd225dc5e78bff137e1f6c86b87270e6633546cc80cea73b2dcc58a539ba72a346c9bb8424a73316ac2d68096a72f49a457c5395a1964d5a9b8c0bf26e1233e46787d6a42f0ccc8f44847826e1f6c4dc8ccb108d04de90b8b708187030c09b937102a54d5e2d585ad0129211e64b884714b64d5a423cb65108e2dba9c9ca5b1001127627a854509394e460398075080d4e3e272846109314e266ef86e3161d432e2cf90ca8baf040c2eb5383870245d2987ca5b27122d92865d30f003a432c9c186f1271a00540b481c30c4635ac28e82b7092a1d6439187c2a71b0c3c9c5c2b104094e0e865930f003a346c24c84e526724e0a9c4c76316dd4e1e5d387dca70b19a44115383a3e2103498f862302d20054189841b1e564de69ba930916de28345b5537596be28345b0530990ae2c42865d30f26f213d427284f721961bc439193751ad64df400a930903864df400a81bf081a17849c0c82310421e9498c4aa197462a829bfcb0115e6478c552537d86260c2c3ac50cba61e4de427284f7003a11b424d8d1b26ee01cc9ba8075003200540b683130c461d5c2d28f2b0d1e432c3998237235a107a865c207081a432a9bdc33321694de600e8499092a1bc429f9375a6ea4dde0e181bb0c454dd600a8091061608129b9cafb10ae2bf29b8c18902d94dbe5738adf0e0a2b8a9b6d36d16c934561968d14a6db2f0c5b7536b94b6496455f900315f54da65738adf15d2348456d5367865a4a4a9b2c14f02a2063c07b53638d9a1c229b0cbd90b714d7e59a86cd16654d765b88b6f15aa288c5b55243a4862b2a9adcc7510314c3e9879359813a026c21253578dc61ffc997d32f16614d5604e809b08454d4e5b68a0d16d1432e750882126a62f848658b6ca6a72d843d78b5ea6a31f6c5b442fd96d629545ab8b6916662b9c17e8b40a61f167c987534f87324a7a9a6cb6514c22a745b58ad515da09b6195826ca6672d1c3368b5ca6434ccc59f531996ae19b45a0530fa61e4c84396933926314d2e2548b42a6932d1c5ae870516d54c86987801d0936346c24c854509ca1c9c99c933e9d433a845b086cd16bd4c465b08b5f1b322b32987c59f26724c44206846d2642169498c84f709ca13d4391933f0a424c3c9a1d343268f2d1c5b7934590762d729a1d3231042339c52f521796da2cdc90b8b5aa68318a472c533fa3e219842bc53198b4a1bc400e8495263214fc8f886230cc20f043878204a61f1ae435d8437261d4cf65a2866d16b54cee19182e6a623167c98893398cd248ca99bc81910220fac41b533196aa215c5ab531188da346c00e8499093601d427b85a523e21514990862326220f041de879f0cc21cac3878205040e08dc99886b90d7610dc4195331a6622dc499acb6f01622d92998c40d26464cd49988f2ca66b296c41186eb266719b45aa533192fe31b4994532f8c522d52996c35b06c20e5c07953298b7216d4064862906ba0dec994532b9bba2dba994cb5516b245d45ad532798c62b12992cb17160e4c4c74c8b12a6472cf4595921716854c8698f8515250d4c7e31183bd10314c7619584a918bd))) (q (q (ReplayFast.packedGroup 6 0x51f441881d113f90aa61548a4f863e0b9a4fec5ad28c64fbc04e852113fa2ef43ab875d2882188c192946c83a3026c04c87c3149e113c0e880772056518aa3ed44f09ea13dca3d897f09221bc42d6946327de148433e946b0c45518e2d689711fc6255aa27c97f092211b4a279462a7df4a5c9f7544f9066507433f867d0c3a369ea1f80ae93fb14844fe48fb95f2101e3368af4811b25fc1e0846d079a101c04687230e4a262447d8da709264aac84593c727724efc4f98a3514e22bc455f8af915ae26e44df89c11eb2162463e8c971a7a25b40de820f10063c048088d2f244a14e48644da7879a11b49e0849522ae1d5c3ae80750a524bf43cf829923ce16946d386230cd2207a6d3c83102aa06c4228837b07262e84a2187db289e26e44df89b7004a325c47b8e61173e3f9c40194190dd2517247dc9890b3e0f3423693c1092a455c3ae80730a8a19fc0ec947b0532188c2d286bf0c1e05546d3843d0d6a0324a278b01166e0ccc1dc85b918da23eaa27c7db1a8a26e457988f7289d023604694678b3e32baa0cd41915f132be9e0849527a21d5c3ae943f00e60064a20809b0f850236203897f09ee13d4046947b0de216b46c98caf28cd101e9c884070b3e1252203c83312fe11b4248946309ea13dca0e86c30322101c16b861d0eb902361e684910e62123c95593ed21164efc9dc8abf15f22b5c1c5808ca8cf4fbc94b82d728cd4fbe3ac8a8f27de1f0aa3dc67f13d951e63ed9461937231645839461162d51de6908af4a6972d9c5928fad2696135a7a4cf4916850b2e3e882cb0f914d869b08b2ea8eb0ee41da82f5054151ce56e82f715c551c69f38aeea8df30944f74eb39d662bf2a36c187089d51ae0b68073030e125427b84f50d754f3686b801527992e761998b9ca8d33cdc9ab5467812a0ae2a32c0d71a893e067c08a88a8c72c5c58a87db13723164583946185ee2c32a2ecb3d0c522caa8abd3c127a250fc00a497f92fe501c2cf85ad1022206424d8499093a346c1e6807309ee13e4a2e809b013251248ab8757106e1f0c1fd843d08861cac07b81531cba422c9bf8ad6a8bf4b4410b544b9a8a060c72c515792fe501c2d6859f093a346c24d8073093213dca2e94490b4a204440c883707f6455c3958ea11cba512c5cc933ca8bb167c24d807500e6346c2d6897f280e51743ab875d288244caa2ec97f0b3e346ca0385ad093601cc0b6862328b719a4a2640ab81563cac51f5459820a29caa2bcb1528aa26dc9c354559a52514e76993aca8a302f401f544f86660ee2a26c8230822377457f544b904610449cd51579022206441b83fb285925fe236897f0b3e16b46ab849b0932127468d807300ea14a427b87570eba44cca209157289319fc99454478c522d5aa22c39106bd455e3cf84cf0b4a455ca21cb01267a3b4a8abc7db137226fc6658c971cc2207ca1e8821283e3f9c3ba921522fa1f2437588010d2a11fc0c282cd22ad51060b692970aee188aa1fc757061a1d72a1ecb8f15f550ee3d293059da62bf2732c01316fe033c00a93049a97352c0098b7f019e0054732896ea8732ce45768d9f157550de3ba925892ff11b42cf85ad1aae126c24c849d1a364e3c03984f712fe1cac7508847265250d633488e6a653188c35d81b102d925fe2d6859f0e6e4ca4334897f0cfe19f49e2935726d734d4795497fa61e25fa994d30f0c4605b40d886bb12ff04dc4bf87db1372332c62c8c9726da2004997936b079a3b5459a932915d150ce113835aa86320cc35f81b103c550be2b88d6aa85b422c9cd542ba1162bbaa14c3d30771509e94b8758a84b0ab43ae542396121ba45865421a6e20d8272ec32b1cb9507e2088b0297432c0c5b88b4715760ccc20887db1e862e845e6541d89ee13d435c541b96062dac7e08b6ea8330ccc2088ec7171e3e4c37c90f119720f5c73a8037176950461098aeca80f191c6ab53ff96c62cc49978e58878316ac1e053e38f4a1e8c5b353a3872a0d722e2c67d0af10f061e0854b0b8a4e8c3789410a7470f042a5859f093517162d585c4a26b2cdc5b68e9916e125fe4bf913516622f0c59a513592fe4f3c72c8bc316d9410e1c08ae48b8b167c2e24aa1a0862cfa2e2c3c10b8a44d42a5846d1aae357437884f909ca13d439187312832190c03b8aa1246b4df415787590eba14843e14aa18c82190c312840d27c64d4c9ae8f591eb64e8c4dc8c59192e501c40193ff104619a49f88aa103c248d2550c5bd0686035c5508ab4a7c719048f291ed0c260d849f8883327c60eaaa0ccd5708da16942d686190c2e184ca0c937d23e21d5c04b87c2a83318942068661268615e45dd83f321060f2441b830b05561074a0a90d6a82f0abc30b875ca75347c49d454159cb227129f5cb151eb626e464b8e3b16254f8e09d86c0a26b16ac9f593e326fa0f042cf86171aba1d5c39193590f8517162e29134a827162405054118b3e444aa07c385174550364158d52a817190c03b5409a8124ec43ff53eb8b564faa9ffd3ff1669502671494079c762ba2a02d3bf28074fd441f8e5915b9481690292ab01e60e4c1ad54019cb22ce29ffca0d16654ff60cb819906c14fae2cf93eaa7f72bd40818aa4a7f32dbc5948b471a422daa9fbd2ab20794fae9f186f107823574391873127d54fd672c8af2a7e74aac1ad53f1885e) (ReplayFast.packedGroup 6 0x288c4b844978a7e346c8f286f107860f149ef816b0f7a0abc15593a0811b11b40468caf26521feca038811103220a441593731d6a125c399872715b2422c51a8a7115f62afc1368afca6e7167c9948caf280e023440c8403212214fc2008811105620a424c85a526e651349c8d389161904560db8114a71319b45844d61813a35829bdc095012e024c732537990ae2bea994c59f26514dd641f8ae4a6e750fc3ab91330eba16b49eb809b28814ca6994808d195e126439387331c63524ca478e30a653023465784990e4e1ccc27c84f70936355c994846d00ea346c9bc839527120d6c11882010b4a1d749a393731d424c3c9bd841126e94e261e69389261e506c9f18801139e261ca3c5389872a50fc3ae85a50b5a1834a468eac916b1b1445a537980ea01cc9c89485046208043ae8ea128364de49c4948788224d0a994c08d195e1264393873309ee12741e0932909ee46b2994cd571a36126c03a807327220ca4a428231040207fc00c875d28924ca4330867d062a3992657c59f290e023439687211aba32bc40888290b4a511c57c8afd0e0a2bd2a23d3e3171d4d2e4918987277a4d2c7098baf130e511c12184a9158d521e2cf9486a9273ffc5815491882e42baa47c83f29133f8c5735487811a1cb439086f10782444c6ae8caf00ea01cc3968d5d0de25224a43872d27821cbc02a86f1072a52141af85a50b5a03cca4687e7027a11441928301060608149ab548d872a32fc2218e5b036e0542a45c605235952260399391290a521e390872f279152162d691569c6338c456b5447964a36645615403a5722cca9fad45d168d4ae6a238b6aa2af0d841ad839b01e525fe3d48b88811b02348ab897f0e464ae28abd15727d32da43d293bb971e2c028abc08d12fe455c95cc59f1ab9455e2a586250de211b4248873128064fd49f493bb01921f6c4dc8c590b7a3f8c5994e5f96d62d1c5ae8e5f165141d6a388802992b1f6c72c89b9192a2ce2046c97f011a204440c915720ea1c9495c883707f6422ca3b8af90f46207c336946b8b4a2bd295cc97f22ae0234408881928d61fec416859f08da12542948b1525722bfca41c7a324194ae634985a516262c2453a8a39160e377472c91d30cee328c5c4944b12aa18e283ac97f011a204440c946b2572519c5ad846d16d22c9c2c480a120e9519e4168b14a573455c4bf808d103251ac93fc5a524fd455ea33898912fe1c940468811103251ac1e69483106e4d6c1fd83fd07fe10f429f84932266455c84580191cba06dc56b80f70b4a4ae49bf5483902220b42cf93c10eae52063cf920ca8cf25fc046881928d6519aa3ed053103d51ae398848f212231d4a31caef1f8320fc56c4ba19f822e823a0c4110e81508e0818f9297433f8c57f416d8c4616b40b647af96de2d6417b8b3482cf2c4c3d78b10811b059c0468ba112fd3ace9f189bf1cc2506c410841115fe2bc47598af8a80b1f6c61b9010974316945d053718f46485e3b287caa41b2e3c577500b906619ec31186b90bda50c25d0c59f242e508c90b84950a524f0480586f108da518ca3594050fb626e44df89b71382325c47b8d3d173e3314504944d0cd2188c0aa937106c20d7c90683cd174151aea2d92172782188c2d6946aa017485c378900b28471c9493f93c6a017167c24a8545162a508c419947f28fa4ee48058aeea8ff19a4783547d8d721afc307813d028e0d7a90bc7230e62485c391873128f74f8c3ed89bf17ae51e65c79206a0d71d947988e3b0f461f2c3e481850a6241aaa3bcaff107e2ba2805cf5d27ce20fc80581bca8db307c4d25405a7da4ee4a02908b0c522be2a0cd08b15f14f0e98c9304a6872c0c57c862915e5059e046897f0782167c0b3527fa7c62ef63ed89bf17ae2e3c57f8af128ee2bf20dbc1c12785059e04d8d6b01321bc423681b70e4a1cc424a80750a8a0af45de816727c616949a1934926461044141c6e915f1059e33f81d928f6188c0aa81670372024c2d282050c1e0a0413f82830292112406483cd24fe4f1e580841126a549fe3ed8d45137249fc57953c38372188a0dbc09b1ad61bc423693c7092a15145de93c31062026403a83250b4a04dc3ed89b9137e26dc4e08c9711ee34f45cf8cc5141250643118669036e208c769844f283e2be41e68f32a83320c404c8075064a14a40aa81b1089e11441e692fd06f62e861c98ba127663ccca0c53c3833a19fca3d89fd0c4605540dc85a50c1e4f0ca31cb011fde2db2a30c3cd1e614f0e3ed89b9137e26dc66888f71cc234f46948a0928c239749f693b91eb24edca37944b22c6518c84a883f2785518e7ac8b8f15fe2bc455f87651f1951861c986b506b603241e68d451d8e2bcaa11cb130f46508a9e3c46d09ee13d439193c728f64fbaa27d43b103d4fbe9ae85a5026e1f6c99189bf27c62f5c9e8c6e927794f1e27a809b1ad611b45dec83313fa0746a3c8136811b25fc1e0808d03a21c8c39289890b3e11b49e0849527a2455c3ab875d284a14a42a2879f23ce0a645de93c71062113c0db81b10c454f1e2d2819d28f60764307844907264fb49e393b9277e512c6a289bf136e270c9db80251cc234f46949163141232cc5c78abf05fe40ae8908bb4977b20cc4fe8b1516ea51843ee49fd8cfe188c0d886be83a3519c046897f0de20f04398848f289e)) (q (ReplayFast.packedGroup 6 0x52642cf93c127520232034c5ad0b3e050423684970e4a1c8c02a849500e603dc1d38069135e27144ba803f012a025c0498d4524fa4f32034c141092e0e9c2cf8723092a1514294807500e64f0439286f10b5a169404683c108da47c40e894991b4e402c2a9867d0d761ad40e381e107860a6498b8ad3166e2d145758ab906fa367c06b810300d14c5e7a187db137226fc4e08c59192e21a47308d3d198a50e45048f17a7663c5c59a8ae91b3e2ada78bc7a31bab3cc471d8765030a1f2c3a4874b059232563698dd483a316942cf81370fb626e44df8c591a7a1ebc50481d1106232541e683c305620c94225837b1f1a1e8c40f86771e2d3e369918b469e2f1f6c4db8d29137e39844dc8c9722c619b45ae8a0b163e2cbc5658e3b0eca18cc7c64c958fb626e464b8c9527ea3cc49a246b58d6a188c2bc83bf262d1ad63878577040a0efc31141d18b3e07421d3c59f028216b4391849500e603dc39285a5011a11b4408881907d63c5c4d789c512ea00fc6a283a701ae1ad44b94f17811a20642cf8723092a15149e086f10b5a47c499b949920161c4633e8623077e0814388870f0b89125e37885ad0b3e05042368497092a01cc07b8f17276a26bc01e89c512ea00fc1c087e1137231646cf8973029607844da53b58b3e4f040469499092a15149d4c5a509961cec6a5867d267d4e9e43487489e2f3c5c2d6859f08da4e9c2d2859f1e2e125c9e0808d08da47c49da87db137226fc62c8d3d0f5e397c99193a916663f5c58c53a98fb626e462c8e5905ee4ae47eb8b1e9e2f167c24b84950a8a169426593c10de216b40468f1729321cec9d086610b8a4dce6a589af261b2664a4e92a69e2f4cdc04644978b3e023424792870b5a050404683c108da1cc42478f17092e4c344d793a913893c5e2d6846d274e169423682fd1e2e47c49f74f1788da14343108f17078a0f2c7a7829905ae04dc9f180770fb60fa44dc8b1310d21b343a7530d8e6213e42d6814108da125c4d789c512ea00fc6a2927d81ae25cc0a581e1074e4d9224bc48f011a0f0424b867d0cfe510224bc4f5011a0f0435d86b9261a110c0ef84969e2f50bc3108c55856e0f2a511d1e51e2e4f7a0a0c59f028122d61f28dbc892f49f403b4147843a093c9c54141811a0f040a0854b1aae35748f287230e5a0f140b58a2282830f0404684971a0616b445a84f709e6126424a86f100e640342d281410e4218243079499106626d40a386bf0cfa51020a3c13d028e4aea0a0c08d0782125c45a84f7093216942d6849500e61bc480686d91a0611b40a086090e5e455ca4283cd18a9050645a84f709321bc42d681410fda181475641418782023424b88b509ee126424a80730de201d42798140864f0d840a1835a8283169430784cb0b5a403439d839724b605041939373135e26644b8949d803e3f5c4d15373a93219842e28d4b802a09349c54327a3e250fc0208327051922d604683c1092e16b4681846d26e6126c24c849d271e01cc03a8d4b0e661c9ca4e88b523e252941e683e51d424c3c58786e3179e27449c98b16a94b0f0c1009156a94718a459a48b5938a25c44b789b3116a26c2a4ec5ad1a0652649bd91f11d4219842e28e6505620f0c1e683e506524f8c588831504721c2458b89852057325c9c94d4ba6e6126c03a8073271e126404683c1092e16b4681846d1a961cac8158831293a47c4a5094a307ca0f0c15883250896113c1c981e4a9472c3c423c137108e1f6c36389b918b21ebaa50c09b013205a43e083cb293f080c38f549d935e27144b789b3213e26c2815d3730932352c24d807500e6023468183c1092e16b4a4c902b293a0f941e1949f012a0aeaa4fc3e5078616b4100900ca93b20cca0e867d288226d2815c08d0782125ca4c85a509321cac24d85290b5a340c236898923e2287496687570eba26bc4e289610066241c49889b30f3e0a643ed944b137e26dc4e18e6119660bfc760902aa92f2d643748b42a7ff4ffc5b24d4ba92e4dcc0468d030782125c2d6846d1a9647c475088469a9726bc04a80970126352aa4dcc231769525e04683c1092e52649b98d03271e12742d6873726f647c410e86610b8a525aa4cc1690cfe188aa4bd38b049a39929d4c0c91a894dce04683c1092e16b4681846d0db21bc49b987210e5e1cb48898dc300e601d42a29157079a4ea49d08c558b4a4d2499193e318aa1ba4921549596662d9ca46d2b91d3152162d691f10eba27144cc8971136626c400f83bf0c52188c3348df4a75316b468193a10b4a132c33085c5079a370c9d4867f0c3e0f2c62a82392716501e9ab82baa753370c1e685ad0c460efca038c55a7c62c4c4108c551e623f444e78987175d4dce378808d0782125c2d68d0308da4dcc391849500e615148068da7275211b439184950b5a1bc4039900d03a14e5659786e91655402e2d286f1272a51e26d3c6f1106616b480586b913fa19f49ca8da728f14e2e9c58014a8f302aca3493c4a8830054158941b8c3e0f2aa03c239040a26d2806c3e520b240329b9c08d1a061bc41e084970b5a11b4511873b092a31440398545265a0f349b993a10b4a4ed49a487db1372316464b8f310f5d4e868f8809726514dce41986b90cd219f447393298eae50fc3e14a238de21cc424791e527be0f0c1e287bd055e0aac4d789611346) (ReplayFast.packedGroup 6 0x184e597858916310506378859f00d2152c0a085ab22250f068f29156854f273c4c393aa82831bc42cf861300d2152c31283c102822eec326864107e6420c41b82a72752139427a93890cc21d34243846d0b5a48ba0a0c0690a960f040a0807702c606641e241418c2601a41e093cd09ca13d49c4866102821d3630b857882830f0403493cd090e4e240a0873100e2167c378854b0c4a11b42d6874d27d60a9c917d3ef02d248bc04953efa1ae0054a0a53cd8b3e4ed6034854b275316ac24a538f84862b121d4c44f089607841d453899292186c88553838cda2d0a9b7c2d70eb94d2e94583c6a68f2bc457c8df515f94d164158d3aa6473044587531d889e1fa42245317861a0c2438f527d8d6a1f72309c61300d148be15583ca80d316ac0344f339e663cc45ac4c95a61e32528fbc5770f8146ce33e867f002d32565b78b2916722d9464a8b5ca26b528c5ac4f1787ca0e5478b4f8d9f1a3b54574500b962240165878857162d3e3676a900315a13c5e1e1830108953c565928ad115d22cd45088ab6854f4a2c15380769d0f42ec16492449b27364ca104d278ec6325636387a31fd530c656e82131589293e081891a938737745b649458cd24142153c2a7149d1ad61c28ac089f30efc3ae416782ce207a24ec169079509b62b985770e3d02869c5825300290236155820480d302341d6814108da167c2d68069074e028424c8d1b0e6612748f8897512de00cc49892a712c2335c136449d8142167c24d814100d2126439984f909ee01cc68d83a70b5a169404683ad08da12743fd897d10221fa44148945036e4d9435a494581ee079c0a986b596222c3c35a8ae9152a29641368ad08d6b4f8c5888ea10d6a490c9c4881e8d6b3c6c3849389130a31649b0449d88da16942cf80690142126435a93470b5a0e9c9bd930f0282126c03a8733046e4e3c68d849d011a0f044a28169286a188a4a2cea10b3e30c41e68801139e3a7444a832b28e51ad62d680a10b3e01a41d3849926f6198424d807502821ccc11b8073271e346c24e808d078252642e28c311cca102c158882f0796187ca0e40a18b3e01a41d385ad011a1cb49e093a100d2167c37891130a8a16941d3872d09964f04046814108da1ad44be8811105225144e18b2516ce2d0c5ac8fad0141270e9b789c302d2188c3348ddc93874f8c58886cd103e19a499f938b04722ebc5eb832b10f525162d285ad13324a9c00f941313611ad6034859f0de2444c2a2807500e616941d3872d09964f04397808d02820f0423686b50cc216942cf894526923e349f194951baa270c64a8169078a0f2c1e68d269bab1c145ac4c9598620f342cf85a526923254a4a4d2785322faa64ad34b139e3cc2618c3c50e3a187c99f938a928b16942cf94990b8a00549c582b104721c741e583cd0816187c41786bf03c2251456d8ae715d22b7c55184a90d9a3a1a4a2cc31166a2b4455b837d128930c61958c3110fa225463689cf1e6250e2618c32b26be1b34567922f15692fae3b28beb1e61270e9af86cd291a2daa35ac5ad0b4a25d44cc92a7003e4c744d143a78e421c9c24c4069811a0e9c2cf80691a3616b49d083a700d21cdc04686b50b3e4e3c68d849d0b5a05041e0846d13864cdc33094990b8a352c00a869b050a09f418a4945865625124e1c9af12ea25bc9c189a2908f504456a46b5874e167c034938f1a3612742d6808d078211b439b937b2742198435a94990b8a39946a582b1049a0a1418a471186563aaa1d3c59f00d2126c03a938f1a36127424c85ad011a05043958237074e20641e6933729321c444c491f1143a33544d7897512de084c63e4711a93216b40e8871128f10e9e034859f093601d40a084990e5608dc27b8529271e346c24e85ad011a0f0423683a723e226bc4ba896f136625843ed8775200a26e21d3c5ad03a25284a3c83a715a62d8c5758b6d0f2b0cac63443a78b3e1ad498783a716ca2b5457691b316dd1ad642393fe874f154c2cf867d0b8a1aec35c86b50f3e20cc1e181e105323d0c7ad9103137226fc4e080a918b2325c4348e61198a3c5a0e8c095012e024c9e240698b5a16942cf846d00d213dc24a852903a21c941d38795135e27140198907126226cc00f8a3f12c21e7c3ed944b137e26dc73091211b2a32cc9128c308f2b07441d38725011a167c03484f7278216943049499092a14a403a860f09e61bc42d68141078211b48f8900b013a154c33e83250d6a0f0c14c8d2703c211241bd89c31436297454c8ad3166e2dc45a2913515d62db431987a3192a27446e58ec10f2a208264ac7651cc223a48908749192a1d2a6d3c6d31e29360e4dc89bf192e21a47308dd49387154c2d2859f0fb626e44df89c3192e34f45048d8316de2cd45748a59142e2d0c568944b1d820bfc91f4d838b4a1f6c4df8d3d1412154c349859f0f46360c5308b39168e5004a2588211d82105c31c8909170d360e3ed89bf1a7a282473089b910d2325c24b8dd49a4f2c543ed8f5d137e34f45048b130fb626fc73089b910d2325c2a9859f092e1e8c6ea8b16892f349c4ff41d18b3e01a427b93c10b4a16b40a0846d03a226bc4ba8999120e24c4953801f070212a43f089b9137e26dc1958d3d17ae34a47ec84d71b06390c4d185590eae1e7c8fb41d1811a1bc403484f70b3e13cc9e085a50c12)))) (q (q (q (ReplayFast.packedGroup 6 0xfb61f682fd1d0639743ed84111042425c7fe89b9192e330c1e992590ec223e2741c2fd15e22bf456b87a507021f744df89b717ae34a4410946b1c9312a47248e4287db0bf41f68731288e3a0a7ebc38115b53dc61c08adc9d074f8c51a8a7116062bc457e8aff15ae3f5c3b283812206207c41085890afe106420b884487db0fb49dc48f991f20ecc41082991d05352e1e9832d07652e86368917284830904872484397a20d3a3a0c385157d1bb62cf8b3288bf1bb40a043ed9eb626e44df8cc3192e2f5c90383ed15d22b9c6cc8abc87db2e843a08b6685fb24d437783ed0f0e422417e816323ca4ff46a542fd926a0fb4844816302e21e243c387610db20bf4398845f1436297454c8b6916e22b4c3d28b151086189474a87ff103e2d6c4e886731cc24484819445f82c61d8422f884302c620cca3e86690c4624fc2d287510eaa064476b933f0c9310349c0445f8c4a19247ad89bf17ae26e464b8c591eb21ffc50f8a6116d62b545768b390f4a090c65491031ee21c3217ec1630ec20bf45b48b71164e1e9422f8b1510874a2c6a5445f8c4a3a543ff8b5b13a2162442142fd82c61d8417e928b08be352e49f866924660f1249fc6230eaa0f2222fc6251d2a1f6c4dc8c970ffe117c1c08aec85fb1d845b9893f1066058c6a587510eaa14842ca947d0cd2167c0b185a51dae0f24206819110421afc3d282fc9a97188c334947c927f189474a845f8fba26e464b87ff16d62ca45ae87a5127d0fb622f89350dde352c398900d07da2c52806d2050f3201cc2d6859f201948161f2807500e20b6495892230b3e48121f6c76107da1e6403985430a9e15242cf894527c6188ca1785a50fb626fc9e58bd727a24fd21f6c3ed05b250726a5c45f126a1bbc376873b18a24adc3cc85430a9e152458a8661128a16b431181690b56169426585791a964c3295bc07500e24adc1f682d927be0e5c911859f01e5360e9f1882088bf24d49d793530e621d8479992b10f3214a42cf935d0b4a117c5b48b6d15a64c6c575445fa7c63d647ad881f137226fc4db93cb192e21a45eb8b9f10024ea41e68185092e19d41e1829908be29b46c18ae888bf0f6422f8a9514b22d9c56888651e4e32a4195917288bf1d2c3a4845f0d9a143c5488faaa5630f9c9585353a86a4d4a9b9c66913854d4e39d8661126a1bbc9a987990a86153c2a485ad0c4605a42d585a5099615e49b95353a75e24d41f382d926a6167ca108b6b16de4fbc5765421926a4ebc3b0873b02220afc12e85a50fb626fc5eb936906564f8c4dc89bf1042325c6688e6117ae105c40087ff26d2061431883811fce1f2ca378c2ca75f24d4a108731162a2dcc3ee85a5275d50863b0873b27c650843cc80730a86153c2a4859f162a207c33486230b4a50bc7ae87dd103e26e464b9315266550be41986b90c0650c2a10c2d905ca507679983c2a79726e44df8c9717ae1ffc9e55415963218a458f53ef87024e26195929297d716ac2d689b4935f276c1e1493580d224d44d786fd0b562fac5dd90fd07ea01dc28e85ad27412fae1709235271243f24d7c0690dfa2faca108beb126a01a437e897113b64fbc99b8bbb05c2088c91189aea7df1904a33881097d724d403486fd12e2081c5f5821f04522eec40c83cd0b5649d62d6941497d724d403486fd12e24f8c330873b13b649d411181ff1776204499b8819105a0fd419480770b26154428a8e7917d549d637e897113b64f8c11782e1244616ac93a4beb87960c540b4801492e3340c1168bba926b24d45f5897128392fae8f882b717d614742908759044601dc3e1816326fa31524b8c93500d225c437e82250b5616b495393a10a3a18843d291e51b6339e41e24971926a01a437e85ab0b5a4e84290862112e20adc62a875926fa1f0a4b8c5ab0b5a4e84310820712ea25c43d28821081a36c41e24beba3e20adc10285210eb20c443e1493597d601a437e89350b5a4fba49ac22504564f8c2d585ad254e24d44b0527592c225c449ac93513452fae9f18e7917d601a493a86fd2843087ca0ec5ad135f16ac4d7527597d649d4a098207043e501c1e583c302d60f342d5941598fa25d293acbeb00d208a437e4beba86a3ccc0348beb02d21bf44ed83ca9e674f8c73c4beba826505411781eb13b64f8c1d683c307960f340c593eb00ee167c7998a9916d22b4c5b88b6d1e621d9436689cf1dba2fac4c3831b06320a7c9e688e71042231c3a14f33879a08bc0ff89db0e76198493a8015062a110421f933f26ba1f6c4dc8c971e654cfe74a9400a4eb01a42c68515267e49d46a1541593b64f8c1708d7ca6a74d4c1e1541380d21bf2a08c3e70e3a02329a9c40d26a5502e35c84430d754cfe9f1858d0a2a154499f8e95093e12ec17e87db137e2f5c7099496a8031afc27d86bca5eb0e4c97a50d78026435a839c5ab27b1199e83986669d2b18fca05423d9d2a08ba104cd99134507f6104832f047a07f26e0c0751b814ffe1e283c906160aea653c37d0656090c65353ef8dfa16ac11289aea7d70b8420553cd96d2384c5b653b5872a28aa9cfc9cf13a2377c7308f8d273d01a62cf80690b3e050439193b4a67339645994069a67201a20a0c0690a96167c0a085ab09354eae5978caf8cda2caa0a0c1410b5632ba9d4cac716822d0c1219362a45f2eec3a6c6192215) (ReplayFast.packedGroup 6 0x215c2cf94d8868b0d14373447f8d8a09fe1c08dee817b0bf462e8b5f0f4a207c62e82fd0e6e1cd49ea94d70b4a2cfc5b28b5f0f4a1a4c267827f15ca02f4559859f071a1f744dc8c971b9626fc7308c590cea2a345078b31256e48f46c790bb0c621f445d9893908fd02f65b287a5167e1f6c1ce8603009e07840a98151017a167c57289b9192e372c4df8e610cea19a407b92b70c8642ec35d857b0fa109fe62e82fd0e6e1cd49ea94d70b4a2cfc5af87a504fe167c5af93d5167e2acc3ed89b7137e2f5c33b8b310f4a20842068a8d141e50f40818f27244a0f941e28cb514e6055419b80cd10d509fe1c8859f03c2180c0278b3102a605443ed80c901f226fc6a28cb51cc211b424f88210a06537c206859304fe4aac2244c5da9ae0bf49ea87350e6e538462e85a5248a1f6c5738b6b0eea284c5488693137226dc64b8d290ffe20048569259103e239c41183cd030a2bf43cf87ad0f5610347a79339156a49d42d890e30a524f4299cc39d03c2180c027815302a216aca28524585fa4f543ed82fd0e6e535ca70873527aa2dac3ba8c5d0b4a2d044dc89b7192e34a43ff8801103e208c0c287ad0f56491455a859f24eb2d045098a5515224ce42e981ab01fa28cc5c38f67296d49161c881e10c06013c7134c5d96d61a4c267825d0b4a1f6c5a086770cea1dd45098a55152226e44df8c971cc21ffc4008185248a1eb45c488d112aa49d42d8863500c2317293acb410cea2a4452a867714261dd44df8e611372325c3ff8801248a1eb45c4893718b22ccc99c92752457162c9155245830a1f2c3e48821059242ec2989244a9c3344417e93d529c21f6a96ec24d25b9538642b8a9d143e1b144dc89bf17ae33c4675855f0b4a533c33b84ab29c1537e30194dea9c327a45ea54df8722078402781530a0603a42bd85930fa201dc18b94c0a9bb1a6c1464da9870236a2a6dc2b7040953665af8b6b16664ae490a54d796220bf480254d5831e06441ae54d38c7e164c35c54d190ae2ce2a67c857168d36ee6dd835aa99b06046bd54cb86561b148528d98a9930c2c1e2529991e60dda354c6a903c24a62a63c98f12ed42c600b90b0a98b4a2c20d844ea987006407954c18722089c14654bf94fa11ec504548d90b65232a5ec3451a8952ee58d866d163d52e605480a50d4952de3c08dcf059a2002a5ac0a901462a0425484dca9670cb45cc54b1868a16e2a57c7bf170642b289fc781227d52b6113932ca9571ffc92c9342a953077403b54a7843a4cb2a52c47b160d528e15682a90722487aa50c5a52665527619689a8855b086c15682e6a92b16b4079548d8092137aa42c39d03c2114aa3dc1631d2a24fc0c886bea8f314748f854739fbe14743ae4fdf9fbe01daa37d1f11e321474945546b8f6a12b438354678b4a4cf2a20c41b083a435aa1dd28b27a150c67698af899ab004c66a530ba7a221c4985542fa1222062a10c2b50785452e319914aa83b47949e8c3c50786058c9dd5339966611f43189338a79f200c0be86a4a79714e437153c7814e028c1218272a7770abc03b53af8c7e15422c1cc9719961dfc2c18d74a6a700ec01c870aa67f1edc470530d8a3a154295bcc9718b22cc45288a8d141e49d431893cf256314dc3ff527f91322eac0ad80baa47b0f6c91e52218c5a4882705c46d1c1605027b6c2d51ed949d633b8b871766481631991d9100545ce23e877f0dc5420e2ae92029f573eac901506b8a9a05026f7cdef0fb92e8e25b8042926b45cc90242fd85fa117c49a906b0f0a1bf45d19083043e08a48998bbb0a3a4d6c58a508396022c5431b927f21152e8e22f82fd20d61e1437e82070b562e8c115821f04522eec87e83cd24e92e8e22f82fd20d61e1437e85ab126a420c5d1927f87f648161168bbb21f92e8e31b82070f0a276c7ac8e5d0eb21d743cf851d0a424d6c3e186251776191c17482bf04461f6c9f68095137226fc4db908b016631646688bd7173e27cc51a8a7115fa2b5c55f8af91e4e31f41a78243174606041ba81ab23aa222a841c7852106518c8b9c2e10f0a0894848851d226543c61168bbb103141ae49a906b278d420e40c90830c8220da872d3e3241941ae49a947b0e6249fa819c09b0cfe3a8a49ac2fd126a256c1fa81630f0a360c20683c49fff4e440b34d3f9a7e264a1f6c6330c62365217ec3ed16d21e9417e93ba9c130e4411590850df92f465408a4510890fb61f682fd08be3824267873117a23ffc3ed500d8dde1e1c8e84fffa8f63ffc5c7943b0ac620743cf89b7173e26e447b8c97066643c4806876121121ffc0b8859f0f4a1eb45678b33070a18c437c8a32a01b1bf43ac822526ae1832759c6cf0e0d2f4657e8abf0e821e9465487dd0faa26fc4db8bd7173e2f42741cddb0abe267c4c38e129c130fb417e845f0e7608ac70486fd0ec2167c741822b0dfa42141c89053171d3a0e51a8a7116062bc457e8af30f4a1f6c4dc89bf136e325c7308bd71a52371c3e48821103e48942bf84191c922112704d4470fb62bfc581876515fa2bc453889f327c626e44df8eb3192e39845eb86931c763cc43b3906b0f96384c4738d83244a18cc16490ae87db0bf41f684cf0e6239747ac8f5b137e26dc5eb8b9f291e2f4651a8a7115fa2afc3d28ca90486489437c881f0d9e0dd438685cf0abe382247cc76117a1)) (q (ReplayFast.packedGroup 6 0x334462c8ab716b22cd41c6802101ae2df49f18fe711ce360c8ea86950ce60be4165908c83ef20dc7d481f694ff4f8c2cf897510320f340fb882d1a7507de53f93e3137226fc6658c5919a239845eb8c391fce4d4c6788ceb154e0e340fb8e63160e367c23a88e71a12360a53fc7dd071a2a9a4bacae90ec6373c3ed8207137226fc4348bd70b5616b45f88ceb12ea0a645f342f39ef20bf475081411b6a02f439b86250c8e192c5dd8641181a4f8c17991c700422aac59a8af3071a4d9a179d3e3250a29fc835811100431f6c4dc89bf199631644348e6117ae30e47f3935319e233ac6bf8ab70ec62f0c5f88f1b141a42a42cd847505e60082835caa71afe2c1a53fcae90fb602c440989b9040e20dc434832314fd3de603481411b6a02f417e87351ef22b9c833906b26b62c42922c38d065a2ec46518da323aa478c6fe82cd20ad419e55a86250c8e35fc5994f7980d20bf439a8f7920ce41ae28e906b2619419e17e8735017a36d40a080691ef24d6c8339245203d419e2cf8819079a4a145538ad920ce0cac9bf5067865a51aa80fc83710213de636281411b6a02f417e87370c4a191c3258bbb0c820afc2d287db137226fc6658e6117ae30e49a9933918ea1e946788fe7272a3de440f8cd118b2157c8e394d9167a2ab457a867301ae0e34651901f20cd53666c7866d15613de61578ba91ef14ce632087db1372191c31288371de22a9c3d29339238d51ae8f18b06a6732c1c62c8d8ea4eb337c2cb856b0ead471e5c78ad69ef30c8c15681111e5a25cc6bf89749e5b0abc9114ef18c964a144094e2797762024191844a9c170c24101825a8283382c0a085a505fa1cdc39a80bd20c24cf466ccd1116d1050617e87370e6a02f4705906119b20504606c5a52632239a53fc2e706a70a645f84141a0c22d5c52a8a91073a0474267814109f617f427b85f10fb62ccc98c8b41137226dc4e08c591a5225b42e98a7f01f20d4c5c981db09fe03246a2847523aa4e0440f91c7035630321a9d30d26b505068308b57073a013c2d2931916821f6c4db89c11a5225b41a981411726076c71343538ba603e42e88151093e071c1a94a7f942618943238bbb16660afc53f4cd999b21e9436282fd0e6e1cd405e8e0b20c20e7402785a50fb626e44df89b7199639845eb8d2918723f9c6758cf104723bc43b18b591686366ca3584ab17b5336617e87370e6a02f47059061073a013c6da8cd909f617f427b85f10fb626fc7308bd719d608e477887611e5a31d4325930c9e5b1e943ed89b7137e2f5c67582391372332c61c89c112da34a43628f2d10313bc63d28ef129b13cb61ce811d0c4a2eec15f878d06460ab4146869b175249d47968c5914fe3de293ac01f2446456e5c78af494ff19b46cd85b70d3e05ec53f4f7993622b8c9118f7915f1336617e8735017a382c8ad82fd0e6e1cd40278cd90ec249d266cccd9103202f266cc2fd0e6e1cd405e8e0b20c20e740278db50c962eec3c683230fb626e44df8ccb17ae33ac66c823919be165c146856b0d361d6a8adcc750062192c28e80690aa241ae2c69328a0c30e740278641105a0784301940122b619fc72d4e0b962a2c4499c82fd0e6e1cd4835804f20c21d845868b130fb6382c2f894dea0c34ce441b82fd0e6e1cd46da906b009e02f4589876320c2204299ccb1120d64ce4a70c7631625537e41d8b08a0c3189432394df147229d44fb8b0716261f6c05890611371537e5718ae90fb6382c2f894a390762b7a830cdaf18b24182835d06b1629515e3258810a0d702f4a51906b17724502835d457106e41ac40880bca8af515c17e8735294641ac05e8069248a4a148a054a3a0d602f4a518837102953663628dcea94741ac05e881928af1d84588933985fa1cd43018737009e49d63ed8e0b8f4a26e44df8ccb1cc22f5c3e4857b19b31b143d28e0b19b13bce36287a517f225dc6658bff133a1c1c77987c8a49b2e4c40c506b817a2eec83583f32283414c906506b817a190441b864d116d36d605e82fd0e6e36d46ddc39107f60d6c10e85ab0b5a1a2a6dacb15017a0bf439b8db507f60e448358ea1228236ea835c0bd1b6a0fec8ee82fd0e6e0e4439a84cf20d6450440c87610b4a49343ed89b71a5226e46658dcf17f21b245488a5516ae4c645a08ab523aa207c8e38101181b1eb4606514187220feca198bbaa0d70e441fd804f20d620645c980e903b6066c0a984ff0be24c02835c6e707f62eec40482270646528a6dac0bd0b4a36d441b86e71ffd101e2038b0c9b6b167c05e864105fa1cdc6da93e320d60fc4906506ba7c63a8440c87611d8a373c103920d265a00640b590f89b6b0bf42d287370e6a02f483587db1372332c320927500e650bc3b091411b6a081c5fc8b109b6b515c33485ab00e650bc201835b06c20a0407281891b6a188c3aa8204a2831904039942f080601c40b1930b1fbe24fc18582b70cfa19fc8a0506b872e4adc93a8ea12672424483590910b26013c30186410a0652dc2a8880b29a6535e2d58f1ca96f145428c84cca67319046ddc8190ec236ea93ac641172601a493a8818a56f180c1cb80e903ba237a93ac64121ce424440592458b264c3287ac40d24151b9e87a90e6817b0bf405e86e71bdf2d7c3d285a52642207a373c2fd27aa02f42d286e7269131769998d108dcf) (ReplayFast.packedGroup 6 0xa0e2d2859f05060084335872f0e5a01547188e6f268e518a737d3f9107e2bc43d28e6ea7f3523c56b5347905e18140f083a12472026c72d4ef38d9a320272fd46d09b938c684593b715f24d0c33693468cd7167c0108e310e66169433586931cbe3bca94cc47b216939ee50f8a9d1cf62d92852c30f04b53bce50f8a9d16ca2ce473dcb29168e1e949bf4da19b422b924bac975157537d62a7879c8cd737d45b2866b167138c61418e309bab2d944238ef28507167c1414c5d88be42244974bd18952090c94c42838b4a53640108c5d0e5a0a0c5a38b2927f24d24254898b11562c5c489948b15750a0ea6c802118ba1cbc396828317a22c943668e7a97a34f8c5e88e6f29162bba6cec5650a7a16525e8d3e30d2642946ce8bd1168536762548d9d15a22c4c121948b08223752852c76515a22d0c5898411048612a4a458dd5a5322ada141d3e31baa1b343b294df050642946ce90c116552f4640f882119463a0c20a8bd09b3b1b346908985192e21a47988d9d0e9137566ea8b42a9b3169462e94d900421cb422f892f21121e94a728b8f15e153963d2872d25f61cbc7f18e6f95ea2afc55284a90486244c737870ca9c70e544f052fb8736181407481dd25f5536662e80210f4a117c49794d90505537ea5d881ea9b340341ca8b0908224de66738b0c925f1bf41168225226614849ab87c3125d31762d28c5d1cbe2ce49bc8b46a8af46b458b537996ca2a7450f869300421e949bf8b290e664de29bfc47b1ca6304c4c287790eee4dfa9bcc0210e722f7c58b4e5f90ae33e63d2943c97bf18048d6466b96ba2d1c3628a9d14c2287c594847b095216245ef8e5f18b619ac3378921123e332c5ff8bfb0dc6394c1678cf898bb4de462e48db8026236a9bcd45726f137d642b8b2116aa4cbc9908df5167d51ae5b08b5510762cfaa2bc857284b4c8476952999226040c1c1929912a54f9e3028cbea79b078430281511cb606fc22653cb83fe0102852cacb167a12a4852428385062bd29bfcc5926fe16d29c7c41115e54dfe9bf85b89cf72b0c5928af11cf636625f6cb1317da2c3a9c4c78f28ad4dfe0c1802ea6cf0df457550a5866642946dc535384520b9a99ccbbb0c2e1e34a125245866645628e3c617178e28da8acc6291cad44b63c882230df943662b88526a11b02c4587506b8a6a4f2a833d0890ea2190c0af862286d30da43ed5061843e4f6277ec6cd1df93ea653891fa9ef3148451b4def9cb636d60da81bf02a136be00980150eea25ba6d1c391043a0d8a684cb5f2806304261cc39106b92f1e28e8bc6981b0c8c2244be79b7e1ffa53fc0730a9e05b24bacb391b1e2bb249fcaf3271e3d4a497c7590c1a1bf246dc015002e25ba1b6c70b06da26a23b6d13516dd1bb61ce845086d326e464b8aef05fb4f9c40042f398fa2b5a175c10d007d07de37085b882831ea43e2912d170d02f61b48eaa80bf0f3c1638e9e80430bf439b8735017a00845b18def16be017c5b08141156607dc572838d271107de58783fb23b905068308b0e80bf18dc587402180422da402f8b6d0dda167c010805f138602f40fb882d0282008455c8db515d62cdc06b864100be2db43b18b690f4a1b1452e82fd0e6a19a47419401038e16945a28d8508fa1db44c9899f12f62fc43e587c91042480c17582f28edb2da43628ddf1122261c44a8bf9279a0cfc2e781248ddb519c78d4559912a264a286cb930c9a2ee440a405f8042017c5b487a50b4a4cf440f41f780422c5202fc0bd004218dc58a4021828236d417e81f70ec2008452a8ae7156a0e343ee89b9137e332c4348e6100be3a849f18b670dc6440c3e5897b1bba2084297855b2176480c179c8fd117d017e6da802115ce050455a838d0fba26dc5cf89b919a2316417e8737017a07dc179876100be2d5c54386ed16ae2e4c1c68a1314aa2a4406b8b7d248a2bf45dc8163127e19a41958db31856478c6fe82cd2119017e31b8b1080430bf439b8735099e36d40a081f70ec215649f1892f0a1a167c3ed93e30d8a09744df876d00be398402e87c9004218ac34a8f1b1669143617e87351b6a1cdc26781f70ab24f8c497876104ba1a4c3ed805f937e14347308bd700ba017c3e587c919e233ac17685570b16236c49d492f8d8a25d22acc2fd0e6e1cd426780bd1b6a07dc3b0825d172605c42ac87db0edb1e9436289b9137e14346658e6117ae30e45fc87cb0f924d4c675821505da445c339881e8a1b1e944dc89bf199639845eb8c3917f235d47f387c919e20854297850c8ab31b1484b8a6d13de156457187db1b9e26e44df8ccb1cc22f5c3e5900f19d60b1c2cd945e8ab318dc56c450d8aae4562179c7610c4a191c5dd8641057e1e34750802120ce2b9a010d3e305e641ac0108b2f1556290453e89ff166a04446c5838d15e626e44df9175150e314c86c8cd11cc2448c6d18bb285e74f8c5368ae315d22b743ed89b9137e332c4348daf1cc22f5c3b6897b0f9633c44738a0d23aa480c85d88fd0e8507de0a08db5017a0bf40348f791d424f8c17981f714aa284c5738ab516ce0e343b187dd22ea440c5c0881f137214bc2ac820d10d225ec755920308b20cc449741f7a7c629fc4ba859f03ee1f6c9f189b9137e21a47308be70ec625ec3e4850d0af615449ad4be7937e2f5c675935327c639844dc8ccb1872))) (q (q (ReplayFast.packedGroup 6 0x5a4839cc5520e554de30394e98e6653a2a9acbf3273154ce6e08df4aa63208c40f840d0f3e3d3aa97c523056e024aa96c6010e5a1fe2a95d4cf167d51660839458aa5318044f2552787a2510a6f4c62918b2325c6f482f6aa4b0e4492b55238e62495aa90c22b2872545614b82930606096a1e8c3d10cd2545498253a9939e261c9d45515aa2a0f42715c3991c55378662c8c971bc22f4aa8fc4a9160950b6a8d942caa3b190441487851021546e334944e9dc70e7c771551983c2181472d4927924e137aa8bc83b16cd54563348d109b0336046c7547b8026005ca3d54df8026005c00a8998a9830e8c777547b802a2712a24c5490b2d50b61e893e8a8530c8c1148a969a7750b469d5023891e01da7f4cf6517f22ecc7f4902297f31de410a8bf8a37745148dd46ab90521aaa5e2c32b178948263498006901f203c4be4d6587f2482205dc3310175357e2cf8d5e938f20b44e38d6518e94b1ea4c94489d9345f4764500980e251ea355c5f720111aa635586a89f5327cc7d44e27a31e389a061c1b90185399600b8e64a5030adc94052af832e4b1a407c80f255d49ae03a926aa493090c9244003867a000a122c6d1048936be00b8daea0cf19fc8334f1788363c5a511c07514454bbe00e92eea4cb0cb49324fa19abe3e82933c323298107f636881fca4070cb4a1450838a9e499a268c38b09a114ae2959082a0df0274837518b8a56480a739c82d1ce506c60d8918a9c3b118c70e518f85ca463a337c66f23f92a5e1ce8a96a8eb1e1437b42458f5209143844c5d816e51d21e8c3d118ba0a0ca8a85a529bd545685e88290c824fe46e888111d6a2e4c0c581910fde188c35f86010a421652a7fc7850dea53fc37b54df87a2537c62e54258f0a24d437b53c987460e6ca15539b8b562fd262ec5a507a23174414939b07a231744149312a32f2b8c55190e58206366a7cbcb0d1626544c5824c5d87a23174497c64127f2374440882e5285a3ad4497840498bb0f4462e8f97281a43927cbc3d105061fbc3f88811102a0b942d585a51d8a1e5c5f1854d0a9205b404d84cd1f2e3ad41cd8399232d3e5e1d0839f232d31761e882830c96193462e895b1a1531761e8864b05063e5c737909110261d847508b0718ba1fbc2f78b0f27c62e3c5828feb15f13e5e1e882831f2e4f245dd934505be0b8c3258c75073e389ca12828eaa271d8c7f554e7a9ce2d5a1e8c5a507a14beea1c822b052e0a4c190825a87a30a0c8a083d125f652464178c88a913150c37a527fa4fe2caaa1cc22523bd49fea868af287a345041418e5d25f61a4c7ca927f1606287c54e8b39168e2bb455d837f0206507c7c98bc511d60f3c1e88c591b1e50e429a802ea4ff49fc5a08fe315e949fe1418f95105e3974a88948913e629c457e8a3515ae2a943d2837f0206003c57886010ff20e7c55f8243123623ac4788c59192e22ac6c78dcb247a17546e688210c625242007c10306fe1e9468884a9001e320433b891307b20f6c36786d11296254c93f8c5924763652a44d48905063e54a888e5d07a610445e28fe315695446599938f18a52f1606b837f1789543e5818ff59fea2d72a86cd2b165d542e3669158aa1319b478d550796222c245538b0517a22b02a82c22b0732477a886d3c12219215642a89a6aa0708945fa55018dea53fe9e094fda87e18343ae531388224e0283ad31320e953ee1d19126a9f30e6c3fa4f95905e18147ca5309a6122c3aa7bc103048645baa7ac389142153ce1bf8aa6a6634cc45ae54f194262d0498c91590ba2413c00554ef865a0dfc93254d1a9a22cc2a76c2e100ed53ae05f818901e553a61d187f497a72f4c1ae54e796aa2b8c56594cb16b10a0e2cf828298b712a42c48c5aa9b32b943b18ae8a8031fcc0a4860a9827192c5dd9091080f0b8c409428380420a0c6098407105219046e8938910221e144ad892f8316064475186230aca1afa203c2830042304c2d2940d0e5e50aca06845f125e4f8c8288b8f080d24be3c2892e9827008414194d9182620a43208dd110220b94a168eb5080a1e5c0c581910c461afc29094010b2950b66e886411aa231d45f1854913fa05b2a12c45326b206d40484c138b4a0a0c010942d0e66304c5998b5f16ae2c8c77f8b109827304ca128afaa34334ac59f4c1398264682a16d4d905060084a1694dfa17a317277fd34510563df43b08ea127c63faa609d34510563df43b093e31dfe1b14a6f847b1fd6304c59e4eff9dfe2caaa72d08b15f95366141802127f2169497dd2fb2785518e5ab8d2b16814fe641486411ba2204484885430a9227f453f52fb9fc62bd43828af8a3432c243828b0c9f2f169462e4e6fa68a20ac1ca83fb118641245dd4e319686366c5ac4c5d95de2c345849053082219b441242838b3e0a0c5998c5d15ce0a0c57e80211c622d7c397883e9c630a0c5b58afd1522295450980210eea49644e78ddf1d3a20fc3998b2308f6417c37182151d3648ec2dc863301a2468262ec28315fa511c1418b6b16662bf40108333082238c4737872d0e5e3e5c2d28acf168231740b892fb23a62ad41c18bcd11d623c462c8c97115648ec8a28101194628ca737c283004238c47378b1100420a0c1cc92a729163bce00c8ead843a3ab2737c73917be2c42718c28315fa10442d293808cd72b0c5638ef315a1) (ReplayFast.packedGroup 6 0x2d9c31884771d3108fe265866b16822ccc5678ae716462ad45b3837d0656035c08180470eca474c52189e307b60f6411f8ec1146519ae9f18973065619ac595935f19022c624b9d36915b62a8c56f898b0952466a335c32b0cd60cac8f48b43142e296454a8b25001e2ada265caed0656132a4b0c5ab254e268c4cc801f12c225cc36684a929ed132e5b58b6f1dd21b34265442f854e07940f18bd1085e18fc799841d083639942068e691ef13cce3a68e94885f079434981e317a2534473d82a7105e16b42d5937b1e66103420e841b1cca14849d0862317e61d841de879f0ad61afc0f0842f29d6384c1ae8fc313ba2b6c5728e8515cd3f0ea958b409e6716b42d5937b03ca1a4ca688e7b287651bc78c85490ec20f341f2940b0c0a384c8958ddf10de368478fc32b24c5384e55a885715652f460f282a70d5a2efc2909479105e327402a93472876103420e841b259a537c0678cd517a245b25dfc5ab0b5a4e84ab186228d5b51e43218e9521120abc91a89490c364d2a2e2c22d07810a9e0f281e30d260a9ca6893091cf5117e8298820854f07941538625177e078c22f44cb968e3204594445f962e2c4422f951f1611117e5888b131c2638ea153cbbf1e6616ac26585ad177e198435681e503c626d478f81630c420a9c1e182ab056201dc00a858f0b890a9e2d583cd054e102c9f58a5f00ea444a153c2252736117c37e8761162e0a9c4004f1f8c46442c1e593c10562080400a86fd0a2a1e625dfc1e5177e190c74a9089282d2efe2d685ab177e058c310908927412efe0f294790b56125435686230a4216545df840d2606108c15a937d26ae53241029089043e064435d86052a0d2efe62a941d22160f2c3aa8bbe9b631bec17186f48d5b07940f181690d261ab4a688e7b1e3e4f8c1539393079a36c278fc6ad013602643e181e503c654e48e385ab02d216b49bb93d92a5e4a041e44ef1960a3a6c5874e7b9cf62daa356c1e5255e3bc478f86ad081a3f0ca8346ad82d216b408b81c50d5a526481993c10a32150c0498fdb07953c7e9578f1f2ad254e278fc5ab0e5e41845fa4ef183ca4abc7788fc31e3e55a620695069e3f05a42d68117038a074c2d583cb2216024c74a8077040252642a18f1e9f871cbc7e18e9504524e6a7e1c169293240cc9e094889de3026c04c87c328f23bc40e990891f8601da957c09b03ca18140eb8ef12aca0154ab48db5037e0e6c0a592af0b5a03daab4c1e50c0a559e0eb8169038a442c74a81b70d7614f48195565874626b2778c09b01321f0ca3c85950d76190c74a90891f85078e41486411ba23bc403383f5250a15245f186bf0d72526430281e29f7b3ef45734e2180e601c43ce4e139c42384aab0ca1714b22a545da555b941e29445468bb4aa7f153c3cc551795da0cac5769261157553c63628feaa9cf096c14a54cb8a9e1bd2407c82b101d5326a6483c88d2f2c345828aa715822c3c56c832b0d2d500e40188010eda1dac99745978a12141c2a28596a7a30e8c6504d099a122daa9d4cb55163e358c5ac5349903215449424f979f2e2c3a91fc04701ae278a914c32b15b13bfe33481669cdf1bd440c84892509389e3268bbb12b621b20f2c5a503c937b617082369aa30b8c11b4a5f85ca102a286c50d1de11926aa5894883cb07943248b3f167a2d04595953f0fb2549ca67882b217a4d1473783eb00ce3bfc5a18adf0c962eec58d82df29962b1c1cf87b31c1e114c20e8fca8c930794a9f87d92a4e297c628940d168e4fd45a087a50c922d0c9d48e3a8c9351e4324941c94bf0794a9f940d27ea1f64a938a5f15bd33ce679880294bf50345a38b412ac22d0c3668e3b1bda27220f2c1e52a7e0e543ec952707ca0d74064923f1cde297ca68933116be2daca018775245216da52fd23f2a7e079473787052661203e407806683cb48fc9a481e52ace4cc20f2d349247e54fc3ec95270ff620ac9a283eb00ce35445dd82df27a22d5c5978a0b15122d5452f94e726fe0e7c7138b1f08a6107470781e4a7a354fc3ec9527269220ac033955b101d4d2691f953f217a4cc4a6893490c521c145738b5f06561dd48de8dc71296259c4e78e9d29e148fea9f87d92a4e48fc6e18225045a0f949e893ff02d6559c2d589b0a7a30f94a3c93d1081a107420d939919ce42c2a84c3a10c1548feab29517247e2cbca848b34aa2f545c5ab523faa7e5034ab2956715c6282c5268a8916b22d743b286cd0656283478d88951cae106420b8675139e18c4319923eaacf4f8c3745561a8f24a2c32493d0a8f351e4ab05565aa7e1f64a939381081a5594a37956318a95596a9f9381081a1f64a9395612875558e0b19088aac31e1c28e9399265151e63c39478aabf0e848934e1f9c3e0dc2aaec3371081556e206866d27c62092a68d4d11665555e0399556aab31bdc37d854d0782555e0388798aaab0894a6d5553a3ca01dc0b193feaaa353ac9ff554f873647b2a82c72f2a0947b68f291ed06ba08b407480768fef1cb43fb49718f0a25c4aa6c6fd00d21bdaaa5c61b078d552686884b0aa8f442c15d4eb389563aca025c8591b2a012c10782749d5f12a47575545820a246aaa1c163079555060ff825aa7134e24942553f96122c3482986e8aa7b18ac0e5869e9fd3332c62c8fe8aa7700ec01b803922dd3bc67788810aa73)) (q (ReplayFast.packedGroup 6 0x15d454984bd20aa4e640568bef03fe1ee4aac83a49527003c39086a882cf003c390850d106a1fc42d68a9320aa059c1d285ab17d650745e8848f29952fae3909559044a07425e8d41d091e1e1c6b4930c82cf143441a800f0b5a2a4c3908e2b17a2370462781672a7e1bdc37a821f090e07420b3c5ad2a723c640b380ae97a3003c3908bd10dae05a475380ae97a316b4a9c85ab015e3a6404a4a93801e1c842d589af898e26bc5fa450d801e1c84286809b013a15d435484bd251215ac54991b1091e4e64942871c9527093c9cc480d8ae215b438a46a98b5a16ac9e5939a8aeb1c5c2ba871a8a1b003c39086a917a220344b8850c901b1c8491786d702c6256c37a86ad10311436286878528ea2a4c40689db2a961d725e8ce2715261b5c0b48ea727892a4e3c290fd0dea1ab624792848d53003c39086a9245e2a4c4b886ac952716b436b816312b61bdc37a8e6f263e26be9e5871a8daf188c751853f29111ab63c29475221a1bd2354c00f0e424bbc2d685ab0baf131c020871a854f1ccc1d18a9280d32b441be8bd0801f16943ec942d03ca0a9c417800f0c023b8c0348dc307ca0e5478b92bf2a5a114c1ae8f6d03c20f06a7583c880d30794153882f1396003c3008069083a106c1e08e650cfa16449f887f28783106c20e840d105e1804a9683c10cfa4f821e0c41b083a10349f891ff0b221ab400b801500264e92034c3c103ca175c33f82a7105e003c3008ee3101e19f473286d70f261fbc3f9806907420144a6b86a90a06164c94594c50d670c041e145d7854e07940078601105e534c9458ee3101e16b41e086d7261e3ef41d687f307421acc08b86251df21ae42c885d71cc91d567098aba8daf0a9c0f2882f001e1804771880f078254e436b867d1cca0ad43aa87f307420144a1d85ab0b2615348c8475599fe51bc5d4937a8daf079400782a70c0220bca69943a8d67534402886b31b02384a359cb6b269a11b46ea445f905e28621e0c1e5054e20bc36b800e854f079422f82a7201620a432083f110290a9e007845f0d660a9c0f2823f0eaa26bc5f591e50f3a01c479683c097d718fc28e949900da108c185875e8eab51e44d787891d2a3f7c15a87552932108a4d7d37d246a51cc2118e950b5a54bca4c46b38d66117c4d7896107e2402a4d7c45f001e26bc1534bbf8d9a1d22153c72d0b5a07941538beb044a55624d7d47928391ace22f81e5001e180465e445f8d66103422f46b38d66402c0f2882903c6143477f46b383ca003c39682a71b421acc2d68e7a8d67368464081e5054e003c3968bbf04b21acc05785ad135d2efe5df81e49b433684753c5ad013202742d58095049a087c9c54e99a03a3d3a6d0c00f03ca3204153872d177e1acc05793991b42087caab8d9f0df61c74247808d00ed368675393989b3f555c52f46b38e5a180433f81690b5a045c0e287ef0d661adc8199499091e52dc2804bbfaa7202bc33e8bbe99030794153800f0e5a18046cf8da11d323b5c73d816b221632041e54e7b9e2a0ac41e183cb1cf6058c52f86f69daf027415a8ed706223ba467f8f149dd33ba478c4f159f6a121c04a4ed7856a3b5a774ce7b27153a6674c9054854f19041534e9984b21cb430088291b4202bc33e85ad135e2efe2908bbf0c8625cc74a49af9dd23c544d78487091e1bcc74c8096935f26bc37d4f15935e1bda774cee90df61bd4aab93ea9dd3121c24780971cf61bdc74cc08d0f3139ee4ed954327d5368633f95392acd367e39681e50c02013c1d18d9f013216b408d93649b3f4b2412d821f0e3a0b7414b4c818562501a5e8cf1516c1266633e867f0d4d262e8a1819a877b47941de918f0a86188a4b0c3c50786058c0b58f6d22ad0f0617183c08d4f45b466a88db29be51eca7a8fec8cd70b8c11a45d785160f0a2e2c28b07950f4604c809d061a2a3c1e583c30522058c9f5431f803a3ed2145c5ad0562059e2d58094801f003c1e840f595f62bf442b8b02801f07941d6800f0cfa19fc0b3882f01ea1a9c31f86410c863a541458e6500262dfc06786ad131625842e2866a85170c7ca6240f583ca003c33e867f02ce20bc334869300ce03d473294d108363c5c73d8fc30516384c6e6894b199631646688da11b3e0cac06b826b06fe3aac1a783cd0dbe175c15a85ab1e32488c4b7428b905e3e541d081e10c0a396c39c828b08a103d6007866901ea239a4c5cf95074207843028e5b0e5e01520c7c3a12a3103d60f28167105e51e494580f51b860e546288f17045a4afc1ae8077031e114a07ac1e502ce20bca3c928b001e327402a898b0c3a51e4945867d0b5a4ca407a861f2112077c0cd498b905e0e849e64973855e42243ae442f8c0a469439c87ee847f20a42864167801e19a411f8166854f20a49c48814847f0794007867f0b5616b430f861d136a2fcc0368c54801f079434981e3047e534473d842f054e20bc1d6898b12e61ce4644800e92e70794153823f13161a4c0f194d11cf610bc1d6839f001e370c1f2822706ba0874aa8400f9d424c3c0078b5f15ce2c8c1959298801f3f0c7098ea110ae25cca9d8b21141e2a34195800e931720bc7ca8605234a1ce24b0c39f0e5e0c8c1148f9500a60a5a265cdb10dea150c03b423f83ca0a9c4178c9d00aa10bc0f183ad0b5a4d1c4b094e3099608fc3358b331646) (q (ReplayFast.packedGroup 6 0x1c3c10282e1046e0ef4a3942dd8022059c135840d001e126c20e84ed001e126c0b4841d0132103415b83c905ba13c49bb918f0eb913c641a800f0b4a14748f284f11cd24a02278c7f10fde007400c89af20aa0e945f7824f043e13c41484167801e375413585ab0b5a169404981669b83003c6d0c5ab0b5a023224dc5d701222fa438b426b8022003c2d6826b003a169424d8ea71b821ca43938055098e02ac38f841d02d206fc0da820307920f341fa83f1250a03dc32586231b422f8a6e0c011001e09ac24d8ea70e2e024420e8dc09d4f0c4c3e04dc1801e0044135849b0ccf1034276d09b1625126e86d9339056e20641e48163172509ae2d685ab26ae074404990bd0845079e08b81e90389023602080430e3500462d2800f011a203c2d6826b0022126c0f3939909da15d43948727134218641e244ed803a355c407871d049e4a2c2a389a1097a46c224dc09d1b821c842ba849b2a7e1bdc37a81ff0a960aec333449b8f723d3c7c784c1147d0046135800f011a203c6e085ad093654fc2768ea7003a00443948727098e268434b83c3061a1f02008c011001d3a9e24d8e65801e37562d685ab03a113b639086f70dea3a64230854b00864a2c787449b84d6003c046880f0b5a54e424d95331d4e28743938e6489371c84753878728750a2e4158c9e84d7023400785ad028e09ac04d809d051616ac0e8849b0f2613b431181631baa1c9c25e80ad0aea17145f7879f27961c742368dc3079a4c3ca4b8ee928d6500c4e78ddf1f193ba65b28ad50f2a2bb26eac1470f2612642e2872913421c741e182ab00ee32c62a8856b0ace1c7a4d0cc9528d64c3c1e683e528064e7c354847b13132cac597883b16691aa658d8b1f10762c922e2c5750e3a4a2c2a8856b134113b604e8571101a14542b68729251632c438f449b8b5616b400787210aea4f2c38e86a90df6123c945426b811a051c2d6800f0b5626240e8826b0f26126c3938e99093a1c4c3e0830728d20c342e283c30c420f9494583e709da08dc1cf8294893702340a3898904d61e4c2d585ad0b32131c737426b801e16ac2d6898903a202340a38721135e2fac36b8e99093a557c0b1849f0f3e1f04a34830d04460f0c03b83cd091e1bd43b0849b272a09ac79889cf1d3a21bc4a68ddd1baa4fd45568ed79b1e2b7a6eac66d232e3c7c558426ba6662d1c55d826b15d9126e24d8b34931302340a385ad001e54e470981678b56003c9ab8043147e059c6ea449b96b22d0c7898b6e82cf4f5c3908d50828f20ac033408d8b4a051c04e809b02ce003c0468727097a02b42b5849b273200745f78d572361126e0a3800f013a026c0468727015a15ac3dc84bd02ce16b42d5809717de46c4236849b0a9a26246819324931319245878b130d8e48a485a4649a9c22c3a046c14702ce003c046862503ce48bc9878c950ffe51ac4e888e90c320f2c14c905129763a6c0ab8b3483cf26241539532811b051c0b3800f0b5a0a2c2d580970932079c3c9808d0c924af42b6855123ca3b5a324cc950f264c3c0078bef12c20f348f294030a2a15444e8857b1cc241443e490810f464e0a046c167001e051c1458c9528d61e4c98785ab093216b404b8649257a15b42a8862302c601dc15583c3079a4faca01808d049e4e7c82894a52975192664a946b261e003c5f78c4f212a0cac98a89cf273e377c44a86c70dbe2cd482f8b2483cf003c0a3828b02ce12640f392bd0ada19249a44ed7a69e258273dc32b15c91926762905b189d079e2d68147012e059c0078bef03ce0fc44b041e7828e026c2d6800f012e046c73d8bef00aa059c76b870f0ae2188c0b188ed03ce3ba432488149dd30fcc1df924e9daf051c04d85ad001e025c08d8e7b17de015438f871d079a4a141fa851503ce03dc2bc8549102236863f3814b1b4139ee007814702ce0a2c6408714851716b43dc85ab1e9e025a0a3c1470b5a059c007828b2a6639ec3938ea71d3212e40e88011893a186400887c09d4f16b4a9c8a1d1d47005c00a80431ba939ee0b38147051654cc3128e7b192a51ac82894bb1d362c1a73dc5ad02ce003ca9c8a1d1ccb005c6a8428b828e16b441a800f1cca39ec39387f11d3212e40e8849d0f8251a42e2828b02c60f0c1aa93ea9d331c6c38a83110f8139ee9168599028e059c73287930b5a16ac737c00f03a2126434b87c10b8a0a2ca3481630c420f0c2a894ec9ccb16b40b3800f2a7216ac6a887271baa010c709cf4f0f7600526ead2db0155354626380ab0f7651eca6f90b116fe471446d46498fce052c3244147a45e051a547c7a31669051e0a38167001e16b427c8a8f0e4e16ac0e8849d0f820a2ca3483c307e6482c11b449d8e2e094c101849d24ed2a3e00784f90b5a051c0b385990b56131c24c81d10d2e1f042e2828b28d218849a4920b1aa11a5e38f80ab04061272324c697160d051e9178146854f192c9428bbb0c9a2e4c1578648828f003c54787290b5a13e42d581d1049e1c5c3e0809905160c1c0a383c3054e0f346d0cb0716122c3456c8aa70cda09aa6c0c7f509e20a5227cd30b0f16147440c84f90c452a3e547800e99031e7c627cb0717a32c3c58986c71f2d2a4e59f93210ba12a3e2d685ab0a19175e38d8a8f0e29143639484c717de175a0b3c5a5001e1c8428688350b5a1fc40b3809b013a) (ReplayFast.packedGroup 6 0x39be536906d14d139963ba8ad499df2d946778b6a949f2d1c55d8aed071a293a709c731254537565b58ae7239a2bf26e0c381070e2a8a6c2c7231b612fde1ce8bf69ad70b4c22447c78f8e2bf20e4c1c9222d35462338f1c9a4714d4297869c99ff2ba47988aec996310f42218e5a995f2bc457d8e5315e93056116901298071624165909d0d8a3124807870705da36542538b8897db2cf47298b5497d71bdc871820703060d425f2cb8922a126862fc90188447088c37b496192b601dc40c82e10ded24be1cb9256912730dc26f47c795ce0f4c5b547af9d8a224a3a6d02b13711a5e85988148d0f3d7463b46678ec6253a30fc479176918660ea8e7e8c2f0944974461596da2d647038b248b8b119c38a45739c4a3d122b6c5fb197912763ba8852892b17fc8d2442d8e5a3052213c4c70bad102e5fa8fb5045e01d424a43d18f463a6c59243bf905224ba1dec80d08ce175a186d2c314550b765798af115f62bfc23d92fe850f1eec3af41e3873628920e8c6c72a25027ea8487f080d3004404f8169038641cc008809f038605a4343809900d2003c16e809901361f0400e8697230e127204fc0690022003c04f85ab0b5a16940e88be51b0a1a3a0e8c61f0b4a16b42d5800f0cfa20bc0e8830d193e1c843939357007a063c3538dc307ca3db41e441d18cfa126c2eb8e130cfa0a1c0f1409f80d2004400781d1101e051c20d8615278a47dc1de8573013e09aa0e8c0690022003c1df87290e421c9c2d585ad0b4a187c0e8830d04da19f410189a107910efe008800f04d64f1424d80a1283509ae2b985770e2901a60348011001e16ac2d2861f04d60c3404c81c30796315410187c123110c3600a82b10796126c18987270607131c795426b8b4a16b42d580690022003c9ab8da117ca074404987290e421c9c211826a85bb551c1e542878f760ad43af8cff0a46010a0f1c67f2366004c0464145860e0c0c38b40a186120c3438b40698022003c136809d01364e6430f87c68023003c00880a1050e026c0f183d1003a16940a2882f193e0efc3908727074e1e4c02a8427081a063c16e840b00d2370c10082211fbd01a641087a300d2425216ec63f1d2a186494582dc884f3ccc205928b0e990efe417801d001e15d43f887ef03fe080c300939b09321e4c1df8427085a0b9c1e48e950ccd0efe2ba81ff101a504474a85c4828b0f4400e800f00220284143809d0136078c0a287290e420e9c3c98617077e102c8f2842312c1102e28a8d22877f003c00880a1013602741e8861703c60a1c0a287210f2600741d387270e52154c211840b0e9a37b410283bf0c4615b42b8871e8e9b0f0c1e282ab0ccf058c3108d2300ed102e101871d0796058c20546179d2a108c3a6414587a2007400c800f00220284143809d0136078c2ba880d049e07fc101842307961c740b18619028a2fac6cf86f6828b154c3c981450932102c69191e488170f349878b1708160afc27686170f5e20044e888e91cc2273c6ef8b0717da3f9c3198631161e45f47d58f8c8c2f3bc458341458c0212f42c887f515361aec0a2805087a34e6405042879b0a4e62050c011001e185c601801d0b4a0a1c4178c9f0cce1c8439384c70d2e00540508f171bda0f4234bc01d0032026420e87c10d2d199e74c87ef0c02131a143c5a51806007430b800f050e1c9c263866707a2028404c81690f82527c1e443d183fe08041e8871e8ccf1694601801d001e0a1c39384c70c2e006465780a101321f043338696995f0f342d28c03003a003c1438727098e00440f186170e421e4c987801903fe0b8438f8e950f3e3a9c737857b1db62c5a143cc030c2e003c1438caf014202640b487c10792080c38b4caf83fe080438b83d19d4e0f0a143c00f00221694601801d0c2e3a6426386010fea00640f18caf050e47941f78355237218fc2c980a1258e35ac2854287850e37b405080990f82199c24e4287849e40fc3e083071e6e3a9c14383d0995f0044300801d0032078c0078beb1b3e1bdc37a822327d6138474a81910d75300e30b8e64936b1e8c59247af903a414230bc00f0f5e006400e86170e4e169426389b5002a1eec05549b5801e1ebc30b8721136a0adc0b483c918064a0230bc00f00221ebc4da861718071e7c73c4617856e26d424d8169079206d42d2801d17e61c5438b92810c2e131c0ff86fb0c0228fe27086ba936b54e470947af8022003c6e087290e421c9c2d585ad147e1e7c73c826b8b5616b404993570b4a01544da943b031e01d435382311b85059e0398c028023059c008840d001e09ac00e8d510f5e16946c28dd50e521c8439383a70f2626846578dc3044207fc10083c91fbe188430c8cb09bab003c6c285a5013a026c2ba824f03fe370c6ea8caf1cd202b2657ccaf21361db26eac00f273639a49444d858a423612657d30f192a51ac3ff939f0d522084411847b195e42026c2c7b917e5354613587af028e18641de47af80224d540b344f188f61b1c6c243bd8c962eec94282dd85560f22135d39902cf00440b3826b083a106c00a426b84d6003c16e87210e4e00440b3801d003210341de8ea7192a1694263946b160e02ac38f816904060f241e694031046273ca5d8ddf1d3a11ec6b187ae877b003c16e87270e421ca40b3801d003209ac00882b70b4a35440b483c92502))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c7ab9133289906de0df918100ea070404c809b26021aec0db85510ec22f045ce879317220ae43af879f151633a42074a8b927a3a745ff89cf151633ba5e0c3fb08920a149964a9f837e46040648733153e514424285030b26151c2a4853d036e35241fd8818953f06fc8c081c10e661cc400e85df153e2f042818cdf0a8e06dc6a4cb510fb626e462c8b2d19d349142db4bc18bbe007468d8d57036e529c1e692a2881f103c59b4b9d96b62d745aa8d3124292a7e2c985031aae1aea2efc21d07f64cb20dcc545026a0e7402785df0136043c0ea92fb19d206e400e8a9e837304d41ce85df03aa237c07480c919d2043c2a2804f25f6026c88f81b9037e514491a95150a0e089c1ac849f08ce01dc2c985470a9206dc1e294fd10323a847ab94d11f862f045ce93428bbf151409a80f9073a013c6a488df245e4a240f08cbd0bbe338425d92568bbf04d49178545073a013c1908a97052a08742ef92229a93151409a839d009e03b407080e9025a3524a2892350a0e12dc08d4d49803a0874a1c8d49002a046c25d8a9aa46b514424292ab00ee0c8c91a4545826a0e74027872b25ce151467084bd245e1424070856b19c6046a2a2c72b073a013c9798135021606fc0ea809311be12e407485090a0e15148c0d2ab181a01da09ac39d009e181c30181330bfa460439592f3254e04d404d92c9079a0fec94c4135809e0e748c0872b25ce04cc09a86030c0e338425e924f25564bfc9638362a5ff4aac60b92eb9062114a927d1810e56013c92792c2a5cf09441908294a533042c04985ab25314b2609991810e560e7402792f3026a0d8c0488ce1021606fc049844909724b1e13b871aa58712f495ec58d0a09493e8c0872b073a013c979924ea54f4fdc2478e54a5334a6495392af8fb62dc2953cd31169648545a852a39f764a664dc8c9716a64a066988802a303013c1ce8133251217c42fe86030c0e03e49408363079a0fec8c052898e624bea8c0d4d126624f543ed89b9136e325c694918100d54a061ce80f90c0e180c09985f10456495e60b9256a4c70e7460b52579f864cc49ea87db136e34a46cd524f890a031401f52459a622d4a91ad4e70123027404c8321052a0244224522f873a013c46f85090a0e076c2a2922da5564bac03b522384b6027404c9222a4534f5465a8fc2a447133400d811aa3ff042c8e6c1d509fd20161c683311009471e39186f4a21320442a486c29c4b38942e94fd5872a3d1a7a4c3fb1056204a75cc6552121179e0f682ed058e179a6a9c7210aea4a32342d0890dfa08b411291330a8201da30ac59d001d04669b98119128a19a430a89c726551856334932b0b3e04644a286690c2a19a43ed89b71a52377459288e70cd21c8c3428d61168647dc48b85d0938703640be90de8c2b354c26789c307f651346ee86150c4a20644ad87910f1e058caa992f5172210c44f049c3899e1f6c4e0896d136e2e7c4df8e61289a37746d98b3514b22d645748fad0c2a3f541c0832b0d4618943158a8713864cdc3d5876114ce55843e982c923c52a1e0d09108938716243ed89bf1cc21f24a268761266d22063698eaa823319a44e186692656220408c943491032514334882d1396513208cc9450b3e1c042d286690fb626e44db89c118b234a44b68f81289a37741f58b3516b22d845a18e311b66373408281071e922a1c57483930232305c34780c90aa635142db847b0c562202543d169142e0e048128a870ef22eccab088a31d712a1e52c8a17150e2e1cab08f67042a2e02342c685097e3a628d9c3972a453e367c68b36a1b72c3c553833321b546c616f82e5089d13f62c884fca3371c9486a5199933a1f4a8cbcaa51e3e2b5a4d1c017002600544d15191a87236828c4c3191711461e6ed8eb70f9145963bd9198a2af0894aa64fd99fb23502376c1d50dd944563948dd69ebb2c1c5868b1315de2c3c3638f5ca21b4ff48ab510b88ce131a86dcb0916262f343639164915722ac2ea4fdf96724854598497f95f62c0c9a1921487db45141f691ba881f27fc53e8a41165e2cac59c8af328f62ccc0ce87db137226fc4db8c9717ae2e7c6949151081e1e9c4bf440f86663c9c7598fdf17560924207810506f113e61018254854f0a9c27c50b3aa822a5a839c33315fd24be392892ea0c30e0456f505b8d8e09fa819c72524ad40ae4328d9510823f7c0828e88877305641dc501d8d8e2e6280cc2251b410aee16a82baa02708ac1cb835aa01f00ec01b85d514891da63b4831b0f953f7e5c48bab020a34127edc03b006e32d45224eff8026005c00a911511b63fb477f89a2976b2ed457f4e6d9cda36827d5c24f0ae93e5e23d8d449f1b2c9c23d8b62971b2cbc5c68b549ebb491458b4f3395b636945724f2d95e62be457d8da515e12ed65788d6315f522be5388bb4842f22bc10b4f2b99be4b9a2ebc7210bad3c5631489b9136e27046618c591a5225b474585b70ba2174c8b1869d0d3e155c78a4f1d937226dc7558d290da21744a2c85d29e2f1e14a0994748813112c228928b25560b940c884089e2b067c08f8a6691031f6c4db8d290ba604140838dcd22c617445c38e471102302c06d84b121a23512787c59f160d3bfe363949c9df32d645aa8ae318c62b2a3d7c8150f5e2042778cb2b163234845994ee9a7522cba73fc5b7165d) (ReplayFast.packedGroup 6 0x2c2a413c5c5101a39f23adc5ab0b5a02341278f908e2700747c844f1819213c234bd0db15dd1a3e4898aae80db0f241e181bb00d91a262088aee8b1b3d4c9fd83768a272d2c5a9876b169d141652b8b3a89ff2ca423d8b6489e32d2c5968b4f09e22c7227dc4fb29d6207c33486231ea913ee9ef920c894f090c25387a70e1913be328869689cb2bec6788afc899750cc03b44b595f237ec57844a38eee491a242c8150f1a257a21fc4a3094e2e2a214c81310220fcc4af43598daa3aaa15cc7290fe109de823943c84b72bd457c8ad710c62a9209bc80d0a4d042ea149022807f013c1ce92e7021617f42f88603007d042e2848db509724b3a01fc01f026e013c1ce92e7044e023c0df81d5029206ec0e1840d021600fc0cb84b90e2a3cac3cf8623046b3d5c4134227852a0a4c1918234826f50a4027839d25ce04dc93b841d044d04dea14804f037204dc707839d25ce3a9c12d850508da123c03b803f052a10a41138c19083a0444a208b7f268242c201fc08f007e010212dc39d009e1c4c5f48295083a0c8c113c04f03720e74973842503aa06fc0e181bb0292024c06f8077091e471c26590890a9e188c7ab944c826f013c1ce92e7003e10d421b8295152e023c6da81bf0c0e180c2fe8149106204dc11a81b7007e4f2c0dcc4b9090e14120dbc07712b63b6209bc0710217030407b403f873a037c8ff401f821617f40db822700ee00fc12d804f073a1cac9738603003e03848ff8013254e13fc2c684bd25863cac2a68277052a0ae41f2863d026e1d6ca2d8578826f013c12d81b7044e01dc395839d25ce007c07091ff00264b0c23681b9040e4a9c08586030c0e12d42fe85f10f3e1ee409b9497016251aa15cc39d003e03841ae4277887e0d7200fc1b7044e01dc12d839d009e1cac97992e7021617c430182b9258609dc25c801e85731cac2428097003d09de0db822700ee096c1ce804f0e564bcc973810b0be2180c01f92c3003e0ae413b91cc803f26c4049801f1c2249da13bc10b027a03240db822700ee013c12d872b0a0a15242bd85fd0c06395479584b5073a181c2d587150e361e7c272835904ee4baa272c10b0bfa12d4301822704b60e74027872b25e62a5c43b835b062e44cc1e6930f0f9e267c4ce8e9d192e33a49408b38896b06dc113807704b60e74027872b25e6139493180e10d1612e42428504844f096c395822684b706dc08585f10bfa180c303839d009e12d412d84fb09de144c916807701c204f493385df214a4602289c39d182e00841fd839d027a144c190844906260c2c20d8f57230a5132289c0e10bbe1a2c09e802107f60e74289835b00423d5c04d87c3050a112420e944d1726146c3ab454599f22d7a289c0e10bbe1a2c09e83fb073a005c2898327050a112420680e10d16005c3448f570af213ae3cf882484b712d40db810b0bfa013c12d832300ee498c07085df0d16139424284690a09096e25a839d182e2a5c10e839d009e0a5425a83fb021604f4048825a89cb0fec2a38549103112d6027839d2512042c30386030bfa17c49ea8fc326621f6c4dc8c970e0a342215cc485002e12d495e41b9807e0e7427f8363087e2a5a0dbc03f073a03a40ed84fe821b0e7402790b30529042e01f839d009e053c5bc80c901da042c08681b9057206dc0f280210b2d0ae60dc810d007e2fdc0ea804f073a053c076872b125e4b9c00b8a9a836f06dc2cb41b9807e013c1ce814f01c22fdc0ea810d037211a402141b78e663522086c10d007e4ad4275810b009e0e7401f814f01da032415c8b7909ca07940108545064601dc2c6850b08da123c0db454589d600fc0278b79073a053c07681e500420a5454b81ff273113ae15c804f0e5612f4284858d00ee089e1138323152d139604e803f17ee07541ce804f09ca1ccc7078cb1088e4d3ca7344e5821600fc027839d029e03b40648b791a910436085803f17ee071c027839d029e03b40648b790cd204347a887310e561ccc0108b9d1f7626e44e08c5912da33a434f8d31167113365a98b4d026b215c5a5410d807e2fdc0ea804f073a053c0708b790d1e06e45d1804f073a00fc5fb81d503722de4347810d026906e610e92dd002904d6027839d007e053c07080ed0082303c09a87330042254209ad2fb153504362d3868e8217042c01f804f073a053c07080ed0572177c234868a8217013c1ce803f029e038407682b90bbe1a2c1fd8b79021652b403b410b890a140c2c694490a8e206201fc1350216167408682b90372177c2d3803e88cf153c32f440f821e04341ce85a7007e087496e905908490ae61ce80e90507076c46f41b98216043c0868135073a013c0dc85a7007e087496e8ce10976140c2c693f28373042c087810d0a8a0e7402781b9025a076c1418ce1245a121401f821d25b90a0e04e9271003a121412d926700ed06e6085859d03721cc423687330a8a04d41ce88df019206dea688d4527a9042e1ce810b01da49ca085c54503721ccc0108731026a03e41ce804f0216396c0e381e1025a305c5968b9d16a22cec3ed89c112da26e462c8cb5093e2d4c69882f71dea1a92085c1b90e661cc49808545026a03e41ce804f0136042c0df81d50382237c06480e9230201d454f849f09ca13ac2668467003a06dc2a7828312be48a2141c01d050616ac656865c8507)) (q (ReplayFast.packedGroup 6 0x20ac2cf8862811f3d442cb404387e2204c40a8c1912b61e440c693fd044a4ffa01ecf9108d21c6a019c4011025004e009808f278a033a00bc6310ee21ffa009c03d011a435c1538b7f0fb626e464b8017002a004c49889070066272c410881f035e105c6e580430d164a445c389c5247a45945d94043854e2dfc01e808d21ae1f6c4dc8c97002a004c00b8dcb13962084057836d082e207c0d7840d126200cc33a8951170e50ec49889070a52167c5d9923d138900f602182a716fe023486b87db04121e7c40f80131fda005400b840d0832105c057836d075a26fc73089b9192e00f466a8931120e00cc5c891210d162e1c480870b07ba2ecc3bd88008e17023486b87db1372325c62c8017002a004c0b8816f0b3e48144e2468b802e00540098675172d0db600b80150026255c2088043802e004c00a808f019e010c5ed8820854f005c00a801313960a9c5c78956854f0db44d189cb1042207c2068669054e3a92255c34f06960604168843286db272c0098017002a02bc40f836d11b6271c6a490b086db00f466a808d21ae004c00b80150d163fb47c389b91996318a104c013002e005404780cf008602aa047c0af0412023486b803d19aa004c00b8015011e26cc3458fed07161f844dc832b06da38448584209802e004c00a808d21ae00f466a808f13661a2c7f6838b0fc226fc5eb820886db39cc51d896e811f1c2c00a8017002612ac4e2808d21ae00f466a87db136e2e7c4df8bd71372316449889070066023c410882319721edc1c28243281e0ddc3ea8337066a29ec1b681ad08ae29cc42585b512c638ca047c08d21ae00f466a87db1c86207c3db8015002e004c4988907070a023c041836b1e39390e3858015002e004c25589c5011a435c01e8cd50fb626dc5cf89bf17ae24c44838033103a06bc89b8417070a090c6d582410abe1f54367884b06ea21044b180b51af638ce31486789c1f090c2af470b811a435c3ed89bf17ae005400b8013126200cc385803d19aa005c00a8013126200cc12184170832157c723470b9042208c65c87b71c8e19dc5cb44ab811a435c01e8cd50fb626dc5cf89bf17ae005c00a80131262241c01983850486157c70787d506560ccc19b83351b563fb44ab87b7116a45b425588411c8e106407f83768957383c04690d7007a335412187db137e2f5c3ea870b095638ca707c08d21ae00f466a87db136e0e145cf89b9002e00540098931120e00cc755940f082e383c719455f99fa1ed42af870c9c6716749664e0f8df22e848508e4694df1f541978331108229bc72387b70e1137ce3c2910e848326dc5cf8243070a26fc5eb87090faa0dd41b881ab0d9e1c3489b8d29194a3924081810514e62eac8b082409b5f31648264485890a10a201ec03d015d35263368b97a3f24b3201ec9cb002e004c00a803d2162254440f866d0b4a4b324e5c0150026005c728498da09e1a9e533869e807b00f4047ce71259900f604690d7002e0054009803d13661f6c4db89cb12a100f635384cf0d26005400b80130086023c3fd803d26f61cac38c879f103e19dc33a8017002a004c4b7808d21ae1f6c4df8e61126200cc6d792150f921f2c298858b21762e5a01ec6a7007a26346a490a1019d00f6398808d21ae1f6c4df8e611372334400a80170026268c4a8859f138a00f418b93709a931a9c4c68ea5019e1cc404690d70fb626fc73089b919a2325c2678693002e00540098931120e167c4e2803d062e0c8c3e187a522ca1f4413d87cb0b1601dc3be893902e22eca4c6c6a70e6237ca353c693002a005c0098043011e537c3538951131a26e44df89b71cc2272c5bf8d490cee19d496c8c9718b2332c12e808d21ae36bc4008017002a004c4b79215030a24c40199225170e2e2448488d11c1e18d403085851fb9383e04690d71b5e200400b8015002625bc90a81852476005c00a801312de24c448380331b5e4894400911b20bd35260098015002e010c40f8bdb8f3e02aa4e5c017002a004c345882d0c6e272c4e38efe931b02343ed90d68d4f537c067808d21ae005c00a80130fb626fc4db8bd71a5242842548931120e00cc3d28d111c863acc33b8bda807b005c00a8013007a023c14a829106f60e441ce82071fda45b41958dfc890b2ee4242408d811a02ba186ce970e1902360468e0f216220bc3f78e71259a023470790b1105e00540098017008646b4728929d1fda0dec1cf83a119aa45b4081830d29be355c06785d722f21a9a186c017002a004c7c1872d019e25bc121898d24a1023670790b1002a005c00980430bee1814300808d0fda35242eb8729061a1a9a046c017002a004c0468d499c1e42c42fb8d489c231e9473886e92599383e00a8013002e39c4966866d1ca2207a6f9c0131d45355e121837d020639146f9891a9a93003c7524d0980e20abc8c245e98bd212fc2f04bdb820a2f6c386870b0f523fc267cc1990cc933c63278f22953712fc2328a9a99df0ccc5814ce1a57e1122658c3990e521fd477285eb0bca2c746078a011615303e5968b53248a3a6a5f4c4bf1c02434c2b58e9897833e3c5d1d17f0e352e762a5836127fa172432f4b8399ce2bd25bcce330fb52a7e41786011dc5118e8c781990dfa152c231936f00ed2a5e3ff8b8320052a2e85f912a936341fc3ab492f963a11ec5a5486380d2) (ReplayFast.packedGroup 6 0x42c68458af6a1331b1c5895085a32e2bca83fd09915c931965a68b1d18ca2cb2826cb2d15c22d2c5578b1d29ea2b2205fc3f113060f2405f8189019d412e56d8d6315b924b614f88cd125a14aa77dd23900e6064c77d4cdb8fb6336c6894f1783c2180c36142d985b22aaa342c78522023c5c3424ba397461c520e4c69f03921a72811c82d1035119e40a846710253a5e2018e969e3b20ac1fd8f731e3a22da727c66d15bd37ce08183831c9e3732455c8ab1be538061d08a008b2f4454029860b105e0e64115919b052e0b7c2cb48759fe236ea2cbc22b2351023e04785970bc2026c91b456b8bde1cb470084bf10ea15ac2cb4ff1803a540a7f6c39525493f760078b52973b184c8814685973a2062006c0430f0a439c60c800d03321a12072c0e5012513067da87f1074a40d45e0840b09824c7a7c8c239063d3cd6a75835c9e5b20ac64e4f2b88c22f02791c44d08a60c141924f1d832e4e8a6f9c785183220440cc807705c2118c8894be38e524f42455c78b10222f8c2a58df288d70074235913290fb22ac43e4f099c3a15c43ac431f8aea1c6c7c8931f063d1c3e00e801927961c3c37b409f8e42027c6104eff90522042706c6c50d96092a699c37d1a6511ce41e8473176534ce1958e0d1a662f2277ac65d033536261998d889ddf1d642b8875c937b1ee44de4ee38b4e16943ac875f0a8614926ddc5a91b753b662188395087a0e8485c83c49d7317fc1cd80ed029d3ab62ff83a10fe928664148a188fcf1ca439787e71d5a439c75c83c09d5b17dc00786930ff64f8c5038a85165a2c745a6937f1695303e5a58c0f16393a965948b2110ae2c8a751cc0f1695108e1e483c30376108a74bcec5102539f6784869c8f6701a458580690cba04441cf83eb12fa20ac3b0854f0f66327c2068b4d16921e948bb8f571dca2c7477794f1169539e694583c49ce3003c5a64e51865649825f2c67317c9393615b83c88f6f1edc20988209c8b168c2d080930922384a4f6c68313d9390e1298f370e2d38de0d986ba9a2f1e8c55b423185c608c2658c27d19621a3c68b878700ea01cc9a78e031c99345e658813307220d6c84282e30f3932c6394827d02661a3c1c8876107f2422465885ad1d5a3682658c72919120f941e6882f1a2e32c45a54d179eae543c40089cf129a514a13ec1330d1e1d8400f81b1211201041e683e504fa1ca49e88f95125e3d5c61c879f0e2a127c411941f1002273c4918ed31e5930e67ab881e925f1ca43ad427d80820f34347801f026606c4844827c8c1345f4507427d8ec209f43048d171002273c74e8cc30b721f6c7c646098ec209f4064892f16e22ca45b287db1372332c304492f8ec209f440089cf1bbe330c3ed8b63164e182682f8207288909f659b91cb167101061c88c3901c2010494f8092808311a41c880410f7209f41ad404198720384064868f003e04cc0d890890c121c5438f8729049e01042d58b2d16a224bc6a24d1796e22ce427f8d448c131e7c3dd801307220d6c0ea8391050a177e73c8448850b0a14963440f883a0f0a13ec71504fa1c7a185d1050616094620e8012836301cc03883f901d240f43ce41339a2e04cc3c5878d25e904ce1c883fb06ba38dc4168d17003e1a3c07480e10bbe024c09985a70eb611a47ab871b04a23cec067944c82671a3c68b80e901c2177c04985a70d1e0fec5ed8d17072238dc41680e901c2177c09980930b560d6c7ab8285089206c41e2944c826703840498391086e0d6c00f8391051204cc0a885a70c1104ce1c88133037e103c72d4e379c6e1c941c883fb1c8938de68b8e4305c608ac71b87969c870fec1c8836301d2230c2a7807706460a5c09c84529a2f390c68b4e459c6e412a68bcd1707f61a3c1c888c325960d72721cd1707f60e4460b835b01ca0b8c03b8e378a9e230a68bcd170b520fec1c8835b043a36ee2d380929a2f2f6c347882d07f60e446dd8d1706b938cea2a89b69a2f53ac68b4e118b5a35262d580929a2f2d447ab87db136e34a4411840d195a10449d64d0b87f630e25edc72919a91a3e1c885a317b60fec347835a99ab20ac6444c6d969602c45a74bdb812e15342d18e550ec22f6c1e68095049e087410287930ea640fc2cf8b510fb626e464b880116a52f6e1c8835d06b6039c347c21d012b1684049c0930129132e694868e812f0e447a392ab0995025604b8095002518462e5859d0c212e5e29e875696ff07843018bf694f717cc3fc4a3b848638da4e5c82d18ea11324e2ca6d1d8228c42a99225171214844f787b90b3e2b741f6953515ad26ce5568ac716362caca7a8b3e9347007403a854d226525be1998af492af20f422b85b892a300dc01c891a92631ca441f49078e6233d246dc42912b6195c1fa881490c70e5441787f88d5f1cb45108491085a46e428586af1a2e172a385c78510221bd42a58d0a8b8716c441486370b8618047c1868b801e2c2a2e1c63710520f041e68f1f11ca31b406b8f9f16090f0640a8657116d0db675e85c325290b6623d8aa8854f0d747b683c0815f02bc1f8881505b20a9c323806885b30fc440988150a9e010c00c82d9116e01dc87c80bf24d50b6603881971c990a9e1f88813102a153c0218f3505b23af403b910d032e080472640cf87e2033a104cd11168102be41580af1615033e947920a815f))) (q (q (ReplayFast.packedGroup 6 0x2bc20f3c0a10b3e003c0f38145125d079e05081450b3e01a40f3940d268a20ac3b088c3026d079e05081450b3e003c03480f30e422bbc0f3908a81e703cc58341e79fe236820a2c59f001e01a488881e32a6e50aa079cb130f462f42055ca8f171d02862d6859f001e01a4055940d268a20ac64f8761102a230c6f685ab0126028439380f3026f397484582dc81e716ac2d28d3b133219f479b83028143167c00780a100d202aca0693450b56024c415881518ea15242d283fd193e230c6f68e43057a081411c80f31d32004c24f89fd2116096a079c09b04d629fa055c59f001e01a4055872101e6256c4b088190dee406475a40f38b3e003c0558721014201a40798137003a05141358575077e188c9e585a50312062c344836121162e0c58641458b3e02ac0078137003a051439080f300d2079c36b815f0026390c112942a83cf167c034947e828b003c39085a51052291c4d741378e423682079c59f001e1c846d08721003a4bb410f8fab049e2fbc709903f09ce1f040a282908157167c00780a100d202ac3d7882901e63b1440c818b0c4616942d58d61012647dc89b942a81e7167c03480ab0f5e20a4050942b0b3e003c39480690b4a0ef46d08fab049e1f0481f40ab8b3e045407980ab03ce352208ac0731d8a50ba055cd490b3e03cc028800f0b4a4a5403b80ab102a20641ae83610a9a15243f487eb03fe142c38940ab8b3e03cc00780a100d24a5403b85a5022a007409b872706524fe4334867d0cfe131c055868909d50ca62cf800f003a01a494a8077026e0e9c39385a500a207a41de8689076e2c342018551101650041bd8355040a08e41948b830cda36248598b0e88071664792809b02d904de2cf800f00d2169400e81370932153477f8689161a0ef4201809b04d605b2201ce990f82138c38b8ce70fea08e41bd8328877b02646b0816c826f167c00780690b4a007409b854910161fc4344837b06aa390c1db820504720ca41de859f00d21a249bc43bd948e4fe44fe867d084d0ca65508328826f167c00780690b4a014477f85510d1204dc3fa837b0d2d0ca66c48af4826f182c27492c31d3102862cf800f00d20ef440c9345080604dc03985191d6a03cc04980a103cf0e645bb40a18b3e003c20181370a2a146404983bd1dfe01a49a285a50c421874039841f03ce004c050825329020ca2201c3bd1dfe4d142cf800f00d21ca4a1583bd10221fa42cf800f0e421c9c40c8eff268a50bc20185190a2a03cc049835f0b4a07fc2638c810e3d0ef62cf800f0a8604dc39487210f2e0b9440a88290fd24124415859f00d250aa09bc3bd0b8a04da1dec5710f82436404c83bc8967167c034442f87460ae2203c5eb16750c3e56c832b09910ac61878258854b059c089859d0b4a4f6c1d08ca1054a2d343908406854b169408993db02ce16742d38dbb05620a94203c693181d0ac60898701074232842d293db02ce16742f985a91b76015439c9365021e101c1588259002610bc5968b53163a43045a7442f856e10ba203c6932161059e08985f30b3a16942d485a71b76101c38081671fa64f6c1d0882f19424cc457182a500aa422c8b6936515f2043c15882b700260964217c2050dde3bba0b3c1130be616940b3842f234a20a45a4442f82ce16742038701022617cc2d28b49105210bc25988db1cba132656091e9162512ce3f788ab0e71059e2038ad91b76169c2ce84b30e020cac3d2883f15822bbc8f488211626103462a8f190316059c9f58a5f2226402a259c2a52009101e08985a5080e2f8c5a644079f8e044c2ce85a51fa64f6c1d0882f248a2d746508ae316ae2b2c3908b8d16aa1dd454b41138b4a044c5a485a50b3a2cb42d2859d15c23f1c0898aaf163a101c312924510563dcc40a8811169e31d43d1878f22f1101e2d28b1d0b122a145248a070b3a169c6dd85cd1b1e24f44a18c5917fe39844b3869d0d4a19cc33881cb09662b241cf82a5080e2d2c5a68c650f4a33ac2518fcd0fa112ce2c48d8f18b2259c35281cb0d3a19c433989431a7a398449e8bff150a2924503838929ea011c26e90111696115c23684770992247425987a514de1f2447c8c608993018c425843b8f5a0b2a203cdbb17de176c01642a58e5e4bb211bcaf3154a2bc455f94f515f5044e7e385eb105e1fcc1cf8c930b52044c4e38739046e0a94340912a854b13246dd801304a6081498b82a50bba257c91c843b239d08de11b8ded080d044e2f58fc7105e13243f9839f1926044c39091968993026c0ec86832471044e39c85a50b3a16a42d381132236178426485670d821ae40ef8d5d0cca153c65386fca23716942ce85a91b7619a43408013056246e488d9160a37346e48e6cae7107e2bf28dccf1b28ed46a697e843b19f24b5a158c2b108360f2c93683c2a32f16742d2904ca257026c895517f907e2a928bcc1d1169545b6565931b16b10ca618a820505b60ca28b0cdbb252e3b8a89bc24f207d44ae26281130bc1447e5aa876316b1446e79b8ca7840e2abc5a68b2d163a2b846538ac8a097412c572510f93c236ea882d4f315b13f1e2d28b0a99ef24842c48cf71f8d41d658b9075160d1aae2fb86ab0fe5439e4488128a1b7195463a50d78b3e003a859caa10d8e42ca4d9c9b315bd284656b8af315f62afc5088af0a1672bfc5688df3156d) (ReplayFast.packedGroup 6 0x1024a0c46a7a77e177681a9111106910261e7836900224efc1e782870f0a005400887210b4a4ee49db866d21164fb49a18af11bd237c21e7c369050e004400a83cf1602519c76943cf8f0a1e1c3c4920f0b4a54dc3ad43698f0a00543b0836915da2b8c5c28adc86d31e14143801106d24ee4581941f07021f7c4db8b9f10423d4c3cf823925d10da63c280150ec200446b694aa850f1e1400a801121121e1c143859f02e21d841b48409079e2bb457185dd15ad0f3e3ed89c1198a26fc73089b9192e52ac5308b5d16062ce43d28ca317621f2455d832d071a30f48f183cf222d102655a8ae7071a37521b4c76106d22ccc5b592b90f8e2de21b4c6a70fb220c43b0836918a61034204837b073a422c9cb93ec88131d840ed8409089a0c5c1e691a28d4f1f6441887610f4a4ee43ed89bf1cc21f2c58b8821062e0e7420684088bbb28c44f78a6d09c31f6c68889b90ce2325c6518be4850f167c008942c802b167c2d3801500224fa42d285a7002a1e14008908902e2138457e8b3316d62d049a88a13152229544dc89b7192e32cc14344e19fb61e946b684e1171e2c0a270c7a502e21d8440084e113e629c457987db22ca26fc6888e610f921f2c743882089c31d843ff87a5228a1384298894e89c31e940b887611a8e13842edcf111fcd13865d987db137e39843e48ca3103e22fc4104287994645948a28a3303a73e2475f40159c220a1c290875103a6169400a42b3a2fe2a8a00ac01504a6176a0e9c2870ea214842cf8e11003a169c3c48e95002242243c387850ec2057c0e9867f0b4a4a3411c824f03fe4acc1598bf50df61c5427084e30d750ace39185950d7e1aec419860f25ea4ee49df8e5d0fb63d644db81bd173e0f340cd837102863902143c59f1c2200643c285a70f123a54008908902e21d842d2828705661d7c306863d0bb6026c2a9867d0c46364c38f92e9093e4ee49df93ed0fb64edc7ed89b9136e32d464b8d290fc620048b285d1035a48944e2883f07b222ba2edc01d25190ace70887b920ce0052143c2b3050d13ce27980148b8b4e3c41145a99da62bd22d3c5ad1a9216a4008908902be167c00787210c42169c3dc92a90ae916a63c48e952112167c2d2800f0e4216a431185210ea2209c7338f8f098218040ff80150df6074c51f45a98cfe19f430e85a7811a13ce94b8286898300741298d52802312cc008908902c6130433f867d0026187427993568983004433487870982208c206943b162913060088669104642240b1840d0b4e13043b091ca8b4f0f341e244f398aa4b545f944c18b4e1e14008908916ba2dc48008a6115da287c334817109e60e043ef89b9136e27046688b9f12da36cc2d486250c4e2a7450f83ad02e22c5c26082cd0865130657683810656545c1a780c9098116a6195869f0d3a2a1c2c09117059a394453344f38cd229840b8832b0702478c3ef8b17157626e44db89c119a22e7c4b6834d1b66032426086250d3e1a74543858114cd00462d3908902c61e1c3c287610b3e00447088c551c9a10341e6928b0b4a13cc2d48b1689e742240b18e111c9a066431185210f0a167c0088787251620cc0c883cd0b56169c3b090090d7a16542798e1327ca2c5c0de8b148b53208c99e8b730379169e84481630f0e47947268e108aaf0e4c8f6451983c2180c35d40ad80261ee405640cf832e3af432380e705aa033a28ac3fb1186204c0cb8c1312b60b8c5c9854f0f36420c32f450d87f604cc40944eb882e39d441244b18ba216d434f869d21a207342ab88a11d9612c2182c305257d13a66d98f1485a30b447b544c9870a26fc4db824117ae2e7c69492491b72041c3ea8ba11d1a39d472344c183b64672201c17d030a1a7a0d9c0551d720e6c2ff8e1b0366168c2ce811a87e717fc3fa43d183fe095a1dfc3bf07e62ee475e8810877f205432d88b6877b19b449e8c591d3a32cc4b38e8b1d8236cc35343b78656084c6e443a79842530439090550bfe31bc2608f9b063d0ca600e84c317810c1e3938e6919c50c0e2f28fc50fea0b761cf88348523433c37542278e26089a09bc59f026d08162ff81e7874600b209bc00f026e0e8c512800f0e5204dc1d1820503ce0e8c302802c83cf01a4050883514f6079a102c137001e2f8c00781372222028409b800f0e523e5403481e7992a51ac98781e70d8e1db459a83d1292d079e10280ab22b205168408b8f15f104de2d68136827b20bc64f41378b56003c050930f0e5201a40498fab049e2fbc38b87c1060e04dc09e8f5d073e360209ec00f0e523eac12787170f820c1c3cf8053052a0e7c62741378b4a003c3948093049e1c5c3cf8fab00d2143454f920c8143167c03480a101e71a2427640a181e60284325864117764d144158c7505be04dc1ca80a10c8220ac2cf800f193e50340348e5d211651dc57d8abf18d22b5a09bc453089606d47e540f38142192c3208bbb0b3e003c034814503ce03cca069345105631ac63a876105be10bc229813d242604da079c0a1177603cc200859f05210af658d8b3f167a349c5a142918b5616b48868221012503ce0508641028a167c007806928561ca471380f283cf0284320859f00d20e849e440a18b3e003c03480a103ce20a43028c210fe632fc1d087ae83cf16940f340ab81562bca102d07306662bcc57c8afb1a4e)) (q (ReplayFast.packedGroup 6 0x81c0818383052201941e68a1181920d7207ec0fd019a01962dc8065024d08de57c85b116ee2b5c50887210e521c9c11b8aef17df18144178f7694232be45088af519262bba508cbef181e1814577882f15ae2a9406b85cd0b6239740818ad706fe2bc45bb8c9f157e28444f1c0471f22278a607cbef15ae16c45778b771f2a20bc3fc8c21073e08da5f7cb7715de2f464178a4697732f243ea8daa9743081c7284b8da89233d25c1c59f15ed2de657b80e715dd2dde86b8af696e753f4aa64a9b81ce2bda54bc7d50e060dd253fc64726b6407a53dc761099e003c57780e7160636fc3b2872115fe5404aa64a6f8b1230fc3e98ddb05e22e2252fc7790422417a51fc5ef197a014439384bf0a0e167454d49fd9e72279e112809493bb1a0c08785e8938b1f7c4dc8c970c624ac463c45838b06526a4ddc67313f21a7a4d7c673244d266619880d1069d11ce7b386e50dc608342394961a4b226ec6a5494f8a9a1e62497c68f21a923e62c48b5c91df16c4674400b9956002a457c62916f122a600e92ec8eb716943ad423f847e02820b5d51d0141039e85e80a08127039c049416182c2024a0b2c1650125037e06f809281c7038c04940e181c2024a07bc16b0125031e06380928183030404940b38166024a00dc01b01ed05be00d816e803300640b7411b8032046a413c4bb0be217822e2d0891ddd0f3e2c884bb0a010da63c2801516a5082600a908902e21e1c3c28761079e045c1b4882704122d4c39785c51f2a2c2a2e2c5c5153e2c2a2e2cb2d0b8a1fb64178b0a8b8b1cbc2e2840d16160e7c0ef844d079a4a2c40089cf10de104484245c595c22abc5a68b3b163a1e944ee832b06fe2f34254857b1a7223ba104cb0b248a1b647ab88f90ffe08243f681110b891fb67ab8b4913a625b44e7894d1d3a49142da85d10ba622bc3f690d11a463aa40cf8481039a22a448a48f99eae3e62457cf57248a3e643ff88af1a222cca457cf57139e1fb474e8e911dad209e00a878516a61e1400a8369104e045c3b092450ffe27447308b0b073e37ac0c34827822e1cbc00a8c931615194ea8b8b388b472d3427dc70516750da608b872f0b461684049821f0df616fc4d6839f09f50ace570883f15ed061e5a681871691045e08b801518a62d320c3d0dd1639045e27d8015079e1e1c20686530566061c1b490b125163c6408b47ed93a625b434f8b4886d3061c1598653081a13ec1e78015211220bc0ef83690f121e1c9458f19089e3ed419291e706024f043af41878566194c20684fb079e00543c490890f0e1e143b087ed2516209c98e81870789209e35983248fdb10343f188272162077c791931d0fda0c9404e951b1df5209e3f183cd19f2064441384510fda42c48d486c30ad21af2413c317064a027404c8595104e1b0c8cf85eb0d21209ea7291a327711f8e41790b086d3523c57b42b38e5a194c20684fb079e005484487870f0a1d84aaf8369192617bc6f58dbb21161fbc21e8f1905662be21b4d55f22861cb42d78fb5090e024c06384450c0239e41b444458e5a27943f78445087a20bc77a465389f6194c39685fb0922557c2ce805122cd194e3c3908909f6194c00a87e28ca720bc32985f70fd3077c81047e396921f1e5a687050f7b167459d457d8afa1bea08bc40b08ca3ed2062c0c5022d1ebe07585ff02951e6e5f980948daf2a9c1c18ac08b5b0894aaa8f4f271a096204ac5a301290f3e1e784fa8b530adc1128f19271a108a1e7c3cf2a0a1e1caa791e50f1242247ea83951b8653541ae83050f7a20bc1e2840d13c236ec9c043cfa1120f3c7ea84fb802a2c2a090cdf7117a0e0c138812106e90f3e3c280150f0e1d841e7900d0fe22c2c955882f06ba0324a4992450ffe273c74e85b716590f3e1ca8b0a874f2c0c5a38ad51be62aea1b4cf57289d0c1622983050899005600a8369074e167c0f243a786d20a1c39083a7072a46421d3c28706d2167c2d687210b4a1e1400a90890f0e20d41d387ef0c1616ac049822527fa1bec2718f8f0f3e1d4427d8b0c86d316941e7802106d20a1c3c2801500221d842d4859f1c2250e41bd87df1372325c3ff9487270116a62cf9526879f0da400a80110b4a510c143801500221d841e78af90b5249a42cf8af28b531d041c38aa504fa2bba1e7c3cf070e0e1414380150fb610443b089b9136e325c5cf880119463b4c65c83cd0b521b5c3cd8be5006e00e47d8479b961a2ac40208aca8daf29d4532804114d116a64fb89e7008227aa1e7c761002a1f7c4dc8c97136e2e7c19984111da62e3c37c8f93197239d401b859f079e282c5448b2f08132e241f643cfa4d227fc53e8be486d31e1400a80111606528476942878b3e1e14008876106d20f3c1438b7116022bac59b840915710a1e3b08785002200541e782870e421b5c2d482b28e7318a46c742b3a772422c9f682b326862b5c6e380d7139e3a7443785bd1f4a39422d4c785002a0a1c1e782dd0b521bbe2d2860a8b531e1400a828705ba00443b083cf0dae17bc377950f047216a216ec02d05ba30822d4c5a90c524fd433685c48b531ffc4e78df70b52393c3368af5155a10441bf858c8b531ffc4e9896d139e17142d48ee71e511bbe14387210e36138c7098da08daf2be45718b5d15622cbc204c0d729dd0f3e1b482870f0a005400883cf0d4e) (ReplayFast.packedGroup 6 0x1e8c2cf8b4e8d57345c82287a327c62de43cf8a590d562b445a781371caa3e3c1158461125e2fd252ccb79208a0e543fa86930f4631a45b785ef0bf62d0c547876d0dae37844b346d78cda34b434f87c51d22273c6e346ab96f2345c82283950fea1e8c6348b6f152a285c52c87ab0f5a26d402386ab1a7a248c4cf86ef12d62f743368b4f1686323c36b46ef86361df442946d78d261bba355c7a31f5a26d45bc93e30f3e245c26e44ef8bee20a43f9865109de457436b86aa96f32de4634c0a119012de63d18b7897df03249da4b79a7c61c846409047261e31a43948b6f0f5a1eac6488b590b3e2a3c5bc8ab717de2c4a5bcc06902422c945688a95142e296481d81d388f63a6c318863303a6273c6ef8b7914be36520e9c3ed228a074c5c44c9199024f8c390904716de31a459286931922167c89a4c9593a2274c730896d10a60c6c5ee4c919d36167c59a4c818f462d3a637c5f7235931a639393e289cb26fc5eb8b8f09c91216414848498cb0f4c78f4c618e421bd262fc5e50bd631762d28d3098ab1e8c4bd4a4b8726292a5c6cf3b078d196e06e800518b91726248872d0bf6142c28385671719100675e84011d7a08b41b08ebd045a196c4ad85c90df9313e11c89bc987b422c3e1c069024117160ab8b6e8b5b36ec11282b70b5a3cdc2e287c29843215c5a64c139f820482607c49f18bd1b5e94285cb0276442234bc6d70d2d28ae515911901824b048fa48ab801a22aa5f3cef11669109e18f8be7013a026412984270bae11847da4be79f3a0c7a5dac1d9089a11441fb832496f72abc06b8b2c96f3377c74e86e30b7203348d54b7785ea24b24d0d17b13412a6e20e8169078929ee845812086b30cd41ac494796f636ea3b5c7730ed6556a472c67723f9238e1128dba90eb365425182150dd5129667e87b5094911ce03085390a6211cc801948c8bff0f6478688008afb27e40e744c38e4a0082205c7db193248f2142c38106561be2131c32b07020f6c71a8d90846f2bbc0908b0107020e1c3a08ad7003e2a920f6c6df236d068e4148a4682432bbc0908af316ee068c3938af10e422bec23d82370b6a250c5e78bb503da2be474d8b7883db2ddc0d187210e4e048457989431d3a273c62c89671a7a2bc457d847b0e522afc11b85891bf640445528be70cda2c0c9ed8af483472bbc0d1840b1911068e0908af30bfe2a941428af527f608dc5bb870114e228d456b8e5d01ae0dfc6c7893d128e2e7c694889718f6246c7448d05024e068c72881ed1c8e098c0fd440b8bfe0a149fd8af515de04845798237105620bc5818af91b36252c64b8de917cd0a1657785ff16ee0a14047c5ef20ba12fc417808f00a20ca61cf802c850b0a1457d8aef0bfe2a940908af3046e2bc41948ad701ae53d47408abf1d3a0e7c4e78a0117ce2c0a194c12115e608dc66a8e9b16050a1657785ff16ee324c57c8a9b15e216241428b0319aa3cb4194840a850b2ddc2ff8aef19262a6c090887516ee130c38a879f15de238c1cf85ff19262a6c57c8af10b122a940908af3046e2b5c72e80d706fe2084679840d079a0a1437d86f70a9a15f2142c207050a394422488e5038e38f2261caef16ee238c2ff8c9315361fec5788aa502422bcc2618bf5040e08ac56b8e5110de2bdc4e78a7b2955238e5778c9315f22ddc2ff8a9b15e216240908af3154a08dc4f98a71157e0ca4023840b067a3fc45e0849f09ba248469e8c9712d6459440187ff0d4a072c93d440b96ee04845fa82070bfe2a945788abf008e2bcc56b840b1ca207fc471871b170734f483e4a9b9bd615ac1cf805092f337a44b345ff8bfe2c0c7008aee8bff2bbc2ff8afb02422bcc11b8b7722223a6c57845ff82422bcc11b8b7715de3e5488883a115f22bc4650858915ea096e6f489671a5904865778a9b16ee0484390825b096b17dc648425b824217fc5bb8721096a167412d41218bfe12d45bb8121073e1ca401685f70bca096a090cafb096a2afc6f28e5d0bfe2a9425a8ad707122c0c3ba823716ee27cc5388a350ffe33ec4e783d907b6377c43786eb0dca0d3c0658121235608e46ca852f08f22134578879f0c3f1c9c38b45ff96ee17fc8888aee8bff2bc45bb8205157e12d456b837d1cba17fc11b89f314e228d45778f85074241ec4158c8b15f22c0c57d8de51b7e16244268be719f61eac3d689cf07b20f6c6ef8df720061be430f44b596ee12d410281e3036515ce8bd85ca896b12d41ca8aee896b2a945c1857315de2ddc51382b9157e1fcc2f28af51cee0e0c57c866d096a3dfca26457396ee289c5788b8315f2162455282370ae62afc39491bf0bca2bd4696866d12d225347a289790dd115ce5c18aa5070609745bb8a2715e22be42c4823715de20ac25a8721191e50e45d18af5093e34b43368572896b2bc40238af90b1208dc5bb870114e228d45818dbf17ce21344e789d3192e1eb4448896d25f212d4696881d19ed2e0e2fb91ad15dd2de631b8b02918717ec7c14237846e2e0c579425b95ea2be43748b770f3e1c5438b849f0472096a117c1ff045d08de2d882370d262de49a1423796ee2be411b88c30e4e18044318aee918708dc57c862515de20bc60788c31605303e5788af915de20bc5bb8237072a39dc57d847b222a2afca458aa5008e46bc57a8dbf15f62afc55285b12232)))) (q (q (q (ReplayFast.packedGroup 6 0x21a387cc9724b201ec03c805711ee33441e9832d071610441a68d4b1a2a03440ac8eab113e232c16246b7905a3dfa332c07500e21992345c46d13ad197650e80128c0f03dc1e44343868616da2eece6b1b7516be1c98bd28b5317f452544e781f60dd2266c46d1cb1118e64b923c88671f6c62087d287df1bd46d8879886731c8c01042538d960ce44d442038f0a306438591011022118c3988d5c83d3084c1c5843312820b248d5804a83c705f40c0812a815b0b840ca807680df075c03684e7106a02b4037905d099901be0eb806d00de1c9c805406f83ae01b480580ad09ce3d5c0eb8f0700de3d5c2d78d350e2a1c5c25c80c704aa532415a83ef176d02b60eb84e7106a01b400780690e4e078c82e841f06aa1e7c1f98e110e2e0314101825325521d64056851d0c4218743ce81c500e207a2273c4e700da078c51f805103ae1c9c52386010b521e7c1f987170bae01a4708841f018a094c95480ad1a36188430e850b0d6e07122ebc1d7161516a60eb83568b4f30845af456b8efe35cc8b944e780da138e00784cc888b215c5a941d797be01b40eb8727001e1334104c3fb10563c7474b846683af01b466a83951bfe075c3fa86070412003ca6887551eae3f0c6e6894b18b223bca27953117dd082603683950fea181c6ff82090f3e1c5c6008a2a8413207c1aa8f5683af0fcc1aa844480df0fcc40f406d8e5a01bc0a5806d072a37ac0eb8209046a3d5c47342358c02218a104c06f00da0e546f581d70296138a0ebc14b036b0fcc1aa406d80de06d411a814b00da0144037820903ae138e5e8844587e630e2104c14b15c20cac7388ac923d22d3a0a5c06f022e052c0dac00f00d206d4090414b80de052c08bc72d072a50e410481170dee1bd4116848f090e4aac4f3807684131cb41ca943919162f0425c84e314b2471a0a5c14b00de444411a872d011e06d409087f70b5e42247da8bc1090e138c0b087ef19163b6422241b5a11615c4523414b8e5a045c3fb406f829601bc11a872d15b20e9441f812100d206d43fb82091cee54a441a41b5846a052c03783a5036a1804645868a8297052c1f9835796160d560348b8f0241075e3968be8836b20d46438f5720a1052e396823500de01440a581d7106a15ac3f787f1097a19747b481210b5e2f0425c84e306ae031c37a86fb21120d54a6483c5033606d405644bd802a455c70841d78296075c25e84e729023e3a273c72d044a1bdc2d384bf0b5d12f67088b0a86af0d5c07290890ded075e396806f00a21804135814b23ca16a45e084b9018e075a135c593091e142a0ebd1e529920f1412a840d1cd23fda0a5c1170e5a1bdc37a822d044a052c2478077090e4d548a091e502c20f120a5c00f1c3a4ca2037c2350e5a01b403781e3022e003c37b86f5091e121caa784c129fa183404e8e1c80df08d4036872d14321774037859104d6203425e87b90af101be50c8235187a01b4396814b1cce3ecc60980690b5e3874037825482972864396823500da30f42ee85d70972181c3dd801303ae304c03485af01823ed478584e70295175e5e0871b1f1e175c38790670b5d30f6036872d190e20d486984bf13ba1ee496d4a19846a01b43968117001e1fde37b86f513b6123c24384c0846b1cb464c8c3d046a329c50c87f7074a37aa50cc72d193230f46538a1916922cec41d8b4e8fef133c3fb4ca7a8ea1e144ed86f51e121d7211acca7143230f4396882b101e1c2c643840d07e608d2643c72d190d329e64c8121211628663968a18987b32640b58c3c99331cb40578c99284a0282650c3f3241932663968cd50e5a02bc0798c91a8ea1e14a7e86f51c3a123c243809d0c1a1302634cf1901292f7625981208b5b11b488045578be60e84645855700e616b2357c6af024129663c390892556279e07293a28d5f0f4c67946a7856e0252348c1bb003115c6417908a89831d643ae85710a490c3e04e80990d2101b6aaf806d0b6253ec34581e316160b760348c1280db1cb416e86a71f2a2c1c51083a30c0e1cb47ca84910d5e1cb44f3883f024233d47da86fb0b3a367c100830f084601b42608b1093cf1abc56c46a78b922cba16ec6930b922cb430387d9001e01a40f182dd0d4d1fde050901b01422c747d187f68f8720bc64e45c9885a1724aaf88348d57279c37d45c9885a288441a839f00a217221f9cb790d561f0c54783f3074241123e1c7a30b622f746348b430d561f0c648833d14b251da648cb7929f24252634c7a30b621aac6348b6f27c62de43cf85f321a626d48228f9507421db46458e9b208d2f765ee85a519012f7635587a316861f0cab28137169d1f0e2d886ab0f4631a45b78b790c0e18144da90810eda162474d8d2d12f2411a355cb790f461aac5ac87c32922411252cc06919011f0e3e18a8f0f461aac5ac8d1718d22dbc84a80d7169e01a4090904514b24c3c09b926507122b4252cc82f193a51da3e1c7a30d562d645bc84b520891aae3d18c6916de1eac3d686930d5642543e1896912ce248c64b8f011b9629645ee87ff0c5a34bcab04bdd8f4631a45b793e30f3e1d8452d87c518c23e3c898846d093e135c4da4a5996de1db45a7806928111f0e3d18c6916de1aac84a8d170d261eac3d68a59151e1db406b89af06560dfc67987c307b60f643bd95608f8749943e18b4e94b3) (ReplayFast.packedGroup 6 0x9744ed814b040e1c2c54e81f7014e02a44608a9918c23ecc3b087170aea1e7c3dd808d0f9e267464b80dd100229c41e6840e8297081c37988c115320974542875d0b3e052c9e0470b83ee225c54694750e16081c53a882b1532226453688c1871622763ee8c3520f1226654289711269225e44b88991531225e36c825d014e02a444b83850fba26fc7308ca50fa639bc3b088c91025225e1c28a75105a2a2436c825d014e02a43ee89bf13823984652896d0fa639bc3b088c910321894a5c41f783ee225c54c41f7870a07da44bc897113329d40738a84912f07dc02c805b00f201ec03e8057113a556c0538a9d112e2a241c28a990e4e29e43ba8853133a325c5428dc7218d225e54e81f71132016402d807900f601f402b889d2ab607dc1bd80a701521c9c3ba87d3133e248c2f190290fe5178e53c85f7297d07de0fb8a990e4e29e402c805b00f201ec03e8057113a556c12e85e31cde230445e8c1f133e282423d8a7d112e248454e45e383ee2a643938a7900b2016c03c807b00fa015c44e955b014e028c05485e3047209cc46088bd183e267c504847b14fa24848388a9c92434a8453a45e383ee2a643938a79014602a42f188c1117a307c4cf84dd093e1c7c488c79f1fcd178e0fb8a9900b2016c03c807b00fa015c44e955b04ba178c83c48ef90520f0244bc0a7015241c22f1c727040e178c370c35f072a29d22f1ca79014e028c05280a90192225c50484dd08f61b8424f8a7d0e3e06cc3cf8a650f9a178c09548978192028c05289211252316444b812b14ca03b47cf8a7c83ef1f744df8ca500b2016c03c807b00fa015c44e955b04ba39bc83c820703ee0d8405380a914ea0fec36e8a9c83ef032483c80a3113a0974737805900b601e403d807d00ae556c05287e11372270462c8cc5025629940768a7d03ee232e05380a9086523261fd8a74913b1c843918a79113a2a6405380a301521f844df8e61194a34f483c84df040e11b476886fc913b1c8444cc3851531218e3ef8c3709b91fde410881f035e1fdc5248a85170d1fde33a8b3a8fdf42ec18e46ff8f96461c8c4465b864601da19fc33f0fbd134e41487f087731bdc162c21f012905660a4814d0c060152040c1590b62325c1e9880324b214e46e582fd19a20cf41dc82c5004e134c12e838b2116020483b44d387720b1464b92590eea0f4c4018dcb1e6223dc26943b9875a0cf464b80dd24b21d843ba83d3100605642d885391b963cc417e88f719a20cb450d8b5116c64efc26186f7040e3a7c1a88183109226ac44288cd0fdd056664b82fd01ba196c50d8b3707da231444c923d07a6496447b8cd1065a000c1dc815906a1196e64b92590eea372c1e98f31100623dc162800309a70ee40bc92030dfe07bc26988c88773009c64b925907a6200c29c82fd065a021c75542c5992e0f4c40192590a72372c79882fd11ee33441968e9f06a20e340128183109226ac44f8885119a196c0acc0d11d5605642098415058a0ee20accd4b1a2a056416246ff87a60cb41da920305ea22ea167ca5d14362e2a043c2cf25a2021a181c39f1359037618186ff105e03742fb87f3073e20fa37fc0dd060617dc6688c9724b21dd43b08b0f0dfe0dec4d6883e8dff0cf460282070dee1cbc7e04303992e50dc06e9125192e0f4c40192590a721d8406e85b105fa3344196830314162d546e580070e5e2faa181c6ff0ff603743fb80070e5e0c0c2cf85a28fef2d7c3d283ad28791bfe3fd80dd0dfe1fdc4988007060646823fbc0dd07a6334464b92590ec21c8437b82071d3e0cb41a88025100618bc29c85b105fa23dc7988dcb22a2212446288850fdf0dfc32d46ff992e49643b08cd107a62d5439086f71d5a081c558837f1d3d03766688c9707a60cb419e83ad0dfe003c3f787f701ba218c4888b551e6249645ac876118c2553410394fd06a24f04aaf8bd881bb1fdc37f8c97165e50dc64b83d3100649643b08f010c5a27fc00782fd19a20cb419e83ad16621c8437b82071d3e0d446e585ab27da212410f888501660dfc06e47f78fde1bfc007833d105e1fdc4318b3117a2327c3908c93084d218e64b94368fef325ca1b87ef105e1bfc0078cd10fee39dc19e88630e524dd2431c82f1cee3e546328ab28fef0f4c196837b073e0e84602834d0fee081c06b8ab30e421bec5e888628fdf1bfc64b87fb067a0eb483a9437001e1c046688c9707a60eb45878fd124b23cc43b08b1318c21bdc10394fd1d3e4f041bd95288dff2c2c64b86ff0fde3f92431cbf5003a3caa3fbc3d3065a0d34602833d145e3f3c61847ef905e334464b87ef074239dca1b8b4a8fdf2cb41e9832d155e2dec6bb834d15920dec15c470f98ca2aba37fc7fb248a38a20acc08502b10bf617e8a848dbb1dd421942fda18e325c71485b119a218a45448a850dba2a6400786ff01ae299430282fd151a559441f42fd99a2325c19e82fd14d20df451742fd8e523e543ba82fc8dff16c4007807d00f601e402d805700b20f4c196834d06a20dec6328a650c0a322caad821314d21ca47ca8a748dbb1c3c534832d07a6325c92c87610fb22a146688c591d561fbc0688351040e1b7454684c31f7e1bfa3f7c32d1d56325c92c807b00f2015c47b87ef113a23240ac82c524051fbe1968eab00b233441e988b1010e0e0474f40878dba)) (q (ReplayFast.packedGroup 6 0x1c320aec70121ad04ae48f81179a52458a07bc59f1491039639184bf0e361bec0ff8dba81530cd4aae40a780ae34a42e981051966208c6d9836b1ab502967278ae281470adc157816502ba146c03b408d8e2a3de48858a3680fb110414a8297049e49ba03dc69b0cd61d6203cc6fb08c22fd202dcdfb163901663188f6280af2a140728a9921ae023453480e515321ca407b81171502028c53683991bae015c54488350cda339c2068ddd103e2a543cf841114e21c541f28f4f08d203041ae405781ca2a640468a69014629b43948c57022e03dc54e80a700fa01ec03c805b00ae02a402c86050c0217dc2cb955b0eea178ca3687d28147045c54080f7153a023453480e515321ca405180a514ea0e7c0958205096a00b4532840f02060dfc8738968825729d408b8a8101ee2a740468a6901ca2a643948a7d150a01a453883d308222f146958a651f2a2a2208bc0e515320234534811715121ca46498a74822f03dc54e808d14d2039454c87290d2629d41cf8c8f14fa18a408b840f0be617bc4b4896714ca29e44378c971b8e1d8474d8a8d21aa1bdc5d08a6c822f039454c808d14d20ca453a40f7811a29a40728a990e5203dc5008a7481ef023453480e515320e7c53a40e583ee016402d807900f601f402b81172ab61f744e0896d136e2e7c4df8e61014e02a42ed87d30ec21d8c3ba8a95153a08cc5488a7503ee04ac11c8c8314e21e7c3ac875701ca03dc40e86371f0103de0fb812b0472320c53883eb011a29a41278823078a03dc31b8dbb1ead0396157812b011a29a4127823903ee103418583710a3e203428b832b050201dc53680e5182d08ce2ed879f02561c042ba4117825607dc119811704fa2a543ee89bf1cc23f9c3cf85759c161d6213ec07900f6016403e805700b6045c519812b0472029c05487a113ea2eba08bc11703ee023453482330fba26fc69e87252432282208bc08d14d208cc8cd8a6d03ee028c052913114fa045c5328d8b01ae332208bc08d14d208cc8cd8a6d065604ac127823903ee36ec540811704fa2a244db8b9f06ea03e45bf8a7484671d84465412b8dba4a44095857514f207dc0468a69014602a453e82330fbe2a344df8b8325b104ae03c807b00b201f402b805b025628ca36ec57514f207dc03e807b00f2016c02b80590b9a1b745198c1d29691b762ba8a7903ee028c0548863093e1b7438f45758aea1b763cf85da8b571d8c8814575811a29a40958a910e561c5a261c04f073a07845bf8e5b038206fc4d083230dd904ae0fb812a82c3058403b41178cda045a17ec08118ed09f60fb87de84df08746dd423383ee028c054847b11261f820fbca7503ee2a240468a69014a02a41198a9d07020e1c5368a6507f6176c3d187a5152a2a4402088190c4a38fc3ed4233846602345348575151a08ac1bd835b255615d454687d9011a29a405380a908662a143b284c31a322a52119c38114d9045e05280a9022d07de1c0838714da299453a808d14d201f403d807900b6015c02c85db0f461e9454a8a910c6e09f454e919b0aea556a0a5d25d043a025208bce050d4502360468a99070a045a095c7a521fe3f9a08bc08d153230bc08b408d811a435c542411780f201ec02c807d00ae016c04693c71465023602c807d00b601ec02b8079011a558405380a9022e081c095955b0d8e1d8c3728ccb233104ae08b8207011a029c05180a9025629e40a58a990e420fcc0fb826f04721c6c24f8e5f1fcd052e08b8207029507de42a8fe68257045c103825d025601b454c814b8fb626fc652838520f104ae2cf8a84822f045c536812b15320e2c02c807d00b601ec02b8079011a558405380a3015207dc0a5872314f21f744df8e61194a34f4139823909ba282424f846d0dfa1d843e6879f0e3d07de1c5805900fa016c03d805700f20234ab08233029701f403d807900b6015c02c955b20da3394631412b82562a7404680a1150904ae046811714da016403e805b00f6015c03c95610256023405380a907e61f3c4ce82fd029629c2095c07d00f601e402d80570ec244f43b54117822e2a6437081171532023409583f31fcd04ae0fb8a650192028c052899f11220e0c09541f7811a045c54c805900fa016c03d805700f2558405380a9073628940768a7914fa0fcc3e8899f1bbe358c546872123bd045e08b8a9d00b201f402d807b00ae01e40469561014e02a43b28432822f07dc08b80c9014602943ed89c1198a04ac53288c906b60e4c53a41f786f623241ad4117822e2a748f78a74822f045c532838f011a1f7c4dc8c9700b201f402d807b00ae01e4ab0946106c1045e53a839306bd02363858a9d04ba07dc0468a75022e2a6405380a30fb626fc7308ca512221c5c11c838504e515d605380a90db9045e05380a9072a52443fa840f12d225ac4918e610fa61d843ba8a8d022e31842368a08881f2a247c094b90cda317c5404233814e02a444e87dd040e26fc37b8e611da103de78c85ab01ed02363858a9d014e01f403d807900b6015c0548059011a556c3ba87d314da02344cf88bd06fa41b2046c08d03ee1bdc00a8a84829712cc542408d94da097403e807b00f2016c02b8059040e276c0a5955b046637b40ff870b153a07dc05380a90eea230454c87170aea1e7c3dd87cd011a267406e8a75081e29c20a5ca7514da) (ReplayFast.packedGroup 6 0x8ce02b8035003e00dc07b87dd136e34a44df8e6107f6133c119862510321d8484d84190f4608d45658b3d19661bfc3e489370a62162a11ac7a3239108ce01b80f70fba26e462c83930466032460b42339af639fc41d8b2a825700d46d98e8b1319046607b8037003e04641fb8dbd07ee0e4c7ba812b05a60b6c1b180bf01924914119411981ee3d5c01b801f02323dd409583e5064a106c35941198bfa03b445a811925ea12342e5854f0a8250fca26412b9eae0e4c09583fb1eea416460b80c901d208d4139c625046508d640c895b10463db487a42339af62cb2095c7d910623b4c411840d08960f9457b4119872617f407688b51b7a0d7c60b92f50c1a12342e58663289903de01b801f03c2046403f823500ea164c11985190cd20c3c19280f707261f7409583e524661122119c07f046a046401b833d0c4a193c3ee89b90256325c1d6823316a508c602b8cab046108ce3ff8b2d0466364203fc82d00fd08d69558dbd02321a4c01b801f099e0e4c3ee812b23da2cec01a80570fba26dc4df8e611372325c62c8ec1165a32ac6598ac916a62d2c4e29205244a1dd45c489371b2a07de2c59146825726dc4dc8c9718b22cec5968b9f195632cc57b803500ae3b0419991c308122d4a08cc60303c2046409592ab23ba167c3498037003e133c3ee89b7173e08d40fb8ec104b725bc37c423583c204643018235099e007c01b86930b3e04ac95591dd04b6004c2c886bb0c4a1f744dc8c9718b20e4c8f68281019209cc2db8b3885030d8c0a68f6d26020f22139ce950c4a1ffc3b0941714b5096e955819d153607de01a80570fba26dc4df8e611372325c62c825b16062bd44f98abf15e6489465989c510962e1c49d858b240a07da12dc057006a2e7c47b839306663e4c8e1841119060a045c742358c06078408c812b2556477401b83930132396c02281e10c0604ac2cf8693003e133c02b803507264aac11a82e90fba26dc5cf89b911ee0cf412d827306663e4c6418411171e1be4140c0f919720534433808b01d2227c46689a900ee07e415f90ab04fb0ecc1dd8177034909ce02b803505d21f744db89bf1cc226e464b8b0315ea2afc5798ec119662714425893b0b1609c4410909b0f3e2bfc139844926fa1d843ff88010866061418d8fa884e70c5c1808ece84e3103440e888f0891096e769825b104504663ec86690cfa19fc0098271023218dc7698b0307ca106ca104271872619f433f80130c06078472d80450cd200dc00f87d90fba26e464b8ed3103e208c3cf825b079a4aac1f288011b7e513419c827a84b710343ee89bf194a08d42248af5157e0c5c041836f04e508d620d83c306021122119c0570fbe26e462c8d47138a08c68ec927a83ef45245d9407f87f6007c1c981e100fd00de1c2803682bb256c878412b8b2618fc35d41278726238c1ad40f783c216742d481c117f901fe409803b88a60b7c791403993ba17a49699160806f007c1c9803900762b3407b803715aa0d6c6b282070442049c5dd924d00fd00de01d80371a82007c5669215006a015c5668ac9192e1fec56289eb099e18cc31886290b4a2b1c73287db100226fc4db8e611a5232cc472922510962e1c49d922b176503de01c839301ee0d72093c01f159103de070801f00762b3401c839306b6081c7b6823115922ea403fc0b115a100ee00f803907260d6c1128e11159100e601b80392556007c1fd8ad5079a1f646b6848f158a200440187610c4a18a456491c715960ce40f085930c064ebc35d85010cf6354201cc01f07f62b541e68acd0fb626e464b8e65100100de00f902c806b03dc03f8a39148226fc69e815d14aa049c51689b71a52403c08b8a3d006a29445cf8036806b00d401d908e806f00dc01c8fb1146a049c516812b18a208ca03fc07f061504ae0938a2d00fe297401c80371f620e0451a8c511461049e03f8a5d070a01fc52e87dd006a00e44df8ca504e2270466289b7173e00dc7d8891b1462081c51a8a3907ca00d401b836120b20ca208bc72b097e251a03fc1f700fe34a4807407f82ba295408b8a3d0e4e00d401b888d147201fc54f8235096a3e545168a31148228a41be8d5880ff293451c815d14aa045c51e872700fe28c41ca8c89144e04ac520407f83ee2914526866d1472057452a8117147a1c9c01d81270ba2254c479807f081e280203fc057148224f40fb8a45204a19b44b289c900fe276401d8a610c520bdc78987391a5a200c34f852f05a104ae0fb8a45007628e44b2882b14c218a478986e90f8a34b2093c1f7148a2934336815d14aa045c51e8727007200ec7568f2f1451045e07b81f7148a00d401d8a41024e045c514815d14aa1c8451c83a11f2a29342c4815d14aa1c8452081f7148a2804530862904b5045e26781f702ba295408e811706f604ac6458e7704fa182a095c28114a1045e0fb8a451482133c01a803b1472045c093c12b14a1045e08e8a4103ee29140ae8a550e42045c51883952922182c6454117806a00dc06b8127022e2232140c1f7148a290401a803b025711ec09584da811f1c9c888808e83ef1694524415d82ba291414081f6881f0dec4a841f783ee2972194c0c9024e28a2185c7db14b90a063808615149109f64178a3882bb0574524423392a228c20aec15d14ba00dc01d8cb483ef00e401d87a51736))) (q (q (ReplayFast.packedGroup 6 0x74a2a7c03500ae32522a5c03500ae29ba270c03500ae13822a3c057006a160a1dec0350779132601a80570991128e02b84a2839300d40e44541806a015c5f2443f806a015c21f4241806a015c120451f806a015c8c144ab80ae12aa28dc057006a300a281c05728bd140602b8fe889cb00d402b902a87db015c1f644db80ae30b2025c0570095050601a8057028100be02b802e89b3015c8fd44b780ae00d4422433b80ae00d419d4475806a46aa233c03500ae4b92230c03500ae1ec222dc03500ae3fca223c05724f5103e02b91ba881300d402b8a7687a300d445f43cf80ae1d0a1ddc05722a10ed602b8a7286d7015c857435f806a3d9a19cc03500ae415a19bc05721c50ca601a805721910c9601a8a66862b00d402b888a861700d488b4301806a015c7b742f7806a20f216dc03510810a0601a8baa84e300d402b8b8684db00d402b8e46846b015c01a8b8883d700d402b884a838700d402b8866811700d402b808a82bb015c424412d80ae26aa031c05700c504ae02b8864824f015c5d9411980ae3652072c05717a901fe1998b00806f18947034033844a1a1200ccb8f15ed004600880330be203944ee807f006e00641e692ab07ca164c08c85e9281603e431287dd1b2226dc5818b9f1f25046625f81188033004401980e5097e277400c81198d02004c334936b1b75006625f89dd0b4a0e4c0f0801f0bd2049c6dd835b1aca088400c8f6d24960f2438f812b23ce4b4c0ae40e5802216941c98011006601fc0f0859d0be200dc00f87d901ca0f9408c86250cca049c39b8df5025a47041928449081a107441080130f3e0f3c68d8756825b1f6417b41198066004407283e503c217c4096859302321aea096c03300fe00441c980e507ca078401b91ed0fba26fc73081190a3215ec096827110423ff462985a6825b0f941c98823081a08d46b583c2823319a4341868111ce208c00982b51b0d03967f28af6806700442ce803700660a0407283cd248a36445a940e585b601cc14080330022173401b801f072604746dd835b044a080409681c303aa039400c849f097e0f2408c41c38fb220c4182412d9b7607fc10085cd023a1f64136812d03862852096c1eb02590bde9ae930f1c3109b66dd81eb0b9a04740ea812d80320f24346856f0aee09b43af812c85b700441c98dbb06b6088497a42818b4a004211ad2ad00ed04b63ee89b7173e26fc5eb89b90172481a08cc057006a1f744dc89b7173e04641998b8f1da6104405c86f90ac600147b7411995fa2bec51d8abe8173015c01a88f706662e3c76984111f26470c37c85631ede022c05c88cd1d563b1c1dd82c3215503962f885e1025a0d72019c0110b4a00cc1fd80110be2007c1c987d9182e0d6c09c812d01ca027425d8827243a3d442b485770a061bc408c40e580660e4c60b812d07f60d6c0ea81db003e00442ce85f1006e1a3400985e108ce127c25f84b7086e111c1e880e1044a080490583150fba1e7c272403380660392095c09d26b23382019c01f072600cc40482330ec200441fd80370fb2305c1ad80e905c6256c97a924b0a9a15240958281097e08d438f4281840e3a843ee89b9199645aa072c01f002216741fd83930fb2206460b835b01d2197c03a85470a96150409580e5040e004400f87d926520a0425b80e1044a31b2140c5f10a02238c39b40e587f6007c1c980e5097e492c7b6871f0eba08d68f3815d9d4e1122095c5f1013a12ec90e85010a0604bc413857711c6046638f873680670fec791803b006503de070835c802304642cf811901ee00dc1c9811d099e05743ef89b9136e3164008812b27ea1db411a8881050220ec597428180ae00d45cf91c31d8234a441c8cb319561b54366884b1c8e247416d8840846b1db49fa8d2919660a04597823516b90a063368ce706d6174a11ac057006a0cdc19a8ec1023a0cf465586332136105c1b58b89170e175443f80db12ad04ae3ef89c112da26e464b8cc3025608d41998281079a0f944018b0280231f7c4e0896d1372325c66184cf00220f3495583e50a3a0bdc095880319de08d217bc7df137223dc31293430666104476983b50cd2055431140118fbe27044b68cc300222cac597812b0cda34ac9a195311c2100461408a110fb24fd43ef89b719663b044dc8c59195634a426785b908da14d417b833326862a6c18583010672004437a430b85d2105c00988210a421e7c5f98e108603015c01a8337066a391c5c380a912ae11d454942f780ae00d43ef89b719663b044dc8c59195634a45cf91c31072409c5c4884b170e242c48e84811ece1b1416dc10509b10b460bd84b085031f7c4dc8c5917a508d601a80570fbe26dc5cf89b9192e316437c91c3046a2cf45ae8a0b1966271440187ff240a4c1a11ac057006a1f7c4db8b9f23861be44e0896d1372413c5c4890b046a2d1c9348c590b6a46f48138537090108d602b80350fbe26dc5cf91c30df227044b6904f1712242c4dc8c59107234b465585b50cda116c8ed80a7090104ae5958b2f16723b04336812a82bb00dc07b811907f61f744dc8c5902ba3df4119862510122eec11a927f07f616ba11ad059055e08845d4860684670fec6b2924c82bb00d401b811901ee1f744db8d2907f60e4c1198b43142e38c45ac8d2b020e19b457f9059182e03a40ae80a716c1) (ReplayFast.packedGroup 6 0x167459d81130d262c2c1cf8a271eae014c11386e904721e7c48b8f2e82e7167459d870502272d243f681a680b7016c596811302e62d240d3c5f7034e1fca0b9c1730e522d3402d8b2d02262c2c1cf8c8d09f505ce08981a70fe1044e0b9805b165a04d45a6872902262d2425a8b0a8227016c5968135169a1ca408989d312da1a4c585839f054a323c7ab8dfa854b1f6458e8d011dc105ce80d8b5280b7016c55781732a6e2c720b9c173054a16c404f8ea2854b406c02d8aaf2a6e2c740b98b49013e2d2c21791a7169a316c59d417380b62abc3028173105246920b9c05b155e18141d1809f16962d4c42b802d1699016e0b98ae107320a945a9805b169220a42698e2b0fe61f9c203405b82e62b841528b5300b62f6c585405b82e62b841528b530732027c5a58b4d0d8a016c59d8ee5163a1e942888fea80b7016c34985cd1ead016e5a6817315c20a945a9809f1696016c59d8c5b163a38ac415947c80b72d34283896902e62b841cc8ee500b5141e1528b53013e2d2c0b98ae10732377c2838b3b1dca2c7423d8d750a231d847a48b0a8a0f25346e642a582e62b841528b1d197a17bc59d86011692027c5a58f570eea33043ff4135813e04d2152c09f1d362d2a0b9cb0b013e2d2c06b82a5163a3a04283817316a5141e04f8b4b01ae0a9458e8e8112862f3c6b18b4f0fb220ac31b8c9f031a2d347f18120854b1ccc1528b5316160e7c50042a582e6363a0d3c39f161505ce74e89cf0227027c6088b4a813f027c585882b105e2d4c5a48113165a49140b981a7073e314457082a52abe3b945578b3b1eae363c40f8c5912ce1b5a152cb0b02e6069c62882a48a0b04649128234834f05cc04f8b0b105620bc089924516922d4c0368b1d0a0e1624288853b0a0a2d3c1f981a68a772c2c089806d054b0a94283451182262c2c0368507072a0a92282c557221d05ce04f8b0b0a0a15d40b983951bd620ac397822b27a2014c14b95210646395486a8cb1129d05ce04f8b0b105e2d242df86730ce2044c5968505072a15d46f58b1d0b120484415924516a6281c5648ca30a8208d413889cf13a227244e988fd1d3a398447a896d0d4a1444377811907ae05cc76345119cc216243bd847108ee14ec5d285108b7f3b4c0904575813e2c2c41781131eae141c0eb872d24aa08ac955881f1a320fca283c09f161620bc7ab882b022649145968b4916a62c742d18dfb0e4225e2282c121013e2c2c4178b490a0a34ac59d45058a0a2b840908507013e1f8c5854507813e2c2c4158b53105e044c9228e29139e21bc59693d10e1d141639782b28227027c585882f1692044c39087c68227027c28287eb022650e404a4113813e2c2c4178b491056172428285e50b461bb404f8b0b105620bc5a485c90a0a17942d18113063d141604f8b0b105e2d2418187f5072a10c421e82b318d210b65a7883b0f7909566d886f50a1609546b4879884ab1bd428585070f0e218211ec9db0479027e04f8b0a822716fc7d9409f813e2d3464e8ac90fb210b458e81131f0a2abc12a839518de32345a48b3b1eae12a46e98eae84ab1f6464e842d02263e1412a442d885a01b212acae1193a2b24557809f169a1f6458e81131aae1ef204fc7d9013d044e089809f1699044e58e8b51193a0954089839513c236ec5578ac90aea2cea12ac3a11fa61fcc30281939eae3442089cae1163a2d4464e8ac9155e044c6ab8b3a8227044c5a8409f96a232743908e7719120dec1d08ae1155e064c8458121031a027c2168c87165a491459d8f5710a1027e64e8721191239dc1bd83a103262abc570809f1f8a2cec7ab831f04723cbc24f8d351f1d027e64e8721191239dc1bd83a10326044c04f419395c20cac557872115922f4425a8c93163a2dec28289e2831b2d44407840d031a426c5a7418d828e25f4407841b083a004c2068761015e2b841f585db254222dc3c68b4b0f6606340c98ac91e46393469983a104aa2d3482687b90c3d176e6af85da901b382424980968f9f31d481147b198ea4cea3c1c49122cd1dce49581188ee304b44cb878286db0db404a476b802a2dca3afc0ed257602523a1c7b90ebd1cde41583a485cf20641738ebc8e27162473e8c3e8e170fec8e746ff8b963af48968094829f03b41cb85fd009e49cc0a746f391fa09c2378c0ed072e34da376c0950dc3093c38946dda5360252359c235102d1a6e2fe85ca8c2b2b849058af6800300043d28e83103d00066ee8d3f0c2a314c0d781eb126609c43d28efd177e00044e7898719862ebc1b287dc800320043ff8185058614b409380010a1d185636687a5213642ec17a8615242d1a3685d87ca8cbf0fcc32f4683841e0f6463e4681830a0cda335cb6d07022ba2331ca5b0ffd197e3d18b6c8c9f1dcc3b881188c2b4e9c4ce460d986609b2303cf5926ce2b4a2f4c22520b1178e2e4806c8bb73e8439788aa8b5f4b84408403b905e0e840f09485007516a65ff8b9f1771169e54f806e8b2f0a0408c45839fde2d0a2bbc235023115d6254824302060e0c489916f12a61f5490042cf8426332c64b8cd10db60d3c09580cb05b502a618b928b089500d601a80a8814f00d4053405780ae0b3a043c057010d15be02b8f6a83d3015c01a81e888e700d402b84728ad3015c861456380ae21d2015c03500ae00aa0e9c057006a)) (q (ReplayFast.packedGroup 6 0x75e396845f0606178a0c7c30909f1059e0b3818e8367167c00441679eae167c7ab806902ce29ec7ab81e50e5201a40908b8f0f3e39b20b3c66927223d5c0348121097a4c843ba8167079a4aac400851d139223d40d991950c4506ce9c88f57097a4c843ba8167255601a40908f21178d063e7ab8bdd07e62e3a0b3d32110ae4c649c8839502ce1c9c9d1835b2976032410393ab030f11ec633905e82cf07941ca835b1c2208740ff81d7007903be4638270819f034406c8596815f1474954409784821f82010d2a11efe1adc010809710121e145c9878b046603bc46e8610812f00841fd836d1031017e35b8f7f2542167c02f93371d7a0abc43880bf0862033c60b405f9efe1e145c9878b1e8e03bc04b843113063db49054021a542167c5a8802107d61adc0c38ebd055e017c7f08d7c80bf4a8435b8f7f02ce00841f5859f0fb627044b681870c4a3af41578809137e398402f8bd7163a2d345578a07036616243d2838d135e1f4428d831716960b9c05782290e75061e35b80210fb626fc730859f25424cdc3b0818680bf2b8468f8761031d008695086b702ce08140b3805325421adc323802121fa493440c81710ec24fa43ed89bf1cc2082402f818e84132bc457c90dd15f9017e3ed89b9199626fc7308cd100be0e345588aa921ba2ad202fcca30006182402f8fe1163e2d545ab91030f962fe42c284da80bf328c5d891d5046a234402f87cb0fa61e942c48b2280bf017c3f7420596922c745a68b5115c22abc57b85890f4a362c001881f137e314c33986711cc2104c11a82cb0fa223443f740219efe0f3495086b7004202bc0d3908b277e379417941b387d64cdc68f862516922c7455785892369069e1fe8441087a49020c7cae315b6425c61f41678b3a04740c781671a221adc9508f572642008405741678d6e4a845ab8b6916464c645af8e070c4a059a0c7d2a10d6e063c5ab8b6916464c645a087db1c0e336c4db817f1966207c3d689f90649063e35b818f297634420c7c7a50db21adc950818f17da2e6c5ad418f8f4a4a8435b8705168a1f6c4df8b3b1cc2191c61f8761266e456a0b3d2a1015e43f439d8c7509260b14880409f81d6027a0a3c3fb02662062057c6b725421e14a3a86f50926122c63a8a7f098243f416a8ebc80b70e2c02d409f873a0a0a02dc21318e500ee3d28bb880173eec004c00b169202bc01d800918de2c2a01dc03b00162d2404f8b4b0eea1d8c5a988ef169d0026004800b1692016c1598147155e522c58541478012016c159818f0242328c0b38146831f016c2eb4147828e2cea0b3c00900b60acc0058b49235e2c2a0a3c09f16962cb458e803b001204840058b4900b62b2450391d303a62d4c47781139fde2d3a01dc0090242002c5a4805b1592027c5a58a07161620bc01d8b53015e4f9c63791af155e2cb42d38b3b163a1dd48e98ca303a502be57080090242016c41f403b96160f34004812100162d2402d8ac9013e2d2c1fd863715c22d3c1098c63130231ec74f837b071231ac3028aae801300241e6805b1592027c5a580af15c2084c01d8b530eea0df4545400980162d2401d8b53013e2d2c585882f0012215c5a68113081a3c640a38a47015e016c04f80952099051e41781e1180d044e01d8b53015e027c5a58857169a002c089830702cd044e01d8b53015e2b8402d8ac9013e2d2c109877506fa2a2c1ec83db00162d24585882f10ae2d345038b3b02262abc7ca81e107421c9c2268055083a063a089c213124a23ac66586e50d92044a057c09f00162d2402d8b0b072a0f946e1948b18de0a9a004c03b00162d2404f851300122b84585839507ca31bc1ae85a709e100265a7809f169600ec5a983ad00b62b2450387a318c652bc4bb8bcf1996263c4e8899d17e2315471d8f31242e3e9c29683db0632155408c88c512560a7c004850e8077002c5a4805b1592027c5a58829015e13bc214848515c22cb45a7821318c6260463d8b0b028e0fac4af82df00763944557418d8c5e15da089c3890faa1b2c167400b9616016c08982b300162cb404a800b165a10b43498f4d2a61044e04f8b4b02262d4c42b8b4d00162cb41ca8a27085a063435383e5012a47ac1e48fd50d21063658e805b013e2d2c0898b530eea002c59686931592281c090859d16763d5c3748ca30f5606cc557854f07762ec411a41358f5609c2089c00b165a1a4c585882b2542044c5a78121026a334c2f2883b167504d6349805b2115002e00581350b621a4c04f8209161504d6005805b0d260acc58581138fb220ac0c6400b813e2d2c2d8869300b62b245a9924502262cec7ab81350eea2b8478983b7103e21442b083bd0015044e0898b0a826b2d4c2d88693248a016c04f8b4b00de3a6c58e411396a616c43499245013e2d2c42b8e9b163a023c5a6405b961604d40898b2d00b6189412e809f1696281c1cf882b18d628040338f7305721ccc0908b4f16f23a845a68b1d1ac61d8c742897719962cec4c7899d0bd61d1c5f88b490a5a0a7414d85890c56136c3e641358226016c9228135169a04f45854135826a2d4a089c09f1696044c5578495040a2d340d38b49105211120d3c113155e08143e341738092397a089c7bd02e6044c2e685a282e704740b98ae10ada014c1cc872925e602520b9c09f023a0cf40b98b4d0e52) (q (ReplayFast.packedGroup 6 0x2aba078c6330b623d840048b5116761f6c4dc8c5900b2325c6658775140e417c97b8801163a03c41c0838715c22abc0088b0a81e31b2c3ea87db136e34a45cf89bf1cc204dc09c80f1059210cc3e58e750d6504e63ea86c901e2139209bc9b71a5226fc7308e8d1bb63adc8814131938e2d4a078c10706e606bc04140db8b72512c06d40df8fbe26dc65980ad846a271408c408d873a037c0a440518922361439186fb1c8a0a741178ff70f3e0144056808d0b9502b639184910df6391414e8d85045e1c6c2fd86070bfa127c2cf8b5125221f7c26589b6811b45ec7a6881e80a3170472284910e461bec14e89db040e33d4078808d0f1e08fc02890b9231a181c05683cb138e397456c80c9277e04dc1a740f18b820324722872309221bec14e89db0b3e081c67a876101e20954028813f224e02b40dd40f18b821c8c14e8e4519ea04e40eb8a2101e20e9409f813b02621ebc84441399c8a1c8c14e859f015a0a9a078c5c11c8a12446c287230df60a741178ff7084216742cf809519ea1f04aab83ef061e03c4135813919e10a9e064872309221bec4ed820719ea1d840ddc60703762d443ef81bd13720f3464b83c314a506ee3038b7115da2b541958c711f0d02b62e08e450922361439186fb053a08bc7fb842119ea126c18980ad0a16014407590890f8102b60dd879f0c0e276c3b0857b1ad202b41e49103277d0a7624886aa850f087c3928eba8503070471b4279925e1bc45d3423f944e1cdc46141ff896600220f8ca07165a18c409341e79a4a1f2204ccb2d19a239440048b51165a035c62c8a070b72026406b8c590b6e18cc3188c97071a33446e5812b121e22c409388a30232079c1a68e6303e20a020f3cd8b1382331406b838d19a231642db86330c621ce42dc83411d5607b40f984810432333c7e48cc683a70a1411a40238046009c13a41cf871e405a0dac9b901022b820b6caaf15ee0e1ca118411066630ac015413799a21a1a057c32b1d11028604588d881330cac813408d92b603ac37f406f938225b44dd406d98b24d7c2da85b7204e11dc06786d50da22d9a016c0091e1e0056004802d002a073c2d8800f07e601b2007c82f001e327c034948b072a01bc1ad830503be52549d1406f87ee4aac1fc8e950a3a02840b6809926ee2ed2036c5b106a900b614e806f002a16c40e7808d0c0a0e6c004800f005a16c403481210d122c240368b0f0eea2c144fb8ac108f63a6c8e98ca30c6618c405783d5023203767608234815f208c1488677042215da046c00900de16c40348689011a04dc34b408d8b622a9c58491d306ae01bc587806d160a1dd458489f70b6201a4090800f0ff61e7c3d6808d03a62b02046c729207e02bc046406f80da16c40da80088037006c1754015839e0374417806f039e037441785b1002a327c0f24015802a16c40ff883f03cd07fe551806d15b62b943ba8abd13de16c40048069024244e465189b323a6074a06ec5b103fe073c00a8ad901ba18143fd85b105620e8c01684e281bb16c48828009001e01a40908e5d0d1203744758371171e20fc3cf8239207d05ae8258ae8802b0054004406f8c0a3dda00ac1cf00da16c4007806f002a0b72037c721192605aa00ac5b100d2073c3e1806d002a3282036c7fb0b62073c300823f13ca01b40eb806f0012003c1ab879f07e64ba414382792a9908fe3fd85b1039e180403782a715b21fec2d881cf0c0201bc11f82a728e2048415894e9154e0cb406b8b0f0eea441452142a78ff616c40e7860100de08fc4178a9f054e0ac641f8120854f291c7de425984263942037ccbd00dd095e12b825905620c447a742a5a9d6393211fc5b103fd06d60da8015802a003a102c89b04e1079e0ff8120839f16c40048069024216940b3c1671da506ce6268e55091e4aaa00ac069002a1dac9e08c608143384433e867f0c3a13ca035c06500d604f4050416b8f861c8425a8426827b039c00440a1827a20a4553800902d602842cf8b0f0dce2c1c2e18ad8827b002441486050fe60e849f38641014208fc6e88eff1d6a2e4c0ee86bd0d8619f42ca406b80ca068c14d406580ca06cc035813d1fba023c41a905c80d701ac09ec1b3001201a4032813d00de4ee2035c1b300d505960b283c481fb433423a40d59b6609c2032c1b303ce019430285f300d700240348ff50241019600481b316722aec1028ad50706079c15285eb00d613fc5948047168e040c03280d501fa1a4c5b28a1f00d20484a0f83a706663e4c71c867711e20d7c66288a3039e04a2152c1b303ce182c14ec5a500110816004829b0e521d6a09ec29b027a2c5a0f3c20505360a740f38ad4853b06cc0ff829d04ba0a6c1028b170742048419e857112621fe214ecaed16a606cc03481210b4a515c7fa428386be09c2102cabb162e0a0c102429b83660792141c39f036600b47ee4205965201ac5b281b316722b54a7a8aed235a2d741028b52844f162c031893a841343dc19286a280d701ac58b41ff80d20022035c0090b3e07fc5a3806b16522ce400780690e4208243e1882f29223e5456a87f115da0c7c55d837b1cba08e4081923e84132d74102c06920ca04820ffc5a516a50796007800880d701ac2f781d7162d01ae5ca8b470e5a01b4a7d8abb02062c5c22f8b5d00d6252c62c8ce7283e3144034924512e9) (ReplayFast.packedGroup 6 0x5660048b51105a15ec153844f03be1ac403b881b0f1a1e445a78c810b562d2a066c57b00122d440ac809715c20e04416832312be03342d7816c819b15ec0ac832102262abc63a84390199044e2bd8159105a02b40f0839d01c611342a4853d07d62bdc3ab811282b3025c570800916a20e0441680ad05660fac4e3816d0751038e4168c751396112c0ef865a819b00245a8809715c20e34416857b015a163c2a4853d002607643ab84510fca320418b8c42815b00245a8809715c20e04056857b00122d440668b53081a025c570869318a604fc4dc89bf136e06d469e8b9f15ee208484d88231972094464087ad0b2215942c7832b0df236a458e8a3706e209b401585cf0db22e6426b81f9204e21e2056c0e3019a02b409f40e380122d440668b53081a025c5708693140e10c421b8c53027e26e44db81b5192e33445cf8af71b96208484d8cb919021eb419586f91b520dc41368271005603e411c8c3314ae041475581f906be21e4125845504ba056413180c901be0d3c596820729b6038a056c00916a22d4c206809715c21a4c4db8b9f1042208c65c87ad0cd20cac37c8da90056295c0f086bf015a1b042fc8664819b0334206817501e320b40784175905a103463a842b0caa4e1435f40cd881a00245a8809715c209ec195825115ee03341e690df0fba26e44db88f7173e3b1c37c8ca3197236a40ba820503490a9e32a85491035094620d8250819b00245a8857b019a1e8c2d589c71695033641680cc84f720b42c78c7501e107de3bd857682db2d2c18b800916a21f744df8e610fa61f443b0877519022d4c40d875905a6257a078d09b019b0f045a740c795ee06d43ef40ad865600245a88a07244a208c33486bf22f61f7c59689b9136e325c5cf8dcb247a1be4056409782da01e419e800916a2025c5a687dd136e2e7c0668af70562031c206841b083a208c00980f11d8206b415c40f18d2605b404b833d019a0ac4063840d15ee106c20e8013054e2cb40fb8aaf03c20e4c0048b5100f21f74411866910421e7c1f29225137e39844dc8c9718b2281c01585cd240a037c3be8e191002189416482cd0fa603c42bd8b4b0d7647b4193827b0a2e350a0fbc00916a201e45a687dd1372325c8b289b7197248946948b9f137e398462c8a07058a00ac11a808b04da2f340819205126e22e401a833506ee037c12584a10efa07da162cec101fe0ae659d8c4f06ed0a9e0b68097169a0334063840d15ee1a4c45a8aaf054e3b0494842a780122d4403c87dd136e32e49128d29173e26e46658a07005609b45e681030faa00d465b84a108ae2c740288e2f169503360048b5102da01e43ee89b7173e26e464b8693140e0eb420883331f26033465c86f901f20e4c0f08d4f053a2cb2063caf7067a05b404b8b4d056247ac15a8b9107ca3c640048b5100f21f7491289b9192e31643498a07054e17348e98ec1046a23fc4aa80c70efa1dec08c8095240a2cb2063c33d00122d4403c87dd137e39844dc8c971c3220040c283dd00c20b2416686350f9603c43cf8b4b25e211a406342b180122d4403c87dd137e39844dc8c97140e2d3c64087651e6238ec90b9103030a0b2429884d8854f0f940048b5102da01e43ee9225137e39843498b3b03fa2d3c3b2909b1bba0a8e20c823f9bb612da0fecf191b75025e0048b5102da01e462987a5103e06bc3ee89bf17ae215c5a58693140e48947f18af718a22b2404b82430367157c25b41b1872206ca0b6cb530c6e2d3c4e38b4b0ec61b1c0048b510f461f6c33389b9199621a45e18c550e92426c6ee855b0a5e116428782f511fa0f420a7cc29019b2bdc5cf800916a205b419991c280f300245a881fd03ae01e4596800916a20e1c0a58aae80f300245a88387155e075c5858011163a1f6c4dc8ccb00f22d2c23d8775019a1baa03cc00916a22c2c0a78387155e07840eb8011070a2b2411f85b106f61fec11582a3169a3954392919b00f206c4844854d0e2a464c8c042a3847e3f8c57b429d9946095611a83ec847f075c11f825516963144585425583ae08fc0048b51045e2c743ed89b90eea0334665905e847f00240fe8b50829f00245a8814f03fb0e14564414f83ae1fec0a78b2d248a07f45a5822b1616002c4dc8c59192e200c3ff83cd0ec240f434586fc845f00245a883871616007c55741fd961600240a78b2d16a21f6c4dc8c590ff649140eb85b508f62c7400f81fc829f09740048b4903ae2d44503814f163a0e1c5858aaf0de222d45a58af70fb626e464b914d137e39842c48775242a45147d388530c5a0bc426d414f83ae00245a8814f03fb0e1c55741f18d8a12942a341d780122d441c08ae083771b941a38800829304141da413f801243aa09ccb4d1372334464b832b0bfe00245a889b7173e0cac8e182851372325c91e8c590b62281c09f8247027209c40f89063062904e6503800916a204e44db8b9f0656470c4dc8c97247a26fc73087b50ab6459426d87d0827f281c0048b51136e2e7c19591c3050a26e464b923d137e2f5c2af80ac827326dc5cf832b23860a144dc8c97247a26fc5eb808118b216c434182431b32157c13888c703e20a8c83181fd062903363ba800916a2332c64b8c59040e281c91d880108f63e7c6c683cd059a512c06483490d961b24570850308120d8c0668b0b0726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x660058b4f00722d240048b5102621c0401981470c4a006459d8f571a56381c57b8b1d00be08bc0ac401980722d240048b5100162d3c098803302661f6c4e0896d136e2e7c4dc88f7028e189408b8b1d1bf6162433986710d4a02fc57b801919460ccc208879f04e21d6444d8299076609f40be8f93070e0c9205fc39104de21da019c00b169e04c401c8b4907f600245a88a0715920e143f289b9136e2e7c6948033169605841198aaf029e36ec05f8af719460ccc5d88f9323aa3aac07d8282817f0fec78c82b70836094405f921d1379053e01c8b49029e2cea0b0c00916a2002c5a7813115920e143f289b7173e18940b08f7f0cb2017c4048af719063c8411c89b10e3d05860048b5100162d3c1fd813100662d2c56483850fca26dc5cf89b918b21c0419e8b2d02b236ec72c85b708f6032458e91ef252a12fc9258f6d150626f430a825115ed00ce0048b5115920e14380803921fa00cc31284011b760566596800916a21f944e0896d136e34a44dc8c5900722d2459d8f571af63b046e68e0705a21a7a098c00b169e0fec0048b51140e2d343d2813115920e1412187e5189226e44df89b7169631645eb8b9f0b5243f46d58f270e1a105c312840108ba2a5c5968d110b6e0f3c05a82f682632d343d281311696314400c41319a1603241c8800b169e2d343d2800916a21b1400c805f10ee2cb41038dcf1bb21d8458e8d03045e09ca005c039001604c459d414f955e3d546e6400b8e7e0cf40a783fb1902002c4dc886921363fbc2068af70c2a32b414c8bf1169636ec2ce85dd0bd253aa0a7c03900122d445a980790eca38642ce92448273044c5a78039252204c641d8b488227044c20680391692339c948411382262d4c004803902622bdc01c8fae82630adc1df91f3106d044e0048b5100722d2450380790fbe03c44dc8af7192e3d3c78c95311a5e1e7c1e686711042200440184170ef61df40c640f1866601e40048b5100722d245038ed321da1f7c33889b7173e470c2a0403980722c2a072c47b28ca351472c80d108e600ba063c1ab035e174a051c6b30865026602482f710b5025ea7589828073028c01c86691a6900e6051879f00122d4404b8ae1140e04c45a9807901ca1df43bd8039018e049c04c8820818f0f6c6c84099812e028c0988b5301ca1d945a780c7029e02649458138813300e4078813116a6039404c81e1012e2b840518765169e1e7c063814f0ef61df450380d3165a044c4dc8c97247a200c4108127079a04e678c879f082e36ec3fb40d380ea17e48bd81390d7500e6078813116a6039404c81e1012e1d945a780c70ef61df43498a070c4a00e42d885f9066e1aec2d0817101a604e629e91f10129034e9dd84c080732cb40048b5101461e7c0988113103e2d4c41089bf1a7a281c072877d0ef618cc09387fd01e202643b28b4f00f2025c570832b082e04e486f83d10fee0dac3dc85b309ae00e458e409980122d4404b8ae100f21dd45a580c70ef61df43498a07155e05641e6928b02c202642d88493066e1bf41038c0901a5058603c80091b222d420acc00916a2025c57080a30eca2d3c063814f155e31a404ccd8b013226e20a7c40d04a2314c3dc8b4c822704c40898b52818f01e400480c716a104c6078882d102220b4078895f07fa204a078c00916a21f6c3b080e516a6028c3cf809715c226e44df80f1199639840ef8b9312b62d3c5a58c631bba426c3df87cb1bb606bc17780a181421fba078c76101ca2d4c41680a30f3e26fc73081e7105a195c4af8b9323622d3c206909a81cb028c3cf809715c201e40048b511c321f744dc89bf192e39846e5880107b6053a066cf93185603ec07240ad8656470a051c00916a2025c57080a316a602b45a780cd075a0fac4e38b4b0d8e1d8c6408131170245d43ee881f041a08544dc886901e225ec5bb8bf0819b0334098c09703ad033604b8ae115ee0cb405680cd014604c2066cb4f00122d4481c8b4a815b028c31b8b52814702b404b8ae102b2044c4dc81b5192e2bdc7a780cd1b96028a066d23d02dd028e0ac80cd015a025c5708113137226fc4db81b5192e39845cf8af71e9e05b43b087570eb20ad40ba81a510060f341e282b5055e028c009851720de05820d2ca070ef6049c66886930c4a1ff419b9225012e2b8413885530f56004c3fb89ed1e3e17b4557417580120a145a8416d992e1ffc0a787ab0f5a05b4318816f812a2cb20b6c00916a2025c5708a0703a604620a7c00916a201e4503881f10422644346814e82b300245a88079012e2b845038b4f0eca044c64089b9137e325c4348e611b963cc471d909b1bba0f6c09f82f51322053e09383d1220504fe3a4874b0da614b42ae87730a1d03362bd80cd16a6044c4df8e6102b2025c57080cd16a6044c0da8af702da26e464b80ad027e20041e6816f02ea01dc0a789df0136401a0bac549172d05be04b8ae1019a2d4c08980ad036a2bdc0b6813f1372325c40083cd1e9e01cc0b7809d0aca159c9788a3682df31fca10801282db00245a8811300f215ec5a687a522061d843b28b4f0eae159429e85250b4204e45964159969e3204758414f80ee277c15785650a4a05bc1e3413f8ec21dd43ab8b4b0aca14f470e91c70b29044e03c813e819b025c570800916a20e040568693022603340ac83eb029d) (ReplayFast.packedGroup 6 0xbae2fa8cf085cf1cc4a1441b98e4606e216fcd4703fd0b7683081b485ab3f5c0e942d3892e07fa168d04301cd0b3e7b88192858b1d0407e42bb9a3a07fa15ccc4703fd0ad62438de28567188c003400f801e19aa158c00f27390a9e0078606853f003c99e407f801e01fa02bc00f00ad0a6e0078cd88517003c8834283801e3e3213dc00f27a909ce00792de84df003c9df425f801e4cda123c00f075508be00788328427003c5694205801e2d6a0ffc00f143507f60078b1483cf003c41b41e5801e2db20ecc00f1061075e0078b7083a7003c59341b5801e2d120d2c00f0c1d064e0078b36831b003c5754167801e2ae209ec00f0e7504860078b68823f003c39a40e7801e2d8a047c00f0e7901ae36486cb09c901960078ba7162900b600792ae802b347c003400f800e167c016818d005a003c03280e71659003e00385a5032600b404781ff00d600549c780072136003c59a408f83fe023c0358039002a00b4417829b193e4fb2047c02d027a07fc090806502ce07fc09080650072005456e808112ce23ac1968b2f011e133c309829b034a2f8c62e8aab0d4a0dfc7c9811f0d5d069601c8065002a07fc9f641a384be179a047c02d0072023c58c818d802a04f4032408f8072023c01681ff03ca0634032801503262a7c2d393ec832700e400a8b2b03fe5434090418d805a07fc09081a305163fb4845408f805a023c0f2417b8ce215020bac647000d00b6016816f82da2c22016c02d0cda07fc2df402d805a2c320b6c5a5000d05863738006805b00b4035415980722cca0a0c201057503be077829e827304141af40398b3e00e2034c693000e519c7a6806881fb048458040d5840e440205fd18b0e9502e61098a6b00b60d2c0c084a280f327c41da400599720ccc05c80050601017e36f8d44807304e404a400b97322a5c2ea400986620b6a003cb0b000e2d4c004803916a201e43ef89b9192e2d248a7803900be2d24339800716a6002c570800916a201e43ef89b9192e372c8ea8f01140e141202fc039169234bc0048039000e2d4c5a880790fbe36cc0058ae11372325c6e58b491e0227044b68a0700be0c2c093862d0d39017e01c8b4923aa035201bcd2f04e1001e0058ae100122d441c0832b0fbe26dc0038b9f09d627044b680bf167600e45a48ec11a5226e46688ccb1da62bdc1f587fb140e37745a781410b6200dc5a5805f0c4a2064926876102e203f418586a322061eac6e6832481fb018410a863b069e1b9407e895480bf0e0419587df136e2e7c27589c112da3b044dc8cd11996381c696869f0b0e160413882351dee017c18584a3042a3b2202fc40302f60d3201bc00700be2d340048b5100722d2402890fd006e2c720a0c00700122d440058ae100be0e043ef89b71bba2d3c4e0896d017e2cec01c8b491d8234a44dc8c591da62bdc1f58a07165a37348128141169643f43128e07096105061c087df014e26da089c30b0ade1a8a05fc0071da62bdc05f8f7a800f044c00341319ace09f2003c0391e9a2cb40038b4f165a00245a8800b15c21f7c4db8b9f1372334462c8039169219c43398a070656470c13881310daa1b4c812833905ee03444cc82cd069904c6005871115c1001e01c8f5700162b8402f8b4d00122d443ef89b7173e26fc69e8039169202fc57b8007171e320c541879f0472127c25f92e9163a36945a540bf87d6017c5a6800916a2002c570832b070207f42068251132a26f202fc00916a2002c57080391692281c02f8b53017e0fac0a08b2d026217340ac840d04a2154c19583810fbe26e44db8ccb18b233445cf8a0d1b520dc45a7824704920584339826d204a222419c9279169643f431290a91afe04220b0c40d22ed05660048b5100162b840ac805f16a604c405f83eb03f905669f78b4e829f1c2438686cf095d05062ce81318072064a089c00b03ad02fe05f8b4b0d8a00245a8800b15c252cc57b40bf80be2d4c0058ae115ee0cb40048b510072422c05f8b1d0e6232447ec8b4e817f002c0048b5100722bdc845825d16921f6c4df8e610f6e2ec492f808b0f4a162446c8f5e810f0f643be88ae80bf00245a8803900162b8403c87dd1372316464b805f165a1fec9228087140e45946e58c591d5616dc36886cf019d02ce3d38140810f0d0c401405f80162b84195800b15c200245a8807900721f744dc8c9700be097405980bf19a22d2450381131b2220041a5862d010e20e2089c00b15c200245a8807900721f744dc8c971b9627044b680bf0f521e9c5a48a0702621dec3fe81128263002c570800916a201e401c87dd1372325c6e5825d137e39845a48a071c32215c3168b4b09b6214c7228b1c8227049c0a040bf80723c045a440b380be09740048b5100162b8403c80390fba26dc5cf89bf17ae39844dc8c97169202cc0788dcb1e0202fa078c587223902fe03c8a0709b60bb41778e1e816700e45a487cb213a1d843ba8b1d120e2d2a02fcac900122d440058ae100f200e43ee89b7173e26fc5eb89b919a22d24503832b1b32090c66b868306e20dd45a78b4b0356044c3d28f2719521b3c13184670ec21dec09582db016602d4245884280671f5454b801981f6116a005c01916a600245a880790fbe26e464b833d00722d24503800b165a491493480f122ca3644a6684468017002c5a781130129)) (q (ReplayFast.packedGroup 6 0x62c07e841112c2208c6518fe3197219a413681c5186603e46b3837885cb01a409782e5231e06341bf81670562078419582a7001e1e6484d8ddd0a920d9c33485190d76074c2fc85ed036a10a42428120825f0ac4086818d00d2075c24b812f2112003c7f7815e825f0ac41bd818d06fe059c0f082a7021a01a40eb8497025e2e3c0af412f8f4a04bc090415f885a03f2097c12f082231fc07e412f904619a41bb815f03360714035812f050d125e0ce832b092b1d84206825101fa0f4c92c92e312c2273c84d8cb9194621bc0f281c304e2422444f88c702e222ec80a835080d31e14034840d0cbe2082034c785001e0ac432f878f054e0dec0718069040910f608784218be22fda1ffc04f0e62201a0e3c32305ca5212086c2a705620dec0e38693021a06341bf8167092a074c0278731060a10f43c2895b001e076c1ff88090842109602784bb0be2237c2848f5111da159415943ff83b60ffc04e809b089a10342129283032e104c2f888de887b1cc402782e70d26076424b8799087a15242a68a04892f42240ed849710463b4c20680fd07d2113224bc69309351256086818d06fe071c3498761054e1254844878503ae125c24dc16d053d125e2c484cf053605c42a98725103e1eb424b87ff13a625b469783250d41125e31482f1032512560e3810d001e197c034c821082203f40348ddc821b071c3b082b106f637041c0849503b6043416a844b0f0a4254243444b8b121a4c57681d90fb610cc4dc8317192e3bb4229410d892a0e046e081c70ec20ac4153809f059e04343c28b8515d904360e38dc10562125415381db07021a4c3b0800f2aae0ffc086831708962b9c08b94a2892b0e046e081c70ec20a9c158895b21122bb4007909500022b9c392848705aa013c173810b258601da243c7db188230fa0e3c09b054e0ac41bd81c71b820e0457181e1138e2bb4243811b2112003c722848b8002119c573411b8bf203ac2ce814d02360252243c37b05620a9c0e3838115c6271c5768dc103c227bc3b0825d059e121c007908902e2122c22e8485212d122e02787310b22180c46f8f511e7911763ed89b9137e325c730880122ca11743e54487859e071c1c082b1054e2b8c4e38aed1b8207844f7825d0e7e1e8caab82f300ee14a43ed8d71137226fc3198c971cc23cc490b845da44a0b2426d42f38f460a9c158837b06460b942ef41c7854e0ac41bd818d040a0cac1bf816703c2071c844800f05e61984090838308ba01dc2c78543181e15e222ec0750646117450642f3856206341bf8167054e1c9417982e705e2121415342f3854e1c940c6837f02ce01dc2a682f308ce12163928481915201aa239cdcb0231119e39282f0838f081415882a700e601c44e3879908ce117c0908725038d117e7f1837707060d5c22f446785620a9c23381210f4a2084206841101fa4a2c234cf1900d5119e39284c5128d071e0c6837f02ce0a9c2338603038d119e158818d06fe059c0f0809b054e0dec72d804f038d117e159816301f91176206841108924a2c07e41c78dc201aa0d0d2e9049e36ea089c40d0fb627044b689bf1cc2162422c8e071a26071c0bf81a108920c5c21987d10ef21ddc3d6811288b319cc338881d0fa20b2c85d80a088af1dd48e5445587fe06da182c5fd0b3a0c12228cdc10be20a9c02782b106f61cc40858de30246127c0098321052a43ec3ed401b9af2006a227c3570ead112e3d28f3e821b0dec15382b11b82013c398809108a604340ec81170f0a0b7441d800e887720b44af86c281b7370408e82cf0fb627044b6819f136e34a44dc8c590f4a3a343d6866f0ba2174c1368381020a220c605954901b5067e8b4866d0fb6162487b8cdb137e26dc16f8e611a5232cc2e9819f0ade10ec192417582ea097a222cdc1031a0dfc0b3443d87de079221cc36d103110de1b1837700ed10be009842d82d20f1220ec36d1a050ede0fe841d076e0ed44e381d6885720b41df44298d9a12a443e442786ba0d841158246884320ec0da441d83ca106e0b683ee811b076c0464413853e208a1f9c3f32505101e14f8f1a88070a648f540ef85ea03ba200c72510d90f1e1cc83c687f30d741ad83f7a9d605021f9c81307164a121f7c29f1bb90f2ea618e6a878f0e2c03b4141879253240a043c1997209c21dfc81310220e2c63a43bd96861d945a343b783ca1d8c07343b58eca07921d5cb471aaa075a122c4af1232247417b824503d50ea637a86fd0e62276a1d3c7db137231648ed43a58f9614cc3e843a383ba0ddc35d43a18cda13a20f6c7d503d90e7e25484c884f31c9413c40018eca00021cdc07112e5001e32280068733193400343958c36001a0afc15f000d058e0b1800682d305a4003438f8c42001a1c5c64b000d0e2633f8006870719f4003437d8cf6001a1bbc643000d0db6320800686c718fc00343578a42001a1aac523000d0d2628e800680d73844003404b8faa01aa011c023009502b61c080ac868717f4261407d887a01f21a0cb9d032500fe395803e866b1feca014149820e0522193c3ad289d0c7e03987e8862b3f7c0c94313949e075a188c97f01f90c3e99a81d686130e3c60d430780ea1ec2067c025019d0c16028878282171cc408543038052147a180c0270a050bce30184fc813f17f404f42f18b3a1bb2176c53f1345) (ReplayFast.packedGroup 6 0x1a4168818d006206d4140832b0ec20dec11a827111a2061c071887b179e398437287d3042a1fba071c11d04ba08d442c804904da30cc13881b503a607fc145835f1c1a2e4c3c5810502e20c940dc86b701c60a0c206892706f106e60da8205053e389435141878562044c034803103a6063419581ff05a21d8415385890b0a08140f0882d038e06e42fc82cf050642d4145835f172603440b88187042a049a140c1d3065607fc3b081d710ae0a045cf8d291d82474c912823504da09c44688c33050e0d1c10682151002092c3f789cf1dba22541af810506f220742e94287a3a608d4468827103ae074c0ff8761050e0a4437583d907b6332c3f78127133a0ad62c287d2850f00e4141428192ee27244cd90ad0ffe20041a383db0dd6417c23c8681024e1ba442988d30f5a0c7205dc0bb05ed00c6153811300d20ac41bd80310c0606ec31b828104f506ee0f082870f2500c6089818d00d20b443b08031001e197c145807b86563aac4d4887b216a26744bb88e90f9637745c786e50f7e1d2462a90bb041a24b2018c2b1054e01a4168811300f62e4c018811b02da04be07e82051a5606d203dc20504f61cac08b81b5053e075c42b84cf031a07fc3b0807b025e332c64b90ad1002371c9108f0100c60d1c48a8ec8825f252c8e98d2f19ce36cc13683671816429c2ec407b8f26075c027818d06561d841bd9159032617f4097899d103e34ac673879f01fa10347a7807b052e0c5c19187d30f3a15ec2a6850a825f332c64b81ba822701a415882a706f60e04089812f1f7a045c56f8281014a1f6c41189b706ce213a140c117009e07843018b7f1cb636d40e08281231e30346fa42818e561af435d807d0b2630343ce412f822601a41c082a7056204bc007828115c607843018287905a071c3cb854908750a061c086931bba085e0b680a4825f044c1c082b1172600c431b8ae3025e046c56b412f854e2e3c6959097022e0b7208dc1631c9a01aa089c37b05620a9c12e838113de01a408e82d1025e2b8c16a811b0ec2121c84a803102261f6c4df8d3d1cc216246738d2f10460b742a5859d10b20b3c024847b09bd04be08d82d507020a9c15881e1105a071c0dc812f0c6e42520dcc95f105a10ec18f854900ed04be153838113de01a4168876104ba17e43ed82cf137226fc23d8ccb1cc23964375944b0f921f2c16385312176136a08dc2d5070227bc153806905a21d8412e8aed011a2b8c08d812f0bf24854167863308b904be1bd82b1054e01a41c08aed04ba1d8416889ef05aa023457181e1023604bc40f8821171e19a42068ad70d7615243ce928b181904be8c78df510421034606411b85aa1f6c15383810f5a2bb44f7806905a21d8412e89b9137e332c64b8e610ffe20040c280eb0fa61d84153838115da01a44dc8c9710021ffc66587ab0f3e0ac412e82d113de02343c98e2106f6043415f9145059a01dc56b905f0a861e6c167410d8a6215ec0c2862515c607844f7815d09b225642088ed30c6a19a414086ba81d70b2426d87ef1b5a11e446986cb042e1baa046c589090e1f6c21987ad242a26e4317862d192e136c164880080d30a9c15880691b820e04075811b2112425c392808d013e0bc2046c2a700d20e04075811b212e1c943c282b11b8242243c3810d0ec20dec09784810e4a013c30192e7050e512400981b91e160232140caed13de112c3ed882315c626e42f68c9715be055633b829c825f0e0415382b11b82076c1bd814d05aa1654097844b081a2b8c41186690745053602788df17ee0a1ca2884b9056904be1c08aed054e0ac46e081db06f60b542ca844b0fb62b8c4dc8c9710020f341d1844907120c84009411b81d601a41c0909481d70a9c09782cf01d6391416a40eb899e0a9c034838101d6003c09782cf1b8204343b082b10236121c571411b83c217e408d87910f1e165421d411b89162bb2075c12f059e01a41c08dc1021a1d8415382b106f61e1c844878903b6027c07582d50b2a121c57185f922f6046c140814c825f01a41c089ef054e1d8412e812f21121e140b8845d15d904be09782a705ca0b54398815485cb01a41c082b10822105c1b3876105ca121c3ed8adf103e32d457189b9137e0f3c62c8c971cc2271c4808cff0f96476416483dc85cb01a41c0800f1b821d8415884870fb62b8c4df81e10bda398417987c9103e15ec334843b2a7e1aea0aac06907020a9c2d88dc1021a0ac41bd815505ba006c08b81d503b61144573415580d20ac41538dc105ce013c1c0800f10762b8c301826b138e1e62097d09b001d006e2f8804f084210f40a98013003606540484069831a0dfc0b382b1025e01a40ed82e480d301a409781d9040a075c0c6832b021a0ac41bd8d2f092a11340aa841101fa0fa4172d0890836003a0aac49b104504be0c6837f02ce043415382b106f60784097801306420554224840d05c90556086812f00260a9c0aa80fd08220b920aac0690ec2075c1e6880113a627244e7918f056206341bf816703c20434097801305d20cac1f4928b211215242a1800f213637741b384190cd21aec2fc85ed059e06d46598895205e1b54159805702aa034443942e590421e7c3d28617024104be0c6837f02ce0ac40f0806903ae0cac0868761054e09740ce8497025e0f3440089cf1bee0b943c390892516))) (q (q (ReplayFast.packedGroup 6 0x10fa086c0d3031a00c415382b1021a1e7c32f87a5024205cc16881d70eea1d6414c816501fa10444b041738e4a1d5c37a82f12781043610f8625088a0ac408681e101a6075c0e9818d065607fc01882a706f605cc1ec8dcb0efa3b744e78edb058e21bc4a6857b051e0d4440f8821171e19a41b380fd0d7617e42f682cf112a06d406884a105ba0bdc36a800e82e7189422282b103c2034c0eb818d03fe00c4153837b244a207c4108b8f0cd203f418b81730af60a3c35d81270bf218cc1674173862e07fc08e825d05e605ca18bc631060300e40c942f387b60bcc76d417389b60dac09387d110b605ca147d225103e0f44410421f821a034c0eb81d3031a0cac0ff8445054e0974147857f0b0a087c16887750ffe20844e789d1082e10646ef886f1cc2022c11a87cb11b20c7402e82bf07b20b1c2b1835108da0a0c06485f90ae5087e2bf80d303ae2e3c07e844505621a4c01882a706f60b740078e3b1bba20844e789d1082e10644c38e61096e34840908725242e0c5c10f806a851f034c0eb84450562043401882a706f60c0210fc21f049e0a3a1a1cb8f05ba03f2190c21f063f093ca6d4301971e03f442682f385ba0eda175c32307ce0abc9a942dd83c20b7412882e907ce3032174c2d506924a2c172c11b00ed0b761ab82d5a3e201aa042c8d312ba0c7404280890cf1043606981d7031a11141538205021a0a1e0b681b48413398422c410f943a05943dc82510026075408781690389059650e8f050eae0d5c1aa834904a2004c9458164826b1eb409a41f7a44a34bc09a881e838f071c350881f12ce1eb43d58c971b961ffc69781f6838f3c04317912e830f4894697881f0f560c92086c1d303fe047412e866d030e162408686a312ce259464b8cb31d82372c912808b04e2236409387ef0ef618b44e64187a1ee3854780410d8cda162408689c912ca266c48f8dcb1bf63ee4093812b0c5215bc42d88d3121e0214024831d093a120a086ccb31d82489419240db8f72113a069c1870702043415380db15da034c018825d0fb626e464b916518b22b5c1e689ef23b208c426c845d057e1e7c84a811b038307043ab410d854e0e040e38411021a0b5408b8adf0412339c57142098702111415381c7021a0b5408b8adf009e00e416780db15da27bc158837b03c2180c3ed8e5b137226dc0ce8c9702eb32cc14e410d84120c5c01c82cf0702036c57680d307aa104422282b106f61f6c0ba8823137e18a43fe8e610fa6376c086420980720b3c069838101b62bb41eb83d5054e071c1e689ef088a0974158837b02ea18c431487fd15c6078422481a105aa1f6c22e89bf0f5a1eac73084db021a1f4a0d0c04f022e180c6f7414d83c2180c0a6417580720b3c069838101b62bb41eb83d5054e10440e389ef0fb626e44db9215192e0b448b28821244a049c3cf81b903420b7206dc0d3079a0a9c1c08031088a0ac41408ae301b605d4695820882eb05d456b40db854e0e0415884450062034c1e6828115c61f6c4db8d29038e0a1c08b80db15bd0a1e1c082b1054e111401880d3079a0a0457182cf0fb627044b689bf1a7a39843fd81c70e02047412e82d50b12067c172879f212a0ba41d682870e2a53fc24f8f3285d30a9c1c082b104ba111408e80d3038e1c043fd8031079a0a0457187db137e398469e82cf0b1227044b6819f05ca1eac3d682e90386240c1ef805d07c10ba61538381056211140698031079a0a046978ae285cb2e3c16587d107be23fc48289031d96217c46b8049063a137c26e808908dd0a06416948510360c8c4af41c78702425c5738281038e003a140c381212e2b9c06983cd1fc6208456b840d08d1071e3ed89bf17ae071c9b142098b3a0b720e3c365104107061a4807681a70e04069909705020b9406981c7054e0e0401884450562070416a87ad0f5608220e0cae3009e027c2fe811715be34ac56b879f212a1d643ab82af19be01dc29f850a837f396c0e081bf05d601dc1a1807d18190a061c082b101a6071c84a86b715da0a0422b82d085cb0a0416880d3038e0e0415384450562425484b87ad0f561cac16a82090d6e115c5764209823a2b8c3ed8589138225b42ce8adf014a3b04104428181a60a9c1c082810e4a425a140c1c7054e00c41dc40d3838e111417485f9056207843ed89bf1cc226e464b82a7070200c41bd8b8f15ae0a0440f882105ca19a420686bb0af633fc3e883170892034c94542e987022b8c0e386e925210b968bd832322f62e3c4108ad7081a0f9c22441c78fb605b40e342918716097a140c3eb05010a1e1538381244a26fc5eb8d3d1cc2111408e825d23aa34bc136808b10ba302c46c8049050e2b9c84b88211ff60d940a74287854e1c9439582d1199a0b5206dc0a51b36036c1b38824850320b41b6881a838f0e040e38aed088a0a9c158837b050e0784416828107fa0c8c229428787022b7c57180a501b6207a140c9b911ee0e040e38aed00620ac4416895f0f9e206c03983eb1cba2b5c2088fef171e0ecc007879f053246120e3c2cf1c5a18cc318838113de1f6c4dc89b7192e2004912877d024e06e40b682dc837332cc7608270806300c4222418780720b3a089c6e30dd61b2c166830081c7105c20c8328806305b40184069820e041402b4031822606d491291d31d820ac408982a704ba) (ReplayFast.packedGroup 6 0x2740fe415f9996316475594b117f5004e1b6827305020e241c18d090382004c1fa8163299105062c285390fa5027604e8b050282057c344809d160a086c0a0415f8f0a00e4410879f0eae1d649e09101040201aa0a0cb0f02821a2458781410fb626dc4df8bd7082e1064168881f0cd20b943348693096e09cc0af8b1085cb394c1398b1085a310644fb881d014e05ba0a0c16f00722c1c23d87db136e34a44dc88f7199627dc39f8cb31f2e512c410882311ca414c3d681350cd208d446382730946050457742818f761ee4140838900250b3e11387d084e70db413982818f761ee4009816905660d243a8928684b711ec85184df2896161431c410784b6020e33b8107010507065c981c084e73424135c26b06924a14172426b97e601aa10dc78508720b541a49284813b027458941d186661be40154141a0be363445d87d50e8a0d7a04ed48302da07f45898b0900721f6c4db82df06da027446d909b081a083440c83cd02822c1c5cf89b923a6377484d81af19a2003c56c832b015a0d6444081d1069908364ad880b02c60f120e8c27101a20bda080c10102cd050604e814107e2360c20683c50287086c20e4141813a00e41f8841d0f22256c0b193ff02824bbc735835b01d2091a04ec3ad007207f404e81fd161e1f6c4dc8ccb02d642643ed89bf1cc226e44348ccb0c921b9410a820d02762c946c68b348277377484d87a31bb606bc0e8409d86da027208ad4c329d643e204ecb0f213200e43ed8b0f07e220643b089b919961b94103835b1306050c4a2811507e2206401c8e0302761aec2a485950f2e027403582ab0845050e0a181a4824b032c07d812480130cbc004424995ca2ba4a6c8ed48437058c4ad41d181de2fc20e6cc450dd506fe43483532415068e0b183c88343079c40a4197891a1a6a0cac6b503f905de6ef8cc3112a0cfc372415f8d8a1e9c61d41239c9610042498ebd26b5042e1fd8dbc81a7426c5a140c183460dc204fc723097e2e8a049d29f012501f61a4875c807f0f94018c0db143a0944217401b8f3e197c3d28165024100561aa8756801f034c01f8015088a0a9c158837b0062197c007827b022e06d400d819300fa1ba4102407d8bfa027c08b872b009e07840df8b7e8037034c22282a7002a00fc007827b022e1cac018828b076e075c027818d06560ac41bd91590502225472b82050cd2273c31281e10c06068435e82731cb601f4216400f81a600c41db800f007e075c22282a7002a0ac41bd8e45059e377439882e7009e006c14f81e10c0609ac0a688df1cb601dc0908db5032a3f8c0af401b831a0cac08b85f10242542c10281e111be006c0cb81cc8037109400d403181a600fc0eb82a7002a00c408580c10e6233d4167862904360812060c10b0c4a074433480d3007e11141538015009e00c4158837b04f61cac08b829f03c2180c0d086bd11be396c03e8c0d085a11ac06080fd049e1044734871682170744069803f03ae00540c681ff088a0a9c12e82b106f6042c168827b0eea045c0da829f0cea19dc0f0860316fe237c07c9225019209c41368c330602226c3ff89cf1bee21bc74e89c90656395c2dd835f1c1a1b7c4358fb106a205dc0ad410b83a200fc00a80d30062111415382b106f6042c08b814d053d042e3988cf505ce013c1bd81210f4a2e3c07e8821081a0b740ec829f0be209240ed810b00ee048c1a49328849311341f481cc8437005422280d300620a9c158837b029a04843d2834283a3034c01882b1103e1e7c3d2812102ca06de76980fc807f0ac401881b718ea206412482b1036e0a9c2228031002a013c1bd839900ee0c8c01f811703a20c1c10d8dba807f0ac415381b7073201dc1918c75088a00c400a809901a60dec14f8281055a00fc14d42ed9dde0b1a01fc04f0e564b9c06d9275002600fc30c4249856206dc63a82a7088a00c400a82e700ee0e6440c41b780ea01cc00a82a704921cac0db42819bba003a124c38b0562092403980d3054e1114018801501320dec1768281053d0bb6069829a850316740e684431031074670594dc839b17c40278d0d084106de0db82b104920e2c03a82a7088a00c400a804f06f649042208818813320b414090db1e2e164c63a401581a6043400a8205056200c4215401581a60c040698015021a074c01882a701320e641c58077039a003c32f81d10802039a163c2af129209441ca934a839b0a9c158838b18ea0e6403b803106460ab40354099802a043401882a7056202642d880d3002a074c153800f0cbe074424280e6813316c4349825f01b6166440c8c7507fa0d242a8913305da4bbc24c4015821a034c0e9803105620484163882d040a0bcc07e83eb002a0b3c12f85890f4a1fec069818d03fe111408e82a704ba189418e81cd013225a46fd8459104102663d28589039a0b2c84e83471d3a248c4c385c721523c9c06c82f1224611c404c84de839b16243d2899f134a3a744c385c712da42a406c8dfb0d4a19cc0e643478b121e9461f8713133e26943398e9d130e171c4b690a901b21a940e6c21f114a073218ec7a503fe1cfc36683b71a2230fc339899f133a261c4f48172802b00c400a43178c56189c1f1815d12050bce0698fe302410bc626d8c230ee10b1e086824980620efc158421f9e4e05cc36782da82e73c9c38487070492)) (q (ReplayFast.packedGroup 6 0x2ada05cc039038202e4033805300721f6c4dc8cd1032219b40b680a526422cac5638259155902e601c80b9038300341f5816104360e641c58077055e21c41e484311e6902e6033803900a63d0c3ed89c1198a4ecc4db8d29137233440c880b902da07045568ab31a5e029a0e0cdcd158e2b7c12c8b3e832b425c6548ae681731f6c4db8db3138233149d98b9f137233445988add158a2aac618832b100a1be48ea80b903ed06465aa8b2f15622b8c12c8aca817308d41af80b880a7014c0e080670fb626dca2681450cda34a40ca405380a607040c880670fb626dc694816d05022e3c7f1879f023e4c62098cfe319063e4c19984110261069e57c8fe316ad014e0338053032207043ed89b7034e34a41408b8f064e0a563cf811e838300340c88391007206ec099419180ce003c3ef89b71a5207040c8944d028a09ae336819582da160c1404191838200e4033800f0fbe27044b689b7173e26e4668800d075a04440ca81cb0cda05b40c88b43264205de4dc8ccb0ec61efc0bb41cb838a003c3fd8ddd156e2ba419584eb23c637f4a9e82cd062e07220cac9b919962d545ac911f15c61efc0ca41c180ce003c3ef89b71a522e7c4dc81c504ba06ec72e822702da0a046518b8f176247543d2826d186607040529321103a1634501824a8383003c71987de834f513c40f879f1dbd04ce00683fb10ee0fdc60b405380ce00e43ed89b91996014c7748133028f5134336816d057a2caa099c00d00ce00e4029811102da1f6c4dc8ccb1dd227044b689b71a521aa415e866d1b9a067a029c0670fb626dc69481a700a605b41408b8f0f3e1e94a31811f801a0e441fd8147073250cc0e0409795f62bcc6c68af080a700340d383910072014c43b8097182e53ac28a8b91086a047c099803e823f047c8528294834f019c3ed89c112da26dc69489bf17ae39844dc8ccb04ba003c0e281bb1cba05b413581a70c4a0a045c78ca3044e475403787c5046a34b43528b3f155a072c251428191f64eb20d3c06704ba1f6c4db89b9199626fc7308bd700a606ec0b6826b0ec20a0408f800d1ee6069c40c426b84d61e947f18cae8503019c01c87db136e05b40dd89bf1cc226e4665825d0e0209ac3b080db0b32003440c8c7507fa0d242a8846b093109ae72e800f173e515499088fb1bb6328c64186f903f709b42cd81fa844f2d5409c8af8837706ec10dc00d07d6046c92641bb801a0e641c58b9300ee0abc1764099801a026431b81ba84071944006882d0376204209bc1371661019e00689c700cd07e600683fb24a905361ce814c839f0be40e741e783ce16e2001c00303f2320a100c47b1f2e079e2b180d108e905ae3fd80d113320d3416683e2826f2cd456e8111264d019e0b6800d0c6e019c750818f001e09fc57287df136e34a44dc886915d24254a6c8adf0162407484d8bf1026e23940f783b1058203ba033c36d001a18dc03341398fbe26dc6518b9f0df210445c78f93005604e409a406782d6133c0c78701001a20b400681e700ce09da0f3c00f038a079c72e87df13722e64550907f23a606fa0f3c067001906fe19580831072489450186c904da302c16d90a7020a32d20b5c16b033318dc006416b831e00e400787e11372332c0b581991cba09dc3f089b9001a473c1e68c7518fa437c2948a03203a2e6410a81bf16690666006882d00cd063e1b6870b001904262ac8748815f221c1388109015d025e1f88e4d043a025a04ec7150e2e13140c78ee28053091c1fc402786920b52009c6c70ede0844372400d83fa027400981e70072009c3c2800d183220440cc8b0d15b2050c577840524120b84101402782da004c58787db136e27dc9c88b091d82029a012c029004a009c90889ee838b0aec4f7409d813a07f2079c869199607145e1409d813a03ca0e2d18b18a902760b6809c8343409419c4177937e39844dc886902ed06564df8e61137221a40bb8b5883170fc4409409d8026079c04e8143a5060fcc1cc895a813b004c0f3818b07320e2c9428813031618940a1809d00ee0b8c94283611bce47420c5c18b0139064684a80a5103d062e00983f10341050e0098039131102765898b0f20b62b62009c16d002501ee8ed82268027004c04e807b001e01948d9819480f701ec0fe40c58b26123c135407b8286107c009807b013a4834783879f0cd21e143ac875708720d241ab82d7212201dc03583a90322062ca138201038a51d406284f509ee0e8a0a1c013043601ee009809d208a2c4c906909b00f6236c2068ad9041a0cac1409293162101ee1b683f1028610741e294c900f643e2167c535005d0a0621c86ad238d01ee3c78cbb26aa007429382b2802705b40fe8013241a01ec58741f983f2092a03dc79f002601ec04e8b0915de1f6c4db8d2911ca04d41b682cf05621ad403292b705010b3e3ed89b7173e2c244fb83331f2604e609c8b9885032e4c0e08075285d004e00981fc820304040da41a3874a0b3a009c07b161e004c0d18b1108fe2b62139c5370a7216d2135c3490aa1068e1f8836d083a09ac9268753034509ae20e878d04d501ee03d80f2837f1b240674177940604ea03dc1bf0c920eb40bb81e50cbe039c145807b031905de5898b0f15b2407484686c7065e08540bb8993133e04ea0dfc1fd208a2c4c58784ed0fb610340df89b8813b) (ReplayFast.packedGroup 6 0x97c1e380910e46088c11e86f68123004c033941901aa097c3128acb0ed23164571832b00722cbc58f87671cfe0d6444080ce80db01140368091289a042e336816d16863fbc57a409180420034009810b05ce0f1c0278731073a0114007806707d6050c12f895b0fbe076c0b189b90122066c66880c901aa2ba46838207052e0a4c21a871d1719042e036825d008a003c01c80130fbe26fc7308123090a513408580f31b05048e00680130286048c1e3880904520c1c155806a8247003401c811107d60eb400780670fbe26e462c81c500da0974022802100261fec12f876112b603540b881db02c62ba45928fad03360cac24384330192437c3d682c909b60c5c23b85bc80db0114010801300ce00345ac806d05ce0f1c0a2811f84be03560a1909b081a0832036c06715c60cac01c8b2f008a42045ac8a0b04ba003c0098b1f0fba26e44df89b719a239845eb8b9f0ece051484d86f9023e097c31283c720c60afc2008b5700da05ca022c013016239743c2800f00720084033804521164fb4a0c8abf15ae27cc3ee89b9137e26dc4e08cd117ae2e7c4b68123099e035487e862520c604cc8e687a5048609046548bc90e1a1b3c20c91d5048904ce26691c681ab00341e68c750696123c06a412381620474578819f02da2bd2058c785001a086c1e3838b028d0116006839d008a0b9c3988122808b06ec0068785077e53fc3ef8725137e34f408581a70b12011405890fd078e08a419182ad0552487a022c045051216b426f4123878e048a058c00d18ea0ff4220807d069218f4a7e828c8043004c03380211e8600e43ef89b71a5202c409d8191008609aca264043801a0fec021813308620f14a7581631446256c1e3825e832300341fd8b59028a426c021840d078a0834a75825f14460f1a09dc00d01620fec033801301a743f41e3822d0d0902c6033803900423d0c3ef89c1198a4ecc4b689b7173e26fc73089b919a2004c00687fb211602c409d819102da19b40698e4f15ea457c5a18aad158e2cac206881d1e3e39443b4820d040e0c5c6d741919bba072c59a413b80ce00e43fd813a8163008401c80672116003400987851e861f7c4dc8cd101620f1c1c58147154a2b5c3128c591b1e4fb20a3c2c706ae0e6a058d0fd04360f348424021802607e412e80130db2019c3fd800f02da071401080390fbe26e462c8cd110d204ec058866d0ce619c47278b43155a2cac06984171fde1e8c06b8f1f1ca208d40f582cd115a24cc18b82190b7a1b540f7852b0e9d04ee00787df1372334462c81c515622b8c9b08b2f01ae3c7c72885b723b20b34167402180ce05b400780130fbe26dc694802103764c4c140402180421e140068725080206ec1e394ff0247115487e40218f0a003448381230041047e3b0895b0f9605c4177890d09b5042e5918fe315e102c600787df138225b44db8b9f13723344006944d1da6072c088409d9eda03841aa875c80a70ebc84d4013802602c457d80670321004e058801300ce00340298011013a00e43ed89b91996051c774409d827602c4029800d0026004408587db23aa26fc69e820b023a0e146979225046a216402481a11fc634ac5c7879f0466047c047809d158d08cea888ccd1645082e09d801300a602c408587dd136e00340088b9f1372316408e8d2f0466189410584111a56089e0028b8e84172bcc5e58af083432bcc6668af08217042c006413b80a602c40338af9026e0e1456581a7052a2e3a09bcaf90666282c11340538072019c009811d0162003c72e87dd1372332c6688025044e26fc6528c590ff6014c8458de527da2afc56b8c7d13323d948128b99040207a2029c0670162003c3ee8e5d1372332c6688025044e00e412e87dd1372332c6688025136e2e7c47b91d5244a1be411a827104da23fc44d8c3302622b5c0298af2816306ec0588067034103ce2c48458816306ec0098067001a04ec07980110726416445a8c17040e03240588b251f2e2cd2079c3ad001a003c7ad89b919963be401c80f3026d04ee0dd8013001a0e7409d801120b222d460b8207022203240588f97164904ee0dd800f00ce0eb43ee89b9199621a44df8e610276003401c811101e71f744dc8ccb19a200948ea92251a5e08d40f5827111fe24cc02980f315d104ee5ac9081223e2b8c3df8bf11b8a07bc09d4195832a2af20b5cb93001a097c06d838b058e01da05cc00d07d6046a029ccd118b20cac8128b9902d60d7a009c013017209dc03380130172014c7a187dd028a5134339866d23aa26e491281eb126603cc0fbc16d168502e6009806701722bec0c8c1911da502e60298f4300ce1f744e08cc5136e34a45cf89b900264ecc05c816d05022e3c7c98333082234ac5d88005026a03ec1af8eaa81732e7c5588af9034e508c6418b8f167a08e43cf9087011e0272009c0b900ce004c0d0cb611bba06460b693208027004c05c800d00a63d0c03387dd137226dc4348d2902ee2d6455b816d21ca2d0a0bbd09b0f4610342018bf08027014c0338f5b1372332c05c8ef9138225b44db8b9f137e39846688c59075a3d0c0068039026e07140e586730ce2004c8238b6115662b94566882101ae1da420b84d10341004e4dc8869199605dc84a94d915d2092455e907f244a1d1c5c087490026082c4964177937233440bb8ad104b2)))) (q (q (q (ReplayFast.packedGroup 6 0x325c8b2800d138225b45b289b9192e1ffc5078127016624644df8bd71cc21c140378c5323aa556c17c90bb008b42740a7401b804a0114007801a808b00dc00780d6806f011456e8381001a011459c8b3115ba27fc0128b2f1c461f74316862f137226dc64b8b9f215a475409380ad006d0116012804515ca003c0068b65265e2d543ef89b9192e118c6e5916523aa01bc912955a808b003c02280250037006c0314045801e00340128063005a26e46688c5916ba287c8ea8089065634bc91282711eca40940338eab09fe011402d4089801a009401680b1136d018e0068aed213e2b8a012c02516622b741c0800d16722b74583877513fe1a4c71187dd1372332c64b8081215a200457983db02222b1436d8336804b00940318b0e810b00348054063804a02dc03182b10035018e0068b17004b003434980b7004a02140778a0f16ca2c845af87db0f4a344420589b9137e270464b8d3d17ae33146e59165104204ac031815d024e06bc42e8963114e15f404483cf07a2556c10f84dd094e01241c08124811320840d7808905f21c34254867881df00340428025016e04340774085801a009405b8693099e003c3ee80ef137226fc4db8a0f16ca2d7c64b8e6117ae48f46e591650f4a314c093881f02120f3c1e881b90e1a1f4412180848213022485d81a281df006c06bc00d0fba26e47fe8b6b1892208436280bc804b003406b810d001a1a4c0128b6501ae02dc590840b0fb626dc4dc8c971b96283c8b28127114615f40408afb138233145cf89bf1cc203bc2e69225050a556c09a857f103e1f44881837d010a1d8452d90f3021e2aca077c00d16ca102c3ed89b9192e372c5078b3f01cb48940094025801a035c08680d7016e1a4c00687dd1372332c6688025137e34f400d8b2909fe512c0af80e500c2080206bc00d016e003c06b8b651cf602643ee800d16ca283c4dc89b7192e372c8b29225024e06e46db407b8fbe26fc73089b918b226dc659807b1f16004a02dc00d099e287c3ee832b022e26e44df89b713522b54423883f1996334465290b722aa016c4cc80d903d1035e05b816d0fbe133c380801b001a26e462c8cab136e2d1c65981be816f003457689ef15ca1dd406b8adb0fb611ec90a89b9136e18c43198ccb18b2325c47b8d29209636347cf905f10021b2c36482cd0226049c08c84d9081223146519139016e02d41508adf0ba632d41e7833a81af003c00684cf15ca2bb43ba89ef0d26388c318863302da2b7c06ac7dd136e48944dc8c97100226fc73080831966004c11a82c9126e48c2069c00d03ae0814314829f10a206d200dc7df137231646688c970035031e4db816d016300345ae8d2f143e4ccc0538b4680bf003458b401ba15a02c402f801a81631f7c4dc87d50121017e36586c900b2033c02f834e813b18c42b5409987b618cc06c90308123332c62c8c9714063aac856923d06620c0c1a285b880870f6c8708d9080371f844dc8a030fb626e464b90ad08162e641988303297a2f82009c7df136e34a447280de801b003400989c70026063c04c8199002700e4006801b07f60244069801303ca02e4048801b01aa010a048c01302da0a7c00981b70162006c048800d02c2086c0e08809078e0e4c82c8221013a305a058c013051607941db80e7003602c405ccfef01f902c600683fb00da081c82c835b06c253ac65684311d2e04540c5406d8dca531c0bb401b8072006c036801301ad006e00980e7032606341028091042607fc006809902da06d414f826f01722e4c0b5801b0242090c8bb8ceb061a105c20c8985095a140413840998026063404881e504261e54073406d802601b4048c09102da004c006809903ca271c00983ee813302440068e73018d024601c80130122048407781e502da101c009816d036a03bc1db80e7012204840f287a103263a140e986c5013207941db816d031e063400780b081df004c048816d03320a7c14d40d783ca004c20d4091802605b4048829f01ae37740f240d78122031e009820502da06d40dd8d2b01f9024606380910133180c04c4091818e004c048818d065606641db828b019617e410140cb81ce0a0c85a40c780260244007818d01ce05b40cc83b703ca0a2c32f8039016306d40b381030656064c06b8eab0fae38e4084894b18f6031c2088d0516fa0d3416180ee81230034416850c80db02c41374067999631647558f65204a079a022c35f024e032c10a834e80430e4c0ed80e902a5004e0098021008a019c03680d5289a042c04840d5801a0e4c8f6878f05210246006839316b2051408f838b23d901b6010800d008a00441fd801321fa27f41e38c1508ca3572022c06700da422c0228091289a05b447d4091812200e4033806d008a008406a8625078e0afc00781c50266377441d8f03042e1f7c03791d51372316408e813b02464894812830a827720ec81b4133801e1f7c4e0896d136e2e7c0e28ae9166a04cc33681f682670cac34e869f09d62a1c4e1830a81ab00341f580910072019c036908b008a003c01080130ff6097c4ad80d503b6058c50b8ae915a22cd40cd832b0fba03244dc90df19a20d3c10783171af5048e4e0896d137e39844dc8cd106563e2c352832501b205f41a6409180da0114007801300ce2d6484094190fba26e44df8e6117ae4ef484d80d5081a) (ReplayFast.packedGroup 6 0x6c36c80450d261e941958c250072002412080e3165500266e58ac513d62b1c91e91651d660022067c0fb00890026096812b1166002441c86d1019e08641a740fb84ba1f744dc8c971b9626fc7308cd10d261e94195933f04c6309410a877b22ca38642b487c881f30f9c23440f1a2ca02d409a821481c7314c3d2881f035e1f744dc8c971b9626fc5eb8e6119a2459491e832b082e309425b8e0f01e502d66e59165247a049a050c1a701e202843ee89b919a202046138afd157e2bd43d2824081430974022869301c639743ee80b5008626e44df89b7192e33447308b9f1b96309c85086f901e61e9491280a1074903c602280f10fba26e40408afd157e26fc5eb85cd0d261e94629881f035e090c91281b281e71e94912821481e309742e680450d2602d41018afc816b39743ee8043137226fc4db8c9719a239845cf8dcb184e4894a2782850f4a02d2071c2fd15f9006648d855f003102a61ce82dd00c742241f4811a809f19dc20a8822808b013c0228123021a035c077810b0fb60e344db8b9f0656018c0448243123603fc07d87db136e497c22d4063808a013c085825d01de1f6c4e08cc5137e2f5c730810d071a035c0e08c530376344420c841724be1164336826d0d322174605804d01c6053a022c04f1b8202a40228ae314162d5c565924315621f741958683137226fc4db8043192e2f5c5cf837501f61e946d58f270d9e0b6c095877b0ffe14c488140458152013c6e0804513de2b9c5518abd1eb634440ca8243136e19cc33887d5173e139c22d40458152013c6e0804500c6362c3d28d1118a607144dc89bf065619cc3388417192e398402182711b9603c409340a984ba013c6e080a9212e2b8c5738aa30dd2207c3ee8c530832105c33889bf138208d41368e6117ae331442c8c0b01e61164026814f0d32038e1b78128815309740278dc102da07143ef89b9137e26dc5eb8b9f1a5202a47f08b5715622cf4793832b0206489461583750baa1c0c03c40a99b821f7c4e0896d1372325c0e28f011b9647540548ab52632489469781c90c5a28ca05ac2150ef608fa054c7df137e39843d28c5301e2105c10a404f809e02a408683810036022407787dd137e2f5c6cc811706d20cac4db8b9f04860dd407c940f035626e466880d70246070492f9225103e3c9c6d5870d04e219a40ae86cf093e0bdc2f080b50be2341c09e8fb68153013c08e8045854e01145058fe116ae2b2c921881f0fba314c12081af137e105c5eb81b2808b01144f7909715ce2af4374881f1eb6314c12186730ce226e44df89c1082e09b41388c971cc22f5c4b68c0b224203c40a781270b1218bc9e74045854e018c3d286e90089018e567832b244a010c3418d2f23aa28cc3bd8062808b0a9c3ee87a518a626e44df89c1103e325c7308bd712da19cc3388f011b9603c40e280450651013e007801b04ba047407180a90246070408680d701de06ec62987dd016e0cac20c8417103e26fc398804f0ce239845eb830504e2116479381110d2a418c5cc86cf05ed02a608e80e3075a003c00d825d015227bc84b8ae315ce1ba440f87dd18a62b7c4dc89bf18b2325c73080f108b203cc2bd869515b60ffc3ff8d911c8a11b422381810b7a2b72054c11d01c60454007839d04ba08245058fe116ae314c3ee832b082e10344dc89bf0086325c7308dcb042a14a405483a4842b049c26d828f0fa1082608e80e3001e07143ef89b91382325c4b68f01007204446e386290ef601bc6e592250651038e0d380e303af04cc62980ee834f2b9c7f18ad681c7069c72e800f05fa07143ef8afd137226fc4e087a518a6325c730896d008603c46e580e2837703bc06b87db0376314c0eb8209137d07b64dc808103da2be20f8cc97229a2ec40f8420d96ce285c5a18b2515a20e7c3f0420b8fca26dc5cf942284070204475832d082208065c786f91cea00aa0fcc3a1161107de59a83a1168507b6579808707422bd20f4c3d90379079e23088e10469003600683aa83b300341de41d7801a3e6207ac00d01e9072e00685c4838300347fe41bf801a1d520ddc00d11f106de006865283430034752419f801a13fa0ccc00d062906460068312831f0034188418b801a0c3a0bec00d2aad05ce00694d082d700349984161801a1db20afc00d299d05760069332805b00340164153801a09ea0a3c00d26d9050e0069342827700349874133801a507a092c00d146d048e0068a1e823f00341174117801a2dba08ac00d03b1043e00681d6821b0034576410b801a2aea084c00d167103be0068b6a81af00345ae40b7801a2ca2059c00d168d02c60068b64812300343c94089801a2b52043c00d1605011609590bb05f2302c02240678efe018e3168e1880b71e0440082cd0dc9016606d865c806f05f42234025830a1dd401287d50d8e1b2c37c80371136231c48089090c6a018415083dd082209f47c9401b8072006a012c1850dca41ac16683368037003c00d80e703260094475899d001a075c3ba818d03fe0cac37c9225013200dc02d89cf1d3a018c02c812680c70f6410a90be80b742b48b28126806f09c409a855b1f4d0096006801b01ce075c0c9818d03fe325c8b287750ffe48f46658cd118b202440f681e68037003401b94d1001a00dc012801b16ca4cbc5aa8ae516be1f6c043840b1372)) (q (ReplayFast.packedGroup 6 0xe40c9816d021e0114023c3b503ca048436681b503fe043c1958099112a395c78d89cf0c6219dc33a81e708e501162678009031a00e40c9816d008603f40da81210f4a054c006869303fe043c02282130656090c91280991bf220843688419008e267c4e79121016a474c06740479bee261c48d81490e1901160548023086e0114945807703be058c4c540458f0e0312021c1b5024207fc087832d07a6013c65191d3053a273c4378895069a1b3c36880d100ad008e3c482ea801b0024102810f0072064c314818d03fe05b414f832b01a6104c04c84170832061c0e38e1707b20c2a005cb8f01f90026007800b021a011434980090086022441f87dd136e2e7c0b680b323a60a1491282710072042401180b304fe1f744db91d3173e0a14912826d181634a438080b7214e244c00640238fba26e462c832b008e24044df8d3d0046018413991db08ee0f8c21984df04d231f2011c7dd137231640238909137e32946688123024e18e418d820f18f212ac13a84d5086500363ee89b918b202cc1958047136e474c5cf8285244a09b46058271120208d44df8ca502461c04267800d0046018413983a707c6440c2198c7d103a0302023d1d901b2437a011c0230636049a021c0090036002c0868123008a1c0412e832b02da02cc01c87df1072020c4dc89b719a22e7c659922504e2022c45c8003010e010c08b80a9036e06440f9824a80870cac44086d505ee092caa2400b801e002a01ec77d01a900d63f289c1198a26fc65289b9192e02bc023803503c6200c0bf8183061100d68e98047014a00d409389bf194a04d413888212176073a01ac7df1382331433b80788017002c004801b02da00d44f78adf157a1f744dc89bf18b2325c73091d3244a3b0411a803915ba48141f6801315ae1df489081bd0f3e42541e6803c806b002c004801b02da1f744dc89bf136e325c6688e61173e372c6a6832b050a48941318039006a4edc00993ec806b00d48e98271016a010c09385290ef64a2c70c85310f921e7c547803d82ca046c84440358fba26dc9128b9f050a26fc73089b9192e01143498b2b005602d42068135051e1f243b081d901f20ba2005c16d0016028456f8aa30fca26dc8e989c1198a34a45cf89b9192e31644f7800900361c9412e80450d264894760810304da013456d84a1006a0dd411c803c809b48948e98ec1046a228442c8103099e01440268add025248142be40a180720282005c00b001205b400d8045029a2b6c56f87db136e48946598ec10386227c1368c33173e26fc73089b911ee325c62c89ef04ba03c40988add15ae48ec90280a9212a02b2005c0090036011412e80f105fa07143ef800b137103c60a6846681c7481400940af8efa0c6c40082cd1e8102b6912921b042902963bd85851c3214d4a0240a1838a09743ef89b90102002e4db8b9f137e39846688c970142044491e8285244a002a050caf3050a4894131800a80f33fe441140458012003c02280d7021a05b4059815d0fbe26dc4e08d291d8225b48ea922504da302c00680b71a2643dc6e68186801b1c04267800d214e09fa037cc9b13fd0116007816d0012006c3ef89b9137e27046618c971cc225b402289ef15c6029456f8e8b1b660e8456e805115b6344c4fc80190efa20041648852808b05b43ef89c1198a26dc5cf89b9192e01bc9d98045167a489414291d304e202d401c8b2e808b1f7c4e08cc5276626dc5cf8045137101be0b687df136e2e7c4df8d3d1cc226e46688c970012006c08e806f1a9a01e45658b3d1b960cac912828504c6474c0e18271110a02d40938b2f0ef601443ff8b1f0a6a14c40a084df04d2099c1a78f4b123501be08e816d0fbe26e44db8b9f137e39846688c9704ba01bc6a68079163e2cf46e5832b244a0a148e98043011609c446c81270fde1dec15a40798fbe26e46688d4d136e2e7c022cc97008901be0b687df136e26e46688c970012006c02881ed022235340378b3d016a48940dc406f82da1f7c4dc8cd10012006c6a6805103da04444db8b9f192e31641d08629016a475403790a9015d011691282851b963c0400cd1d504e2453c093400b9b9603c2004c00900160224077810d0142042c1c687dd136e26fc5eb81230382207c41081af173e0e3419582430031002e00480a10216002c05980ef021a0e343ee89b71a522e7c4df8bd71372048c0e08c53103e06bc08180ad1e4e175454b80788017097400480ef021a0284085838d0fba26dc5cf89bf17ae39844dc8cd1008a1a4c2e681c1015a3c9c2ce8821021a042c40f81af00361b6408481b71e3e0b3425b82190ab622c446a800a8143002408680a107021f744db8b9f137e2f5c04480ef024601140e0881f0cd2038c12080b281c717b41218c851235028600d80a1001203bc0868045001e0cac0549293022d028600481d680170b2c3f787d08013003c0048ae718a6425c40f81af0fba26dc6948b9f137e2f5c4f7913b0cea3acc99f8f2704e209b417b8035020a002a004c16d00122d04195804301422b3c341922523a63b0407d8a328143011400d80090656010c0b68b410142038c40f86770cea489407d8a330efa07a207dc9c502b1038e1958b4127c602a455a8d8b136e2e7c5e6840d0f3e4f8c7a7806a819f09c418c81a28013033c3ee89bf17ae26e46688c9702da) (ReplayFast.packedGroup 6 0x3c8c0ea84f28183200c0a18b8f08220ccc3cf9068815301443ee89c1198a4ecc5788abf154a00d457a40978416008a040c00904622bca029ce6b0129012e02580390fba26e464b89b710d2014c3498ccb0102296c30480968133002452d9047151e26d491d8098814b328c0bd408194b618243318801030a2bfc57d86c720d6020204fc23b0541024662586088097012c0b6803915de1f744dc8c5919da325c99193dd100245146518185160e004c584407b9b7e027a025c7dd136e26e464b8ccb02da02443b08609014a02a403d804b0d26025a054c00300a21f744dc8c9701221d843ff816d014a20041e68dbd000a030434985b11996182406b83d50d0214a40c28569011e26fc73087c90f3e0494820871904720362052c00300a21f744dc8c9701221d84665860902da26dc002825d0d1e01ec3498097013f00243ff8801030a2bc45798afb22ca026623d8112812305b43ee89b71372325c62c803919da01ec34980910096025e011804f23a60a7459883330271012e02887dd1372316467689b71a522e7c64b8ccb15e22bcc6df8af515f6025c55f810722ca481452f804a8123000c0b6800500a2036c3ee89b9192e0e44001806b003a093c10e84c70e3e0d6c3cf83cd1dd650f203dc7dd13723164676818f015234ac09b404780060e4c2f681e10186011a028c005014a01440b680910fba26e462c8ced01321d8403d40998006001404c80a48123000c0488005014a1a24028919b0ec21f7c4dc89b718b2325c67693150d2632e404f92250046013c12a8b0681772c1c9348b0c814b02449ee803902da02443ee89b918b233b464b93150d2603341998139161d01ee04887dd1372325c70c8801030a4c5434984cf013e0f545608b0900f62c1a04fcaef0123000c0678761000a00e405d809102fa06c400887df037a26e41e68c970ffe061406f809f0149037e1e580028177000c01c80cf0ec202ec84487890f0e05c497a87df1372325c3ff816d014b029434987df138233149d989b9192e1ffc4db84cf01a22bcc57a863101a902960a1945d0416029206cc7dd1372325c4008ccb0c1226dc5cf8e191906035e00487dd136e2e7c4df8e61137223dc6658afb004b489401240d38f46377484d83af027d014e3319393031e4cbc89a805302ad033e0018005017602663918098817702ec01c87df138233149d989b71372325c067869302da0334068c023009e474c14e820b1555033e00287df136e2e7c0c780c1097e2a0a066c7df1372325c62c84cf15e636fc57a89c5240a0352062c0031de601aa060c7dd136e34a414087dd138233149d980a5041602a205dc011000502d610884d8815f2ac46e38aaa81531f7c4db8b9f1372325c59e8b3f12de44fc5d89221229a10448e18127078102965588d2b155902863a687dc8137000c24880ed0bfa172c04a86dd231e39aa040c00915f601ce02d84d8800b450400281d6808f000c0f083930bda0542002c0a1000a011c052836300e6026a023c003008e0284349800500720204955925481031f744dc89b718b2325c5cf802319da02040278174814b511c023409b80f20d2404d90892651026e04d8383175a0aca050c16d2626011a04cc6f7044a01aa040cb33271e24fa03cc07521120d248994063976226dc5cf89b90822089a030c003255601dc116805786b6000a026c80d0005011e0b68af50fba26dc01c8d2915e623944dc8c9718b248144df8e6113e62bf40078045a44a037a018c00307261d7a007c7a52435001600280ef010e003c0584005800a1512007c6c52195001601c8005001e284c57e8b4116660ccc3ef83a10271003e01c80050d8a1f744dc89bf136e332c62c8c9711ee2f5c687805b184612940188693001e010e57a80e315e500c63ee89bf17ae308c4dc8ccb0d8a325c02d8d0f18b2001407a81f10019003e011804f0a8e0f5c0058802801b2cf40718b2e800b00342e68087000a1a4c018400d8b9a0034349800f15f600c63ee89b7004710441998b9f0401003e00686930b9a215c3ef89b715fa10441998b9f260a470c65c800e80374e3c0e8400d801a2d7c5aa8afb141e1382006c7df138225b44db8b9f1372325c2ce801b15fa2d5c599913f0c5245346978067209e0ccc006401b8fbe26dc5cf89bf17ae26e464b8ccb0b9a1b1415c8c2300b6129407a81f128620ccc007c6f9096d001609180ef010e02c406b81330d8a0ccc99f87dd137226dc47b8b9f104232e45068bb119063e4c04581c3000a0334466889f204e09f445d8be0801b470c519400b82f23b1a004c33d0007002400181fc80130024005800305621f744dc8c9713ee00e458380b5136e48940dc816e8017000c02f400995b2000e007800902da06d4001865f00160eb40f2810f031a0cac01c81930132474c6ee8677244a0cac0ff810f04e2226c05a815b139e275481788950daa01a405d400b8012002a001c01b001a000c013928b00c600c2001c00902da06d40068701031a043c13780fd04ba0cb404088eb009e328c8e9808b038622e444f8003119e04c2006c009031a00e40c9816d008603f40908153001a043c0228047036a074c0c98d110cee474c25487a503fe043c0118213048648943868271130a325c05a40239a2219a40548023034a10dc013807703be117c96240278f0e009a022c009031a))) (q (q (ReplayFast.packedGroup 6 0x44d4363805b1b5a1362002c005000e1ad4003800500ca000c002837b002e40cc02e800700be1a2412e816d104600649c8869300a10066002800700be1a2458787db10461dd44dc89bf1996325c73080911bb608dc5848023160d005e8a08007800a005c7a180030032001c00b800506f60b140318011003a00ac3ed89b9136e316464b914522964594651802119da049c1c281b9158d008600180550bda010c010836300c100c61c28ac280570e14562401d80c6011c3ed89b91da6316464b806f0149006600b80051e86000c00c8693002e001c00282c500c600440b683850055001e00b80051e8600141bd8017000e015400e80310031007600181e11b2d006600b800500c6005c00287db1372325c66582c5008e45345d880911946451400c4007800603b46de92ab000e065a00bc00504ba005c349804b003a012402b8053009e00549e987db00e21dd490a89b9137e133c8e586330c62332c73083d50c12328c26d81270f9610cc49c87ab0b1501c6004805300ae4f4c3ed8775242a26e48e586330c62332c089838705b10126001801d0096005c349825d023a007c00a816d00a21f6c04381330162042405b80b3137e26dc4118cb31a7a19dc5c79225026a09b4484885d0092096a028c7db1372332c64b807b005700243ed89b918b233b44db88f7192e332c8a28ca300a245948a5812708223b4c0dc802b16362cfc0d4847b0eea044c763405180121f6c65189b9192e4514665819916322cc43ba91cb07ae03ac2b48432803b000c002805d00ae012c13c93d30eea0dec6b6800310020f3404a8da3003a024a025c04b03ad013e028800480970014025804f00e205b43ed89b918b233b44db8d29137e2f5c64b807500f22d0459983ed19463b048e9823480f31f6c4df8bd7136e34a47f1807595fa2bd457887a51c922082038c00304560dec0089118809f000c025825d000a03d40388173003e06840eb87db1372325c8a58fe3009b00243ed89b9192e332c5af916508f61dd408991ca8097001402e80711c8a01349f1859d1779008e027829c802f012c00a825d02da008c01c87db1372325c62c8017031e33b42088ed3197252ec99092150eea0234a2e8155165d008e00180050022015c01193d30072427c029404b800a012c011944f0cda05b41c38aac80e30e1c0df404b8006007c0b693812786104402540178266005a031c385011101760a5800280af0e1c0854053870e2aaa028c3871549012e00288fb15ea2bc441183671d85011e1c28aca80470e1c5584005800a021c3ee89b9136e23dc5cf8ca302660ccc7f78c831f261be465c81c30116227c466833304fa07d415082c300ba43ba00bc15d1045002e0058002800b014402580390fba26fc73089b9192e001408f8023002e1ffc40086930c4a06141e6804716262c1c3d1909b1bba485c90d81af1bb642ec25b89f70025011e001816d241a3c1c3cf8669008e1d5c1599089031239ac035404780060d246ce93c10d7e1ae460a94a90349008e01c87dd136e26e464b8c59000a011c349920d0efa33b43d68aef0046038c5834047800a1a245868ce702dd005e00280ba801703b402940058fba26e464b803905a61f744db803900c6002c3b087ff000a200400b83d5030a1a4c0388046808707841be85ed0085011e59a922500f1010e02386bb1b3a0aca00bc00b0ec200e457f87df037a35c44dc89bf030a325c7308016800b002c03186930072012c00287890f0e05b43ef89b9136e316464b8ced002a006c06880a880374bd4001401580061c94a92400b8fba26fc73089b9192e00e400588010ffe061400a801700363fbc50b401b80721f744db89b9192e002c3ff8801030a00544df8e61002e0f540318693194601e4055401580060144025800523361f744dc8c970016200400a83d518b200e40318ced136e2e7c3ff8185137e34f473086930046328c00d801302322c64562938f0ad214d40a091531ea50056001804b000a466c3ee816d1372325c0058801079a26fc73080a900860e4c90d80570f3e089400a80f680171f744dc8c5900721dec3be800b0ffa01d41eb8ced0fba26e464b840f003700e43ee89b7173e018c3498ca3003601e600980228037328c9c7801b23c2037203ac7dd1372316401c808080171f744db89b911ee325c62c80630d2600e4401816d19da010c6518023009e474c11a800b0231010e3ee89b918b200e46768c97244a010a038c185137221a4069401780122bcc57f80170f46486c7d4406380a200e43ef89b7173e26fc73089b911ee325c031876110021ffc0a1941507aa328c0388ed3171e320c7c984110666376c0d6826d026a30cc44d88c70262027c13e40718f46377484d8341187e376c20a8a0b0539018e01c87df138233144db8b9f137e39844dc88f7192e012c00280631c32050c6518fef1da63e4c0b08ddb035a01c411a80af27660eec04b406380721f7c4e08cc51372325c03193b300ea0514a2693b1176219c45c7829d151d01d601c87df1382331403193b3136e34a44dc88f7192e03043bd877d00ea05b414040758fbe26dc4dc8c9719460f5c769817b024e06e4011406380721f7c4dc88f7192e012c002811d00e205149d88d2b00c501c600183932336045406083cd00ea01c40ed8f2280eb000c06d83932336018403a80790692) (ReplayFast.packedGroup 6 0x2c01c87db137221a400b8b3101022cd200bc00700121f6c4dc89bf1cc2002c64b866327263d0c0b681851996024400283ad0c62014416480170031002e00480070072001400e82470016472c1e6806b054a00da005c00b000a02340b4876105aa01ac1a480491c990076002800b001f00c403582b71c9a3c641c7874304a1002600e8009001d0076002800b00d600b418f401996c2411c90b40178fb626e464b9393059a198c3188629030a296c665809100b6417c06a8aa0801f2c3c00393871372325c6658a5b00ca005c050400b801e002c0038f430fc226fc5eb93110fc226e46658d0f192e3a8452d8005075a38648e5805b20d60614028400f810a0014018806b1e323934206838f10421e7c5f9400b810a0026003803900560312003c00f000a016400380090d6a006470c8625007249f44dc8c9710020f3400e89bf1cc231646768b0722ca061400583ad1582014415f912100ee009c822401d82c601040ee819a8033001c01c80090d6a49f4583877d137231646768c9700864814072400b803a0064004803905be010c00387db136e34a447289b9192e45948e58c5923b232cc4df8e61199601643498005075a2c3c560805114be0c6c89084330f5a1aca004c00b004a01bc12e8039005e006416f8043000e1f6c4db8d2911ca26e464b9165239631648ec8cb3199601643498005075a2c3c0288009244a0b2423d80a2808705b40038b08803300e400c402f80160094037801d800e4f72005c00b000e00bc93e8ac10d6a26fc730804520a64482005c02f003a01640038005008617e402786b51c32189400585cb09260122027c0590bf2010c017801d000e025c35a86250fba172c4dc846d192e20041e68075040e0734587402f80da01cc00ec01d000e00bc93e86b50efa2b04022c16d137231646768c97000e51f40278b09240a19dc022404f937231646768b2b166643a4120401d805e01b40b68007000a026c35a8765003a0832017c06d0ec205b4002802500ce00bc0388061009e1bf4064846d09124f043ed805d137226fc8f88c5917ae16e45f340739d9a01ca02cc087000e024c02c808b0ffe273c661927d004a01ba045c087012605b400380390ec20154045405980b200e4049800723960f345ba808f1619016601c8005010e024c0b6945d000e1d8429c87650efa015489a86b524fa01644dc819d18b2325c16f922523a608d4006862f0231024e04980951add025e00386b51c3102560038039265e05b4a2e87db136e4e4476082df014d024e01c809302da00e40cc87db000e0042049c775265d023e0039269160d02363b080590275021e01c816d000e021c045d27d00220062043c06d02da001c0028025005e01cc03083cd239601ac3b086fd1ffe14fc8f8406d800e4c22001c06d000502060bb8002805300a400140098012044a03dd29b000501e6213800280eb3a4c0014073a026000a038d1b3000501be819800280cf1bc400140639cd6000a030d1ed00050176070800280ab466c001401f803e000a029d5550005014600484d8809f496c001404da576000a025c9e1000501268f28002808f3144001404381da000a020c0e9000500fe5c88002807700241ee403786ba000a018c3e5000500be1158002805b0874001402b8722000a012c397000500861c98002803b000c12b9555012900660038b06802f2c4c00486c70ffe061400283ad22fa41ac039401183f22c32007c05f000f000c00380050bd201aa003c003000a22d400b8007021202c4044800f00221f6c05b819f137226fc6658c591cc234f45e580b70212297c34981230032512c01740198eee16148b88140801f001c05880c70059001e0048003002e00140038693116a0eb400c87db1372332c62c8c97012245940078e2d0ffe475c223400f8006002400b8005000e22d434980190fb626e464b801d22ca332c04889bf1cc20eb4319800f2726411c90d84d8801f00240018005116a005c0038693003218cc00e80110fb626dc91289b9192e459456683851642332c0488b9f137e2f5c6528e61011e0eb401091cb09b2448400792530f3e33745af402180061d843be803f16be00ec25384192ab500760018017000a001c00888b50d2600643ed89b91996024464b801d242a18cc0048c59199648ec23d8005075a1dd48e5905f016a044a00ec693006227ec711877522ca18cc06a816d163500664ff8b3100561f747118775137226fc4db8ccb192e23dc7308b9f1002002401240078006005c00288b5075a00443ed89b91382332c62c8c9712da001c00c801d0042002400283ad141e2d549978dc70b1238b48b280370d4900860018009000a0eb491d8021007e1d848e586091b8e1ffc82f818509b208445654021a38a05aa00ec03116425054711401980121f6c4df8e61000a0eb44ff8ac5166200ac58c8b2f03321bbc3ba80670c5e13648e540178006001445a8111003e00640cf87db137226fc6658bd7028e000c00f80b70162005c07781c102da394c0af40198006002400f8005116a044412e83ad0fb626e44df8ccb18b2325c730801914b6198c9c986090c6618c426c809924350066001801f000a22d43ed89bf1cc226e464b8c591996044412e80170342343c902923b009a003c079401780060f94020803e800f002452d8663066a18249979415030a)) (q (ReplayFast.packedGroup 5 0x6d4003800101fa004407387750426328c0e991d3032601fc20880130196377c6fb86c90d96417c0348fb104c20dca00ac001099e00e40c980fd02da06d403f80150d26001c00480010822004407387750426328c76091d3046a0a74009893713a227246ef8df7112a398412986c900d23ec41b9826504c21f4c375847d0b150056000812e8023002c0008011002a07f2008c0110016000400781fc8023000400b80fd00fe00e45c78001050e000400687ab0f5a064c073801104ba032c00986c90d96377c6fb894d00d2174c7d8867703f5005e00081fd0016003c000816d003e097407e803900fe2e3c00081b50326059c08180e70f5a1eac0098df7129a22547d881010c1a3832009c0070012273c0114011800e002c00087610eea0154073400d8e02002e00081fd0002001c09087a502a600e40c9816d036a004400681e51fc603f402382131b3226144c38c97133e1ffc9129121001500360008121001a054a008c007000204840a983b5001b00640008fe301f9002e006800b1e35003600380090c6218cc093400b8cee19d41384009800207fa003c001021d001649b91288003000402f80050062000400380390012002c00781172136103401f94eb0039002e00380010216048c004800501de015c3f089bf136e2f5c5cf81c118a6017c20c80470112090c654855f00661c32000c0010012002c00380648017001400380471e850006000800902da005c3ee89c1198a26dc4dc8c9718b200e40088693000e4ecc5838b13154e2c2465992050106079c32788a1100215f41e6800b14c500060008005001205b400a8017000e1f744e08cc5276626fc73089b9192e31641d68039001a1a4c0129165004e48140098f310f46486c02840138fba26e464b8c59240a459400389c1198a4ecc55b8ad1244a00d401e8012804f07645a18ddd213648941514025800a0eb45478b2b166a486c8e98ec11e6238ec0f3818511fe00ea00ec06300d5003600b80070fba270466293b3137e39844dc8c9718b22624912801d2102486c006401d9372325c86281f6802f00240008017000e001401c801d048e012c035401180222c1a00ec32100d5005e00b80018012001c002801d1b0610340008031007e058c01c80df00d500065888001162500760048005003301ac02982b704ae093400c80470092108a00cc78700f9002e06480788013002402f8009016200141d6800b022e062c3ed89b9199621a40a381cb18aa377484d82f5058207bc496400b8016005e00780048017002405880ef0d8a314c3ed89b9137e2f5c05e8cea8013001c01c87db1372325c0059393079a00240028029000a) (q (ReplayFast.packedGroup 4 0x64c00291d3002a273c4e88e9d1cc223a491d87690f923b0441081e702320a3c206863311fa0f0c2da8299017d0016005800f00220034000801302da06d4018865f000a273c4e8894d11d248948e98ec1104207ac206891d07860a643a486d30daa429c03485d4800b002c00080070012004400780390326004c0b681b5075a197c7988e3b218a45940c2805105860b24002874b0e921b4c91291d31d821bcc287400580160004008800f0cbe21a44ce91d31d82079c0024015801600040048007001e004401c81930006004c0b681b5008e084c1d6865f1e6238ec8b2818500a20b0c8908ddd133a269c33a867710d20bfc3a5874903d6369a009c00101720042001c00103fa002c0008007001e004400980fd0516039c01c8193002a084c04e80030422005c4e888e90101005e00080110016001c00480e71d1e4e4c3198050802b002c0008011000e002432f828b0072064c073825d002a074c6b18e9b013a2f3c665863313a2267405640158056007c06240138016000432f8b8e8023002c00081e4801f002c00380010769002e00081fd0016003c00081fd000203f400a8011042605b40da80390326474c0098e9d1bee424c0b380170f0e1e2400d4017800200840c9801500d601ec17d804c802b00040fe800b001e000401c801502da) (ReplayFast.packedGroup 1 0x207f400580010012001c008800f0006197c0098047006205b410981b50072))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473539 : (runProg 6 (evenMask 217) (s2473539,get4 s2473539 0) p2473539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h45 h52 h56 h58 h59 h61 h63 h64 h91 h105 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473539 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2266⟩,⟨⟨(R u7 Z293 7),Z3413,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z3995,Z986,Z986⟩,Z1716,Z2413⟩,⟨⟨Z481,Z3599,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2594⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1379 27),(R u56 Z2019 56),Z2771⟩⟩,⟨⟨⟨Z35,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨Z876,Z3936,Z876,Z876⟩,(R (R Z1583 u91 91) u127 127),(R u105 Z2320 105)⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R Z2459 u64 64)⟩,⟨⟨Z529,Z3653,Z529,Z529⟩,⟨Z1194,Z4106,Z1194,Z1194⟩,Z1892,Z2675⟩,⟨⟨(R u7 Z694 7),Z3829,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R u121 (R u105 Z2098 105) 121),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3957,Z905,Z905⟩,Z1628,Z2358⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3514,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z1063 6),(R Z4035 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2486⟩,⟨⟨Z568,Z3710,Z568,Z568⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R u105 Z2147 105),(R (R Z2856 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3372,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3975,Z953,Z953⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨Z450,Z3566,Z450,Z450⟩,⟨(R u70 Z1100 70),(R Z4054 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2560⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨(R (R Z1320 u89 89) u122 122),Z4148,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨Z784,Z3900,Z784,Z784⟩,(R Z1504 u32 32),(R Z2221 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3198,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,(R Z3922 u45 45),Z847,Z847⟩,Z1532,Z2270⟩,⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z3999,Z993,Z993⟩,Z1725,(R Z2429 u127 127)⟩,⟨⟨Z496,Z3620,Z496,Z496⟩,⟨(R u71 Z1148 71),(R Z4092 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u56 Z2028 56),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3943,Z884,Z884⟩,Z1615,Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3475,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1754,Z2468⟩,⟨⟨(R Z552 u44 44),Z3660,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1215 u120 120),Z4111,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1905,Z2682⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),(R u121 (R u105 Z2106 105) 121),(R u56 Z2813 56)⟩⟩,⟨⟨⟨Z162,Z3327,Z162,Z162⟩,⟨(R u27 Z916 27),(R Z3961 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1634,Z2362⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨(R u6 Z1071 6),(R Z4039 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R u57 Z2496 57)⟩,⟨⟨Z574,Z3716,Z574,Z574⟩,⟨Z1286,(R Z4132 u45 45),Z1286,Z1286⟩,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),Z2161,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3981,Z963,Z963⟩,(R u105 (R u65 Z1681 65) 105),Z2382⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨Z1110,Z4058,Z1110,Z1110⟩,Z1830,(R Z2566 u58 58)⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,⟨(R u27 Z1333 27),Z4155,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1993 71),(R u56 Z2757 56)⟩,⟨⟨Z791,Z3904,Z791,Z791⟩,Z1510,Z2254,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3205 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3926,Z858,Z858⟩,(R u63 (R u27 Z1547 27) 63),Z2274⟩,⟨⟨(R u71 Z303 71),Z3434,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4003,Z1000,Z1000⟩,Z1733,(R Z2434 u127 127)⟩,⟨⟨Z513,Z3637,Z513,Z513⟩,⟨(R u71 Z1155 71),(R Z4096 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1878 u5 5) u45 45),Z2630⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z2042,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3311 u120 120) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3947,Z894,Z894⟩,Z1620,Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1769,Z2476⟩,⟨⟨Z556,Z3668,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1439,Z2117,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z188,Z3335,Z188,Z188⟩,⟨Z931,Z3965,Z931,Z931⟩,Z1638,Z2367⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z578,Z3722,Z578,Z578⟩,⟨(R Z1294 u58 58),(R Z4137 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2729⟩,⟨⟨Z768,Z3877,Z768,Z768⟩,Z1487,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3385,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u52 52),Z3987,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1698,(R u63 Z2390 63)⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1834,Z2583⟩,⟨⟨Z633,Z3767,Z633,Z633⟩,⟨(R (R u27 Z1344 27) u59 59),Z4165,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2258,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3930,Z868,Z868⟩,(R u63 (R u27 Z1553 27) 63),(R u105 Z2309 105)⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4009,Z1004,Z1004⟩,Z1743,Z2444⟩,⟨⟨(R Z525 u91 91),Z3644,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u56 Z1170 56),Z4102,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R Z2062 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,(R Z3953 u32 32),Z898,Z898⟩,Z1624,(R Z2353 u45 45)⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4029,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2482⟩,⟨⟨Z564,Z3690,Z564,Z564⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R Z2696 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3351,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z3969,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z440,Z3550,Z440,Z440⟩,⟨(R u70 Z1093 70),(R Z4050 u32 32),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1821 u44 44),Z2541⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3746,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z775,Z3895,Z775,Z775⟩,Z1499,(R (R Z2196 u41 41) u59 59),Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3401,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3991,Z979,Z979⟩,Z1705,(R Z2404 u45 45)⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),Z2005,(R u56 Z2766 56)⟩,⟨⟨(R u1 Z808 1),(R Z3914 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,Z2262,(R Z3104 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2267⟩,⟨⟨(R u7 Z294 7),Z3415,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z987,Z3996,Z987,Z987⟩,Z1718,Z2415⟩,⟨⟨(R u27 Z484 27),Z3602,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2610⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1383 27),Z2022,Z2778⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3940,Z878,Z878⟩,(R (R Z1585 u91 91) u127 127),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1749,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z530,Z3654,Z530,Z530⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,Z1895,Z2676⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,(R u121 (R u105 Z2100 105) 121),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z907 27),Z3958,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1629,Z2359⟩,⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4036,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,Z2487⟩,⟨⟨Z569,Z3712,Z569,Z569⟩,⟨Z1275,Z4127,Z1275,Z1275⟩,(R u70 Z1941 70),Z2707⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2150 105),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3976,Z954,Z954⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z451,Z3568,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4055,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),(R u56 Z2754 56)⟩,⟨⟨Z786,Z3901,Z786,Z786⟩,(R Z1505 u32 32),Z2250,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3199,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3923,Z849,Z849⟩,Z1533,Z2271⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,Z4000,Z996,Z996⟩,Z1727,(R Z2431 u127 127)⟩,⟨⟨Z501,Z3632,Z501,Z501⟩,⟨(R u71 Z1150 71),(R (R Z4093 u32 32) u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,Z2033,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3944,Z886,Z886⟩,Z1616,Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3477,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1760,Z2470⟩,⟨⟨(R Z553 u44 44),Z3661,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4113,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨(R u7 Z703 7),Z3835,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),(R u121 (R u105 Z2107 105) 121),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨Z921,(R Z3962 u45 45),Z921,Z921⟩,Z1635,Z2363⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1796,(R u57 Z2497 57)⟩,⟨⟨Z575,Z3718,Z575,Z575⟩,⟨(R Z1291 u58 58),(R Z4133 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1949 70),(R Z2724 u61 61)⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,(R (R Z1480 u89 89) u125 125),(R Z2169 u122 122),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3380,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z965,Z3982,Z965,Z965⟩,(R u105 (R u65 Z1684 65) 105),Z2387⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4060,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1831,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z625,Z3761,Z625,Z625⟩,⟨(R u27 Z1334 27),Z4156,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,Z1511,Z2255,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3206 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3927,Z860,Z860⟩,(R u63 Z1549 63),(R u105 Z2303 105)⟩,⟨⟨(R u71 Z308 71),Z3436,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,Z1736,Z2435⟩,⟨⟨(R Z521 u91 91),Z3639,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1156 71),(R Z4097 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2639⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,Z2048,(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3312 u120 120) u127 127),Z88,Z88⟩,⟨Z895,Z3948,Z895,Z895⟩,Z1621,Z2348⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,Z1772,Z2477⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4117,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2135,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z189,Z3337,Z189,Z189⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1639,Z2368⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4045,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨(R Z1295 u58 58),(R Z4138 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2730⟩,⟨⟨Z769,Z3878,Z769,Z769⟩,Z1488,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3386,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u52 52),Z3988,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1699,(R u63 Z2392 63)⟩,⟨⟨Z469,Z3579,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1836,Z2586⟩,⟨⟨(R u6 Z635 6),Z3769,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2002 71),Z2762⟩,⟨⟨(R u1 Z802 1),Z3911,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3933,Z872,Z872⟩,Z1562,Z2311⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4010,Z1013,Z1013⟩,Z1744,Z2450⟩,⟨⟨(R Z526 u91 91),Z3645,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u56 Z1176 56),Z4103,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z682,Z3826,Z682,Z682⟩,Z1417,(R Z2063 u120 120),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z900 27),(R Z3954 u32 32),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1625,(R Z2354 u45 45)⟩,⟨⟨(R Z391 u41 41),Z3509,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1053 u69 69),Z4030,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,Z2483⟩,⟨⟨Z565,Z3696,Z565,Z565⟩,⟨(R u57 Z1235 57),(R Z4123 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1926,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),(R (R Z2142 u41 41) u58 58),Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3352,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z3970,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨Z442,Z3551,Z442,Z442⟩,⟨(R u70 Z1095 70),Z4051,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1823 u44 44) u52 52),Z2547⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3749,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4144,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z777,Z3896,Z777,Z777⟩,Z1500,(R u105 Z2198 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3408,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3992,Z980,Z980⟩,Z1707,Z2409⟩,⟨⟨(R u27 Z477 27),Z3595,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1842,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2011,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z811 1),Z3915,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2263,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3182 u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3920,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2268⟩,⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,(R Z3997 u45 45),Z990,Z990⟩,Z1720,Z2419⟩,⟨⟨(R u27 Z490 27),Z3603,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1144 71),(R Z4090 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2613⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1384 27),(R u56 Z2023 56),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3941,Z880,Z880⟩,(R (R Z1586 u91 91) u127 127),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,Z1751,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1212 u120 120),Z4108,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨(R u7 Z697 7),Z3831,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),(R u121 (R u105 Z2102 105) 121),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨⟨Z141,Z3324,Z141,Z141⟩,⟨Z911,Z3959,Z911,Z911⟩,Z1632,Z2360⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3517,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1067 6),Z4037,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨Z570,Z3713,Z570,Z570⟩,⟨Z1277,Z4129,Z1277,Z1277⟩,(R u70 Z1944 70),Z2713⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),Z2154,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z956,Z3979,Z956,Z956⟩,(R u105 (R u65 Z1675 65) 105),Z2380⟩,⟨⟨Z453,Z3569,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4056,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,⟨(R u27 Z1327 27),Z4151,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1988 71),(R u56 Z2755 56)⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,Z1508,Z2252,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3924,Z854,Z854⟩,Z1534,Z2272⟩,⟨⟨(R u71 Z301 71),Z3432,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4001,Z998,Z998⟩,Z1730,(R Z2432 u127 127)⟩,⟨⟨Z504,Z3633,Z504,Z504⟩,⟨(R u71 Z1152 71),(R Z4094 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,Z2038,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3945,Z889,Z889⟩,Z1618,Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1763,Z2474⟩,⟨⟨Z554,Z3663,Z554,Z554⟩,⟨(R u57 Z1223 57),(R Z4114 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),Z2687⟩,⟨⟨(R u7 Z704 7),Z3837,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u121 (R u105 Z2109 105) 121),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨⟨Z164,Z3331,Z164,Z164⟩,⟨Z925,Z3963,Z925,Z925⟩,Z1636,Z2365⟩,⟨⟨Z425,Z3524,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3719,Z576,Z576⟩,⟨(R Z1292 u58 58),(R Z4134 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3875,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2170,(R u56 (R Z2882 u52 52) 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3382,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u52 52),Z3983,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1693,(R u63 Z2388 63)⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4061,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1832,Z2579⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1336 27),Z4159,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2256,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3207 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3928,Z863,Z863⟩,(R u63 Z1550 63),Z2306⟩,⟨⟨(R u71 Z309 71),Z3437,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,Z1741,Z2437⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨Z1158,(R Z4099 u32 32),Z1158,Z1158⟩,Z1880,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R Z2060 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3314 u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3951,Z896,Z896⟩,Z1622,(R Z2351 u45 45)⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1773,Z2480⟩,⟨⟨Z560,Z3675,Z560,Z560⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4118,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1923 6),(R Z2694 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z190,Z3339,Z190,Z190⟩,⟨(R Z945 u91 91),Z3967,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,Z2369⟩,⟨⟨Z434,Z3547,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,(R u57 Z2506 57)⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,⟨Z1306,Z4140,Z1306,Z1306⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨Z771,Z3879,Z771,Z771⟩,Z1490,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3388,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u52 52),(R Z3989 u32 32),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1701,(R u63 Z2399 63)⟩,⟨⟨Z471,Z3589,Z471,Z471⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3773,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2003 71),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2260,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z3231 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3934,Z873,Z873⟩,Z1563,(R u105 Z2313 105)⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4011,Z1019,Z1019⟩,Z1745,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨(R Z1184 u32 32),(R Z4104 u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z686,Z3827,Z686,Z686⟩,Z1418,(R u121 (R u105 Z2093 105) 121),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3955,Z902,Z902⟩,Z1626,Z2356⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4032,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,Z2484⟩,⟨⟨Z566,Z3707,Z566,Z566⟩,⟨Z1269,Z4124,Z1269,Z1269⟩,(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R (R Z2143 u44 44) u58 58),(R (R Z2853 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3973,Z951,Z951⟩,(R u1 Z1656 1),Z2376⟩,⟨⟨Z443,Z3563,Z443,Z443⟩,⟨(R u70 Z1097 70),Z4052,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1824 u44 44) u52 52),Z2548⟩,⟨⟨Z609,Z3752,Z609,Z609⟩,⟨(R (R Z1318 u89 89) u122 122),Z4145,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z778,Z3897,Z778,Z778⟩,(R Z1502 u32 32),(R u105 Z2207 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3410,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3993,Z981,Z981⟩,Z1710,Z2410⟩,⟨⟨Z478,Z3596,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1844,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),Z2016,(R u56 Z2768 56)⟩,⟨⟨Z814,Z3916,Z814,Z814⟩,Z1522,Z2264,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,(R Z3921 u45 45),Z845,Z845⟩,Z1531,Z2269⟩,⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z991,(R Z3998 u45 45),Z991,Z991⟩,Z1722,Z2421⟩,⟨⟨(R u27 Z493 27),Z3613,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1146 71),(R Z4091 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),(R u56 Z2025 56),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3942,Z882,Z882⟩,Z1614,Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,(R Z4019 u32 32),Z1032,Z1032⟩,Z1752,Z2465⟩,⟨⟨(R Z551 u44 44),Z3658,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1213 u120 120),Z4110,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1901 u69 69),Z2681⟩,⟨⟨(R u7 Z700 7),Z3832,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),(R u121 (R u105 Z2104 105) 121),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z161,Z3326,Z161,Z161⟩,⟨(R u27 Z913 27),Z3960,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1633,Z2361⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3519,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R u57 Z2493 57)⟩,⟨⟨Z572,Z3715,Z572,Z572⟩,⟨Z1280,Z4130,Z1280,Z1280⟩,(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,(R Z1478 u125 125),Z2156,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,⟨Z1105,Z4057,Z1105,Z1105⟩,Z1829,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,⟨(R u27 Z1328 27),Z4153,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z1991 71),(R u56 Z2756 56)⟩,⟨⟨Z789,Z3903,Z789,Z789⟩,Z1509,Z2253,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3925,Z856,Z856⟩,(R u27 Z1545 27),Z2273⟩,⟨⟨(R u71 Z302 71),Z3433,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4002,Z999,Z999⟩,Z1731,(R Z2433 u127 127)⟩,⟨⟨Z507,Z3635,Z507,Z507⟩,⟨(R u71 Z1153 71),(R Z4095 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1874 u5 5) u45 45),Z2627⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,Z2039,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3309,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3946,Z892,Z892⟩,Z1619,Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,(R Z4023 u45 45),Z1039,Z1039⟩,Z1768,Z2475⟩,⟨⟨Z555,Z3665,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4115,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,(R u105 Z2112 105),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z187,Z3333,Z187,Z187⟩,⟨Z928,Z3964,Z928,Z928⟩,Z1637,Z2366⟩,⟨⟨Z428,Z3543,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4042,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨Z577,Z3721,Z577,Z577⟩,⟨(R Z1293 u58 58),(R Z4135 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨(R Z763 u32 32),Z3876,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1486,Z2188,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3384,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u52 52),Z3984,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1695,Z2389⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,⟨(R u7 Z1118 7),(R Z4077 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,Z2580⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1339 27),Z4160,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2257,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3929,Z866,Z866⟩,(R u63 (R u27 Z1552 27) 63),(R u105 Z2307 105)⟩,⟨⟨(R u71 Z310 71),Z3439,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4006,Z1003,Z1003⟩,Z1742,Z2439⟩,⟨⟨(R Z524 u91 91),Z3642,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1163,(R Z4100 u32 32),Z1163,Z1163⟩,Z1881,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3816,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R Z2061 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3315 u120 120) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3952,Z897,Z897⟩,Z1623,(R Z2352 u45 45)⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,Z1774,Z2481⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4120,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1924 6),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3341,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z3968,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z437,Z3548,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1820 u44 44) u52 52),Z2511⟩,⟨⟨(R Z601 u5 5),Z3743,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1309,Z4141,Z1309,Z1309⟩,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3390,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,(R Z3990 u32 32),Z978,Z978⟩,Z1704,(R u63 Z2401 63)⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u7 Z1126 7),(R Z4081 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2004 71),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z806 1),(R Z3913 u32 32),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2261,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3935,Z875,Z875⟩,(R (R Z1582 u91 91) u127 127),(R u105 Z2315 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨Z1191,Z4105,Z1191,Z1191⟩,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3828,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,(R u121 (R u105 Z2096 105) 121),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z903 27),Z3956,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1627,Z2357⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1780,Z2485⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨Z1271,Z4125,Z1271,Z1271⟩,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u105 Z2145 105),(R (R Z2854 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3357,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3974,Z952,Z952⟩,(R u1 Z1659 1),Z2377⟩,⟨⟨Z448,Z3564,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4053,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1825 u44 44) u52 52),Z2551⟩,⟨⟨Z610,Z3754,Z610,Z610⟩,⟨(R (R Z1319 u89 89) u122 122),Z4147,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z781,Z3898,Z781,Z781⟩,(R Z1503 u32 32),(R u105 Z2211 105),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3412,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z3994,Z984,Z984⟩,Z1715,Z2412⟩,⟨⟨(R u27 Z480 27),Z3598,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1132,Z4085,Z1132,Z1132⟩,Z1845,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3782,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1378 27),(R u56 Z2017 56),Z2770⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473539 ok2473539)
