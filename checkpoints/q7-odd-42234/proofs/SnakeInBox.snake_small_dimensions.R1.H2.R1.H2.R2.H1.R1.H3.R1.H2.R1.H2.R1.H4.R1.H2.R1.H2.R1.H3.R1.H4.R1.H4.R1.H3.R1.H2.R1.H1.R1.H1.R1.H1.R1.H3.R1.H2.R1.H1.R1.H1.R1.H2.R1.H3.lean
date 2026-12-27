import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2448728 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16711884985) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 10200743941) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 136903762043093)) (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 128654940913716) (lf 3288719401) (lf 3288719401)) (lf 1477224663142154248) (lf 13208364209366475784230)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 136355146301546) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 6376087579)) (node (node (lf 270353) (lf 3391779) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 14630920282) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 100615582834835) (lf 3424579) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 237589) (lf 3539307) (lf 237589) (lf 237589)) (lf 1116994424628740248) (lf 5436448841) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 1187975) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866551) (lf 745501)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 138551887888456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 102157552558725185994768402) (lf 140203773485287))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875364007) (lf 14362402902) (lf 127005875364007) (lf 127005875364007)) (lf 175926021685280) (lf 6376087583)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 14362001448) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846776247694688404) (lf 139652339056726) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 1071985919098699946)) (node (node (lf 2214846493) (lf 3539325) (lf 2214846493) (lf 2214846493)) (lf 855786745484361882) (lf 52232641470487) (lf 1908913)))) (node (node (node (node (lf 548883) (lf 8389500989) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 12080021509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 136903762043033)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 1144036915530088654)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318457409680) (lf 102266795671606) (lf 97318457409680) (lf 97318457409680)) (lf 128106595147973) (lf 128108608413863)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 16980484325))) (node (node (node (lf 303109) (lf 17114833145) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 4228309023) (lf 50033349713947)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 118209782161559) (lf 3227973) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (lf 58829979623499) (lf 16712016101)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 14027432137) (lf 13503584176538450182190))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239321546787) (lf 1105960) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 696397)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 1261025489527685140) (lf 3178833) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973740197) (lf 125358553464916) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 46734814781461) (lf 140203773485231))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 15301927012) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 8523604047)) (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 15704342568) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 1062977070778040484)) (node (node (lf 32437673631771) (lf 3391835) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307680279) (lf 136354072559706) (lf 34638307680279) (lf 34638307680279)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 2214830105) (lf 3441023) (lf 2214830105) (lf 2214830105)) (lf 4094124061) (lf 1540282755446358038) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 12482723845) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 136903761928345)) (node (node (lf 1433735) (lf 3473689) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 1144036915261587614)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (lf 128106595147913) (lf 1071984270166999238)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 14966972619) (lf 16980484269))) (node (node (node (lf 1351813) (lf 17047716088) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 122060489179290)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 106993846205060452603936802)) (node (node (lf 118209782210711) (lf 3342663) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 1117020816129425608)) (node (node (lf 846764701413228692) (lf 3309935) (lf 846764701413228692) (lf 846764701413228692)) (lf 33539064487963) (lf 5704933443) (lf 17114718443))) (node (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196232862) (lf 1024029)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217785703672605851654) (lf 1603336999258325028)) (node (node (lf 101715094462613) (lf 3195219) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398212802) (lf 131407411962059)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 14497259716) (lf 1958125))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 15704580202) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3424567) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 1892455)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973036711958) (lf 128658162139236) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1062963875027697860) (lf 68726792429613)) (node (node (lf 88521357631641) (lf 57349) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 122610110881943) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 210015244501054) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 14227767301) (lf 12013887651) (lf 12013887651)) (lf 1135011022429847708) (lf 1117012018962432152)) (node (node (lf 1695919) (lf 3195163) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 14228267092) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 663585)) (node (node (lf 84023517546404981246148614) (lf 3506497) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405331) (lf 136351656640566) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 237595) (lf 3359083) (lf 237595) (lf 237595)) (lf 136901614297241) (lf 16040845519) (lf 1957999))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 122060489179290)) (node (node (lf 3422740499) (lf 3424553) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 15369789603)) (node (node (lf 7896026205551489900678) (lf 3457353) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 125357748158536) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 94902964506261946789871642) (lf 5839151171) (lf 16040911055))) (node (node (node (lf 630801) (lf 3260681) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 13422878792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228259873) (lf 1826911)) (node (node (lf 29139004497941) (lf 3162419) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 12214255656) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 128108474425541)) (node (node (lf 119309428007061) (lf 3473749) (lf 119309428007061) (lf 119309428007061)) (node (lf 6936804533563976614036) (lf 126458199326806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315497035) (lf 1071986469458690250)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 14295793812) (lf 1941737))) (node (node (node (lf 385041) (lf 3522835) (lf 385041) (lf 385041)) (node (lf 1333091880732491784) (lf 16912539772) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 97322144410151951708749891) (lf 69825364418591)) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 1612349146651181126)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957927) (lf 128658296356966) (lf 101717107957927) (lf 101717107957927)) (lf 7449747535) (lf 15906726117)) (node (node (lf 1335331) (lf 139269) (lf 1335331) (lf 1335331)) (lf 8389107765) (lf 118761685827734) (lf 3080313))))) (node (node (node (node (node (lf 286725) (lf 136904835801273) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 647199) (lf 3162391) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 327697) (lf 58827026554915) (lf 58827026554915)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 7822230220957885309060) (lf 3178813) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 136351522422836) (lf 3288703017) (lf 3288703017)) (lf 1477224663142137864) (lf 128108608643271)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 138554169589866) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 17114587327) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 6107586635)) (node (node (lf 401425) (lf 3457315) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 118207768879251) (lf 3490115) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443769480) (lf 16712016103)) (node (node (lf 499741) (lf 3178861) (lf 499741) (lf 499741)) (lf 136351858475160) (lf 12396576851988690042896) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 1026919682161262724) (lf 10200743943) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 140200551866543) (lf 8389353557)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 109961363914776) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464594523139899412) (lf 139651399532616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 1744981) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 819750800901554310) (lf 14630469639) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969645944864) (lf 6376054863)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 14630469672) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 125358956118106) (lf 846777897163456660) (lf 846777897163456660)) (lf 893005) (lf 1941613)) (node (node (lf 2214846489) (lf 3359103) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 47834326425623) (lf 1071986469257216176)))) (node (node (node (node (lf 548899) (lf 208915598770236) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 136903762026697)) (node (node (lf 1433745) (lf 3375385) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 1004422578034032798)) (node (node (lf 30238650343447) (lf 3277119) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (lf 110514274869385) (lf 131407143526567)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530086) (lf 139654889193596) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027448519) (lf 15906676941))) (node (node (node (lf 565253) (lf 2089213) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 8523341879) (lf 12765570287405265141786)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 100615985488019) (lf 3342661) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (lf 58829174300739) (lf 15638241481)) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 941365585509941392) (lf 13503516619794991923246))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 860289795624386718) (lf 1024085)) (node (node (lf 12013756563) (lf 3326251) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 125354526933016) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 1261021641035644936) (lf 3211601) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 5704818709) (lf 140203773452495))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 15435874311) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 8523603999)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (lf 8486466154191170060422) (lf 1044961022799544484)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 68726792478797)) (node (node (lf 2214830105) (lf 3473791) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 1540278906820018198) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 69826438225983) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 851282596235411612) (lf 1117012018962530504)) (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 13422362641) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 778321)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 125356540198966) (lf 3557187603) (lf 3557187603)) (lf 119311039013061) (lf 1071984270166999206)) (node (node (lf 2214830107) (lf 3457383) (lf 2214830107) (lf 2214830107)) (lf 855784546461073558) (lf 16040714443) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 16644087928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705583) (lf 14899962010)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 8412670170696942895236) (lf 15504023779)) (node (node (lf 6715326495144419672198) (lf 3375433) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 33539064422427) (lf 5704933395) (lf 16040943823))) (node (node (node (lf 900799099506311300) (lf 3178761) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540137507) (lf 12482723847) (lf 56628540137507) (lf 56628540137507)) (lf 1144019320927797406) (lf 8389304397)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 13134568224772871192612)) (node (node (lf 119307280507029) (lf 3375445) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916265447589) (lf 139652204838996) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 131407411962027)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 118761551593620) (lf 1958121))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 1333091880732508196) (lf 16643981319) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 61029808365639)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396146124410372118) (lf 136354743648356) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1695823) (lf 13429720636300764741676)) (node (node (lf 88521290514576) (lf 1105925) (lf 88521290514576) (lf 88521290514576)) (lf 68723570860077) (lf 122609976533143) (lf 3080313)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 14228168788) (lf 15235113123) (lf 15235113123)) (lf 1135011022027194524) (lf 1117012018828214424)) (node (node (lf 927837191354318982) (lf 3244315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 193520355377184)) (node (node (lf 84023517546408279848181766) (lf 3522881) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 1071983720075411622)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 8781650092566125297862) (lf 69826438324327))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 96114251522628260181950494) (lf 745557)) (node (node (lf 5570224147) (lf 3457321) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 10200875032) (lf 7315365933) (lf 7315365933)) (lf 43435608825923) (lf 15772475619)) (node (node (lf 7896026205551422750854) (lf 3490121) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661720085) (lf 126457259802696) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 5839151123) (lf 16040911023))) (node (node (node (lf 368669) (lf 3326217) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 4094042145) (lf 6376087639)) (node (node (lf 46731190542357) (lf 3195187) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 12482723880) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 128108474425509)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571364) (lf 128657222615126) (lf 846777897163571364) (lf 846777897163571364)) (lf 663629) (lf 1071986469458690218)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 118761551593620) (lf 1941713))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 1477224663142154308) (lf 1612349146651181094)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (lf 5302214727) (lf 16980484331)) (node (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 8389107757) (lf 999917878962077846) (lf 3080313))))) (node (node (node (node (node (lf 155655) (lf 136904768684216) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 327685) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 136903762043081)) (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 1187880) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 140202699579599)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 138550545711156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 114912455614661) (lf 128108608643239)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 139653681234026) (lf 105015642841239) (lf 105015642841239)) (lf 7449862223) (lf 139104127639757))) (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 29140078338083) (lf 15301640197) (lf 29140078338083) (lf 29140078338083)) (lf 8523341883) (lf 6107586587)) (node (node (lf 663569) (lf 3522851) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 15302008932) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 100615985504407) (lf 3178821) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 136351858458776) (lf 14027448525) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 8389353549)) (node (node (lf 12013707411) (lf 3244331) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 8634112179769926238370)) (node (node (lf 10330320810210796666888) (lf 3342667) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1387141674136010772) (lf 117661971955796) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 5704933445) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 1035923583015338118) (lf 14630838362) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 175926021586976) (lf 8523604055)) (node (node (lf 83418980840616371454885892) (lf 3424565) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 15301640232) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 68726792478821)) (node (node (lf 2214846489) (lf 3383707) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 52232641372183) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 12214255621) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 119311307448473)) (node (node (lf 1695889) (lf 3408153) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 12215001142) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021443) (lf 1144036915530088606)) (node (node (lf 47830836387863) (lf 3309887) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (lf 119311039013063) (lf 127008828350631)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530070) (lf 14966989007) (lf 15906676909))) (node (node (node (lf 1122437) (lf 2089209) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 8523341871) (lf 122610245001371)) (node (node (lf 1712273) (lf 3162407) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 15704662122) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 118208171532435) (lf 3162439) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 136351925076026) (lf 12282388627) (lf 12282388627)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 12684894365) (lf 3244399) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 5839167571) (lf 13503584176538449985582))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196298414) (lf 696349)) (node (node (lf 801725406134829203) (lf 3457325) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218149) (lf 126454038577176) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 1603340847750594628)) (node (node (lf 1261025489527685128) (lf 3342673) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996995749) (lf 128657088397396) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173398221003) (lf 130307900334283)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 1531270608053633044) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 15436144742) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 16912449576) (lf 12819243183) (lf 12819243183)) (lf 8486466157489772093574) (lf 1062975421309026468)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 68726792478765)) (node (node (lf 270365) (lf 3506559) (lf 270365) (lf 270365)) (lf 33539064504365) (lf 1540282755446259734) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 210015244632158) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 13422362629) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913260) (lf 977398781112287384)) (node (node (lf 1433759) (lf 3522841) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 13422960712) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 778273)) (node (node (lf 84022336846697872777953286) (lf 3440961) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (lf 114912455598217) (lf 8781695141208057757862)) (node (node (lf 1946378261) (lf 3506535) (lf 1946378261) (lf 1946378261)) (lf 101717107974297) (lf 14966972615) (lf 139104127590573))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705567) (lf 122060489179290)) (node (node (lf 5570207763) (lf 3375401) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 15772459235)) (node (node (lf 7895918115861830975622) (lf 3408201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (lf 12175328519692063703115) (lf 61030211084387)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 50033618214979) (lf 16040943791))) (node (node (node (lf 237585) (lf 3211529) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 12483354682) (lf 56628540203047) (lf 56628540203047)) (lf 4228358193) (lf 8389304349)) (node (node (lf 29139004465171) (lf 3244337) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 139648178307096) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 1603340847750348836)) (node (node (lf 119307817394327) (lf 3391829) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 119861129461846) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 131407411765419)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 14497259668) (lf 16040927409))) (node (node (node (lf 918828892453732484) (lf 3424531) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1333088032240467976) (lf 16644104312) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 61029808365607)) (node (node (lf 10404369013426501156891) (lf 3408225) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1396149973036613654) (lf 138553766936676) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436465223) (lf 13429788191944845393964)) (node (node (lf 88521290481808) (lf 1089543) (lf 88521290481808) (lf 88521290481808)) (lf 4094074925) (lf 122060287959238) (lf 3080313)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 14362001413) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 1794139)) (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 1859683)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 139650191573046) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 15638257893)) (node (node (lf 270365) (lf 3441003) (lf 270365) (lf 270365)) (lf 101717040857240) (lf 1712209) (lf 61030076833871))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 1187847) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 745549)) (node (node (lf 5570256915) (lf 3506473) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 98966247473176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 47833655337027) (lf 15504007363)) (node (node (lf 1253401) (lf 3539273) (lf 1253401) (lf 1253401)) (node (lf 1387141674136125476) (lf 128656283091016) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 129206375243971) (lf 59930564976683)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 6107586627) (lf 17114718415))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969645944864) (lf 6376087631)) (node (node (lf 46732801155093) (lf 3227955) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163571348) (lf 136353804124246) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 1761367) (lf 1941681))) (node (node (node (lf 385031) (lf 3195157) (lf 385031) (lf 385031)) (node (lf 32438747504683) (lf 17046757502) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 6641530511650192507012) (lf 3440955) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 1612345298024710182)) (node (node (lf 102814874558611) (lf 3539297) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 138553901154406) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 15906726093)) (node (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 8389107741) (lf 122060220711062) (lf 16712016089))))) (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 1089576) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 119311441666201)) (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 1017924579749298371) (lf 140202699579551)) (node (node (lf 30238247673875) (lf 3309885) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 138555109113976) (lf 100617327796375) (lf 100617327796375)) (lf 100949364644900102929465414) (lf 139104127639725))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 55528357404707) (lf 15301910628) (lf 55528357404707) (lf 55528357404707)) (lf 4228309039) (lf 6107521051)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 118208171548823) (lf 3195205) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (lf 1663051) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 14027448521) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 327687) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 8389353501)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 1876069)) (node (node (lf 10330320810210796666888) (lf 3440975) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916265447603) (lf 119860995244116) (lf 103916265447603) (lf 103916265447603)) (lf 129207314768067) (lf 13355938164155175485482)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 5704933397) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 1035927981061849222) (lf 15301640199) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 175925887369248) (lf 6376054815)) (node (node (lf 83418980840616371656237060) (lf 3473717) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449600047) (lf 15435874344) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 1062977070778040516)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 128657491050586) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 59930565189709)) (node (node (lf 270367) (lf 3408255) (lf 270367) (lf 270367)) (lf 4094124077) (lf 1540282755446358086) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 16980476092) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 12214902838) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 136903762026649)) (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 1144036915530023070)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (lf 828762948696850582) (lf 13893198023) (lf 16980484301))) (node (node (node (lf 1220741) (lf 2072825) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 8523341855) (lf 14899962058)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16643981329) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 118209782145171) (lf 3227975) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 58829979607107) (lf 16712016073)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 6107603027) (lf 16040943847))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196298398) (lf 1024077)) (node (node (lf 1220629) (lf 3522861) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 128653061865496) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 1603340847750594596)) (node (node (lf 1261025489527668744) (lf 3162451) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103915996995733) (lf 136353669906516) (lf 103915996995733) (lf 103915996995733)) (lf 1053962173263995074) (lf 130307900334251)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 119311307415701) (lf 9372022478413690945710))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 15704342535) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 69825364451415)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 17046683688) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149973036711974) (lf 126459138850916) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 15906480325) (lf 68726792429645)) (node (node (lf 270361) (lf 3539327) (lf 270361) (lf 270361)) (lf 33539064504349) (lf 122610110881991) (lf 1851570)))) (node (node (node (node (lf 1335431) (lf 210015244632126) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 13422862408) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913244) (lf 1117012018962530456)) (node (node (lf 1695903) (lf 3162395) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 14227767313) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 6376005665)) (node (node (lf 84023517438318590189256710) (lf 3473729) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 128655075131446) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 1044962122311188646)) (node (node (lf 4093878299) (lf 3539303) (lf 4093878299) (lf 4093878299)) (lf 136901614297269) (lf 16040714439) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 14698496154)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 15369789635)) (node (node (lf 7896026202252887867526) (lf 3424585) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 6107619411) (lf 17114718439))) (node (node (node (lf 368657) (lf 3227913) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 13422362631) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228358177) (lf 12839492371139302883356)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12080021544) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 130307766132963)) (node (node (lf 119309428007063) (lf 3424597) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 630859) (lf 129207851638955)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 7010609527555859234970) (lf 118761551593620) (lf 1958097))) (node (node (node (lf 253969) (lf 3490067) (lf 253969) (lf 253969)) (node (lf 1333091880732508168) (lf 16912449543) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 44535120453641) (lf 61029808136231)) (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579116744491030) (lf 139653278580836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6376005711) (lf 13429788191944442740780)) (node (node (lf 88521156264080) (lf 1106053) (lf 88521156264080) (lf 88521156264080)) (lf 4094074909) (lf 122060287959190) (lf 3080313)))) (node (node (node (node (lf 1597603) (lf 17114718431) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 6376087635)) (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3391811) (lf 87421443301523) (lf 87421443301523)) (node (lf 92484965266054652776169490) (lf 109963645616186) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 136351858475188) (lf 5436465225) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 810742502000967812) (lf 1105937) (lf 810742502000967812) (lf 810742502000967812)) (lf 105015911309471) (lf 1024091)) (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 100065759117336) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387141674136125460) (lf 136352864600136) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 6107586579) (lf 17114718383))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 127005875298467) (lf 14362001415) (lf 127005875298467) (lf 127005875298467)) (lf 175926021685296) (lf 8523604059)) (node (node (lf 46732801187861) (lf 3277107) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 125909316706469)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 828761849185206420) (lf 138552827412566) (lf 828761849185206420) (lf 828761849185206420)) (lf 630853) (lf 1062978719843958954)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 52232641470535) (lf 1908945))) (node (node (node (lf 647175) (lf 3227925) (lf 647175) (lf 647175)) (node (lf 58826892337187) (lf 10200743953) (lf 58826892337187) (lf 58826892337187)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 7822122132367603810436) (lf 3473723) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 1612349146650951718)) (node (node (lf 120407060603027) (lf 3309923) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 15906726061)) (node (node (lf 3422855203) (lf 1187973) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 119311441764553) (lf 16712016057))))))
set_option maxRecDepth 524288 in
private def p2448728 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x283265cca1d194228041cd8609100a041465c8a0d1832091c6994d3b8d2a1192685cc0f1301335e39687271a16335a699c029004a34cc5024d398e461ca4698cd31145134de07c85d4997332e45024d3583be058a65cc029004a32e4699c7230e5209d4685ca291a162892698ccfd1449242e43789af121534be3538d2d898a1be2695c6b50fdd33a60148027061a318a66cc4b909f932866508ce9146115de2bb8cd89a53094463b4873810e21144394d0187e20ef2650cd01021e0414650493b8056009445a88bd10a221344f1893b1032179427f4ca183de328268cc7ed0eb532860128027029e224442588bb141a32845048ce507f23462650c029004a30641238ca09a4f0d04691c7e90b99344623d84e89a0328740828d111a0218044008a19083a192c51a8829147210942158a1119462832680ca1d020a340451c8829146a348c6038d258c962862691c67d1a4318fc5104d019a22070c20e8a1d020a27e400089f1084a10ac2168a11141a04741948c99110e0e4c504883d048e28144368d01010e214463c89e31a3e28a42fc870d0fdd347e3d288149a3b0c341a04d11943a34443008d1b9432192c68cc82f146934466888d17905a28e2688ca1d020a344268ac6590d35344e1cb88049a23009c01281ef029e222c42889e3190217da687cca7111534360f7814e9a1733b467e4d0983120f82683c78b00e922fe42788be9a0b1de43f148b9939222e2681cc57130134060148027004a22d4470827108aa0d1267fccdd068933f60158029189133ee25586e6999f1e3c6674cf9972e239267bc32907b533d634f86f899e71a7c37e4cf1865211041ed4cef8cca2062676ccd1116d33a60f78ce899d713743884ce9804e00946664ce798ae25ca672c029004e00940a7834519c7334c4464ce185ee026a66fc84912ed2f2e5e589e299bb334c4894cdb8cd21a6c66cc5791029335e014802519413356449884d139a1fda669c9d911c533464ec8982999f1e4403a4ccd8fee053c665c9cd199325ec4494cc78f361c02662c4a70ba1330e47689e5122132de60b8cb6998321244e34cbf93a2225a65ec3e308c132ee4e389c9122932e63918cb7945209445024cb583b6114a659c8190b0a205a658c32307b532be043817310d622664e98898995b1994655c7f718b22062654c5e70b062052653c85113c62062652c40907b5328e194838c994309d45024c9f8056009c64d4c9d93962f9437d4c9b8b5a173264cc321072e0e3264bc84b1175325633d8c938a8a18e2648c4a10ba1323e3ca8074991b21444f188149917138c2fe4c89938a321e4ec89d6990b315c4704c838c022012611c02b004e308a640c659103131fe0148027061a0d041b78c7d9766238263dc65f103131e632c85f698ef00a40128c75983e09d2623cc47117531ce33f85fc98e3206451c4baf975e23b2637cc1d067923ae42788ea98db31a44aa4c6b93c6205a634c84718cf27143fb4c6598b21fda620c8e110a223e46204c638ff227144ec88e30681318625c85f892b317344c389b512b1256e4ad897b11d1317e4ec895498bb2f544734c5b8ff6205c62cc9c318af27944f14c1b8056009460d8a150ff2272c425893909fe12e438b869d0d66314c5124c55981e270a629c02b005231463688c4f97da1fe2626c67d0bf9312e26186f898931a7c3684c47936a272a622c9f30046310e196832b004122c64e088b098830f941dd4c3f877630f642888f8987727ec4f9843f087a026a61cc30b0fd530de39287b70e3130d61878c338052009c1a04c3189ba308260fcc1f117530be2558524985b213449d4c1f9096272c3fd4c1b805600a40138c1b09ba27146108847143225544c185cd0fca1b4460f4c2b899a179c2c286f8985325844e489e8925f27044974c1b982e306a613c4c509fd19b62db866d099a179a612c4b90df1308e2d785cc984317fc2fc4c1f944a1acc3908716983b1fe45f5cbeb11c5306e3fd8a3098330c841cb838e982f137430285f8982b2274463c9af118d304e18783f106793046186825106821bf44708c0f93ca2632606c4930da1302e34f86ce981303cc2ea4c078c0217da09fc30d13c627a4428884911c22444478833f08c204fc1b84c0585aa0a22601c6eb0dd215bc3c6807498031bac374856f095d2fde2cb8bf697ff0a7c3b04bfd8f5e1d825fdc6a10eca1d025fcc9d5133327944cc4bf785f6026a5fac6bf00412fce350874697e30f2c3194bef8d721fba5f6c98317d727644e24be9822604445ce4be791e62f964da899297c70cf45f0c21f0dd92f7e2228687104d2f761ed8bdb83b618ca5ecc1890c652f5e25c859a97ab212c4c34bd3821e0dc25e8c25106dd2f3e42388e3067d2f3635d87ee979721444a94bc9847e1bb25dcc00d04622ee25e3c75b0ec20b3c2b48074978b14fc03a4bc390d620e6030883910bd2f0641a80d7177f20cc0064bbd8d82151c3af4bbb801a2ee6030883313a221725dbc7f906de2ed64e18bb393ca23b25d8c95d175f21445d6c9c30fe52eae3c3878500e92ea62a28ba78d0218ba5d2c431102d2e8e1fc880a974313742fa4b9f8a82121a5cec25304aa2e6e0068087106e274c4354b9990d6021a5cbc84913b52e5623f847d0eb12e4e09485f897231c341c94b8f81f2175a5c6c02f0186069c0c5808900e9) (ReplayFast.packedGroup 6 0xc543f54d89811602246c44d8b905211426c4c829081211426c3c6050c022a542498a989b0b10ac1ba4d83883a0e4a457c00d115e20de4e988369b0307bc23341eb81b207ac0a44bc39786021a6bfc2b705630ac422f4d7d90162ad2465c10f0bd521164658531108a25126bdc0ad0156019c03287b710561e5c3f14d79856e0ac42334d77829a20d40f4887b01c935d608783729ae70c341b84d718e8e1d0c2ac85309adf1d945d14d6d8f36346a6b5c0d9067d326e06e8c9a9ad307bc34d4d6787ca11826b2c1050bf9358e0f7814c9ac30c3c1f2833c9abf21740304d5d845e30326abc6590cbe355a6adcc890fed356624986cc9aaf18bc5504d5586262efa6a9c84713ae2e8a6a8c41d07b12efe41a8bbe9a9f13142f34d4d81ba0cfa47cc0870f5621c44b889b0817b26dc47c83bd0fd602f40b94d4b98ba1b3a49fc9d1127d105e23e85670969105620b806f0829352634f86a116f61ebc5c04d47819204ca2b6c56d0ad61b9a69cc7bb1a530974389450b89ca142a693c4e319b21c442fe87bb0f7204c404d4cd9803e138c38887170f76098a63bc6b30dd531c6024814e98db2d843008b5298a717dc28685fc9877136c3884c238c0617e24fcc7250e2522ee66087f2823326d449c40018bc200045048119143231a461d450b8f721c4208cc5e1000228240148027140a142c50e87f7138a211c471834507f228d44158a390cca0462285cca11402041430185f70cb204662f081050052009c01287f5138627144e58851108e212c4f188e311760d0461a827506160c345088247141a0e4c20e844118e100064fc85e11942280401580250a161fec4e289cb108e212c4aa89390002327c50c860d142a046427f8a2909721c743e98a25140a314c63b869d048e1c6a000c50b1942280450e86070c06285450c8cd9141a0e54000450b8bc2349c50c850b183731b464f450b93f228742f087fb138a211c4aa8c1b138621444f1850b1a72283260dc5e10fea272c4258939194228040158025072a28345028d2918ee28a412387d30e3a1c945128a1518a613fc34e84b90e3527e66118c1b0bc2328450080010fee270c4e289cb10a2211c42588ed13c625544eb8939193e286407c860d142a04645148d4713f228326a3c5e1020a0c841c7824718ee28124fcc9f906161fb41918a11184e28e43db8d458e26350e20f8d41848e0dba613c43119dd27e61ae83e3196e28e44158a3510161fbc5e686b3107b28b43b28a24823300ac0128c26800332845008105000227c450e86070c06285450c8cd9141a0464190838d110e107441e886d0bc227e44f887f71386271c428884913c624543258a35105628e440b88190b0a071434a80871a430b6c2324cd98bc2041401580250fee270c4e588511096278c49c864b146a20ac51c8d3f0cb21a4c66c85fc9a2f317c4e24c23983617846508a01020a345c5068321071a10742858a1d0fee27144e388471092255448a8c9f143203e40af835d03be32f2285c10506420e3c1c682f70bc2142c50c8c6d13f627cc6118a210bf217dc33f85950135345e60d85e11942280408289fb13e6008c3fb89c3138a214442389e312aa34e464f8a1901f205840298ca1140217843fb89c5108e25544e1885113c634e464f8a1901f2260c5028d291452348468b4d39820a28746938a19184628842fb867d0cb234fc51c4d27994234dc500450b9942280408289fb13e6008c07c81610bae17e42858052983717846508a01005600941ca8a0d140a34e469487f71452270c4e289cb10a2211c42589e312aa24e46908c1b143a327c50c860d1a4d34e62f08ca1140228141ca8a0d0056009469487f71452270c4e289cb10a2211c42589e312aa260c49c8c1b143a327c50c80f91a42345c693ca1509fe31dc25c82470e3134863cc87b71472346e21588169a2f00ac0148c7f144a1b4463b8cd78d3a091c3894c7f8956175a60dc5e1020a31dc1238c1a9797091c1c7498798ae275249dc609100917865188987194228042f0860f1a35178663f8a0d0bc22f2c5048029004e201469c8829147224ec185832906822844470842510a2278c677493b820a00a4012838d071e10741238cd7140a285449d827498ff2f2c5048029004e0c341a088e110a2278c65b8d168bc32f2c5048ca1140200a401383990ffe2834502830d0682238442889b713c620b451c8d3f0856178463f88170fd6091c12887990d3a1c4c5144cb78cca34fa4c3ca31179628246508a01020a28743048d21130e346a61dc02b0052009c47189551a4d261e0158029004e009460385f9100a12e42ca8987142a13fc49a884711c60d0461d830d1419261e01480270e5a1c9c66b8a251452091c65b8cfd141a261c1c7884b0616239c1a04c3b8052009c1a08c350616284461d838c9a7300a40138a3507f234e462e83449a4332845008609179628240828029004e0e64506830d0682238442889e30bee196469f8a39105219f46908a349a7f10ac40c4d3d898a1994699ccef1a4b30a42f349619392258265cc9e512b92f2e68b8cb91796041469987fd194228041cd810513f627cc0118cef13c621444a98c9f143203e40b085db0a32014a5e5cca114020e6c5e58a39105228d4402860f1a492f2e6508a010736041469988050c1e286464f8bcb19dd34ce20e842b1932)) (q (ReplayFast.packedGroup 6 0x35de2a5863692db0f8c417896c98d71314634c79b0df130e61f180cf06aa0d14544496d817a2ab43508ab50eca36c44ed8849130a1b3a49cc799109b2ae422ec665102902f6556821f017a211c44688ef122621345588939150a08bc544896d06460d7c1ad80cf07c610246348ab5153a30e45408d87020a043c546838d083a07bc22e4c398c1e36aa4b6c6a1043e2a141178a8900ca018c548896d019e31a454e8c6b1502183c308815315322a542d684930b9a254c42889b71b1a30e4546835b071a362420c4c6b950a2a444b680cf18d22a7410f808b011201940318d871b4e0414087835b151a10646c5838c88bb053c137845c98d318143048a9515022e5e0f78c7092db087c05480a706be0d8c185832107c62a3420f837106de0414134815b08ba07bc5404939909a200455848ed862a0dc244bcb971309224e1cb832106b5213663480bc9097131437e40d38f361bea05ecaad1372275c5428d7d156231ac05e80d3150208bc54483e30ff2271c42489151b622ad42048a91068f07bc23084251b75034e1f187f9138e212448a89c310a223b41178a890d4236cc1ca8a8d068e0f8c10f80d308121fa4548841f10670dbc1d6c26908bd02f66be8ab1017a2a1463587f91396212c49c89c310a223b444b822f151226e410f8aad0d420eb454080f9072a18341b08a8d152a0c2c1918c391522107c1b8836f0bc609ac6db84fe875b35f455880bd150a1fe44e6884d1126270c42888ed112e170c1178a89044626e410f8aad0d4228f44fd83ad06c20c2c1908c39151a16e42dd810f06e600346c3826b1aee20ca1d6cd7d15621fe44e6884d1126033c1d68d0c91b312443664841891612f427f43ad950a08bc05e8aad1afa2ac444b87f9139a213444980cf1b0e043c08489c7109225dc48a8223045a26e44c189690d4228f44fd809d04de050c6cb846511b20eb455a8daf0fd621742dac5b9177d0eb62e18aad147a27ec04e88071b7a1a6c0d1855b00c221744318835108220cc482896d001a100c32b85b5075a14bc3154dbd8cca36ee4158ab891b32ab44fd809d07520c7c46c883510ba240c6d78db98346100a6d7c6a10eca0ff4366855f00c1361e0f7814898d7225c6be8ab1017a1774542822f1512087c6c38a810ff2270c4e68851109a23b44498c6b06b60d8c1858321019e2a34087837304d6052a6d3c30b06422a346d1c10f1b1f107c1b84c6b87c6087c542822f151202f42ee88971b0e2a046be8ab113ae368c6354d878152029c0448a4101f20d7c0ad8327064204ea635cdb31559225e6be80bd150a08bc5448223045a26e44c18955155a2a646ce8a990bba087c30b86a10b5a30e451e89fb013a192c3268ab500c2217441a883301a6361c1ad848d08120034548831d0fd5034e0ac839506c2363c54640bd950a35f4558822f151208b44c18aad0d4227ec04e8a9d18d6034c30183951b4e2a6454687630eca1d9c3fb8ab5138621444f1863b0c9a018442e880f106a0f8c204882b112e2a4455c8315083e34fc33580bc81a72a746358d7d150a08bc10f8daf1532034c6d0c64b1569034e10f8983150a08bc11682231afa2a746358daf15322a24556806313fe034c1aa80ff015e367451e89fb013a3684246800d106620d442e864d00c136863508db50d99034e55689831afa2ac4542821f045e08b454e8c6b1b5e2a646ce8a81151228f44fd809d0fee271c4e68849109a24544498db907c6368420483a301a6036c54881ef06ca0184230846710ba108c1378835029a220c08e4db986c20c841d14daf95022a745428ab10b8617fc54a87f7138e2734424884d122a224c6d783a29b6f12242ec4db58ec6203a6d9cab51b631d944054daf80922a2451e89fb06ca0c840f7814f029a033c058836107c611840e1811d110620d443d81a101c936b612886fc98d72a146be8ab1045e2a24111822d13ae260c10f8aad0d4228f44fd809d18d62ad43b286cd0912369c5408dab0bfe2a540248491091619443fd880b00c227341f1885d109a17641ad88351126033c190883302962a34083800c9b57192c54c4da78c0e180c54a8d59153131ae5428d7d156208bc5448223045a260c4aa821f155a28f44fd809d18d62a043038603152a2a642498d9d1b4e033c2e6864d1b5316c42d98bba9b4f02a4053815b06c60d7c082812908120c2c5468a91083e36963fc8bb506e131ae5428d7d156208bc544821f18d60f8c6d1c4091b422a4406781ef06be1fec19089c7151a212420f891508c131ae556808b14820d6c3f6832506422a34131880f0ff61f443ec882b13861c4c55c885115521e6c2158c6a9b430f8c6cb4d9f864a0c9c0104d9d8d421d9c24a86cc9b2f07bc3fd89c7139a212442689151126119c137814e9afb260c55686a11afa365a6cdc14d1b3323b44f2888a9b2f1b346c9c7651b21361e35085ad18721734067835e9afb2a141178a89044608b44dc821f155a1a8451e89fb013a018c4ff8d87153a35f454a860b0c222a6424a848d0b5a1934030885d106a20cc00680af01fe30e41af8397151a0c643f54d7d9b0e1b2c542822f1512088c11689d71372087c248848b10022a746c98aad0d4235f26cac82f0f2d364e51e89fb013a16ec0068833106a217403086511b2320bc55a4d7d98720d6c1f1882f1af9363e2048a911b1b) (ReplayFast.packedGroup 6 0x27044944f1785b20b5c1b74f15853a0f62789c3e31c5d3c463f48d94924f274c4934f0f8b3a12e42914f0d842a084c1ec4f0b8fda1ad435c82a307b13c2625c87109e0f043c5624f05930e202a4ebc9d913ae202a781c799104d3c063328dfc9dff094c35586fa9dfb197c77dc79b10293be614f83d89def13542fa4ef58cfa209a779c88b02993bbe25c8eee9de331543f94ee99dd21be2777c59d0a393bb613d83e0932726d43cc89930dfd3bae2db8b469dd31f942f54ee78b4e147a772c4a90dcd3b8e1f083d903522f1a683c78d1a0d24b64e8892c9dc31b3c36a86a3092d26464e489910df53b7e18a843107793b7612f8392889f075c0ed8c06889b113c04a844c9db7131476cc7f31b8e17b26e4c6bf1b913a0e74189909daf139c2c585970fc53b5621f8bf69da70bd41514ed18cc61a6c2ba85e69d9f01c403984129d9b076c2284ecb8fea315437e4ec986be0d6c0d780fe9d8f0fac5954c01980200cc3754ec5862a3b0e20f836e9d830c2c3f749b993721faa670c04319c13afe01780330bad3af639486ee9d770b242094eb999c60cfa75bc30f061a2c2275ac6010ba93ab61178ead1c013ace53a809a9d63075c2fe4eaf8d3e1a845bc486993a221a2756cc5d06793aae23e854a9d532da43058b369a171be468586cc9bbb1fac6ee85e69d4f00bc01985d89d4b08ac1fa831106793a8e043811510de26bc4444ea1883a209a74fc30f06793a7622083929d372f9c1b74e99861a2f4a74bc72f1cc53a564168ab89c6f02b405384b9098a38da749c3290725367e4ff8a411b3d341605680ab0f5e3412729c60b1ca5255e4e489569d230f543f74e8f95223a3619487ee930b27244c2488f9392223a740ce8113d53a2e3ab86389d131ca44024937939224da743c5ff17413a16353879b1be123de48e88f69d0727244f488169d032f9437c4e7f8eae0f8273ec42b157139ee04480631cf3032c0c54c4393fe29046214e778d6639d619087ee9ce71e643ad4e7193fe29046cf87ee9cdf1fcc4e389c913d2346a736c41d102d39ae11783409cd31314733c5e70df239965f289629cc702b40538a41011a148c292849d09dd398662c88149cbf2aa43cd8aac9cbb05745404e5b815a02ac3b187650fc61ebc5564e598f32205a72bc41d0715395638f87129ca71cb46174cf7883a10ac2128cf69ca316dc6a74e4f8b6e196c726cbb10bcd30be05680a7185d392e4ff8a410042392619387ee9c8f197c6fe4e45884a205a721c9d904f623ec1dd4e41821e36542158de106e10db61b686fe9c7f1f9c1b74e3d86e22fa41b7486d90da021a6e7c7990f6e388c6e74e3b898a17aa71cc71d0dcd25e64bd89789c6f147454a4e3587460d72719cddb0df51c1e25286e70e0e121a718c7550a9538be067833e9c5b08bc5424e198152029c1cd860f1c3138ae3b186e89c530c8c6954e2786461fba712ccb912e5388e3db87b115521a9c5564e21811a02243484e1f8d3e36b270ec9e111d60cf270dc7f11061386607c81649c2f0fac5484e1599322a225ffc6c317fd384e0828c609c230c3419e498d89722632707c0cf1c09383607983609c170e8c1af4e098252308a703c39f01f20e8a702c4890bad380e6ef87ee9c0308bc6054dff8ea60f826fecc65102933de5488cf7151937ee3cc8814909326444248df993d2205266fc7630d9921463f988511385278e66f87f290a321444f18d3e9bef02b405384dd0e4e18142914df58c0a20126f9c0dd068137c612886fa9bdf27a4478c9c911e137b64f48deb939226426f4c22f067a31746064de78d761d626f2c3e50779378e03289ff041e08fa6f0c96512f623d26efc01b003a1b126eec95f13b226e26edc25115092fd652089ff0d7a2fd266fccdf138d376611783449baf08bc6244dd5820a37326e9ca9d1b9b16b45d885e89b8f32e44e14d95821e17a26c4c4850a9126363cc86f8930731f41b848e391c6182c4aeca9912ab192c6c849398972147a471ca95155a02f435086c7015a02ac0338065105a2ae43328d890d9e2604428898d13c6373440a879910bb36543f14835883a20621a3c0bd155a0d1c5408939156a20bc5588aad017a0d1c54088e315321a8441a8a9d0c0e2a54423cc4f181920d65588aad017a0d1c54088e30bba184c2788aad017a0d1c54088e3019e24e455a8a990b5a1a8451e89fb013a1fcc4e189c510a2211c4ae89e312aa260c2e686cf1b3a1934246876900c221744158835157224b433288150bce1e843cd84d091c7033c49c8ab50d42183c07c8ab115121fcc4e2884711c6260c36787631b870d146cbc3e3101d24e635087650c962a643078dc6868f02f41a38dc31b2e2ac455686a1017a2ad403380650d8e1e5c05680ab0d9e260442889e30c962a643008a9d0ffa1f8c41689389ba3079434d4dcf9a5a2aa26e6c72318d62aa26e5c25f0e35372612f87169b8f362c5584dc39b8637164178ab09b87313c1a380bd155a36ce35086ce868f0d1c55687630eca203c55a4daf8a9618e24b6c42518f50d1e55683e312da2ac46d78765156a36cc2048a910ff2271c4248915068d37062128dbf83de11826d9c96d15620f8c06780bd1b4e2a226d7c96d156202f46cb4da7983a0d126cbcaad1b1b1a846c5cc4f0d9d36266c98aac9afb1b143f7491b93de1184427c84f1235))) (q (q (ReplayFast.packedGroup 6 0x3e163b089d305413e0e39287109f03011402085f89eff076409c4f7d8b2a13ba069c6a701a53da67b48f7b884a20627bacf751ef32e143b28b769eef07540c54f75970a3d945bb4f73868e2a927b8ceaf1edf1d943664f6d970a2ddc7b5c3eb1b613da669f8b089ecf26bc4b48f658d421b327b1c43110313d865948b15062a10c41dd4e1f96ee2bbc5bf8e1f16393d7e04a86909ebb00c4017835e9eb71b0c346c3250fdd1a2634680970d113d66049808f0d213d5e3e987d90eb13d5636087ee9ea7076409a4f51893a14727a7c1d902753d3635e87109e970c943f7821106b5014e053805284130c54350824904460a1c1b9820911e5349e2ea85d101f63aac67cc18b0c6d336631f8b6294fb2b240878b1094f304bc1c64a758c7e253a526c01b064e2932538ccf9101529b6038818a94d30114021871a94cb1a7c530c251123e1bf452ec5e306e5296637689d1841a274252acabd07322bc2528c22f182529360798a4986be0d741658240948b06dc4344a418c1628fe3938804946f0c3c511c22f067927fe585832b065a26924fbc6b5094a27ce2a3848693cb182c4ecc72d1009274e3ac82c50ec12746160823e939308b460549c18d7a349a4dfc6bd19b1008650f8020937b286c4de49bb941e26ea4dcca37137126de51989b6936b28ec4da49af945e26ba4d2ca17134925fe505897e92f7280c4bd4971945625c24b4ca2712d12596503896492a3284c4a8494f9446253a04dc9ff0135251e4ff8946928327f44a0403f805a00fa01ac9f50069243e011890e80a700b40294051805a0142026c09f0099012e04f804a809f027c027404d806e0132025c0370095013e01b804e813727dc04d40198032026a00bc0170135005600a809a8043298401049bd94ba00824ddca51004126e653c8020936f29d401049b594fa00824d7ca710041269652c802092ff2934010497b948a00824b8ca6d004125a6534802092cb2924010495194aa00824a7ca650041251e5208020928328fc010409181220082047c08f0041011602280208087010c010403f807e008201ac0350041243e4f980208127024c010404180820082030c90f00c10036487800c90b7243c42d408792e2021a431c9af10c5210e4d78842907f26bc41f4859935e216244fc9c1113d20ee4e0883a9153270445448879382221a43fc9c110fd215e4e088568b83274c2e048a193a62282491c9d3134924864e989409187274c461487d93a621f2466c9d1119924264e889089183274446048ad93a222b2441c9d11105236e4e488da914b272445240bf939202fa48fc9d9137111e64ec847890ef276443b491d93b225a247dc9d911f5233e4f288ce90e3279443842bd923a0af243ac91d10e921be48e886e920324744804895923a2252451c97b1145219e4bd886691bf25ec4b24879936a21e2104c9b504111fae4df87ea91bb26f43f548db93761faa467c9b70fd51ac64bf86b08b8325442e048cd929e17022c3c9470b0d11e648f8478914b248423c48a3924611e218fc8df063d228646d831e913f237418f42bd919e0af243cc8cd05790826451820890ef22841044875914a0822438c89f041102fe43a80be90df21e405f486790ee02fa043c871010d218e437808680c3219c030486190c20182421c86300c10036421800c907f20fc006483b90760032383c6bd0e0d342e34f8d0a9a4f00646934cd9803233625f4c03917d12e7601d8b9c9daf011476b4e038196380a7a4c69f1d951e0e35a87829d2f182c74b4cc78d4e331a76ac0451da93b761958edc994b0c8c6524d398d7e34e208bc039022d2ff635d8bfc860b028c18240e3804e038a072c02701c908ce0148232846b00a411a411d8072047208ac0390229046e01c811a84b300ec12c42578076095a267c03d099d134e01e84d289a300f426844978056125a026c0250099012e012804a81cf009c07345a3814a168a027c025009d038601380e09beb1cb46fa4d058e3a3412688c0451a21351e0208d4689df011427744e7808a139a275c04509d513b602284ec89d3011427444b3806612ca029c03f00a516ae05685aa81fb00bc07e40ff805e03fa080c02f02010c26055830883eb02a40fa4051807e01420fbc0a903ed30161548c0497ef01145fb4133808204ca09ac041026904e60208138826f010409b42638086098a09dc041027512be01984ae820700bc08141f3815207ca133c04304cd09960218264896b00cc25a44b1806612c225bc033096d09160188244848300c412042438062090a11fc031047d3aae2b38eaa882f00cc20b4f4780e6106a7a2c5450c5d271e4e389c91e8727a46774f4189ca1c6a79fc36f1bde205a4cfc9b5133d3cf66ad8db09e5f0cf4472c9c911c9266e3378b4690d727644cd485f8ca21e84043886b13a6217c797876d0ed601823c1c7830eb2159c37349d78fee275c4e24f3b83aa0f6a79cc77d0efe01d279bc29707b121a643480869e6b0b141514f338cb23cc62ce869a89331404281846b09313cbe405840107fe193c0304f2d85ce0b941b74f2b88723ca633588189e4f0364200833e9e4b068419f4f239b2a1fa41b9486580c225c44324f218cde16dc2f34f1f8c7e2d1a78ec30d021e0dcc6f085ec9e371a7c5a4490b9216021a41bc8370019346668c83d89e33018424b88611253) (ReplayFast.packedGroup 6 0x1a6c0a680490b4533966728a1d20462802878c7f714e543be54b8a190c3a0c3c1f890ef103227a44f388e511e223ec1b883bd037a193c86250ef94b62a5c50c861d061e199487490ed168a321c562860918f143b6334866b061e0fc487489db13aa239461e8c57067e0ef41dd881721d7034465750e98cd219ac18783f11016193c61f883910ca2e644d390e9102e27a44f388e511f643141de50e9861e0fc43d182e107761dcc47e88e514a130fe1878c3e9faf3f5c07150e78bda179c05d8114a1cb1964332902315c1438e05885bb0bd1438600380e2a1bf1e6c5bd50dd8b3e1a6a86dc6590cca408c5ae50d9819e3ad286bc6010c1e2b1a39dc73b0515435601380251942052a869cb0d158a42ec5a250d189561bba867c4ab0ba1433674f900b219708845dd50c98b7602dc2f450c7894a1742862c30f20160cfc42180b3113a05ca861ce2f0ba9430660e900aa17f32fc6af4c3fa0160abc61f88e0a17b1cfc145434381be0d0a85dc609204132a633b8ca8a173160c2f350b78cee349468f50b58d422c0206dc0db029d42ce0f78abca16323b40948af50bfa124c25c84faa1132ecc5438a4b14121ac404389b1211242c455e81ef08c20f9c84150b191da2bd2857c72519d523b630385f7020a04a44768af0a15b1a943518836a157199483850a98b6216cc41b50a791d23324473811901ba01242498c71214b1a6428150a38d6a1ba2850c6b31fde138c600509f84260a8284ec83b037a226c0b9509b91c2334c62b8cef10322d7c32c86090bee31e40948b1a98f323bc4f383711032041463c447188e2358284cc0df01ae357c4308bbf10ae092c0268274a0ef0f9483b50978b5a2d8284ac41f1639424e195832d13694246094908ca11f422c12f85fd0cf6418a846c60709ba17e2845c25f09ca418a844ccd1181a1a8434f87aaa10f027c0518278a10b0ef46d4c1670c651ac616d82e504e511c63fb89c318ae2064334866b102e2714669906711f6317c1158221045e00a41878649208236a44328b99123e1e8c3d382e10d6211c41dd833b0b99420e8208b989f83334c668830f045e40fc7e05081998223f2419c9c3139e2ecc42788329f970dc47968fcb022d231e4f488e52016419c1878c3313de213c4f388fb198210941f2906f08be0ef41dd8e9f067e0c040fe80d70fe605cc539889b113a20ec4639079051541fe24986d4982b05cc60a828aa0fb1a845ad4fe98c92171c6af8fe911b541ee3028524a0f316c435688daa0ef03746df8cdd067d41d65d590738d860a543ad50718b5a17a2837c3e520db079c230506b821e2aea834c5ad11b5419e18783ef20cb037c19f4fb993de213c4f388fb13d22394187842507ca0ef41dd833f08be02cc0b982d51f71418e00c8015008541863a185590e8d403e37586e70416403a82fc89911860a2c1e080b302e541764618b98a0af1acc3bc9056a0b7012428150598d66415e38e86e8a0ab27144e78cd311f6213c0c950538d421d9c3a15033845e1a7c70087a720653f8635087a31fc1064e187842507ca064a828c22f183a3a7a827c22f0da93fe64f7884f13ce23ec4f488e5061e10941f28ff8a09b01844b7c96f0cad32be1708cae83270cfc1de845f1b7e118405981930602038c43f886c9fef02cc7fb504b8b223aaa824d0430779411e3d18816a08b1ebc3885043920227ba820c64d0c9220e2805c30f201540fe1a085c98fca17243684da9844208ac6d4503d812a099281dc5b10b662efa81cc659020a301a81bc5bf107540d62128caaa0671b445cc8561107140c63ba8061135140be23584d2a05b0a2c4638880a0572a9c5358bc2a05308bc81250278092358a812ccd119a61b447078340a047180c810c1290bed407e356901d8b7a247a80dc24f04962e6a80cc8691249405e30185d0a02b1e6c6fe50138c7a357a808c6eb0dce403e166823e8adb15b42d5500d82520e32805c3ed201308ac19e5007925a2492802c263003e082c600500398522052800ccef1b7e3ffe42789ee9ffb1a9c7344ffb8e521ba27fcc33f077a36fc2308193016606d47fbc17301c621fc44d4ff588620dc27f9c6a70f36247c4f388149fe3165c2734fef8d661c7c3884fed89562d0a7f5c7890dd13fa64608bbf0d5a0a2a7f3c4a5090d3f9635986e69fc7162c2d54fe18d9e2e643b388389fbf10d42198bc29fbb1fb41c64fdb81c620fc4404879845a0f9c181828110f13f660b78bba9faf21fc4304fd58ac6357a7e9c0a501421a6a550caa10032005400b894e9fa30c3c48f4fcf9f7205c27e6c83b113521e63b488789f97221c4364fc99ec63f1e48f89e69f8b00f42bd84d11f8700344984fc1861e334c48f83411d3e1a8c35280df01ae0fb45df86491abd3efe57d865b15f13ef62128a371f77321440c4fb991322e627dbc5b70bd13ed666d8649178528de1f28a369f633ec47d9c65f0cca2d527d8cb610cb62db27d7c31506dd3eb6148875c9f57175c23d85f89f5318fc5b44fa78d0a1a1c00c4fa59f02120c2fc4fa387d6117a7d0c29f1dc53e7e595841f0779144e28985170fc53e764db89691e7a26ba7cdcc891b613e6608785ec9f2f2c5c3b28b129f2b18fc5b64f93811a02243474f919a0e01d425686ec9f1f0bd417c821c9f1b097438d4f8b853e3ce43ad4f899e721d627c3c0990b22)) (q (ReplayFast.packedGroup 6 0x5be472833e810b18444ec400582de0014042864b15bd0216002816f07e2021418784250c7e2b8c7fb881919de19645708c07020a3fe455d90e515b20dc45d9869522353fe609e91589fef170c7fc400582de021400284250c963fdc31f8b471ff2194440c8cef21de19648694ff78c9618fc7fb915aa1db1ba4376872d095d3fde7fb86510c7e286452d90ec9fef192c54b400582de0fc4042830f0b86458432f866b084a459c328800513b627544728c3d067e3fdc1de51678cbe170c00289e1109e440a8b1c7a509863a0468f51618b86109431f915b9ff2206284dc5b90bcd3fa61f886511016193c3b88d5e9f731c7c402416f82de02144178aec82df0214187816f105e29dc5598b51084a0f9483b8ad31fd2197c33586690cca2d7c84d915b0c12419c58d8fb9174a31e447d8cae9fd310941f28a35156629dc187881913d2279c4f788e511f6213c80590671d3e0cfc1de83bb08be088405983011fd12e862d685e6947f184451f41938c0a2e820b7c30f0b86064c8b18a77146a2dac32f842507ca20644f489e713de239447d884f1d3e0cfc80583bb077a452c22f822102d605bc1809160a2cb35ac8058838a2c720bc042516181c621ec4608bbf203e0a2a875c69d184941d635d87ff0e260de43f74193810a170c30e842520ea3fe45598a770b860c3c40c8cef196619643358b5f0c02301c08290eb15a6408c58d837118f2426c5d988fb1222064a875c8190cd632cc40b8ab314ee187418783e5229644cc48a891311ca23ec6b5833f21d60eea83ac4250c3a170c83a8ff9102d41d6042861d0b860e9c3cc91611ff23a9c40c8cef0cb2435c31786330baa17442b3847d20aa03dc0768b8d0316019404b808f20ea3aaa8b0c61d0b863fe4899881902ce1964319515b8cb219948ad515f87c60cfa8aec60b219d456e85d8b5ea2b33ad482a8632a27344e43174085810a455e4038830a2ab1de4373515390fe038a8a3c8372225231e4e8875e88e327443744085810a11c46328b4f118e18ec5b448c788e202146328aeb169e18744635145a1f20ef2816c32d0fdd021623885c3010a197c7fc408588e245148a38aeb170e2da48a6915316f62abc53985c313de213c4f388fb13d237ac472830f201610941f2906f03260ef41dd845f1d3e0cfc042816b02de088413480e301a640b28a9caeb13d223941f28fbd1d3e2dcc10f91518e3a1acc7f5514f97021a845b9514d93de213c8a5c42522930f946df514798ca11c28a2c61d0b863fe42385143833a1a6a8a0c32b227f1b0c3f7513d86562fba6dac3e31b6911c62388f7aa277012427f51298f4244a289cc1d50c6d44de2ad869aa25f098438d5055834e030c07e447188e20c3c1d386590cbe41545c38b690c66059c2129133225d44d60d385d8a2670c3c1f28dbf077a44c647d8912a25f197c5b4866516ba19642f08ad10c0644ac6698c78a0ab1fdc4e288fb0cbe1964187905515c618cc0b384251bc941563fb89c50cd219ac32f84710b8610948978a63153e4152817c0490a0240bc281512f91f61964187863302ce3792896c2510fea2ed47d7512b9d4e17442ea86330c5e033c0d380c3031611f42b3833f012e02241f1854b1756203a894c22f1fc144763908cea995f0c3c19f83bd0776035c0e08cae88e344747bd865f14c62a7c5718b4716d21094238511da23a3dea893c781101d449645d88fca2470f0c1de82ad05c2420a890c5631071447634a86592239447e25c850115254476187863302ce10941f283bd187a446e488846088e31fdc4e28cd308e144661108340a22f1e043764d6b861e0fbc6b55077861e41da88ac27b0eb52fae3fb8beb20cd0fce1f9880b055e0eea889c43508662e62888c77113913fd618a8ff4a21f1094881510d81e206c2885c3bb077e0c740b9510985b61e9c1728aff04ee3a1c0248af4a20f19643328af90c06408c578831508621fdc4e18bb306e204142fb51058aca16aa881c3eb1b7d440654480150032005c4bf50ff9f5e2bc287ec64b1e3d43de41c90f6a1f7261c40c50f9837a02dc0b94c1d983a0fc4187833f019e402c5a9905116ee194455b8a390c9e22ec2ec886111fa12ac43f83bd0fee2d0c86280b3139a06f40da80e3199201240a650f7973243d62cf84c10a0143ce0e181b9029913f62cf84c109f943a60e38663173111de6ad83f10ca2202c3278c1d07e22d4c8288b77061e22ec47e8ab714f628e474f900b067e08844308865019e21fc46485d9091212ac3fb8b43138a272c08c90e901c6433402484ff08ee11d448f50e9816602d41e0891f05be1cea86dcce3029d339660e833e987f005c4b24bcf8166038a4c1c017136d178658c90db15a10016328830f07e2202c3278c3f000a20644f489e713da223c47288fb12f230cc19f83bd01663f4c41c90f310c100163f8830f07e2199467285e1000a2a2c54d86011d6a31e40678bce8bc3178461989831419001633583f1101630fc3278651061e43a442180050072293c44e837102e623bc75cc8fb0779339634a86650cb20c3c1f88ce521ea027c54d90231d6a301c53f80cf020a3ae40a650f58d2a1994335865907e2202c61f864f0ca20c3c8748843000a00e401b8a5f113a408c0b98a43077a053444788fca1e743144a5887f21e533a66748a0ca1e7020c0de81b501c6) (q (ReplayFast.packedGroup 6 0x3545838ad708ee422414a86590cbe19ac334866515f62be452a864b15ee180475a8c070ba217d40609159024e03dc0a8818b218618c42c78d1094ab10945438a4b20ea181440b85f509ba2bfc3cd87a716022e645438a09074e1944327864b0c5e18cc41c8af70a7e0a9c5c68eb4852b10941f58ad7103227a44f389ef130a23c449b8deb190e213c405864b0c7e1d8c57b8afb20ea2bd48878abd0c1e1744244829514aa430c57f88050e52431457e50f7898a2f1637c87e50bcd0a5655e860f0baa03dc07685d109122bd42128a8914162b5c3cc8a5521862bfc3cd8b01172a25fc361875b0eb20a545e250c38e46201252aca5508c2117c7d7869904da140a83ac9e7190e192c57b864f07d6202c32889ef109e27a46f588f1130a10945438a090e5e45743058afd0ba236c43b88489160220e4861907515fe431634f8c49075a1bea83ac72f0f5e41d2861c425150e292c3cc907515fe1e943d3906da0da2e6283aca410d761c4c83a824721fd424e328864f1abd42268ab847781aa2c1441784769f831c7c37448ed83de119223bc0d5160a2c1c5438a4b14122b5c581847715ee23b43f989c51396270c4e788fb192e04645d98c57109e109481a8cb3102e33bc32c865f0cd61e6457c8afb1f822af48588af10252424c2fe8aff09721e6c580877b21862bf42498f49211209ac27f50c38d6a1fbc3ac832b065a151c4bf50b1862a0dc47e580b72245424e3cc86591766282c09485fd0972138c8498afd0926422485884ff0d2e09bc23250938d661c743f7871306560cb40214fc1884a07bc6e0846507ce3f02476c0d515ea2c0c58387f713862ecc62b9093157a109440c8cef0cb223b457c50c184a23eba849c0d516062c1423b8af70fee273c42789c318ae2c1c5438a4b14122b5c21281ef1b822064659846507ce19ac7e0c30121053db6355824b0df511c6238875a88ef03545818ad708ee3db43f989cf109e273466489c318ae272c64b84f1160e109481a8cb3102e33bc32c865f0cd62be457d862f1f822af4301905f8ba23fae23e8fe98ace12c27e0c5c3150e292c02481ef1b8244240a7814d07d22e64058887d01c93db606a8b0315ea03545838425206a1fd432c865f0cca270c57d8af9176618cc2ff85d511da4152793c63317d741542ec473b8cbe40d223bc0d516062c1c23b8abd206a03548838b0688ef2c1c3fb89cf109e37041f18789101d035600280d515de11dc5c483f1156e28e41878beb16ee08bc52888e711c223a44758cd317aa30f4664897913c2244c328880b1eda3fa43b18cbf11823c9c39d8ad49e4f192c5a98a3b0c1e17542e880ed091231245bf87af0d761fbc5ca875b043229a239dc64b16a628e43278ab70ee220e453d81ef220610842118b990e7631b4305866321ba2d0a39dc64b16a61dc431f85d50ba2033c244814921f21b441e086a50e752fae577847717120fc45f588e711d223ac66981191992278448986511016192c5a98763157228ec7938ad50c1e17542e880ed01ee129425689b500ea1ae411c8ffa9e4f192c5a9915d1686193c1f88aef156e29ec51c80491e4e31b48818d810842108c18190f69e4f192c5a9915d168617540678b9697d72fac60ec64b16a52fae5f58aef08ee2e241f8830f0b862adc53d8a39183a183c6368ad50cb6199c3318f270c9e45948628b99084244ca60ec3f121852fae577847717120fc4187833f019e2f1c5a185c320161b1c55b8a7b1472459c3078c6d15aa3c9c068864f10ca43344d385b9097a179c6ee895f0d5a321c3b9880a978f182c63f44778c9618fc23b8c1c81ab00145c5882f01a9276636888338912174206ac00515de2adc53d8a39171203545a987f7138a20cc7e08b76906700145c580d5000a2bbc5c487f7138a334c4e18b5314720c3c1f2833f01ae2fac55b90c114f63584110821f0f120e9c4078ecf13b220cc5c249d98d6a1bb437487d30e562e5425748338c92171c43088cf0d5a20ea06ac00515de2e245c5830f07ca41445bb87f7138a27344e78cd31992213c6b089d90cb2424c56a80d520462c7420f883281ab2b5432c83e5061e334c19f80cf1ac2088410f900b11f61e242e18ab9156e29ec51c8a3b074e3ec45b0861d225618bc31985d9101e1834293856702ce06a42448b4300ea0b0c5e38b85077a417c21080d521d220dc25e85b90d5a11e25e3cab914761ad45e387d31fd5417e0b38667074e0ef421090e910fa417c0718733015e3aac04b818aa1270f941878aef067e033c6b0822114f628e41d3813d03de36fc6c080d1074a107420f842304de2c740a6810522b6177408e838d110a424c2348836a2b719647d8912b0bb212ac30c49d9800a2bbc5c489d922b5430e18790c2a2cf033c2ea515b95aa0f94187915b0c0617548b0c0cf19c9456e1f2830f15aa170c53d8a3916c21fdc4e289c319a632e46b0833f0442033c87185d50c1a2d0c0d080e310f62efc88dc4bd213527661f2905116ee2adc53d8a39061e1fdc0f790c1138a272c4e189cd139e334c08c8cb9199225e44278d61067e35ac34d84611b02033c068855b083e1084211826f13b243348b2814d0b7a22145cc8ed1023943be25590d2a1cb033c2ec50d38bfe17427fcc0b1022d3fde30185d49fdb0b6413b49d98b862adc51c904d0abe156c2ec905b1fd9) (ReplayFast.packedGroup 6 0x25441ec9275104d4a0e14e8760a5030bec229527f853a110c1f0527d87f210ac18689e913de2394478884f067a0dbc134927b87f2117a93cc30d0852044c1b850cb8456432a832c3f720c949de33b84c10bcd359e20f8d66a4eb0bd404d87c7054549ce50785dd061a18840098011001e041409d81d106e2075c20f927187b625420e5c1cb027549be34f8970a4d320dc8c7406d80260044007926d136e283c18681ef0fee270c4e689cf17663324427806d06de11944b2826d029e03749134e31905628ea036c00f0022004c507841f12a210ac51d8429084e107493689b7061a18844fe89f5004601b47538a1b24d245bc31d86490c9a00841f183f5129e20e433e83d9173218bc41385731c6149b60078011002620bc8f4526b8cc64372934ca0f021e07bc18689fd004603742d68149111a222c6698bb319720cfc1b8918d20e217ac324864d07ea465a853c0dd214d499e131871aa4cb1e844344d5184f63542931c92510a6013406e8496a4c310e41b881c51031497e3b7855f209d497617882a2a4b712442ad84faa4b31fdc6e385eaa4af210c48250b1886227f44fa80230fee27144e188fb18ae2ecc6778f29102e32cc858457f8afe49562368530a4a723dc1b95251822617a2927c5fd0bfe13a2926c6830c5d492e3fa9249919e270a91cc0130022003c2d785ad2471327664e87f494eb18bc53a52478cb2209a837c42320dd4856082812924293ca621a8f28a48b068c921c19d08c1490630385f6a47f1e6440d523d87920a8291dc15b140548e6010867d129d48de0098011001e18ec913523587d6202a917c3f113ad488e4de91df8c063afa8eec839038a2e62310c0130022003c8ee89b7061601a4017802d245628ec3fb89c51386317c5d98ea71436488c5138621141e10ac1b88105246a48dc91785b3022202c408380210b9a280c249863b134a253c30391df02b948de9158a3b001e00440098621141e10ac8ee89b70fee270c5d9830b06de09245035235a446289c7538a1b0026004400791dd136e1fdc4e1830b0b621a8c467522fa45628ec007801100261884507842b23ba26dc3fb89c31766315c18589fd13ea008c41b8f2b102e32cc7968b988c433a9c50d800f0022004c9158a3b06420ca44bf8a1307ca1882911c00f0022004c91789b90fda00cc0189222a46708c41fa833ca46326ec212832912a148be403922b23ba20c2916c4371e5a205a915c00f0022004c41591e8a4530a743ad52279d4e26f2912c42b06dd488e3c486eca443172c1a0521f8f5e42ba90ec7f7136d486e1178d8aa433076c0ea83dc8c4310940098011001e47744db830b13fa27d43fb89c51386334c47d8c5720ce0ef440b8819196618846575217820a077c0ad5215a0e2287a909c1ef24231184907c8bb122948363df87bd0135482e81d9209914e08ca903c711240b1c5c3dd8262a407004c008800f105e480632589b8a3bb004c008800f23ba47fe41789b8a3fb1a8c3528bbea14f08bc853834092b708bc2498c0d06821f944ad51dda3ba47648f251fb87f20cfa538ca71067d47e64ed880aa3ef05940b081cb03e547d63bd8758a3e720a44dc51f187061c6a8f7c6fd021a406a8f6c49523d712345dd51dd801e004400991dd23d326e48f3cea723cb192c50d51e18c76253a8eec8291476287c7538a1b23ba283c2d68665061639045018069005e00b40098011001e18ec4a791df23c2478e0ad880102b947867a7813b03a218ca8efc1f30392475c31951dd905228ec0098011001e0c84194897f000a284a8edc5910c6d47663008ebea3af073c0f951d58cca3da26d9c2311b65474e12886a906e6044441d51d181f20d728e7c07100de1e5a8e6c3e306c1472e2f58e659cca1bf28e4c251021e131402488cb12c6259c64b889511ee09dc0a6845906e9471e3978524a38b132c2668b9aa387103c2088074a38323dc3f551bb859646ea8dfc1810c6d46f623d84eea37706a420d51b9821e2b528dbc3db05860f828dac30d07f23ab216ec2dd04060a228d9ccb107be0bcc79a51b187f208bc8d451af90661b328d6c7ef018a0cbc02251ab86e246342148868a353261447286cf234f1f9c19e51a588820f628d1c555092d4686352831111b52ee61148bb89caf091c72b50458d7641128cfc3ff0ee2202a8cec6a50622247a8cdc3970715465e01e9196a33318042fa51979072463a8cac6850f96209a8c9c1d10265464635e86bf135d463e2c081c7173146361b882e306e5462e2dc84bd0bd546260688313067d461e1fc88e5130a0d1419e80d901a21f9c18886cf0da21dbc3b8848b17753e163f68f84a30b129c8695183802e00640205147897a13048a346738ce6347a8c0c7af0e2545fe2dc8836a2fb17e42ca8d10a2f712b471c5179814a027c2818a92a2ef19cc40a5175891243928b9c0c101f945c68b683baa2df0374672516d83fa0aac1454e2b843e38aa8b5c2e11731459647e89e922c945a644a8966a2cb0eec39c8816a2b727a44b09070a26732fc87c512b92022782891c5ad15bd447685688cea21312042c784e692b7256c2e65107898a2cca87fc0370076299c862c22f04e9323e3c98c8ea113421c1178aa2891f123c27d5075807a00e42f54bc190a6013252ac6a7123d0d0e18783ef068518c65e08d5e852b1acc88e40d5874e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5436681fb04d21a7c12c83051162235293ac0130022003c90b89b724e648743fb89cf109e117c1818a06a0ff48740098011001e485c4db87f7139e213c939845f214a4a1c16b8461139604644e28cd113fa008c0ce883911a649d41828a1b04d241fa943ca0f002600440079217136e1fdc4e18bb3243a012c5058faf12a2275c94350a5802600440079217136e487450787f7139e213c939846108be270c5d989cb02322714668804b13fa27d401182b5033a158c4308d5f115242941ba836f036e1f9c18c83171076122c368823304de0c0428184ff0aea21a2852c9fd0ac6008c90e80130022003c90b89b70fee273c427927308be0ad4230819d1072234c4e5811905ae49d41828a1b04da124c8525287a3c626e293ac1ed05ae079c310802f0062012c505835f242e27f44fa80231abe20e443488d3060a09b41d191df21ea287a939c04b239b282c310802f00624732938c0b11775488e26285a2a43b003c0098011141e107c4a8804b23ca282a90bd0b10096282c310802f006220041af51e5a3c647a2858c00f0022004c0258a0b141e42c418a895123c626e475f91e4a3c71884017803123c310241b050b18096282c5078621005e004c008800f006242c420f895106c210248f450b18096282c310802f002600440078031216223c447b8915139e1fdc8f050b18026004400790b1122a3304936921ca3c328cc1af836107360f8c6df897aa163283c1b881050096282c310802f005a004c008800f00620d841f1846103be05746d2c1ef12f501b634e87ee8097283c0258a3b085601b46d2927313de213c8584da59b4a287c0258a3b24e2283a036cda5143e012c51d8665141e10ac0368a03061a27f44fa802f005a008c8f092170fee28cc30786111436285c2d691e311de23d44788cd311be24544f4924520e249dc32482b110360414089883902b62e640ef8d20a3c7283c186806d140647840258a3b23c610ac034802f005a0dc4082815b03be07cc0e4927313de213c9115273941e369450f804b196e28ea90bca0f009628ec6d29217143d49c6478923993d232da90bc9c318ae32da8f1d217039a01b4501802d005e075c8f152179b4a01b45018069005e00b400781f30276478e0ae815b23c320048f0404b9b4a01b45018333005e00b40098011001e012c4a891e1242e478c2229272a3c70ccc00780130022012c4a891e1242e01b4501802f005a478c93a927111ee273c00780130022012c4a8833303a248e293ac333001e004c008804b12a2478490b8da500da280c017802d24e704ec8f152718666003c0098011009625448f0921700da280c017802d23c647846d28a1f066601ac034928f24e5485e310806b00d207cc0e681c9252142c6507806d14060c34034802f005a0dc408290b102b947865078da5143e004c008800f136e1fdc4e68979138632e45d9806d14060c341998ea71436281c1cf91e1242e109c126836ea42f283c1868da5143e1fdc4e28cd32012270c5d9927913fa27d40119082a3c316b4017802d0cc63b4490b9070a0130fd480442b187ea0ac419e486f81ae21ba792c3f71e4942c60ef81f3039a0724911485987ee07b4908404b941e369450f806d14060c344fe89f500260044007841f07ca42c44de91e10c1e18344db8a170fee48444e289cb1386273c0f681e719a604645d9884f1d3e0cfc7d7837108be02c41348f1701c621ec440886910b2012c87a51e1801e004c00890b11d7e26f2858d0b10fee28cc0098011001e20a490050b1941e0f944e28cd31d3e107c4e18bb31f5e273c427845f04d2281a6d2c06d1406283c0098011001e477c50d92710c1226dc3fb89cf109e3694509841f2162359c51d81df250d36966d291e1039201b450192710c1236940938333005e00b494551e180da280c6d291df1436004c008800f24e218244db87f724ea11148f08a3aa4eb0ccc507862100d601a41ed841b24ea10ac718527580da280c507830d0026004400792710c1226dc3fb89cf109e270c5d9922306e2077c93a527180da280c6d2812700d200bc016815d23ae17da91cc62100d601a40098011001e0f6c20d88292439488e50786210026004400784611ace0f8c9384cbd909e32f28f3c6030bad36960368a03002600440078da5244547864e18c57141e10ac2ee8f2b102e32cc50789c317660c3479689c519a610ac03689fd13ea008c7e58b9901ae41041fa833e9b4b283c6d28a3b085601b4501830d13fa27d400980110046003c8f08609136e1fdc4e189cf18ae2ecc4278f2b1032205c65986951e5a11845cc83f52081478600780110026479c4dc8a0f1b4a28ec215806903e601b4501830d005e00b40ae810506e223dc4e7882f243936960368a031b4a003c0098011141e0c3431087ef0d3a47843048603136e286c3fb923924914786019802f0bae478450d529187b64a3e414841aa3c3003c00980111b4a19f48f0528d853a0f82945c39f02b536964158da4a513160437c5287941e0c34943927506e14a1e0098011001e23dc4e79285905a487293ac06d14060ccc017802d020a05740ad8609073d369603481f300da280c199806b0026004400789b9083649d46d2860323c936960368a03141e0c34017802d00260044007815d020a20b46d289b6a4eb283c310806b00260044007841d083e) (ReplayFast.packedGroup 6 0x4a6a8f2c0130022003c8f24f03875a289c1178cd119a63804624834506820aec1fb923a9d4f48dc02580130022003c4b286f1005e284c8e68f0314160e5c1ca89b712f61fcc4e7884f241a28ec33e8ea6a41b47346e04ea783de118420e8ea7241a209a781ca13075a289c51b8cd3138a1fec5198013001e0044187869f239a476450d8de9134a1814025802f073225ec48988e717ca3c0c6e08a3a9e07012c1d68a270d3e19f42fa85f709720dfc78186f8a39b0f948e65237802600440079237129d4a56024929ea5230f941878eaca4db1fcc4e18c5718f548ee1d68a2713fa008c2b09215891a01a46af4f5d85e20f82753c04b0c42004404a813120fd38c609883929797100406c8344942f19dc68f4a078b6e48ea4adc22f12b61f9c60643598f36205a0aac59d05fe1f8a04dc48b0d461b42034c9f500460c4c1888bbe805f00bc5098011001e004c7ae897f07ca49b44db83ad144e4144503403185fe117a017d2910c4200cc017802d00260044007803100d20d644bf81550042285c4d28bcb0136169c26c851e9797004c008800f24da26dc7538a1b009618843f9838d139a332494e409b809610fc21e809a942f004c008800f24da26dc7538a1b0ff627146688c5f19a62f2a0aac0690022003c00980310c4200bc1ac897f24da26dc7538a1b0fee27146688c5f19a6055450b8bcb8c62281a0aacea71436004c008800f24da26dc3fb89c3197216b4948804b0c42055425c85eb17960414515838d071e098426d843f013505562ee8a1b009600cc017802d0a3e14842d3861702aa056c0828125242a42ac04d865914761efc21e882697970eb4513804b0c4217ac7a4806b820a2f2a034c3e300d638c4008800f0026478c034897ea47719bc2f440699d4e286c0098011001e49b44db87f7139e213c4e68cc9138632e40348105253a4a52034c04b0c4201a4017802d071a107421f8dbf03e648ea94ec04b002600440078105025248744bd406b8c4200bc018806b00d20d7c20d52918c4200bc018929100260044007926d136e1fec4e58c97138a334c62f8cd11d4e286c94e8a06a53f12fc27f529d875a289c4fe89f500260044011800f045e18c44d2872512e238046248495091a4a6c1898311177e20ec931834507ea0fdc4305263875a289c2468495045e27f44fa802301ba498c84c82b504f14a6e1d68a27045e27f44fa80230682402406e90988c630eb4513822f13fa27d40118493181a413c3f287e70d4a1a8c2b185cd20ca402431852998cde206294bc5b70cb617a20aac04b0c4201a40aa81f3039a0e3294ad0ab143d3d763108f5ca52716b42f5529186be282a947c62f0b321d62943c7c70d02209a93ac1b903762062939c3890bf9356e3e988269aa3356c5d143ad806600c41d68a331aa21e2475e522b85ee099290ec1ef01ba05226a8d22b1476003c008801313720eb4519921d12fe18840358069006600c475e872908361d8c3bc86eb18ee2e8c517869d12e227744ea879b133e315c7228743102e35444a8522b875a20b4519521d809618840178031072e0d7a90bc80b11ab321c48943ad875a235451550b1848e0e4a1d6c0130022003c3108033005e00c41d686ed0ec61e244dc87f5138a321c4058ba307c60d8450543ad8d6a28bc34e80130022003c31089fd13ea00cc017802300621fec4e589c317ca315c1d68a0b06c20f8c9158a3b0f36205c40a8c691c8a10bc216858112a221a48f189b913ae1db43b58d5f0bb2195450d43ad8ff61ad4517869d075a287c8589117a45628ea858c9c318ae272c5f289c50d6a28bc34e80130022003c4b289fd13ea008c3cd8817102a31a4069842f0bbe1604265901b214b0c4c48f507f84ca0e4a1d6c9c50026004400783ad0f321e6c51d907f104e20ac33e89b91d4e43f283fc8fb190e012c0098011001e10742208a1307ca0c3c1dd882b0e722e8c4dc43ad8666272c5f280130022003c4b287f10096188437d8247075a382e1c5839302520e921d6c9cf109e270c62b89c519a6012c20e88171476110450983e5075a3582507c2e3141d369610281fb0679283e16b845e8a1b1ad488b404b940e004c00780110a1a25c40258a0b0c4200bc018836107c648745079217136e27f44fa80230ff6272c4e189cf17ca2ecc427845f08c20c0c180825106de1f9c1ba86fd0df606dc9438583033a4292286c50d144e235601980310e3a31da286d21d002600440079217136e1fdc4e7884f24e6118422f850d056a27f401181ed11aa158c43048d5802600440079217136e283c3fb89c518be270c5d98cb9243a273c427927308c2143422f82b511aa269483f8da5143e25941808e0b143607b485885ad1396325c02589f50046215c43f804d01c21734365848d04ea092441d50b18b5a283c4fe89f50046043c0f18d950bd61604852c8691fa9369685880130022003c3038da4a0ff487450780130022003c858831906e2041c0888a030c0e008238ac3190b66247a286c013001e004446a89a5243a283c90b89b721621fdc4e7884f24e6117c17f89c519a24a1c123896504d209443678a2b0d3a1a8439289af0f5e275c38a89b90a1a1dec3f14e0ba42e42c40258a0b0c4200bc018860d1c15235690e80130022003c90b89b70fee273c427927308be271466890a5250e0b5c93a907f0922)) (q (ReplayFast.packedGroup 6 0x134295dc32f066226ea8f7cc0f19722f142f385ed0f4a1f942dc85bb23dd2f166078cb917891b261cd805084030ae419c80611abe247c4d486c904021dcc3568bbea5731854028851ea56f18042e850378b7a40da95ac4dd186242bc38c8f4d02461afc02152b38636247a7e7c62b037e06647e752b1930a23948d386d091b31dbc46c52af951a005c00a801913754ab635b86b913754aae34a9210a5530c9419391cca54f205c659927505b62e62952cb2f1d862c6a951c02b00521b52950ca0114fe219294fc7130e22135c12f8044a53b1c5418b883aa53701844d48772a4df1b248d3526381e603ec0c651dba3b618ca91eca81002e006400a897aa46f0c341b75231835e03f2913d0c106de0dc4128810f159943065ac90c11645216e24487f7139a25e466489c31972272c5f28c97138a33442ee81ef027a170c3f88a3d013a022c04489fb011a17642e880cf0c3205240a784f1021a04249138aa10b6e196c2f38ed12136157c3208497124a24ac496885b09a2284c0275227891217442ec834703de1fdc4e68cc9019e05240878a8d021217743f8813d0c3213c44e18cb9138a334c2e18a3d13f6489c32c855f2136125c4928bbf03f200bc54480f306423d544a3509b88d6426a913c6330c5e04f42ec85d1068e415406185471eb6251a8e1c80f07c6119a007c00f2385460e0079182991f003c64751ad801e46b2845c00f2115418e0079062a11f003c8474f91801e3e427c5c00f1f153e860078fa08123003c0484f59801e3d627c4c00f1f11023e007808e8083003c0204093801e024a021c00f00853e060078f80808b003c0224a69801e29a27d2c00f1f49341e0078d069dc7003c7714f39801e3ce2764c00f1d91333e0078cce9807003c6014bc9801e2f2203ac00f00e92eae0078baa90ab03740f78a3b029e410442a804ea42b1e643a051e9923e1944237864f0c963c6288bc00f242a25a40229237246248f430589b7222e1d8c01f87f3138a33448f492270a3d48f691e882f136d48f60079117242a48ec2ec8043008a1fb491b871712e225a43b187f3138a334491e80fb12fe38044b2523d801e445c4a38ccea47715bc25852378fb2445a918c00f222e17442b792150962011401f92270fb2148a913c7db222d48563c49116a41b19bc40a52038d42492a8f9c60d01f947a600787ed0086011424485170d9a1c5c93751e58c1a05728e6c00f2399478e2b38548a3bf0b0c91e51cd8c023e0288bc00f011e01040228093101e20ac41783e3136a26dc88b91cd23be1a44611921312f5477e3198bf123b306a40c551cd936a445c936894ea22f10ac9184f338f321c6a789cc65136d3c0e16082a09ddf0c346374d178d761f0438d4bbb8d761c6a5dcc495091a2ee2517c80f1e261762515cc2b099614d44514a138d3e17241d68a0b1425289e2f585810bd10eb660589c90759284e80d8b9904e60ad441c4a0b849e1ac437d4a03821a17a40dd81488b9308b41d6c223177501a62d685cd045e00bc2468341068a1f9c18981a30d9e20ec15d88608097003c021804106160c3418789bb1d3a2542017c22906220d02016c10f0291008e68b85cc802716b4008c0dd12b1003e1d68a270096004c008800f005e01a45018399072a26dc4bf8965045e1fec4e2802d145e1a8490d8769244e33441d68a270da2008c2e480df2476247a310c6bb0f8a48a2016c02d14561aec31087ee80d307bc017804b00d2282c77791e3142647340098011001e0e5c4db87fb139e213c2308425222d3bbe0098011001e47a275fc77107f6202a753c41d1b7d27f60e8813480d3003c009801113fa26f40178069027a0ccc1d2802e92b70c0c6c04959892625644ad49fd805e0ccc09e92030749008e1d68a2713fa008c62f8cd306820d143f483f70b9a125490a4a3b87ea08c41a24a33898a287e2db865b0bcd286e09886318cfe17da2acc4e90bf901a64008ebe8067091c0828392805b18c450f80130022003c4b283ad144e00cc0168ea70b8616b45198a1b136e1fcc4e289cb138627346688119197225e4034897b0c2e07bc51d89a50ab2179c777869a8ab3004c0078011075a289c4b28631143e3a9c50d89b70fe6272c08c8a33138a3344034897b147626942e18617006600b432d8559097214743ef8520943718c450f8ea70b5a004c008800f12ca00bc0258397073225fc4bd80dd03de3c0c446895f12ea31c44d28f330c96199450d4f33805e00cc01685e70d3612e42ce851d1006147a753c00f00260044913490b921610ea519c02f0096004c008800f116e325c4e587fb14660e5c1cc897f12f603747814069875a289c0098011001e259434f802f00960e641ca89b712fe1fcc90d822f138a31246068cd300d127d6181822d04e515663188a1f0b5a0eb451380130022003c4b2869f0fe6272c5f289c3197230ac4e28cd1139a27f44fa80230bd63d2437c810d0212093c80d8b99091a228c49086cd0ab21cdc29a4a3b898a124c89d4a1ba3e628ea318cea70096004c008800f12ca00bc019802d23ca25fc3188a33073247644bd8a1b03de0374781888d12ea4a7463889a50c0a17dc79991c68c630eb451380130022003c4b28ea723ca25fc117869f005e1fc43f9921b074a27144e591df19a2317c6698c971436312431880699e061584246926300d2) (ReplayFast.packedGroup 6 0x2a9435986b5155a2aa434e84c5105a2ae43cd8e8108b9200e3e787ed0d3a022c044808d00ce1b1c42e8aa912ba18043058955153a2a540678f73098a1b0c360894701e603048808cf71b26200c54292cb045e30445464cf7811a022c044895d00ce1f3c36389551ee61b0c360894701e64404061885d1552182c54a8601153a13143a68cf70c6e26045508cb9143d364e05680ab0fc61e643d886f91cb62ae26bdc5ad1cd1217636387cf0d3a023403386bb0d7a1c8c55680bd1af621742a58d9315721e64367898118ae355c40a485d815a02ac032806710b94bb63a8862ea5d338b43684e5b8cca212267bcaa90ec6380454249558c1644742ec47cf92aa2a642e880ad0156022c046882d19ee2a9435986b50db21b743e74cf7905a2ae44178ab512aa2a642e8847f0baa019c36384b10e5e4ba45fa8e5b19ed4ba603389551532174423f86c709621cbc4168ab9105e2ad42ea80ad0156022c032808d1d2e4ba467b89470d861e5c3e7c7cf0fc533de55a808b01120194031808d018603b40798a812202106c0f783f9174633dc975c8d508c14ba605680ab011202343b187650fc62ab43a886c3128e030c06086370d1e17da6d0c8291b414b9e23f84b4a5cb022c044808d00ce19643328a9d0bea17dc32f8d5709062a842a586330d86031c4a352e39236206a970c1890c6d38ce7418e32a28f1ec4556511d88fe12c288cccd112bd3c2623f923a9cd716dc7e392989cbb03243f74e378ec635425c6c3112231178e5c68aa91c6e1c742f14c2f862e092491245e38cca1fcc4e18c571a7e451c88e85e30b7216ec3f487e5154a1fcc4e18c570cca30bc4e28cd1152a317c4e58c97023232e472e8a991032205417381c319a6022c044808d151a3c2488092e10af213ec24485d3150a033c73552e1947a02744fd8b99106e08a43688489005e033c2e9511d954a1fcc4e18c570cca30bc4e28a95228e32e440c881505ce070c6698a3d013a022c04489fb011a49dc2f38b9910da12f488e8a8d1e1244048ce8a85107608bc05883130681447651e89fb02220da488e4f09954a1fcc4e18c570cca30bc4e28a95228e317c4e58c97023232e472e8a99103210744e68cc9020a0c841c9838d048e0e545428a810baa012413b80cf08b2053a72ec1050152029c2d6849324ee173472e80cf03422a240ae8a81021e04340a08a8d0a06156c1908a3d013a27ec40c8815083a0b9c1c98b99048e20e44fa8a84863f20fc18f4e37985e2a545c68aa9015a02ac03387f7138a270c6688c571e121a7435986bd154a12c433285d1102a2a643cc8e371ab13c266178a95171a2aa48a387f71386315c65c89cb0232325c4e28c5f0bba02347848aa50cca4b8454c88150f321c44273847b0ba14b860828a3d0152029c04e89fb0b5a124c2f385cd097212f406781a121c6057454081410a06156c38b8247150a172413a4f09985e2a545c68aa9228e1fdc4e18c57197228f404e89fb25c22ad43328819102a070c3cc82e71e121d8c4eb81a325c62a642d6865324ee2e641fd8838a5c7431c2ee808d25c53c2633285dd011a3c2437384a525c7139c3884f09953216b478485e6a5c31e246178b8d1552451c08287f71396325c4e28cd318be022c044808d0dce1ba4244821f25c2440472e8a990baa370e0678dc29cbb02a405385ad0b9a033c06e8e5ca5c31ba410f86e70912041454a80a9014e019c11d8a8525c22a6425785ad0b9a11ec067815d1502012413a82470e2d4b862528c09128d451e8a392e115314b7e0b28163018204ea8a3d2df185e2e345548665176217a42f687e50b7612e43fb8e610f321c4454286b3228d4b863f989c3197242aa96fcb8d15521c7461786650fe6270c65c85ed0bd241c43f285bb15322a148a3c7f31386315c3328819138a33442e88a95154a28f404e89fb00ce122425886d108fe08bc1118a89228e389c5484c2f971a2aa43928c2f0cca2a9405680ab014e148c29284b909121fdc4e289c319a2315c65c85e70fca20543cc86cd1c6f1d8c3f14c2f971a2aa405680a70e4230bc2918a9909722ec42d686650bcd2e3605680a70cca1fcc4e589c317ca32e45c692d7152a38dc54c85ad0bce12e43958522a5af32e462b8a3d013a27ec2628d4f0bda2f143f285bb0b721e9440c86fd0386398e80d8a849c6f1bc42ee872b1cc52e363328aa50fe6270c65c89c519a21774408808d01121a445c68a811c6e1a7c41986d11c5a4b5a5c6caa50fe6270c65c88110bba022404686911c6e1754419813d0fe627344bc89c318ae2714668869f147a0274045808913f6023436686d10ec60ae496d8aa1171a2ad422e86510ede285c67787a700c220e44a68b99038649d476d92dd8b461a6a5c6c06500ce203c3198b8d0812415296dc7f3138632e462b89c50d3e28f404e89fb0b6e4a645038e47123e179c173810d021207fc8e24e37811602240468a990b5a179c71b841725b318ec3178aa0a5af34dc54452d58da21f9c1a051bd8a4646f429252d387d62c226a5c22f1a9628da968c409259f0c8c1ec4a5d8fd229727f4cb951fd14b365848b311d0a2caa965c38f24560e32964d13107754b1e14f875ea57f0d7c1ad81af257d4b16191835b258710142038074a5830c9435c835f06b61ba437581af0ade4afe1678074a57b199440a85e70b06))) (q (q (ReplayFast.packedGroup 6 0x1d8c40783e3154a1f3c558834715321fcc4e7884f138a334c2d687ed0d3a28f404e89fb145631447778345092a12348ce8a8d01be035c41d839310c21074693c2b508bd28ae4018aa50f9e2ac41a38a990fe6270c65c89cb17ca271462f89cd0b5a1a7451e809d13f602f436582b904521ccc2e6856301be035c4308d5f107624fc31d8a2a945f200c55287cf15620d1c54c87f3139e213c4e28cd10fda1a743668c0b092a12345178393151a200c55280bd0d861b044a380af0f9e2ac43f989cf109e080455a8a3d013a27ec54285c9105639f49224a2f90062a9405e86c30d82251c05783471532123424a8a3d013a27ec20e8a85248a17222f1c6f10116085c13243478f9e2ac44018aa50d3a022c044808d068e122423f8e630baa178c361894701e644043fa89c519a24ba22f1caad0bc62a7451788030f9e2ac40338347223a398c05680a70a46137455484b91de2080455a869d1cbd28be2f18a9d1006398c2ea8067068e44743e78ab10a1230842fa80c1150a313c73183470912200c5528201156a1a74044808d0d9a1b443b1822f101e20ac544868f0812349a2f1c7cf1562398c2f18a2f1571398e401834709121f3c5588aa50d3a398c05e8c509cc71f3c558806710060d1c88e85ff153a1834540851709122a9434e80ad0156022c044808d0d762aa43f989c519a21b343688763145e2ae4348866525b62a8497687e2945f0804501c82b15690d1e044808b011a28bc5508201156a200c2ec8aa50ba20d1c36186c1128e03cc88080ed15021f3c55880cf0d762aa43f989c519a600bc4e68cc9138632e44e58be5018202bc51e809d13f63a0497d8a9d0b6e280c32d85e7238a20ac73187a715713a065178201156a20ac7c94a2f84022ad440185d9154a17441a386c30d82251c0768a810f9e2ac4046808b011203cc88087f3139e213c4e28cd301861fb431b874d0eae28bc407830f07c62a4475383e090073a044f488029e173bc437c4e5f98d236ea401c067011a1ad435b854b04022ad44158ab91aae397c40a465383c61182322c18907bd08063e78ab1189e08043258a990ba2200c3228aa508fe1224329869d0116022404686d10d9a1d9455686c3128e03cc710ce2d220119162e8847f0f9e2ac404686b3219e13a42fa87f3153a272c5f28644909b1d943674653840217546d546458d662aa434e84ab152a131437c87991c410806044808b011a200c03382010d6a1adc2a5862f12a9080640187cf1562022c044808d154a3c2c35d86c30d822aa44a387f3015e2714669884d2202191454c865304022a7484c8a8101ba190c5508bd915220c3c8f5c3f1067d426630381230ab108063e78ab10fe62714643919f19a6317c8f580dd0f9e2ac43f989c518be334c643919f23d6037c2d689cb192e28f404e89fb0402124c2468bb921322a12100c0df19a21a7451e809d13f61b3410086d0a3d716b451e809d13f600bc2e686550ca647aa322c08d0116022442691011e161b0c97a87cf15622a9435d8aa90fe62714643919f138632e44e58be519a61b044a380af10061a742ec80cf01860304017863315424bec54e85b7123e0c3c548864525f14bee36086bb249d4be63f6869d0b6e247c1868a8d25f21bf42f382470cde0e4c2208ab8a5f328f404e89fb09964bde5df86511abd398e34e8a3d013a27ec37c86fb097217f454e85b70cda132c5018e62a5eb2a943e78ab10fe62714668869d09124ba2426caa50f9e2ac478587f31386315c4e28cd10d821b0c4a3869d015a02ac03392f725ea1764244911d0d9a145c2ff8763153a1f8c3cc87b110994bd636086c3128e4bdc40188070fda022c044806500c6023454c824106c210645ec92f4a5ef200c0458089011a030c079863315324bd63218aa0a5e7092c41d440199a61004978c1a106893c2e55287cf15621a7455680bd0eca362a401c7cf1006455a72fc6b30d6a397a710c0ad0156019c88e86d90dba1f8a401c803100e019c03292f11e162a5497987970d821b0c4a387cf15622a943b186590d3a1fcc4e289c319a2321c65c86cd0912364c54e909b1c414bce05680a70d6e1cac36e851f0a4a17bc7be52f180ca019c35d86b30f2d47ee6c98a9c9e17200c3b187cf1562022c03288230fe6271464391fb10160f8c1f58f0b152147ee3e784f11006201c03280670f2e447432586c30d822a644a38d9310bb174442dc5d901da1862401c80310ba19646c9864b153217442ec87cf15622a743f989c31972271466980cf09e2022c044808d0c3203e4076910117ea2aa46a787e923f5200e42e88030f9e2ac40458089011a2a543958725154a2aa45428d930c962a7454c85d10bb218347b98a810fe61b0c36089c5128e33440799101045e216c62452ef9296168a6c9c08b011202346c94e818f9e22ec5584e218abe13c404e808b011227ec046864b0ca22a6424b85d901e624ac880919f00c1364e33e895490bb11fc24487cf15621a74033885d154a4b9c25888030a2e2a142ea87f3138a334436686d10eca08bc5568a890d8603cc4a3485d8db2200e05680ab103e1f8a3e7c7cf10062a9442e8a9522ba181454c8d931b4238826c9c803154a1ad442e8a950d6e02348ae8a9900ce152c045808925b133de31d8aa092ab18fc550485d905e2ad43e7885d153a18046d5485d9006) (ReplayFast.packedGroup 6 0x28f404e886d10e6221c4a6922321cd4c0e15a82bb08cd4c061598304a5ff20ec335886ca5fb0e541ad50dd8cd2437297dc66b25f310bc40c52f5819e22340a752ed8d3e1bea967c65f1029466e190919a9c671d943508db10d9e0f8c10f835a9b6b082c12047cf8f9e20447da832906420354548499188561a7c1288e830df51f3e4c887cf13d233043fa8dc48f9f2a340458089009e023496d8aa11b6a1a8469f8aad0cb21f3a6dac991105e2ac45468a851322022c044808d1c664404117921b1b6a3bba719c0890116023470ed2db25ea2a824c8ca8d150a10ac40880ad0156022c044808d156a4bb470e8765155a26443f188310ffa1c8c3ff872f15522a5434f82511c661e943d392cf13d24b6c65b8d3f15422a7432c862f25b217d2967c42b147a02a4053809d13f623c46f5922506ea1bf418b8319020a12fc0b1883b1502042c4364e338e4638cc5544e1da5da2ad45428a8d0856022c408808908a6387454492f9155a1a8497d881713ce321c435880b0e860f8c1f5827b259e2a4297dc811015a02ac3cc879b0fc62aa43918830a5f30224045808d151a2ad431f8aa1150a387454492ed0856013c4c888030eb14bb655a86c700ca019c3cb8a8d150a1d8c70e92ed15113876117830d07f238745d152ed8112022c046863f25da2a8297acd3f0cb224e24c8c7990f5e205c55489e90d3e09444c852ed8fa24ba40278063003a151c31787610c6e3a447bb52e9809e39c2972c08900c64b9400d829f03154b960458065128e062415052db8cbe34fa96cc48109d148e64b092389bc319945e98de11f314ace067833f01f22a228eece19150142e61fc9099861a0cfa7dac04f0fdd3ba62628ee89f27006c0c54ea790323a060e185e89cfb070c5e14e63a4fa34fa6e9c41d1ba5328e2208ca29cbf1314710d1ef1265385e10983e09ba7117c2208e169aaf043433c85e89953161485c4c399972315c6544bf5885a1e9c40b4939809e18cc3f783231cf5200e2a38e708f9f18cc31785470fde178e0658e7b065e251a1d0c3fb08bd0d1e1918360840310ac5e940bd8a8e18ba027c3471532200c55280bd152a124c1d087cf1562013c55486bb155a080455a869d147a02744fd87fb138a270c6688c571b3a1b343b4882b15721934277c819102a357c216842f24c902f605e804f1552019c401834725ce02b405385250e0614721d0c5e3017b019c046804f15521aec35e854b04022ad405e8d571b7502f61d08a811006013c55486bb09de2a9405e834715321f3c558869d0fee27146688939211a303454a49398f9e2ac4401804f15521fdc4e18cb900ce0d1c9738a99015a029c54e86130b5a1c9449c85e689df013c5548bf5068e2a643e78ab1020a048c6e943a1809e2aa40338803068e4b9c3e780ad014e04f430b861b09ba1c9428f404f84022ad46dd8803154a1f3c558834715320e843f989cf109e273466489c519a213bc34e8a3d013a27ec3268c39152a181c54081ef0c9238843668c0b091a172c05e8d79029e1b0c3608861128e215c05783ad009d38863e78ab1074213bc1008ab5068e2a643f989c318ae27344bc864d18722a543038a8103de273c4278a3d013a27ec3b1880f07c61184233842d085e0ad47da4c3990062a943e78ab1068e2a641d087f3138a3344100869d013a27ec6068d590c9202f415c8e7c8743397c2778803154a1f3c55886f1068e2a641008ab50d3a022c044808d0fe627144e18cd117660e8454a8a2f181a356424985f90ec604144078c3902522a347108201156a10245488ddb862a363a61cc3e30f9e2ac41a38a990fe6273c42789c518be13bc1008ab5011602240468a8118722a242048a911b822ae431d867d1541348e1af80c11d9130e68b780dd1a450e863e78ab1068e200c3f989cf109e272c5f289c519a6317c72f84ef00ce4b9c1008ab50fda1a7405680a70a3a12e42f986fd048e3a044078c3907420e3c6ed43a195020f8c1008ab50f9e1fb40f78461083a398c1c98a9108120e8261cc3e3068e2a644018aa5147a02a4053809d0116022403189fb011a058c0ae80cf18720d5488081010c9a0cfc05787e917721732740c803068e019c97380ad014e1f642924e5f89de17d42fb84831cbd376e6ed8a8c9cbf397c1a38a99011602240468067128e1b0c2a592d89cbf0d1c54c808b01120234063863319ed28be24184e88bc7080455a92e51b7513be4018aa50f9e2ac41a38a990d3a28f404e89fb153a16b43f989c51396270c6688c5f02322f9465c8c2b09de2a546068d59092613146a782b90b9a1be437e85eb24b6068417291dc89df023437884ef10061f3c558834715322a743f989c3197216b403392e7015a029c28e85e3020a28bc2f44dbd818e18ca517c2011b7a2ad2277c48309dd28ae1c7838d042e48aa2f1c803154a1f3c5588a9d0fe6273c4278201156a1a7404e89fb0bc628bc3b1880f07c628ac54484091522398c922845f056a397c6288563017a39f6030873313521dd272fca2f04022ad43b1880f07c61f3c558834715322a743f989cf109e10245488e6308be0ad44e292450d3a16b472f831d123d398e3f6841d083e0e4c5464e5f868e2a644018aa5091a12541008ab50ec6203c2048a910f9e2ac454e87f3138a16b434e8a3d013a27ec43092b3107528ae1008ab51006)) (q (ReplayFast.packedGroup 6 0x3ed4621832b0642129438e90109cf7321c91a4d059a0a2ae43db808b009e018c55287ef042a387638e8712842b08541314803952239ec1f8863710062a22682c85f140720448ab485f950a018c552804f011638743008a9d1d122aa438f885f09721c5c68284a51406098c70ac2150fdd280e0318aa50e3e013c38887990e2e091c7298a9524ae2a0402485c31b92251c057882d157211744f489e713de223c45c8c87109e07bc5d1814f04ea35e45014d05950a38747448e151551217e5428e1d1d122aa40318aa50c022a747298a9524ae2a040248d05105a2ab455c885f09fe122470ac04f00c62a9438f86e724ae2a043e881ef009e018c552871f0dd6087c7298a9500921c4c12382750bb222f40678cc9029d217e3328a3d013a27ec49a8933190e315c65c845d19de3e642f682e7083a070c546810510be3852744c6011d122a7274ad253132d3a260318aa51ca62a5492b8a811d2a07bc2628049147a02744fd8665261938760318aa51d12495c4168ab9150a018c5528e53152a2a04024808b011202340f792b315120e5c54692f71116315c70e52f7829e0534067810f1d6a2a72959ca8103de018c5528e53152a2a140248ba313b6223c8b3814ea4af018c552808b0112023470c860f22021ca45d183f913b623944028399151a175418692b29f0b12047c24063a646018a8d6c105252d451e5468e2d809e39d26d0c20d04811f3e204880e80c71f3c55c882b00c5367e92b840280c738b455a80631502013c6cf8765155a36847ab87d30fb21b1c8d6864b228e2a647f492eb8c1a17528d6c063150203e46d551478c962a6474bc0f90bb138b655a808b011202348808d9f07f238b455887fb138a334c3b7877100c602744fd8401067a0d1442183130c96392e44080e29bef0a7c3ad4da19b3e1f3c55c80ad01561d8c3b291470fc5367e55887f3138a321c4058ab10fe62714643923515220fe454483231f69178e07c8360849b0fe48d891f880cf371c94b406380c62f544e587cf15721fcc4168ab080c70934554869f0f9e2ae4027808b00ca37dc55a8067105a2ac43f98d8b138a273c3b1876519a6213c55687b10eb61d640318a890bc63d6c15045e38f9e2ae46fb8ab500ce0934554869f105a2ac43f989c519a6273c4278d8b0eca2ab43d88763009e1d640318e271511018e55a808b01120194031808d0666106c1fc8eef151a304c19e931b0c7e2a441858827154218b41ed40678f9e2ae41268da11bee2ad40f7804f013a022c04489fb011a019c3f78e4b220208bc118822907f246b432786511072234c7b9891511ca367c23485e30c66364c32c8961153a22ec558911b1d2e2a528d6c08b011202344aa4e4b83de0c8c1908a91151a0fac20f92eb1015019e3e78ab91c961ec4027808b00ca023403387630eb61d648d68a891006152400f8f5506460a82401c04f100546b63e78ab91bee2ad44168ab10fe6273c427876f0ee207bc04e89fb045e0fe43288e709ee7118423382d9060939c6230846710720b6446983049c9737dc55a8aad0eca1b1c6d0824d15521a7c36684891ee537de3e78dba9b431f3c55c882b1b562ad26cfca3d013a27ec1fc918925ed2eee26a8e70849b4c7454a87250499238e1908bcc849b238c126931d152a1f3c55c813d0d8e1edc6fb48e3a63a2a5412687cf15722eec3e088e29777093498e8a950e4e2eec54486c7009e02b405380670e22135c25a85251b421c9c3e78ab9009e1c4426b8d9f0e261b1c032806304be0e5c1208a4906b646b441484189b431c9c027871109ae367c389813d0116098c00d820b10023b225ddc7cf15722eec558824d1b422a625ddc7cf15722eec3e0824d263a2a5409e86c70fe21c946fbc04f015a029c033871119d6135c30b84b50a492eee126931d152a2ab44718ab117762a12471c6c7015a029c0338df70e4e2a74471930f0a492eee98e93151529093698e8a9501160224046932315622eec556824d262e097c5428e4b22024c56627822f0d421f3c55c80ad01561b3c3b187b70e4a1f8a725c6c7009e392c24e8f72849b4c8c558931d152a09340278a8d262a4c9e3fb89c317663b041b95325861a0dca5ddc7cf15721f0498e8a95027a022c0319325003a007c24e84d71eaa17645dd80fd0642098a992d32315624c7454a824d179a0c2c6218a8d262a2ebc1b953238f9e3a527b9c5d11ee6176298eca850f9e2ae44168ab10ff6273466489cb192e07bc4158ab5049a01244fa814d029e09d4058822f0c96280a98cc3231799280e04e89fb0c9e1944421888101c909365018a8d26322a54123804f263a1c6c38984b90e462a145588249049a01243fc89cb139a0464664850109fe167c2458d63147a02744fd810b020e2e6a990d2e50c654c7e35281fb0d9d4c763e787b71571280e3e78ab90f6e280c5588247009e1c8c3894a03a6322a5454280490f9e2ae412381ef0ff627144e689cf19a63324427814d020a4c741c9841d0882118454883eb14054c760458089011a0c841949101146e2a42457c8af04ad4c6e20e844122922a4298cc7cf1572013c12389f8a62f013c3e78ab913f31edc4fc5315820a043c6188a9ca6271e9c40b82e325d94c4600e80fca61f148c23d84b4a61b47bc985c88b1266053c8ba84fea613183c861530790d24c162178ceea447) (q (ReplayFast.packedGroup 6 0x394e20b862e9c4706bc20d4e1b87c2084c1324e198b5a37743f584cd099623dc71e4dd3809e005c00c80151371373e29085230ad612d26e2c2f9011536ee09885f68117013c0454db3809e1a1c7d38017002a4abc0218041072536ae0b383e0800b0ccc00242958e3e0a526c9c7331ee136463b48db294f30cb453c4ce1809e069c03a4c698fce4a72621c81101a9172601485c8977300a45dc4c3b807a47125ddc33301a900164088004957300ec80d4295852a428255aca2920552ac63c5917a955b11cc7e24aa98b323e1a552c6a718d12a7601e918e95331afc7c64a958d864b1a236c46d23452a4619491a4951b1adc7f34a8985e2427a542c58f25b12a0636e8f08947b08648ef49fd841a3c0a4aec0c7232524e635d919086a3013c00b8015003225c2056cc3b0139029e06389fc813b013c00a8019002e29a2046c04f19c1022e00b906280c72d445c590ab16bd013e04e8a9500c62a94395804e80cb007c11f404f80ca2ad40278dc481132fc4695404f86a202b4046808b0112029c880804f0fee27146698d611d1d11de33381c320e10d460278063154a087c23b40ad80ca2ad4046808b0112029c8808063154a013c546830d015a2ac43fb89c519a64bdc1a88477a4ae1ba21a8c08d01160224053910100c62a9410f86e5264502b60328d9081570e6404240a999a63a7a053c063154a027454a872b01562a7404e8a95009e02b405380a91776147a055c063154a027454a804f08ee02ac54c84ab1f6a1bac1a885d8815711dc0558ab1013a2a5405680a70b5a1fdc4e18cb90152147c25c89390bcd02a60318aa5013a02a454a447780c62a9404e872b152901960328763013a2a540318aa5009e1b9c32584ab153102ae0318aa5013a2a54729895c8153127c974409d80c62a94027925708ee2ad404e8ab10e521ba4416821f157202ac54680a915120e5c1908a85147a07bc0248a81122a443c7474a81911e22e40a6806b04e928f604e8ab101522a2423b8ab5150238646d540a9815211dc55a83f9013a2ac492b804f00c62a9439486e9043e27a44728ec1067902ae04e8ab124ae013c0318aa50e521ba410f8477156a022c044808d015227a447280ab2202251e1fc8e1081570274558882d157202a44f7884f085611dc55a80651012192c2308a9903de4772054c09d1562495c4168ab9015602b40318aa50e521f8c3cc804f1c8a205c548842b23f5027623b8ab5013a2a743f98a3d13862ecc92b8063154a013c05680ab0fde0c2c4a387e30e3a2a1455480a9151a09441b7841d1b26209a054c063154a11dc55a804f01521fbc62184a51b55251e04e8a9d147a013c27880a90fe627143f7830b24ae018c552808b011202343db8e230f623444755891f0fa6207c37485fd0c5e083c0648aa1128e16bc2528a98947b11dc70d409d88ee1fc4418925700c62a9405680ab0fe6272c4e18be51972373c3f1871d1552131404e8a3d0df9027623b8ab50fe6272c5f289c31972273c4278063154a02ac92b80ad1b9e1f8c542871d155204640548489098a13ec04e84ff0092167c032855d05ca09441368a8d1ba6491c76d922303ce070c2324a3d80c62a940559257015a1f8c38e8aa90152013c0458089011a1f943538d4f155a196432d8b950eb64c84550409d8b3e11dc55a80650aba13140318a3d013a3ba487b86f90dfe071434b86a7049e4c0c3b98923173111de6dd882f1562495c054804f0116022404687f31386315c23b880f08122a447bd8e450cb2197c3cc8aa10c5e18cc755847d25ca1d6a23bc063154a20bc55887f313862ecc4088807009e022c044808d22024c7438e8a8508ee2aa45488e8d151a4c9e2158251246d4c760318aa5105e2ac43f989c519a6495c02786e9043e358498e8a90a647365c19e531d809e3a344078a8d07c63bba98dc32f0fdd3f7e3288fdea62f03441a053158ed62f0a054c0a925ef018c552804f24ae1b9a96bc6091c5b0e6c4024de3809209e2054c063154a02a43948ab093f74bdc2ec49398116022404686590cb624e455040a980c62a9438e80a8935b0ca4220838a815302a454e8aa9098a018c552804f24ae2a146f18a8d25ae1bb410f87fb04a228f44fd89cb1386325c5f28bb319721bf437f87e50fce1a9c3558ca90d621eb48e989ac9bc7495c0318aa5009e38b46f152d78cca1fec4e589c317ca4b5a986c6650bda451e6148cee8153495c0318aa50e522ac438e8aa9150a013c045930d15121bb411d8265228e4c3c5468251009e02a408293268153018c552804f24ae1bb405480a70fde0d441a4815aa61f0c840948395071d451e0318aa5009e495c376821f15622a040248c7504a2451a986d2570666018c552804f1bc71bb46f18fb481fb006c07e525780c62a943b1878924ad4bde1a887eea5670c847648d2300364b2a92bc065156947ee7468a8ca2af00740c54e8987e229c2032c0651b5534163348d1e90bf0fc44054803885648da032c85f156234145548a851d122a343fa89c31766272c5f289c5190e0944027808b0112023440587ef0c7e0c2c550836f083a019455686a701a6295437d86fd157229743cc91fb104d019602787ef1006018c552804f00ca0cc41978323128e08fc25287790dd93a2602787ef01160224046832906422a4491791009a0b018c552804f1a0a) (ReplayFast.packedGroup 6 0xdbaa0dc0750a7e3e22a0cc3230eb61df479c91dda5864772a0bc1d703a20f82a0ac2f708a504ee0e880c70275504e77892eca8231cac67d540f8d6617e42fb940d8b2a28baa05c24f28131e7c37d53cb802e4f2a8f0c32323c1501e2048b30a80b476c7558636a8074e741b05161a2c21762a00c31d119d4ffe3e08826a7fb1fbc192832700894fee3f6835ea7f3180c69b490d921a10ea7ecc0f923cd05ae0b58fd8a7ef1d8c3ad8f96a7e71a1c9f952b58e4a4ad29fac6bf0d7a26ea9f9c68501154dee359937aa7e304841d253ef865a0cac88b53d983aa0ca41f08f3b05860a8a7a0cf410d0e1a14411881f274636cc3f6809ca7471a1c34292e504c24e8c3f6832b27b61c6a9d1c26107264f642f98a98a5cb0cb400a826125c93d067a0801b278a4e8c223844927754e8e9e2832d104e1c3c9724f419e82209c9d18edd27b617f27d3c04307253d06223844910423d049dd93ef01261af47d383890e354fbe8c18702a7db0fc442f912ba2560ef29f5c32b011d4fa61f082f1072547162ff91c4a7cf235c7b953e583de0fe47b953e38bb2054c2e84fa78032137c7d3535f8f964d7a9f0c82b16bd4f7e224812507214f762a38758a7b7138c02253a382624e8a9ecce3107264b949d193a9a7524f4c0204e31889238c29ebc3f908c14f362728ed5087a10fc38153c9a7924f329eac6bf0e361ee43dd8016a7a7138c38d53d198624f3e09793a89ea33a1c2ff858d1ea141365778b770cb22adc51c8ad50fe22d0c02487fb139627344e78879199225e4427868f0c3607bc881861d0b86053c89b81a120994f360ed859905f64f2e00a801913694f262cc81db05f6005a9e3cd7f060609e206dc1e901b54f1609785fca7871ee43dd8f08a78322a443053bf8d0e04c438785fca77b151c9965193a3260f629ddc4e309ca00540224f4184be1afc00b87cb1e814ee600c8015002e0082381d35d013a1c0c2fe53b784c2422c2fe53b5816204729d9c82b16f94ec63df87bd23054ebe0288522a75b1f1c41353ab96722d046d88b3ca7531afc35e8040829701243fd8ccb02954e9e0248c74a74b08ec1af53a38f961f347844fa79f4e17f29d0c0530c2605829cfc441104d4e76193832513694e6e2d68ddca7331d743ac821b054149963d19264891f156c2474ffd8f363ff29cbc5ad24b14e5603a93938fc21f6416853919d6a4adc0d7856f00e922b6319862f030214fc03a425987f2283c22f833d056209a412c88ad046949c621586f50d5249c2890c3f9122a276c4f4927b08c22e8c15a92a7033a44829c7c8f111b61aa471e538d88be4e2e66e833ca7130e640284f3788163cda938c3f9061a205c4f489e713de23944788c87109e0dbc1b88ba305620cfc6d281a10ac649c29c3c79b1092034a7f8c7131fe21c5a9c2cd2710724a9a9c1c41f07750a6e14d8016a7030f948288ae0a6ff1fd44e28cd31ac14df638d87130e42139a9bdc72101594de64079377881a4dd62058074a6e70d6c7038360a6e3498c1b048f9902e32cc47c4d278576349a9b7c9e711f63b7a9b6c29307b1316662c8e44a6d70f4c98e5369a6d21b043618964a6d31d643af82f50f6630fa364c0ed25d5013e02786c8a57f013c95f52c5809e4b1295cc04f25714b0602792c0801f013c0075183809e460a647c04f191d422e027908aa11f013c8474f91809e3e427c5c04f1f153e860278fa09f13013c7c44017809e005a00ac04f0029006602780189f4f013c7d34d07809e341a76ac04f1da93b8e0278ee29e73013c79c49c1809e2702667c04f199d300e0278c0280a3013c0284bf7809e2fda03ac04f00e92eae0278baaa6cf16b492553658b6216cc5ce4bb784a22eda9b1c23118160aec19e53618e4a1ee49afc4db0e314d76027808b002a006400b80450e314d6e3db89f90e22136c04653598ef61d720b4c86102d221b2426c6a110994d5e35f86bd136d4d5635b86b9136d260e027801913053ace02786810d063aca752c8371d4a20e29a9c56f0bb14d462f98f7ea69f303c5d98dad0fce0dca9a6cc6525314b0e02792c291ab443c46a9234a6971af435f8964a6931fb45f786b712c94d1e0278bab0eb54d162fa85fd0c0e04ca9a1c04f00ea14ec3175341809e103420583c700ea14fc31a4c3f809e006461f533f8b2618ba99ec5f7267703040994f3b83b63cea99cc4c30b3e140299bc2510d3e08bc368898113162ecc45f88eb06de09cc22a833ca66b1fb438b8f4d05f2098a999cc6910c14cc640d932f9bda4bb2996c75f0eb20bd4150532b809e005c00a801912a14c863ac93210eb94ca620f8e3ca6431b0c98ec2f305414bde2c784810a914ba600f854305454b960978392a5b30cc4197897ea58f025404c84e7253b007409a52578f9a209a7c3c1d11f0d491e34f8d58a447076c8ef51fb892613ea8efc1d30c6547760c083dea38b13642fa51a58f362c02699c5ad1a6522b645688a6825b04b4047437788620c541bb411f823e023a8d1c0d515e5464e13d8742a32339144c39234a31f124c685517b84c21c4a850c91f13ce207284fc2cb07b1418e6af88c1051140ae91a89871ef5406e3cd89909fcf3dec5794f6f8d423dba7e2c4c51a153ed6579831515e13e36593822f15b53e1e063818a9ee3107c8814f09809e00548c14f038c962d2a747c69f0d99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c7595455888251543f7847f239a3d62a2ac659083a1224a2a548b9d5611f4049504d9886488c20e948b101e50141f194a50baa145c3fe8feb0c5e1964411845101321a44301904d103227a44f78cc1109e1fec6df8ad0a98f0ef48988dc0a09b2cc45c2904d17115316190835e9f1b3e3457954c3a97218d28d2d1a515fd52e6a5285d4a8b319ec00c80151f015156a2c881913d22614660945489bf04bc26f8044a917310c911948b08a252e404c869110623ad4a529404a9832c9c5bb8acb292f525c7bd54b981323aaca5c8634a97f11ec27354b998860254a5285d5291652e2a5ecb8329771e6c5be54b98ffa20c2a45c823188650140e994a50c5e159c23e947109613d9e3f08243082a0b42621cc43082e522c7b354b796ee2e14350944aa96b3e047ac54af80824b2a7b3c519188652bc7b384170e5e12cc23f863729530f443f74f679ece105c20e8489295218baa59c7f329632fb46c94f67882e51ec2448ba7003200546e984b3135e25a43b28f6717aa272c3f9872f130552be62184170a3218dc0c483d128ff024423f87ee9887105ca3d8c4308a2105ca3d8ba714da51faa56c1d308a129b600c801514da12d2a55c0d5164152a632c9459103227a466094a78fe6528aa50c64b170d340e8ec880e9887025420b8637294218bc4118d030a2e026462186910bf23e1c0d4880ea943105c31b94a10c5d52960618c6aa94750c45c354a1812a340c39788231061527e2fc8690a9232d4ca40c64b1715515e5978f4b960a28dc5764d03896612dc00e8a6c883301c403984189887142423d84b28a331464911801718863d2ca2b8d029e971ae437194909a07310c28c9223002e110ca0283c7101e3aac3178659065e10f420e84891a0650ac7a59480a93b202ca49c3f915f95206a1f91b5103251f44f4898528b946d65bb8b07163a2bbc5bf8f79236951b611b82d09e971ffc7a54d03988650141e3880f0a323aac31786592446005c221841d091251b4681948119562e2aa40c7f52902270c6538f74a8db310c67cc32f2855310e28c8cf92446005c17982fb28da1ae437184ab0eb6524c755862f0ffa023400b82f30d72087417d801f29362a6419583250616107441186591885526e2f784e6a8db515c67c809528da145ca49c01b292552665b88acb06b2525e7ff910ea92b277491a54938baa31aca02546d812a007c00d84b100e2062ca0254578d86521267cc519003e33e4a2b86b90dc6524400b818703b618d4755853f28d9524619782f7291f0a6410e548d8886111400b545799f2146400f8489082e12cc31787250e5e076c00b844328ae522e40783c70c6d515e20e8a951a0619646559456a8fb2b945b78b7116260d646f68e8499f351f43958cf8a9130354a43c7f51659521617d82f30eb5310ea41881913d233043fa8c431659520e5778b7f17122edc58e4cf9803e12d420b947b00e233e2681cd03171152064c08bd518ae272c40c87f5171151fe4118634a8fb007c25780710ace33e4a3dc1db03a618d267cc01b19f151e62248447002d51de04b809908a131ae0d3818a8a33025c28c809918d61142a3ac0d5165d51ce62b8358a8cf2d845bf884b168531ae63585190132025c00d86810c5e476c29b818b034e519ca38c5170ba951be1878d00a8cf007c25886b928ce1fba70ace150e35519e195844a98d7007c63594670a6e51b639584ae8047008c3f9546b8d4e1beaa34cb4d0d4e2d2aa33c5190132025c5d38450a8cb2c8c2d68b20a8c71fcc5c04c6b8a32026404b801f003612d420b8071031631ac22854418c962d22635c6810c6914661978bef065e007c24485190e5e12c42b38ba7288231aaa30cb4315de2e145c58b7716c22dfc58e8ad5098a364c128810f269e2602635c62f0cf6196454a91db078e203c197931b042e31aaa2fc9e9103144664c28deb28ba516a635c723286a1cbc04c8097083a114c3ff838f06b6041488c881913d226146f5945b28ba2d045af8b8318d62df2a2ed4352729516e5b88b5716de2ce4a23c4c515494e563688d93160208bc574511996862e2c5b08b7f098a3dd488c85ec8a33511c8ed83c7101e4e542c88a9509121464a2c8659083a20644f489851982203c2448a9528ab1fcc5c08b731ede2e1a9cad44723b60f1c407851903020f4c00f841d091218bc29b8545096201d43929395043e08dca1a94451a0650d4a2a4d0397022dcc5bd8b8706b2340c6c954599712515e5c587f317da3dd2a2ac7f5138a270c6688c570da2381c40b50dfa1be2e02703cb710f362dba28cd1db0302025c00f8681174e14dc2c784b10a2e14642fa844100ea07cc2ea8e0725be415411b92c4a88f007ca23872f0e5212caa23d42f082e511aa29c7cf1061512ea258b06a88b51145c554478c6e18bc1e38681288d51466288b74a89f31445bb544d96f62b9ca248b6ea8972e245778b77289308bc6285447901e20c2a22cb8915de2ddc7bc921b160d510e1289386a88308443f7543f96ea2df45768b1b160a4cde1869336a87b2e2c3328b5ea87719945ab54398cca2d62a1bc6ff167a13145ad54359d5e2dc43538b6ea8672e2c5c1938716f950c63258b4ea85f1ae498d542d8cca2d72a15c6bf0fdd50a63508c50a84f192c5a25425861a2edaa11c40d00e950862b584aea83f232c070541d973a) (ReplayFast.packedGroup 6 0x10412d8f08aa8f10c45864aa9aa8e2aa428b952f096a105c31b80711eee1c9470155519ffe3702a97d4050baa533e0ea94a4955354bcaa38659155211347f584b10c6e01c440781671eee3e1c1f180cb2aa2533c7b489e913ce330447d87fb165a3b7c58c54cf96622e2458e87f3062a107ca6755518e621fbc3828392aa9f297437e41cb84c20e4a0b2c165149a072c0b0554d965e2df45c18b1b2a971e6c5d2554996262c5c7cb8f64aa8f18bca9a8416aa8b2cb45b98b8115d62e1c58186a10eca352aaa1cb2716563e3435086d0aa831094593553f884a2ca2a9ecfeb0c5d54ee2128b2eaa731094595552f955220c2926c22f16092aa69268517089a2aa2a5cc6810d0653a2554d52f1ab61a0c55494b9280954de5978b1b083e44b2a9ac62f25ce025c75555338d8a086c00b82170f7e1f8417e5081964e2dcc57e830f07d61fcc84083c0955312d420b8aa8aa63192c5a654878eca364c5ea89cb292a521a926c44d2a5e3fac2588aa980e218dc9268aa8aa5f1c943db8feb0962209c03880730c6e1f843418681031639e400d8015054a0bf438287eeaa5b08bca14552b965e2c148a48ad2aa5323c466087f5165a3ebc58c551ba332546c2fc550f8646543aa93c7290e5e12c2a92c2f305da0b42a6dc47f08fa1d7ca428b9507a618e40ed94daaa47110c3408018aa430a5c3af551f8886111400c86810f7a166aa8ec66516b5546e33d8f08aa331fbca8bc331065e3e0283ed07d16ad54565bc8ae9284a2c5aa89c3590ed61e8c55a5483963a2c1c1869482aa230d64a1c550f865e090aa2cc01728b154365af8b0516363a64569550b8f621d6aa84c67d0be94a161919284aa0f0f4c31c550588ba2c8aa81cb510b5a2d7aa80c325064e3e02a77c09129dd53f65a694fd16a553fe1b0835b072a03faa7ec359169553ee591810f158153e61ca94c4a9b7166400c54899f1a31424e3c0d529b652244e38b22a25b2cbc58d8b7d170e44b457654f581aa2cac5938b2f165a3e346c6c7651b1953a66e98eb32953006400b8015135e25a43b28c4f989e3d929e4c69d0e3650d2554ce0303152096195832d012520763b2949517aa364a28cc31526cd113620e8519089a2aa440e86d9290a4f242529223104a52a4a73809329d12096a5488250eb653c61e787eea95318cc1e88d2aa793113440e86d9290a2aa428c841d279252a40ed94e729e21cb424f8f12a9e352a40ed8aa9089a207436c94852792146420e94d729ee166400c94e98e5253d2a54c81d0c5e1caca6b53c9903a1b64554844d279220943ad83cf1a554f2655484450882113440e86d9290a1b8c28c841d091202f45ec862f137a024c0218041008a26ec29f8d17189a43b41a88021130625942d68bb700460c2c02580cf22024a169618360903b53e4a74922315524a14a7894e7089a146420e881d093a1cbc4da80930cb252a240ed22329ce196420e8feb29ee18dc3cc859927920f4c00c875f134a53d434e86bb06a220744f48deb1a5a47349dc54f990464a12a78d2850cb253a4554844d0a32107424482fb08860bcc21e94850c4253c4a7b869d0fda062429f8feb07be145c96185d501e201d4205872f287e53e45c48b0315d6398c58c54f98fea270c62b881928954a169118aa9089a146424480bd17b222b4319862f012225a40498297078e3fac94294fb0eb61a743978983189e53e2a7dc9b50122024c20e87990e5e316c4c152858a3211345548bd9017a024404992230c660f1c02288ad052e010c2448d1706a21a7ca7c8bd513964a12a7cc6d1043e4e4aa74caa9089a146420e841728f64b8431794f129ee20942cc80190cb212cc39794e8a9ef1d741e98636a9e30bec5ca809095532aa4911844d0db25214a788450a9eb005478954f1a446113455486d90a32208ca7854f3837a2f0aa78d4850c663fa40c5806f263a1d6c4108450a9df005400c94ed8c9626f27f4cf4500292aa67f4922315521142a54ccab13052aa628c844d1552488c41192e78c5e18cc7f594a528e13fa628c844d1552488c04c82fb18862e547f480910a2e14242ea94a5018218cc61088230d212aa620b947b188629b43178aa90b324b9c039932094db105c536863698870bec7d69320889b310c22686d929525012789c9b50cb23c4aa75cded06b153a64db8cab13693c4e7898818a9cf00542c892e0a9cb2f64a45862e84b3369412c4e0d864e3832a6acb3d15d22de45ad94d5159d538e1ac8b29061e0fc48b2885ea9c32e0c58d8b7d1d0a2bb2a6fc30f27d953762fe85f50c122572966cb29259a2b6aa6dcb31163a0c54a4154d78ace11f425744df8bee137c2fa50c1965a2e240028b02a09b2c3c8608ae0889b534462186d9209a113422880991d56535c4078637035240b40c554d9965a2c0c18783bca9af310c394904d10615356262913aa1ab2e245c08b3f16ba2dec1ac84c51bda2a92500d0d514014136411904ca9a751945918d951581534604b8eab28f5533e75c89c49bcb0c3c6f254cda8ea51fca6480052997192c59054c98c962bdaa3fc0d5166130d661a8a10a8ab0264225504d98861b6428c87ef0c6618bc065948a9887310c8268519280a0624a45862f078e203c1e8922309125154a64947f08a553263178443174e00646e989af12d21a843b286cd17aa272c3f786c50fe6)) (q (ReplayFast.packedGroup 6 0x578e1908397298a1fbc1088a48abc31ca425a50ed896a43b439784b2a1db12d439686d929ae1b8c87680712bb21fbaaefd42716bd57763258b7cabb70d841ad839b01fd576631b91391cf1574e5a595ab95be2c34ac9c2511d895426a848ef50b2e13a24ffc3eb07f22bca25ac4b50e3a27fcae984b52b56203c39583e32bb22cb45c08b7b17121e6cac984ad280a003c0b38b03061e5772aecc9ff2ba612d4ad5880f0e5657642569405001e06a47c395daabbb10948248e44abb751fc06a87f516562c7c59489cb0f361a9c5f28dfd154a34b432c84b90bfa2c8aaecc72b2b271b64a6b86372272564aaebd39d0fdd574eae9871d09694fbe9f787eeaba712d44ff95ab101e1cac1f186e30db2113424487d31eae1d6c2b3854529ae09ec161800f1f222a240d481af0c66175432c95d3165a2e245818425061e5756aba8f7aaba71fdc4e589c3139e04645f28cb9109e45e406a8b1f15b62ca459895d30c0617c41d28ac10722527c6df55d39662284432c8691164606cc6a790f7223613143f285bb0f4a574655c86fcaa9b53846f6954c98ab035462a559f898a567aae7cb2d17022bac5bd8b190f363a146f68ba4ab9b2cac574956f162d567eacf87f8ab972cac5c1910f159d57260e18b98ab8f0e2c0a88392ab8b109458f55c39386315c40a95bf0f3657067818b7cab7f54c45c155bd903256e6adc9538ab77022c7848390ab731e6ca9f55b78b2a13a22adc55b20b556d60678360ab672cac0698b28ab63031c0204c558fea31549665095a12a2cc2ad7cb2d084a4352a33cb89170a2dfc3f986a713962f94a3354cba9962cba31ac1d90c6956b6a168b888c6b074431a5097a12e2d4aad5c9ff106154167229504ab5306c403a55a781ee1752947c545251d55be18a956eab4b1094ad1c665164556869958f7b279556760d48e78ab2706a4ac955958c6618dc3408eaa93ff20ac4ff556187820eec0dfc1bf02e50b7e1e083bd05be0a2aaabc64b16420fc43288a1916422d2c5628adf10be132c8c48563219927fe4ff95298d06555a9c1c01502fe55e403a4c45986628224ffd59d096a1b643d8875b04f656545d4829b0956014c38e86e3089a12243f78d5b1dea0c2c32c89ff2ac202bc0628327019200542ea839f05a655e430c953702b63e440ef8191188a2cb45758b7b16322c0c128841f1ace54a448a4c458fea27144e589c3139a334c47d8119176632e44bc9179209a31149c18a1114a62c7c56d8af32236193c93592791d4a2e629c1c3eb270531165858ad9161228345278af12236193c1f590cc93ff1fbc18583651cea0cb462289ff12fe26e44a88021128200d44db896512e21fdc1f58edb138a270c672865119a632e4058864f22364332acec4b52b2a12aca0294a50baa170c36c844d2ae2196433e959d0c31567e4e58be51b59567609e80530e3a52943f78e79019606440d2959d0276056c185839f064a5582acec30b06ca39d41958c4513fe25fc4dc897112a200844a089b7135e3b6c1f8922f19ca1db43b580b11fad566e2628daca09b2c8c587841f209956665a58b451a9e2ccaacbc06f02fe024415054ef8d0253bc4dc5595896a1b6439594d7095e18dc03895939cf21fba9e0d3c10465564620f8b0cab1f0684011558d862a2c62ac5c315123d562604e8a9914d139062d683151c81534ea698b08ab0f0304020558587462922ac1c75905ea1d7aac0cb27174a2c4aabfcb291ec62c52abec33f15f955ee5af8b51160a326c56955798f920a443ad5577830a023a9f5c32d27d555c64139535a10218baa97d52f2a6942062c98eaa95530b0c1b04a6d884a3dec82183be896b2aa4aaf87250a12145c2268a6d1056122440787d3096a129c2ea800f2aca42040d784130a8a41cc16193470d3a1fb4ab88691012a076413283932896271e06a89c7293f10ac58444b5896a105c03880730c5e18dc89c93991eee031c04c949eaaeb410c1dd557387e20f02ab8c5f901823e02ab7c431176d0a6e361829b0eb53d9e0bd81851ece01d29f8c39307164fc40204a6d94da20c2ab6cbed189155aea448dd2aad317e43f7812f0d860102ab2c62f299e18daaafcfeb0e621ebc6f3555995120e4aaabc44d1ab5522600a8c3f2656260c88092e792d20fac82850818c664b9c67080c31ecf41cc0474a6daabe145c5368aa92aae1ec47b387ed06163d5c3ad84170432175406295609ecf11345548d5b0d061ec4aaf955714da145ca9b87ef0d3a1b0cab295692102129c2ea8075294a3d9c3ab8636a103122420b875d0c6e09ec0b394310fee271447d8eb721025564a445569aad2175469b80f312f625444db89bb03de0fac20f9210aad312d420b8073083218dc1209567a94a0d82ab2c071096a175407d80f11d6e55864b8896512a226dc4dd8fa7883e2eda536cfa714d9460e00a918307253e9e190832b065a25fc4dc896512d225441f59051136d29b62268aa91ab61a0c3d8955f0a2e1424a848ba90fde1b0cab08a6d094e175403a94a50c6e3e9c3ab8f669f4f34dc0798f531f4d29b620b8a6d0eba18dc17895639f0e0e4aab0c071096a175407b80fb01e20e94aa9555f9552555c398555d9a9e2ca2aadcb5f16fa353c5a0555987820f0c1f58fb5883e2c6a75bceb71f69555e39286bb1fd63d5aaaacb5b2a7233baaa9c38d0716) (ReplayFast.packedGroup 6 0x259439189710912105c4bf822f1892260462b809301220104021953d0cb244e4a93807300e211346fd87ed0726542221cc637079a1f4c3ae40898db2113425a8df901124b6421c948f082e28f296cca950c5a291251ec3e3147a1fb473f92e1136e25fc021804112ca25a41c9822f1e273bbc4dd4e7f8fda18b473f4a3d891251142b39377147a20c236ccdf9096a113477c86d89bf757a4a0d8dfb27953be61978ef88db310e40448df9096a105c22684890db21a743f683d907b63cec3ab818926d226dc4bf944912d11b66a478439011237e425a8417089a122436c8a3d9f1e52e236cc659091252a431683db066252e221cc6e30db202246fc948f096a105c2268a3d224e1cac21c832f053e3c3410e4439a51e55b42748659295218b4a6b83db06620ca496c89b7008200d4487894112e225944da89a5137226ec7898251087210dc6fe87a510d23d64611897b212608ac9d354a9a5c21d644db94a9136955b632c87b10d0619f47c78759053600844db897112ca269431684c50fe633c44e589c313762f9465c8dad0fca353a51ec6d9011237e425a844d147a51143168a450cb234ac19883c9136e26d4a54875aa88b18dc1e6875e947b1b6494784b50f621a0c7c7875b0536024451e8d2a948b0cbc5224f8f8d060cc40c4927f29cd022604484171bf212d445682970c66061c3178545291e11342448f8f07b23464a8794449f1f2f645f882cb29721b0c7d08f8f002d52e64db897f12d225c44b287f7045e55b2a26ccd11891022625a8df9115a0a5c36c875b0dc60224a22c7d505a102266fc808909694bce0f68f729bf35114b0c948f29724bcc20b880f0cb212241f194b7289a2c0c5c08aeb16e637e45bd54efa9de2b9aa26d4351bfa54a48d28c51289a08bca77c79b15d15116a5c92f3082e12d4b0c904b0c6e060432c948f29de0cbca1a844d09121cc4a22961707b20a4c03a84a72c165824ae190ed0fe650c2b0bd435288a196424483e32a52585c5c0960f170d5866a5c84b529de0cbc226960105260f642058830ac2f1fdc4e28cd1286a54a49ca90ed0da158562d68ff2a97312d4a7792f3082e1134b0a882b2b2a0604197848929721efc14c83d908360c1c17e82170fdd58562269570ac272e045c3960f16e553bea4784b529ca196482592e1136e25c44d794ef096a4bcca72904b25c20244244882b29714bce25a86d926364bcab08c1810835580631786330ace060403a555f88562c5a979c6e30db2523c25a841729ca196482592e10c6e44e44db897f12e226bc0c0872b12ca269497994efa02a26d2979c9b70d4e250448780350cb220ac33e804b137200843fb84c529de272c6ee8f9117ca19442dd85b9054e1bf432792f310c1523ea47871d2abd57fe0c383e0aabf1c94aaf55fd8816203aa96c3310fdd542632c94e722024f2c9578dd31cc630faa47c4b5082e1c743928feb25c233e4a47517f973216ec8bf54d5a8523d943b290eca9672e045b88b0115d22c5c1178eeea91f12249265453865e1afca47825d002d37e6117879b256237e2926c9b712fe25a44b2952d135d43b69268aec9837306c50c4e6988562c5272fc79b1cd1291614f83e0882f29143fe8a450e46105c2ea80f31a6e12d452295fd06461134a298feb2a7a18dca5990ed1cbe3d62876c67b09d258044ae85f89cbf291424484b5082e1f3cafe8d37089a1754a29953d0cb23faca598a9501e60c8c8768c9928c2389c10d83d907c651f480d8e5f2c1e2bb45be94431635397e5558a6f167a2de45168acf15d2397ca6a547d962610aca3e54b38cb244e42ea80f31a6e0c8ca8486810fde580434e94b3134a25c44bd80210d8a26ec2628f9912c62f946d69368a9672a54a99545381f657f419184a7258601d41ec87ef05260a5c3624a45896a1f3c20b8323089a291428b85cf28a63fac25892e100e61cc45e694b3012226e415183d907c63e72a54c7991bf9514e3719357895a4a12522c4b50f9e105c22684890baa03ec0798a452bfa52a47f591392abe389c35f93570122514aa59c323285552a61918489094e4b0c03a83d919620a4c14b828f030e26dca29c9b9012652a2522c4170baa03cc07d80cf1a6e12d43e7844d09122914a2984a70e61514e19192c300ea0f641498297136e52cc4b44a4586461b6437184ab095a3e4496182a707b20a4c14b89b7134a00d44878941137225ec4b88965135e1fec35380490296272c4e6811917ca33248499339281629140a74417abfe12cc39795ff09661c9425a841728a5583e6c988971b6158365c3901516f954a65b98e071bf9105eaff844d096a105c3e792e124022a545d395292a66389ab05d60918a2528ab04d44116e9480690089bcac0f554c1c9839521d952ce4d794b31371406e5ac8ae116b6406c587560596962b7c5a6901b1619580e2158b18ac0332641cb86352aa5523ea478016abff12d4afec3232bd557a63d8941a882f0c8c2b3841725861b8c1ec8cb1250a062467082970526522aaf0d0ab16b143b631a8134896b12d487695e10e5e57a27afc0991ebd57eeab285d4abf309841c555f7ab0e4b2aafac9e91ed157ce40a89e912ae1732aa6d54d171557c6ab294051d5657be04b94a4abdb2bfc56b959315e157ae36c87eeabd33facab287fd0ba9579e5b78ae7146e2bfaaf2c8970d99))) (q (q (ReplayFast.packedGroup 6 0x2adc1f091b704f64974b138b1d290609446d6842928d6160c25f8b9aa1ab590435c86b70fda20c439592ad26aa1f3c5c08aeb16f62c0cb228b1917b219649c3824727e2107421f843d21aa19ec00a52ad90621f3cb2086b90d6e1fb44188089255a19649a4880f0fbe103420580750ae218b4b24849b24ba10fcb19525d87c249749f8449b893658aab24c9af202a25c29a4c0970132539c04952ad8d721adc3f68bd9101e18ccaca9349135e25c4021897f078e59141c992acac8f2f64049564584a23a141868be724495906a179640aa3b315c653943906b25472b21c32f07c20bf40c38016ac8320c404486ed0f9e08fc165880e8c8b0cc43225515aa2a2c02b1cc23f05960b1c4e883d92b3e0ca40c39638ac7f1354243563d8c6618bc0c0853b00e958ee293862ea3270f8c8c951bba3760f828f9c5d923e61742b1cc26705fa0062acfc9d12b3e08fab1bc01513054aee19492baa4531ed49144f15a90a3c5284fd09f047d58d654285fc8ab3006478485589093212469755d18fe6272c4e18be518ae32e440a88191a3e1e6c5558a2d167a2d6c574911b098a3b6cae88d4eac6710f400a56318ba2176407c8618aba3070c3f285bb2ba158be3d38868ac5b4f14b10562b962e2c0421595148ab7157c2ad4e678f36399ab14c4bf1571589e1108311049621c2b12c5410125588e2a08018ac4356542fe56178fee270c6608c572c2d587e65883df05e60a8ab0ed3550fdd586e6328358ac331adc35c804327e1585e40b91a52c2e0d645538a6b145244845be5617955629bc51691211705582e7869336abcb2df45768b87163650945825513a4ea544aae1c2cb083556f64bf89bb12e226dca128964ab3f0b2c1ee55958d6e1ae4020556d96f62a945c055578032550e0c38638a5b32dec57592d916e5375e5bd8aeb16e6375c581552787f22c0a99bd33704c9546e3f989c5138623ec62b9509077a543e2129094aa132cac5988b291ada2c22945c053251552ee5708b5916b62c3c128946aa9732b7c1288b0ca88b4a1419182c1288952c634f8d2c9f6b3ed459754a98f622e52a47c4c528c31a9c37e5449808a01042fd539b963e2b7459d959316154cde1789448a5b34cdc58c4101ab3e0082044c0890202523a88ccb2f16822df45af8b1b16a21314332831527353dde7bb8b04a14f19ec33f80189eef2d045a88aed16ea429c5694dfb8c962c3225bc4b71eca2c0225bcf65209e2ba2080c101105e022423e847f082e37ec080872f0e461ca432c801f003a122488c84b700e201cc20c95d91eee0904aca94912bb64dd406a89e9130a550a88cc1010ffa0404044847d08fe105c6fd87292a5d37ee080882f02021ca46fd808908fa20b423f84170e461224a488e8d28fa5814713864b287d37ee08087fd011211f431b8181094201d423f81011d1a44e441684170e461cbc394847b091244646fd8b8b28c234dc8da5119aa361fbc183828f0796543c1684dfb8e461cbc39486591c4e51f4a1f911913d2205421c92d91bf5523e23e862e8203022423e81010c5d3dbe35095e51b61340eaa08f6f2a750de61d2838c8203022423e801d02020de431b91391a05521e6329374889b315c65c937516862d845bf90971a9d0de64188681011211f489c80190cfa007c23f84170202007431b8f7700de0a940d2819108f611a4226848906f2523c24e8725286a582cb048029290e2cbc53b8ab3170e2d445768b5f045a088c3248d5f177e0c749b35487a90e56faa47c7bf02ce1224398871b048e0984a478b2d170e2e045b98765292a2f547b2548f89121fcc4e289c319a223ec5d987ef06164a94aa4836f070e523c4eb8f651d8d523e40487651f3d0e1e20f8b2686f31efc23f801f0912127c252871d0c26014caf587e105fa091c13383871cea0de40b195bf29461fcc4e289cb18be321c669811917ca55ec8bc8f032992577c32586a70dfa296caab5375ab7a2052080c101011211fc23e8637291e203a9b6caf7045e2b7a6f4c80f09424dd224dc7f51386315c6fe88190f3639a2080c08908fa18dc0c0847f082e20c433e91390d0200649b6847b003a113424487bf23ae126c392871b048e0bc4130813b29621fbc309960900a60c2c191810102ba52a45c38b81167e2d3c5758b030d420fe46f454a9a95256faa58c47d0c6e060423f84a100ea523ca2154a98fe627144e18cd1176653545ab8b1315962bf40879324a887510c9c9449ba6da196423f8489286a52a4b05821f2972126ca588b8716be2d443f985ad138632e4aad54b1ac1250c43f994b10db152e603a828f060e523c16854a9a6da1274398548f87961fba9b6c4a326da01d2a24c2eb05a14db614786e3060e4db41685445a5860f62a21d50f07b14db61e595eaa6d334fc58952d9a34a1e6c1fc8b7c8db32cf45d886d89bf7583ca5d46d9969a2de45ad84b58b5a353a21ccd3f162d105e89c928f2b060062044c0890db202244178439096a105c0448dfb209618dc0c08f472a4d37ee21c8089096a11346fd94e52c020cbc9b64dfb905a412c32c8dfb065e0f64748c21b0fdd37ee391872925c21b144d789b512e22594746944313751b6631785672a4d10e636c8089096a1ca43978feb087137e61ea875e947b3a443af46d9889a12d477c8089101e20b40448729096a1cbc7f592e112d2) (ReplayFast.packedGroup 6 0x315474d51658c1a2e3a875c12100813ba619086ed06be1adc35c95f69ce739d4875962c98df552c3f9450f8d521be221ac5fd0757143c2fb436d898a0db4774419dac321b840ce86b50ef20eac21a86ed047a08ec99685472bad10d65c58b310ef21ad43708b07061e0fc43768b89160e087c63743ab833a1de435a96190dc20eac376823d04764cb42a384351c9226da21ac6e1075606743bc86b50dda08f4b0c823b086a2f8635a8e74886b4cb42a3843517c239ccab78e4912c939ce724897097c339244dd465381f6176221ace4912a10eaeb0c819d0ef21b841d58b8716062cb418783f10d6a109421a88e517c2304a21ac8fd13d20eec40b827b1ce50eaeb0c819d0ef21cac37083aa83d307140f443ab875610d43f986b50ca5444e1f8830f0775194e4e18c570ca510d635a8a11151e2cbc58f8b2915b62bcc59184350fea270c62b8a171972272c5f284c51a5a3ba46fe86ff0fce1aa40e28ab9016243061fc8ce49fdb1aac8e943aba8ea0eac24cc0d516510eae1d580d50d6a1b1c21a8af315b61fd44e18c57163e2a3c5298a111bfa205c32c84991582408ca6544998cd2071c3fa89cb0232325c4e28c87009238ec5cc89271746192c2b18693093138ee1278fec87571fd44e18c571c760eac5944e3b8d6a194e21a8e4487573adc3fa89c519a631144e18bb313962f9435a8a53151e2b6c5798b0904a22edc1b98437075610d63cc8a590eb50eae6fe86fb1eda1bfc54e86a9106e02c45f0834083d306ec0a6419da182586439583ab156e28e453d8b7f17122cc45c58b8515de2d0c21a81e928ce2d8412787f3138a272c4e189cd190e23ec5f28cb9199234bc3ce819d07d6202c2b1876d0e720eec1df87e9033253cc71d419d990e2d841278247166229ec51c8ab7083a0fac40585630eda194c08281c307222e641ca883915aa06840ce8c708ca713142f5918b1db616ec0e38ab883d30c845bf86a70e562d0c5778b3114f628e455b8ec71cea0e5435b86b90fea2b544da89cb139e0fac057812f17ca213c4eb940b0ac61db4329879d222611840f181e91785444e2118fa79732194441c46538d4e51ac37c8247098612fc1c98ab9083a194a21acb7f15de2e2458e83151f4d0eaeb0c964d2182586439586e122ca0eac59f8b2d16f62e043cd8aeb155e28c47638e75072a4d5456880af1c8a0fac21289e913de37ac427956d01a6118426184bf03c62ae21d5c7f30e56272c4e18be518ae0eac5738ae915ba1e6c55288151a5e12e432c94e315c10eae395954b139e213c4e18c57138a321c1d58b79086a3b1e1908e750d6e1ae436d95f727f510d61ca953f159a39141f5923508c207a46938cb32a250eaeaa589c318ae272c5f289c5075610d45ad86652ba110d65168a6f1556273c42789c318ae0c8473a86b70d7226bc09792cb072a3b1ca9c8acf13ae117c23081e90ac64e121d5cc870c3a1e6c55280d306b2205401e84b90b0210d432c94e30756202c2b1876d222634bc2ef84cb142a2a4c52a831d1571444e54d8a1d1fbd0eae2c0803d0d4e1e6c43583a9075629543a390610bbe11d42988a9b1242444aaa5c9c318ae272c5f28b1f16522cac3cd8aa51a5e205425c8b230cb2538eb168e74a2cb573c3f989c51396270c6608c8717ca315c96694e32a962de458a831508620fac8b2880aaa975734742879b154a034c1ac8a0d15162c2c69784c3097e10d45878ab9063a29542d980b5017652e40a58fd9157d1b863708088a9c72b9c574954b15b14306b0c872b28fe593486094e315e6469462c87f2a9c71fccb2580d51386315c4e58be5138a321c6608a11151e2c7c5948adb165656cc3cd94e3154a37f469784b90b0212fc32c81c716462ae418985fd14aa041409480b502962b02b25c7f5138a272c4e18cc1190e2f9462b92cd2c962c0457f8af11d0a2b5ab25d6512c962de2b28d64b2b9959365be8b87165e2e0c212961aac971094a714e9b9d6e2dec5c08aeb16322cb4742825108623a6a162c2c507b158663ec90d4ac07580c5c456079ab61cac33e86830d021964b0c86db0d721adc3f6869d2c9658c4b26960707c20a8c1788393020a528c3f989c31972577cb24964f9db641c45a55607831218b40219606ac9b01bc8db8405031253fab25c67d0cb258c4a5187f31396270caef8be519725924b2095c0ac93520c5a05641898a353c37e85ad2971586635c86b72c325094b1cc6812c8d5096222844108860054a1256198e56356c34086830d6e1fb4b0c8189236e0f6c20d80712c67152c97056198d721adc3f680912c320402a73c6a70dfa58acaef84c52907192c5994983a9ce2f62133ce2704cd040600c92af06a2260c61f8f09135e269402286a7189a0402133c0890dda099ca414f13861a2bd4acd8ad684cf274410f90d5058e0b2c11c86451522099cb1294252b3e356c0ea881f05fa58e41cf91011ba63acc1fc8f12a84b1074221844528495896b128ba6a84b4abc1a88983187e5094880562b968213145af5483a63608fa86ac0891062435435a86ed0f9e4d2635a87d3255b27443ad525d887e10f400b4f138126023c048897f2b763c4a86ac8310e56590434e87ed0d6e1ae486a87cf17122d0c3fd89cb17ca270c4da818917b2497420e81db290610f4a73525d960e2bbc5c28b7f281626d40578a7b1472)) (q (ReplayFast.packedGroup 6 0x60466787ce8afb1d945148aa719a2321c435884d1b2636c415b82230abe068c4328061119225142be8bfb0e8a1e8c1f582888afb15f492a43a98936036ca1a873109e21e6c8c983a91bfa2a0c523879b0fea504c4e289cb13862f9462b8aa506b235b42c0842d038e021c43688b3125e095c2ef8205123d0ea6a1a84f1075122866688c871c650ea63cd83330c3a1fd4a098dfd138a272c4e189cd139e094464b8be518ae33244278aa50752201c450805700aa028402c809f01462a2c84384670642391410f83e308062a3c8f0835b120e033c1ca814f254122861ac81c70b0221ac1258251049e00ec3cd8a9d10da230c4978e450bbe228448f43a98fea270c62b835913962f9455289c50f36504c1258251049e37f419986590c3a0ea46818ab28753071c2c0886b190e00ec54e886d118624bc2ef891f07522286450805f0512414a2efc5810bbe11d426743a9874e0ea46d8953a9143248446188a0a3271e6c24d80db286a18745518ae5232654a43fa89c51396270c4358be518ae2a94a0583590b02107454e954112424b4413d874720c211cc298519381b61e6ca1a87312c121fd46fe89cb17ca464ca1d51d38c962dd224dc0db286a126c40391d3155629bc5168b7116f22c04574921b045e1d8c3fa8089138a334c6e18a0b169942963ba89a3134e219406f8b8d1aab35541a04a0b845e1fd44e28cd10da2123490d856113962f9464b8a0b139e213c4e18c5719a642943d294e1085e519aa70c86913461dd402d93630626284aa33cd270eea268c4d3886910ca49d49a4c3f708c1429611787f5138a3344368848d13962f9464b8a0b0fea272c5f28f6d0df21bec4e18c57138a37f440b8581038e2a7455c90a92149474e06d849b286a474c5738aff16de486c11787630ed21fd404489c519a6370c5a58aff15ce2dbc11793489b87370c2ec53498fea270c62b89c519a633445148a6b154e519c3d09349103210bc7f080df07ee0d129a4c7a10f4619ac9a454678fea270c62b8dfd102e071c2168669269328a45358aa72105474e3cd80db0e6237f432c91d30c661f6404485d10bb2183482a51d38fee272c5f280d31386315c1ac82e30f3637f455285810076325c4e2886b19a63344a1a861d269233f48e98a8715ae2bdc54e8e851eda10946ce88c3124242a448f88a19142002429887410e8e1da416e51d385c6071c2c0803b1b22474c5418adf10d2021c2158d9d1abe22cc06f802f04ad474e6c882e30b024224212921b045e474a9a4c7f71386315c1ac841d13962f9455284b901a6091c3cd8dfd0cb250d4a3e93492a8217d4194838b0c0e0e929c2c92b092d464e6fe86f9097219648c951e999a2321c6c89395109a36c419a91e8a0671e9481953498f3628945518ae515fa2d245ab87f326ce16b46fe89cb13860c4c61c867917ca034c55284cb1571497e117884c8937036ca1a861d2c2e1fdc4e289cb19a221ac5f2849b15662df45ba8b832a762bb4b0694bd160a034c55290ed074e10b46c8921b0b02474e54e86d10ece230c490846b05ba14c45f9449b81b61fdc4e18c5713962f944e28cd3190e3344b0b94350e62126c8e98aab14de28b45b88b7916022ba49ca9313085e467c92f83f9045e12241a280cf0342174c41c85ff1732285c5ad51d38936036c3fb89cb17ca2714643873121aa1e6c5528dfd097219648c986591a0650ea8c9c5ff0be9340e435963b17f5126e06d87f71386315c4e28cd3190e33448e990d50f36391406d87f7138a321c6688cd323a6435430e849b2c2e464c668830b0652295468185c51641464e06d87f7138a33446438cd323a6272c5f290d501a6091c3cd8dfd0c3a126c4359617083a50d41c58393074a04a4a7a943b1b621d948c951d3a86a2dc45808ae9169a4e541fc822f224f172c1a250d595fe35bc5b748458fb2022224dc7f71386315c4e58be5138a21ac6438cd12c2e50d4a3e849b084a557c73494e1272a4c4c42688130eca034c5528db108d6157c15b81fb17f61d0c2c0884505113a6e082814c98df04bc26a804498ab2ca43cd8b2a833b03cc2ec40db98aa2e240ce86e10f124354a3f8c6f01b539f674d912681b72dfc5778b310e562d0c3fd89c31766564c58e89cf109e273466489cb17ca0464a3f87890dc22e14353940b101e003c2a98ec707c629ec51c8ab7072a0d5456a85d9009207bc6c08b532672036c230814d060639f274dc2cb0f021ad411d800f0a7e4cb2739ce45164131664cf89ea98ab0674370878921aa315462c8c6f8d6a1bb411e823b265a449c29f800e98b3316462a819d0f1243543958a3114e62abc5bd8b2d15d62cfc5c095af084a1e6c1ac89e913da27bc45c88f11bd625e442795932ada034c7b68b19097e091c1908e73261e587432c8ad1015e01246e081ef10764f1c1f4913710c131660ce878921aa31543958e9b18de1fcc4e18c5726ea19648e994392aaa1e6c62c51d3a9c6462e542862e9d373a6c8c58b15062a40d432c880f0c660f8c0b3951aa3171094b0d95cc9d374b346f6950898ab06743c490d50e561b8474d8c5501aa28445298a8f165a2ca45798adb163e2cac3fb879b0d4e27144e589c31bfa334c5f286590cca19ac3348aa51eda502c5918b99097212fc9e29621106e1bb4189821f119e02d41a04e9b8f121ad49a486ec98ab) (q (ReplayFast.packedGroup 6 0x2dcc3988d550f9e434c581942d045e20546428dc29aab0ea45bd922117021e6c4188aeb01b649a49c38815049627a44c288e5169e2dcc6ce8aeb155e29cc51887cf1606375c1178d91091a19346af85cb1aa949a632c80db07522d3c5bd922117021e6c4188b730d3e2bac5578a7314621cc44c88b190f9e2c0c11795ad086a04140948ad101ba48744468891111633446698be518ae375c6f9802f2ada502c1ac848d062649a2910c83101120ea457580db16e61cc4a3196192442203c49385d9160606bc7de807508162cb2910c3a901b61cc441896190112518c5758b7324422cb47de89271605488606d8731075220c40449463124e2c0c96c922106523c540ed843d2c6e15143d994f6a5b30ea441880db0e620224a3189271606488419495071e2948865758b73045e2d3c5bd8b192c064b64128830d246e23bc6699220ac331964ad680890756518cb0c8b2d124e0352b0cc8ad08160a5c32289b71df20cbc839950707be061c9405617830e18ca9eecfa1136e1b049ee5507887e10f4b1b85450f66541c3ae4c9583120cc45ec8c9507c219fc14e80149f431b0c1978fa09ba3018441c894d1ba158363d284cd0df137465cc85a31ba1575e7ff8f7aaba3426c24b55cf848e0e2aae6c43f087a58daad9ca95031226da4e3d111112e3afa1d5c6c10a8e58fa1d4c0db0e620ea41d5912710621dec044880f124e174486985d90c1a41540d783a5246218cc8ed8075003603043488f5f0816488c1328391138d51c632980fb28e156be6c080e2a3270c8c96184eea24f1df429f8c6b8b52129c2b84a0b8142028c23245df8c6602f40ce85d91ece31aa1d5c3a901b61cc41d58a0b15ce2dbc893877b0112518c3f989c318ae206420e85df01aa2ca478a83291cd1449e893877d0a7e16a40448570a24f2df45a587f3206a27144e18b2919a2321c6698c5710321074734832909de0f8c961880b15fe49bc11791270da1282e1d580db07521cc4418877b0112518c50587f31386315c8c9556f8ef6203a8c9d1931031508e06a8b26a32710749b494232a81282e3bd808928c613c45058adf0fe6270c4e68c5712f2464aaa5c015187d464e5418a47140a205468f87a70c921934493919301aa0a9c56d8075081a203a505c77b0112282aa94c5750df1282ea318a0b0fe640d44e18b2118ae206469f841d28462c32505c69f0fe627144e589c3139a33445f28c5712f233f44228fd31415518e3bd951a9417206420e869f0ef6201c39990351a7e282ca31951b8a7e544e2d48570a8c7249c5798af128470ca478ac4ef1e6e508a69dca77146a2c148768e0126c6312424690a4924725242d1490785d21d72277c3db07b20604a3143ab81b60ea439883ab106213bc57387f31386273c62b884f14d62a9c32c8733120e1074a9f95131cd1241e33588f9060234ea277c65909de28145238a8315be1fcc4e18c571e2a2b6c4918e450f4e1fcc4e7884f138a334434f89071afe542669386ce9e2b1dec456829708162ef432289650d860cbc9478f1507be061c61f4923883a10942158adb2a262b62277c7f509de2a5c3bd88070cb21ccc278951b0afa5424491551b883a10942158b21161a544e1948f371159542602e85530cd62a5c34f89cb17ca21144e28cd119fa270c62b8817206653d657b8927801e203a491c66b13962f94a79869f108a19a45cc8923124e27146688cfd139e213c3ba88391d1e302c0f6849708d61be437e881304d21192277c9cf109e1dec27780a12387028c8e144ef89e253d44e28cd113921a7c4e58be5108a33f44e7884f192e13bc69354ff820a05224f9c6c113e553d64e58be529e61a7c42289c519a233f4483c669120d3e9e334866b1f4d53ce12787a725d915f64e7884f138a33442be54e396a21254a70c5630d99518e14b8074a5ff0a5c8398bbd13754a864e7884f07fa490a422c03d00761bf21d5c65901b60ea43988b6f15ca1fcc4e18bb32c1250ec4228b2701aa564c58983210fde3d6c3608969025e0eac9e248458ef622b414b840b177a19144b486c3065e3be4947922907be074c00b449b8a7e15c21d0c30307410ea606d873109360ea45b88ae9108a518c4e18c5725421f647bd87cf16554a864e18c5717062de440a87a71a3e28b45378aab09e227144e68cd112f24444328864f2327018441c894d1732168c93a869a99bf122466f8088a0db20e46cf906ca0a70b046d0484587522ba45bc80db16e228b45378aab0e6213c43f989cb1386273c64b8c5717aa213c3328b5b108a414c5a64845908a434a829c66b0cd213bc40b87a7210615f669389c889df19ac334842d120e21b44e4822d056a0aec42b82791b0201321d4c49b01b61cc41d48ae716de15f463384ef16fa177c65544ef945229ac5538cd1190e21346c98db1045a157c0d18c6509dd15f65b78a2914d62a9ca1a861d0fe627144e18cd10afa315c5be85df102e32cc3d192ff169619ac8298b9904461b3c3b49040a0a750d45b787f3138a270c62b8bb30bbe2d2c9508b150642205c3d18cd10cb21fbc8298ddf0d9e464c10f85b3123e0c74594840929fe519e0c08632a54330bc95052ff8fb202248699438a543205c3d18cd10e2a414c8c9ccb3145229ac5538f65091a4bfa829c8170f4632cc5148a6b154e1da4483c66b2105177e20e953f194a) (ReplayFast.packedGroup 6 0xe8c4e18a49176632e406186330cb219f4a69912d2ba5147606d8d5b1dea3df43ef851cace31a0c8ef566da9ee022406d87b10e62546c03a90732cda2d245a58b2115be1a7c3f989cb13862f945d99593161a0c841ca92cb024226344de566d81b61ec404487312a3601d483994f7105659b48eed28f0eb61d64abc82c30582151c90091dd002a59be3418632acdb036c41587ed0d8248040758a49072a59a63259536a25b192c89654f781b620ac3d883232cd201c403781812326355493f844529ee0a7c4c18547240159ae04493bda77a01d2b34c0890e62546c03a80db10561ec48398297080a512c5de9200accf1114a468019002a26f2b32c1230081147630b851ca6d7208c9b58638acc719f43039449024610d2b30c0f725d558eeab285d8aa03246c1ac54638d3e302c5dc86cca89f4154a02544b852e1912889c1890125429630685d0a0331a7c6c54d1b9c8a346c5844ef79756203a36ac4890da9337e1909021261e403433d867f01191f564e988ac8eab365458e457d86721b4223cc71517390ea60d581ad06b9087677b950081b70ea406d8b89043a20c439884f115de19645bb8b7f0d3e29ec55b87f5138a272c4e189cd139e33445f28cb9199225e44278cdf08f2170c2ec90e121a6174406783e316c2183456a81ef2426360489b869b029e05240e182d904de09b436886fb213615e480c849688f3036c1d48b7716fe1a7c5c48aef10621cc43fa89c519a2337c6698b530afa2cc4a3f8a372c7643845c283e3001e367423c878f0b52149c2b8457d8752036c5c488310e622bbc3fa8b530c9a2ddc5bf869f138a334466f8cd3100e29ec51c8ab70eaa2c1ca25822f2436513c2b0848d06521f543999113214a10742be47d597122ddc577869f160e486ca2585610fea27146698cd114722adc5c28d910fa9444ea318f148eab1d5441841bf861e0fc4609833f045245b405a82df037e444ab2dc0b501c554a63ce8be89e33100478c550783de193c328869b1072252c2d194b78af254a2a27cb7715de08bc5bf869f138a2c74186903ea803183469b5343a07650045df5063897233ca45dc79f20c513263be8a94843b0ea406d8b77296e22ec59883e317120874583905115dd08761d4821d296e22ec1f18b89001e103c208878f268602249ce84c90c6617647c380f9294a0d5456a92230fe607bc4e7884f08c20e3484a44c9a96e087400783a901b62dfc45d878f01121f7c2b885270aa658ec5c2833316620f8c5c4847996a61fcc4e7884f13962f944e28c5f16ee1a7c53d8a39156e2bbc43c940b0c9a41046af886110fe541ca2782232076173448f831d0b92038423c81ef099211842118b98aa0f12342e2891f063a0c6c5df48bba96e08741d480db11760874a5b840d17b24ddc3c780890812036c8f9873091774ddc3c7840d08164d0c5ec89b5152a102445d54b7843a43863ec880e91772c1c5bb8b8517121fd44e28cd11b22334c51c8ab716a6367432687d590c22c1c5bb8a7b14722bbca5b822f091a172c5c68341062620ea3aac7d90f9d1d461498237272508761d480db16ee2e245bf8b8b1176276c3ea83e31b622e1487084192cc210544058763017a18bc044939d0bbe17640ce87990eaa1d441ab89b5043a51b61239412a1c31f645c583e31b622e1405e8bd9136a0a7c36195068fab22ec4ed891511fa0ea45c580db16ee2e2451c8ab72cb62cc41f592351b621d8c7bc876f0ee259842e1863302ce19446af88611072230443f88d30faa2c1c828830f19ca4f9487082de8fab18bc29f8633017a02242ef87d50eaa17640ce8ce128da26d2b30c3a92921597e003831b03fa5582b2dc3a92cb6036c1d488bb13b62e2c7bc880b03460fec5c283a7133a2ddc5bf869f171228e455b862f0a4e2fec3a28d8b0c9e1e7cb2ec1fd20c5596e5ec80bd136a0a7c1978ef907be074c0c096599e72491a45dc3a911762e22b2bc32f07bd31763688c5d1c21595681f898eaca70bcc1ed5651861e233ab26c8f706e9592ea0285d8ac7f16b45864c618252318281fccd119a640fc48f552d9bbe54b2b1dc77b01124ef4493562f87ca117ab10cb23061e2be2b0ec66516694f760b38de4a37f3e849ee89b71e72151c8df53bd8a7e4ef2b0cc0a5013e2a6c2628500ab670ce42e648979b22225c8cf556d9f0e58d2a83c7d30eb53f7e334866b0ca23f7c6af962f102d50b6ad98638a77b1f7c2b852d98126152a923c6c3251e491c00b5269803e1b049de52478f6a0a6a4c6c6c10a8e121c4c68f88a4431b042a389d2a3bb0c9c06183609f7b2dd45be8b41248e2d4254ac53f1529370e3608547251e48a4aab4d558646477403a4c858d8648a400b43a98fb20ea45bd80db0e620224418922117021e6c6428b2d1aaa20544f7884f1b86203c2e883e30c1a37045684dc397022dec3cd881513d237acab6898515d64e1c125824f165a2dcc2788b4f1b3a2d3c3cd881513da25e44f4895713d62abc5398a311f7a21e43268d5f1086218481d88811fe60c7441d848d099217346e880e09aab355486995ac9aab2cb45758b73169e2dec5c0879b0d3e2abc5398a311322391458c89e913d627bc4c288e51bd621e44278d9d146e55b4069940b1606160412395ad0cd64c3c5cc8ad110720fa46e04c8587522dec9108b810f3620c40448aeb01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x340c6b7802b0abe068c3a282b70f3e2a1cb2e4a6596fa2c145af8b1b15da0c34532563597062c041fc94b2abcf3bd48e29424aba71bf41b588ceab7b1e7c434559796ae2c4ca988acaaad72c6c5af953115a5534eab58b5aa8972ca45918b1f28ca353a9dec7990f7e0d4400b801500324ee44d294b112d145fe18a83bc9e97334c18783e520de247c6d2917e86c719f40eb81d3277a18e2150c1bf286a036c41583630cb219f415087f3138a272c4e189cd19a2321c65c89792912577c7e98a3514ee2df45ba8b2f17062d442d694e30c9a233c2f3831b063a132c576883b10f22182150c0db06c6208c3418681037e20ac3ec80890fe6271464382a11e9654dc7dec3210fde1764a9984852ac93d2e5978b7519a63d2a150c0db06c619f432c81bf10561f640449435054258c427891650fe627144e589cd19a22f944bc8fd31f7a28945b78b2716e22b2c91a876d2a0d3ef67e9944b1ed62de45168ae91f7a2b3aa25ca1116522b6c5608fbda222541a150d435054213c43fb89c51386334c65c8fbd144a2a8c5338ae5164e2d5c57e900b07ca3584328864f061e0cfc1108d5f123e438c2da4fbd99a633449ca8fbd246a0fac3b286cb1d3e2c027deccd1272a00ac5798a8f23d22caa150c7f3138a272c4e189cd139e47746698be5197225e442788090ac63f4c9d582a1144a299c5b78b2716ae2bf45b8906f0ca243dc3b688390f3a1e7c5cc42a18eca1dc45bc8b0114de28b45958b5b1a9e3584849911b05410d8e0df80db105650d4a2587f3138a272c4e189cd139e33446438be5197225e44279489146a29dc5598b7d16ea2cbc5c18b511b3a0d8caef85ad1856356c20e8fbd09e22bb4a058879248a420c41c866703ce252c96e4fbd96fa2d442d68c2b16ea36745598a77146a2d047de955b098a34b424987690cce1bf4172958f17850d8e0df80db1056512c3f989c5190e52246688b7516a2273466494d3286a18cc3178d5b277a074c08280c7294a4764a9b812906fe2b4c1b181ef043e05242e586d0a897534c06d87d90112194c319819d2896062aab5cacf162e54c60f7802caa37030409a54f780920c12a69c0db10561f6404481bf0fe627146438cd328ae4c74a44d4cb288248d43b29530a8f32cbc582947187ca0c3c8b054578c661764a52944b83a6356a61fd235187d4ef621a9634a63b515c5ba41bf8fb206fa973c4431f4202428eec9c5190e48d44e28c87187f2e8c5794a23802a4cac88092e7187d06fe0df8730854308a42dd8bbe837f036c41582a1144610540df808923ba1a0434192470486105cab592ffa24e024497f807502fe03c42e981b10c1a07d297fc291272547760df91271446022406d87b1017a441e3198f671d9352942ec4a2381b620ac15080db0fee3b244e288ad19a63e3c20b8683248e25fc4b4896513720fe4511507396fa12d45a844178d82151c20b4e8b96ea30345a84d3b83123a2c3224c1ba9722d2a0dfc0db1056036c1508731220e1fdc4e290730112546c03a926911f61ec43f081bf2402491c36186830eb6356c13d841d089254dc75b94cb07d60eea0dfc1910fee270c5d989cb17ca27146698811015e05fc5d486370c661964341867d10460054aef81bf0eae1fbc185832d23ba54da0dfc7f7138a577c60d82d3139a25e47e989cb17ca334c66887330c3a1d6c17e869d048e532caf388450df61bf42c187ad099626ac44c88c3106e0c6c0df8b7516a22bb4a718d3a837f532c47d8cd3190e51041f5880b123e4d9c3b881bf15ed4776a6594411bf6579c34f936714ca2b7a883c0db10560a843fb89c519a641ccb35818101b64bfc8838f8f0d061a043d891dd10460f8c98e829d0032440461f89691447012c511531d8eb61fb41f052ffa48e111452251dd81b61ec488386810d063e3c4118d19053a0064896d4ed1ba5441e06d8d5b19265092839c0db1056036c76484150f6241cc12193930522441c34086831ba60064a445107817a356c90091df1fd13b2606d87b120e60a5c5de875b0eba15142ef841d0886110422280152b79177e73f8d5a85431f641508731224e177c4bdd47100e9177e06d82a10e6202243f989cd12f2272c5f291270f620a9c8398ec922ca449c278882b0f6217640ce85df2aca19642a38fd312f626e4487897112d21a7ca834ec9a0e645948c992c3052e512c20e8443088211145de962525fe30fc86987f512e200844bd810f04a236864e18bb306e90a863ec82a08a3b4804077959724020c9c31980cd0cb219f408295df20e217b48838b4a8543036c3d891dd0eb64a3ca7b912d00de49a40448da10542147400d8325248e1a0c7648d5b28f20e8a28ec0510e6201bc98e851c854344b403780db0f6247743ad94f724d201c441582a1248e1a0c7b38632854303d403782a12b2e024431983270cb219f4066810502421fcc4e18bb31972577c8388b4b2b562c828eed4f7225a01bc934808901b620ac3d887ed0d862ea406d873123ba014428e96712402005407784472b09477603782410e62036c07a966306c253e490081a90fe618cc06689c51396270c32c810517ca2ecc65c904d20e217a45a48b4b15be2c343f48a64a25b02249de80db2cda44b43d8907310564772896c73100a2036c3d89073105653dc04487ed0d822ea428e9671083a480400a84470fea) (ReplayFast.packedGroup 6 0x46461589cf109e2f9436c91dd18361cd4ae094e7096a1e7c3ce8f4b15ed3b1e51a8a7715662df45978b8315da2d046e98b5f0d4e0b4c26287fb138a272c4e189cf17ca32e45e2884f0dfa36b42f6879d048e2c6c0828f4b07260c845824ead80d2036c370872b057a19f43f98ead2c62270c5d991dd1d6e20248b095ed15e53ab606d82bd00d21cac33e86e10fb21f4c411851d2c621fcc4e58be523ba20242ec85d10c324f8c0ac8391071a091c185916116022bfc57a948f15f1147633e86830d021ad43ad87590536151c6d487f32402270c00a8cb9052257a428e8a589b5358c452c42bd81b620ac15e4c1b8fe6272c5f28ec72b7d0af606d82bd1ab5137e5948b1507d645fa247cb2129723ebc5864363a2020fc499542bd883a01a439586e101b61f643e98ead0fe627144e589c3139e334c08c8be51972213cb24849b09be28d453b8ab316fa2cbc5c18b5115da54dc353940b0892111c6e9857318362c141b195df20e613149228667091e2e6441c83030502349c6bf83e70579306e805906f2105137e06d8ead0fe6270c5d9841d09be111ca658dfb062a0dbc3258c1a89bf107475680db00d21b843ec87d30e56126c6d487f3138a321c4e58be511f60d8cadf84df23be112a26fd4cb2bbe592420e84df07c6202c3198167077e1ce4763cd2f1e05137e22483210fde1b6cab3863286c7036c1b1844b0ab239d476386b9072a186c26f4da98fe62714a6594c911f636a4a374ead80d21b84495c6330bb2074ca5247519d9218ca24dc6b5290a1d6c4fe86ec80d3036c415806901b6126c3a88eb30bbe2e1c756892b28613ab65c38b7317021d945818ba313b646c457545df8fb20a743df84432452177c3ae4dc39d661efc2218f8f237d1d4606d87511ab515fe6688c8710d615fa3eac5450fa91d460348b8728621f6404480db0fbe01a424d8443088a58dc1508b19170e2dcc5bd8dc31d5a0c2c1868b030ca61fbc88386c50ea201d429b862e8ea310143a85107890a120ca8f4ead88861114b1b87d91b862e043b28bd90c6618bcb128181078e14dc03a87511606549c7568aea9b8715146e1942c8937036c41580690936528a7ded5931631126e24d8069170e2dcc59683eb1b62276c47888e52c1e12243998b7b01b6441c6ad86810d062bacac98a3716323ef458148af97d222ba883c49b00d22e1c5b98b2d07d636c44ed89e1109e2394b078489083a1cc45758a37160645948818ad0931b0fac64388fb246a0eec3b191148937036c0348b8116f62dcc34f87d90112460c4c7849b0d063acc9238731220e194c4c691e9833a0242883c7d90d06491c04484150486105c97f449b80d22e043ec80db01121f7c3d884170936441a8c1c7d901121f7c5968cd3082e126c8c18683248e26dc5758a37033a2c0a8c1c41701121ec48834f19862a247c2dc85bb17d22e743338eda98572a9c532d619152525ee00b801912d10a862208d5a837f0c348b0406985420e9c0df943501b6187441593450cb219f4411806906660c8c49587f3138a272c4e189cd139e3344643886b17ca32e44bc884f1fa656fc4bd8a3514ee2df45ba8b5116be538c576864d0b5a41c4a058c2b14c220e4ae4906c94c31da44e4497bac1215fe6c98db10eca2134015855f07c6068c15b83d91abe09ec49f87430afe1d12495c32301b6208c33e86830d021f6404487df0fde54cc24280192c6215c44bd92c3051e510a034c0db268a19f432c882b037e50d449587f3138a27346688c5f19a625e47e995bf14c228d453b8b7516a22c145af94e315da53542e5806894c31fcc4e28cd12cba5102495c0db268a208c33e865910561f6404487df054206fca1a85c30fe627144e589c3139a33446438cd317ca2ecc65c89790e6213c478c892b14c23c645328c8719a250d486a93951b6233f42af81a3190e36c4668884d056e4e547e991e910c22be449495d0925713c42e1867d0cb20ca44958a251546299c5b78ae516ea2d5c57e83f9174619443b6876b10c2541c565860d0ba6033cae38b8d067e091c18986fd099620ea495c67d0cb2460c51a8ab3160a2d7c57690ed1b22486ca2887672136125c495806107ee4bc28c1c3290d061a046d8884d07c6087c1ed8a910c5a06042b880752c160a3c8c14f1999a250d45b88b7917062c045558a2d15d22d6c9ca9111049a08bc84d876f1e3158d65ce86fcabcf00742a5534581b620ac3e982a1037e50d439895e72c6a1fcc9a295bf2c12036c4e7884f13962f9464b89c519a21f4c9cf882b2cc628d453b8ab316fa2d445af94e316362bb412886fd13ea132c9b38c690c9a2182b31ccd101b6364c015855f190e36c4668884d056e068c3b2886b074e340c31785270e8a07f417082891ab6232420e8a0b10c94d169cf8bdf1dea10d42218f0909b22f649a2563586461f4c9cf87d9011220ac3f99165138a27341d18cd1190e332452696350bb2033ca69956b1c66565ab1ad39f17be04cc21a55e78e62036c15087d3105606fcaf3960901b606fc150882b0fa61cc4af3939f2c6a1fdc4e28cd11ab61074af2965d909a192c9b655e7a73e58d43fb89c31766272c5f289c5074e50d4af3965d14c32dbc5728b5715fa2c4c1868a60acbb1fdc4e18bb313962f944e28a650c5e149c3fb89c510d6321c6689435272a43546d88765109a)) (q (ReplayFast.packedGroup 6 0x5be0b791209fbf5704a8394e728ae3f7c5978b51171654ec582907712762b4a7efcc1d29ce192c680cb2114322a5c52d8b4915ee0c3c212863302ce34049f688fb0ede1dc44f38fdf1ef5541eae094e72a0e2cbc5a88b7517162d7ca1e8b050d3e16b47bd8fd113cd54ce60e8b21168a2bdc18783eb084a33bc4f388fb2109547e5908b49168a0fac33286510c9e40ac3b89144a9cf5704a73951e983703fc1ae835f0832306aa73d457100a182430294e72315547e30e9507165e28d453b8ab316a22dd45c58b5f287a54ec34f85ad1ef627a44f3896111b623ec32480630bce0c5418d831d0c9a041426584cd1636326460c883f10760bdc44e886108a243e41f381b3077e09f44365507a8ae1874a6595df2882192c328864f16a619941f5902b0ee2451440250498c66059c824514594322a5c6af8cbf16a6577c3328f7b13ce23ec4f48961084a451430894e0a28b577cb249599098a1fa48a285eca9cf18cc07f95e2a093192c6fd8b532b220c5465b83eb209103fe06181a701fd538e5a88b532b222b142478cc3221d39067208ad2a9c32d445a98b4529c22b12a64d43d2ab5530609792ca8daf1b8436b545780d220bc6a554558b5a34f2a28c54b00e23e1c3195395969a42ac5ad46d7872e1b5c73a5383845206d263ecc7d146d4ca600a89688db7315c36d5253965e2d445c58ad3160a3ba6a9d90768d1b1ae434646dbab022dda36bc6db0dae3ba288cd587149140ce2498b429bc33264082932892f700544bd4d4b80d21cbc39480531a9620b46f08b2915ce2dfc81994c9287203548838b1502ca55fc218831513d223c49135033ab8237866a58069105a1cbc02987291bc22d0c598903329922d84262947f16c22bbc8838b1d02ca387c18a825115aa265c0879252a06701a441694911bc3352c034882d0e521cbc6f08b2f168240cca648b5f098a2dd434f8aed01aa441ca2a8b1aa0673784034872916ea1a7c3978b2f1a9620b406a9107270644626f0cd4b00d220b439780530e52515ca648de1164e50ec06a94c1220e05926f0c7290e5e1a7c6f08a11151e2c8c56d8a53163e4e542628665138e51448838af31f1a538c56091ef230e26048908651085e40caa71c60f0fb202242e85451961251447b44de180a60354883816529c63784b0e94971585538e5708b0f158e443ca41ccc32b25378621284c529062b6455d83151bc1520e262869f29065386332949682cb03e41cd860f02c953566f78374a9931804947548f9196043cb268966a9070af455f54678416010aa2bc0690e52352c416872f0ffa4a3ca20884b8e5e1ca434f94cb01aa520c8839457284e16b44255457884a34f4a135455984e51466f68daca247448c5705443a30e276a9c1d1072317462c9c15107872e441a9c1d4dd0c65441e7ad83212bc61fbc96586c12b0d352e03487290e5e50d488387fd0fb202249c18b2915ce2dbc5bf8b7916762df43b283eb1a9648d4b078aff13c2124c4278b4b221e2e3c566538380d21ff48838729286a1cbc9c18b2f17162e0c5a094bd1c8a27a46f58aa51a5a12e42fa8b5ea7071f6404480690ffa17449c1542daaaa1e6ca8253959646396e72d8d2ca70701a439491070c9646465a88b21169a2d245a991150eca46429a2c01d02654ca68e585eb048e257c1c592ff8616247a978d54716414a3e8c585f4a37f2d843cd8b5aa3074694583517f967a1e6c5a1512b9c0e2dda88acb4d0f362d4a883c82d00d12fe65948b6f16f22df43b28bfb17f248d2425cb33161a212c56f50bf911a4872839cb1920d30c541f59235083e44aa805d06916b93ef65908af3243a2b027c7cc8f101e1bb41658412904b39e441280710a953c0e5ad8bd3159d3b260f78ace9d8f2c24591953115813ab604b94549b53111c4134c1b859606a403a4c15a202358499542d5a17e43e20dac45f08c20b540da8c149553157ca7049d3945e17f243ac29b270602422efc54513a5147618a932884cf07340eb816282032cbc5a88b5f163616b418a88ce80d3036c03482670a3a20ac5c38101183650c2080c0690202147606d882b00d2099c5bd80db0bbe1b845c3943110461f843ec872b167e19f45ae84c51d661efc32c8b2d15d6187428e8b810d4e0af458c8aa9048e1bf44c78995132e2f9447d88df1a9e446c32787e90b760fac5578a7314625254328876d1abe32fc5df82872cbe21d2554c2fd155239d452c4aa98fda1adc35c86db26aa4fc415280f31551177e06d882b0bbe099ca514c859f7a2dea425c4c50579177e06d80690dc2515a15ed59317ce36b2133c06901b60af442586590d021a0c33e8c1b0fe6270c65c82670e561de42ef8c8500324ee400a8351137a12d44d24c1b81b61cac370851d04cf036c41586e10fb2208cb038266909701a408082bc85432f64047410181b620ac06d8da910960a8439586e104ce1ae4b038c1b17b2110c22281009b53519c6834c1b8d6e1ae4b23484b8d6a1ec43bc875b052e22b236cc6b5251d0af606d882b0579147633e86b50f621de46d4875a857b036c15e80690e5619f434186810cb21b843ec87d3104614747638ead0fe61b644e589c317ca32e4b2495df2c9e04140008c1b1096570435396409097577cb2483210726091c73a869d1096570260dc7f3138632e44e296492bbe593c01c944b1396) (q (ReplayFast.packedGroup 6 0xb29c7c58f0c5d45567ad824091bb0214a18484b8d6a4552042d3ed2cda23747e6869f118e19644168f5f1d9a5154417808523a61ca4aef884b0fce1f94a4d864b146a2acc53b8b8b16363dec85b938f13d1515657b9427905e50b246ec8c70cb23f3446e8b4b16b22ca457f85ad2c823d7c5bf8ecd1ef627a44f389612156041464c958b16294fb641795c091bb2374b365191a00642aa46ecfcd11ba46428a3cbe1220d378643d80e091bb231c416882f1ebe3b34a1688dd193204146f08b5f171654ec8a380629bc332648cd8321072e509c2d693ed2c9213146f053ed8e5e20143088d231c83082c13248dd8cb2390446e932d87363f7e3978fde91bb526c46e8b5f171651545a048dda84e237418a8dfa9c83192c5af8b8b1c822c6a8c8cfcd15ee20b4417808490970e5c8cd909d04c91136123919a810b231c30e884b16921ca404286b5265a1de436c86e70dd21a44254849f047608f4a7081d9039e023c03a839b0c2203a40af40858e522d448c88397100a113404294e0a3232d4c32c8f7b13d223c4ad5484b96a22d4c30e86c72a3e4fb48c8884b10093f36b388b4f165a18741998fcd0c9659ce4158b86a4e349c491248dd8b5a237448f88df13ce12d47bd8b42ace359acb36c82f299559ae4168bbaacc7192c5c156419696192c4148b7c8eab1d5456a561f802a0064b0f5627802a006400b89a4ac3f005c4de4fdb9c220cfc1148fdaac331ad43bc9484ac17127c80854c18b5a577aa0ec01b29814e8e22393a2a7b3076c9ec4825a7d62092437c31310dd4a8e1b88113022250727a5c03b1e9541b6505906c995f16146574dd19fa637427f0c7a11fc10eb695183acaa5f54bc2e85271807649c2953c0a3254d3b869518ee09e271f9c789545d8d8e517285bc4cd216d530619694c0a41700a490555d18646587a9d1c7cd2745385635f8e148e073c2438153d9812a4f626d9c6851b654d3e128934ea3670c8c8d9482586522092a22c07328893d4626c8f50a8171a9ca055335803e4cd2acec67d0c5d4d6e392935a9d130c3c7444d8f861a363a437c5b310dd47561d391d4a11f09848474cdf872a337a973c7c925cd55ce3559626aa470c3cab9550f83b6548a9c8c2cf2721372e35f8dcaa11709848454f8b8d863e2aa4dc3a72a1d4e962ca949aa5d30c949d2525581324ba22aac55524a92ac63598ab0aa9b0f2cace51e388fa478a908c42303ce4842851c0a10146119a451c781214514d646f88a30bce198c29a54e3885a1e9c40d54838d3e492a7e6ca3114e62dec5a78b5d16062e24ad685ad061e0f942128f7b13d2279c4b088db11f642ac35486ab29b2193487c90c91f99512e3cf825528d551263328efaa5e716ec3fb89c519a635844e7884f19a20f94187905126c608a42da887b11a24bcc07146d98ef21b6216fc0b305bd50b63258b04a0930c3c824516f8c962b4a824c64b07ca45bc5c34e7d8d6a1e0473e86e8a087109472290431bc93c1e06392ca98df18142fb8c6f0be9231e41788c69a9b32fc0b94d019e0e2d125f3cbe70dfd231e46388012c160e5c8248d0128ae20b46a6954d118e20b4b05839b072e538cae04d4d817a3532960cad5212a2c745779483220535362fb86b50ef21fbc37480c9041e5122463c82d118e41246809457100a18246fa932d1a9a2cbc5c594bd1c8a27a4478961916fa451658d959315d93536a2b8d01209220143048df5118e20b4996864b16422d2c5628b53169a0fac21281ef2a01231e46390491a02515c40286091bea45145978b0515a62d041f2830f01ba07bc6a688e9199231c457651458c96231e8248d0128ae20143048df516a22c845a58ac507d607bc4168b53118e1094a808b4c8b6b16ec2da509d84764b0271fc2511c7e37c2463c6b50ef21b9c37494d7118d41268248b2f16fa2d445af85ad105a2e2ca1e953b1ef627a447889610bce132c266909d228a2c6a84ed049105a2df45af8b8b16a216b4a9d8d3d16824274ae88d00a28b2acc53b8a35062a38f284ed04916a22d7c2d68b7d14ee28d4597861d160a0c3c4168b8b287a54ec7bd89e913ce258446d88fb0c9a018c35486ab1bca02dc84e5049ab82582c41696411a02515c996904916462cc4332942d1852512a824d4571a025904b05932d105a18748248397100a192c226cb4516a62ccc1f584250cca50b469e844d13ce1fa44ea88fb0ca2193c1f99144a093192c824532d8d6a1de437386e929ae08f411d932cacbb10ac69e564f84763002b26d58313fa1d7ab23c17f01995906a2b960b0c9659043088e2cac832c84aa383972c330c8460d560ba996581e41680d4a09341245a255ed9ffe33baaf4c39b010957461cb8321010a306e60d8632ab930cb44de55819d5a209aabfd1df104d559e3f7820f0dd142161f59084aa8f56445a28b0d158a440ca99ccc31b470c546d154e7ab22440a680c82d1a0153765a48bfb16994fb61cb839b27d93f7e30888049a035704a738fdf1a022dd4a3a869f165e0e5c58d8aed2b2609444798be50c661bf425c94dc9a03539c7ef95330c9634045a95533872e0e6c8c586330c0a25742fb54e79fbe539cae0550791b64482a73d4e7165e2d445ba8b8b16be50f434f85ad1ef627a44f388db1fa20c5458283971635539ea73864b2a65539e1cb839b29c7532c9f6c64b29c5) (ReplayFast.packedGroup 6 0x42ac2f387430172132c103831e913f474ca1a83330c9616b451a8b8b287a2acc5c194bd216e20547f987690ece27a44f3896110d642ac2f3864d0172132c4308d5f113e24fc1038d709dcb0c6441d4d7b86ae0f7a3b9c7f1010a02ac264882d0ee5132619186c3053e43eca0c87b3002e061c1ef84c925851dce055882f0fe2021419187731dca34ec7af87f1010a02ac191882f0ee63b944c18d3b03b639fc9704d3b831234ec6bd8638a5732df45ba8b8b15da264458d50fb8f6a0a74a0c4f7f83de2b52772cf551f9202440478e7c9d3b386400b948d21f535ee29f92c28daf20b436b42a18d060a826aac78b1dc91dce3f880851c4e02aa36bc7f1010a02ac36b83230ee61ca474e8d7b2572355435c93ed03123dfc8db878d047a1014911952513054fb635c86b724013dfe1918bd903123dfcae8835501993556a1393ed003e08ec6018071080e06046aa8cb10532114c04b854b28f54fb6a1393ed2589509e037823d18054b1696180750302574295ccd7b01561dcc39487f1010a1b5c84e92c527da1adc4028615095216a495c8f7d17b20112962c32325864b141ae823d01fe57429f6c78b27d935ee05587731d3a35ec5a58b53169a2c3465b89e91bd657a4a5c8b33098a331a6bdc7f1010a02ac36b94810fe202140558bdb0f161ca41cd909d0ee63a7436b93ed0d3a57a43328d7b2b8216b42158d3d2c9135ee58b8b1516161e6c6bd53ed8dce159c25192e124013a7639487f1010a0c8c1cb909d100a3a3435b8e9d0c2a4fb411e86df00a24b2c05395952ba22f649618f7d0b52147a9f6d2c524531e2c2548ebc9d3b1ca41cb909d1d1a0c8ca1392ca8ee71fc404280ab06461ad43b9872928aa1de491486e904763a748c992c329b6114c79d82a09d3b12a429f84a325c226f44dd89b5134a25c42d6965c97b70e6c3cac32325864b141ae823d01ea01d23b9c6b5072e40b47aa8729213a52ba36bc8290ee61b5c20487cf191e1e4c3ca81811aaa32948d9829917b6114a36bc77308120e5c36b909d0f9e323c0c091b28ee71e043e740ab8156172e41795de81574fb441680aa88e3022c00c8f09255e4aec74e40ab8ee6192c2e580ab105e1e645c58729297a1ad43bc8470a6d74dac3b054c9a36e0a8a055c82d0ee602ac41789e908ba5202a19c3290715143e265850e90a7214c6af804d045609e2a13c1212b2902ae3b994270ee620b44ab85ad0b96327ca19864b105e258447880aaa8ab1ca442554338ee616b44ab8c9f105a172c325882f12c2255c5598063287a2b4cabd8aed0e52043408485e7213612242668ab9109650ca938c30d24e25152055cab3171650f4a6485e701561334265950716351dce2e587f1010a2d2c57b882f16a220b45a986650ee6276c4f48ba3196e11743b18b0d222a105c35a94e1205a53b23b9c82d105e2d441fc872911ca1dcc88a86b50ef21ba410f8e111d1a2c323b9c82d16a620bc5a883f9074e187422e89e713de321c435884f174619443278adf24fa1dcc58655ab8aea1c023b9cdeb12c2199454b8a190d8e43dc3b98b33060602ac6c08ac48ee7219403088c9134e25143b986a7270e2a94b0682dd099635c2ac5c1e70d3542268448a82aaaf07bc89b8dd0aa0f0c3421592a29bbf377c8165329888a43ea973d2e721f625ec70cce190662062493f50fb830e291487d52e7888652342228019265143ee04a868305423f362a395569c331f2414e92e70d82151c3b049878886599a2e5c82f21f6172c416898716ea2d445af943d0c9a16b45be869f156629dc51a8b8b0ae6026404b87f1010a187470c83290c92260c7e494bd170620547f989e913ce0c44189896110d63f324c3d5df0c96261a7e4c5450f663d545ff8092930f20b460e85cb0fe202145a58b490d3e261ca8385450f660ca45ff8f5525c2024a2e5d0fb0fe2021441685cb1ebe1a440ea81d903b6386c7e48b8b16fa2dd434f8e18aa3f0cc479d91b71c46033270dc3291c360e4a7e4cc1d2bbe192c5a58b490d3e3f245229507065241faa83c3f914b62a5c50c8b0d061a32dc2159455027e19444f485b90b7623947ed45cb8b9643eea168af68b9720b487d8b7516a22d7ca1e864d16fa1a7c5c587f1010a38641948bd90b9627a4a248b8329c23d544dc45cb97b22d4432483290d3e2d7c2d68ab314ee28d44ab88e512c2468446d80630bce0c4c08284cb177e357c153963d137249741c683991476172cabd50fb8c9643eaa70c819102a10743cc8fa0a8ab0c342159506a1f720b460e87f1010a2d145a58b49130e43ec1948f5528aa279c6438ba30ec62f64a769247053e10fcaff545599de117420e879917b23e844de50fb968a1994586842b21f62f6405e876329da585c923543187323f7a87dd0fb17453f362f384cb1076250c43085310ed21d027e4d4410c96261e88a8b4d07f211744c38db09c332d7c5be8b51163628d453b8ab3287a10ac1868e189cfb374c325961e91bb044c0888b9a84fb0c547e44085810a3f345818b2d16f62d3c46e80db04fa1a7c353864b16e62e0473e8b8684fb2d745c495ad16f62d3c2d684251ef6279c4f489610bce42ac32689ef109e187426588fb169e16b45398aaf1462192448f831d06362efc41d8d5f11360f9c87c83bf055209f423181e71875237604288dd2ce536660f78da31b32)))) (q (q (ReplayFast.packedGroup 6 0x84caff935c97e31fbc4568bf10f0e203a9a8c7171b8a1c42993c5930b1e1c422cbc7130b2e1c5a960c63903120f448da87eea2ff45fc59d52b9865e590c1ec83e105925842941c6a70e8519166088645065e02427e3c30d1f8d48a635b86b9012146d635b86b9012534261988d08a3172d5c59c8b6f1626566c5724f059e0a20628a2c42b1f2d445616483de80272d7c5a88b7516822c14576801315a543ee18482bf05920f6285dc01f2021429e7bb86e70ad201d283dd63f161d3e9693a84609eef1bac16686e69d173a140c38bd9148a023a742c095012e3f32008c82d002139b688a8b4a9cc728b45378aab178535ee5128a6715462f0a463c045008217f2247cde527060eea228c129073243ec80640ab88a256ea008c011118e196441780ab091d34ee5c5810319bf37bc7b4448fa92257047b489e911e2040c325848e892b4b045984103a28a2cba055c103105e02ac00888c70cfe19ec32c8397228e1254a1a8cdf2566087cabd85f1100a1cbc69d9375292134ee4f489e7130a321ca448e8b2c91337e3048cde892b0c841cb8729213a20142f892ca87571fb41c94103905e5334008c0110e5e02ac302882f100a040c1d58323009e0e6c3f7849528f6136426a8c9529da54b444f86c50cb219fc00b82111a760f8c96185a920f61224b388b852c1e2dda69dc3232bb606046084c9586461fbc89f8045031234ec33f9351002a03341aa8c10892b0e6c19186050d1a1adca7694b50cf619fc0c4801518224b0c1a992288757040c00880ab0c0a1cbc402882f073a0eac24a889f1eee46d260ed60516911256417872f0c0a125433d867f183a50bc7c086b72c15307619881890246005406680e91a0e3044ae192e11d563af2608d65307bd15665be8b0515da4c9c58d44958bee17d409184d52b2a4c6c7c043ab81560044302872f100a040c1ce882f2a2e44fc1d586590ab23e04198818902461fbc2fc80cd0d3a12e4067849516fe2bbc5838b1d16ee08bc6084495992a107439984950c9637ec40c8adf24fa2bda2acc6c10a8e429c3da92828757394c2fb83ab2cc912565a88b7d146a2c145768ab3163650fc5ba830d04a2125491288ef19a2334c7009065201240c2081c0ab00221814397880506523a341cb93890ab2040ca3d952d09b21354022925d1f4a17cc3178e530a96159483d41038652181435b86b91f02040c6374559865202ac302913f1eaa31bca5a810382065162008c82f292220bc2ac80ab002235ec1918c1d0fdd32f67368b38983b1a7451e918b0cb2599c4f48deb0c962d2c5a68adf1d0a2c3251ecb7d15da52f45c18b1b1be210aca7545599cc602ac0088d7b064620bc51e913f1eaa156432c867b0cfe42ec60e864b158a2c34b0f89bd03de10ac69f829d13de32f432250bba57226e46e98799053a1914961877d0a7e1d72731c0ab002235ec4178609073620143948e63113e52447bbd47d0c965812736cb3b22fe2b744c88b0a9cc70c8c89f8f550ab2292407594b49af70c8c3f790bb072e5074959821118d21adcaf1905301fe35ea008c82f292220bc73180112a4a192cb3a40119eee398c41780ab06523a340088b4b169a2b1456f8b3316a22bdc0f783f92a021074a218e6d031204bc0818e1aa8872d441fc8a5b152e28645a48fc9045e510a736c6b70d7226f2008c64b065202ac5768b41297a004456980490d6e1ae4b2089b911160624097810318ae39b470d4f779cc602ac85d8f772ceb2d2c5a68adf161a591457b4f77905e398c05590bb0c965492731ca3d105e398c0088f772cea286454b8a5b16922b145868b3315ee4db42159187224159d651e882f0c9600427bbc011015644fc1948f550c96286454b8a5b16922b145998af726da26f48c38c95083a4482008cb5115a63ddc5828b7515da2d043f480109cc720bc0558a3d217659d48c586590c962b7c5868e6315ed59d65a88b751682124ca1f56738eca2c02b38cfc913aa315cb334fc9901656fc3b294408ab30c8c7aa8f5b0fde34ec7e48091011e156289fc32f227d599e978965d9cd22062b20cad3160a07bc06e814eaa2f1814a2a8d2b093e545a51ec6b528aa1de4a6b8a3d0c6d4bc677d8438891f4bc4247563d9ae62bdaabdcc19011a32628c5d18b015554965c18b0516fa2bb4b228b1aa9db17dca6dc95d0c653e967d294af842e0e4aa3dc52108fe373aa2cc67b0cfe5162a0cd4eb15494fb65bc899115d14cce407857126ed339e34d8ce71df5040e0c490bb025e10f406683db035e040a671cce324394cc6240862ea2b70b3c20d50bb865242ec0948399201a19ec92e92caa1f702341c74c698082010c1c7477389461b9a36bc41d2661172e8ad8efa815702ac2e5431f9f4e34fa055c7f1010a02ac19186d70ee620bc18f8b4b16922d345a8882d16a65814a2483971142279a18fc82d0dae02ac41787730fe202141d3861d063e31a4ae0489f971652f495c431f815620bc3b986d70fe202141d395c106ca1874a1a8333113e192c18f4c69a86a43ec32585ad146a2e2ca1e8a7717062c6c65b94bd216e3fcc4f489e712c221ac32485e70e82132c2988c69128543ee8e9889f0c9616b451a8b8b287a2acc53b8b83196e3fcc3b4876713d2279c4b085e70c9a132c999431f8b5a28d45c5943d14ee2e0ca5e8ff3289227a44f3896110d6) (ReplayFast.packedGroup 6 0x3fac49596998f6e209ab3bc6bd0d7e023aa97c62f013202547558750a9670a9412e8d5b0fb2022449553f79b622caa9eac92b104d0a961528a238e3a4f52152c6830d021edc152935d105a20ac54c865904ba216c273871905d60984b4e84b1247615ac3f1485b80a6007435e96771e9a1c4cab2863708f609842e9818b027658c41cf8619034a056a152c82b0d021a0c54c825d105a0a94759968b002a374c3f0963114450a96152885b2476022242dc6810d062a641528091105a097442d952e854b20b4415868304ba00743f09631054a55123f0c089280a473c0c542a5905a1fcc4e18bb3138a321c340868315320974b1886bd105a20ac3db86830fc2208c152912f0e363adc12382f1254a543c9fb880906de52cc6d88386aa1f48d45938adb049a2bca152c01d09021c2431b82fd031601bc15253d58d021a0c54c86b32d321294b4b5393990e23ec5d18fcd9bca2cba12ecfcd04b94d2e340868301390976416825d0f6e543c98d8d5b105611149a54b9f8d7a2e7c00c534b8fb2022438e862f0c662f64b18962303020f1c1e993930d7e24e49a58969137225fc3b2824ca727588c04e8a690b1e14dc9ea807528ce4e4aa87c6830d022a6412e871d0f6e20b4415950f09ce5aa47598015011602744bd954b1ba626bc9e4967d0eca486cb18897ead5320ac41680910fb20cc40c492e1011230442a596311e8d543e415825d0e3a1edc416950f2d161f843ec80892c621af432c8e8d0fde176418580cf2d5218b4240871b048e0bc425b83dd2d420f8c3f994b322c227145828afd190e36c2b54c6bd090e18dc38483d505f9445e1979116ab8f16d484951138ca2444a12ed5c72d2a0974a9e56a5a5c20242b4ac6b3094a50bcb5287ee84bb571c340868320960974b4a55c7ab8e4c6cb5387b7104e11149ae92e526ba33e404981890c72163c1318718a5cb1af497256a7a6360d949cf87cb2c2e11c2b52c33129d55a8e99386bf2c49571e41686590d021a0c12e96990f6e4d7441588230bb21744b4e861906520984ae3569dac6217642e880cf0c3203b404886bd0fde1c4c177830b048e12dc3b187e30b3a5a843fb89c519a65a74abe56a197022dcc3b28b86896f5a6c3fb89c51396270c6688c8719a6325c5d9957d2d3a5a8425b90c115ea2bc45808ad709f20dbc6d8845504ed55f65ba94932af95a763fa89c519a65a74b50cb052d3f43b41a0569d939a25e4860869b13862ecc4e28c8715e22c041b784571b615a6e5c38b032a4e29c2b4cc82d0d663ddc3759631047d3e766e9910107f23e72a28d4510c5d3f365e687c10d7644fc70c83310faa29a4b458fccad2f1a043418c00ad271acc3f7871f19f2389c1989692ad2b52fc9709351103e1af40218718880b0c8c942840505820f7aac0c7cb2b01072e22381caad2753ac2529010ad230caca1545938c5e588c2c992d8ad1f3604565568d814e0e4ab45c6810d060062889c5b51abd1f5634087c70a8a1f5431c86c122255a2600a8019007d324e0f981ab0ba90a8670c82a112fe44040c48c92ad0f357c11485b4ad0b183c69b5683930a46ba661c10f198554cea998f709c4b389434d56819fd65a043ae51e993e647a2b40cfeb15021d82661c37119864f5a74ace950fd247225e9cbd31986440ab3fcacb16262c9c6cc8b56acfb2a04044567ba4620f72649c68119253a562628251021e3a546d65679ac864c9c31c4c0189ce4d42257cc01202208fc03984aeacef4c9c24093508f8b1f143b0566f830e59bab3ac82d24012a6600f801709ce1f3454c5671873628fa12ec6bf065e005ca4687cd04b9594e23d9010ab871f3404884d71e994c6e2219256a5cb1f2c2708710a403004498d8d770d7a1afc35d9201030e076ca8f5201ab8620bc0088d770d7e1af498d96530cf6480400a843d25c9594e7af89831eb158ce1308718ab8720bc00887231aee1aec35f86bd0fda4c6c90081892c2202643dd8f5f182258ccb298719011a570ab29c5f30bde03341aa8804ac673d1cb19564191e235cab08c4532991570e1788d08aa3f025404783312991537669c80169aef4c6c0088723105e590ca6e801f065e34e400b818703b63cec5228e271e8e35daa6ec01126361c8cb21882f1c4e53743d790452bfe506c0c095c32a3e53acb07c5472271582e2158b1aab875334b07935ca9bb00443918e27105e4c6cb0581872a3e53acb2080112636582c0c393d9105e1c8c71386590e221c5c3cc82470c6e149c82595c3292220544f489e711e221aca9296110c965372b08c8031609582e3919643299a5844a7580152c163422b08c7232c860074b0856438b2a16643885641890244e2b1fc62d090d584634893db26a1547e0ec81db2a3d5326a6483e0ac1f1f1414e87611a12151c02242ef85de0bac389560b85e20bd4389560595fa3a665ab8b131d322b2aaffc2970efe1d6a7a3c0711e8d576e3328f04ab871c8c3e886e6ab7715143e18bfe8b27164c2c78dcaaa4b37ec58d54cda6a202345fb871298b31d0462c8816a63720bc5ec80110e464804a6687b90e22138498d8092aa2f2d1465b8b0ca4031af435f9200a99b004439194cd1a72585c00b54cd97b2004439194cca9d7010c0228716a99b18bc319818726a212040224b9f89c22e7aa21c019002e231aa0ecafd061a2c4a12ec71304ba)) (q (ReplayFast.packedGroup 6 0x35bc20e8f4b0a6e589403a81f9054e1fdc4e58be5023227144358c8719a250d48c595e518562aa486a8cfd2a2a36c43b28bfb0e8a068c45d4f4b802e3e7278cc7990f7a4ef400b897b1ba6263c68189ae9adf0b144134ca3991e01d440782cb0dd122be162862f01323aac04a8751103b1efc2218826858b0b1441586830d0219f432c825d105a01a440e9637170e2cb416983eb115e25c4a0284a5095a059c2d58ca30ec6341c0bf89b7227a41ca457cb5d167e12dcb1884892c25207612e882d00d20b14415867d103a25fcaf89405094a12b42ea8619027a1a0c340867d0cb222bc1a893b9002a589c00b932b1ba63b6c26289af121e00d44a083eb0fe61a9c4e289cb138648445f28cb9178a1bf46a7879d0f3e3c642dd8ea2915f1a042d5867d0cb2328c3b18d070dca05fc04888af03520c941b048af85a646c44574ca38f7e1f8c183807502fe48a4ab38090915f2df451a8ab316be2d045c18b2f160a131435387f7138a272c4e189cf17ca2f1442788af0df925feb1885d90ba2559430c80f701da429c35b86b912a251c44bf481d858a20ac416867d0d061a0432c825d103a0b4cb458015002e4cac6e9897b0fe626bc1f58f9a903b452424495f1280a059c6b785d50c32328c40e8b6f16ae2ce45b88b27098a0fac3f989c51386321c47d8cb9178a48d46a787390fd20f0240ed435103a2de45168a6f15562d6c59e8b2b0fe613144e289cb138631446688119176632e45e2821f09f6446c2bc94f90a3a552240ec765103a2fb63f98bed1d1d207640e8b28994750d45598b750fe6272c4e18c5117ca32e410f94f9194535bea1a8d6f26aa009c9178b7915562d6c59e8b2b16e22c043f984c5138a272c4e189cf1e9204645e2884f1e9615e427d522fa49a2dbc5ab8b3915fa2c9c26287f7245e27144e188fb178a1ce4a915149a86a170cb188d6f22920d949aa8027019e174c30c813d29262de45378b5b167a2cac5b88b01098a4bcc1878ddca927009c9268b6f15462d5c59c8afd164e524c76d80b1245e484408a876d1106424a9aad49d249a2cac9aa8b00a93b2bf45939355861e4302926c765236347743f95149ac6250d42e18eb70fee27144e691dd19a6247c4bc8c451fa6158c4048fc5019e068405a85d30c3204f4071888110861dc43b68b709f8b55f419f96729adf50d45be8a3515662d7c5a08b8316ea2cbc58284c50fe627144e189cf1e922f1442788af8f3a3d2a162c82b0d061a0433e865904ba20b430e82c52c6e0b4c22188af0d0620b434082c52c6e0974034867d285e25c482584a52d4925c62ec85d10c3203dc0768d0726aa1b9a457cb8717022d7459f8b732d4212dc59f8b7b16ba13143538aaf14620c8cb18857f0912257c4c78fc5223617b437e879d020a091c5f48393163112de5bd8b732d4213145c086a7170e2abc5398a311606549c5d1961313b62754245898512c237ac8d88bc5109a353c2f686fd0f3a07ec2dd88ae858b20ac33e86830d02196412e84b7209650149708181058a1294256942f128201d404889af00422694487803512e226e41538471098a3b6c3fb811313862f14849879d2b790b16244825d105619f434186810cb2187416283230fde216c23f86c5042e110c6b7955307260e547a94d6f8fe6272c08c8c2b138632e45f289c519a250d48c58ca30afe536caa442c583020974416806910561a0c3408d6f06ca0ca4238881f229216ac1628074a29312242508f47291a49326b7c48904ba20b4034882b0cfa1a0c34086590fee27144e589c3139a33446438be5197225e49de8fd3194635bc2d5807509625a2c18387e30ec64354747949ca1ab43545bc4d6f891212847a3948d12d2364c4d744b784ba20b4034882b0d061a0433e9631096e50bc2ec85d1019e186407b80ed1a0e1b9c35b9229137225fc8a48470858b0c1c3f1882322b60b12651d43516fa28d45af8b4117062dd458d84c51db634b488d952919e512de33e882d2c62097441586830d02196430e85d90ba2033c30c93e301ee0564a598ca30fee271464384b7162e2c4c6b78af0896f55fc03a82a70fee27344bc8fd313962f944e28c8719a250d4a12918b29b651742bf8db10eca43544268aa900560c2c0d184b7108a54f2abfc7f7139a25e47e989cb17ca27146438cd1286a154ca12918b28ba00aca6d857f1b621d9486a884d0616068c25b8845056e54f60fd891f1abe09442da8ae0a9b72de45ad8b3d2b362ba2a46c32f002e0a64a4683d8a9672df451a8ab316be2d045c18b751ba61fcc2628edb0886270c5e28f4919721e74123911b07222fa458d53c595fe0fc45be5149861a430242dc6830d025a2c00b86c48e072cbc8a48b0484bb097433e87030d661edc38e8ef50a1655fca6645938cfa02642729581278a164a381c70304ba1edc42d470384ba1edc33e931b2d4e2f7c38184e50bfa17d430194da94472dd4582921b15d9216e33e957f054b54f43a8425d90b60a9412e8a2327fe02f43e086bb175224ac27386e10e21216e152825d10b654f449593fe90b70a943e086bb04ba20b4340868326960e0c42d969687071f0435d83830a8e139c68b82f10fb21d6a1c1c6bb1ead0a9612e82a529665a7435987ef0f6e209cabf87130706209cac096a90d7a5332b54c8270896560417b84e70e315a76152825d0c5e) (q (ReplayFast.packedGroup 6 0x6445ea86cf04625a1a0a0c59d0d323e743f1412184ba19f4340897f0912050434186591306137c3f989cb0242046400a96270116005c78493b91856243c2bc92af0642208c1c94121920e270c5d989c5190e0b1432c867d0d021a0c416825d105625fc244814109be27dc4c18363163e48d43b19247134a0c9c07985d50c3204849cd4907905a19f432c89cd12f23f4c4e18bb3139604644e28c8719a20b14340868304ba20ac4bf84890282137c4fb89830f6201a41b18a150ec6491c048832701e6175430c890702424132483c659098a3b6c27d81050b3a03343f1862d120d285691a8e8f14222c8c59385790d6a39d458449f7946a2acc5a08b5f1ba6131476d85790fe6041458d89cb17c20c842238be516ea0e4c1238cf289bf1fcc415825d16fa0b14416867d0d0225fc244836316521a0c1a8898302821ccc30e89c51386273c64388fb1766213c32892350ec6491c04880af064e03cc2ea861915ce137c58a8121888e048441244df96520fac1b2841f062a3ebc12484df07e606d41dd498384ba0b1433e882b0d0225fc2448363028213b42a3841713ee18dc3b181671eaa0c8444b87f3138a33447478b75164e41a4589489796fa2ca48348b1486c71a0c340867d0cb2386474e89832d16589c1a893b91282243c2bc8470828325fc24482c50d0209744168069105619f427686830cb2225c6b78c150282285499580152c4e005c9dc910106c625044878035098a3b6c3fb830f13ae339405889c51396270c4e78cd3023232e442786511ac213ec88d864f05721a648668e70942b1ccc30e82d31f4628545498b3515ea2c7c3fb83e5061e27144e191dd2422194466988fb1972358419f864f0572438c4328843119222748b681732a453e8e3d887f31396046461589cf109e271466991dd05a6193c7d18a1d14be2c8c57c86511ac20ae483788391732167c26184fa9f471d8c3f989cf109e272c08c84c509f616743f188090d323e7617f8466828328d45598a7716822d7c6e98b2f160a15e42628edb05a61fdc1f2830f19ca272c90880b1023213ec27f859f02823a8a60ac61d145229ac5538b3b16b22bfc5be8b29278a0d4460a87f70ec627144e18651248e334c47d8cb90122358488d864f015e0ae46af8cbf2cbe2efa6b7c41713ee1d8c60a87f3138a47746688e8f16e930568d88b7c912f1a0c340867d0cb23864b45889692ff0b14340825d105a20ac33e84ed0d0619644f99631112e13b44f987f312fe2d04b1391dd0ec62176923885c92ff01a44bf8d6f0fe6272c08c8c2b138632e44e28cd3190e13b44f9947923ba1d8c923885d002a4ee4880897b182a1944327890f006a353c8cf968690bb21740484f9b85d21f8a6b7caff28e22ca244bce191d3a0054b138351277244046e9804b1282243c01a84c50fee0fe44e289cb1386334c5f28cb9067a353c3f289d70dfa0ae40fd95c6904b0e541c645798fe6270c65c89cb17ca04642628edb2236353c27d8bc50176044c3f285792c6912de2148b9c858b12dc416882510562e1c1628897165a0fac6b74f07847a1e343774d6f905a0974947860315a218bc3198a8502ce17f44ae81d1018e52949d891d91dea10741bf838506ba30f6a6c91311b7d225e25b82c504ba18bc3198bd9251e2a140c386030bfa25749d8939e896f35bc25b82c504ba20b431786332c6254bcaf88feb1d56175404b86192ae21a34225948b072a0c8478344b7905a20946b78b2d16060c3c4158415170e0fac12e806916ba2cfc5578a31058a170c317863302ce193c32884b712e257c42b384a51d5642042ea80970b12186409e889703e63e1c0c58e7900ea341c00d80af054e1f8c43082c710fe4cdc94580e327e20cfc20e88e1187a536244bc82d04ba209459f882b16ba35bc59682c50c66059c5c3864f0ca212dc03489712be2175430c862f02fe0694a45913d02764a2a25bcb03170e2e045578a7314622dccb5094df112e108441c90e9096d35be1d38825105a0974415806916ba2e045c38b7b0d4e2cfc5578a73058a18bc3198bd90a4e06040c38d6f12e258c45b996a1160620745d19637112e276c4ee85730f7a58944788deb133e4e7c0fc8d2d0e8a2c643cf828924f241725fcc44106ca0ca49cf91b70f7e1ef40c38470915f2df45af8b411a5e2e0a412c2c504ba18bc3198a85115e209494785fd0c06031c0e88f0912ba4ec4b12939f0ea244f47f548bb80a6056a412c8bb105a0b143178bf92be23fac75585d50c322094ab88ead1cea1b7ca7c4825905a22ec5fc82c50c5e3aac2c4847d210220ac12e80690c66059cab8841d1d5a20943f78a810fc60bfc3fb89c5139e23ec4278f191f363e8c5794f9ba726202422f4f199f9a2c12715d2351c56304a64ecb1b160a2cbc20f8c3e97f322ec162892b17f130fe8928fcc97f320b4415963104ba01a445d897f058a18bc29386330ea217642e880cf20aa0564a3c8bf91d6e1fdc4e28c8719a63c6461f4bf9a86a4f7c41382470f3232745fc4f1990123f1245dc25d105a01a416286330c5e060445d8d6f9fd65394b008d0719fb1ae411c86e891770b1431788af0c66061cb11818117b209744168069105658c445d85d9214e033c8da86b92202374c02590c0917720b44159631058a18bc4578633030e588c0c08bd9074e09742938f19273e) (ReplayFast.packedGroup 6 0xc2618487e2806312ac2ea87f7138a273c643884f2a1e1d8c40480310a250b3e61f8b8685930484036815f2be24baa0afc12100da1274255802d105620b40af90810f7e1ef431c8bd9030e3d2a0afc02d273e048403684ab091220b4415854b0c5e18cc5ec8eab2d46061c0c091c50276057c82a82c9083a0b3c5818b8716ba2b442e98b18859f50d43fa89c5138627346688bb319925814a8695491b26314458094d306723c0a164d60129ca0a4c197812107b20b3c164887482bf057c067943f182a2c0cb508b19061a5a6a60ac7f5138a3344669945d182927de2ff8dba92e3549c61e8ad090bb0a8c54845d383de0c346614515888a209a0afc1f30c1a057a036c02d1bae0482016c121005a1a0434180150a2a1efc825806d094e501497095fb02fe01d41838f670a25152e3928068818f2c0c5968e8916e501b63408683005a00540908515094e50140bf8075060e031c065816700ca20b441584ab20961efc36495fb00da144c3b183790a962c0c5968b871632107ca6f454b8fea288c4b889c48a2b00b40ce802d0a2a1a04341801502421cac00e801b00ca176407895651a0e152c3778073047d1456016819d0d0200b4341801500ca20b433e8121005a174c3408683002a20ac2ec80cf018203143f081cb1bbd019600e882b03124b84198844307b63d1c2a5402d8d061a044158121105a00b424484ab29d200b403286810d060484253849d01222a4caf883250cfa20b4a0294011ea6096c8ec8e34805b01943418681024220b432985152d16022c00b80452d12243c4a08c3700d2147c2d480751e0e00b242dc23d0ddd00b6340868306a2048433e93b9105a3acc32c885b1cea1fcc95789c3139a2ecc65c8cc9005914560328653024214549148d072821145603285d9019e04848b2867d1ea620b432c882b0c3a1454ab287e11cea096c24280908fc359fc6cc87f5138a27346438cc929a655ac7b58ec68a2b033c221832300da217428a838d07260d5417883d88a2b14545578b8116e62e1c5ae8b1915a254c42bf888c8a2b1fd44e289cd199225e4acb94d32ad63f4c2bf40658d061a044158121105a019424484ab29d20194a0281670242127404887bf09561224416882b0d0619f428a8f531eee1f844fb825b193a2cb45c396a120e5096e223825b06560e4a64eceb7193a1fd44e289c319a2321c47d8bb321aa0e1c5f68d932a9220247cf4f77a80a41543df81210d061a04415948d0302456c20d830710eb144c2ea451580ca5014090849d0122412c30695fb024218343df86830d0219f4415882d088652340c0829922b6106c8eb92b901120c1c12d87e3073e145496f40658d061a044158121105a0194759968b1ba6005c4d780452d1221d44bd872b0a3e16a42a58637226a47ca43ac01722021a843b2921b12c90196340812110ea1cac91490cf0dd635547bb860d0bb2415431b80650a953a265bd929115d5057e1cf815e9c9706844218dd11c953056a0e957c942b422454348758d0219f44158121105a17448f988750bb218340679231034e18dc2a584850902285460a8b03165a2e1cb508e88982b51e460a87ef06161fdc4e28c872a1e20243b28ce515f9285631b85270bb2033c09085d10c1a1efc416882b0886304450a8cf1061609ec17893c91f325a84b4d4f998fea27144e68cd310d63324abe956b29a61d943a24f67859e0b347064d299eb6024226fc6810d0600543e484de94d3360456045179b022b3226fc1210d762f3406285d50a0e145c3884387870e2bf20c5c07509be062a284c6830d021aec3e09589269629a428489f6973b2dd467a8b7c89db13b4994801494bb20b40c38d292c6d0b1675b82c51d8e47acab5402d8ba2176430680cf247a36547cc802d0b7611d452e84cd03ca2e7274cce991b332cb458c8b5d1b322b4274cc7f3139a33247639471058939c6ab894d1089530fe61f8b049c5701c429d808f0315375e8528f269adf11140c391b69a534ee491e8471199707bc3fb8ccb005930ae35987ee982b2c04a388b2a942b342450a4bff9b322c625eac57125852a4e961948c942b17442ec860d20aa59ea4fbc7831a5127762408f7c934b2cbcb288b0493072e0c3508b7492ff135c2434379888e0de21c3cb13070e3a624b8cc872a1d241e028851e90eb01c425391f290bb1fbc3c1c6bd0d7e02422e9c0ed0af318342e942c595f22af4a988af0854b343455f425d89da4ca4b1b412182420b1412e882d0f6201a42bc87d5054a1ad43bc86d910961e0c374875b295218cc43a89fc8fab02f431786330a7e05ec79c8f66854b15e409082a48af309744168069058a04843d888ad09da4e7c039877f2bfe16ac3f187ed05920b1c4139373284913b63e3854517fe1f5226fc7872bf905063b1875c824320b416286810f62097403481211d662dec6e18b2d10562e1c33e86830cb20504b18848909be105c92389b706c61ad472443639fd612c43ae856b1f3505060348b7b167e2d742628b2d09da2c0c1b18489165a2c0c1f58b7b167e01a426f857911ce245c4ee814109f624d4668885d0d6a38aa42ec4891bad15e65ea811909f616743f182e91bae1ad43ad44df8ec61de4a4a8b7317aa3a3a1b1c30f167e2d742628aaf14e628c44f9897116e61a7c6ee885d0ec60d8ca4a8bd511b10d8e3b18f39292a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4009854b1a72570c00e8065046e0984223832d27e108de16787bf1d6e0e1c11b864b073f20ac5ba4237873e08dc5c08b0102be2ba211bc6a1046d0e7e5ae938115f108de2d68237123e319c58c43879d6e0b3c5968b2b16462c9c350936686f32cb4a328e4d1645004e016867d0d061a0454c8013059e20acaa287f72bbe27144e185ad190e52244c189a4834b014c33e802d0c261a0c34092df03e606940d58071274218dcaf38f4e85a32c7c7c686a1108d0b3e5a78b2116922bdc56f815f87ca4142009c4431056004c19482611d1a1af49f8401384fe0e7c0af864b0025057e029861325be07cc0d281ab035a4e840af83da84ff2d3c5a68b4915ee2d443b28d50846f107c6ee87eb097223dc6a08718844f16ec3f484b7254508961138d8a83970c840e5415f81923d3a090c6b30e424d4426b93fc818f031c61d8b9904fe4102063c4cd24f2044461d8b9910ee0894820404b9d262c32018c47f096500b6016804b0f621f540638ba90242057ca00923d1fd2005c05e882d2c6e3c240228c4d277220ac6e98941006a243c2a5823703de1fdc4e289cf190e213c018932b246a1944881864f26060b1641c842121d100c6090815f280200b402587b10faa031c7f48ba9002e02f47848045189a18cc89388ad03022974067803082bf00b45d480c700961ec43ea91011056374c41696370c66059c3fb89c511f6057c9958ea128dd057e0168ba9105a031c02587b10faa04842a5935d284a209a063c04b005a1ec470c80950242449c05e8633294a031c3a885d502be05fc69440c7805a386404a804b0c66529409082c5018e0b262ff85d4858b012c3198167005a02f43d88da91c320254090882b105a2cb45c38b19083e13b44b840c78242031c416882b009618cc01680bd0f6236a42a582a11c3212ac2448095294a059c89384ed0baa1fd40af89c5138605fc6688bb301220e1c92387631d1e225a150c09501324ffc35d94cc818f00b470c80950ea2012e34186810cfa196441681210a9600b43d8882b0096031c759968b26ba3c246e980172d123df411b923d01f21834649815c846f005cb44935d06a207bc3fb89c5139a273c6688979109e1a6c2ce851f237a1224255897b1d1e1d8c4048f9d0a25031e341804b024250040fa882d0cfa00b470c82d30cb2152c89387b10e6620ac278861d1eb6031c24484ab093a0244057832701e6392426f85d50d3a057c0c882cf02fe0f8c31b80cd0e9a041428982ff046e28c45398b73170e2d745688b7b15d6360448a8919130a25844bc91110bda1334aab42378fee27144e589cd139e334464388fb17ca25e44278fd314d2145c422819d05425a3c6648a0118a20ae43b78d5f10c232fc49f8cc91402119cb2f81ef10762b1c2dc823685433604569419d9d1e48d45ba415f9e7201d41838512818f3d6c70c867d024217640ce91e92aca570c4ee404b818e04840af849d09561224416882b0d061a0433e854b005a1ec4759910126ba00546e9801727720d444bd804b121e00d44a087f70d3e2fb462889c50ede1dc41149113123d031e41582a1082a04840af849d09561a0c33e802d105a0b2427681f5058a2cb45ae82d1059e26dc28492470ec6031a168c121093a13b44168ad1224e1ec479c8075248e144cabc80910baa1fb406780c106f22ffa162c683024200b40af849d09da07d441582a1082a0b24255867d105a0b44167850901221b0c8a082c485a320b433e8121005a1a0c0af849d09da20ac15084150956122489387b11e7201d49238513052255e404885d505a21a743f680cf0182087c1bc8c512cfd13b636496612cb20242164d1270fba0c1c9238075012259840fa82ce854304840af849d0956122434186810cfa1964416854b005a1ec4399882b0c3a370c70c8e9d09da4b9c150847126ba374c9dc8351121e00d44a087f90d3e012c1fc89c3139a2fb46728eef19721dbc3b881a121c608a46af893f177e16d411bc4cb0a69057e0af882d0d061a0411b8eb3220251c499542379056057c20a8683024200b4893823705923ce403a9247052255e416886b504850b1620a87f3138a27346438cd319920b1406781b10c5a560c3b1950f2a6d0b3e0bf910c859300b4164815f0cfa20b42ec80cf2aca03c42a3809122823a62164d0a5024108de3ee8307248e105c03a809101e217620afc6830d02196441681210a9600b46e18e191d3a13b4b459689008a1fdc28f8521139a167430689791ad248f2036c14d14fd00c6090882d06464b0c5fc9285080a35bc1ae8237031207cc1d1803f00824792016c031005a20b4090854b0c5e18cc03684ab1d56025c04c815f2be20b24ab88e030896522c8ec83211cea08441b042c9abe204843178eab0b1e026484084ab1ce2372c9af957106420df4524415f905a00c4090802d0c5e01b484084a706465394b00939f258608dc9b9406d80620484a00802d0c6618bc416854b1056067432985d921a6033c053806d0f6e1efc3de8a5d1256057c85386b90d6e38ac96c415f8fc20c8473a8393090a085c362406d805a4f54016803102425004317882d0a9601b42d3858f120d01b69cf8633030e1764067812121a650044168827088648f4b1b93b919964aba018c06d005a54d4036815f2be220ac090882d005a18cc0b382c92ae21074167803112e1) (ReplayFast.packedGroup 6 0x3a8a009c82d005a19f441595df005a19f402580131c3202143f9802d0cb219f40098e1900960214415861d044200ccae094cb138a272c4e189cd139e0e1c6688c5f192e32e44bc884f007a12e426684cb20e2041412d8fd3193e111c0d2864d0c96041439980c706422f84576839316ea091c32489f520620eb2063c36505a62c14824906f1d4500ce30e802d0cb219f40098e19010a0884169868314322a5c52d8b4516962d4459083eb0fe600cc4e289cb139a133426584c519a2321c6698c9717ca25e432892350c9e1d8c20b9247137a02bc0638af717c22b7c5a492111425031e1f5830f19ca304c15c8e4a806700b40098e190cfa2d1422386830cb21fcc4e589c3018e2f9465c87630bce491c3f284172b9200ca110c733044a577ca6595c1090e00f426684cb0fe627144e189cd18be2ecc4bc8c9f1fa60882112cb4516a22c8458683eb2b221fdc18a92a1138a270c4e78c8711f62ecc65c884f07e60eec1de8faf040643240da42218a3a54920e5c05128f506962d687f3138632e405790e30122008c24489f2806717b401986fc809700b441594a30026069425c882b0cfa196401684870095069635d87c90d0219f48228f830705012e41586bb0f923864340867d005a2d4459083eb0fee275c4e18763176655e43ad804b24d20bc44fc84e6818f27141c38c8716a248d4590404b8d761f2468b912f048e2c34ac88fae802720b433e802d002620acaef4013802619f4016804b010a196430e882b018e06943f989c5138627341c38cb912f257048388fd32cc6317c64f85ad0d4e247c32580b9061604141698b2f02020c6c2238c3b071a04341ca8ad2834b286454b8a5b169a51a45a58b2116a21fdc090c3eb138a270c64388fb1972194491a876d0ed6357c090891f0bce0c7418d8220824332fc3f485bb0b6a0a1cab040c7805a20ac009867d0096021432c81210b5a1fdc032c9c32b82598c353864b1349012e016882b294600b4415867d2bbe00b4415804b09e2004c03486590c3a019406387f308860c8c0d285ad286a27144e589c3139a334462f8c97197225e464f8ba120e241d47e981cb2b7e3f4c2bf944083970414a1a82d317062df45ba864d099a36740e58b1b071a0e4c5768395048e27d46e88ad2839713340888113173230ec41c87690449069654b8b4d28d22d445a487f30afe2712063c1cb0d061a049148d55284e2a4c96240658fee00b432c8013105604843258013105600b432c8121138a317c64f89c319722e842d69075139a25e47e99071020a12e45d98cd1009613c41698b83160a2df4353864d099a132c1138b75046e019458d811102262fa406340658d020694221832904b601941c9809105e2127cb1f83e0846f132c2668313062230ec5df81e71292192496e42279b3a36440308839129a2e642d1958a8243286454b8a5b169a51a45a58af716a20fe43fb89d7138a270c4e7876d0ed6334c65c884f0ca2210c4328d5f1102235c09088cf0bce0c4c188822189962efa090c7e90b7616d419e833f0442038c0f78f72809700b433e882b2bbe187401686590cfa004c415804b010a04842d687f3138632e4b248d4f2b81048650c8a97168a2d345a58b2116662d441f58edb098a1fcc4e289c3190e23ec65c8bc50ca2202cacc87390eda1fa41e091332125012e009867d0cb200b4221804b10560484a5041a580ca48a2090c02d1056004c32c867d0886012cb2495df2bba1fdc6e384b480972d3c50c8a97168a2d34a348b4b16663b6c26287f7020a272c4e18be5176632e45e286fd1a9e446c3ce8247044e012a009c02d0cfa1efc34186810cb2004c38e86b31a724d44389882b0972091c13081a50242570c0328379082a2d3c57b8b0d2b221fdc5da9236834b19f4009871d0f7e1acc3898261005a1a04341882b26a212e432c94bf046e1fbc63b8323069206940188415870e1fd4a50403180622c8211bc6810cfa1a0c009871d0d664d44a5f8d39202100c6aa38b50802700b433e8659002620ac018854b1a72570c0e58415056e52843df823704c230dc25c84878fee0e1e4e18cb91742577a11bc23709723e0c34e83870fe604044e1423785d22d6c591823716bd0ba65d88ba083971efc22181891a1232c417492c30b521f8c2b492e08063004c415802d0cfa196401881ca882b2dcc5ba83878fe63224a4441cb856e52843f989c51386321c65c95df291241c44c181050396040215bcb4f169a2c845a48b51046f0fac79e4031802600b433e8443105608dc13081cb135a0e540538cb107c60b3c8e9802d0cfa110c415823704c226b400981cb072a029c65883e3059e1efc963912f00621a043418a9929420adcaef42cf969e2d345a48f3d16a108de221882b0cfa004c0168659046e474c415867d005a577c01686590cfa004c3408443105608dc3418a990f7e0e1c16794bf00624d421c3c02d0cb219f40098681088620ac11b868315321efc3ec8089059f528415bc5ad064619643f989c51386321c65c90711742041425c82b70312033465880cf07c6008c24993aa856f1e0c048871b090e0bc431683e0846f2d3c50c8a9714b62d145a68b4916662b7c5a88b0d0fee1a843b289c5138627344eb8d8b19a232e432883e3056e088c46c911b1962424c2e481670b6a438c088831910cd004e340867d0cb2)) (q (ReplayFast.packedGroup 6 0xf02011c02d1056528c090864b0fee008c009861d105600b409082b716be040459782ed0f7a209c20e857317062df42d69457138a019462f86490c9a067419d84890b9a033c73a86df0c5e53e42c7858929ae185c9d7433b9cea46d4319862f02fe14dc683885b00e906762d686a7138a247c18d831d138659446438cd114ee28d45598b750a6a0cec0ce8c510ed24f0219dc9c510d6123419d800d129a147a19dc48d001a20dc4a28b990aaa0a143cf8bf285db1fdc00980c7105600b40118121056e2d7c0808dd30892209c3eb87990b5a2df45c19457139601945f283210a12185c1768eab0c6a0e4c123946a85db2e0c5be86a7115e309428d42b7805a20acaef81210c960ada162c6bf14910ade090882b0202008c01680c700261edc15b8827083a11246e987f7138a23ec16286b31cee59e40b38f18858b00b415b80c700261edc41384491ba61fdc4e7884f138a317c66889c3139615cc20e8b83165e29dc51a8ab30b5a260c5ba9367061e0c7418d86490c9a2bb443c90411abe21849a1887f091a3d942e6876301c223b417f83010fc62e642ce8516856f2e0c5978a77146a2acc2d687f3138a272c4e18c5f02321c9438e964913062dd45768847123e5944324849310f20c74ac785cd10c2172443f884100920382090c82b0202008c016861d14322a5c52d8b4516a22d3459082b7169651a4327865107d61fdc4eb81210eda0b1495542b7805a031c00987b7104e1124b0f82ed056e1acc9938ba685db1c7415b410180460d940638013273e1ef4b378470804700b4415861d0202008caef81fb2b82192c17641fb964256440fd42ed96a22cbc5c1851d1635008e016882b2bbe00b4415952510560404176864b17062df41b586a70fee270c65c85ad070e121c55984ed138a317c64f89cf109e272c5f2886b074e004c30e944b1732230c490833b083a152c01190410aaa2f64b128d2703f21d1460282ad08bd152e3fb89cf109e49144e18cb9090e16b41c389cb17ca512c5cc887d0d4e1fdc4e28c5f193e270c65c85ad26ce1c5418b830d1876507a1b5c0c72cde374a19dc7bd104d0bb60168b4b28d200b45a68b0d0fee272c5f2944b06d50406016882b0026187417687b7104e10740fd864b165e2c6c18a87f7138604045d98d4309650bb6016882b2bbe00b4415854b070656fc01687f313862ecc2a580130f6e209c222841d018e0bb438e937b09664d74972864b0675100e3598e268677091c3598b1b246e2c14b27826285db004c3db8827088a0e9c063864b0fe6271462f8c9f139e213c4e18cb9176633442d6841d1566260c58d8b751ba60e1c6ce8573248a15fc6288f6500460ae48208843173224141768f1708be0cec20142ed90ca22ac18b830d05da08ca2bfcdd309262d049ad93610d7e098a2a5c0130f6e209c20e802d16a22c344c387f7254227144e18cd110d62ecc65c854b0f6e00b435984b3048e48dc7138af68a9715cc0168b4d16a2296c54b8a190c3a2d2416787650d423d941fd864f17b2589441c80611abe07e44a285b50aaa0e1c5fd916b0e8914d63f989c519a236744e7884f13962f9443c924500c2253428f940b2105147e4e18cb90cce145c25a85a285830b04151451d8d4e1462243c4cd090d142619085088a2f27344bc89c31972199c83881b70d351426092882489db00f401c929314bd137e647880e896f21a45df8111144d121e3318ba0870700f401c939714bd0bb68368d9f0602117a16ac493108e008c10f80cf23c10a86249802284d70c349b34245967e124c5b940c7905a031c0d2c02d1056528a063c7f3138a321c0098383105600b40d287c9018e577c77a824528ae0bb404a809904d60a8491a8763248e310c3f18487220a36f462942a18f923bd41228da92a6d09ae01694ca848b1aec15087d9290906963fb8383105600b400987bf1b520694a9b8dfb0706004c0d287bf005a031c41595df1dea36a420e94cb138a54dc47d8315210907ee50c8a9716a22c845a68b0d07d61fdc18a89c513864a844eb88fb17661dac3b683bd05aa0dc20d2c02d0026031c1c1882b2bbe1efc77a82f7083a36a404c81a528a218cc6268167097213742598245096e1fcc4e289cb1386273c64388fb02322ecc42794892c9229dc58d8b751f9a260c2498315044e211c48f84ff254a07ec135920a896f192c59744b38d663872243c0bd01210fce5db8ae8818f00b441594a3018e00b441580130c3a0e0c1f987bf1b52570432585ad0bba0b4c5598a3514ee2cbc58d8315083e1fdc4e289c3139e23ec5d98cb9109e3b0c1b88387248a094c0888c3b090e198c20ac86910c6192444e8d5f21f2089a1f9c5dd14322a5c52d8b4b16a22c843df8da92b221fdc1f592ab044a1a9c09043b993621eb21c1c01310390dae58687f7138632e45d989cb17ca271454b8a190706247c18b8319070e30ec92c836b0df90e1e333925087072c34a5c954e818f00b441585dd0132004c92b931b0f9a111c17b81a5018e0e0c08094a68707495c17b80990d760a844fc8382820327144e18c872912260c080424596a22c8458683eb0fee0c5416789c50d76263211bc2110489089e1f3845f05520ee2110c1a307ce20e20d2c6bd26621c6a063c6b326f9012e38f86b326a1004e34186810026005cb458015005a20ac89640338072) (ReplayFast.packedGroup 6 0x185402986e7010a07c468343a9893e1f441d44907893e241c271849f120e11ec4d24931936e2c6c4988b5e936f192c01849af96be18fc5aa49078e46241a4d2c723093e25c4416882f0d661b9c48387d10966098c7af93310ea5261e33e8eea92e3127c3598723284e2ac4252865300e924c65698b512a7616b4a47492ba9363eba483c6b3240a04ca383cad31b822cba025c1330f72012a24fc7230d663924a7543a98f5e1acc39186e721021eec3dc942708f6127c25180190e2e014c03a82631a260e5c19083a9120e1c1c4e0813103b63262483c125120d07c609281f1120f03d40ad47078e0e127c30a4905904a344404b933a839346dc71183da835b06b40e481f2915f34fc215964113d1225e69f8af090eb207c99d47ada6ee1eb41ed486795e22afc8a58b0890b7122495b48258c0245f4603481f812e076440ecd1123311fae1868b77171623941fc833d045e2bba3f0c23d00e91f561058ff08f9b1e24a0847ad8662445a3c6c21f06891e0e2e1860f237231b2261c4bf09862e6a3a9d0fd0c691d4631d8b508a23144402946e199a6247c8ce834506261b265df83f71abd1abe357891e82df0fe40b746ada0a60d6a348c1d90d051a2e43989310b5a41c42f38ea30012134231ac63516a11a0e34580130d211a063f98b868cfb16bc2d68b548c6b18ec5b5462d8602108447645df86264c5a2e9c6b30e421b9a2aac21f2c9a1a74368454181f62f1c2a0854b81f617522a0c55501f601c42a58b1d072e0d742a0800f0b272db431f8b8a8a97164cb428ad50b8631b408781ef0aaa2d0c037807115de01240a6888b1766368c5988d2b285e4b122a0c5550ca61b842e18c6d2d0a2b5407d835f0dca152c2a045938aaa03ec0388f951716003c400835c8aab03ec9ce84a50bb115068ae8b7f00de15042c99685072e155456a459381f64fec2bfc6df0bb1155658e8b7f1686150434e8e9515dd152e39486b30a961b9c37484a5047639244da454b8e521e245c5854b0dca194a2a5c0fb00e231dc94284a516624e7495f83972a662c722a0cb43098a1b9c3748489095a1294577823b00ea4e744da80fb2d0a2b540f7804909fe24cc49e8cb9112a28cc0a68b6d020a591a29bc7e51d2914d609193a88a3f2d4c5b08c6d256e1b84402451dacea145e5a9863b16d914560678515029245a494b451596da48040798e2719f21af44da450f8fa2203a284c013164913b62158201096f23c48904479903e20840ee40db8026036c3708371a56e00420dbc1b9036e0dc2238c6ad123d10565a9903316ed0fb61228b4e813b4ffc223809c87831dac3b688608677006400a8017135d09fe10f8de2844b247c66b836e834b0f8c14383ba802720b4009419d91ca3842042c019180100b624084e680474efc7184013834a008c0098085267e3bd4112802d07823134b1683850fdd031e3c687e2805b031c0098023010a08947a2827f28ae00b4729938f189a56740948589120e067213fc0970b2614dcace42258026008c0428225018f021400980c70f7a4e7a063c023018e021413f87bd1de909fe00992c1285e1504b1c41338d661c7438840c7810a2ea404287bd0046004c19d85f5189a021404b80c72a5a04cc0a98157105600b477a841d2c4a0cbc3f7821106be09fc32595e48783004c9c740c7805a008c0098e53010a025c06384e50f962e7c70a96388677004c9c78084844b4cfc7568ef483f758f4586419d805a186c94740858046004c063819d010a477c15b4185824e4902042c013018e008c0ce808523be3bd411294570fa207ec0988c4d0bee0cec1e084d50a0e18cc9f586ef030a519c1c9433b8046004c063819d03f604c462684b923be3bd4112802d10561e6419d41fb8c3a00b44158225010a59a40fd43c1945e3444373433bab8250d478542ed86ca3d02112c0230026031c0ce91df2d31067600a9442810b008c063801317b259bca21402380462ea4011819d002600b4112808527fe02f420e87c10d762cb4063809d16320c544158b87131a0bb44778d44844b008c0098f450026031c0118225005a20ac15b84491cf9089630e802d00461ccc0ce882b0676577c11295c086d70c54a414225844a532c2d687f7138a270c4e78c5f11f62ecc65c884f193e54942768487070e0c5420f8ec3141649141b88255082908965a88225164256441f592aa867700b4415819d0046031c00993ff0f821aec20e80bd05da1c4c12394cb0fee270c5d98faf2a490bb635d87c10e4a1f64273875b1a2e09761098262813b4ffc3e086bb089202720cec023018e09740118ba905da1114016819d018e39f2176c01300460ade3d88826833b008c0638013056e2ea40ce93b9088a4a1c41393b91d0a061c5228bf1011e1d4c68442b786ca110419492871e2a11c429f9542833b004c011819d0d6a2fc20cec02305da1f1c3cc82b70026031c0ce87f3138a272c4e18be519720cec222836b06a10cee00980c7033a0cec745836b8a1e317c64f85ad255e005400c801712f6121c1c389410d3e11e4976433b9d160d42176c0130046209c00993412add0ade0638013005a0adc3e389871d16587a15bc013018e00b428a8ba92c3d06769ff87c10d76111404e85452b76177c9b54121a8d62e0a080c8611abe20ec25b8111231901965df883b1abe226c14083ed02e6))) (q (q (ReplayFast.packedGroup 6 0x2e9e0258011154220bc3218dd2947b1c8c82240ab905a02ac9e58a3d247a07bc784808b183244041b28019002e005441788011ba63e049dc800512a24aec1c9841d19de3ffc9eb4a3d873220b405549b982de4402055c019002e00546348329015505be215830d02dd231e416868e8ab301bc14b934688e316e4238434b918e4ee2018c34b0ea64804929803100210d2e2ac90c3069617524dad455219e209244fc5f50bf219fc33d895d1e12351c608455996fa02fc3008ad316362e2c5768251113e2c141ce8559100a23cc3978729192e2d045ba80492189227e05f8601113e26e435a89b493732df45c58b830d4e28f244fcb7d16ea227c5d383231eaa26e25d3caed1636094469d81030cb223cc8cc8be520c526e6300913f181226e21a5c34b01e60e721a5c34b0d7a1afc4dc434b873a0d2c3f740bf817e2d7a5cbd2a5165e0c5458d4123824e048ca6e8040958b17cc0ec9350889b10742264abb8d6648147f74a9fa11a42bc09393c292632c8c49888f11e8529d6296879d0e81293654f8013156d27ee332865b163a004c58849b59c921a348638f80931b180495b85d5104a241499d867f0be925a68d491f8852b2c745988315052924e648380130c2923b65c5865f16d502fe56980bf16350a564db8b1d17162d8456a8bd31661010ea8289e913ce27bc447886b109e572c0218bfb1596443c593404395a62bb45cb8b40804300841cb8085052a293402196771ce91c1e6c38ac8808700841cb8085052a29343918d130c024c2419081352af60e3c3dc825f008613847a64295804220bc4168723010a0a543a9967506420e5c68995e302a60e3c64c870704c252b2383c7532cea0c841cb838f193209847668632852b00841cb882f0ea659d441683210e46344c0428707052a17c433f908f071d1c1e0108397064220bc3a9967518350a5619083971ebe3b348cd8c9904be446400e8f52817f2e2ca1e80be81cf199405fc707196d0086416898d105e1c8c01090c3073602fc5698aed1636039c14a478398ae4b6a14acb8b03de10aca1e8b5f194e043c6778911111627a4232814d11e209b41ba40bf8042430c1cd863f052a02fc7d88b6d16222d5456481f110321c1e4f488f112c2080205fc98d00421944327863f052a02fc86185d50ba203cc1a5849d0e0e50ac28ad48b296a023ca7294c2817f430c1cd87230b860ccc05f85d50ba20d1c07983a10e0e52d4a7295f087431af45624347864a50aa05fcb6d162202fc5aa4295931a008439180e7937e4aa475a80f328563e02010c98d105e183c300860b00420a5449c860b0c1e170c0738b1d15de31b456a8b430f0607bc024814d11162ecc6d18b310a2a0d1a073ce0d0c02183c37880e7161e2afc9fa8665292e389c58440e78c9e194430586010c1e170c199842b017e2a6c52f8a1d15c2435c59a804901ce1a4c3348969122a0e8447683011f4d25a602481ef111e23c449b814d185e140482d902f020e11ac7e140e783de2064a4b89e91646223c19195b5029d02fe2158cb70cca27a44f689ef111e23c44b08979109e28047e982011576290c5618c2f0742446c4308d5f10fe20ec2da80e70632044486480be84033c44100493995a62bb458d8b8b287a2d7c5a0842b03de01240878ca71de50a564c686010c161c8c4178085052a007c35e920708f627ea14ac2950d761afc12080730962176407989b91eb24b6453a42959fe236d410582c7059a3b5c9034021931a182c30080850e4620040108357069a0b2c52482c51b6a007c7f84021931a02144008a4d07c618043078723105e2e9c067829517521af435f93f5127226d401089690eca10acaed4ba98e4626344008085149a2e9c1a787ee852b0a545c54ba786be4fec19285d9240e11eca754ac588f6481a4c6c82d105e00c601887528e0f1c8c82286bb1eb6392402240318e4659d44db808500624b5ca658707111e23c449b8ba71bf62b1418a891307d6321c7e486bb0f5e26325d3c723010a00c496b8ad315da2c6c5a88b8b03de3fd40828c172c920ea402484ff0a06053c25c86930b8e41144c1827c8e0f26dc48a89e9158a2c6c5a88b8b15a62bb43168a77146a2acc3838f2b07ce32cc8414ac58c96539c562403180622e7eb3a8a99905e1d4a4eecd3f161d00c6417808515322774b38803122de00c44db95df2902199467789e912c23654a924a99936e448c4179503130e1874a32907b14ba1fa4a608b452a2e2d241f585bb0cca27a44f389ef2056575447888fb109e1d943b88651185e06d41de49dd810a1c8c41794912bbe26dc3328cef13d2279c4b08c870bce12e482289dd2912260c13e8b2e952719946994a5da12e004c4c349dd93ba4b4c58d4a2787be0f640e9928093e72c345a28b531a022d1c5038c29102d261e4c3867d168927765868b13162e2c2c58d897109263dba4dbd0952936527a4d2cb2727ee2cba4b8cf97163524c67d794fb06e9241e7bc8b8a8c2b2d8c5b5876516cd127e53e8b5487532d042498b7483e310ac5884085810a08ec82c81f10fa204ca14acb1b085650f4687956a83e312e4042823b20b21e24391909d07360e5c3598c03105a20043e884b3048e07c414a80fb1d6907c62a586b3292224c46bb8752810b1acc391849f003a25c44838d13072e0ea47f784b3253e138c23d84e104c2) (ReplayFast.packedGroup 6 0x2f063048b9309ca40840ed845117ee0cac1968bc09b8f53342cb964307124eda6e1d3db0be63b72670c1db29992636008968500262b545a18805105e2e2c5c2898d064207bc57787290fb201245bb808911424bd42eb4bc78ba21754a0284a719c126360098b4316fe0044b428ad5163a2bbc5e3898d16c136f600981ef15de20bc5c58b85225600441908397114222346dd917f0092053c06795e29b77182c6344da39df62a9432c84b9233136662158b0699d72af40738af893f727ec5874631960e241c5d141278c12049c3184193832633aa193c325064d365689c86829b27138c7a64d87835e0b2c1ab84128f930f7c60882a28f8f1f1c3e48014864f0c8419393db240d35de06a8ada9adf13147328d4e9ad30e341c58f53003609926aacb59270e2d6a6a8c10d157135165b085b716d9350e4798be5192e23bc668869f04a236b411790c509ea312266eca3719ba452a694cd290d4200145954d4195b60c3c56b4d3b884a2c9269cd29915f134ce5748add288e2b82066c0cd011d219e4338b1c9a5342d457e45998e321c4410b826282572cc41878b06808304ac02041938c0a1c9c26e81930b322fa2692c72b1aa9348e574876515c91b260178a3b0d920d12687c66f1ef5342657c8fbf0cca004c58344a389461bb2680c6b31c7133de1928327011d335e07a839506b903be077808e99971414a104cc3a7b21a0a653c5990d051f863f0835a993b1ad43bc8ffa8c8b1914608821906630cc40474c9586662ddc636c6b5227e34ac8088331094a023a634c72f100903960a6814f01620392626c5970e2e3fc4a5f90ba8f671ecc3da80148dc308bc34f8cd119a638043688a3b0682158424687e90dc1135626a8b928a67025c2994c3d86460f7a2a4c31523823eba28ac315061a2cbc2038b0485f70c8c17d8bcd0a290bee1918099053a30441ec843d05f6257461e836106ba44fc3f78c4d04820b34360860100e63eb4b3a8548989b0264191913f0fde17e412082cd0d82325403985491f5930f61918c11053a0f6421e895d0886030c07f86011eaa301c89f94b48a2b0c8c28a835b06ba414c1ec83df03a630f400a451586460e5c6349053053e0d843f786c1011e561c06183db189a00540ed85150125313604b8c4d08a531a61ec83df182a074c4ae8015189b1a1461fc8010bed30f606181a701fe0634300867b220e4cf261bcfc71a7d29f62f385eb0cb629f2612c3550ba9306e21e928c982f1394b2191988a3f147c7ca4c1587be0f640e984529813111422180148d0f1a1c00a40f181e2023a5ffc30d1be52fee05e8bd997b2023a2b7cb7f163a2bbcac98b3082a70c841cb92cb012a075c132919a8183427419094c50ade4b2c0a980c12b0e348caca8bf9894a1baa2b7c6b318ee1ba42b792be97e30a7cb2b44338f4e10cc40b451b8d5240721ebc4d7093a146a149c07305264b0c1eb4be98bf22b142fa4bdb8dd21b9c11e84ad00e90b36166824097a7590c9a847498d7615a497b874897834f6c38d8093011925062fe85f709ba186a049c1db1d6102462db8940811f023c049809100291d263a4871082f705ec31b4bb58f761ee400a4ba98cde2daa5d3c4db1f052e3e35d9180937b1aec7c449bb98ca3d8a4dccb23062a2c3a4bdc395201925963db90ae92ab31947b449518416098a4a7d2991852281a4a0c66f1a4a4a620cfc229000e00bc19e819f1fad243e41b90a908d6173246ec03900764c9452748c7902a0b9c40c46b18cde399a355c4490029184624e85d08a67026422945158bee1814517436d872e0d721a8c63b16a50d2e40085d4867717442ea856f19c1062e35b87ee802b00540c593ca82cb00540b293ca857b1fa43f28df110262eda0c5c82b1ba6059600989548117270c5d9825113962f9437d87e706e60dbc0e186a90dfe3db465c8c9706da043c0888c3b177e2f0471d40198b6e19bc7e785e708e614ca00bce590e31005601a96370fee270c62b881102ca568400c8017002a3c240458d3f103226ec95d8d8282cb006400b80150cb219941a540ab8d4e4922022c8171ffe49ea01fca070cde400a01ac019002e005401a91cd067500d600b8019002a011401f81652c4e1cbc05592af0d060af4305882d0a424f2c22984a706a2253c28a8019002e00544a0890f006a18cc2ea81a7019e52940c591931372374a1a8c019002e005431f91fe857b02ac95793b9002e006400a81652c4e26f41a88611247a0af49e5801319ed0d4600b8019002a26f4022803f02ca589c3978ba71b9d0cee0b29627002e006400a80451e12305c3028011118e17ea15ec10f247242aa0b2c019002e00544b28ba9176a48f43078015002e00648e693b9008a05944bd804b06a2131439480ab255e20b49e5842b04a20cec15e8dad12a2265c47b923722022e3c2568bda867709442628019002e00544a0890f006a1a743f287e70d561a9c3549225067623cc47a8779192e2f9446f86e90dfe17ac93b821f0d6223725dac017003200545d491cd176a4ee25e3ce950fca47220b2c015002e00645d491cd2772059491e8bb5905a4f2c05580e7255d13b618684ec82cb1b1c41693cb175202ac9578019002e00543078f81277220bc6e98cb7002a005c00c8ba90c1e3e0441693cb01564abc01f954b02ca49f48804ba9802e006400a882f2259)) (q (ReplayFast.packedGroup 6 0x4a2251fc4930fca31446ac8231045240ec7ea49ff8856448233ac67525f124c61cc8a3e8ad303cc3f744b78d76383209ac39706420e2c60c81d7253902f60eb8134809f3d6c047404392622c84027882f00422cbc31f8b250026010c25b8601017912de0218b09105e2cbc31f8b2500262cc44988b21009e00845798a11151e294c25b85d4817b2c8c5848b3115e620bc5978a11151e294c30784ed1581010e4178b2f0c7e2c9402780210e4624c459080430c023ad495b845122b251641308b8f2be1010e4988b21009e20bc597863f164a004c5988021008620bc59789311642013c0108af30d3a1acc35d8b2716561d947c68ba31d42276c30589850ba212243694043ad2220bc39187ef017a03cc5e9806f13fe15a4293847d09022f242ec85d10e22033c07b860b0f32010a5e9d5d908fa1e5e2ec85d10c1e4c422b4c7ef01e65a444ff847d0ad240443cb49ffa27258ec317847b17a502f670680bd0a8e590c6ca49b5841608fa498c5c32cd91426335958a822733dc3f7404f9d62013c08989310a120e5c19087291a2620b4744450995e624c458f8adb105e2cbc4ff89b50c1e18045608b230c7e388428449b5905e2cbc4ff8af302261ca456d8b2912622c7c0278a11151e294c416880516620e64560804903de26d46cd81f91c422c8c2e88825091204140a6888d1122223c66981192242462499c9295085e10b45cd4e2183de2ca45088a8f14a6131433291ef13aa25cc48886510c9e49ac230842f060d366e58f8adb00922ca4027811314222a3c5299011091212946858b23098a199471084fe9a1704bc41249b5963e2ca434e86b50d721adc62a8e5b164604bca074931a2ba044a027c82d15b62c247598af3136e2cc40898729165209444da860b13ca12ac027839b28aa14844988b2b0972342c66349b595b62c247598af3136e2cc4594825102262c7cb428ac1126201240f786011a164b344da81051b360dd2759c82f165e2ca456d8b0904a22cc45848a11151e294c4db82669d1318045918b310cca2ca458f84c5022601ac6958b2a80d73bec4f489611bd617b40358cc69ad31adc047430797464f5c981842d1785044e7448d69060e2c9c56d8ef516522c241288b23166219945088a8f11e237aca798eb3185e044c0888c3b19e53bd65988307164619946b495f49aa325846f585e70bda33cc05d8d509ad30c1c591882f165e2ca45988eb1164e1a7c5088a8f14a635a4307860b15822c7c33284c51cb6458c3d38ef312c237ac2f385ed223633cc05d810d15722b6a779c9db1d7e3b1e4f49307212535a656d882f1ad23b1a72bcd3d1cae39226b4cb291d622cc41838b23105e2cbc7799685072e0c846898d4b1ebe3b346b44ef3964e271c5088a8f14a62bcc7c689ff049a1dbc50b88e525623bae7078344942f19944f48651142e4c144638bc2860f20bc1838ec7964a3b0e31f8b2e9d672ca45848251166226dc75943079d622c9c5988b29060e2c2456d82510c0226dc6858cf3097246642fc8659020a3acea6a8f689a17265c5f288f713d60dd481c8f68860f3ac43008b27105e2cbc5948b310d3e0c1c5958c550eca4adc24486cd1a16260462b84b90bea196477d43079d62180418385472bf50c1e758910715e645045938adb0c0220bc5978e39025e301c33d867f28b213a43d9824d224e1d8c39792b71d6a141407887e3060e01d2758c011164218ec5924ea38c1e2012750cb2f1d3b2c7c3598b270d762cac3b28a8f14a61afc35e80af15b609345798021165a313c6c684910916275c1fe85c89cbb08a472e919c9d3319a432e85098a122cc274ac58505b621a2749ccf706c13a2e2d7924a9d1320a459780130c7e2c92742c1ef19b539f632c85f31e662052738c0131061399e82786d1285240c415d926e9ccb0c4c06b83409cbb1f943f4903e9ca71af435f95869c9b01d467e80ec9c9701040bb80cc9c931a7c6b74cafa0ce32ba65ec811197938ee07993f08d631a9c35843638f6a0d8a71cc0f32ad1379e0738f9492570d9449543a1803e0e8253ac6a714e9335e0c1951e85270cbc1494c1b8642335a4dec7af137925ee1948c1a865b0c844bd418d8f82379a079c32b0319023e079808e82fb05f4047417782ee023a0c1c183011d04be097808e81d303a404740ed81da023a075c0eb011d06260c4808e8197032c04740c5818a023a064c0c9011d030e061808e831b0cb404740af815e023a00ec01d0319006e00d818c826b006c09a468d864225ec094930f0892111c9f993b70d1a099271acb6b0cb62d7a64acc9528fd38c6b058b8a9b3336645784e2b83de2b4a70ecd4f166d04de72e81369c333c7c5a84e159c923d540474e0da05a45040474e0381aa2c220bfc17f011d37ee1988d2a9bbf16b461c4331865e0cc23c6c80f0dde0f8c3c647c3802a1f0c0564dd3a26e4b72515c7ed1455373e4e589c301162f945d98cb9269e36b408987e50fce3fb46548f2d10d915c63c984ad0ae1370e07c94f8982f04a44124bf7861a1a7c814451184a2431225bc0cf02dd099e25b923683e70c345fb416382520e641948b9302c2144449d4161871a058c0b0826701ee07ca5fbc22f22420fe47974bc1982e54642718be8957743640b74a79803e138c55d4451873218248108b9309ca29e40ed8bc10fda114253cca791b85) (q (ReplayFast.packedGroup 6 0x3acc3fb89c318ae07a4483863f1a7e185432c961683d31edc5ef414b8fee270c62b8807196e2e3201fc807000225c401f831508621fdc4e18bb3245a32cc40c81e50cd6050e3288ef4807f2cac3b28b268003052c75988070336241c000803f02865a820f2c76f0ed62dc2020c595271d00fe0cd80210aea079401f800109e2052c02086bd1d19010639184e71b961c647a08261008601040b241e58e46201c01f81e51b963d347a080431e9e06248ed41e58042201c0cd84e10b2a163c06a863f0086185431c8cf90311066e403867680cf041403387f8829700fc40383d709c603cc224814b120e209c1b293a31b65052e1eb84e301e611240a581310726348c384870d1dba079425c803f00021c3c07981310726091c3b188072d421fe44e289cb190e325c08c819b1c1a0cb471083f9084a335c4d2419b809209dc0aa85008297079422483d709c603cc27284b90002201c845801507260b4c0828f0302521c8c70696a11a4601243fc814b1396270c4e6811918ae3324280814d21e615742bb819a83cb11241eb84e301e6139425c8001100e0794845801507260b4c0828f0302521c8c70696a11a4601243fc814b1396270c4e6811918ae33242808cb3103205342ae81e90337066c77a41e587ae138c079844902620e4c38681e50e1f0084710966b1d1a010a0f2c8072d42348c3fc89c318ae32cc0d989cf109e4a84404856303c911261eb880709ca1eec0b28449087e1c3c41847bb87ae107427180f3100e0b4c1308447120e1eec4988f03071e30fc4184931900e24c439196a092631fe44e189cf2542315c4278cb31012158c7d28ef48f77201c2238907087a107432c880719565a84387c021008659ac71043d7807e000427888070e1e107404983890bfa19643dd83d70e321c8cb5087f51386315c4988447087a241c7bd8e9c9263196440381650d0a206448343d7807e1c3c1c485f90bfa201c13093f307ae20c23ddc03f0e1e0e242fe8093083a201c6e3871b225e1c8c84793f32d42185493689068713372c09783890d7a1c6a387c03f1b96201c38796a10e46364c388812f1fba20042fc470f800200fc4038d230ff2273466484db0bfa0df47a28f4e89b7041409490271c190eae3f691f086fb09841d5912e807f201c3db890706fa5a845da803f1d6604c43cc84db0ff2391c4e1861518ae31cc40b870f1b05136e09880f309c631cc723861487af192c3008eb0807f00fc1bec0211c42201c3dd8bb52cd6010c194843f0c7e18540c38cf9299100fe40387b7120e1e6478096a080030004403801794062e32000c0011d42169c26d87251262014432585230c163ac2000cea1007e3c1c7598725100e000435e84d71e9a4d443cc87b7120e005c010866501aa117402189ed065210fc4bc838d0732383432581ef1d621a6c305859d07ad005e40384d70e4a3d343db89072d423c1c75987991e01000675087250002005c5da96330029005e40380171c42330c6e496a106fa1fda6e4d66b0085330e3928dc9008310fc66b40178e4a372440380212d4201043fb89c318ae005c66b837d83663c1c75988071a460df45c6c9070cef004c7a7437d938a321c2b18809139e213c4e18c57100e26947bd84250cee4a840f2c45f06023bd200bc41d08920df400b89068083201c01096a101e600fc7838eb3071a10740ed844903a6241c9a686330c2900060798ea10972010401f8f071d66348c498813d06ca201cb5087f7138a270c6698c571972287c30a8013120e199467782e90ca217b42f3841d007202ec00081c3022a16e41c68885072a21f441b8e2101c62e32020c4b91d423c1c75988071a46383402096a10fee270c4e68c57197233244bc8a1f1402185400989070cca0ba432885ed0bce07947e9803901761f942dc87710ede1724030938518a10106783880700423884b3580430c7e185467c8189198618ca01fcf070e4a00fc26d84d70082029c40386910c663d3a092c665120d010609294dd21d500fe78387251b923d4c02086bd1e9a1c5c3cc87b7070204147598807120e1994730803f0fee1854b508dbb1e213d4e3928dc9100e2ed438c8f4d04c256c40b291db1e9f18fc30a4f078e4a13746e48f4f02623c1a7a7cc311e97192c7584f458cfe19ec00a4f4396de1d945bc4f418042581a78fcdef184d3c563f88f1f100e0e6478a8eb11e67004432186149e3f201cb50947d1e3320b44834f15a6122dbca1a860f100e3f7c4168ea1120e44aca3e8e5b2d0a2d5c06a816300853c46009801100423c26b3a857581aa010a0f2cb710ed61db45518a25100e19440308d5f129a07942d185750aee287c49c41e59546299c5b888070d3618fc0f286150026241c932845c9e0f2ed46c9812e9e07138c272813129ba04ba357c3170d5d048e27184e50245050e40386650fee271464388091f92158c4e689791fa6270c62b88151972272c08c8cd30fe213c42ee86511e06020c2bb87a11872336c2608a2d16e216ec2f6877110c243d427d88870286122436581152c62251c7104f038fee270c62b88c7260a3bd67538b710ee2398a753c76d0eca35ea33cc6791d4d3ace5ad876516ad3ac65a6876516913a8659e876516713a2672d8b569c4359cc57e4e0d959e1d945654d9b862a480a6cacd9503a2006a6cad5b103a200725e9cd1f0f4a) (ReplayFast.packedGroup 6 0x360e3008d0d233217e40ec933b1d6934365778ad51686012425c8b4315aa4adc75a8489019e13fc49e88951a1919de30091990bf2076433b4c95960e2ddc38f8c949aef03b42ea48cb894a37ea29bcb1d16c214dc5b08b1d021e131412888cb2396259c3f388f7198535d61ec843f087a005260bcc170ba135a608681091735145e00885169acb026404a86832635355e384947e9a6745743a94d2387323a8a661cb611aea2c7244fc4b9113d324e009875299030dec58d4c739b265462630d14d12d930a69828c291aad30fe35e86bf011d2f764f48303126a19048094bc98c1e324c076815c971b18fc5b24307872e0c1a56ec3291eaa2b72264c91b099210746408bfa954f29ac5538a29162a39a40f94add9d1a45045fd818912f618dc8ed8015244639fa53cc71f14f1280e38f8fe4934b180487e89a5004200424d2cf0921f925f63d7875a92eb123436849399272304431986370b22005249cc18717b90116180842d0f46011249ac67510d249948bb4931a0aa072216fc0e3000e0b7a3ebcc3109ba148c1c087d70e31246e8c984c90a7e1df431b84170311236680886eb0dce082c3e88e5491ab0cc4615436d86420db242dc6b91ad115fe19187cf191e1e4c07d92850afe1fba41ec0730f262f223ddcc810bf91c3e4df83308e130cc43f746878c7e2c1233bd33b268a12c42eb46718336279a273c1af07b913868028c4c89b71aec746444d8d7a04ba1b8d43516de44ac59c8e8916ed0c1e19088a1131e279c069844d06b1058e5898b170d4204940008163073a2b640108b15060e2c2c416860b163a0dc466891ae860f0c1c1b88b1d07af004c1bdc63f16210dc64f3898f1b46512458743078d42293c5458cd103361b3446c863f161e27ec245865116220eb400985bb1cbe2c720cdccd110b61b320b1cb13024a000455f8ad9049a058c0108af082c72c5458b8dbb161601245068a8b049a2bc44168b1d11aa07bc02183231142223449a898f13ce05340a7933901a62a9497d80b12c51049600b8b1300025a1456c824d15e1005e000839926123f7c41694352d0a005c092860f23062bfc8d18b071cb6058c57c41258c1e00045d189db1bd604945b88b6f16ee516c6308aa4824b2e8c4ed8deb0c1e09345738d7715de058c699401796722b741268af48003201c00b8ea102865a840928e0d000250c44b84001900e050cb50819b120e00040928e0d1e2a1d945558a6f107a10ac1838e2103e6348a183c80702865a840928e0d002e4cb475041e58e5e38b2092c13d002e3a8440381432d421cbc1b88eb1105a182c48381ef024a079432c865f0c2a0c1c6899158860f201c0a196a1002e3a841b88eb1105a241c09e81ef024a079432f86150cb2182ca7641e5802e3a8440381432d421cbc41689070002202431f8eb5256e18540f291451236599a0f2c60b1a26513a092c80702865a841b88eb103de005c750882d120e052c305872f000250d441e81e51d66049407389711a26348c710837b0b3a339c34d8a6f15562dc44bb897512e625f411788e51bd6321c62b884f17a62f2c982830686f7201c0a196a1002e3a841b88eb10e5e182c09e80510002148c8de863f008218521b8c80702865a8400085c31e650b962db8671021a17a20a1c807171a052c3f989c318ae2fd40f28d0525f6050a127c6fd05ca1be200bc807049e005a18fc39523a1093e4038f4f049e3acc0008011256e093c75988070026241c0a5837109e220f40f2837b12e245141eb8359102e24545378aab0f4e349c18f437b8002004430087630112201441288070026344c1bd837f01aa010c746847f223a04bc7a3821b07b10dc64f483d7111e093c7598001002213c4691837109b620921b8c24f1d6600041b843d7900e004c483914512e237ac478814b049e3acc00080110c0250d469182511b5a384c1ba424f82960004a1a8807098a093c4b883d70c2a004c483914509c227a46f58dad1a4513864038013120e049440c43d7900e093c4b8814b098a0f5c50f896113d234fc78c424f900e3d3c40383d7049e38841cb8321029613140009435107a004c0089685120e38340358a6f15562dc43b88e5b22c61e9c7638d23126e3544024884087af199432d8938849f348c1eb803b049e3834270814b000250d4403882d120e44ac72d44e1829620f40f288070eca1dc41178aab230e20b450b8906849f348c0a583d7049e00ec000880707f250d441e8f150eca08bc555882d024a241c8b18ef3089323944b0833d0fd2353a1ebc3d7024b201c416812487af0004691814b098a50d437e8997117e43fc1998a15132a237c4c78cd307f220f40f28d6f22361fa42dd833d067e068486541658d0a1a1a0a5c0011e8500fe2db924a8003201c000897102961edc48387990856205c01f8e2124fa348a01fc807007e0084b50414b900e00fcb5087231e96052c483800112e2059470680e71d6618044028021073907a60c480cc82cb201c01f96a11e96052c4838001228a25c43918ea31a460e6c71080d524fa010c65b92db10323acc30a86591b2633e45ec414b900e00fc41696a0807f201c000897103ca1fdc4e18c57176600fc0a5819b120e451465b8f2b1a7e4a8440b8cb31d66196477a82d305ca05941ba84e51ac900fe40387f71386315c01f8b8c8297201c00089710296))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c66c85c30ec623ecb2f9059046a4a6c5b28a550fee02d44e5916101c60464255846f166d0b7e00982d909ea23ec6698c8707e20c3c31f8b6914422944328885f233e36c42b1864b1072219443088d3119221fc19f82df0fea32ec9f242d98a42001416c4523ac863382290c005100e20b42c9451d894a15a228bc0110ea514465e8825117cd1406374821f128d13f635d897c89eb18fc0028a4c89df004c531446f94aa13bc41d846f252913be2ad886089a30c84987922b20191256b4081c885f7127498885d685b3004c02042a78f3a37c214ac47b1e9909fea72904b0c6d08fe2689007092d087635281e58636233a0e7c7ed06162f8a0bdc1af02f6151c06641c981da175a0d9c2cb035e01d20a8c7b50eb60a44a0d40c1a9e61e9c2168e828097266c5a2404793fa02648f14041905e0104025915d292101060258aef00822c1c0a880c10c1620bc3978b8b008e07240d9947e83932e2c5bb8907049906ce4178add0b25058619485d70a4a41542d381c912f610fc00a404787f22ddc5bf869f15de08bc58e894718ba239c2448c9717ca144470f8047097214820a8c82f29220104583882f17160fe4577804b16ee08bc3058151170a241c31886a113b626144728eeb0da505460258727208a135c35d80411aad0306020851d28fd01060108b7700962bbc5bf869f00820c841918b1d0ade09444798be50dfa0304996882f0529030625c83210c0a08742fc81d9265a351a020cb7f00960304020815102c212540e741618a2e012c5bb8b7f0d3e030458e8aef04a201040a88605105e2e2c63481610002066c2c9898f1d6a1bf41aa889e82c3309417d41518c0a0792020c04b265a2d8457780c1163a2dfc128804b00a22b5408781510022182c4178295008216a42d392c302c210741ba88f51992459ca98416189de0f641ed8bc7051e061c00a40418e5e004430591bd0082148a0a8cad516c22c746f381ce8183012c1cb8dbb0a2d012e0258b0702c22b545a1815115de20bc5c581b3010a2dfc31f853716da0e5c008854117c226343948d0701822f6c36f823990b617620d9c04b160e00840a8804b160e20bca488aef16ee2e2c0b08ad503de2d0c0248b6116fe131431f853716da4c2c60794b1220e36f2025cd8302c22b545a1815116c213d44178b8b0096000411c404b905e058456a8b4302a22d840d9804b0ec608e65c58aef0666012455b8a7b03de0fe45d189db13be27844478979109e49ac9eb8d8105b2035411c41b389ea20bc5c58b8515de058456a8b43009205445b08ab7147229ec45b88bd192e321c6648979122e07bc1fc8ba31ac6194493593d71b021dac3b6810d05b22f0a025c4f50e5220bc5c58b8515de058456a8333168601240a88b61156e28e453d87eb13c2265c49e827f16fe1acc5018c4d20b2122425282470416087c27e823f04e20a9c1638ed7009619440d98ba306024c5213fc729170a01245b084c51a5e140427f87990b3a12243f18ebd05fe09fa3f5c82f17162bbc0b08ad506662d0c024815116c22adc53d8895109e07bc1fc87eb27ae360416c80d521ea08e23f5c933181e23ac27a8729105e2e2c3f58a0320b2087c609969500851fae4278895105e2e2c5c2833315de2d0c0b08ad5009205445b08ab714f62dfc697940b01aa1e7411c44f5839e1fac5778b4302c22b54024815116c223a461684f528aa122427f48e991d21fac35a8aef02c22b54199815116861de464e821f13a2304c021875b0f5e2dfc74685368fd72bbc0b08ad51686012455b8a3914f62ddc117882f17161fac4c488bd11d2026c13a8bcb048e242c7008b7f0e462e3a485c76f0ee221841fc91891b4a20ea3f5c8df168605445b084f50fd63ec46a285e68fd72d0c577816115aa05445bb83330fd62dfc29b8add28fd1fae577822f02c22b541998b430092054435d87230fde2e3c185824704ea22d45d98cc3065251fa27ac4b9098a28f45bf423987f2358c6df810d021e242a0b0c161163a360c3079685160e20bc5c5947f04721b1c3f589db07f236c45c2880b0ec6164c20b85d50ba203b454a84b08473360cb42882f28fe183c5bb872909ea264c11c86b70d7235da4c9d5a71a0d08e637486e7094a12b42c994052b4e062411c807489eb360c5bb8161163a5a145838aef02a220bc5c58b611686325435a8779193a2dfc10f89d104a2131427a89468a3f17542e880f7175637a227ac75b1326239a0b0cd830732014c3078d232d0a20bc3948b8b002e51fc1948f5502c243ac3618e8c82a334343048dc716a605442288c1682a305440e7c82f171505466868dc716a65a14a3f81511a1a371c5a99685160e182427a86b314f254620aec0cf039e057227ac3f9100e2c743048b770fd61c8c4ed89bf1b622e1435d951882a334346e38b532d0a2c1c5778b1d0c122d0c5bf815116ee08bc34f8bf7116e263c2888e1f07f213d462e41519a1a371c5a985dd0a3e4adc75a81511049371e2e18d829a1b34346c1c82f292134365778b4315aa012455b8a3914f618046c18d0d0bf204140988d63111a22446688c8719a604644178b8b1b8e193c5bf85930ca24adc75a8489019e4a546e487291a262c1c1fc83452312432a6e4c48917163fac7ba8add2bf5371e4178b8b0096008439190450c6136ce49e88951ac536b67dc80850739) (ReplayFast.packedGroup 6 0x1d7c23e8dfa848701a452f8a4b14ee1bc44cb88f711ba2694325824314b64adc863942f1a15036e06d882f14ed036e1af8a7b00d2297c378863f0c96298c52d968501b609c4521435f802618fc531427180d2297c300803b007200f46898a4f08560dd447988f117ca2454663910f14de38a4021406980d2298c13882778c7e29da138c271105e29ca138c27100d300e401e801314f601a453986651db101a63788011002629ec034803b007a199413b896312ce25845f288f713d2331c537829f148633bc20e835f149e3dec56e804286bf004c53d803b007200f478e83771496246c021429f9a4632dc5274277802629ec3328039007a17b2034c03b007200f413b8a6719e6265446f806914c6004c53d86650bd901a60348a730e5e295c01e803b04ee299c679899511be28ca13bc0690e5229ca034c6f10fe201a4138ca630b6e05165d89074814b1ae435b81c881470c5c77240a1853e0a5c0c181790a7a01d204fc095012e35d460a407b905e2da203ccba916bd01de2ec84ad094a003c749406d82fa01d202cccd50299015602a8a8280af3e14079405580ee01e402b807b00aa01640528ab5028a2abc051809f01420d7c55987f5139627344e78c971992213c13b824704a22a2c0368a7f08ca09c420e8a8706423a6c1c9406d8146051455787f5139e213c050846500ee01e402b807b00aa01640528ab50146027c0a28aaf00da0d7c55987f51396325c13b82511516091c4e7884f083a10941388a8f150e0c8c1ca838a86bf05145578c1f028a2abc1af8a870ab601dc03c805700f6015402c80a5156a028c04f8145155e09dc1288a8b0642421c10f80a106b60d841ca80cf199a29fa1afc0a106660d7c4e589cf192e213c50a878923850d7e0a287f5155d01b655b806d10562aca036c145155e1fd41af8a87139e213c4e68cc91396325c03b807900ae01ec02a8059014a2ad4051809f014209dc123825115160c84232841d07160e4c1ca810500d90d7e1af89ce828b051442f435f909e09c61fc90a2828b09c454380a5028a428c50583e307d61074547835f151610ac4168ab686bf0c8c449919b0416099404c82f11ae905161388915126e22e44478a8700ee01e402b807b00aa01640528ab50146027c050908704ee087c123825115160c841cb8c1906be0414067814514fe3f7c9878a6484e30ccc1fc90a3122a22e450a827115560fe485189151172327410f908684e30fe48518915126e22e4403807700f201ec02a8059014a1c5c3b18ea70486421c10f86311d79090e8ae8516814b01ec03c807700b2015402b82711cc60d9c1858593150e0294557882f15660fe438b90a30c86245410f8f2e814b164c5438243014a1fac82c8ab30ec61c5a052c593150e0d9c185821f014a2acc1fc938b214502962c9836704861c743f6882b156e03540528a8f15363a3438742438b262a1c1b3805700f6016403c805500ee09c47318d7b113e2acc3f5820f0485164e2d3836706422a2c1918593151d1c9e2528e968b27028c050841f241e11921b3c3670b262aba1b3c27100ae016403b807900f601546158d7b06ce087c02b807b00b201e402a80771cc6421c45b8cd1109a217a2c9c59306cd029605080a50cca278c34d436780ae01ec02c807900aa01dc1388e6306ce2a1c44a8ab3113e1c9c551489f845e497c67690868e4f1c9c5578367150e22545598e3720b122561b38a870e4e2abc3f5c05700f6016403c805500ee45446bd822f0fd51c9e393885f905e2aca393c27106ce2a1c02b807b00b201e402a80771cc6190c38bc3f9242e428a321c07b00f201dc02c80550ec63a9c3598fc086cf0d9c2d3c021155d0d9e02b805900ee01e403d80550e4e35ec13883671566169c73187f31e7a27344e783e31992213c1ad80cf013e02840a78a7f141603e41ca8a971516190c38b47278b4e033c04f80a10d661c743fb89cd1992300c0a780f514fd0d9e2d380cf00ae01ec02c807900aa01dc1388e630146027c05087271af61a843f989cb139a273c64b8cc9109e09dc0a78a7f01f22a5c42f835b072a2a2c505836708563a2c526485f87c6428a393c6b3019e027c05087f71396273408c8cc9029e29fc07a8c8f0dda1ba4244872122f11c5e2158a4c8c6312248bc4593843e1faa138c0a304e22abc04f85930c6109c6010871704e2415c5514271950e1c9c5598593171e091c13883f9192e245c8514271845e028c04f82708e2f274410f872715662a1c2c986bb0146027c05083f90fd6119c55789151172239416c8271128e0cf4547824715160c2c38985970e2e35d476a91ba8fd71fd462390868f6b228c3c086e72c9a159c4934727905e2abc2c980a3013e18c63fa89cb192e09dc302c247171d164e2c98723155d164e3fa89cb192e028c04f8277048e1fe44e581190b25169e1b0855b87c6156a2c9c6bb013e02943d78725223e1c6a2adc7f51976428a2a0c49d0bad14deb299334899f2e2ca5e8b9c84973db41258cf30b06133a292c6bb243d14862618cf289eb0b7c5dd446f94e628c45cd43f18d6a542a05ac0cf0b86458405a8489095617540718b37027a1fdc30c89cb0bba0464466800b252a08d216fc63f00260b7c643865114420fc442f856309ea334c60982b91abe32fc430887f10ca22ac187833f043e298c16c8fa9100e)) (q (ReplayFast.packedGroup 6 0x335a0bdc18707b646dc29f8a4502f601d2505c01f012a0a8c89c85d9243214ec9bb8e22940711a404746d7871e0e3412386d693ff062431b49f1872a278e87592ca8ed71db43b5827093c32d74ad6865b00262da24d5c62b1072190414f49a583da079c6a682709337270c65c89cb17ca265eae985ea93272fdc477498d9c3a2d924bec15b1669259e1fb924292c73c6c5a5493d88ba09c2290c37704e102f605e8b6e814752f40a24037806e028a02ac03700aa1482237c05508dd24de01b8055147d24d601b805513fd246e01b80551ad1245e01b80551269243e02a803717b9242e02a8e66920f015401b8e9491f301546a848f780aa00dc50b41f380aa00dc0f94267806e015413348f5806e015455d48f3806e243a110c0550441067e02a819e8d93015401b86c891d3015401b90ca8dc300dc02a86e0898700dc02a84c2811700dc02a808a91cf015401b91208033015401b80188d1700dc02a868a91bf00dc02a91ec82df00dc02a816e89db015401b84ec80cb015401b806491bb01549e04101806e015408043c180aa0f02019c055006516d601b85b4919b00dc7ed48bd80aa40c2429c05510a522de02a9506913f00dc02a9270912b00dc9a1487380aa00dca31485580aa2152436c03700aa38f2434c0372415219601b8dd090c7015401b8fa690c3015401b88f882d700dc02a816a90bf00dc8fe484d806e0154932416980aa00dc0b4484580aa4d92421c0551b3d20fe02a80371d4920ee01b80551f9d20e601b9036906f015401b91ee905300dc95345c9806e01542e447eb806e01545dc47bb80aa00dc50943ad80aa00dc1d6471f80aa00dc8d5471780aa2a72387c05521251c0602a8c3a8dff01548cb46eb806e42a2321c037207518c602a90408b4f015401b8fe08b2700dc856456980aa00dc657455b806e01548414541806e01547e5453780aa00dc8944511806e0154874400d806e003227fc037107d13be01b8836899300dc41d445d806e2efa1c5c03700aa2e621c1c03700aa21b21bbc055006e21a21b3c03700aa21ca197c03700aa218a043c03700aa021a16cc05510850ab602a886480c30154030429f80aa218213bc055107109c602a8d5e839b015455c41979bda52c20adc0e71585052e3948d0717b505165768b1b16fa58ac28840bd95fe2b9c5538b7c80ff0e3c05e838a80fb015401b84c51b9e1fe2034d58d165901663038a9f09ba26fc2fc86bf2cc900f602a803711f60c545d28f6308623fd491692610b0a3f2c04380bb016e232448f8edf07860ab485e403b87760f0c0cb90f8807333dc30680f90a8100de03f807d14e600dc527827711ba292c01d803900b2290c1ba842b14f6004c531803d27f2297a01ec5b700fa0514539403780fa29cc0ad807d14e6052c52f8a4700d229ac01b803d039a42443598a570ff20a7c138414b80fa29cc5d8814a853f272c10f811909fe122438e86ea84e301f4539803b006e31d20e6c07f00fa29cc01d80370fea272c64b90ff04ea292c10f8dc280ff01fc523415b80b2290a03fca5b00fa29cc1c1807d14e61fd452d806914d600ec01b89cb192e09d410f807f149643fc8a8832e80ff09c453d82d914a60a7c52789cd1992270c62b8425103219640348a6b00fe4c3c094832d072a424412f85fd276e073402984e301d6056a03fc037007201fa16cc29f149e00dc4e68cc91386315c1388a7b00720b64196807e85b301a4535841d087a10fc00a84e5176a0e243dd429f8076270c5d9827114f600e46c2427184e2296a13bc07d175e29ca138c0130c76298a0a5c039007a17b494b866504ed01fe6b18a4280fb09c402a814b14be0d9c0348a6b105e29dc391807f00fa00e44f8803d0cca17b44af8961190e27a4327829f08ba290c16c8a6700421944525919f10720fe44d58db10f550b664178a770296297c0348a6b007600f4359808514960b6478e80431d1a293a1b3ca5b105e0cbe3258a7684ef13bc53d414b905e052c3008a770c96296a0a5ca77148e20b453d827714ce01a4535802114961c8c126814b000a1ebc35d8c73008509de13b8801065e01a4535871f0d66142c1afcbe909c615a2197c06914d61c7c359832f064e1fba197c06914d61c7c359882f14ee292c16c80430fde0cc4197853684ef01a45358df514ae1c7c3598037007a09dc27f8489140600843e8900f096509de0348a6b0e3e24ec5218037007236ca02cc037007207bc02c40db8d6e39d2034c03b007200f406d89cb13862f945d98069149e0dcc3f386fc848717fc63f406981b6272c5f280691496211434e8e7480d301a4539803b007a3d243fa8a67138a272c4e18be51766211437f88dd0d3a1a9c3cc8a6f0fde334c19480f314a60f943bc8b95039d036e878806980d2036c533803b006e00f46798997117e43145234069848629ec06d8a67007600f452582770f3629bc679882f14ee29ec0348a5f0de200ec01c899717ca23dc4f5835f14a63dec4b683770cb2298c4d28a4f1a96344a1afc32300d2297c89f87ef0d821324531865f25b62064527841d025e326213bc82f14ee1a7c01d803d0e02263c5f289eb1c8a205c40a8043083a196432f8a631a06246c53740db81b609c653d8243802620a413b8a6281b7036c4178811007600f439480d50086090c6638a6f0ef2212c64e89d10d6a) (ReplayFast.packedGroup 6 0x2e6c009804100fe010c21283eb0cb2175ca2b80112872348c353879b06b227a44f38deb190e13d46d88d0928760e5c19089e5213a587496581531a5a4a74a0c8f6d28162874057866b0985175e009804100fe010c0f9c021000a342203fd67503e63a345d8817b00fe1ff43ff87d901121c8c39485d71456005ca8d407f976207cc03f83971a122e6c009804117522e9203fd67503e6348c7468a71042e01fa538c6590c660ca405381890d7a4b2a0f9c013008259d45d889fb177250e40108d090e4601045cd81f32d2a23620f9c30d07f210aca1d800103e6009c5384bb9802601044fd842b2cea2ec45cc817b0cb21e6c1ac89e71a0650eca178bb92d0a0c8c71381390d6e216c0f44bb993f6342493e8b9a9763196489f8bfa9753004c32c80d500860ca43f7942f0d6e2f625d2d43b000209325cecb3516b12e6e59a8ae097332d6c59ac6650cb60104009851c95cf012431689db15552b16a25870090db27144e1851b176621b255dc7e706220c4c368800d27092ae625580a52821277e2128e6a93b7221c1c149d5845e318a47bc3f9068a469c0678e050da121d632f86591f662d1c56490231621207e1fd930313ad1476416804482c306a44bd407b86460d741ad9053187a027c07f81a700360074075404582c2010c06a851d168e21d4020804516c61fc403d8b6b00422d940b0804315c62884a4b89c701820c1e334866b0c9e1944290416180821fc403d8b6b008a2d8c571830715f6207c0b086150499207e0228b6315c6288458881f103e505863f8807b16d60c1c57d8041008a2d8c28e8b4715c62884194881f0c1636ec39783992712058424488f516aa193c47b8bcd16c923de1fc822f138e4ac447b48f58c160ca47aa85251c72450426c8c6f025e1a3c04a843f1571207e1948f5515c62bec0228b63045e2dac5108b37049a1dc43b784db1d1a2d94361844916aa180468585d088930fe4332844911ed0c1e020851d168e1fc403d8b6b00422d941838b67103e21d6b428ac8860f2b8c0228b630f360c1c4c88b10903f0c8c0228041004214745a38f55220e3d6c588808f01ce3ad45aa451d8b86277a276d2b710ea3ad21a4d32f102d0116022882d008101165108abb16d62b8c022872909da14740428afb103e0d24588481fa4fa099c40b86dd848e1e64259451d96ca277c394804515c62aec5b596851a4623d457d44ed83e20d26691864b168d011655d8b6b0e52277c02286b3010a2bec46c851d09d901164ef8abb10221ca456481ef15c62dac5b2834915f60fe406a804311ea0ca45618b670f361a9ca80841d008a1ae436e881d21a22cdc54d8e5b16a920764e8909e8dbb1adc35c8d070dba03c42ec404595760d244088b6501aa010c5b58ae315f623d45618b67008a1d8c5d189db13aa37ac62b94491b462d52022cb6503de2aec5b5834915f60fe4571881101aa010c47a8ac316ce540421786a70f3601143948a2128221b9c59b84ad094a012472d8b551a16207c4128cfd103a041403a85731ac606441bb888d0ed6354a561c6b51d1923d65108b1103e20944133434996ca2aec408872903de2dac5618b1103e2379c5aa8601190623d43f68cf706922fe247acae304a223d44788deb06ea041469585f916ce12e466348f593d223d2561cb6515c620443f88a21072e344c1908c83213a4b2c7548b551f62041402484c5029a20dc44549df95761d4a47ac35913bd13b65648b11144213b447a8b5495771fc403d49df9a562d9a41fc3f903de194432789db13aa277c472896118ae25e48c4911b118e4bec935883f07152ae60ea8e1a956f026404a868291630e0c4588256932f1fa46078cb9132d2acea3594368fab1acc3ea86e8955f42bc7438c310e4a1ee456246b1898a1ac2555c1ef1ac64ed40a74aa796fa525c566487590ea2092195c92f070501fe195807e954703cc09792ca903f207c4124a9f9d6a4adc06794ff104924fe49f8270953b4864347481d8d1e207254dca9b094a4ada54dd2b7227a342a54bc0f307252a561288a64951f02643de830894c74f1c53180e495170c8418f4a8788825a346784a83811e175253fc099012a300253dd5a71755165e40085d6842b02643f782150b2d29de35f86bd025e1fb40e981d507261c342fe4a73894a0cc2537cceb15e125fe35e897e94d71e3c6354a678cb2197c3178b6894cb4b6c6f79224870320b401842c781e60e0406640c780de031c1638c0291b31acc46c4a6390fe0a7a52fc61d16be38d4aad8a1f0f6e296e25c813294af2b4c71580490c820392355c4470d55294e6c386ec94a32bbc4b68ada949f142c5da917b0029293639590d094973f9c58341b181ee06c2523c4650566210a522cafb25a22c9213fc18904fd290e35b86b901d528561948a15002928fe05d8116942f28e4514879b1459282e0e981a9078e3e4a0bdc095030e05ec00f8a1714160c8ca6481db0c7212143f74a0b942e05ec00f8187147e44e4319827f0a76282c9bb8791101d28fe50b817b003e061c51f827f0ba128feb0b8e710c1e44e450b817b012e3aac2ec8a0b00de4c4251ec041287a2c1405f8e3116ea206430789e90bae2394067969e942f583c0bd4a15887e53220bdc18702f618ca509cb8916ee504c5bf417b94260cc40ed81d902f644e2509c3312c2e076c0c383e11d22))) (q (q (ReplayFast.packedGroup 6 0x15de300882d0e5e344c035865922b223b213ac1cd16be2bb40358ad31682012413a86592332301c0828d631122046425c8b4115da18040358ad3106644ea13ac06b15a607345af882d1c56076c5be8b8b0aee3bec40c8275170515de4f48451911e2a7a13ac60103b620b45c5953b065244fc2e88f551a1507360ed8b7d01462dd4228860b168220b45c586650d3e458c2ee962b00d62b4c51a8aed03de1994024883712e622d44458933226e409c0a78841021204340d081cd0b9209d2228c82d171619942ee80a316ea076c5be869f00d62b4c51a8e2b15da0304228857712ee25cc45c8deb18ae20dcb06944919de4c1440a962b0dee2e0c1c5872f13ea230c6898b052a76315c1d3832929c23d54057828d2ae61c022bbc06b15a620b457681db16fa38ac5c586650bba28d434d859d09222d04b158049106e222c499814f1c1e44ea248c06b00a2076c5be80a316ea1cbc8e38d13091243b462444518cca26044c48c57106e25e498284c50921076e0ed8aec86bf213413841db80d62b4c0518b75105a2e2c0ed8b1b00422c148768cdd165e0d7c300845513b201ac56981db16360d7c3008723190601443eb8b411c56262466490d918e10d7e4168b8b00d638aca1e835f09e211444c0898918ae25e446392fb09231a6c89b84e088a328d40518b7500d62b4c02881db163620b45c58e2b00422c14876943d16be0d7c30585c308a2124462b84f119ba2cbc194881525f615dc02f805d0b4e2f345c14577a5f6205446384e10d3625dc4729009067a0fdc14f85a7125222f477044e18aee0e02257c367129912464b988e10d3644dc804833d068216741fb80d1238e09c4244885f0da1114627887e70fd230a422886d10d9e12242b091c715761674712909a88a326044c48c57187225e4463869b226e0e061bb892286bf01ac5698b5f105a2e2ca1e81db1636008458280a316ea337459790ed1c5628d45a0835f021211541c087e9062211444c08c57197230e4463911b123511460358ad30092076c58d8021160a028c5ba882d1716337459790ed1c5628d404d86d10992124426d8b831b220a7c06c90db0d910e060ed8b1b00422c140518b7500d62b4c4168b8b19ba2cbc22a8b5f1c5643b4a1e8b4106be043451a84510701115634e8e8c88a301244c4898b199230b44bc88bf11d631c487a91370342378c804827706020e2a1c0c06b15a62d7c4168b8b1c56028c0108b7521da2c145a086d109120e048728c7087032234448888b19a6325c62b833d1bc61154677435f8092028c5ba8d63111a222c4478cd1197225dc74685ed0d361a7427986d083b70d94035882d0702180405f4151868e023a091cf1f1fe901e654087ee80d7048c1cc81512d0a057419480791d1a28ac0948b5f16fa348c307882d17161cbcb15967d287a01ac5c18f55228207220aec82d28e901e60a881230732348c307807920422e4c094900d0b2a0e3c0ed808c80f320b40228b7d01462dd45c58b5f00f216dc3978e571681054609187231a45048e0a881232d0a2bb458d8b7d04a220b45c580a316ea2c14401872f1a862d020a8c72302472c6c576860f01462dd44168b8b1d4638c41cd8b0521da0c340918b5f02a22df463c8cd3204a28dc34e8bc1165d0546186815082472c6c751839b160a0c34051860f105a38c45768b7502462df40a8c99317a1048e751839b105a2e2c58d80a301aa2cbc5768e31160a0c340918b6b0bba50f467c8a3d115e0e84082833101da07a2091ca951cd629945be86051305028e0918b5f0c6a2d044168b8b287a028c05f815116fa05741948d2b170652f4424415d8c6a048c0a88b7d2c5620b405180bf15a62d7c394943d1716010ca9d8f7b261a27bc082884f0e060e5c190909d25950546051882d024602fc569943d17161acc74680432a763dec4f7884f00421c0a051c82d0e52028c58d8d230a2e00845cd4145acea1d4a051c82d171610ac051882d02462d7c31a8b4117165a14a8180851a7a2df2051c3650e52048c31a80a316fa1acc62688d9074229fc27089510c1e569c60140a3960a0c344168b8b08560d9409186350de2051405187990d6a1de49568c9c82470544042812315a62c14359872902ba0d7c30083811436293a1afc82d171629c45a8415d8ea6054409187290d66142c300835f0701048e0a88085160a18d4029882d171618242288b1b061a048c02288ed25b6299445789e9048e041447284b3176a1f4482c863b043e2d441a0815d180d048e2288a790c121ca4359850b010a014c0938be929ba048c5e484ae82a32bb4394882d17162df4396860925ae24ec582839916360c34b228a9517062dac35a87790db20044ad3812702a20052396cad30c6a1cb44128a9b00212096394863516822bb45be882d171601143a98601256e344c4128b05020a31848138b2f1122222c6368be518ae368c5c1472d8702180428b41938e5a004435981928c6b18d4042915d105a2e6e06a8b998ea659d45974a71acea3ba4021463594e2182c008863494e3433c0088d328fff20b405f425d85e209723fec4411f41175e9e9951880ff01fc31f851c83e706a46ca415381ae037c49e407f80fe010c0a989fb062a004c0208b9b01aa0084a1c959311de23ec21286592109054e009804100fe010c0a98b9903e6004c8a380d482a7) (ReplayFast.packedGroup 6 0x2c9419487f7138632e44e28cd3190e33445718c2b16c608bc6ec90e3079d0b7e4158753047a2c94220832905be2d9c35d87c11f42385216fc23d164a0ca428e8b69013a20ac5b587f7138a321c2018b631b6236341f1821f1e764dc4678423d90562dac28e8b69013a12443fb89c505be2bec1908c87156e08f204ec82b0a3a2da46338b6b013a09843968b25190e0b7c57d8321047b2dac91a87530ec62f3430a81cf0f6e2ac482c871d026608f47f18308813b1cb459287b7105612cc5b58b6307d60e6c4e28c871b6248d45b38763013a345c2c7818c8e5b1edc9cf4721947617342af848d04e2132418990648e1f107c1f2830d138a270c66988fb176641946c78ec5067e36941de80d7037a05cc48f889b0b621322308d2c3095a1bb41ab85d882c718440b146538e122c922dcc0ed011e0e9228fc6111505127e1ca8ca501fe478224dc51f01d9099e1948d7503e707cc1f0425987f2099c1868258892b16ec48f4449861a48b2050c1271a5501b614e82970142005429c925500d9105e5aa8b111592127c79143ff99222a0a13ac10b06ed0706214838a832b07cc1ec40b387ca0c3c1d3851d16d20ffc5b68d3b18ca39147bd8cb30166118422f9275120e21ec1cd89c519a623ec19f85691bca07b40f78bce81670f9418789151226239447d833f0776379417081c10166065413a43ff8a3a2da43fb89c509ea20ac5b543d791a20c1204dc51d16d22d8c04d8b370d461b4423586cf16aa16e430687f9138a270c6698cb914fa426c32c8fb107ae20ac30a43d78f624e7c6b08b24879f2d1c8cf851d16d228848d38345067a36c44eb80cf0fd20c341888b670ac62c44138845d0da20f3c2358b550bce19647d887b1273d0f3e368809b09122cdc2ff85da873714743fb8b6886f717345a342a596fe004c5b240e18b9a563c070421989ba17f20e7c7210d66433c306860b21de12ac63b821f19f61d8c278878915621de410c823b041a082c10789f9039e176412ed05503660f7a126c6591bae3ec20e7c0d528fe568c0e742198e421acc67d8d070956194c80841cf965a2cc45798b2f16562c8c5608a1107fd058e2e885d5094e03c403a414782f6105c198818907c2476c14e80148283021c48640c98fde209c3ad83cf0eb61d6424d8219150a129406485fc824f29cc0e740c18d3e33cc12788b08113091c9d34085810a20b458e4085824e09341cd8085162a058c5898ad901122afc50681411616182c3978805073a271c060814700860c8c7aa804f0ba9051e1839496828309341cd8085162a2c4c56c8089157e2834278814100921a7c2628b351cb620dc8b187a71302222c4999111108244ec47c848913d21c3c677837724ea070c8728146849b0224042839b049a45745858abf04ba2c3c58a84c515b2012458e8a0d13f620dc4458933054a45d489d425d87360214044915d09d9093641783d7163505062768b0e810b02144178b1b0042192c586882d01aa010c0bd837a810b02244178723176a2c6c3258b0d010a058c35d8b8f208a0974010839d190629044fd8b0f161600b40a0824c810b20bc58d864b161a1c8c04286b322ba2ac47f784b31fc6031c4da90590ec620bc58d864b161a02246d68601161e27ec8ae8b0b010a09364178ad901122bc458d8abf141a2e8c416883f1639049624586cc811304940448af0824b5a141cd4089824a1ca456c8333024a0e6c3078a0d162620bc1178b1b049a1d8c3b8876f12e220b4391872f163a2c540448b0a824b0e6c30781251009022622480d5161e010c89f863f0a3a022445c8bbd03910e6e586864b024f20bc58d4125892a183cad385d50ba220bc58d8125218e341c2568e4c824b004c1cd8b13024a049c3968e02892b20bc6404127905e2c6c1bd882f1636192c586860f105a2c74751839b15e20fe45858ad9045e25a43b787710ec61b1c0b18a0d116a2c5422480d5161e010c093913f0f6622e45de849491730a7414b8f45115922d65c7825d09f922463068ab8909312b474b483398fa32122f2c255084e0dba0dbc9cf109e270c5d98429036e11820dcc45f0372119a15ec9c318ae10ac6598d3f13962f945fa8833176e0af41c187e70632221cae985e5022d20ce1288da10fe90096012802904f11a5e2d0869704421182412c30d138a334c19f89cf109e270c5d982b11ae636fc14f80b122a51ffe2158c65255634fa3ebc63f16f91e36186918c88031764067878c87ff1fdc4e289cd13ae3c04200897907fe1e8c3d0864f10c91cb60bd80f71e72449c92387b300ea488407640f581ea290c60146d99a4e35fc80c46c99a0a1e845bc4635862605c2304c98f13ce368a0f1c1e3085e54020b7d16702dd181633a867306ed17b62648942805b4c9c01642c58d7e1af407582c48aef124c7b245438a861c22248d3a302c90e2627283890bf9036e06d8aa284eb05cc44c838a83b74b6c58541cd9a56599a0c9c19300220214537415d87ce156a022c1ab03ed00c64168b8b006201140108b05000a2e62051c675118e0e2a035c61d0ea50116416803100221d44022403182ba01ac300882d014600c20aec0a300d61ffa051c1cd16be09d40ed8b7d01461804416806b00a238ac5c5872f1a2605742bb84910bda2e0c2678f0f19cd17b656e88f4892301ac715898f132a33444bc8f310921)) (q (ReplayFast.packedGroup 6 0x36e203dc083164a0c8c199807d102214745b4813d00f62c440f880e3100e102416f857f26e6414c57187f3148a289c04f89c30a66505462b8a9d25f634fc15e8fb116ca180c1a385350bed0b7e28e8b69010601f45108b470fee270c4e78c57109e34fc32686950c92291c3ff40e38ea601f403d81f127f20b7a03dc083164a0e5403d879510921d4c1ca8083164a01ec3ca87930f9d01ee1ca8083164a0c8c03e881101c6102418f807a81c714745b48b630fe6270c62b89c5190e33441ca8365027a020c592832300fa2dac3a985c301f221d47198a4929c22d9a059c4251052116c44c82770552442a050c3950642003c60d87e0813b097c5248c8b01d500f66598315007a001c2a040838a3a2da403e8425195614745b4808307d20f9c0598afb084a204451086591f62199433586690d2a1fdc4e289cb138627344e78cd10232315c664884f1c8a119416d890707160e0c43d88d104e218c449785630abe2d1c9fc8ac901ca02745b18e8f16ca3a1c59b8aa924b61a8c269409da1de53dc59b4083884a31949558f7a80fb020c57d80e316c6028403e8753013a216c73a409d81422dac28e8b6901062bec0718b6316da01f404e8b6507360fac3a9864f0ca2273c42789cb02320c8451085d915c612ac2528b3708762b241ca92e913c510ee0f791030c5a012440f8423267214821f5c0a10ea62c9403e808315f6038c5b18e7504730ff411c407d80fa2c440508b6b0a3a2da451083eb0fee275c2b180b680fb020c57d8b251c4e02845b580e316c6020c57d87530d662d941cd89cf109e272c5f286b70d721a74588885b00fa2b247b88b25083f17641fec85b0dbe4d5a03ec51d16d2288457182510dfa12e41fe8b5500fa2cdc20bc60d18fd0ff6b328c22879f12b411c434d8d721acc4f840b7862a107c4e289c3139e23ec5d9884f1bb60eec1de846108be0aa405b89a4864b1fb467b834d094509b614f88df10fe03820a1c1e708ee1182071c14321fa038a0a1c51d16d2020c57d80a116d61fd44e28cd104da03e419283e307d62c94191814306c22d9410f8db718910c960418afb04da03e428e8b6901422dac57187f5138a321c3638b6d1442202c3b1861528024fe42ec8b3716aa3fac3d8818d0eba2d94829807d1b862c42136c51d16d202845b58ae30fea273c42789cd1992270c65c8bb3064a020c57d85c30d8e2db45108ac903de207c1e789d71b021184328864f0ec6185417f8301053e09dc3d8887f01ca01241368b370a3e17fc2898b550bb2144404784170d8239d21e7c0a116d614745b487f5139e213c0f7881f139a25e466489c519a20c940418afb0b8628841f183eb07fa2c94191814316ca1a7c3278809053e40643668929043e0f3c1b08a03092d0f3e28e84f109121764b1880cf01f210ec04787ef1592041424181ef029e17f427c8d14828702845b5808315f61b1c19193190fde050c61f8db6864b1b1c05083cf0c2a2d9c0418afb064a2dac28e8b6d073627144e68cd1190e22846648f65246a122459285d901f210ec08283a31cea1104a57443b819e03e438343c18abe125a15bc80f07c64582134cab71b5106e62f685308107020c071cb6b014320ac5b6409b80c225ba041c51d16d22db41fc90fd0b86020c04d89d70ca2193c050851d16d2026c3fb89c31972272c5f289c519a60fe44eb87630c9e19445b3880701662c9419987b10372038c04c829d088634643ae875b1e8e36220dccb670f6214745b487f70c9e19441fc90fd0b8602cc5928a21273e2c44412841d056d038e37884f1144219640b28b55131a446c26287e50fd216ec37e833d1b4a0ae449e40a18a3a2da43fb89c519a61d8c6608b6707f202cc5928b6d14422d9404e818d0c422c44293830d128e20940db82b9083a109c1568277056e0e2c4d8865902ca167c5aa84c10f52161a04dd0fd16ce0fe440380b3164a0ccc59b839b138a321c6698ba30ec602843d8809b16ca1aec3928ba7031a18843e18711088a135c97b8f470f81026e87e839b138a321c3288a210c9e2d8c8cf829f1252334c668809b15c502d618984c881372d8c59b85c3045e312447b84970bfe026a041c39b138a321c3278a210ca22e8c3b682ad11ae0f04454887f0ed6242487e83f916da14045b28805139e213c4e689791992272c5f28cd313861a9c2e180b3107e02d419e83450626038c0f78dbf1ee6502c21d8083038e070c8138864816b28844e28c870ca22e8c1e088a910fe193c3b682770ed61d8c4e7884f13962f944e183f9100a2d8c35390fd043e02d41888313046a1174a058a4d166e12fc37c94610f3a09a40dc838a816b2d8c87e83f90a3a2da446780b519c920fe5b190fd07f214745b4830d1dde42e405a88ce900b36c4644839a8a031ccc1fc88070a3a2da404e8b110a0218544eb45018e3a1acc1fc851d16d21fdc4eb89c50ec6334c28047c19df20cc41ed83d903060a74550477196ce1a9c5b6866916ce1e6c40b90610e8e2a94a3582e308e614c449087168edf18340b1472f8b6a229a396c5d10ea5194e548939f053a0592201cb67109a20521e7c6c3003e3d6c57d80b30ca50b7e28e8b69195a2d5211ecd5b0dd1006e0d4801a828714745b48b6316ce050c7b2409d90562dac328809d0cb212445aa851d16d220ac16f8afb0ea6170c5b583f9047a) (q (ReplayFast.packedGroup 6 0x166c00a45118c7e001a280c82d08e913eeaf08b4a89a71b043a7817d07bd12fe3608aa2894719cc051449b83ce10bc230449580862cb223bc85b00f511d60208b8888b714bc294893c87631a844e58879139e213c4e2891d19a2270c0f7862d08c20fa41cd8839119e0ec418e84c90a5e18ac330865d155214821cdc63d053d0d063fb89c318ae08bc528428d8936175205dc8bd0eea259c0f689a7085e10b486e8086810744dc792827080fb450c22d407b8bb201dc25686e5124d017e7d083231dc61de4308875900da32c202ac27725dd001e003807d1022147441840078a3a2da403d8afb01062c9403e839b138a270c6688cd318ae4bec02f8b651a0a2fd41c588c301761a7c1a08733000e504c3cc877b06f60154188822910e24d8c146437b8d8637da02ac07d0a3a2da403d8afb0736270c5d9800710062c4451089c518ae4bec02f8b6517ea02ec34f8f4903e22d540418b25065212e41a08d050716272c5f28c5f19a211d4467831309de0154234846b166e04bc3688c2106720dea23aca2108ea13bc7aa80ae83e31c041898494800f0d04399851d16d2017c5b280bb00fa01ec57d839b1386315c97d8bf51a0a0e0c4438cb9138a334c66888071442001c40c8d3f102a1bdc23b81f111622d5441b90e688ef1a7c188802f04524c7c9b181a118a2158445e400780be2d9405d807d00f62bec1cd89c318ae4bec5fa8d05071627143328477000e002c8ce8e5d0b8111de03e88111f6214745b4805f16ca02ec34f807b15f60e6c4e18c5725f62fd4682838b06ee273c42789cb17ca27146698cd114420fac0f8896708b72aa413841f1848e01ec28e807d01062c9420e81f10652382a1f5c69f26c61b64118831310263144277846b19e90d0602f8b65017601f403d8afb0736270c62b92fb17ea34141c588c313962f944e2886b19a2020c4088b671df6364406982dd0ee102ee28e807d00f60e6c4e18c5700be2d944e58be501062c944088b6301763ec41a08817083a07c41948ac316ce0fac201425784ae080c0058d7088070e94ae780d287d704a41c9824701a50d0603e8b630176199403d8afb0736270c62b92fb00be2d945fa8d050706221c1bb88d1114e273c4278bb3138a334c0418b2510261e6c5b386b51d1a2c4418688031ae62f441588253060a08d4232834103de3fe205dc05f16ca01ec1cd89c318ae020c592807d1032205477d841d03e21e645b3832929c21dec35a875b23ea01b41ed93770ace20f202fc083164a01f405d81f100be2d8c06bc6b31d19017e03e881107d63ec45aa80bb085610b428e8b6900f62bec1cd89c318ae4bec4e28cd318be288402f8dcd0cfa377c8ce837707061c8444380d701ba045202fc07d00f62bec1cd89c318ae20441f58fb1102a2d540418b25017607c4194842d25f627344bc8cb9138a334c668880714423a345e686bf0d7a2d9c20180af0f4225244b5838b0876110c02f805d0a6e2b8a221c5a32286195a21dd11b09de364401782290342169a1f5c07d017607c40418b250652107403d8afb073627146698cd1100e14745b48a2107d62b24094839315c6424459b8c2b16c610ec5a38c230e1a3a3221dc22f0c9a1924249890a87d7177403e80bb085610b403d8afb0736270c62b92fb139a25e466489c519a628840f78cdb07160e0c44382df00f62bec1cd89c519a62734664807d1386315c97d80bb08561774216897903de336c1c18887060e0ddc4b581f1083a020c592880701c6196489b8656860f0fdc0f5918902390b7e90e8631023a0fd48c440e386523a345e686bf0d7a335c09793b7072502ee03e807b15f60e6c4e18c5725f6273c42789cd1992272c08c8083164a28844b38cef1032205c5aa865901762c441638ac903de36fc23283f5120e09c416f80e3279e3a3216fc51d057a2d1a163c129065240842fe84e3279a40341c98edd02b20b1c0c1908a857b04f490e8105128102ee28e807d00f62bec1cd89c318ae206432c8cef16aa32cc4e7884f12ce4bec5d989cb023227146698a21061a11246b982b106ee041413880bb1282038e74385fd166e12e42d0855f09f502ee03e807b15f60e6c4e18bb31006091c4e7884f138a334c18682b11ae6315c2248cef16aa205c3cc8cb325f6020c5928a21027a150405d855b123e2d1c34e86030bad01ee28e8b69175a01ec56481ef0a3a2da403e8a2118ae4bec071842d057a2dac3fb89cd139e25e44278cdb103e0ddc1838651226e09c215ec07d18ae038c20e807b01062c9465282bd102a1e6416f80a7083a020c5928ca506662914204807d03e201ec19183931e1a0bc413283eb01fe30fc74643eb994a4784a22905305461acc03691f485bf038c20e8083164a32941998a4500fa07c403d832305be47848298c2b1a562d9477d8b6685bf102419180ff24c6025c79d81311d1a0b7c2fe8c3f145d0af662b80e3083a020c5928ca506662914204807d03e201ec19188110cb23ec415e83eb093e478407d926305be3a346ca809714ee274a1f5c27b1332303c62b9053185634ac3b88b6485bf03fc4fb9262857b0d741c680ff03a2498a071c07d25f601ec56480831032205c15e80e316d50af60f7851d16d201f451087f72556273c1fd884f08ca0b6c18340e383de14745b48333100e1fdc4e7884f08ca118448382b31206) (ReplayFast.packedGroup 6 0x5ba0bdc66922c505be02096850062451c00b8043000250d40cd949882b720b4025c04b010904e600b9607008502f600b8043010a0c549138ff520d64132025c0170086012cb4280d480970d942764035841a0b0200bcb9f009602f40e48035002e1fc409c901b0a0104e64178031006a012c363800103923abc00b8085027220b40208cb7197a27a43059682827320bc01881470272131402584f1006a072475780bd002e0214020842b196e50644f48deb29b504e601a81c916f2012c41780310eca02f45ac8017010a2e74416804108563c1407383f9159a5a1457f404b8fe214042c38017010a10ac14989e913de239447889611bd6213c0bd804b0272056c18683f924fa48dc61989470562096409f8253113e08d40b7872f21ad056e01a80010ec6005c042842b017a072457f8af914de224456b8f1317a104e614989e911e225840bd804b006a00048ae8017006a05ec0008085052627a4478896100965a1419180bd029625f409c829313d20724478896102f6012c01a8001000e2e346f5803512c2204405e8a33237e056a025c0350002192c00b80850856204405e81c92cea28645a589870096227c57b9599006a07247369675017a005caf489f282f7005c042842b0526279c64389e91bd6192c0e480bd006a2e8c0bd81e92cea2d1c50c8b4d16962d14a34880b1cd63bfc62c864707f60c6422d41e9806a005c0e4947d0526279c6438ba302f627a46f5815b1bd623c400b80850856072457f8e3f15ad056e0e48017017a00d4042968522ba52ec073815b04fe34bc566417b8c96204405e81c9006a005c736912b234a052c19196850c7e001c09cc17b0fde50bc09c86b703d10a4e0e48017017a00d403f966684ff5a14567414b81f6216c0a540bd839200d400b827f105a0104a3e8035105a01040e4801706ea20bc13f80bd00620d2c3008001286a066c4f396670cb2301c8cc8eb5256e34dc07d8905267a2574253851f089e0a4c03a4375806a20b402081c9073a53bc1a5827f105e00c40008017286a02143cd82512abe066c47789e706ea40e421c439d873a20bc018834b0c0200d413f80010392005c4168041286a0214215899127da205c62c8a0513d2279c2ab92b702de2614643886b0912202c75f87430da6068c0fe88dc873b20bc018834b006a09fc00081c9002e20b402094351cd219c440b434b806a09fc41780310c96072400b882d183a010219dc8c905b909fe5cf8601218e50bc300827f2b0e175213fc6010392301c2fc859522ba13a210aca7f04c507260e49693173d072600b882d0e462e7c01a827f000e05ec67c82150392320c3418bd9173e005c416827f000e05ec01a872319f208540e48c830d063a8c01083a11e4d072600b8b9f0e4620040e483a10ba1072600b8021073a2e7c400817b006a1c8c4168cf9042a00545da882f06620624322863303921fbc7a38f5f256a447210ac099042a1fb435e81892c2109fe417834a83a720bc0d5c01305e5051635d829d0c421d243e24035905e00d40a24137826e1c220bcc7ed09a504de2719266806b074c89f8035026e060c3d94137806a3d5436083d5026e1d7c23e9135006a3d541ea86c1026e1d7c23e83230f2d04de09b8f38828f004c288413783a600d40bc87b2806b074c3e8803503a614cc7aa8137028e176425083dd00e9051e01a81d30a6604dc7aa83232622183c0a38297192201d20a3c6c10ebe11f42e84137806a074c29986c1227e0cec00b827f01ee06ac0a3813707a21a240ee87b284ff00d40e9853304fe11f42ec427f806a074c29986c1227e1d7c13f80071eaa0f24407834a87a311e43e3433b83a600d400b913f06760f440be853287a318042e88071093a129423d95a70ced0cee19d913f03a600d41e880751d6a114c2738533866237fc38444e787a201d425092b688a7030c7aa86c10a7a37e21e8c33b227e180401a82970ba23ad41e883dd8fda0cc423e9520867718040e980350e964e441ee8f3900de0cea1e9cb950ba1074e41781d3006a3e84179827f853a0a5c0bd88ad002a16448ed89ff07aa3d520e9c0351f42074c13f83d19eaa030c1f0427f83a600d43f6832306621d8423e85d10c1e4c4482a84e683a717542ec860b11965a0201ac017006a0f441e981d31eaa44fc0618d2b04fe17542ec860b2d010e668f185d8869718fc0184035806a169a179c511006109fe3e39280806b005c009817b08a600d41798c3d258614fc31b4035a27e004c00b85330c6618dc2a387090ac21aec0bd80170d0613b41ce8dba802f169c56e85a7173e0ca44178017072e0e6401a89312c96169c4178329173e1fbc00b8399072e00d44988eb5014e0e4c10b818908fe165a01ac017072e169c1cc8b9f02f610f400a91db20aa0d2a00bcb9f1b760ca42d38b9f0fde005c641967d256d005e2d383290fde005c35c86b30d6e28acac3827f0bb22e7a00bc5a706522e7c3f7817b002e1afc35e81890bae10f48ed80348baf0ca4afc94c8802f169c417803106522e7c3f7817b1456175c20e9433042e1b1400b929c8baf169c417803100260dc403f800106522e7c3f7869d00825474782898107c61b3c366821f0912224c2ec93e320aa24e22e0d4c91b2a01bc0d4885c8b4f14442c3c82f006115863078d768a6b32fc138452986523d5489f812e8a3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c14e87b10ef21ad43ac8047088a150c00a4047802200b402381570f621de41bd86b50eb201b406481d910961bb439580532b3e32c41a9840706ae47dc02f861283b31ec43bc86b50eb2004c8f185912759011e00887b10ef200b435a80c9008e504430c83d31bf5011e4158c92805b1ad43d887790eb2055c009802d0e561ba4023884a805b1ec435a87790eb203240168067105607643f989c31972004c00389af0b6e18fcaad41d98026001c31f8e3481931ec435a815703b2209ca7887b103b2209cb0c87790d6a1d640ab89fd0dd21bb482b872b0192535a0ecc7790f621ad441580670eb2055c009800702ca1a1414e82f123c612cc3f989c3176607641998a5883b318fc5be8b051cea040a016c1330e3a00b20abc77907e1019e008882b03b1007600980070cb205947db8b5e8037019c22083290026006c04a81570726096c178826107b20f846be81a90039055e00d80990882004c13382f505324e7c0ab812f1d1a17c423f872c83e700440ecc013032b3ea45c341578036004c04c844104ce0bd411a401b8652004c220801b032a3a440ab4195a99207640ca41ab96ea06ac5be401b865211041c9801303e60834109801b07c207543e8939e841b019c0f991cf065211041c680131e6a0f648ad835525864d4c3a941f3865211041c987ef042e099438286bd0e16335c9cf935d0b1a048687d87e280cf048419484410726019c7868a9105e20ca422081f30725019e194844102420e4c033821305e20f34a644067865211041f081a902420e4c0098d07041a019c0f98165003e3b74105801b1ab61bbc04b85fd0bee141c274406780ce04840d48d07065211041c683930026026404a825b05f20bac130801d0aa2096411e872b0fbe57ac2748bd50022004c1d28e0921f908f63f186ef0ad608f42d585050bf109661a9881c847b15ac28985aa841b0ca42208393041a07cc11cc2f9046b2adc9cf420d865211041f0839300261ae4105801b03aa08f20f9c2650f6e04cc38e939f0b2a4f649ae412188820ca4009812103e60f62090c12108820ca400981d905ea4e7c55b812f0d6e3a320ecd4c9054601bc6ca412188820ca40098157053204820abd417003504860338121273e055c098820c82af019c00981570fee270c65c89af020a004c94b800682af00440098fa88243004400981050cb205947d48013000e1fdc4e18cb91f6e26ba033c01108820ca40098007170e0764090939f02ae006c14c821302ca0e4c0338b5e82af11041948157072608d47ae94c8846b0ca42208157072604849cf81d9002608d417883d903520074061832908820e4c1308099156e08e42748243192508e6008832908820e346498e091d1a107c1d24235865211040ab8121273e076400a8595026641fa0abc4410652004c2e08011020a04849cf865903b22e1c22083290026026413382f1051e26b411a87c92b623654038854d04722d7c94e8dcd02ae431c5a842398026001c2f98a8d0ea108d600984410132099c1478121273e08d420d8e750d6e04bc55b42358242004c04c939f00e215340098ab7025e17cc5468752824307642208329046a048411c94c905ea0f8211cc0131b2a01bc0d48ed3152104860088799170e11041948393048e37143e58b7d1de2048211ac1d908820ca4009823500370f6400d83e0846b076417a820d8f7a00520f4c31308b507662208013012e02540f481d903a2099c9cf8a15006a086c3e887d30dd107a62208329072607a49cf93d903aa385a0f4c011065211041c98247170e2e0c3cc81e919ae3b745be8ef128d507a63db8329003e110481e839283a7004434041ab80221e645c3946d0725069e3ad806d0eb1064e0088329170e288c9618cf11522194c0d3829d06ba09941ca8a8682df0d9c4d9414b9c56374a09cc011026b18fc5c340bd8726091c76540a79d1a0ca404280cd0312060c00a843d07260984347924f0bed012e56a860300962c748118e0902523a342ca84831aee0216194821724ba0e4a025cb8b15aa11d40258b7727f22c1c1868085019e275457740859fee2b5203fc7f708e9012e2bf8475160e0c343fb89c519a63fdc067915f01ee137a021c2391c4d010626285b71bb900c62129000804305ac0cd401183a604e4010882f0a2e5a1400840178026001a008c82d004206ac042882f0062012c020820d017a0c8400b807f26ea279c4f48deb13de213cae58043154e1e6c17980111566228412383711832466c09a814b014e51dc1b68691083236ba042c021010a05bc1cb89e5046905be0428333105e20b4020915d032605ba042c5a70356008400b80430026004441780410c1600c46dd8001072e02144db81e9062a39ec63c41ab804206ac11ac011153107a60188147017b01fc05e41ab8356182c7ad851e835720bc010804b035600c403f802103d2451c05ec041002e26dc05e420d8082005c0108397009626dc03f80bd99be02f20f4c021105e5a1428b41c98d660c9c615419b8c7a26aa0b7c0310c9638620adc7ed058904e600b8574809720bc018815b02721ca400b8043105a320c06a8397009504e641780310272056e00890fc827320bc01887f102725a140ad8acd0a0207bc00b8043221e114448a415b905e04e4b428017105a01040ad816f122618248a395ca82df010400b8043084a) (ReplayFast.packedGroup 6 0xd32201c6b50f690fee35e93d287e30ca46ba43ed8f722e9a1eec7b709650f5667481fe87a311ec66543c5820a3eda1d2c639000d0e8e3f984c5138632e45e290e70f4a1e9c4ed439d8fda1afc13086bd072d0e6635b86b9025d05560f7869b02aa119a1cbc12f07250e1607d80e886ff0f94aba40118022100a15ec01105790de600890de86eb00444194371802216e21b6c01114250dae00889e086c70044533434b80225612034c01100d10c9e00889408613004423742fd80220de217ac011229d0bce00883ec848b004412242cf80220b3a175c0112d410b1600895cc8583004464242bf8022402a151c01125150a66008960285270044b18428f8022536213fc0112a6d099e0088e3a84b700442f042598022352211ec0110c2508d600883a2842700441d2420d80222baa0ffc011146107d6008861683b300445c041d780222c620cac0111061064e0088b86831b004459f417d802218620bcc01116b905de008861a82e300445a7416180222c0a0afc01115a1055e0088b7a828b00445b9412180221cc2036c6bb145d017e97d88c706ed00b64638032802700b4415806d00be004a049d62b0201004e0088013032a004c00387d70e661fcc4e28cd11a6226bc31f87f3138632e433685b7139e213c4e58be5192e27146688b7515da190431e8a1f252e1a7c265924b01721eec1d681c31a4e22f202fc05f10561ec400980930132025414d8121053a1d6c3ae87ed0d8249fc06183990ea504860088013000e00b4415806d0242051431f8b87165e2dd4576815f16090516008882b00261d4c049809900be1ec404a829b00da00b41908f551506013c2ff85d90e620d8a090c0110c7e54da049c01100da00b43d88165104e024c090801503ae051421a8730828b1ec40b288270126048400a81d700be004c0a292f700e6159418441458f62209c604806d00be1d643ae9321145e0afc62987e282430044036805f005a1ec426c858f0b161cc43ae87e3057e2a3a049c7b102ca209c02f812101260dec5ef8c090bfa051436095b12b0e59940fa81570eba166c1e282970b4a56a20abc1450fda017c3d885890eae1f8c88a8a8e828b017c3d887592bfe0512049c7b102ca209c04987b1104e01b42fe837f070a1fbc36184be828b1624547412180da20ac01681208127024c225412180221cc40b280130bea17fc3a9406d80be1ec4036837b0c4204845ef816527764e7c1318d16824300444158013032a1ec4036805f031a04848848d170c420dec131939f048e0e9c293882b005a004c0038147146a2dd45af8e3515da1fcc2db89c51396270c48e8c97197218ac4fa801d0c7a19040de90c9026b14d40b8412180be01b431087b1031a1aec0098ba70e4a3e0c26b8c0925ee0cc42b2812080db017c3d886bb0eb620ac016806d05e2084c13181f30fe6271409683211c2904b666981472639044e0b29273104d01b6008805f031a1aec415802d0026345c24081950026001c31f8b2f16ea2bb43f989c519a628dc0898b0480bf004c3bf806d00be1f643a48b8f15122ff2064d09b0b91017e0088013000e00b4415876300da017c79c80c9032903be08a84cb09fe2222064c63f03222cbc5ba8b5f1c6a2df43f98bed0b6e1a7c4e19019249632e418e909b0abe1724576405f802201b479c8763105600b40098007019203bc09a813d0322004c003812d0c7e28d45978b7516fa2c6c0a2805f0fe62fb42e185bf0b7a2714244831519a63f6458283e5119905165978b510b5e017a096c01302521fbc07987530c0603dc7d540ef802203240368763105600b40968145028e2e1c59787f91cea03ba0a2c06d1056004c0038ec300221ec420e882702ca0b4c32c802d10561d8c79c81910026001c2118147146a2e1c5ba8b7d1c561a7c3f990190c7a272c4e689cf17ca25e4427869b1af209c4a5b8376825b004c003812d0c7e3ed2096c1390fea27144e189cd139e2ecc664884f0c7e28045978b7516fa2c6c7158b970db21a7c12983151ace05e480c40ef938a273c643884f246a54aa074c5d50bb217fc91d40c98f6220ac79c806d0fda1b0c36080ef0e9a004c3ed80c90d0a209c2cd8ead09b204bc54085f701d217643a940e9802203c4074861a81df004c0968177019a03c43a940c980221f743a786c10d861fb434e806d0efe3ce43b1882b005a1ec400a81472a6e00445c38447025e0bf46da8a2301de0d840d480cc80db004c003863f028a1f643d88f3900da2f7c03381910ec620ac016801316ea2c6c0ab816101922df20b0ca350026001c0b08e27160905e648f851b17a216fc22e920882c31fd44e28cd10d3e1b3c18682290462247c41c839a82af3ce4033877d0ec620ac016869d0d8605e49618a22828b019c79c882b0026001c0a287ed0d861b0435d874f02f205f41f0841d0882302431f85730fee28d45af8b1b16fa1454436414580ce3ce40c88763105600b40098007028a055c31f8a3516ea2d7c58d8b7d17da16dc34f87f31336406492589c3139e132c0ff83191972213c22e92970abe0da436c827082af051400980070c7e20ac3b187b10ffa1df479c802d16ea2df434f8192828b1ec400987d90e2212e4033882b000e18fc080ce4f16bd03260a2850b002901b69cf865302c2059202fcb7d16360dac5ba40478d461a94080402d805a)) (q (ReplayFast.packedGroup 6 0x37040af4513a096159c7f59081097e249c28981a91d7514ce003836302ce4dbc40c4521901e0f8c23a86c703b21f3c9bb840d0102057c245817906d6137c0c681970a3e17642ea8feb0942134400391d705474e940c38189176a372c09dc13b0545147e23a80cf0a363a3414c8fbb09c9146e35f86bd01d913960b0909903ad065e0ec815706f2065ca2444df8c1a3312245c4750d421b1c0ff8603230a3fdc2e8818d1fd61284268836301da11bc23d801505a60c7c0ab8d111df638244f791630532213c2488460863f1afca8c408188ea04f418f841d085e10b414c8081091627a2040c1d909760edc0ab80811df512ee19481d902f2512426f815689170ca40b0813d11ca37ac8c4848b02f212ec26fce8d0d7e1af40c484bda9922adc25f44bb83b21a840ab8379289252c44f3818d10d629ac25385270bb21d1c82a8eec891707fc8c2818d076e055c1bc92ed19ea369426143b79d1a038c35f839d0d7a11bc0c48a14863f04f423a8dbf1222315c40c80818cb20d8c25f856717d5008636382eb02e2076404987690ece1d8c01083b70102122a141c32908120c7a0f4c1d70cbe07fc0b08c370006259c41c829e810311d432f842d1036279c435891d13d212540ec81ff0c821f3c16c829f02c2227432086a10102188c8d081e911b502060408747050620e40cd863511b5122e1db86c705d605c40108495012611d432f81d90ed21d9c35081ff0ec6122c296881513d2279c472886b0e8e190440787cf055a0f8c0b088c905120c440fe833c89170edc245449183da079c290416d83fe19040b6448b8d8e0bac049847503b21da43b3876309150efe19483be8917197c0ff8641101e09dc1f1838b085e079c97143b78d8e0bac04984750cbe07643b4876703fe1d8c3d087a3076e190440c880f04ee27bc1f1838b109e126a1dbc47503fe0eda1dfcb9302522e4474643b7885e0ece42683b0873f37647b9416d84ee0e2c6cb849a8043024c23a839f012611d421286c705d607643b188fb00421cf4313880f07c60efa010c09308ea109432f81ff03b21d9c3b484bb103627a4435891d11f60e9c36382eb0d421d8c3a38285050e1904010819b101e09dc234816d076e0ecc1c58491091615cc007818d09be29aa25dc91d11f6197c3d087a30e721cdc3208277071605b431587e90785122e3b38769053e09dc35083bb077a1cf4142828702da05ac41c838b091612ec452449188ea125421286a102c20c3c24888fb0776379439c86252141124623a8495073f279c4b640938d8e20ac175400180024f84000839f0002005c24893b310562e0c3a880171b8603e410f809328521834702449180021fcc4e28cd11a6212444158ad289231fcc4e68979138632e44e58be5138a005c94b8a1f021212443b387692766196c32082710b6e28cc26684cb14aa21943cf845d040a4bb2248c82b1705111e0398926835700742808321002620ac000801b05d62dd45c18a35165e2df43b48767097a170c22381650356408c3de91c515a6209c5a0841d1c561fec90989cb139a273c1f4822117ca332442782d911a6119444080e500920c143cf82d725d9111e280801d0026000441582eb097a170c5c18b750ece1da45be8a35002e0b4c22382f70f7e2b4c715882715da1fcc32c89cd199225e4320849105b2091c440941314ae1e7443244bd802e20ac3a841ab82ca1aac00a8827026206aa248d30f15a60c8400b844707262bb4082902702922d04067863b05922d421f6d1ad07190e263e581330b160e220adc65b0d4216dc3f989c51386492c48e8cb9043a0c74320911b08b60082089c0230fdd0076415801c820318ec00b401d8a36006c2808017003a1aac410815b022639dc175800116ea0fb45c18b2f146a260c5af8b410ed21d9c080803f097a0c7418d845d0763190413843898e3a509c5474113888e1aac27281130e35056e41088230d5610743598023071200045698a3500362cbc5c182eb16ea005c5af85b715da1fe41d8821d1385008e1ca815a803b146c00d85010642005c011851f0d661af435f82eb00022dd405787f50f6e2e0c5978b5f146a1da43b389c51386273441385b70cb6247465c821d12f22adc320801d0bce116c0108061020a131c88d894d071a0e540a540238922465441392570046005228fce750a01146e47185008a2f190413b41e18d663b020ddc42302da0efc1de845f08c20aa414387e9063a07840dd845b0c5514563538a0f28111446353879d189514064158687002d047e08f801480b31c9402c415b8d66056a17bd30f05ee0cb2023c7e5008d000e188800289ff1b1c69444ed8fce265a02cd09100b1069e1bd81a6869b1adc1a644e98c3a1a3a273c61d0a9d137e30e8550831f18740c744d38c3a1a22003c637000d13463178006897f18cc0034481aaee001a0c4c189000d05fe0bf8006830306040034187830e001a23ec53b000d11ee33f800688f31514003446f8cf6001a180c547000d092e29f8006808f1f9c023419f8602243a032c30f00c9009601288528017002c12540038006067a049c09303250406080819288d7007c3ea44538fee05c2228ca230325054e0138152889f03cc725423f88d608fa225c39509a11116650891a886b00a4474441f8056237a20dc02911b91016039840488331fcc0bc434d99ee) (ReplayFast.packedGroup 6 0xdac0bc864d0626064c3f4800d03b20bac1fa82b506be138e415847486bf0cdc488835f085e079c231435f910604544269190866f315c61c805e85d707fc0c5c56300c301844d48776805b1fa40bc836b005a17a206dce7701b5024e82a85d9094a062435c8e8c8043062c0c4400d86be1fa4006802103b2024c23a86c705d61da43b384e30b0e0c44189858913d2255c2c583370672037c20f92b08b17193420f85cc8b1307fc31885668b0f1d8c36382eb001a12543e781608acf205c3d18550806b30f460880348aa34bec659838a89c70c2c24a84750d8e076420e829909c615440b08409072a1ab4968455183fe0c44189842f085a156c3d08669102a279c435864d055a09c4464845d051214ac5f944e3885e10b420e85c30fd20c2c24a86c703fe057c24f816101ba0c4418986310c9a0e2c20f87a10cd257ca24fc40925a2329407f905306c10d7e36382eb001a125401085c303b2024c23a87690ece1a840ff835f02ae0de42a885b30b5a05e42b3841d053210ac216842f0652161c0af84e302c24b44829849f2565138e0f784e301ba22344f381491a0a276c08e458782520cb41c9820d02c2091c117965525d9159e01085510b6216cc0ec86a1012611d4006835f02ae0de42a6876903fe0d644f489e71bd621ac1068f6d25da33d426488c512860b745f9857b1ae11546049847506be055c006802103b21da435088db13d20d6423a81d902ae0de47f986690cd61a8448f898f11b626742a6842d0716230c2a782890406034a2a7c38b12421a845f98d7108e62a922a6c65f0b5e3fca1afc0210c760d7a240c4dd0e4a033c848815f01ba058420491e120a6014477383f086bf00840ec809308ea1da43b386a103fe12040bc836b0b5a236c4f493050c9a0d7c40a44818d8e0bac006849501261d8c3e78481083a0edc14c44818042024c23a81d90ed21d9c0b08481122a27a42a444e398be334c271454982c207fc40b8cb30a861e8c248934904e1150e97d884d102d12063b4876703fe255c472848102be138e06e90651be600bc13886cb0c861732240c9850d4201640c68d5d04190f0e47288db0b8e00bc32143438b86057c0b9c327013b041490e400d8d8e00840ec809308ea0bac3b487670d4207fc3b1854d013a196432f866b0cd212040b0842507862394271863107160a1446d86a10b6616c4006806105b2251444e8d7102e6150c4d0400d8b6216cc35083ef06860eec11488ff001a267c4a28d7089c7239435087a311b641e42d984e2878705840ec81ff11fa26742a483bb07860fbc1af454983b207fc142855a87870f0c3a381670a4e0e92271c1ff07160c2413b82290685120623a86690cd6197c2a681d90d4207fc21280eb02ae0de41ac89e913ce236c83c88fb10d616cc2408285050e0c22240c3bb1ae20fa449f40eb88ea10941b5865f0cd219ac32c85c30d8e0d1c0b481d701d633dc27185fd020a08243cc881713d223c46ed420988d2075c35083fb048e098c106854905a608242d9830881d70d1c2e181ff0fde1af40d283270bfa03ac066848127760b4c2ad41a58fde1af41a396651ca60d2a0b4c3210a9d02763b181d90ed21b1c17580930042153435081a502d215440b085670b8611d42128321074e1d8c04e815f0c761fbc1a386bd025e0c9c2ba8261071e203c1f183551b82033448981671d7115d623d846f002902761908395065a0bdc98781291d9a02722b3c47502f216b421288db28bd154623a8551084a31042b2455188ea1094143873908ea1da43b386a10aa1159651b820c82d305a423a437f83ae10c41d3837f1ed106760ce89e882d3075c3b487670d421d8c0b4828708623d8c4f388fb0ac3365c1dd416983ae10c42a887a10f461ce413e81ff0b6616c432184c904e205a41f48a6c8aa307fc85086430c9a09c20d2c6c705d607643b4809300421d8c3b3854d02ae11d40ff8ff31df616cc2d889e711f610943268271101e069422e454d83b215342a2c47506f20c3c0b083a700d20c2c72289e913de25846f5884f0a8a19ac334815703fe156ca79820c8a8b11d41bc81570aa211d41ca85450dad155e0ff817915261934265893c8a8b041409485448a9b0c3c0b0831b074e01a418e830b0b8611d42a689ef109e044c23a855182be203c1f18dc08a9f19641b587ef068e151e35e85468a9b10947bd8e4525f632cc32c836b0f460c2423487ef068e151e011812f064d151685581788a8724041e1452183aa063a010c6c705d605c40ec80930ed21d9c3b18021101e14841d585430bb2175428984d1000e07540d48f9322ae55346be454388ea125421281d902ae0d644f7884f07c614fc29d85d10a86180c29a454388ea10940ec815706b227bc4278179032e06343068534875711d424a8425101e0f8c3638533035e14fc29d85d1075612fc0b38f8702a205e467789e713de23ec427828f01f2150a0a8c6030bfa41542718150875712541f184750cb216442a28bb50d06005430185f10bde057c1d595511ed10eae1be8261225e0eac1c78c3f0425151623a8495084a11ec0bc8cef13de213c2a180f901a9150e1f185348a7f1344a6780068a77412c75595ef097d14ce23a880f07c617642ea851309a2001c0ea81a922ae001c0b38363092a1094299881903ae279c4f793ef11f6213c14780230a6b))) (q (q (ReplayFast.packedGroup 6 0x142a0d8c181036109a612584d084cb060400342638b6e48344638679257a32a4195425b9636006c5974239a6ee0f6a11ac189097d085638e813321f60f443f141e583ca22520f1c8c7122d06ce359871d149d067632c84be833303cc1b895f68317203c0b2cd870bb101061b5818d008205e2002c00500ce11d209cc23506b9014e70495b7204500d6002823908e900b606389b4801b1acc38e905907ba1edc373823b04c604cc1c482ef0fc614142b64005801a00d40b88053000a00b40b040618d661c741d086e6805b05143b1864b0326249c407832518550016029800d028a1c7435981d9005a00d41068005092a04e40b880610b5e1c244df89c108f6293a030c1450e3a1acc106813900c219644e0870880c308340308170827305c40bc836b0b5a01862b1813911c219340ff864b2012018209ccc57119e1cd440a40ff8312203c35b877326ed014e1bc8157006a05c40ec802d001a05140298495018a01dc2a683291d1a50bc35b8399031212fc2378575058a4fa203bc20d1022075c14c807680430ca4746942f0042304450a85752c5a0e9426c8a84818b05e41b5961480a708340ab8379005a014c0eb843100ef094479f81d680a70764016803502e20de40068563102205140ff80d500a60e540af8e45084a27bc42781e280a7055c19086a700ee27a477d805306d501de19082bf00a72fbc06d40438d6e12943734035801a0764016804300a601dc0ab8379006a27b44bc89e711f627a46f588f10d4e057c0c981450ec603141b2825b01fe1254448818d101e4ddc25690171a5a05e207fc425032607fc3b1880f07c60ef41dd82af01fe15740cc806081ff450c0c540c590220a640eb8bd1041901de029815f0086064c00681450ec61acc03b871d2d2a1b9a03bc49500ee05841f284250d661d8c4078ecf22a21c7410f81b30dce3fdc252817927de33bc0ce81d6814306340ff8179223618f40b54077839e1acc07c88490e4e3a5c03b8ff7014208ec37182151fe1024e2a982b520c1014e006802d0086014c0b0856303de064c0a281ff0ec603fc049806105724e2c981409383de04f40ec881103220664407809326ee12b455885d902ae415498880fd018a540420e829907c2532417882668127058424a914b084a244c47d828e80a7158c0c981450afe125421280530332068ca63405383fe014c15d806080a710940ff80611b820abc96440439022014a01ac3591df610ac12d402d81260ccc02185c3005a057c106803508ea00340a281d903fe158c09c8495084a078c488816518ae01241ac818d039e055a0f1c1ef2606440c23083e900c105960f789151222223c62b814f0a86068443d80e4827300340a28093008600d42bf8194812700340a28043041a00d423a802d02be07bc3f381d903fe1d8c0b080d5061a0c44189849503ae158c0b2815703c204e432c865f012612fa0f0c3e307f2203c0c9416582c20c340eb803501aa125400680d7028904e63cd8efb2a02078c4f489e713de10b444788e510d6213c98184670272036414f8271099223041bb82890a561d1a09cc14f04de0d1207fc3f507ee0182021c02d02be07bc00681710086058406e81390ac603fa09cc2b9057633fc98140ff8c9607fc07f4043801a05140f0802d02e2057c01a847503de00340ec81ff02ae010ca8082bb0ac6192c07fc64d00c1010e01a84750ec6109424a87cf032900d6006804303ae0c340b08069005a005c1858145046a04e42bf840906ba0d6c07f803480870594016830b001a05140218161061e1254746844107320296109838c808708e40068145002e18fc02180a5032508e60f9801682cb005c006814502ca07ce31d817082cb07cc18580a50afe058418681d70fde30ac5f786b702ca08e413241658882099a052c49500d20c3c0b084771ce900b60068145005a05c4175846b002e029409c830b08c611043f786b30d6e1ae4875839304ca0be413440a58616180c70493f9204604a42ca816102ca1aac1878393092a0bc400d8a911d1a4ddc25680a488d70bac0068145005a05c418584a908d6180c094940f0fdd12a60168171001a05143b1889088d705e409e82eb06ca00b40b8847504b61fa4006814503b206340ca8ffd02ae035c231c495061e05841afc84901410bae0168171001a05140eb8069061a05842bf81f3032908f607c87ef07fa479a016c30b001a05140ec81ff005a040423a823d0ac618ec3268c2b02ae0184175841d084a0a6424a81291d1a44f41c986b704ca0bc40c483e085d70d644f7884f1a4d0ad613d937707b108f60808053900e0652016c02d020211d2016c13d0c9600b40b0800d03260dac3b1805313d23dec3e7849480a7064c1b581790fd21d8c4b085e90f9e04142b1819306d6170c0a2849500d210947bd8395069a02844f7864d109e05140ff80611a4a0ad415d823d00a634d4231402d801a064c1b5830b028a1d8c199830f092a0bac4d1882b08ea158c3bb802d06be27bc427869926050d7e0bc92fb19de2054463841d06f2138438e905909e211ac40e402d861a0c4c187849503ae20ac23a802d06d605e431d8509101e4ddc1af896113d233bc20e84ba86bf0c4c188830d0fd207fc2f385e9022a2214277911b099606340ab84a90ba500b60bc87e912ee25cc4b08c57187219e401642eb861a) (ReplayFast.packedGroup 6 0x3dfa02dc0390812003c207817f06420b24166801f01221fdc4e7884f139a25e466489c318ae272c5f289c510d617741b2855307c6170c40380b3083a0c940698ad516622d0c5c282a503de108c210851108ce0ddc57388d112d60c1402d865681a710bc21684252a8254e45608a6903de336c04388c92b7254fc069854f04063012192c409001e103c19082cd0fde05ac3c7809104160e742ec85750a261342166c7ef0f1e092c3618f5509a204bc23d85750952310caac40b3938a270c4e689cf11f6315c664884f1402117c2308f7f24ea07bc0f680b315810b260bf8039001e154c20483e3003e05f41ff81f902d61fdc1648733138632e462b89c5123a08440c782cd00334b3c21280190b063c8459142c9938632e462b81f90422063c16482cd96622d0c5b084210cb6287c94b911b09821112164c41d259e0aec21288131dba0f1459142119386273c62b884f1b7e063a0b5c13902d617520c7cac71582343c56a4019885e10b4212838b164624845038109003105fe4158039081226dc1f1801f02fe063c4db926c82ff05fc01c800f08120244208824b0a7e0c94268800703aa3e4c1a5417f807210244db83e3003e05fc90984ba82ff007c01c8409001e02443c7855308220f8c09c817f068e082c2ec8513064a0d2a105c34f02a105fe3fb89cd199228044e7884f1386315c4e288fb136e05fc0c7d21315a905feb3388170cd6315422f846103da02ca09cc18f0ba900e6ab7882b007101ee20e92d1136d00e603d9401007101ee21b8039059200e421b817f00f6007c407850f21c21d8c3c8813906420d8410f82cd1b6a08442ec84890e2650d43fa82831b16270c0da8e07191904e62ec849d19ee04e20bfc039086e01ec00f880f052a17542ec87630fb21f44244849d0a0e33dc1b0821f06ae06040bf820b0e3250d43fa82831b16270c5b8954128e62dba1abc007209612fa15dd3752b4a31ea14acccf101d063e29f853b0ba1025e290818f0bfa025c0364293970a2ddc58e8b61166216dc6cd41b58cb6197c5b040fb96722d5c5198b6e807355bc415803880f3197c9ba403981f60c844078079007103ee03d801f101e1d8c07d8b77170a313c244803881f70aec03d880f199e03ec1ab87d10fb2007c14982951fd606d21abc17d0ba90aee00f807b101e1d8c01c8ccf0f1e1f643e884891fd612c46c98283036b06d44db87f71386315c9ba8c7b057506d60da826485072ddc5f68b7e836b197c074cc652ccd00e621885d8803f00e4190801f01d20f8c204800f012220340da84a71eaa013c2ec424181f2118a0dac82b092a11d421281b502f233bc4f7884f1b82057c6e180f919de27a44c281450bb212247f58554836b11d419093f91eaa013c2ec815f1fd637041b195d681d300e400f807b0642203c77b878701f645541b04091801e10243c984ad079e294c2ec401f8072007c6e180f905060e54545835f1fee0b2c007817908c606340a2849500720c84415878f08ea065c299846b020a110200fc15f105611d40da801f07c610240078495230a10946e095ed02f1007e0da807b028a13c4415847502be07bc0ec8039064207fc4078791199e1e3c0c880fb06c208341209053003e07e4074817906d60d5c24a850f0fb602421abcf7b13d227ac4f6896110f225e489b869b04e201542da8ed081230fc461e92d10302107427384d317ae02420dac1d9105611d40af81ef036a0f8c204800f092a1e3c2128dc12a0224440ab8c57156205144b683aa836b06d40be880f0a96333a0dac07b00720c844078791199e03ec1c28361003e09020b5c24b0a7d048e7aa804f06c100e601c873310561dec23a829902d603e40eb87cf124e203c7fb8069092a118c1f1817906d6475409189e913ce27bc08888f112c223ec427836f1dbe0eec230845f040607b415480a1036905ae415829908ea00e43bd815f03ae1f3c493880f00d212541f18dc11226244447d8c57077a4b6c0b3824b000d054661f87ee8073138c0eb815102f232dc4f4898501ce057c07c800500f605140b587d9101a1f441ab80390c1a178c2ed821f0da90d5e0bc8145031a065c14ac0f90bb20a5491d416b83b2075c0a88179196e279c47d89e912c223c4073815f01f20dac215881100f605140ff87cf124e203c03484950aa6118c1f19225031a3b7c1dd81972236080c140816b0755054623b807b27f2075c21581d906ae206496d835906c612fc0ab895d186217dc7f581510bb111de0eb842b0cb22064408807b028a0d5c0bc84d3156e039c0af80f9280217640c68feb032e001c0ea801508ee1f64540964288ef1f3c299435793de213c4f48985000a07640a293f902be07bc23083e3101e333c07d85d909123d9203dc789124e01ec23b880f00e201cc1ab8f90897749b456a44a98f664d62235c425129d118e2538578888336d41c74437901e10c607d8cce884f376457743d1838e3a0205dcb3d145a02ea1d0c6ed043e369a1c4c6610715070621381c086e30a7c156883911ae233c19a8f7286bb0f94672435b80ea17540d7880e86933db41844345893a25fa195c69d04b21d6a192c00709a2075473c42f983020bbc7c5818885df0c04360875884ab10dc3d3825506910bae77f82eb0d521322175ceff0df61be412a84c28577196426842b58eb2092c03a42af8d66)) (q (ReplayFast.packedGroup 6 0xfc0c6847502c205e40a282f506d6065c04084d30b6e30dc0eb83291d1a1af435f80c30baa17640be8feb223a2a04875856b101e03341e38183176a0b22061ce8d0d7e1af4194819f1ca603c4061815f199e0784800841d07260984a644081807e11d40bc818d028a065c1b5800f02c2063c667829503c24ddc040815f0a3e17542ec8feb06ae37a426881ad054500fe00787f7138a270c6688cd3197203ec5838a39170a2ddc5a18b610d4236440ac81b50c7a4a5c2db803f223602e48ce84c9053e0fdc0d0813a82b303ec5c2800f160e1fdc4e28cd116ee2d0c6c88b611472270c65c8cd30b86063c14a83e326ee154c09d80cf0baa17640be8feb027a1344001865922360684871893c8277109c5bb40fb801e1fdc4e7884f139a25e44e18cb918ae271466888070276134c9678c7b0f32204c20e81590baa17640be84891fd604f40df83650576203c1f193770aa612842b582c901f650d410586c9054a1b4436682b9067202ec01f8efd16b10b261948e8d0d7e335c875839304c21c3428e42bb95023a320dfc00f0fee270c62b8c7b259e204c4e28cd1009e10e49b486a10da23d943b1880f07c60aec19c803f13b9056600787f71386315c09d8c7b259e204c40380cf037e04f407b829507c64ddc2a9815909120aec1b2819f0d920a920acc13d019e1fdc4e18c5718f6107496788130ba24f8c0ac82bb06ca067c1c88247059906fe067800f0fee270c62b813b18f61074967881305ce1e644e7884f139a25e465c89c5123a334c66883a7100e05f482a85d1091206fc19483db07c64ddc2068553094203f48b994c9015e0264a5f837d01f650d410586c90da21b3411880bb067e1cdc149c7e9107506fe3fb89cd199228044e18c5718f64b3c40989c519a6013cacb84391476078c31e83b08277003c0c78ccf052a4ddc0df85d50bb205f47f583571bd215ac26881ad078e0f2c0c38189274a2adc653813b1b9643ec09087e2837f063c14a93770aa60f8c0078807019e0a4c09e81bf09123fac1ab84d1030e196455b80150ae60aec1b2819f054b50d43fb89cf109e27344bc89c31972315c4e58be5138a334c668945b0da237f446386cd0572460c05d833f1df61fa41898b590cf20a920dfc293027a1fdc4e58be5138617449f18159037e0d940cf951d083a0e4412382c9059b1fdc4e18cb918ae272c5f289c519a63344698945b1aaa37f446386c9260a45fc8c183a3071645845bc831308750b26a1d943910264bb20dfc13d019e06fc15dc7f7138632e462b89c519a610e46558dfd118e1e846cc833f0fd20c341898b0f085e0a9601985e8837f34240df89fa852705f482a83570ba1063e0c083570bb2174407b817c82ff063c0bf424195f22bcc337903484231fdc4e18c5726ea19bc5918b59237e3912105cb0115ea2be457f85b70d6106ee23a816102f2125417a830f13bd06de5708d41007d06be57c866f1495063e3fb89c31972315c4e28cd30b6e063c94c866f140e30e4ae295412236231c525802f0889067e28d8e8c82ff588457c835d164505ae0d781a902b717647f580068213203c206937720aa173c8b9897b266614e400a843f03b9025e26f8a7b26f102467f5911d0ebd023e82f84d0809f366469c40478baa415402381af081603f40b140479dee2fc40378162807341541ab401f835e06a400cc3570bb1003e4158039001e007c00c93f9048203e4207840907c6011c19083950fee270c4e78c571972213c027808f021231ec2308b6103be4a5c08288ba809f007c01c800f0122006412093f9008e1fdc4e18cb918ae370c10f83950642154c204804f012e042620e81b507da2d847bd8b22812f27144e189cf19a2315c4278c7b14722ddc5988b4316c22e140ad86a12a11013e00c8047072a00e4007824101f2104420485d906ae06b47c388ba808f00e40078019003e4fe40488553081e10241f189b7009e023c3fb89c51386273c47d8c57176632e44278c7b08be28e45bb8b1d16622d8418a81b7077616dc320924b0552011a047c785049613440038ab703aa1ecc9cc404f807210244db8019003e4fe4048804f24da0a4a027c039001e006400f80f90122154c20483e302d617643c7851309a219643fb89c318ae3da451c8b1d016e2cc200cc82b011e00e4007804f230a13c4048855308120f8c00f87f7138a270c4e689cf0422247462b8cb912f2213c0c780970e6600645988b61084248442db81b503de3b441c0869a812f315c8c2809716ee2cc45b08b850d4216dc53581b5119e149c1da862a812f4b3c15d879910261c943c78154811f00e4007804f230a129c0bf840907c6007c2ec80cf06aa14fc125847d011e07e41a387f71396270c4e6809717ca315c664841d1402034c56a8b3116c22e141528421242207bc0a4810502120e44380824728c1034e21295a326e9025e4e189cf18ae213c2308ec91efe016ea889374809f00e40bf82c900b6013c00f87f7139a332450089cf109e270c62b89cb17ca04644e2891d11f6330420483e301a6025c56a8b3116862e140dd819e8407167c32e869a833f00e42048b310bba0d940cf8b7f0a222b9c528419f86ca082c52885d900922b9c244859f0a05025ea9c842514d2067c528404f8642104420491411eaa013c3f7812f012e0332069c9c3139e315c427846118f6) (q (ReplayFast.packedGroup 6 0xfc03280a9013202ec74684db0d82014a05dc03f001e011403280a9028a0264301813d02c21dec0eb829925b60c344f380bb0aa60d6c14b832b2052083205dc16103ae4b6c4f7884f12ce0c344f488e5056207fc2e181e904e2096442f837b07a602ba04cc00f02c206343bd815f02fa0ca429480bb13de213c0f080991b7d02ee194865f001e02ea054c0650ef6011401f80a90c06197c6fe879906f60a32054c00f00ca1dec022803f0fee270c62b80a910322054a70841d0f32203c9bb855302760cc4057816d0a5202920b6c7f71386315c40c89cd199228046cc936903b605b496d8abe82db1fdc4e7884f139a25e44e18c57010b19040f790dd00be028c138859304624c0c6c54065808a00fc00785c300ca051417a816d027a180c0bf8e8d20462e4c0948595090613a404282c519ad05fe0b081d705324b6c18689e913de239442782b10c7a07a20b6c04500ca197c17a81d9000a05140078161031a00fc0af81ef02fa3a340bf89e913da27bc4c2888f12f2213c31e869b21ba026c0a780cf0bb2122454086d303c208c46df842d02d905fe74683290cbe076477e81570d7a1afc09780ba82fb07bc32f81ff03ae0a6496d830d115e042c09f89e913da27bc1fa88e511e225e442790dd010605ae2328f1706ed02ee40c8099883a0292032cc65007e019430180a91032107404c8e8d20462e4c1df940c813302a440c800f007e0194b338d990fe627146698ff7019e146c07b87ef199e0c2c6cb833e80cb02a40078045007e1fdc4e18c57103210740b58e8d00ca026482a80ba81c718f496e40bb8652003c3fb89c318ae206420e85d50be2029204cc32907c2086c9ec94c9013213a2032c03f001e011405487f71386315c40a8819083a05ac7468329139a332450080e3230618f403287f71386315c40a8e070d3a206420e89cf109e27344bc89c5123a334440385d9091211fc62886cd0d8a08a411880bb0e6e086c6d5819a80cb0ca482a806507c2086ca64416b8fee27346648a011386315c40c89c519a210e46cc936902b318f408fcd9103c60ec2054c65f0089029e74680e30d7a10f421f812f277617f2048c52f09dd01961949055013210f4608839d145e10348b985fc808b0e9c01f800f0b86201c020865908f615d41698091008a2e1458384751472012c5bb8b430fee07bc4e289cd139e33446648979109e364434d808f0b3e06840f589670346070c672830d0281011601f800f008211ec2ba80910cb2201c03281ff031a05840a2800503b20bd402289e913da261444789790152029c0af40a9801e05847fb901701ee122414a86d307c64ddc11885530915029e2e181ef0d36026c0a780cf03421764047848904621b4a04dc4f91ec9011640a881906f21074022829881230a74254877b04964de2047d13701350196007803f008211bc23d86590fee270c62b80650baa17642f88feb06ae099414a8ccf08160f2c6f487ef014e062411b94532ccd019601f800f008219642ba87f71386315c032808f0c06405c07b829526ee1284076831f00a6599a047c00f008219643fb89c318ae206420e857505a611bc2ee905506ae001c2e885f10122023c9b440919d1a0edc04284850331023e3fb89c318ae10e40478d3f1615023e3fb89c318ae20543d086a1139a33245008979138a334c66885c3100e364497d8d3f00be0e0c55f896b00fa221c2d083070cad01966fe8cab230610746cc8045873a3a32020c08f097e134430190551fd6176201fc00f007e01040228b0708ea2cc45bb87f707ca27141a080a8808b010401f800f008a1dec032816102f2051424a836b061e0f942128f7b1cd6279c721832a80cb01143bd8041007e003c12087f7138a270c6698c5719724b3c63d95c52a82204c03283412645019618587e92c420c3c5e6955c808b00fc007804103761fdc4e18c572aaa09044e28cd118f6550435080450bb21224368822f036d011601f8041001e06ec1088241019e05fc07b851b052a1fbc1f1830b19c9010601f800f008a01045838475147204ac5988b8516ee2d843fb83e50d4248444e29161249633946688cd311f611c424485bb1ac21b34114876703420192022c03f001e1dec40783e31d9e05ac20982c30122176406780d51f1a12546d38af2808300fc007813902fa01040c6816102f2051424a836b07ca10947bd819713ce0eac47d8ccf051e03dc0b38018808300fc09c817d001e1fdc4e289c319a2315c02085d909123fac26886591032550406a84ff1f1a1b42020c00f0272173c07b8ccf00824dd4525851b1d820ada020cd092b460c3c15b403f801e00fc3bd880f07c64ddc20680fb008a063423a816102f2051408f80cf0bb212247f589bd02ae28cc34f804112be0ce4a26411f82f216dc1b5800f02c2063408f836506522f340ab8a331a7a1a7c85b8e490082257c217842d040a22c46698dd8823f13940eb878311c1011607d84d30fee270c65c804516862d840da8a330b6e2dfc3d784db137a0dec09d87551fd603b42ec40458fee270c62b80fb18f64b3c20e87991f4204ec19880450baa17640be8feb0ad65a044de829d079a13ac066859b023d01167d080ed008904ee360853d0eb101160be804520aa4c448b985d103ba3fac2b59681137a0a74275851c81f7092c003808185f2061c3d9403f801e) (ReplayFast.packedGroup 6 0x2c1c278919d119e0c4c04284ef15aa252c0f780e280af06d45b085b70eaa183404b404f88ea3edc50f85b7123a33445bb8a390d42467448f8313009e2dfc33684cb1b2213bc22e894b124a01f41e085a30ece0a0a027cb7714721bc4556862b1b2218f432081bd026901065b084751472003c58385c3100e01040428ad503de013c58e832900da107442c80891b7d013e0f7830d021e48cc0f5808e808f00fc027918526ee55bc01f804f008e05140078161000a076417a80390cbe015c4f489ef130a2394478884f00de3a349e8815701233804106406f8cbe0764002816103fe0a640eb8967061a22bc4018c37056204142df8c3102ae0de4129845b18b1015e69f8efb03ae055c9e88e8c807317fc00780850071013e0238145001e05840ff803f02f20dac027804509a616dc3bd805713d2279c4f789612342213c03781d709b6055c34f808503c2057c1728dbf1e4210b40f8406f8ef6039c61b815f0d3a0964306855906f6058a02bc77b001e2064a70841d05320ca44078f3726ee10343b780d902c5013e023836b02f205140078161074e00fc00281d905ea013c4f489e7123a21ac02b85b72342236c189806f085a10bc048852f0a5a0c22048c83b0f421d02037c00f02c2013c4f481d902f2015c2db88db06260c2c1b58c3703ae46844f7884f13ce21ac4c2800503fe0e9c27885c300de0de43a187410a5e132422e88c5124a301423686d3066a117a037c04f13d2003c0b0817900ae16dc8d089e7123a25841b584f11d1a1afc35e86f10b6e07fc7908a07155a041431581670186033202bc9ef109e27b44bc836b02f2003c0b081ff0b86201c042815f01ce07bc0eb832900da10746df89670111013e0ec836b02f2003c0b081ff074e231c40c881525f634fc20e829906f21e841c5838306523a3435e86bf110e01b405785b70122257c5038105022a0e3409e8212808f319402b865f007e013c2ff800f18f6205420e879900de0214023406fa30a4ddc2ff800f012a0ca474683d90436058c03780fd0d8a135417d40fd889a30c204ad1852cce2abc61892b50d7a25743d6404f80ae003c01f84f109a61fdc4e18c5718f64b3c0278095010a011c3bd880f26ee103406cc4a70b5207dc08485d8812b0b9c40987f7139a25e44e18cb918ae271448e8cd3074e025406c8a1d16b62d5c8df867503c61e845ac838b07063a3435e86bf015e02443f48839246608a404184570679024648e919d012220ea06cc2e7102632e462b891d0b6e3c841e88c39070624bc00492bd0de21bcc7038a17233a07c2004c00908e620ea04ac2e710262be458094490f420252027c00f0fee270c62b8c7b259e0b9c4098cb9138a24741d3803f09e2013c1ea936913ba16dc79083d1233a30e404389b101b21ccc04c87aa81b34bc421c80958b6e098c004809481331a7c0f840958a5e20ea02bc03f001e011404280570bfe00e686980390ba9015e01f804500821fdc4e18c5700ae0ca441a806c81130fd404740858c1a137c2ea937701ee0a52036c045001e01b49bb840d094e137c2ec905501fa12f2036c29503020f6a02bc7f7139a25e44e18c57007e13c440a84390f42170c4038d3f00be25244b584430aa644dc9bb81df03de0a540d88abe808b1dec40780fb26ed01060078659097e060414a9377094e093201fc00f007e011402b8b0708ea04ac5988b7707ca01fc4e289cd19ca334c4bc8d6124660d0451c8b070b86201c090804115aa19640f780d9011d015e0228057001e019606a849480af011403280570e762c7a02bc03f001e011403280890cbe1fdc4e289c319a2315c4b68a4b102a18f45088b270f32047c59580851582180c5c990210b2a01b427480952282015c3f740858fee270c62b896d142227344bc863d139e213c4e28cd3010a0d042ef40898cbe2552032c045007e003c2e1880700821964090806502be07fc0b08145092a07bc1f2914b122a246447289791ad63a7c118808e80cb003c01f80450fee273c42789cd12f2270c62b804100ca022432c847b02423dec04c8ac082433fdc80b8feb0a7d02663d9877b05de203c07983e3179a04840aa40898aea196409c85f10bde1fdc4e18c5726ea206440a841d0f320df2032c00f007e010432c80451d6e26dc0328161092a075c1f28f7b027e27a40af88e51c5e3fda032c00f008a00fc0208659136e32aa022c03f001e201c0228065160e11d4025813d0fee273c4278089170a1dec04c8e8d0a52203c1f18dbf083a084c7ee4099970a11d45a181ef0fee27344bc820313862ecc4e28cd316ee28e458e830d246602645bf85e50c7a04dc04182750e3d04de3308517071502663d786bb0c420dec09b408980ca11d401f8807009601145a181ef001e2c1c3fb89cd12f2080c4e7884f1992272c5f289c519a2270c5bb8a390d42364404c83291d1a190431e82ad04ee235c0448b7f02761d8c40783e31b7e14547b9838b0386409a09dd21b1b1608a41b84089827a2ddc23a8b070d7a1afc1098aef025e0e3c117808881770b8c1b640a9947211944b38271120e0ddc16b836c814f3a3435f80a6813311d43fb89c519a22d0c5bb8d9103de27344bc8203139e213c4e18bb319a628e458e830d0132190431e808304ee1c7c0e0810b02d5026623a8b770d421fdc4e18b1d061a187c4674065808a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb402b8179289227a44728400800b003c0168065007e001435a802d08ea003c0b0804302ae011474681d7061a2a541064005805a11d40078161000a076401c8495061e109400f815706f23914353904318b227a446d81670a4e18a4003401f805a00e424a8475001e00fc3598031003e197c35981610f122ac48a8871d043e142c2d5842507ca0c3c19e938d11c20bfc62b923f0fc5007e00f803e806300b423a8039092a1094007816107ca0c3c0ec803f02f20dac677803113d2279c0af896111f60a3c1dd816705020a1c05083570bb203dc7c74039805a11d40c6803f0f12010c01f802d02ae0de401c81d9001e0584407820d26ee103425696450bb2405c0eb9173042628ac746403983b21a9c0bc944913d237ac696402d905600fc3c4804b005a12ac0c58a4c805b012c01c802d001e013ca3f8bad007e197c3c48c5700f23da4695830b01e6129415b404f8096003c3fb947f001e00b401c804b007e1e2440783e3009e3b3c4e189cf18ae2ecc427805f00de196423d857508de3dec9ba87b32c320a6c35a875b05de0a44178835b0c06099c56d88671d6e26dc5e8406f897e13440d4956c80bf270c62b89c511f62ca4a9f8de51ef6059c0ce404f8fee27144e589c3139e334c47d8be518ae2ecc65c884f186a013c24d8f7b16522c7c59194e31db613146a790f722361f942dd87a5116e1bf40198da50889012e01c803f0f12012c255872b0fee2714669840080af090c8c289d104b9012e02b8039005a003c01f880700de1fdc4e589c3139a2f945d98cc912f2017c51c8b4316fe012c0f7820301122e1435a8e8d163a0c342f28091012a10a40858d72812b0e0c04383b905d50246068810702910226007803f005a00e402b806f0fee27344bc805f1686201c02581ef04062dfc4e7884f13962f944e2891d19a60e9c3c480890d36167440783e326ee14548c49213095a15c415b852705250226016805f16fe1a9c007803f0072015c03787f7100e012c09e89cb17ca271432c8089163a0ca474683992c5a12e437e824704260e3a044c30d0c3e295202fc00f007e015c3fb89c318ae1e2432f8819102a017c20e87990d6a203ca70875b2bfe10341e4809480bf017c02b865f001e00fc016803900de177440c92db25f620544638d051dfa10e420e917f07060ca474687f3110e44f434e86b7073227340578053199225e408e8ec9159e053434d84f70179017e02b865f001e00fc016803900de1fdc4e18c571032017c20e8e8d0d6e0e647ee8053042501be3c481b50fee27144e18cd318ae32e4037808901221ad43c48819101e538420e83e3081610340938095903a3e42044c7f7138632e462b81b516fe28a459d8b5925f64b3c40785b71952446c4639377070612b403682b680df1fdc4e18cb918ae06d403780891dfa02465a18a3316c102265ad8e51167901be3fb89c31972315c0da8b7f14522de459d8b5925f64b3c3d0863d0c82446c4638ab507060fd44079377095a4584036c3110169017eb2e8b7e80af00e401f8789005a203c1f19377095a0adc2ec830b061a033c1d087f70d6e1ae44e1823518ae19640cc81cd163900e60078b0700722bcc39d8039007e003c3c4802d101e0f8c02b84ab02ca293202bcb0715e610943fd921313862af462b8a4b0cb2342425f84d10c063fdca5281d1150a17ea01cc03f001e00b401c8b070cbe1fec4e18c5725b620545788ac3230500e601f800f0f1200b457f8b07008a203c8c18b0107c6015c57a9411112200e43f690b300da1074a8040578d4e2c1c3fd89cb13862f9462b8d2f0df2205c40a8af90972366432c962d1d1900b6007803f039e2ac48a8821f00ae010c00f937f0e3a1acc598865f0fee270c62b88150f321c4c3888fe30059010e01f871d0f12010c46a4057807e1e24558800f160e4de4579842524da007e38e87890086454455886b3039e203c65182cb003e06a41ad84fd0f5e12fc9d28a890e3100fe415803e80a350d492540418922190434d8277071100fe020803f001e51fa01fc00f007e0104032403f98ca00fc020805700be197c40a8f690f32014403c91410bfe434c2ea849d033101466188e8709ba42440988dcb09d204bc0288f5080bf017c01f80570082319432c90d3093a17fc2ea81391ed201bc8a0819880bf00fc02b85ff0baa010400784bf294a061482a4057801e010401f84f10fee27144e18cd318ae32e402b81af18f64b3c61a954105ce204c48e8f7b0cea2c8c50f85b719524674004809904c5015e00787f7138a334c02089c318ae23ec0278a4b186a00fc65c89cd12f2017c4e58be5100e206440a8f692a821e641b2806f2a7e1a7c3bd82ef1032231c27885c31ef610bc591960d00ae0e0c09e860d110e439c2ea81f103f203b2037cbcd01e60c041a2405f89e2003c2e1880702725554306804f102a1e8402bcf7b00be2b044a4896b03de44dc221404f8cb23424ad184bf084a4f72023cefb13d226140484041808e11d4020803f230a4ddc2ff90d3101e175414a8489093a1d8c078831f050500e602280388083003c0238b7700fe273c42789cd12f233244e18cb9138a334c58383a7007e13c42e18b61008216dc50f81b5009e2e1402b84db16fe19b4265806e810b27344bc81ef0c7a190402a869a80df1a7c007807f139a25e44e289c31472) (ReplayFast.packedGroup 6 0x2ec4e18cb906ca029457c80cd158d02968558105014902be35080bb00722b6c59194650c9202bc13880e7845a1b3a061c7f31386315c21c864d1386315c4e28cd10186177435088191a7e20544638f6925f628343d080d1065e0e2c6cc8889019a2afc02c8b0b126e211c1508339249503364e68cc9138a334c16f40c3800a1fcc4e18c57087227344bc864d138a317c05d89c31972315c66886a1102a231c69f92fb13ba1e8483d90ab011f247c32480b9015e00cc6ac81ef09c21a6a02ec029000a2d344288b0d00ba31940028f7b10322c8403ec41d076d01763f98005168a2d244288b0d100e27144e189cd139e33446698c57197225e44278f7b102a231c9828cef16421e84197841d111200e457b884d11a21e843508a190de2364403e808f21ce2b7c9b6853728520174279823e811f07bc04781a303420e7a01cc329081200e2014c65f005250d407b866b0cd2196400280e7024e1fdc4e589c317ca315c08480c316e244ac5b78817083a550419480119e1612e400885fc8187001401480e70cd219ac09381090fee273c42789c318ae272c5f289c5286a030c0768a2d160203345bc40ed8fee270c62b8e4506ca272c5f289c510d6334440b842d010e0d9c45988c9128a03b409b941281db10b41c1841d0fee27144358cd3145254fc57f83290c9a024c0838ab481871fdc4e7884f286a19ac3348a17102603b406141098fee270c62b810916e22dbc6b68b12821302f43fb89cf109e270c62b89cb17ca2714a1a810918b639a40668d98821302f408440c381862de2093cb4d16922d2c736807915ee504c1d387f5138a272c62d8cd110d62f942168d91010e0cec2a740e7805203dc3358669000a039c093813502721fcc4e18c571c8a205c593841d001d04e6334866b0052001407b80e7024e04d41b2943518b61074212842d001e021c1b38b29165622cc46489450fe627144e5941319a221ac5f2813784ae153c53082dc826b316caaf842d085639a403d8b130fe609ec4e289cb10d62f942a74127a86a285c084912a82434c3c094824720c617f2084c8130cd619a40848b790fee1e9c4e7838b109e047e36c86308213204c335866901db1e8c076838a81cf2d345a58e6d1cde2c34b0d841d084a003c590402981ee19ac3328659000a039c5b881090fee270c62b80291c8a205c593842b014e2c4a014cb490fee27346648afd0cd619a432c88130f46047c0149422823f1fdc4e28afd19a6273c4278a25283a042e158855a8213001406880d9164e550458987f71386042436d40e781ee19ac3348659000a039c085811f0fee270c4e68c571992391403781212abe205a090c7f71386315c40b842d06ee0482037c0a7024e42440374127864e04147de41218fee271466880bd1b321934044cd9d0111047e00287f51386315c40b8e730856029c586410b800a034406c8c651a35039e37880f70cd619a43328659000a204c085811f0fee270c4e689cf18ae2ecc664884f01ce007c58082db08920af4b178b17159e0b1c59540e78fee273c42789cd1992270c62b89c519a2204c32c85670242029c073909101aa01ba073c6a11402039a090c6a10fee273c42789c519a202f4073411f969a1a843d1832f11121fd4a5580a7021f270c5d989c515ee07ec5868105061a0c9c48f813d147d042e00280d101b2043c595810b162d043e3d1838b0d42001406c810f0fee27144e78cd1109e047c0848a0d01cd047e3fb89cf109e271466886a11422039a087cb21161a042e3fa8109938a270c62b8bb31fea00f4082813d064d03de33586690cca2d6c5ab907d01ee50e43cd87f31cde3c2c4e289cb138633444358be518ae51ac1ac8bf51c8a03f638b80870a9e230c49088b305ba298412b40f78cca28740028b4516ae19ac33480f71a121fdc4e289c319a621ac62b864d01fa391440b95a3083a10b4215838306ee27ec194809304e2041e91987690fd201b424680a081fb1fdc4e7884f138a33443328a1d0cd619a43d1881301ce0e2a07bc0050cca2d145ab80f72b4603f472289e91982106207ec66b0cd21e8c1c584250cca287407640f7800a19945ab83230fee03dc4e18c57102e107421589fb093e008c74640f78cd219ac3d1838b1026199450e8005168a03b63fb89c5139e334442780e78c62038e3b48d7f0d9d03661a383210a8e1fba068c3470f9e102466781812365033634f8f0b19a6334472e881717ea1c5c1f5864d0c921bfa061c7a70f4a19ac40986d90ab500ae3c0875b0eb22744a6b850c80530b1c0b98aca804f00ac013802925aa282205ec3d5141102ee64f8a1c816b0a6440b40af8cca1da419b82708143334462f891f2b661b4a04cc3d102820b9c05d4097861e0f948b88d6080130e0c1c5891d19a633448ce923307d60304004806c812b190c13840918ec6333c3668191083d004609480108113364413840799cda3194739406f85a22caa02fd22d10c1015e36e836e809f1464598404b88ca4c04230402d9756111c01640458ad23912021c005083a003c14c403f800a1074aaf800f8646003a01cd2d1093e414c97e403199a2317c48f95b3181900b65d582b4803f05bc3d5400f865a127a002c82b007e001400787810d6a5042007c02d001e0764032802d007e00140e78157095611d400781610f121f343958891149a)) (q (ReplayFast.packedGroup 6 0x270c3508a3914ba2d8448f8dcd0172023c59880c1043a079c08680ad04d9023e5bf800516a60ba42658dcd0172270c65c8487138a33445bb8d9d066619344e7884f13962f9464b8a39100e0e9c5778a6101861eea01fc06f000a00a41998b530c9a271447d8cd116ee2e143508a391b3a00fc0688b31011e2b5402c8b43082a211c6ac87630ed209c416c8cbf11020264321809d9b2e597a04ccc5f123e0c74070408f807e034459889c519a22d4c5c28b771b3a0ccc32689cf109e23ec51c813d03de023c2d885b30b8a50a47b28d790b921d8c1388869101e32fc1f1965e811f034459889c519a22d4c5c28b771b3a270c350891f043a038c18e8b1d01ee2bbc20e80cd016602446cb403f938a33445a98b8516ee3674199864d139e213c62f89c30d4228e452e8b61123e373417480b9007e2cc418d8aef019a09c41368895021a18b42638376807f2ddc35089c5123e02e41998b531472201c1d3808f163a1abc1b4803e80df00a45bb89c518be33440028b53170a1a8451c806f160e39743268d91011201ee321891f0626107c2e68339285101be0148b85013a02642ee89c519a200145a98b7716fe367432c89c31766272c5f28a3900de16cc03d8b3102122b540908b1d1bb602dc0e2811704422212084c029170a027404c800500de17744e28cd116a62ddc5bf8d9d0d4228e40f780ad15de1934073c5b30b62272c5f289c519a209c42e4892d0c863034005407b8fd22ddc5bf865913962f944e286a1000a2d4c51c80e715aa048458e8e1f15de16045db8251038201ec375827b044621da073c3a7066627146688b5316ee2dfc6ce89cf109e28e440381ef01ce193400740e796ee2dfc0f780ad138a33446ce89cf109e272c5f28a39163a512c32680a904ee2edc38b8e1e815b273c42789c519a202b2054c843055a4f9a037c9c519a22d4c5c28b7716fe367432c89cf109e272c5f289c30d4228e448f830b015204843f78ad503de19340078b31063a0c6c5778a6104e202440f28469097e203c3628411042e282cab1400f8666201c1d3800f083a01ba054cb770d42271448f8cd116fe2c7438a86af062a2cc45778a61015102b63b48d79181502a604887ce81332714668800516a62ddc5bf8d9d139e213c4e18cb90d4228e452e8b610cce121c05680c101ce342404c8d910d2a02a2073c00516a6270c65c8b7f090e201c19980e681831a8405689c31972121c4e2891f13962f944358cd1063a0c6c076824f01820e2c530863081db132c38084c9050a1e7c4a18d7081cf27146688b7716fe36744e7884f138632e44e58be51472026436c9245108609c428a8376815b271448f89cb17ca270c27687150d5e2b12047cb5316ee192451c803905aa023c21f843d16862b545da8725004602b2066c6a10ed2039a04ec65900522e14002809d019a0364053947e819b2bbc4e28cd116a62ddc3508a5d16c2247c0668d090c9a46741898d91045e107ca1440cd8616198c33389c519a22d4c5bb8d9d15de03340898ad4819b273c42789cb16a62ddc51c808f166221e4316855a811f0ccc4e7884f100e0e9c01c841d248a023a04ec659139a33244e28cd1000a00a45a98b77170a1a8451c8b1d0e2a0334071891f01da2c1c32689371686137402c85fd013a2b52076c5dd163a19644e7884f13862ecc4e58119000a2d4c51c80d1166226dc6ed8105038a17f41938219097204f45a191fb022e1a5c44240e3861a0c5458380d116610336002802916a62ddc5c286a1138a2c7438a89c31972317c51c880714ba2d8448f86af04d6198c0278315160e102401f8369038201ec2f584ef11e6414c23480cf2805023e0f78a47242500fe4e28c5f139e213c922864919a21a840718843242609b2014c7f3007e0014014863b169100a601f8029000a023c31d8b4c811f18ec4e18c571a7e3dec40c841d138a33440028a1916422c3401c815915ed00fe01f87f280bb11746f085cc807f017401489c318ae00fc5b88efb16dd01be36c884308c100fe07685dd1386315c014805d000a50d403780e926ea023c5bc94e3145a19347bd89cb17ca273c4e2836510324bec5e9803f065e0e0c1c58b01113a22240668e5d02ea046c2ad886f04621324083c48d18a103b64e18c5700520174002943500de03a49ba808f16f2538c4e68979197227141b28b5b272a16b424384b50c9202ba061c843028502be97d891f09c202e434d81ef0065023e4e689790c9a270c62b89c519a20d9477d8819102a4bec514841d109a023c007808915fd023e62b88150f423bec51492fb118e193465c8cd116b213ec2d6808e80df2d3480a8b4a80bb1fcc014805d00de2dc405780051386315c7bd8819102a231c97d8b27083a1e8401c83b715fa0cbc444838b1386315c7bd8b27065232e44e28cd306ca28945ab80ed215604f40198e6515ca08ac2ad40af98ca4da2037c7f30052017406189c3139a315c6648f7b015e00a40028819102a10743cc80f700de15d4130839d07f639f454b40f7864203643f7839d0ae902be01489c30de202bc5ad8c57102a231c97d8ddf003d02be4e28c5f017619344e18c571ef632e466880050d42206440a88c725f610743d0884d065e0e2c44480af01ee03b4185832926ce2c8a07bc6a106ca04f407b808915f103de855936701720452076c9c518be) (q (ReplayFast.packedGroup 6 0x317c05d866513f62b842158c2f0ace1bac48f87cf1371008e005800516a600a4586802308561f9ca3487f71386315c5d98057102d00a60028b53001600a45a580790fee270c62b8efb0cb23a3489e86b7046900a600291510d66087c73a8af70fee27146698d611d1a2c82011c00516a6002c586842b0fee270c62b94fd1a7e4bec65b881719661c7432c8b450f321e8c1978c2b1b26222467b810e8017002c00281710c76002c23a802306f2055c0a281d9000a00d40b880290fd216c42d685b3018a00e41b2804302c2011c0ff81ef01ba01640178efb19ce27a44f38985111e2394370814f01362152017c6690cd600ba02cc1ef085a0d64a8089e907ee2614439402f81ba0cbc1848889005e047467140438016001401a81d9028a008c0ab847506f200a401c81710fd2031402182f70aea01ea021c00b08ea0764002803505ea008c1bc815702e200a43f480c50086279c435928313da25e44f48deb130a0ccc0a285b30b62057c0f780590c9a44dc1d685c50da607f4155886880b316cc2d8837902ae0514334866b041a53cc1a440398fd201dc23a4029801611d4011837902ae051417a81d9000a00d40b880290bba00e40b0805906ca01bc023c15f00f61964023407b825240842fe86070972463c0c6406f83fe037403e806f1df627a44f3888f11ca0284370807a80fb037448f88cf111a26044a988e11c02173403dc49310a901be33586690cb201bc2168c590a4e1342037c31106260e0c1848887091a047405090be80b311d40eb8fc7016900e6005847503b2001401a82f500460de40b8814502ae00a402189e710d61d0429389e911b64a0c103827b130a00e4268846f00b2125418e82810122151202cc40907e1010e23a8e45102e010c24a403988ea05140eb8991041900a60ff817906d603142e59449216e02e44f489e712c221ac3248ba125061d0426582070371008e00582f503b2001401a8171005216b40bc80230072035424a80a708de0b141db403982c205c42d681790fd211d40a281ff053200e440c89e913da27bc4c288e512f2213c32682b100de057c02c82450c921b4c13882290c8501be47281ff03de0f0c041403983ae0a640b885ad02f216cc3f4814508ea1964334866b007204f402c824500de08a4369898118ae2ecc2a080b480df16cc2d685b103fe1bac18488850ace045c4f488f10f1900e60b88343064e222c0828bb31ae5008e005800502e200a42d68179028a0bd40ec803508ea0344011849500de00e44f489850b8a3d92037c1d7053200140b8847503fe01bc47789e70ace1bac617820c80df00140b885ad02f20514668886b00de11d433586690cb20a6400281710b5a05e41a38145064e04140d2895d19ee0e9410485272429008e0a2817101b203dc19083470fde11bc23d86bd004602345da812f02be083403d818d048a05dc2bb85f9131212e4616913a80f71c9426e8718805300a400582f503b2001401a817108ea01fc044816100f6023c4f38f7b103201f424a408f828a05c4669891f233a3f44050864d0626125424482f3083e120451d40898016001401a81d905ea00a403f8475028a05c40ff803901a227a44f389eb13da27bc24a898511b621ac4bc884f0c9201a432680d900de15d40af82d3041a370443c8577075e21943d0874280ff1bc423a8145000a05c40bc807f02c201ec61b808912be279c33c90ab102a3dec40c88c70f42125420e832f06520294444820d027a045434580b112b102263268cd1123e028418987eb0d9d01fe0bc8475028a00140b8803913d2279c4c2896111b621ac5d0830b097201fc2bb818d0e4a1fbc01181f5039501fe25c8475000a05c485580b906161bc40ff81d700d20c5c2048577031a2ab439287450e8209ec3cc92d1013e505438c402980160dac32c814505ea076400281710052058403d80a7092a5944470856480f7058423a829903ae0c3448f88cf1226279c47082b10c921522014c00b06d6196423a81d9028a0bd4002817103fe00a406c80d113ce0a6403484950ace236c47e864901d6088414083ba80df01642bb818c807334fc0eb8f7b1032125420e8038805305a40688069123d002e014807f000a00a45a9863b001500fe3b48d790d9d002e4e2800500522d4c5bb8b85147219340058b07001f33440448d9118be1a8472e807a801700140148b5300de19344e7884f13862ecc4e58be5138a33445bb8b85147200fc5bf8d9d011e002c598800f013a2b5404c8b1d136e24ac36c8253012902764e28cd11b3a193447d81ef015a17141388e8f285232fc32187630139003e2ee89cb17ca270c4e286a11472247c10e8315063a2c740078ad50133048402ac2f70ae9003e4e28cd11b3a0ccc4e6864d139e213c66486a103de02b413882ad0122107c44188ab101e50a411983e308ce118413784231555002e2ee89c519a22d4c5bb8d9d066619344e7884f13962f943508a39100e0e9c00585111ab20b543b480e7108602a428a849080170e9c2ee89c519a22d4c5bb8d9d0c9a272c5f2886b0d4228e400781e715de2984a05827106ee2304496879d00163c2c144857b17e5003e1d389c519a22d4c5bb8d9d066627344bc864d139e213c4e58be50d4228e4403869b015a003c0548055054e2c72047c9c519a200145a98b7716fe3674199864d18be) (ReplayFast.packedGroup 6 0x21ac2f38741099601b44a186490a61008e0088039092a035400881d908ea00140b8802313d200e40349079092a002c0eb89ef109e25844788957053207fc3c48333041a0b046178ddb1a0200cc244817906d6491410085ad0222017201cc00b0022075c23a802313d223c44728789009e0584401820d04a2055c8a8821f03c23842011c01103ae11d400580b5196e34fc1bc81790cb200e2008c011000a0d440118011000a00be31d873b1641008e008800506a2004431d8011000a008c7368e468047004432f80230652002c3c480050e3a1acc68087f71386315c63d8815083a1e648bd821480470044002835100221fdc4e18c57000a008631d92db161900460088b85004600bc5958c652aaa008406a402f8046002c02d8023002200145a68b85145a002c3c48b5b01ae19945bc87cf16021fdc17489c51386273c26684cb19a6315c65c884f29c601dc1c18ae900da40242ad402380222e14aaf8b170fee27144e189cf18ae2ecc4278cef00462cac68d8cb325f60c54796803d06ee007c5db802983de2344025402380222e14aaf8b170016008c5bc804f16020c341f940238f1230ac03083308023002c008869d0d4e008c014802f009a39d424c402f8052008c00886a7001600bc02c8b7e805f1a743c491511cea087c3fb89c51386334c62b880f07c6469c5838d091fcd00a601184550021008e00886a70fce1f940058029005e26dc0118b1d16fe1fdc38e8039138a270c23d8bb3176a0892011c02f0052004435380230016010c3fb89c5138623ec62b8d1b1ed21cfc32c803915fe3d841f28b2880731e2438e8d0118560abc7558038808726dc35387f7138a270c47d8c571a3632cc3d1873f006628a47b08b2925f60572019c71d039100be00886a700161e243e787f7138a334c0178b7f00662c1a017c00b0f12008c00887cf0fee273c42789c31766315c4e28cd3017a00a435387e7005e599c58a8aff1cd24bec334922d021500be38e8c2b00660cc46cc8e591b2500a600886a70046002c3c4802914722c745bf87f722a2271410f8cd30c92203c1f191a7016e501c58340298022002c01780290fee26dc3f38789138a270c47d8c571a363da439f85612b4500a63c487cf0fee27144e18cd318ae00a4019c78922a2087c6cb91a68053342444b4011801600a4008803300b651fc008800b005200cc026805b16622dfc89e8a3900461e24002832100ae39d422586590aea2bbc1cc8ad505a61fdc0f789cb139a273c5f28979109e203c34d83e31b021184181841d084618c41c9838b048e1e74ad54033802200a41b280230016001452e8b6100862dfc0238b3114721e2457787f726ce27144e589c3139e0c7418d886b17ca32e4427940b006601dc38082e88067199c33180ed0bd600cc2ad83e712b5011e00880230052010c5bf8b6114720d940058789008e2c1c3fb89c51396270c4e78cd317ca32e4427848700de0ba42658aef281601dc1c5838300da402431840779b2e050a037c7f7138632e424389c513962f941d38a390cce2bbca05814126ce0c4418981f10ab64e5c1fa92130065010e5b0800b0d66035c73a812b26cd004601480230016010c02680210fee27144e589c317ca315c02d93750cb2035456d8c5516523a64508866b102e10747b68bf507161bac97f801080b744f41948e8d0d6e0e640c482350aea10f49f4402180160134002802100ae1964a4340579cea0e641a6913d0f1217f42fb81770e56141c06d86ef06a6203a010c4090041013661581b301e611ec0988c8a808700a41b2802300160014021805b0fee270c62b805706521fdc4e28c5f0176270c65c8c57009a231c77d881525f62d6427d8aff0f424d9c17480b900660e2c18880dd11e501363fb89c518be02ec4e7884f1386315c4e58be5192e21ac6698d0928721e6c1ac8bf5083a071c049866515c219a4326838b070609dc5528f6d10ae013202dc0290016010c027805998ca015e069805a808700148a886b31cea087c3fb89c51386334c62b80d7008620547bd82fd0f32296a021cd091ac2568a014c0230052010c02b8b0716fe2c743fb89c317660c342f289cb17ca27146698a3915de2edc8048df108521e742ad405780861fdc4e18bb30ade013e00580478f121f3a021cb1d0fee2714669800b0f12454438e821f00862c1c6cb8e10808707245b087cf009d00a601480430fee270c62b96670cd619a44e7884f13962f9464b89c519a602f4011804715e22c543cd8bf50706215c56c8aa51eda156c026c3f5201208ac181831304f23604261804c808f1fdc4e7884f1386315c4e28cd3085635b440b8aff0f460c34085404380521fdc4e18c572cce1fdc014800b004600bc2ee878900862c543cd87cf1a35010e4e7884f13862ecc4e2866b0cd210ac6b68715102e150c2b38a290f46234402187e90dd6150461781ef0095010e4e2891f062a1f3c62a402f81d227eca1c8c651ad900a6011800b0f12454438e86b31a02087c24480290fee27144e18c57176632e40178c2b055e083c75580390cb2148c7b480ff2b3d00e68a8820f0f120e9403080ca805f334c62f92fb005e34fc40a88c713ba2bc43d090ab19363994019402fa5f6334c332866913f634242158715061a2ffc2a0881680531e2438e81c90fee270c5d98c57138a00a43e78f688053)))) (q (q (ReplayFast.packedGroup 6 0xe3fb89c318ae18ec5a48af71432197c4e68979138a247466986410c7a00243f486250c4648cc0cd827700063a1405140098c7a19043fb89c318ae25b431d8b2116922bdc50c86750cbe20544638c7b139e213c4e58be5138a334c1b280151696258c33984a3249621f413b831314760fd400483032b5d0056194841d0fee27344bc89c318ae272c64b87330de2188400f8adf26da15cc61c8cdb002a2d1422c8131216209ca010c007000a07cc003800506a2001c005877b000a1fdc31d89c318ae25b43e78b208023001c00281f306a21fdc4e18c570041001e0058007002234ac01a86b50ef603cc17783012c9a1f4c45140118016001c016801100ca002c003802d0022035475b89b700162cc458487f71386315c5d99225048e008c5948bb70bca34fc3fb89cf109e012a011c7af0965004635a877b080600447ab4007801600140038171028a008c0148161007200d424a83e5061e11d421287330066055c40c869f13d2279c4f788e511b623ec427864d05620cf42d9848e8073001c23a800b004600d424a8425000a05c4014816120ee057c32c836b025240842fe860700662a142684033806a00e424a4029800e0514005802311c6055c34f8475006a125421283650ef60014026881913de213c40783e31b82126c0af805d00aa20644f4896102ae05c40ff8179057e16b454985e9063a0c6c0774023800e0514002817108ea002c3bd87330532075c0118161061a00a4016849507ca20641bf89e913ce27bc13d88e511f6213c1958e1120ca0ac476f8715270500b6005877b01f6002c3bd93788053001c0eb802302c20c3414c8145000a05c423a81ff00161964334866b005a055c34f8033092a0dd41f2802911fa24544f483bb08be391417082a9120e0f5a019c77b010212fa016c05900c9008e0038475001600cc24a81450046055c34f806903ae0a64002817103fe1ccc027881904fa27a44f389ef0b6216cc47888fb109e24ac7fa85e50c9a094c264889b118a00ec87c8227051500a647888db108a24aa003c00b005200d401e947f007a00140058029006a2cc401c8043083a1dec493805d049600b43d981d5000d00b63bd8927049601cc01a802d27320bc49ac404396ee1fcc4e7884f138a33445bf80351662015c36c8b7714721dec3998807124e154c12588bd1d1e1224a898414807b002c0148035000a010c2129541085a10bc5088b21007a2bcc0308b29008b1a7c3fb89c318ae272c5f289c519a22f4c02f83830ab601b41188974807b109401a88e316521074022803c805b249c125807300e20c84177802d27321b0c1cb8ab6807b0c8401a877b1bfa1e641778927007a01c4039824b005a4e649ac86c3156e0bc41cb40458642107440995a32826091c7ad87ef00de0e4a021c00b005200d40218045008e035402d87f2808f0114021800b005200d43bd87f71386315c02d80471ef5016e02d8b2680df1b04097405b939e213c36c8a111386315c65992fb17ea156a022c043001600a401a805b0fee27144e18cd311f6315c0308aff16520f940228f7a80c31dec3d782ef096d016e0058029006a238c02d8b2880bb1dec01e405b8e661fdc4e189cf18ae213c7bd8e4519663ca4a1c801f05b63d6c23281ef08962b32021c00b005200d43bd8005164200e45a587330fe627144e18cab19a623ec62b86590cd219ac5fa80871192025c13494f48073238c06a40358ef6020407d897b06524ddc1ed83df087e0a5c00a807508f20992014c00b0e660014403802914722d4c5bb8b1d0fee270c4e78bb3109e00d45bf869f007226dc59886d91256564c12980570e1e1924021405783da0fa42304043883622f480c403994721ccc4038033160e0c343fb89c519a2334c9b1864d0d3e1c544398563117900d6011805928fd00a60058733000a015c02d805d136e00a475b87f713862ecc62b89c511f6334c05e8d1b25f632cc01a87a7071600e44618043012e247c578884506dd017e34f87f71386315c4e28d051cba492c375838a809719a4335808711ae1a54025405d80161dec040805b000a015c3fb89c318ae271405e92fb00ba017c734842d08563664682838307162c4c34f8e5d0dd6156c48f8231020e01b202fc77b102e20643cc865905de0dec11a405d8fee270c62b8b0d033a34fa02dc0570fee273c42789c31766315c00587330de201644db8eb71a364bec4308f2d05b62c24b178af080b3002c3bd87af0d761d6412582ef010218841bd833126ee0f6c65a823480af002c01987f31386315c7b4804f801601363bd80478cb200f2021c69f0dea2c4c5d78ec4807b09a4493403996122c9c50887f71386273c12a8c57109e047c2a84035962a2ca43f983151376270c3358c571766017a014cb0d1696114c21589c51386273c62b8bb3109e2c847398f632b26309c2198f290b0a00f41bb802880671dec3e7402380161dec3d786bb23ea004612589268017004400281710c76004400280350016008c019849501aa11d424a842503b205c40ff8e7702ae0de4353835913d2279c4f7886b109e1d0c14382810c9a00e4321864904e100e673b8157084a05c446d831d075e19242ab80570aea0bdc29a4033804600440ec8475000a00d40b881ff0016013c0b080d702ae0de402d86a702f20dac06294490b5a27a44f390b712c2) (ReplayFast.packedGroup 6 0xe0c00384cb006d002e00f80010046000c007801700e2013a002c005001501ce0a8800a80e308f4005406f8246002a006c00d001501b61fe800a80d703d40054069987e002a033c347001501961a5800a80c3216c005405f9c4e002a008c01101c9015e61e800a80a34a14005404d8022210a023d2c30015010e658800a80470c8c005401d880e002a001c001001e004c00d8017003e00f401d803900aa000c01487f70b6e27144e589c3123e1abc6688be519720c6450f83870c8212e4562802f0f6e359432d8027007a00942cc80cd0e4a00ac88d863d1279000e005800f002e4fe40304001803e0074000800f000600a400b85b70ff2270c65c805e8003003c00b801f000600040e7804e803b000400f800f00060bb41ee87f7048e270c5d980428007007c0118001001e007401c8315004e005c01e8013007601543fa89c51386273c668891f1766213c01280cd0086000c124883900ae0e6a00ec7f5138a270c65c82ed0022005c01485b719a2009400e8027002600ec02a8f65123e1b3c18e865b0c82157c064404580160c849e887ee8083002c07c8416800f00c403487f88003004400f800f002600ec011802f007a005c01280070066016c02389cb138627344e78c9717ca2ecc65c8cc912f2213ca05804d2b260004020802b009214445198ae70c76108c31e864114c5010602d803309e2013c87780290b6e196c1728ed1095e018a000c011004a00bc009803b13962f94a0589cd12f233244e2886b19a21a9c01e8017004e0004530863d035629d40208045204e31c409280b10c820eb2022c6930109001e00f802f001e005c003804500561fe44e18bb319720134519806500510116003801f0e5601140058007003e003c00b8321072a0194033909d005200c4965865b1ba9001e00f800f002e0114000800700c1000600587f5138632e40138025005e004c00b8029000216dc32d92970c822fb480c80512136157c05c85c880d316bc055406780160e541908dc301f208ec96585d9094a43aa032c68d0015014e73a800a800f002c0038dc280230ccc005c00f00ce003c00b800b00221edc09984b900a61fdc4e18cb9028e287c01440538016003c00883dd048e1c7435987b7002e25942858d930fee270c5d9801f0c7600c4558856d11aa031c02180750366097c032404f8c7600c2008c00f0a02004c00b804f0fee18fc00b8029007600bc2db86a70021013e00785010026005c0058053003e00ec02d802f00661a9c3fb80110b5e16fc2de8031009e00e4877802b0c7a19040128251086a4e9a027c0170fee00ec35380110b5e00c44e7884f139a33244e58be5138a334c3f485dd06ca006c011804f07ca41bc6b08421067e119c6bc80cf048600ac288837715ce0f5a029c00f0a02004c00b8053003e00e401d802f004a0c3435382510fea00444e589c30b5e2f945d9803100d25182029c00f0a02004c00b800b003604a400f803b005e008c1f286a7061e1fd40088ce50b5e033c018860304863eac029406986e612e40828c2280cb03c4227400b8016007c01a400380063ed200dc0030035018e001814a80c3000c035405f8006297a02ec003099d016e0018e2a80b3000c05f40558006260a027c0030e05013600181028097000ca5e40478006074a022c00304fd010e0018b96807b000c51a403b80062e0a01cc003163500d600181928067000c569403180062d42017c00316f900b60018b8a8057000c5a0402980062d7a013c00316e900960018aec8047000c59740218efa03ea005c0030016003c00b863f16e9004600180108017002c00fc147001d00464e289c3123e5944186825a8017000c00780130a022bb4876800b00222cbc00d8b1b07ee3bba008c3ef20a1002e00185010026260c8768aed0fea271466886d119a6270c5c184510ed21d9c51a80170016170c16c829f110224a4008801b16360c3468e901f119e596c24b883904924e9a008c0030fea04b44e2400f80060652005c0030016064c32581708017000c0088af716a22d240058b330fe6271427a8b21190e19448cf89c318ae334c6608a19001e004c5a9864f04ee2e8c404893525f6239c9378b0d085a0e2c0bd84db1695004600196090016008432580030fee27146698cd1146a2d041d4864d1cba24dc150864900621f9c351923302a5002e001800b16a22d2457b8a190fee003c4e289c31982004c6438c5716a6467c327865104ee24d497d88e7161a10b400888630716347c5a5400b8006582408080210016192c00187f71386315c51a8b8b16fa2fd497d80448017192c01084f1003e1fdc4e68979138a270c27887e70fd20c3432480230a4a002a011c003171632e462b943d16be018c4638ddf015d007e00187f7138a334c62289cb192e2bb48768e5d13aa0cf481f8df31cca037c351864910be009415981528017000c3f487e70fee27146698cd1004e007c0058b828043000ca16401f99a2317c6438e5d123e467c32a8313083e15f42e6401583023ce404040118f5e1aec7c184d7096d003e0018b5107f20b3a005c64d001d002633487a11bf9001e17b8e41261d000e4158002800b2574ac384052ba1000e002800703e6001c0028351000a00843fb89c318ae0044003800b0ef6000c35a865f18f6205420e8799001200bc19481a70471002635a8d250055)) (q (ReplayFast.packedGroup 4 0x270c62b805b19b64bec4e7884f13962f944e28cd1004e00f49898377004a1934324827126062722002c0030002008c003800b000a006c039806700c9001600f80070076001401687f5138a33440138025019a007c00187f51386315c33a89cd12f200f402d8e470cbe44dc1d940058016007c0038005002e000c000800d00b1002e00f800700aa00ec0138003000200bc0058011003600e402d87f3015a272c0128be51be21e74001801f006618f401e8001074e190413b804d0382484a008c01f005a012c723400b803e00bc00380550076009c00083a7002e00b40258e6f0fea37f4a0989c51396270c668886b17ca315c989805d17a60d640e380fc800f00040118bcd000e007c009802d0b86009c001802f0d3e1fd44e589c3139a2f9462b8cc912f24c4c5e9860510f62524012803300b6197c320806300920042002c0010006002c033805f008a30c48c286bd008e0012006c05300ce01a435e81890031001e00380008017008c02f807300ce1af40c4815a800f008c0108015008e015c829806e8007007c0008003001e004c00d800b000e00bc1ee871d1aca00344a8878b00d60142003c00f002e007c00580290b6e196c0008003004a004c00d8039007600f435382510ff635bc4e589c3011600ac5f28cb90f3a1e7c02086fd070e) (q (ReplayFast.packedGroup 2 0xb4002803100061fe44e18c57000e00ec0058027138a334402a89cf109e00f402d92fb001200fc2ad400b885a411a003c0010e66007c002803100061fe44e7884f1386315c016805b0c764bec00a8007005e002c20e8043008e007412589bc8017205c6908860800f007c01680050062000c3fc89cd12f2) (ReplayFast.packedGroup 1 0x3e00d400f80010062040400740018002000c01187ef00da01842ec4003803e00140188101003e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448728 : (runProg 6 (evenMask 217) (s2448728,get4 s2448728 0) p2448728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448728 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3097 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3903,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2252⟩,⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4058,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R Z1824 u44 44) u52 52),(R Z2620 u59 59)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,⟨Z1356,Z4159,Z1356,Z1356⟩,(R u7 Z1976 7),Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3246 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3921,Z847,Z847⟩,(R u32 Z1536 32),(R u46 Z2280 46)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3479,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3998,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨Z503,Z3625,Z503,Z503⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1849,Z2676⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3809,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1424 u96 96),(R u48 Z2022 48),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3324,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z894 u84 84),Z3942,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1573,(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨Z529,Z3663,Z529,Z529⟩,⟨(R (R Z1293 u28 28) u58 58),Z4111,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1889,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2086,Z2843⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z942,Z3960,Z942,Z942⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨(R u7 Z1126 7),(R Z4038 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,Z2579⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,⟨(R Z1320 u122 122),Z4131,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),(R Z2752 u125 125)⟩,⟨⟨(R u32 Z742 32),Z3879,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1480 u125 125),Z2183,(R u128 (R u120 Z2903 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u46 Z3178 46),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3907,Z814,Z814⟩,Z1514,Z2259⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R Z2429 u112 112)⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,⟨(R (R Z1210 u84 84) u96 96),Z4063,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1828,Z2630⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,⟨Z1365,Z4166,Z1365,Z1365⟩,(R u71 Z1988 71),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3927,Z854,Z854⟩,(R u32 Z1540 32),Z2294⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨Z510,Z3635,Z510,Z510⟩,⟨(R u121 Z1255 121),Z4084,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1860,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,(R u120 Z2049 120),(R Z2828 u56 56)⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z900,(R Z3946 u84 84),Z900,Z900⟩,Z1579,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1758,Z2548⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3689,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1297,Z4116,Z1297,Z1297⟩,(R Z1900 u69 69),Z2729⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,Z2126,Z2847⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3966,Z952,Z952⟩,Z1640,(R u48 Z2390 48)⟩,⟨⟨Z448,Z3569,Z448,Z448⟩,⟨(R u71 Z1139 71),(R Z4043 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,(R Z2589 u122 122)⟩,⟨⟨Z583,Z3735,Z583,Z583⟩,⟨Z1334,Z4137,Z1334,Z1334⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨(R u32 Z751 32),Z3883,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1484 32),(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3911,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2269⟩,⟨⟨(R u71 Z309 71),Z3436,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,Z1705,(R Z2433 u112 112)⟩,⟨⟨Z490,Z3614,Z490,Z490⟩,⟨(R u57 Z1225 57),Z4068,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1835,(R Z2641 u123 123)⟩,⟨⟨Z633,Z3787,Z633,Z633⟩,(R Z1373 u123 123),(R u71 Z1999 71),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3933,Z863,Z863⟩,Z1547,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,Z2511⟩,⟨⟨Z519,Z3651,Z519,Z519⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),(R Z2697 u84 84)⟩,⟨⟨(R Z682 u110 110),Z3824,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1434,(R u57 Z2072 57),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3341,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z907,Z3950,Z907,Z907⟩,(R Z1584 u96 96),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1769,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z556,Z3699,Z556,Z556⟩,⟨Z1303,Z4121,Z1303,Z1303⟩,(R Z1904 u69 69),Z2738⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z972 u28 28),Z3970,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1650 1),Z2395⟩,⟨⟨Z454,Z3575,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4048,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2594⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4148,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R Z1952 u110 110),Z2771⟩,⟨⟨Z766,Z3895,Z766,Z766⟩,Z1488,Z2203,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3917,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1531 u96 96),(R Z2274 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3443,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3994,Z1041,Z1041⟩,Z1718,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z498,Z3618,Z498,Z498⟩,⟨(R u57 Z1232 57),Z4074,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3801,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1411,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3937,Z878,Z878⟩,Z1553,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3510,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨Z525,Z3656,Z525,Z525⟩,⟨Z1277,Z4106,Z1277,Z1277⟩,Z1881,Z2704⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1449,(R u57 Z2078 57),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3355,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3956,Z921,Z921⟩,(R u32 Z1595 32),Z2382⟩,⟨⟨Z433,Z3553,Z433,Z433⟩,⟨(R u7 Z1118 7),(R Z4033 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2570⟩,⟨⟨Z569,Z3712,Z569,Z569⟩,⟨Z1316,Z4126,Z1316,Z1316⟩,(R u6 Z1915 6),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3410,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z3976,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1661,Z2401⟩,⟨⟨Z463,Z3589,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,⟨Z1350,Z4153,Z1350,Z1350⟩,(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨Z792,Z3899,Z792,Z792⟩,(R u32 Z1494 32),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3098,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1506,Z2253⟩,⟨⟨(R u7 Z296 7),Z3422,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,(R Z3981 u84 84),Z1017,Z1017⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z473,Z3598,Z473,Z473⟩,⟨(R u32 Z1174 32),Z4060,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R (R Z1825 u44 44) u52 52),Z2623⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,⟨Z1359,Z4160,Z1359,Z1359⟩,(R u7 Z1977 7),Z2785⟩⟩,⟨⟨⟨Z35,(R u128 Z3247 128),Z35,Z35⟩,⟨Z849,Z3922,Z849,Z849⟩,(R u32 Z1537 32),(R u46 Z2281 46)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3483,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z504,Z3629,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1850,(R u120 Z2678 120)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3810,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1426 u84 84) u96 96),(R Z2034 u56 56),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3327,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z895 u84 84),Z3943,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1575,(R u46 Z2335 46)⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4020,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨Z532,Z3665,Z532,Z532⟩,⟨(R Z1294 u58 58),Z4112,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),Z2117,Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z945 u84 84),Z3961,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2387 48)⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨(R u7 Z1127 7),(R Z4039 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2583⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,⟨(R Z1321 u122 122),Z4133,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u46 (R u6 Z1925 6) 46),Z2753⟩,⟨⟨(R u32 Z745 32),Z3880,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,Z2185,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2263⟩,⟨⟨(R u71 Z302 71),Z3432,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,(R Z2430 u112 112)⟩,⟨⟨Z480,Z3610,Z480,Z480⟩,⟨Z1216,Z4065,Z1216,Z1216⟩,Z1829,Z2633⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1370 u123 123),Z4167,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1991 71),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u120 Z3292 120) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3928,Z856,Z856⟩,(R u32 Z1541 32),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨(R u121 Z1257 121),Z4085,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1864,(R u120 Z2685 120)⟩,⟨⟨(R u70 Z670 70),Z3820,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R Z2059 u112 112),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z162,Z3335,Z162,Z162⟩,⟨Z902,Z3947,Z902,Z902⟩,(R Z1581 u96 96),(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u65 Z411 65),Z3525,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4025,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2560⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3690,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1298,Z4117,Z1298,Z1298⟩,(R Z1901 u69 69),Z2730⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R u46 Z2135 46),Z2849⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z3967,Z954,Z954⟩,(R u1 Z1644 1),(R u48 Z2392 48)⟩,⟨⟨Z450,Z3570,Z450,Z450⟩,⟨(R u71 Z1142 71),(R Z4045 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1796,(R Z2591 u122 122)⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,(R u70 Z1944 70),Z2761⟩,⟨⟨(R u48 Z752 48),Z3884,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1485 32),(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1528 u96 96),(R Z2270 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3991,Z1035,Z1035⟩,Z1707,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,⟨(R u57 Z1226 57),Z4070,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1836,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3789,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1374 u123 123),(R u71 Z2000 71),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3934,Z866,Z866⟩,Z1549,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1743,(R u121 Z2516 121)⟩,⟨⟨Z521,Z3652,Z521,Z521⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,(R Z1875 u5 5),Z2700⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,Z1436,(R u57 Z2074 57),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3351,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z913,Z3951,Z913,Z913⟩,(R Z1585 u96 96),(R u46 Z2346 46)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1772,(R Z2566 u58 58)⟩,⟨⟨Z557,Z3707,Z557,Z557⟩,⟨Z1306,Z4122,Z1306,Z1306⟩,Z1905,Z2739⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R (R Z2165 u105 105) u110 110),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3973,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨Z457,Z3577,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2606⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4150,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z1958,(R Z2776 u56 56)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3896,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1490,Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3236 u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3918,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1533 u96 96),(R Z2275 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3445,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,Z1720,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z499,Z3619,Z499,Z499⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2005,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3938,Z880,Z880⟩,Z1560,(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u1 Z383 1),Z3512,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),(R Z4015 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1747,(R u121 Z2525 121)⟩,⟨⟨Z526,Z3658,Z526,Z526⟩,⟨Z1286,Z4107,Z1286,Z1286⟩,Z1883,Z2707⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),(R u57 Z2080 57),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3359,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3957,Z935,Z935⟩,(R u32 Z1601 32),(R u48 Z2383 48)⟩,⟨⟨Z434,Z3555,Z434,Z434⟩,⟨(R u7 Z1120 7),(R Z4034 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2571⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R Z1317 u122 122),Z4127,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u46 (R u6 Z1920 6) 46),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R (R Z2169 u110 110) u122 122),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨Z466,Z3591,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,⟨Z1351,Z4155,Z1351,Z1351⟩,(R u7 Z1971 7),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1496 32),(R Z2221 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3102 u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),(R Z3905 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,Z2257⟩,⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,(R Z3982 u84 84),Z1019,Z1019⟩,(R u65 Z1685 65),Z2425⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,⟨(R Z1186 u56 56),Z4061,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1826,Z2624⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨Z1360,Z4161,Z1360,Z1360⟩,(R u7 Z1978 7),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z850,Z3925,Z850,Z850⟩,(R u32 Z1538 32),(R u46 Z2283 46)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3486,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4002,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z506,Z3632,Z506,Z506⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1851,(R u120 Z2679 120)⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1427 u84 84) u96 96),(R u120 Z2040 120),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3944,Z896,Z896⟩,Z1576,(R u46 Z2337 46)⟩,⟨⟨(R u65 Z402 65),Z3521,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4021,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2537⟩,⟨⟨(R Z548 u28 28),Z3670,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4113,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,(R u46 Z2122 46),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z947 u84 84),Z3962,(R Z947 u84 84),(R Z947 u84 84)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2388 48)⟩,⟨⟨Z446,Z3566,Z446,Z446⟩,⟨(R u7 Z1129 7),(R Z4041 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2586⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,(R u70 Z1935 70),Z2758⟩,⟨⟨(R u48 Z746 48),Z3881,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1482 32),Z2188,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3199 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3909,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2264⟩,⟨⟨(R u71 Z303 71),Z3433,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3986,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1701,(R Z2431 u112 112)⟩,⟨⟨Z481,Z3611,Z481,Z481⟩,⟨(R u57 Z1220 57),Z4066,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1830,Z2636⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1371 u123 123),(R u71 Z1993 71),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u120 Z3295 120) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3929,Z858,Z858⟩,(R u32 Z1543 32),Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3498,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4006,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z513,Z3642,Z513,Z513⟩,⟨(R u121 Z1258 121),Z4087,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1866,Z2687⟩,⟨⟨(R u70 Z673 70),Z3821,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u57 Z2067 57),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨Z903,Z3948,Z903,Z903⟩,(R Z1582 u96 96),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R Z417 u105 105),Z3531,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1102 70),Z4026,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3696,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1300,Z4118,Z1300,Z1300⟩,(R Z1902 u69 69),Z2732⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R Z2141 u44 44) u58 58),Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z3968,Z957,Z957⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨Z451,Z3572,Z451,Z451⟩,⟨(R u71 Z1144 71),(R Z4046 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1797,(R Z2592 u122 122)⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨Z1339,Z4139,Z1339,Z1339⟩,(R u70 Z1947 70),Z2762⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3885,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1486,(R (R Z2195 u44 44) u59 59),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3915,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1529 u96 96),(R Z2271 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3439,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3992,Z1037,Z1037⟩,Z1710,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨Z495,Z3616,Z495,Z495⟩,⟨(R u57 Z1229 57),Z4071,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1838,Z2643⟩,⟨⟨(R u6 Z638 6),Z3791,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1404,(R u71 Z2002 71),Z2797⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z868,Z3935,Z868,Z868⟩,Z1550,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3508,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,(R u121 Z2519 121)⟩,⟨⟨Z522,Z3653,Z522,Z522⟩,⟨Z1274,Z4103,Z1274,Z1274⟩,(R Z1876 u5 5),Z2701⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,Z2075,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3352,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3952,Z916,Z916⟩,(R u32 Z1589 32),(R u46 Z2348 46)⟩,⟨⟨Z427,Z3547,Z427,Z427⟩,⟨(R u7 Z1113 7),Z4031,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z560,Z3708,Z560,Z560⟩,⟨Z1307,Z4123,Z1307,Z1307⟩,(R u6 Z1912 6),Z2742⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3405,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3974,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,Z2607⟩,⟨⟨(R Z604 u5 5),Z3759,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4151,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u7 Z1965 7),(R Z2777 u56 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3897,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1492 32),(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3237 u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3919,Z840,Z840⟩,Z1534,Z2276⟩,⟨⟨Z315,Z3446,Z315,Z315⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,Z1721,Z2488⟩,⟨⟨Z500,Z3620,Z500,Z500⟩,⟨(R u57 Z1235 57),Z4076,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,(R u120 Z2674 120)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3805,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1422 u84 84) u96 96),Z2011,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3940,Z889,Z889⟩,Z1571,(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u1 Z386 1),Z3514,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,Z4016,Z1079,Z1079⟩,Z1748,(R u121 Z2528 121)⟩,⟨⟨Z527,Z3660,Z527,Z527⟩,⟨(R (R Z1291 u28 28) u58 58),Z4108,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1884,Z2710⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R u57 Z2081 57),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3958,Z937,Z937⟩,(R u32 (R Z1608 u28 28) 32),(R u48 Z2384 48)⟩,⟨⟨Z437,Z3557,Z437,Z437⟩,⟨(R u7 Z1122 7),(R Z4036 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,Z2573⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,⟨(R Z1318 u122 122),Z4129,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨Z735,Z3877,Z735,Z735⟩,(R Z1478 u125 125),Z2170,(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3413,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1006,Z3978,Z1006,Z1006⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨Z468,Z3593,Z468,Z468⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,(R Z1821 u44 44),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z612,Z3764,Z612,Z612⟩,⟨Z1353,Z4156,Z1353,Z1353⟩,(R u7 Z1973 7),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1497 32),(R (R Z2222 u105 105) u123 123),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),(R Z3906 u84 84),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2258⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,(R Z1687 u105 105),Z2427⟩,⟨⟨Z477,Z3603,Z477,Z477⟩,⟨(R u120 Z1193 120),Z4062,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1827,Z2626⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨Z1362,Z4165,Z1362,Z1362⟩,Z1979,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z852,Z3926,Z852,Z852⟩,(R u32 Z1539 32),(R u46 Z2285 46)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z507,Z3633,Z507,Z507⟩,⟨(R u121 Z1252 121),Z4083,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1852,Z2681⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u120 Z2043 120),Z2824⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,⟨Z898,(R Z3945 u84 84),Z898,Z898⟩,Z1578,(R u46 Z2339 46)⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2541⟩,⟨⟨(R Z549 u44 44),Z3683,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1296,Z4114,Z1296,Z1296⟩,Z1895,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R u46 Z2124 46),Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z948 u84 84),Z3965,(R Z948 u84 84),(R Z948 u84 84)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2389 48)⟩,⟨⟨Z447,Z3568,Z447,Z447⟩,⟨(R u7 Z1130 7),(R Z4042 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,(R Z2588 u122 122)⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,⟨Z1333,Z4135,Z1333,Z1333⟩,(R u70 Z1938 70),Z2759⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3882,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1483 32),(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3910,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2265⟩,⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,Z1704,(R Z2432 u112 112)⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4067,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1833,Z2639⟩,⟨⟨(R Z630 u69 69),Z3786,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1372 u123 123),(R u71 Z1997 71),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u120 Z3301 120) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3930,Z860,Z860⟩,(R u32 Z1544 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4009,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,(R u57 Z2506 57)⟩,⟨⟨Z516,Z3645,Z516,Z516⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1869,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R u57 Z2070 57),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z164,Z3339,Z164,Z164⟩,⟨Z905,Z3949,Z905,Z905⟩,(R Z1583 u96 96),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨Z421,Z3534,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4027,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3697,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1301,Z4120,Z1301,Z1301⟩,(R Z1903 u69 69),Z2733⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2158,Z2858⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3969,Z963,Z963⟩,(R u1 Z1649 1),Z2394⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u71 Z1146 71),(R Z4047 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,(R Z2593 u122 122)⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,⟨(R (R Z1344 u28 28) u59 59),Z4147,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u70 Z1950 70),Z2770⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3886,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1487,Z2201,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3916,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1530 u96 96),(R Z2272 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3441,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3993,Z1039,Z1039⟩,Z1715,(R u48 Z2444 48)⟩,⟨⟨Z496,Z3617,Z496,Z496⟩,⟨(R u57 Z1231 57),Z4072,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3792,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1405,(R u71 Z2003 71),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3936,Z876,Z876⟩,Z1552,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,(R u121 Z2522 121)⟩,⟨⟨Z524,Z3654,Z524,Z524⟩,⟨Z1275,Z4104,Z1275,Z1275⟩,Z1880,Z2703⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,(R u57 Z2076 57),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3353,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3955,Z919,Z919⟩,(R u32 Z1590 32),(R u46 Z2354 46)⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u7 Z1116 7),(R Z4032 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2568⟩,⟨⟨Z563,Z3710,Z563,Z563⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,(R u46 (R u6 Z1914 6) 46),Z2745⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1475,(R (R Z2167 u105 105) u122 122),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3408,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z3975,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1806,Z2613⟩,⟨⟨Z607,Z3760,Z607,Z607⟩,⟨(R Z1348 u59 59),Z4152,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1967 7),(R Z2779 u56 56)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3898,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1493 32),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3245 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3920,Z845,Z845⟩,(R u32 Z1535 32),(R u46 Z2277 46)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3997,Z1048,Z1048⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3623,Z501,Z501⟩,⟨Z1237,Z4078,Z1237,Z1237⟩,Z1848,Z2675⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u84 84) u96 96),(R u48 Z2016 48),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z892 u84 84),Z3941,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1572,(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨Z391,Z3515,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4017,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨(R (R Z1292 u28 28) u58 58),Z4110,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z1886,Z2713⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R u57 Z2083 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z939,Z3959,Z939,Z939⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨Z440,Z3559,Z440,Z440⟩,⟨(R u7 Z1124 7),(R Z4037 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2577⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨(R Z1319 u122 122),Z4130,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u46 (R u6 Z1923 6) 46),(R Z2751 u125 125)⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,(R Z1479 u125 125),Z2181,(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3415,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1011,Z3979,Z1011,Z1011⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨Z469,Z3594,Z469,Z469⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z613,Z3773,Z613,Z613⟩,⟨Z1354,Z4157,Z1354,Z1354⟩,(R u7 Z1974 7),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z800 1),Z3902,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2251,(R u128 Z3096 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448728 ok2448728)
