import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2314744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 139269) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325167) (lf 999919527894007962)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 12483436602) (lf 58827831861283) (lf 58827831861283)) (lf 57729259987013) (lf 123710025195679)) (node (node (lf 10671546515) (lf 3506491) (lf 10671546515) (lf 10671546515)) (node (lf 97318457409680) (lf 119860995244116) (lf 97318457409680) (lf 97318457409680)) (lf 14966989007) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 34638576115755) (lf 990909030104334484) (lf 69826438324303))) (node (node (node (lf 1089541) (lf 141304358887647) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 14630469637) (lf 1368103) (lf 1368103)) (lf 1441184869865881632) (lf 68725718556749)) (node (node (lf 1319057) (lf 3424537) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 16644186232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12175256455500821782594) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 3422855189) (lf 128657491050586) (lf 3422855189) (lf 3422855189)) (lf 6510223433) (lf 7047274537)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 122609976631447) (lf 1144045712428351662))) (node (node (node (lf 1368199) (lf 141304157634784) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1187975) (lf 15503515811) (lf 15503515811)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 14161191059) (lf 3277089) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123812) (lf 139648178307096) (lf 846773498580123812) (lf 846773498580123812)) (lf 1053962173398212802) (lf 141302345490649)) (node (node (lf 7969822190145161560200) (lf 3293515) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819259559) (lf 138555109113976) (lf 12819259559) (lf 12819259559)) (lf 102157552558725185994768402) (lf 7181459499)) (node (node (lf 12819112095) (lf 3473779) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 136903762026649) (lf 1728691))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151028807) (lf 53332690001951)) (node (node (lf 117108257235091) (lf 3522857) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 14832738501) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 1531274456545771540) (lf 1024077)) (node (node (lf 6509830173) (lf 3391869) (lf 6509830173) (lf 6509830173)) (lf 1135011022429847708) (lf 104576584816600607743361050) (lf 8523849851)))) (node (node (node (node (lf 548871) (lf 16980345020) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 10200743941) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 68725987057755)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14228267092) (lf 102816082665643) (lf 102816082665643)) (lf 44535120437257) (lf 140202833862863)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (lf 16040714443) (lf 131407277777095)) (node (node (lf 6241361941) (lf 3490145) (lf 6241361941) (lf 6241361941)) (lf 67623924883483) (lf 52232641372183) (lf 110621361574202983892762670))) (node (node (node (lf 565253) (lf 140754603065566) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 15435874309) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 105181121517887267174711324)) (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 17046839422) (lf 3020251173) (lf 3020251173)) (lf 120410416455883) (lf 53332690051153)) (node (node (lf 119307817394327) (lf 3162439) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172407341076) (lf 126458870415456) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 123159329751184) (lf 8121032777)) (node (node (lf 2214846487) (lf 3285391) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 999917878962176150) (lf 7449747505))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 117659019165736) (lf 4228259887) (lf 4228259887)) (lf 630859) (lf 123709890961617)) (node (node (lf 50029725442067) (lf 3178833) (lf 50029725442067) (lf 50029725442067)) (lf 104465954128038) (lf 14295916691) (lf 109412288176132714901618730)) (node (node (lf 14966579355) (lf 3375481) (lf 14966579355) (lf 14966579355)) (lf 499757) (lf 1117012018962530456) (lf 206716307046456))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 15704580202) (lf 128104447402121) (lf 128104447402121)) (lf 98530627489893313900199942) (lf 69825364451415)) (node (node (lf 954848892909928580) (lf 3260715) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 15637979301)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (lf 12416524441) (lf 121510599237843) (lf 7449960551)) (node (node (lf 123705863938201) (lf 3506557) (lf 123705863938201) (lf 123705863938201)) (lf 4228341791) (lf 122610379350171) (lf 8523833451)))) (node (node (node (node (lf 9518817198302440767492) (lf 69827243663423) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 51133398294557)) (node (node (lf 1695919) (lf 3293461) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 14630920282) (lf 129205167038635) (lf 129205167038635)) (lf 12101532526851584983048) (lf 122610245099679)) (node (node (lf 18143619768329) (lf 3408193) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 123159664394326) (lf 3959840787) (lf 3959840787)) (lf 8781650092566125297862) (lf 130857454854342)) (node (node (lf 10537361557) (lf 3309923) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550600218) (lf 1540278906820018198) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 140203706269886) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 16643981317) (lf 96218610196643) (lf 96218610196643)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 3422740499) (lf 3375389) (lf 3422740499) (lf 3422740499)) (node (lf 401453) (lf 116558433779736) (lf 401453) (lf 401453)) (lf 129207314784459) (lf 1585320401457348688)) (node (node (lf 119307280490633) (lf 3408201) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387141673934684180) (lf 139653010145376) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 6107603027) (lf 16712016103)) (node (node (lf 4228112411) (lf 3441009) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 123709622509781) (lf 1657385142991847472))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 1105992) (lf 26940786647049) (lf 26940786647049)) (lf 13758931139) (lf 9298167940976408625308)) (node (node (lf 1677893651) (lf 3227943) (lf 1677893651) (lf 1677893651)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 6241755205) (lf 9445746397716005191888)) (node (node (lf 50031738740763) (lf 3375445) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 14698569923) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 52233044189259) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 16912539772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 47830836371475) (lf 3391797) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719401) (lf 14630469704) (lf 3288719401) (lf 3288719401)) (lf 6375989323) (lf 1605796)) (node (node (lf 981886983952629915) (lf 3178845) (lf 981886983952629915) (lf 981886983952629915)) (lf 136351858360472) (lf 121510599237829) (lf 8523735143)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 122610245066955) (lf 8255266875)))) (node (node (node (node (lf 1335443) (lf 1720444884831944766) (lf 1335443) (lf 1335443)) (node (lf 11342749859) (lf 14227767301) (lf 11342749859) (lf 11342749859)) (lf 1441185969646010416) (lf 68725987057749)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15436226662) (lf 129205167022243) (lf 129205167022243)) (lf 50033081294923) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (lf 6510223439) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 119311441748119) (lf 1144045712696983758))) (node (node (node (lf 319495) (lf 141304224751841) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 82814444134824463330082835) (lf 3522847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 129207314768067) (lf 1585320401457250336)) (node (node (lf 7969714099905612644488) (lf 3539273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416606359) (lf 139653412798566) (lf 12416606359) (lf 12416606359)) (lf 5839151171) (lf 136355080093864)) (node (node (lf 6375858207) (lf 3539313) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 123709622509721) (lf 811091))) (node (node (node (lf 237573) (lf 3416479) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582308) (lf 14362402902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1630279) (lf 69825498701915)) (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 12482838586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13758980293) (lf 9445746397715736690848)) (node (node (lf 10404369013426501156891) (lf 3490133) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 991289) (lf 51132995624981) (lf 876621)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 104576584825608357357961290) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 1035941177349128326) (lf 105785658223678075989245982)) (node (node (lf 118207768879251) (lf 3522869) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 16643981384) (lf 3288703017) (lf 3288703017)) (lf 7449862223) (lf 61029808365607)) (node (node (lf 2214830107) (lf 3162463) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 990910679573217476) (lf 8523735087)) (node (node (lf 6644080675) (lf 3539327) (lf 6644080675) (lf 6644080675)) (lf 12819325087) (lf 999920078253867210) (lf 8389615709))))) (node (node (node (node (node (lf 286725) (lf 17181941980) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 17114325151) (lf 1810525)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 589841) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 40136939708425) (lf 123710025162959)) (node (node (lf 14429642899) (lf 3522875) (lf 14429642899) (lf 14429642899)) (node (lf 97318457376912) (lf 123159530176596) (lf 97318457376912) (lf 97318457376912)) (lf 16040730831) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 73733) (lf 141304358887615) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 14630821978) (lf 25841275035683) (lf 25841275035683)) (lf 1597507) (lf 68725718556701)) (node (node (lf 1450129) (lf 3473689) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328513094859710530) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094107685) (lf 136354072559706) (lf 4094107685) (lf 4094107685)) (lf 101553310987325458780586000) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 118211661586583) (lf 909417))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 10200743943) (lf 15503581351) (lf 15503581351)) (lf 945866985711370435) (lf 139103322218701)) (node (node (lf 10403111059) (lf 3457315) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 123710025179297)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 12819259543) (lf 139654620758136) (lf 12819259543) (lf 12819259543)) (lf 14430150867) (lf 7181262891)) (node (node (lf 14966595743) (lf 3506547) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 136904298930329) (lf 1720498))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 15435874311) (lf 101716168335525) (lf 101716168335525)) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 990906280989769924) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 1531270608053633044) (lf 1024045)) (node (node (lf 6509830169) (lf 3416479) (lf 6509830169) (lf 6509830169)) (lf 138551150084252) (lf 104576584825607806998102042) (lf 8389615723)))) (node (node (node (node (lf 286739) (lf 140754468700348) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 10201636888) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 53332555816989)) (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 14362001425) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077023300) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3326271) (lf 18143619768341) (lf 18143619768341)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 14966972615) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (lf 94902964506261946789871642) (lf 1540282755446358086) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 140754603065534) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 15436128358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6644342851) (lf 123709890978005)) (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 92369177608216) (lf 4094009387) (lf 4094009387)) (lf 129206509478091) (lf 53332690051105)) (node (node (lf 119307280507017) (lf 3211591) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387141674337452068) (lf 128657893703776) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 123159329734800) (lf 8121032745)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 972895731106496662) (lf 860241))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 12482723847) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 14161240211) (lf 3309861) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 141302345474265)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128022) (lf 14698602707) (lf 131407411765419)) (node (node (lf 12819095703) (lf 3408249) (lf 12819095703) (lf 12819095703)) (lf 499741) (lf 1117015867454570648) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3326217) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 16643981319) (lf 128104984289445) (lf 128104984289445)) (lf 98531217785703672605851654) (lf 52232909938719)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 6376005711) (lf 1900740)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 119311307530437) (lf 8523735147)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341883) (lf 121510733439179) (lf 8523833435)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 12483338298) (lf 2751766563) (lf 2751766563)) (lf 4094107681) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 12101532530700077023240) (lf 140202699612367)) (node (node (lf 31338296188951) (lf 3440961) (lf 31338296188951) (lf 31338296188951)) (node (lf 1532083) (lf 126458199326806) (lf 1532083) (lf 1532083)) (lf 1712209) (lf 130857454854310)) (node (node (lf 12684861595) (lf 3359079) (lf 12684861595) (lf 12684861595)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 16644087928) (lf 11342766243) (lf 11342766243)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 5570224147) (lf 3440925) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 120410416439491) (lf 12986944728738600452128)) (node (node (lf 119309428007061) (lf 3424585) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674337337364) (lf 128658296356966) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5704933443) (lf 15638257833)) (node (node (lf 6375596059) (lf 3457393) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 136903762043093) (lf 1007715))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 14227767303) (lf 57727649128485) (lf 57727649128485)) (lf 14295802051) (lf 1826911)) (node (node (lf 46730922074131) (lf 3260711) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 136350717116456) (lf 4228243495) (lf 4228243495)) (lf 630853) (lf 8302034753247350751392)) (node (node (lf 50031738707987) (lf 3391829) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14698569875) (lf 15772237994)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 52233044189211) (lf 141303956185273))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 17046683655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 10256524826167014998022) (lf 3424565) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288719401) (lf 15033172040) (lf 3288719401) (lf 3288719401)) (lf 7449731147) (lf 15570862244)) (node (node (lf 981886983818403986) (lf 3195229) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 121510599237781) (lf 7449927759)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 122610245066907) (lf 8255135803)))) (node (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 14228168788) (lf 11611185315) (lf 11611185315)) (lf 1441185969646010400) (lf 53332555767837)) (node (node (lf 401425) (lf 3326231) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979623499) (lf 9371954918371161194702)) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (lf 53331750395977) (lf 1908841)) (node (node (lf 14832378013) (lf 3506535) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 122610110881991) (lf 1144045712696983726))) (node (node (node (lf 581639) (lf 141304291885304) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 17046741118) (lf 15503532199) (lf 15503532199)) (lf 14161584323) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 981897982156300482) (lf 1585320401323032608)) (node (node (lf 7969822190145161576596) (lf 3162443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308711) (lf 136355146301546) (lf 12819308711) (lf 12819308711)) (lf 5839151123) (lf 1925227)) (node (node (lf 86441664369572614550798358) (lf 3359091) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124061) (lf 136903762043033) (lf 811059))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 89464347790445215167578120) (lf 14630469639) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 47833655337027) (lf 53332690034719)) (node (node (lf 5704458261) (lf 3424553) (lf 5704458261) (lf 5704458261)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 14832738507) (lf 9445746396616225063072)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 46734814781461) (lf 876589)) (node (node (lf 6509830175) (lf 3195259) (lf 6509830175) (lf 6509830175)) (lf 103916332482716) (lf 104575551798932480008470554) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 1035945575395639430) (lf 123710025195735)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 401453) (lf 16912449608) (lf 401453) (lf 401453)) (lf 100949364644900102929465414) (lf 56631493189671)) (node (node (lf 1946378261) (lf 3211615) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 8117540287063797563540) (lf 69826438324327)) (node (node (lf 2886000675) (lf 57349) (lf 2886000675) (lf 2886000675)) (lf 17114325179) (lf 999920078253867162) (lf 8389615677))))) (node (node (node (node (node (lf 155655) (lf 17181941948) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 1144019321196232862) (lf 53332555817045)) (node (node (lf 1695889) (lf 3490067) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 1187912) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453641) (lf 140202833862871)) (node (node (lf 14429708439) (lf 3162431) (lf 14429708439) (lf 14429708439)) (node (lf 97318323159184) (lf 126458065109076) (lf 97318323159184) (lf 97318323159184)) (lf 13893198023) (lf 13208364209916567142438)) (node (node (lf 6241394717) (lf 3440993) (lf 6241394717) (lf 6241394717)) (lf 34638576050203) (lf 1761367) (lf 69826438291535))) (node (node (node (lf 172037) (lf 141304358756543) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 15033171973) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 105180088500219139439820828)) (node (node (lf 1712273) (lf 3490073) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 12175328519692063703115) (lf 9371950412022486253726)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825508373) (lf 138553095848026) (lf 3825508373) (lf 3825508373)) (lf 123709085573325) (lf 66527500754985)) (node (node (lf 1302559) (lf 3309933) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 122609976533143) (lf 909393))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 10201653272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 139103322218653)) (node (node (lf 12013723795) (lf 3178789) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 11274879016) (lf 3288719403) (lf 3288719403)) (lf 5436448843) (lf 141302345490641)) (node (node (lf 32437673631771) (lf 3359055) (lf 32437673631771) (lf 32437673631771)) (node (lf 12013854871) (lf 139654889193596) (lf 12013854871) (lf 12013854871)) (lf 14698586323) (lf 61030076801099)) (node (node (lf 10671579287) (lf 3539315) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 1117015867454570708) (lf 2039929))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 56630687883331) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 1695823) (lf 7181459491)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (lf 8120639513) (lf 12544200348022960848916) (lf 1639378441197944876)) (node (node (lf 87046200935750735069642768) (lf 3441021) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 122610379350227) (lf 8389615707)))) (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 11274616837) (lf 12013887651) (lf 12013887651)) (lf 4228325425) (lf 51133398294605)) (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 14362484822) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 122610245099727)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (lf 16040714439) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3539297) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 140754602934462) (lf 1220741) (lf 1220741)) (node (lf 10847144904496058220550) (lf 15704342533) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 368683) (lf 102264782405656) (lf 368683) (lf 368683)) (lf 120410282221763) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3342663) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674337452052) (lf 136354475212896) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1728595) (lf 7047028777)) (node (node (lf 6375612447) (lf 3375473) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 999917878962077846) (lf 860209))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 12483354682) (lf 26940786663433) (lf 26940786663433)) (lf 11953832472922519257092) (lf 9298167940976811278492)) (node (node (lf 7748434236364146507923) (lf 3162407) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 141302345474209)) (node (node (lf 32437673615379) (lf 3342673) (lf 32437673615379) (lf 32437673615379)) (lf 101167016493206) (lf 14430134467) (lf 15973834954)) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (lf 1024061) (lf 1117015867454554264) (lf 206716307046456))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 16644104312) (lf 128105521160357) (lf 128105521160357)) (lf 98531217821735768159698950) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3440943) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 14227767368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449747535) (lf 1900708)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622809) (lf 121510330785989) (lf 7449960527)) (node (node (lf 1008894837821505680) (lf 3359103) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341871) (lf 121510733439131) (lf 8523833403)))) (node (node (node (node (lf 1335431) (lf 1720444884832075870) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 589829) (lf 3020234789) (lf 3020234789)) (lf 4094042145) (lf 68725718605853)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077006856) (lf 140202699612319)) (node (node (lf 18143619751945) (lf 3473729) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 128657222615126) (lf 1466531) (lf 1466531)) (lf 53331750412361) (lf 127558852591782)) (node (node (lf 14832345243) (lf 3408231) (lf 14832345243) (lf 14832345243)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 140203773452495))) (node (node (node (lf 73735) (lf 141304359002337) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3408159) (lf 3422773267) (lf 3422773267)) (node (lf 368677) (lf 119856968712216) (lf 368677) (lf 368677)) (lf 129206509461699) (lf 1585320401457348640)) (node (node (lf 119309428072601) (lf 3457353) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819308723) (lf 136354877866086) (lf 12819308723) (lf 12819308723)) (lf 5704933395) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 119311441764505) (lf 1007699))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 57727112224777) (lf 14228185172) (lf 57727112224777) (lf 57727112224777)) (lf 14295867589) (lf 53332690034775)) (node (node (lf 5704425491) (lf 3309863) (lf 5704425491) (lf 5704425491)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 761933) (lf 9445746397716005191840)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466985) (lf 8043744303020015894674) (lf 130857655943338)) (node (node (lf 2214846493) (lf 3539321) (lf 2214846493) (lf 2214846493)) (lf 8389107741) (lf 51133398278171) (lf 141303956054201))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 17046757502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 10256777031044682629126) (lf 3473717) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 401455) (lf 15435874376) (lf 401455) (lf 401455)) (lf 6375989319) (lf 1892455)) (node (node (lf 981886983952621714) (lf 3277149) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399027) (lf 119311307415701) (lf 7449927727)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 122610245001371) (lf 114248139091603012690067514)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 11611218085) (lf 14362001413) (lf 11611218085) (lf 11611218085)) (lf 1441185969645944864) (lf 68725987057741)) (node (node (lf 663569) (lf 3375385) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 8265145767599913156766)) (node (node (lf 10330428900450345598984) (lf 3391811) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094058533) (lf 123159932829786) (lf 4094058533) (lf 4094058533)) (lf 5436448841) (lf 8121032807)) (node (node (lf 12684861589) (lf 3539303) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 122610110881943) (lf 1076488969238724782))) (node (node (node (lf 1122439) (lf 141304291885280) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 1187847) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 123710025212121)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819308695) (lf 138554169589866) (lf 12819308695) (lf 12819308695)) (lf 6107586627) (lf 7449960523)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 136904298930389) (lf 679987))) (node (node (node (lf 630789) (lf 3482023) (lf 630789) (lf 630789)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56629748359235) (lf 53332690001999)) (node (node (lf 5704491029) (lf 3457321) (lf 5704491029) (lf 5704491029)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 7181492323)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 51132995510293) (lf 8389484621)) (node (node (lf 2214830105) (lf 3219847) (lf 2214830105) (lf 2214830105)) (lf 138551150198956) (lf 104576584825608357357961242) (lf 140754200232120))) (node (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 11275477032) (lf 32438747488291) (lf 32438747488291)) (lf 1035945575865442438) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 401449) (lf 17046683720) (lf 401449) (lf 401449)) (lf 14027448523) (lf 61029808136231)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 990910679573217428) (lf 61030076833871)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 999920078253801626) (lf 8389369917))))) (node (node (node (node (node (lf 286727) (lf 140754468700348) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1187973) (lf 12013838499) (lf 12013838499)) (lf 4228358201) (lf 53332555817037)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 14227767313) (lf 96218878664867) (lf 96218878664867)) (lf 57729796874309) (lf 123710025162911)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (lf 32439015923739) (lf 52232641470487) (lf 69826438291503))) (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 15033475168) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 105181121531399715726917660)) (node (node (lf 1204243) (lf 3522841) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 17046683665) (lf 3288703019) (lf 3288703019)) (lf 113813212455107) (lf 1843297)) (node (node (lf 101715631349911) (lf 3342661) (lf 101715631349911) (lf 101715631349911)) (node (lf 4093943829) (lf 139652607492186) (lf 4093943829) (lf 4093943829)) (lf 114912791199888) (lf 57731273269289)) (node (node (lf 2214846491) (lf 3342701) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 999917878962176198) (lf 909361))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 14161207443) (lf 3195173) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 116559507521576) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 141302345490593)) (node (node (lf 50029859676187) (lf 3440975) (lf 50029859676187) (lf 50029859676187)) (lf 12819161239) (lf 14295916739) (lf 61030076801067)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 1008925627905638552) (lf 25233924200))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 15704342535) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 702645114753925252) (lf 3244331) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 5436465227) (lf 13060772241828601151522)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 4228341807) (lf 122610379350219) (lf 8389615675)))) (node (node (node (node (lf 548899) (lf 69827243663455) (lf 548899) (lf 548899)) (node (lf 801734203301724323) (lf 11275378728) (lf 801734203301724323) (lf 801734203301724323)) (lf 4228325409) (lf 68725718605909)) (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 14630469649) (lf 129204227498147) (lf 129204227498147)) (lf 99135754491495030974873608) (lf 140202699612375)) (node (node (lf 31337759301653) (lf 3375425) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840803) (lf 119861129461846) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3228003) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 1540282755446358038) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 1153061708313116862) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 15704563818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5570617411) (lf 139103322218715)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 10201137176) (lf 3288703013) (lf 3288703013)) (lf 129206375243971) (lf 53332555735073)) (node (node (lf 101715631349909) (lf 3375433) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387139474911428628) (lf 138553498501216) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 5839167571) (lf 66527500509225)) (node (node (lf 2080595991) (lf 3408241) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 999917328870719638) (lf 663601))) (node (node (node (lf 684626317392527492) (lf 3260675) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128487) (lf 589831) (lf 57727649128487) (lf 57727649128487)) (lf 11953868503918561476612) (lf 9298154428528259072156)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 126455112319016) (lf 4228243499) (lf 4228243499)) (lf 663629) (lf 141302345441489)) (node (node (lf 50029859659795) (lf 3227987) (lf 50029859659795) (lf 50029859659795)) (lf 104465954029718) (lf 14430134419) (lf 15973834922)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 1794139) (lf 206716307046456))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 16912449543) (lf 128104447385737) (lf 128104447385737)) (lf 118211393151171) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 14362001480) (lf 1450033) (lf 1450033)) (lf 5302214727) (lf 15570862244)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 121510330785941) (lf 7449960495)) (node (node (lf 1008894837821472912) (lf 3383707) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341855) (lf 121510733373595) (lf 8255266907)))) (node (node (node (node (lf 1597575) (lf 1720444884832075838) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 1089608) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 3825606689) (lf 53332555767885)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 15435874321) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 140202699579599)) (node (node (lf 10330320810210796666888) (lf 3506497) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466515) (lf 136353804124246) (lf 1466515) (lf 1466515)) (lf 5436465225) (lf 1071984270166769830)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 119311441748167) (lf 140203773452463))) (node (node (node (lf 188423) (lf 141304358969569) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 16912523388) (lf 11745435815) (lf 11745435815)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 5570256915) (lf 3440927) (lf 5570256915) (lf 5570256915)) (node (lf 499757) (lf 123155503644696) (lf 499757) (lf 499757)) (lf 129207314800843) (lf 12986944728738600452128)) (node (node (lf 6789122479188201341064) (lf 3490121) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416606375) (lf 138553901154406) (lf 12416606375) (lf 12416606375)) (lf 6107619411) (lf 16712016041)) (node (node (lf 6375596055) (lf 3506545) (lf 6375596055) (lf 6375596055)) (lf 499771) (lf 136904298930391) (lf 1007667))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 954875284410613892) (lf 53332690034767)) (node (node (lf 1946361877) (lf 3375401) (lf 1946361877) (lf 1946361877)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 14027432139) (lf 9445746397716005126304)) (node (node (lf 10404368998033204142098) (lf 3473749) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466969) (lf 1744981) (lf 1024107)) (node (node (lf 2214846489) (lf 3162491) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 51133398212635) (lf 136904835801273))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 963883583311200390) (lf 105785658228184424664121374)) (node (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (node (lf 3288703017) (lf 15704342600) (lf 3288703017) (lf 3288703017)) (lf 7449731143) (lf 61029942616135)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 121510330671253) (lf 8523735119)) (node (node (lf 3422855203) (lf 3506559) (lf 3422855203) (lf 3422855203)) (lf 12819325103) (lf 120410684874907) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 14093884496544365527102) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 774711505958748292) (lf 14362386518) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969377509408) (lf 68725987057693)) (node (node (lf 1187977) (lf 3408153) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979607107) (lf 9371954918371161194654)) (node (node (lf 10330428900450345582600) (lf 3490115) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094058517) (lf 126458467762266) (lf 4094058517) (lf 4094058517)) (lf 6510223437) (lf 7047274569)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 122609976631495) (lf 1144045712696787118))) (node (node (node (lf 1237127) (lf 141304291852512) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 14161600707) (lf 139103322218709)) (node (node (lf 12013707411) (lf 3244321) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 1053962173398221003) (lf 141302345490653)) (node (node (lf 7969822190145161576584) (lf 3244363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416508055) (lf 139653681234026) (lf 12416508055) (lf 12416508055)) (lf 6107586579) (lf 7449960491)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 123709622493337) (lf 1666398938913718322))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 83418980732527781374738436) (lf 3506473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (lf 8120639513) (lf 1531274456545771588) (lf 8389484589)) (node (node (lf 53328528777241) (lf 3375485) (lf 53328528777241) (lf 53328528777241)) (lf 138551150198940) (lf 104576584825608357357895706) (lf 136904768684216))) (node (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 12482723857) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 14429659287) (lf 3440955) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 117661971955796) (lf 97318524526761) (lf 97318524526761)) (lf 14027448519) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3342687) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 972894631594852500) (lf 61030076833839)) (node (node (lf 6644129827) (lf 1089543) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 990912328639266970) (lf 1711436586065559612))))))
set_option maxRecDepth 524288 in
private def p2314744 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d843b18062979f136c4014bc18a8616cc2d44b7f8a1a2dfa5c6c7970a1a024a5c0c2990ea92dfe175809296f72dec59587e3165e2dfc4048b8d17022dfc5bd8b2b0fd22cc43f18b2f0fde2c7454a8a61144e0f641eb8071179e17f42548bc110612f3e5bd8b2b171a2e043f48b31073620c25c6cbcf17a60e7c5c64bd396f62cac3f78b1d179e17cc3e14bcf96f62cac3f48b3114c22a543f78b1d17420ff45138bcf0f822e445e8c29307652f3e5bd8b2b0fc62cbc3f48b31144e2a543f78b1d16fe29845d083fd100620cc3478b11165a2d344e5885911e22724431895d0ca61edc3da85ff10120ed41ec83d700e20d64256832d019e163c0758b8707660334149801e979b1da45944b8196fe2dec59587e916621f8c5978b811042200a5e5c993178b27bc46b4b8196fe2dec59587e916621f8c59787ef163a2a545308b8110462f0428485fd0736201a5c0c76716fe2dec59587e916621f8c59787ef163a29845138bc50f2a142459485f90bfa1f045c8882d10662cb440483b507422e025e2cb7f16f62cac3f78b1d171a2f145e3c7c1073e17ea5e2cb7b16561fa459887e3165e20b44198b2d171a2f1454a8a2707b201c45bf87ef163a29845e385fb076617f45c884d9179308143784bc796f62cac1da87670fd22cc43f78b1d152a298451383a102d2024c3cb8b290f862e045c84bc596f62cac3f18b2f07ae2e365bf8b7b16561f8c5c64bc385120eba5e0c3ff07fa024a5bfc31316f62cac3f18b2f0fde2c7431c8a95144e18ec03883d716fe2edc1d64b8f8abe1164222844296ff2dfc5bd8b2b0fc62cbc3f78b1d0c722a54513863b00e20f5c3f48b3114c20ff45d08b8f07622ede2f687c2975b278c4e54b9381b62ada4ccc9b513312e3e14683a7172218025bfcb7b16561f8c59787ef163a18e454a8a270c7601c41eb87e9166217bc5df4b7b96f62cc454a8a6116fe0a5c5e0809307fe2edc5978b930e961edc418882b174207344198b2d169a272c42c88f1178620241da8b8f073a12ec26c8bad16a52f0e5bd8b31152a29845bf82971782024c1ff8b930e9620c45db8b2f105607244008b9897832edc5978b7b16622dfc5c9829905222a545308a27095612d4038801f07b2057c18d8bbf87f60eb25dec3ff0d3220c25bdcbb7165e2e4c5bf829705320a4454a8a61144e1fac5bd8b1d097212dc2588b91003e024c038816b063618ec5dc4bbb819e0cba5dbcb9316fe0a5c14c8291152a298451387e10fca2cc458e84b9096e12c45c8801f012601c45db816b06360ffc0d083ac97730eb40e785fa976f2e4c5bf829705322a545308a270fc21f945988b1d09722e8400f8bb182d617ea5c9cb930e992e7e2c78561172b2eac4ae4b93944e29845bf829917262e4458e87e5165e1fac59887c1172a1ecc54a876716f21e2c40283ff165220cc1d68b2d038a2e7a5c9cb7f17260ea43e14b9397622e4c3008b1d0fd62cc45dac3fb10612ec65308a95172a2e4c3008b1d0fd62cc45bc83ff17330c4c1d64b93972a2dfc14b829905222e4c58e87eb0fca2cc4597874d104220125c9ca9514c2289c2ff8ba116621f845978b930c7601c25cacb7f052e0a6454a8a61144e0e845ca8b3117322cbc3f28b1d172218045d0c6950d26024a5cccb9516622dfc1cc839d076a0a641488a95144e0f6403887c3152a29843a6876716f21e2c5948b99100620b427081cd17622e845964bb390b2254c2b04bb1944e2ea25d7c0d50ac12eb61a9834a9757218c4a84ba98de21bac39b821e974f1c6c3754ba590c625742c54ba38e361f625d0c7b3173f1c745cec3590f962724431899317371c0411083509733289c53087b70f6620cc5968b4d0e3a0d644e489cb10c621644c988f10e020cac1108b99003e031c1a84b9984222e5e21d86f0972b2dfc1d0829905222a545308a270fc21fac5978b1d07b201c45c9c6390bfe2e462a98551003d2e2e31c807096ff298454a8b8b16622dfc5bc874e96ff2e2c5988b7f14c2289c1ff83af07660c6418d801f0ea62e3e54a8a27097212bc58e87e5165e0f641eb807097172dfc5308a270fd62c743a984b916f60ec45c3c3190636007a5bdc7e1165e0f645bd4b7f952a29845c3819316fe05a43a78b7916622dec3a94b7f96fe2e1e5c3816b06362c741d587eb07f62cc25c3ca61144e2e2c5b6801f06322e1a5c5cb8b02de065458e87e5171b20245974b8b963a1fac59883ff17130c4c1d54b8787561d3c0e38a9514c20bac0498b858a121d4a5bfcb1d0fca2cbc3f58b310ea62a545308a27076a0e6c0c9839f07ae01c425784ab16fe05940e4801f0e9e1d9c3c58b2917022cb45c1c83310592e063db87b306b21c743e489c91396218c42c899311e21c0419582210422083a5bfcb1d0fd62cc454a8a6101262df63c9874e96f72a5451387e10fd62cbc58e83d7096201c25bcc7930f22024a5bbc87b16eb018c424886e96e71da43804b71908a03545b7c84300212db625c875296d70044031884313b221b25b4c3d710112d9e25b86930bf12d96008807f108e277443d4b6390f601fa5b0c85b13c92d7e4dd89ef13912d7621c874c96b715342a7801e96b303fc2d54b578e3a1f225aac23b0e292d4e1958b5184221bc25a7c4530de12d361ac87ca96971c743e34b498e3a2c125a3c02d017a06440b6808100e1) (ReplayFast.packedGroup 6 0xa40128be897ef1bd462f8a39004e00945fb88ef18c7218c4f68771102d31865ad86870b51317e0e989fd188231760f18a2498b716dc41b86850db216b436a84ff09be149a62cc5430b5531062db88370d0a1b642d485ad09fe153423c4ba1822606bc02c800113f603d444a884911562e840aa4c3f8cb220625d0c309174130ee2a185b10d0a16a2194c32911b90b5634885ae849f00a401289c91396218c42c89ed12a6158c50c85430b6216a43298685187d08b608981af01d608841278a0d188208b438d8c3b05aa315c518836b069a0c4c3ed8a110fce1fb40f18a35147220d45124c578f6e2e82629c54518a530ee506822100b2000c00089fb07ca0b4c11588cf109222ac0aa838306f20d3c1b58a31004e23ee623832a85ab03ac0d78113049e3104116871b141a0884013802505aa28c41b5834f069a0c1c18987db14220edc19988fb11de28a4431871313da1d9c411881714710b5607581af022630ec183822100b2280400089fb06a20c24508815518060fec45584e51472212443d87cb00fe272416a8c4a9877044c5d0c027004a3122116ca0d0442050c50189fd004e00941168a3106d60d341a783070f820c4c60783e514220edc19988f110b224c461d8a2911f61fb43f887f3147228b451084011742314625c8600987700a4011873516aa11645f2c491142923ee02c8a01004e0094001800113f60ccc477886311f625741c682cd0456233c4688849109a22ac43e815717e601fa116c027004a2f9411687b718752f9602c8003000227ec169822b119e2124455815507060de45f2422d84420164001800113f630f4628822d119e2124455830902a9314661e87bd0f9a272443189ed132625743dd8beb18a131560f18a251032194c3348a2118a718ac2fd4c51860e0164500800113f60d441848a1102aa0fec4558a391092205c43d878700fd23e643088f8989f0f644044c4d8d1e20b2622cc4512a5312e43189ed102d31261978c4791e2311642c8c4393961f2a620c24f022606bc02c8003000227ec07a88951132212442888ab11a605540ab822b0fe60b4c166830917f623bc43188fb180130fe40c8a38987b009c0128c3b8f9a272c61cc9e311e20cba61bc85f12b130d61978c3392b230c64c588f6985f24c4616c9e312a530ae2a185b10b521a1433d8a390fd62882614c8351009309e3b887cf184b205c611c9c9184327bc4f64c1f8dfe30765eb89c8983727344e789b0982f1a3c2d74c158c121ffa5fec4610dfd2fc649a8329936a2742127c221022606bc0758029004e00941948bf10e36093c5fe872b1462305c60a87b50f6e0cbc47b885f12b2158c50c81e3144a16f43ec8c19906e20e451c87e114693056272822100b228040138025000227ec60a8a1102aa0c4c455835110920f941fd887b147201fc0f182d5144a205c4f6886311de0ccc1da83cd146a20e44024c1597f60c2447788f710c6217c47d895903c60edc5128c150719305e6018a1103c60edc5fd8a2511e223dc42c885f1222256420c8c15805200941f283eb147220dc41687d90cfe16f45108a190a6e158a609c9ed10c630464e487ca981f27f40108c0d862e0c5400f4c0b9402000c4fd807f045e21f4604c9c711a12ff65f88329022606bc02c8a01000227ec07a8895112e2264424884d10a222ac43e88d302aa055c1848bfb0fe623bc43188fb17fa01fc1698c01876e0e325fec00313f601f4390822e97e30ca41108113035e03ac02c8a01004e0094011800113f62ff45f8826111ae2364431885913da23c45fd8a1102aa0c4c60188ab06a2139442483e507f621ec51c807f05aa205c3db832e97ef0c241974bf1844201645008003000227ec1638bf1180208bc5fb807f10f6212445581550fe6055a5f8c22108220b1c02c8a01000600044fd8c01045e2fdc03f887b109222ac0aa8309082a2fc4603c38d180b218c47d4bf789ca10546018a1106122fdc5f887b30f6a218c4ae899317d5300e1898bff06a1300602c8001119e2124455815502ae1fcc5fb4bff940627f41fc83f701252ff61948113035e01640138023000227ec07a8895109222ac0aa81570fe62fec478885911b22fdc1304bfb86122fe60138025065d2fde184841517e2218c20888fb082a0e325f0c49107130dfc46f43878e621f621c2c49106ff217c49b4329822606bc0138025059a2f841c2838706fe0e2419488f110b2244420c4bed8c7e200a5f5c4670b1613e437f48e992c2273c4f94389835e0b345f0838906fe0e1c089805b00b22804001800113f6093c474815717da287429b8beb17e2218c4ae89bb17e601fc43d884911ca0a145fac6dd0f7d2fce29b866708ce162a5f8c027004a23bc1944beb859a28040138025000627ec1178beb11a12fbe22c871497db0b345008027004a00044fd858501ea225c5f5c84d10fa01fc19488f110b224c45f18a1497d314c42b14be790c627243e64be5804e009419487cd175b2eb44784be38052008c5f248e9849e0b3402d8a01000627ec45588af1092214443d8895119e23a403f82850226009c012832911de218c4c98be297cb1244274849497c7000c00089fb01ea08bc23386dd0efa1bfa5f0c05b00b2000c000815505062f7e4578bdd935223a25edc30907860caa5ecc8ef17af27bc4c94bd58342193426d875297a7)) (q (ReplayFast.packedGroup 6 0x25a44fe8021191e206440b83bd0ca61d9c3b58a110b5228b4296854b16b628845c0860f092e1782428c029004a008c0f1811f113e228442c885b12a626142b386051442152c2d485210ca61ae2089c029004a32a2001ca1d01d6280c4fe80250046000c00089fb0a862f042d586530a16044c08f81a903c6289435f86870af2024c21b82c308f21bd407a8c5f18c222645068c0310a22844469822f18cd044e089889c99c305ac1d948e190c22382630ca0313fa0084121824118c1236e4e788da98c331840494cd98ca619b466c85a899bf009c012802311ae23bc12b8409066533761998cdb96c21ffa1bcc5dd1441017602e837906ae1edc0138025004630e608f8c39113d33662a58a20909301c422a86f086f301741bc884896c32d84479437987ca050c1ab8cc1076a0de45cc8a1099af1cdc5064cb78c3232dc6484ccb96c22552424c1af00ba332c4244cd586b62834669c7370fb5332e1ab8cca999f324450c4ccb9982332c6678a3899a308ec3894ccf82860ed45df83b714212efe1898bbe9997008c012811f113a218c4f688a110b6244c665841e999b197c40c4ccb80b2280400089fb1032205c33886690596315a664c697198f1e544144cc5902a330e61089809983009c0128023023e0ccc65accad113d212602c81af000227ec07a8895109222ac0aa805d196932fe1738092997b255465dc6bb1973216c4c24cb586ae32d265bc9590ffe217c4f44bab975627b265ac0250046047c44f885911e22fea659ccad122132be452885f195d32c633186b909db13b440a4caf93a61f2a656c9e311e1326e64d881499571c8c3e64ca98ac62fa42968a21194f19ec2d44ca593a6328e4c588a4870b206450a838513ed32865ab87711849327e64b87c8993b216c4e64c9b98462d5a454c9d91151325e4e689cf1225320e40c84f9102d315e03f815710f62e864ee88aa96f3308c40c49718b1613dc40a422d8eee2052089c86313da206202ecba1045a044c0e9814301d6078c512805d12e2315c51849719906326c5bc89711471320e3db8027004a320c51c87e1065e28d441c8c96993728d43f387e114220fec51c49718fda1fac3f48a11144228b45ff862f0cfa12dc2fe405d83c62e84116811301d60174208840b12e132661b58c9584ae28324b8c3e5144a009c012802312e21f2c518833311e2325c42c883711b228e412b83eb141a28441b58c8786260d2a4b8c027004a31aa02ec05d03c628945d0822d0226009c01289711462321c51a8c95192e0f341994c97804e008c47888f710b2217c46c8959192228642de87dd0fb20dac38d825d141932565128837147232360138025079a0ccc4778c8d11e1324e46e841910ba2452648c029004a3222647c95112a63236431885913da244440b87a70831321e0e98027004a20e45bc8a39190e0ccc645c3b510093156231823b14512de641c8a0313fa00a401284010806024c34488290f2a1e442818a29145a1b6436b86dd0b7a180c50c8a150ace118c38f89590e06217c4cd497180ba078c512822d0226280c4fe8027004a315451c83fb0802100c508809312e228d41de8c6c92e31a2441a88290ece1e543c88a29145a1f2c38e86dd13a22664380458788aa01c202ecba101d6050c089822d03c628945bc8a39035e017402c8a010052009c01289fb18aa28c46458a35079a0ccc47788f111e623dc431885910b6217c4f6891113ca256440b881908321ffc2c386710cd20b2c2b1807f0c4a21e44ec8970991703ac5bc8a39004e00946438333065e0ed41db8307075a2842643c8390052009447b885f12b2321c506836b0fba16f450c8c898a5e158a643c8f710be2564478885911b223bc43189ed107200a401380250046097438d88190fb2161c2de8c858ac6286262acba10226050c01480250f9627244e5886310b227b44a988190b0e19a42b18a211432151462a4c83906e280c4fe8027004620b441586890d16024c3cb82e914520d3c601836b142228345fd8721190323d412e8c7990ba237262dc63f187b20d44014b79987a28c441b8a0313fa20b4415867f0d121a2c510809316f214dc3cb82e9145a28a41a88c030dba0c1c5088bfb0f7e23bc4f789ba987b316c50189fd105a20ac344868b01261e5c1748a2906a21c741838c3c98b7009c01288350f9628d44e5885911e2316c5088313075a0ed41994c5b804e2f6a5d0cba103a6316c62e4c6f8d1a12dc3004c5b943a06bc0a180eb00b200044fd8c6f1472316c07a83fb112a284442487f31156055a637c7e10fd628d4510854b0c5e19ec2fd4c5b98f21a14510882d0fca20d451a4ba19742316c6374c7f8c32159a62dca1d03a603ac50181e3144a31fc62d8a3898ff06bc02c800113f60fac0aa80f51156277444a4c6f974231bc5184c7d8ca6205263dcc750f9531be0898c6e98f3280c4fe854b0d1e17ec30085af03a220c421e84db0a0a2de425e4c778f9a31d63ff8c73939631c64f189e098df009c012840b18db1f2c635c9cb10b223c41994bf7984223ba5d0ca1d174228c41168113035e03ac02c800113f603d444a884911562fdc0aa4c698b661f7a62fc36b18bd2fde5fb8a0d18cf009c012802306120cbc478885911b20bf412b4c658b661f725e2cbc513d92fde1b58bf71452317e11d8735069a303c2398b5497d3) (ReplayFast.packedGroup 6 0xccc2908cbd0cbe102c35c425d99d6009c0128c0b143232446778959146a217c41988f70fbe28e4197830704b9302e6758027004a1f7c6478833147209741838313065e284447783eb10c627b4666425d8e3603ac013802306960d341f282210e6e283450a8c0b04b9323e51a83cd19ba180c3048a210a8a15e42298c0f0f85234e4f188d8822728c40008a0901d6009c0128a1d0b7633ac6768a1911a6289441c8c8f0225234e6768a1906f22164498802900461f7c38d88d286f300a4013802506f133be1e6861919b933b601480230a862f042d587df08b2142c38d8a15092224c442c88f1004e00941978bfb060e28445ff834a99bb009c0128cdc99d700041b68a0899d3197c6668ce791d2162a672c9cf12c1338e5ca858a99bf27bc4ae4bab9756205266cc5c11432285464886190a42255466accb90d6132f62e085c3143228946488bab199932a601380230e42312617e8260849f074c09f4001800228c41b280011462009c012824f0f6e312263fc87f1352241a62ec2210e0930a628986d6849f0004518824f1472009c01280230f96272c4e9885910be23c4452811f03c6289419983b5079a30a451a4c418dba1c74615c4630dfd093e0008a31049e009c01280230f9627244e589d310c6216442f89ed11e2254c4528c91023e28641978333060e102c40c86691881093e0008a3106ca287412780eb000230ac5184c4d8c6a2022615c7cb0f6a00a401280231396274c42c885f12a622942b1811f1432078c6158a24849f03ac0008a31143a0d7c013802500461f2c4e589d310b2217c47888a506660cbc08f840b0f7a078c1278a2489db13ac276497993b225e25f1c02900461ca442848838052009463f485792fe017603f88571105000600080ef00ba31345f1835319a92f8e62687b7004e0094011832f17c623c447b885910be227c4ac811f192228642de8c5c989b1edc013802500460d5c19788f110b2227c08f81e3189901761ab805c99330f0c1c74c958a421ae2620ca21187315143e14be5932627bc497405d81d6000402e80ef17ca2f8c01380251872078c51285bd143232444ac885f11ee0ccc1da83cd100a28d261cc029004a008c08f889d113e218c42c896912a6330461c83b5146a201c3018567143216f431a8a25144214dc32a85dc97c72f8c0f18a2503a600a4013802500461f743ec836b0e36285450682fd04c2236446f885910be23c44a98937066612541e68513146a1b6c301863f0ace2862605c0290046235c46f886310be27b449b88190b1212425f1c023004a047c451885d126a237401480270fba1f641b5871b142a28345f1849104ba0984178846318152f965f28a25107220dc51a8a391882009c0128023079a0ccc64688f107ca0fac208885914222364189834b06a20dac1108c94988320e451a8c39879a33025f2c1e30046009408f88a310ba2374450885b130a227443189ed004e33041e683b7146a284441983131472197c40c86b9102a0f941f684090a321dc41a58c0b193100060758a1d00020d5c61c8be5144a16dc6208a390fd62884653c54b194d2f963da8029004a008c5f285b31432158c4a98859113e32a25f2cc390f6a00940118be51953078c08f4be58052009444f88a310b221744a98be5190930e63db8c39189b30645124c39804e009401181e3187100061ab800094030d4c3ee49fb997a159a1c2c95313c6260a000ca1d000216dc2d98a25143200a401380250046078c08f889f10b20de64788953065e000e3de85628003000c50e805d01d600a40128023070a28641bc83e5000228e46208a2503c6047c44f885912a6159c3028c4d14410006075805d143a000c1bc81b507ca280400089fb07da0fac50880f506260d2c1b58351112e2834110884d19be21f4431807f13da33646548c5f145132a6189835113fa00841208b5b0b561c343ec4c41940627f434285ad0fb220b44148b7f0e1207046204379870a286450a8ca9144a1f6438d811300520094011895112a6218c42c8969113e24c408f8491092a074c22c85130b5a16ac36d86530cf614b43018378995300a4012802303c6047c44f88a110b2216c4a989130ace106c3018619076a201c51a4c8f946a25641e6885f11ee0cca1c2c027004a008c2a18bc10b56194c5f2885d114623d408f81e3144a30ec51c838508160cca5f2c7d90e36150c2d584590052008c49a8be4870b11641c24c61886e11e21c2c7d90e3600a4011838480072874075800318c216dc2d987d5144a28641f28029004a008c0f1811f113e21644a985670c3228d44198a3918cf0fac6438a1098c328740758029004a008c6308a39106e20cc5128a3503c6047c44f88a110b2216c4a9898518ce2f0463f8a1898cf194c34786b50c122882630c003036a0f9450e80eb13fa2804010800113f60fac1f68a1101ea0c4c1a5889706a20dac4268221141a21f466f807f10c633644f68c5f145209045ad87c298bf1e1440a4003943a03ac01480250046000c2db85b3144a286450a81e3023e227c45088a310b2216c42e8953130a24d42b386051442152c29086b9091a194c22c85ae800700940118003147220dc4198a25146a078c08f88a110b6244c601c3cd0835234e50a88518a421252001ca1d00ba03ac0018a19142a21445128839146a044c4a8886313da))) (q (q (ReplayFast.packedGroup 6 0x36a45528aa10fc236e43e58db59396361642c89e11a292e3e0348065171e194433f864e971f02040428dbd0d3a179c5448a8d1b6a36143298dc11b8e0c5455086530c0629045038317003e2d3429789c91396218c42c895d12a62e3c2c54dc795122a546e2831510661f6c546852f0e362a340338a070e622a6454284630a42162c4ae8863125e122c2228ba89b8b0db42e34dc380ce281c103821e9b8336143e14dbf92be278c4de4cf199e2254a6deca89151a180c050809f0d7a2e7c6d48aa11b721f2c4e5885912a6359c6ddc0cf0272036c53c4db98142027c1a983651b6f04fc53c4db595122a346d48aa1173e194c3018a950142027c6d88a79027e04e41a980cf0f9631546b34db186ca078c3e586b5197332e44e64da9810a020403480651b521afc35188330ca136a63ee8a8d1512194c3018da90d7e36c46d3485f90be25646b34db38a5e1cc45428a9908c6338e6718d669b6314bc06d8d6712a2218c4ae87d90b1636be6c88731153136b617e825e9b532a3432986031b522a526d5c95d10c6260435a4da9951236946d3c36d14f1369606d8d6712a621644c18da383c61ad26cfc8631aa327245a64b9f81d62a24546852f0ca6180c050809f173e2a842c78d9f12ba033c06d886314f227246a88140973f2a24301865301d62a342978da314f2036c5cf4da38142027c0328a0701ee0db407481409b430d9c6c64d9f8a5e2e7a6c2c085010201a403285e50c9e1a9432588351b0a20126c9ccdf1391363639787cc9b0b17946cb806900ca192c35e864f0102021435288351b0a1f045448a8d0ca6180c6c48d8d14f2363c1a58d9312ba218c4a88d229b3b157c6cdc4450de1364e41583b51b25366638586ec9b2714bc06d8d671866364a6cbc08100ca3656065816e9b27020c0338353065a0c242c58a8107660a743c58a991b23118c5424d8f8102290406381069b1b028404f8a4100ce281c6c581390282031c00f83690876087c3784c0b981625926c5c065140e03040744d8980ce01941fd83da9b0f218c4ae858e9b0b007400c85e500d2019432586850aa9360e042808300ce20ac402874f07320a6c1068d819a221d326bfc67f0dad35f6297855e9af714846bcc6550d6135de051809f1aeb0dac6844d738ed620526b8c55302d935be1cf816c9adb0dac1a64d6b866635a61da88089acf14bc2b04d658146027c1a98d0896bf1efc5af87cc9ac7090438c4d6184821c522b9c06900ca15ca6afc1e3192915ce2b9864a9abb12f43004d5b93f2246620d886190c224626acc77b0dfd355e32f88149aab1c6c3e34d538ef61c026a8c3530f95353e29c88449a9b180c4044d4b8c0611142c04d498a6614d45b54d479066200a6a2c3fb1501350e31a88029a83120c08d4d3f83ba035c08c484793ba211a69ec1e3084134ee0f08b7796ee01fa69cc2b3055e1082468cbe50915213603f887d109a23441154d378e9213242504d35932634ce4318d3193921f1a697c0d70659322606d8c889a5b0edc20d4d2b86b20c241db832a9a5308ec1a84d2790da018a63dc3cd06b231ea692cc730f95348e2978d2181b6158268fc35f0f952dbe1f283aa908b21145b74d1d88c6162a68dc7c701b6345e68b89d29a3327a468bcc370ac134561e687fe9a27036c1964c6f8a9631ba688c7c30882341c2f588029a1f09ec14085dd0bb2052c0a9849f09362daa686c3eb10350f7e4ec893a87bb0f7c03583dc9a1715142fd4d09847609d2683cbcf0975341627084569a072bcc2db8aee9a0302840528a8d152a16dc36c4cff86b6011c08f4cfd963616cc5864cfb8a9618042fc85af018618ec0b64b8b8c762e2a469c8d311e131662da8c5899f3180c4034cf790b2272c5a64cf587ca0d2a679c2190dd933c642c89830d6933be4e587c699db08cc1a64ceb93e6337664e87c699b326d449a4cd793a21f1a5f3c9ed0e522f9a667cc19192132de120834c990b1b1c09f4c6788a61baa62acc2d139530664ac8c0b8f92217c4e94851857e01c2089c001141228c4642835302261f6c42887dc822728c46428355141a1cdc0758a31022632141a98355141a306451287b5000228246338a1d0fbe32dc6058a15147225443f6865f10c628444ae83130b1631541a64c8f86da1f72642ca3102261edc0138025190a0cbc478885911b21cc439b8a2919522832642c1130f6e1ed45188001141200a40138025191e0cbc47b885f12b21f7c2e08c84996f044c3da8029004a00045048a310b8228642b1895310b224c42dd8a1d0b86289450a8023106628d466c85210b121232647cceb1461044e5188113191e00045048cb710a2280265ec2210699214638d8029004617042e185bb143228545128a1d10a2324265bc3530fb5323e0898a31191e0d5466b4c8f86a600045048c67143a1f7c2e085c31816286450a8a2512a621644c18c8f146a20cc51c8521197a197c20786b8991f0f3465b4c8d9842277a633c001141209762dd87de822728c408980011412097450e836d0052008c3ed871b0fba170c6058a15144a21464a9885912622142605c5c1199d09760008a090b7633ac3ee4113946203ac0898ceb04ba289441c8837146a28e464683e518cd0de642c88f117b509760008a09004e009412e85c114322854648837919de256442c8a3510be260c41988f71472) (ReplayFast.packedGroup 6 0x29e2618c95918620cb268bc3650a621ca468b4db387d6205a6a2c9cb0f9932e63b884631277339c40a417d82fa2a842b485bd150a170c53c8a89152214dc301893b15521fac33480db1ace36cc4a889ef12ba27b42c5845908c62a6460fcddf0e2124ee2b486cb02fa2a842de8859105a170c53c8a89127635125e9c019003a155249dc60301b6359c4ac898b11ee0d5c1db857386120cb20beca910ad21b2c42c806500d205f43348aa90ae6193c455c82d07f6019c03283db100921f639986ea90f721f403f4573952215a4301863f154a1f942b9486f88c616422b9ca850e5236d43e344c7983e1f1a1becc730f8d05f62b48a910a6e28f404a8a030c060df455487eb06b21f2c4e589cd1392278c4e789ef12a627844b589bd13e625742ec85dd102a20642c5858f05ae13dc0da842d015e01fc43d89dd115621bc49e84c7151218fc55287ff02fa2f4a263cd670abe05ec263815509460e0c3a287be86fb2a4429b856900ca01a41be85730c9e16fc436c36514f115ce1a980a1013e180c31f8a8906ca29e454287290f8e272c4e489e313de254c4ae8d670b1e033c075813686fb15a454885370d96216430187cb139627444e489e3136a27bc4a989b312ba162c1be863f1512157c2228a850e52118c23f8a9910521d9c3d886eb0e660bf453e437d952214dc4e489ef12ba163c2c589cb13c626f44b589e1147a02545018603154a1f943ff85d90bba13241da817d056e13bc2168143015e018c4368bbf13b22a04421893b06fa004425186e50f7d15a654880a1013e01940348603152a192c32685731c6615a409b85b50b820d4c5468a851542195444cc72919723042359c07f10fe26a444c80f28ad32a542b488590c0629e471d8aa10b662a1454685370caa1acc55487eb0caa14dc0418067140e290429086b1130626244f1898b12d627dc2ec88151ae6125c3b38a9d1bba1f0c3aa8935970e3762359c5b3151a2a14419882d0a42372c35987db1c822a64231858b12c626d449a8493008e1cdc53e4e41906634b639887da8d670d4c542852107ca078c359898913160fec48b8d2d1501372e542871b0e5a372c3ed4e3b94f22a543018e3b139a273c4c28a851c7f148471ec1e30d7538ee3e28a850b961ca46f587ce9c73330c35a4e338c0638cc2da85b3150a29e45508deb1c6f1ca43e789cd0a4232ee0f18cba9c6b078c35a8cb999721f3a6b2c3671aca29f2719ca8d0a6e195454680eb0b1e2574715c9ef130238aa718c3430f8538be3918a989c5b262c4c4485b87f6216a6c1c01b02d635725dbc4bb0e99216e6c18313075a2edc42d4e1993962d5a70bc7c1097218041d48b6c9bf3114c6d7c6eb0e12110a6c1c801171f019c03283e290c70ecc14c8dfa90b3385c70c806700ca0f8c42c8a81177e0c4c2f4885b9b2e1f0a42cce19154a0f346fc8aa1171e360c54686530c06388418489df13c22794431885910b62574488898311e638ac54a85bd0c561afc3ec87dd15220d4c1b6836b0a6e0cb453c8a7d05fa36bc210810b0b1938ae3588521150938a61aa832c9c4f14b43e14cd58f6a163a4b0c52119aa2582712c7310dd937e66fc8cf799ee27826fcce19154a180c6fc8d149c47151c3e14df99c2e180c70c8aa50ca61f94548867f1bf22a52710c7e71a29387e68a8bbf0fce2a0270ec3fb1055386e66f89809c33360c5c78085010218d431f869c9c2f360c5c7808501021a8c31586a49c2b0f347064e1393da38464f789ac9c1f1e843a64e0d991a1ffa705c3bd1501382639487c89c0f1dc438e8e0599d620526fdc757153937966c289829b072e3c6c18aa91bf62a943f085430ca6180c1e687ff13be218c4f68de51031380e35a87ff1c0331c44c14dff8142027c07f8dfd86da04fa6fdcb8f010a020431a863f0d41360e03280690d0a1a3c3268a95171e194c3018d83154237e66e78a849bef007c6fac3150f8537ce3b48df18dba1bfa6c1c8330b661f746e588330b661f643428a950ca637c454c8a850a421c6c17e8d8310bb26cc42e89870d6137c64198def8b660e1a5d5c983130a216442d88f112660cbc24a80cf1755360e41987b10ece1da46c18a9c9bdb1d9c4154deb8142027c1a9836514f203fc2da813e9bd303fc62c4de788161ad25d5c4450afd2e3e0348065171e2eac342868f0c9537961f58dd49b3f367c4f64de3902a20743f683e517332e645404dd79a1229f25d5c06900ca2eac32585e7171e152c54a8aa90ca6180c6eb8a849bc30eb45404ddf8ece20526eec08300ce00743aa87c306260a6a6ebcc111302218c4f68dd7153a35ce3f48d729baf375c40a8ddb8ece1d326ecc3150535375e3f68dd59502374e18987c29ba31cc43d04dcf8e52304465c87c69b9b036c1974c118a421ac25d5caa9171e2a2432986030d7a1afc33d8a9118222a843ee838717562a626e5c36b14f9372606d8da697571fac298877106da29e406d8bab0ac1371e4f98997939e265a608cc111551370606d8c45988a158268bc0db1a2e1f325cfc0a1013e0d4c1af8b9e9b731fac4b489bb13da17643df8815092e1d143b38db898232e3c33d8a910fd62a2429886530c060d64608886312d227b42ec8815092e36f63b3876b1b731d3454e4da981fe29e25cfca7901fe04fa5c7c603010a02045c78aa90d461a9435e862f173e)) (q (ReplayFast.packedGroup 6 0x2aa432f8c109723080c5c8495992b22a743ab8aa492b30ddc0be863515121cc4297862f152a2a74041808512b220cc554879f0cbe1dac3f48de10e21256639887db100a0d4c1bb817d0c6a2a242978603076a1bac37684450422157c4ac898b11ee37241994377940e020442c817d151a34041bb8aa10a961f0c7338c0d062633ec21c831500ce2ea2733c17d151a152c42c8e669cd30cf43ee4e679cba1f0a450c9cf1141397672e8e67181932ee65d89f49ccf10f43004e5985fa107a680ca8d06ee2a840be88590c063964353862b0b6e34045448dff106e29e45548aa50fc20f3406d8e6586ae34544f289cf12aa23cc1968e5f8f7a158272cca8d06ee2a840be854b10b2019450380690ca216cc5e085a71bfe040c073857f086e398272ac9cf12650dde1bb8a8c9b6b180c6da4dd583061ad249ac7c30e9a1d3c25c89349977266437f48a59c6216ba1bbc17d06ee18ac54a88a5150a148439485b514f2180c3e38cbb1399309e3f4881691e302040328e5a86ef05f42a5885906ee39842a5843d1cbe18021bbc85902fa152c5448dd51cb22a645a589cb13c6267c478871d0106020404285af01fe29e472a8a9d0f3a1b743b487c3060e0c4c1a18a8119f620c43f8849715520d7c06d8749184e0ddc1964e558a9602045038a411ca9398e3d4841e9cb305f42a588591cb203fc2d784731cc31f0c606ca071482303272fc7c31cbb020403283131cb70c5c0b64e5982fa375431788a50f8a173272ac7c30a9616bc0818313062a33ec25c801e9bab2a24452806500d22a9432885b9150a375453c4df78f1620a26eac7290c061f1c4e589e313c2346c5cfc7b51a2922960be8603114a37dc54c854b154a2e7c5ab89cb13c627847108dd49ca71d9c3a74df790b205f42a585a90206169c5038a4108e637da452c85902fa152c3178a950c6a2a246ee87c713a6262c45285a901fe29e407581e306ca036c08c4e4b8fd638126f5c46319ef162c37f8c739332258a5c7cc231029216e72689148707371c40a417d82fa216405280a100ca01a43018383154a193432786d9171e33dc554883710b62a845408ddd1bd6388463987c899ef05f41c1806500d2193c5488aa50fca2e3c42c860319ee2a845528d1513ca273c4e68b9f0f9533de2a18cf7178138de1f2834899ef1f9467b8dd49b731cc43894cf787d638844ef89ef13da205c3b3877115321cc4389833f0fbd2e3e42c80a502fa028403280690706193436c8aa50c062e3c554883710b62a845408cf71c412e3e1c18b8f1b71378640a845919cd377e65c8a989bbb1ca45424db9951a2a443348383154a1f943018e151b712e661f283eb173136e65488aa50fca020c040806700ca02140348819102a0f941f5876715020c4c1d583ad02de006400d8bb705390e0e1c18a849b5311147224b5b8f86237610386f087072e1c550817d1522216405280a100ca01a430183831bba2a543258ddf0a8637ac2d48e371b510e0e5c38aa10e52392c40088dd02fa2a4442c860315521fac7298a950c7e2a2429887c71c8e272c4e689c9088a278c4e789ef12d627cc1c18669151a2d6c40b83e51b712d6e5038a41010a01a43b58771153a2a643a786f10e9a081425d8b5b08e6169a6dcc08100ca0fac5408313075a05bc6cb80c30b510e0e3f58db90bba2064183814307ca0e0c6f04e538d4e20fa725cb87154223740be8a9110b2029405086030db22a545428829155219646e74e33892e1d325c3c8dd02fa2a4442c80a501422e1c54e87ef1c661c6c3988737150a2a6453e87691c962a542908e5510522a14290873714fa1c6c7294e5785fa1ec272ac8331ca72aa432c881505fa39464fa8e4f8f6239364da89b29c9720e436c4e3391ba2e1c54e817d152221640338065140e01a43ef87d9106620e45548a950c961964375856d1c661c4c37687c304c6082c10f4e339482021454c8c610b4e35cc7198a8c9c931c7c6154e3b888a345c5424e3393e611144e78a851266345e38f8d1188c614842454b8780ce281c04280690e9a12ec00e8439175123760be88590106019c0328a071482021403488dd154238cc68887a10e621bac37687d91a2e20e432584530ada12ec3e18753170e0a6a688c06700ca02144198805105a0f6c1cc83971a221d4a719c083010a1e7c3ce8bbb90660e1a46ec7671522180c5dd8a991c662aa471d8a890a6223742228a851c8f1ca4722c7c71c8731542af48dd8dd61bc438d873304222a1453e836305fa1f1c4e589d113c626d44a989b311ba157c3d8848904c138ee3f586030c7e2a5432c88151c5738ac4f64e3382fa01a403280a1014a21646ee864b17762a6454886031c661bac3848a850ad2377a719c17d00d2019405080a510b237743258bbb15322a445038a410c06114c2b68a850f86377c2d385a90e1203143768207003d377e05080a51bba2a5454686551b9d2eee0be8859014a02840418065010a01a437a87a11776192c6eec8350db12eee04286f50e3a05f454888591482180c31f8a95150a2eec630856d0b4e2a346ecc5370caa372e2318c111c36162a5ddca850de208443e38dcf139619544f18a8d11e2150c6f587c30afe0c1c5dd4d17810a01a400e820509761d4a2b4c5430b4d05f654888590ad21a9c365817d151a340455086030b622a2454285b91a2e) (q (ReplayFast.packedGroup 6 0x251c27d4435923a10d2443c91f08690b6647682d88403230c10041bb917206ea442c8b50375220645b81ba831b22c40c6487f9166063205cc887017121de44280b880ff220403f487390fe01fa031c87700c521c6438806290ab21cc031401190aa0042429c8530021213e42780109097212c0084d0f8fe2343a787c7cb1659360e2a98d829e1b009c7864d3f86ae34fa686c7ed1a1931063b48c409d13010c7444e99862a3a625c6c0431719079604c81e481bf009406f4217804e085a07ac03701e903ce01b80f2845700e4115422f807208ba234c03b08d111b601d846c88d700ec235444d80521132227c029089d148e04e85228097008c025404980460122026c023009937fe3f088169aef16ec6ff4c6180863182682c0311a0914ae39a8d768a5302942944477808611da23dc04308f511f6021847c88f3010c23c4051807a0142293c0a50a55039e0528526805b00b407340e9805a03a2181c0a306050c16051830483d702840f541ef814207ba027c03d009d2dfe0218b7e820f00fc08344578062115a180c0a3060107b605081ec848b0104122421f805e087a75bc02d1d6d340626c8d009e1b1b7c37088438022085c42189d911893c2e1898e9a9e13078c1ab841a9e0f06843288f0580de0f8a781c4b70bf13c0625b87529dff11d438c4bf59c26205a4dec9e3137a2fd277ec4b70e993bee25b878d0e993be625b85109def330c35c49a1936a268277acc9d0f953bce1108bee9de3304c49a4eef93923bb66108d7291e7273c4794eeb8a6e339a774c66916013b9e10e86ec933f278c4cf4ee58e9a3b8e26c86ea9dc307241d64edf85220eaa76ec1890ffd21e643c807e939b118c4e64edb89c21bc276cc685105937c62318df09daf0ad41954ed589261254212844e9da7187c768c3d50ffd3b3e33288189d9b035c1ea832c9d9706241964ec98a0a1d3243ac06312fa21d2763c6691d8b14dc2c54ec38c122c02760c6eb088a122a75fc6b9136726cc4da89869d7b1d5c5854c7f98fe01fa423c847002124964e389249d770a5c1d54eb984221bca491c9dd12453ade05e819101d1082e105820907553ad630186b49d671d9c4184eb192ba1f1a757c77b1029392e32c8e4a9d5b0a641d54eab876a08441954ea98d1e20c2753c54b0f853a960e986b8939b273437f4e118eae2c1a4c9ce1113253a8e39b87de9d4312d42214cd58a6e2c024e6c7b90b2125764e489ef12ba27344e789f319aa205274fc07f10f2219274ec2e10e9d24a64ec89289d3708ec1a44e9984820d4274bc1cb039e2f0274ac72308c61f1c6c985929bab27944c2861f1baa1ffa749c67310313a463db87bb1976205a747cacd16622b84746c2fd07d61062745c11b0232078c566804715e5365618987c307560ec41fc8d949d130fe45bf4e8785ca0a7247dc7b711f53a16324864700e13a0e321864500e13a0632e86b909d2162a73fc06d00de0f6a73ec1cf080939ee1de8ae49cf30c1c3e14e77937a1efa65fc041197d39d61fd89589ce700b4018857e9c77100c4164e2b8a9617ea6f1ccb5065937262a185b30af936fe20186991059360653680929aaf072c2d74d338bf617f422084bc90f3276443c4d01887212f25c8c7bf1b7e162a4f6c84110512786699895c93130c24195495387f60d42499c48b185e157a455c93310b2254c41988aa92a7180c42c837712a624cc0be862f152a2784041808515521e8432f8989100238ac4a98a990ee205f4499862f152a0ddc32f8de30bde1d324c4c37712a62a64499817d0c0618bc54a8aa90cbe1dc44c4881513da1fb454049ed86ee254c499817d0c0621643178a9513c2021404187a1062636024f0ca990106021454e879d0ed224dc55487e90cbe20544c4c9ed13de26046804937906620a249ac7e11aad24ce0be898912a62a6449987670ed22a742a2808300ce281c520893492670ddc4a9898902fa18ac54a8545153224cc4c989ef125e38ec6e4493392a62a641bb8a8508c6180c552898902fa18ac54a8e731722151437f87b3126e278c4f089331b9124de4af893697232a6438f8a84926f028404f86ff0f722a142908b910b2229e40758dfc92671ffc71d8a85126e24cc290871f1316273c4db89850f62105435d4e73931205f42b885451b9139763e886ea9b931bc437587371b861f0a5c8c93112be260c249859102221aea4c4caa506ee216405280a100ca01a43018a890ca2262436c85c314f22e44554882d07f62a04710885f81b6217c4f44b918a5e39ca4c4c837150a254c54c8aa90ee21f841bb852f0c06118c38f898913de277c68a498992ba264c4f685910e0a205c075822107ca0fac540895986260d424aac2990ea5254e4ac873112aa2a540be83770106019c5038a410c062624552863515121bac376852f088a157c4a989e313062e443c58d019a022a125c8c713172224d24c4c9590e62255454a817d06ee2164041806700ca281c52080690c061fdc32885450f862a144c48aa90f16397438849898fc2197c6088989131627dc40a8767126925561bb885912b205f46e48aa90c5e2a943f0862b151214bc39886031ce61b2c3ef8d1513ca273c4aa8d211b4d39ce3f080a501421b642e18a791ce33484737c955139e39b64f28d149cd7332c2af4e67939e25526f0c4b90e99372641b8df69a03) (ReplayFast.packedGroup 6 0x2aa451d8f870dda200c40282bf1d093e2e4c48f8984221bb27c3c73116722bf4231858b19be260478d8c109f0b1b746f54f55979a3c9c1b98f55159a0fac1db835510323e0e4fc88611d1d3e0617e835508313dfe3988af49eab2f347938f5515923d247bec9f910c23dee1f58f7986aa3dde1db8f7585fa10627aac3090aae3c9c7aa8acb07d60d541db8ccd1ee727cc4f889f911e623f44308f71865a0e3c784841b02f202ac0d38f6f82ae037c44688ac9eab0c2429b8f55141a291c1f583b7199a27cc4f889f919ca22e447e88610b16163c1c6838f1e1210c40ff815102a63d1a7b6c6dd0ef6251c4f888149eab14dc184855707d60d541db8ccd13e627c44fc88f319ca22e447e886113120cb42c5858f071e3c240138213015200ec218814b1ea93dae28684768e8b1cc438846f7979a3c9c18486f716862cc451c8a7315ae2c6c593835d0a6e1f2c4e589d11392274c6568945128e393466f8e2d0b16163c21883b71a560cb410882130152214c37687451166118c57e4f69842a349a3a2c4310a6e2a9c5398a390e362bf422f8c110a42182c30386b903521d143d8875b1ec70bcc5bb47458dca1d143b78f628def2f3479386f71ebb2c5c7b08ac88def2f3479386f715a6367c7a446f7979a1bdc7938f6513e632747b48f5d1eb22c8a7b4cf5916593d764f98c9d1eb227e44308f5d11fa32b41848557146229ac1f58355076e3c24196838f071a262420c814b02a607d410a82f101be222447188450dc60a127b3c54708a6110a7b2cf271e913d8e2f1887b02a6212a37bc3091e4e3d8c5698acb0a6e2e444a38459139627c43e388150e361bdc3b38711159d3d8e1848f271eba251c29b8b231ec30d743e589c91ebf30847a44f5d93e23d227adc2f30f613d661ae87ca9eaf2eb45a6410b82161ad27aac0df1ea7213c4474f51876a202a7a7c5c1191d3d36075834a9e97054c5b54f4987d620627a3c8471e8b22540794f43911a21c27a0c52109253cfe04e80990d713cf627288789e772a4400b8013002a243279cc35d061214bc30287cb139627244e98c2d128e337c79bce2d0b163cd679286b09e671134798c011124d3cbe44980f29e4b10c427485610abe035423f84cb1e493cb618489469e2b3c540aa4f2b909622b2794c36d0fb53c9e3f687f3164d3c96226892112522114370846a9e47162c2c784ef08fe1ac44c08c2110320fc43594f21912e21ea78fc31504893c764a389f09e37180c4014f1996062c0432a8afe9e2f2c543c58b129e2b2e845b14f13927a128a788c5370b1d39de3f687eb15bd2f365e68d53163a19a45884d538cb2197c5874bcd96622c6c32a8b26976f2cb43048b2294eb1a5c34c801694e3147c28c8b7694db2cc43048b2694d30b94174820e94cb08fc38c4a6185321d3a52ec5070e9929663f387e315c92956021803f0b5529462808528949b1f943f18b2094931b746a94a45965618245904a41839205b251fcac116622b5c57e8a378a42011c249469b8d36143c350808d039a1e8438485aa9467143c3d0869f811a1a8a34dc69f011e1a6a517c08b010e1a8a515c7e70fc22baa50fc1cd020d286e5e68b2a942f027c0284a13803a083425d8754941700c422989ee940f15fc0cf8578940b040c1a549ff8fca1f9c56f49fd921a18244d149ef807e01041a749e38086010438c49dd932208241a449db8de226fe10289be93b31cac3e449d78e9e1bb410689be939f179c3a649c7862a0c5c4be49c58a8a114c4e1c4b9088527060f18361084126fe15c821e93772d7422a8bb6803f287c00f49b5943627024d4ca37137d268e51389ba932328cc4da498f947626a24c5ca2f134525f650b899092e7282c4c7496f9456262a4b5ca0f12f925a65098972921b288c4b74093940e25aa01eca0512d100ae015803c806727fc019402180422432028c02b00a1013e015804e8097025c0254049812e0122026c0970099012e01a804a809300d4024404d806a013200bc0170125005600a80928027004c049401f94b2007a4e0ca55003d26fe538801e9377298400f49b594da007a4d4ca75003d268e534801e9323294400f498f948a007a4c5ca65003d25f6524801e92e7293400f496f94ba007a4b5ca41003d25a651f801e8113022400f4087810e007a021c043003d0106020801e807b00f400f40338066007a486c9fd003d022e045801e807f00fc00f4063921a018a008c90d0021242e486890a9137243444d486b921a21aa03fc97d00fd214e4be8852928325f44a0489192fa2242439c9a910e521564d48854909f26a442746e7938e1b9a2a0c9c70a81212e4e3884a9193271c4644897938e225a446c9c7111921a64e388688feb27743fa496593ba268a4a7c9dd12e524f64ee893c91cb277447248c793ba231a445c9dd111523b64ec88ec920b276448248e393b2238a466c9d91199224e4ec88929173273c45c494793c639da21ac9e3086925164f1896a91fb278c47e48b793de22da27dc9ef09f5246e4f789688377246c0dd40b9923602e2481c91b1205229e48d88a6910f262c4434877931621da48fc98b12dd24764c58964840326d410047f593b61fd2476c9d70fe91efe4e287be9187270c3df48b9937e1efa45bc9bb0f7d22d64e087be8dcf263c37348b393221b9a2a0c94f0a8113ee4a284fa9163))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd27eec35d1f470c247d14fdb9602296c51085330a6a212c1098d2a9ec33d8424349239e4e248c5858b25168219647a486050a6227cc4fc8e6710c2348455f85bb0fba0d4c7b2c3eb1eed248e1848f271efa3d9432c86650cc62c045108a5b151e2c8c7cf8b6310f621e449188971f922ad41ad80db1fb63f747efcd2112b623e47df4fdd81b60d6c18486ab0c36185c69383bf042a0ccc47788f7116e30dc651856319fe10ac2264fdb8cca1964299853514b628844238213061216141ad80db065e23dc6518af1008e03d408d4f9f87e2205c3b387831f3d3f66453899c9a93084c10a8d489faf2d8c05788469f3f3e7c5904fd58b5616a4239846f0d4202341224c3581b630d46904e578a42395a7e9c60318213f46299853510893f3e30b8fac9f9b27cc4798c8b99162622243cad5158e2b2c29886050cb23f345698487102a1d9c7cf8d7315a1121e4f989f71cce3274716855f0f8e1ac42438ac49f9b2b2c32c83eb076e20644fc88611e123f2e5558fc98b76323a7e3c53f10953ece7d987c89b1b323c5554b878b661f62513ca9714c62dda511c1e3023909464e0836d158108060898f27170e36343298a2316622cbc5138a95159a2c7479b866d0cde2cac1848b2d06ba2a4c5128a5f15e61cbc3e489cb13a227246568fc31c9a33641008c21165a2bcc3978a93144a297c2ab85850ed6205c1f8887900ba2484496846d1f8a2adc0238251092214742274fc58a8616d4548c0ff0b51288e6c68b871f8a1964332866315962c945918a2315223cdc590835d151e296c510855715e21f2c4e589d1195a393466c85210ed609427e2cd8d170e044c7938a3b16862aa45a28b271e6e195c32d8b3f06122b5c1ae8aa714e628e457e872f0f96272c4e88cad1c9a33641008fc315ae2bf43978aa714e628e42ab85850a4209443b7887900ba2484496846d09161d642274fc38dc63f0629e894684a31cbc184835d0f620be4179875910f224846938ed507820944195420193320c2436e89470a7e14f47c587010efe21ec4258281042608027c5c227044a2d926c6cb8702263e2c5a18d8d16893efe1db832c9f7b322c1964fbb83c21ad279cc8791241363651d8aa91e6e2b5c1ae8b2715fa36344e58cad16622b5c59f8f391f6d3ee62da85789f6f1bb47d2c2111a553ce6184835d154e28e42a185570e361f2457e89cb13a2274c6e78521195a336471686030c16181c37b85b51582011c7d28f38971f2e3c3e44f8b970e3e2a7dac6071f5b146c3584f8b9e4e3eb41f5881913e623cc64e8b4d076e2b4c1aa8f8a9f67094c20c4fb193a23b0666c8ec09f5f11143754fad9e4e1c6c1f583b7103227cc4fc8c9d10c21f1c7d5cf8115a51bde37b857c9f5303fc1a54fa79dde1f1a7d2c9270eb6018a7d1c3bf1ebb08541954f5184c2097c0f9822e9e731ac43038ed4925324a44904b8782263c9c2d987d90fba1cc45c38b25165e2b545a28b370cb21dc440a836d13f22afc43083b71ce70bf44e04b878b661f64398871b0a8639cc7938b870ca615a422c8f3916622aa456b8b3915fa3cdc2908b3f0dba1da437f8bd7135a395a79ccf510cb22a545948f370ee23ce45954f5195222c7c3b88f3716423ce636e86ff133227d46d94f379eba2eae7428802970f0c242d987dd06a61f64398871b0a8639cc5c38b3115522b5c59c8afd0a42200c3018e850d623d744c28987167e265c72686dd0ed21c043d88249049a2eaa5c3c3090b661f643ee85431ce63c9c7a489f313e227dc4fc88f3128a38b44308f370c062e1c74282a51eba3d443588f391ea714845784f5186a60dcc1db8e8e9e730d4c18488f317f2265c38d85571e7e1ac435a8f391ea214fc29e8fa1149200e41db81e303c20cb44c480df03e63d4a7d0c52115ed3d7640282bf05761bc43a7875308a614246834f51917217642ee8f6d0dbe1314273814b09460f7c6934f398a423dfa79bc5b30fba0d4c6e486f7819e3d4419641139e4e2f3437b811316162c945978a6f146a2c645a2860506123d24791c52f13e627dc7338ce51e6e22e2089cbcd1e4e3c8c0898b43166228e45398ad716362c3479c8b2682273c8c5e68f271eba3c9c5e68f2302263e625d2cba513913cd671686b082271c6c79a8113165a1f1c4e48c21102a1d9c7cf8d7316553cd638d8b230f8e272461088150ece3e7c6b98b2082270c2438d8f490a6e27cc4fb8e6719ca327445c8e2d0b16163c3e3803b02262c243028f349f3f1d344018805179e3e5a791cbcd1e462cc458d8b0d0a5e3e1c7cc4f9d91fe25b4687838c9e472f347938f2315fe2c3c58886051f321cc45898aef1f371dc46628c109e472f347938f231f313ae62228eb89f33200c40286eb09c23e5e0d0864a9b8b37143ed4f9584061bb2791c7311e462c045788b1f0a5e32e27aac8e910293c8e39885371e462ca465c8af29e4714dc18487c51e463e542c5858f02263d527cac91d13ee3d227c7c0db0c0a15827aac5370076118c57686050ee220544f989f71cce22e47168f349e4714dc3988b051efe2a5c5318605182226144c18e6719ca25142b0855f0bba176406d80d502a23c8a37bcbcd1e4e1bdc7aa8b25165e2c645a285371f1e1f642e083eb076e2afc7c9cccd1e123e4643089f89f1f1cc459b8f8d99722bea7aacbcd1eaa2cc458d8b270a6e) (ReplayFast.packedGroup 6 0x366c24542498492094c80d835915a5406e1aa8252a033152c80b82410b5e1a348005017848211d48005015812e026c1305013828617ea7afc2d116ed36763e589cb185a3672459c7cb1392308440c86630cca205c4e58cad200e23f46168213004e0c247af88fd185a085410980270612185c7f08d4910ea2d8c4a387830f0e0b44459842b071a0c9c2b1455b8b9e156a7afc4491ebe14cc2af8fcd8856251a7afc84f109622bc43d815705a20e526cec87910f62d8c6938fe106461124425455b8f96272c656900711fa0c244028803076a180c1c7838d1fda112629a80d518890c8e29984490abd095664e88fe84a70fac1db82490646404c2e7824906463d7c33286630cbe0fac12988170422194c401860306120fac1db900d0ab623e44ea87cb04aa2af22adc30907d60edc80685cf200e0cb406a8255157a29dc52187cb139623f41c78fed071909561db83eb04aa23e465689d512221f2c7d54255876e0fac1849007065a09544898f7484ab399c72a8c9d0f9629ac54f8b170a9603fc2d7845915f236740138d490ab6146c246825509153d7e2e782531e910efe27686b084a727cc4798fa3200e0c245fc89f910c227c447e8c9d07d60edc7f48419071e0e344c4832d05e2094c0fa80d50f8e055c53588ad115e212c5ee8fbb05090c8e18485cf14f6291c56983eb076e0efc3e588171032272c3328663195a23f4803832d071e0e3406a8fec84930c8c1aa82489aef29e46bb8a8c84930c8c1248fcd1ebe204c40283b52027404c4c44f5f86463f3440283b513123d7c4774fcda0223d243328805076a204c7e69013995a24447ba4fcd900a0ed410a82130612173c803832d01aa0bf43b587790832244447e838f071a2f7e0ab8bdf050909261248fcd1b6509266d983232026198c33283eb13e623cc80389f111fa085410983090b9e20141da832d071e0e3406a8157115e2e845ee89f910c227cc4cb82110836106404c82f10492094c5b1828514923894531501386462054808c9f9201f21847b24fbb8a661b8c45c43238646197c5648fbb06a61f742dd900b86ae2aaa7ddca7d141e0c8c329865f1592200c5c5863b0c720c241b98fbb0ece204c1db900b1556403606d8f0919660cb2805c54b0b7616a42d380fd01f205b43008505087a12f452a8fd7851e1d3a7ddca7d141e0c8c4018b8b054a19942e783eb1f76205a191ca47141a29ec184832307d60edc40c89f313e227e467288fd10c20e3c1c68f0905a22aac1df835320161f742dd8ac90a5e22e42c5858f03fe13dc2188fd6877f27e443089f111fa27cc47983b707d6173c4c48fe9077e3eea801c3eb1f762062191c81513e633944f888fd06460fcc801900b86a60c241db8357071e2aac0d787dd0b762b24804c52f0b1d400e19183f3102a27e44308fe9876e076c20d4323941e29f419182a51716200a1dfc3bf06120aa41f5838c9f7727cc479900713e223f418483eb076e0e3c1c68989065a02ac7f44323902a27dc71683231917186c7dd43258a5e22e2191c8150b9e0c8c4fb8e2d13e223f44f988f3141a29ec18483eb076e0e3c19880ab02ae22bc42a8fcf15890c8e6458353102a27c447e89f319ca399c5068a7b06120c9419183eb06ae0e3c55587dd0b762b242978d670b1e3f840578f44991720544f988f3200e400c645500786120f04802c0dd0659400e4f888fd13e623cc18485cf07d60edc196838f071a03547f4c1f51fc7055c4568f739192085a746c1131d1a1fb47f18b449d1b044c7468f731fd22d12800c017002601027ffc32d02f60e3a7fec04704bd3fee26487489fd32d0456a85cf1fd13fe65d088e5050a0e4c7fbc0ab02ad3fd64728b629fe726fc3a74fef808e12527f4c35d154629bc1f58f71102e206427c86651fd21f243978afa9ee73f8c6a18b09158e0d745298a871ee6199433187cb1fd3272c4ea8cad11fa218418483eb076e3fa2746c1130b9e3a345858ad5168a0d547f7865f16322e1c7b88731166e1dc46d94ff186da2afa7f7cad506aa3dc47a44feb8ee22cda7b8c9f910c227c447e89f311e60c241f583b71ee13a367468fe39a862c32746c3090b9e350c5638a8714a63dcc33286630cbe2bfc7f183eb076e3fac74688171226244447988fd065a0e3c1c680ab02f63fb61688c569fd70edc18489f313e227e447988fd10c23fa6196838f08323c2420d80ab02f20bc406f888d10f53f8e1a9835b0fba16ec5584e8d900a0ed47464f738612173c1f583b706aa3dcc40c4f6f81563dba755c5071a01121e7f2838e84030afc10f41138402121c5978acd02262cb41ae8c471e362c745818acd06ba14c47554fbd8dc22d92755c3090f96272c616855f088a201475586f0822708042438b03163a14c45668b2f02263f8c7e48ab701b63ef447b8c371e3615827f3c7310dd53ef61848fbc9fcb240c4fc4fe386a60d6c3ee85bb156d3f7e3988fdb8ee22ca27b0c4450ac5121e1008113090e2b5c5a28b0d164e14c43028f6116860d743e589cb185a32b42af8c8b1f3f11145a84f61961a18142988ad706123f24560835b01b63f7a491c4370b5d121e184820102263c9c243892306ba3d8432c86650cc62c045108a5b151e2c943e589cb139230b46568c211f3e2d8c43d8fdb128e3f747f0855f0ac210ac06a884b03f234aa7f0c61b0c2e)) (q (ReplayFast.packedGroup 6 0x28747e28a08a0af415482d87cb14d53d0e82b83551e853ffe76989e513be23cc6028ffe9e87294c5438a190b9e0c247a18ecd20ba4162766ced316c23b3282ec6630cca0c241e1905b13ca277c4798c0518420cb41c7838d102e03447f6505b8cc6199418483c31c4218746038b7516c61de440b89f313e223cc47e9029071d301e1848c069e872a1c50c83090786416c32f8ccd13e627c44798ce518e23e8c1968e211da6413430e8f4301bd416e2e790410ca641667b88818a0af2a1c50c85cf16120d743e5905586120f0c4e589c918e232b447e8c211c423b4c1c788190c3a19948144fad8c3a3eb2829c1f50552085a059c5930b1602cc07950518ca6197c7e28ac8a09f033c198504d815214ec2c7504b8ef62cd2824c5150d71411e329865f1f8a2c5a822c7410509410e01280230002046a820cab114762bfa81fcb090a8a15f281ec30907862a7c5438545012e02743e589cb13a232b466c832d019e16042228a830e5e125281dc8f71946046a81cc9891f4640de1098b6aa06b14ec057858e941716d407f834b062a0c5c5058578a067114c2bc502986123e8c1968855015622bc0ab455b8226156c5988ad71d1b0d5430c8e2113ca32744798e67154e29cc51c830907860dcc51587cb1312401c7d1832d1686084c06a80db15823f2458d852f1afa22e421588451a4e112c57e455b82260dcc51583eb0ab62b34746902906aa0c241e19033103227cc4f888f319ca31c447e832d1c420e3c06d8559035e2adc2c78fc9162140ce18483c3036619cc1c78b1111fe23cc19680db20633f2455b5029959a173c81883551526289418483c30ef240a440b5031959a2a4c5128a5f0b9e0d54816502f861227944ef88f3117230141c7838d03fe1d1c142805f042a055c06a8330a05b0c241e18f0f190640a64f989f111e631c447e90071f4638841c78621205222a46934f0f86120f0c4398879115e3c3c71086210c46349c603cfa3055a301c4774f0f861227944ef88f3180a40a41c74e8d959a0c241e18b2d06ba3c3c4e589c911fa30841c688170e7e09e43b3874f1655156e18483c30c3238844ef8c0518420e3c1c6881710320b442ad86191c42277c61088190cc6199440b83c3061230141c682d1071e27a471689e511e6399c2e78883175e3a3453d8a4710e62d8c457815701ba0cc42b081f5203d3a361aa8e8c9f0703741984e8d9cce2ebc40c86650ca6205c1688ccd11e60c244c490071f460cb410980db1d1a28ec7c1455b8cc6199430c8e2113ca23cc73385cf06120f0c2ad8a7b148e21e45b188c517422ebc0ab805f01ba40ae19881f5042d156e2e7855aa0530c24803832d01aa055a2adc6191c4227944798e6706120f0c441855b06ba29ac54f8b6317422ebc0ab80dd06621584109901e975f14d45d7455b8c3238844f28e67110627a471689df18423274479830907861f2c4c490071f460cb45358a9f042603542ad5027933222d24b8c67112e1409627b858aa0471d8c6934fb38ce2339c62f4f8394ae2a2c2ad4e8d94ee290c2ad4919850a0e4a2adc2f7077f198c1df42f790f20bdc5b1432381b2047a17bcd270646211a124c65f2011044e0898249165e0bdc6a18b0285ef2cc43f68acd1526289452f85cf06e60fac1db83550ab60bdc4c4821112323e0c40b49199fbe1bb217bc355076e0fac3f6830911de23dc6568c05184230dc488838f071a205c40c841b083206cc16884f902f20bdc43c8b6300ba22ec6938ba112fe07940ab867501b614ec6b384d10ac5156e5668b3106aa0edc1f58b2d1d1a34ac2ad89f313f232744308fb28ab72cc43f68acd07d6206440b8355165a2a4c52f84f9076e1f2c2ad89d5035a2462746c8f913aa3c3a459c76b1655092618481131d1a092456a8b4511662afc1ad83eb1f0d407e2998535108d404622286eea01b082414d48b395aa0d543f68ad50b9e22cc5a083eb1f922c648088ccc9477152c2dd8a9091671fb45518a6f0f96272c65683eb116634aa124ce8d022628ec1244da991ee30dc78d8d2094771fb43f88b3f06e628ec5548557100a39fc4018b8b05760afc5b6825388ae1bc2125c6031b5109261248ad706aa0c24125825315823e1e1db900c84a7092c56b825316863f2458d852f076e0db43ed871b15fa407c3988b3905fa14842318419122639547cf848a9a9314bc58d424b95ae094c5a18aa714e628e41848d49163614bc1258ac101b60edc1f383e903c60cb447788f7195a337c61b8e2d1222359c74089c10c36185c43c82f71a4d092e56b82531686352458d852f154e29cc51c8309076e0f9c1f4836d0fb61c6c57e901f042608547c387310cba2ce4290887b16c6118c7f0824b0dbe212c06a90219862359a125c94712622654249824b0e05407e1db8309131223d44778e4d18f222dc38d873116720bf429082590df21ec26a4c309076e3f2456080db065a32b44888e7284a72a9c5398a390612173c1ae87cb139627546168cad11fa21848038fa3076e34ac196821301aa35241298fe902ae0e3a6a4c8ad115e212c42a86170645094e1ae87cb139632b41848aa714e628e41db832d01aa34ac1098fa3200e274c71689d119b20f9c1f48d9d04a62bf43978fcf0a2a352469386b1128e21142ae8431091540763e1901b862a0c5c4c74253842213ac27a8afd0e5e) (q (ReplayFast.packedGroup 6 0x2d0c51f8f4f1b462b0251fc653179a150c7e485b3170e169c38d8459147d311e7468b30910f00241b981131456221c6234fd598e23882443c355110d3b0e2a180ff069e0d2c18a83171faa27ba62bc6191d85221e004811306e628ac4438c47959a2b2c1f5855a910f0024184811307860dcc5158887163a0fac62388ef11f2301461089eb071e20642e98e20988f0fac6238c5716060c241e18373145626247d1832d0422084c067903113be308440b88191fbe2e1c5e65031963a2a4c5128a5f06120f0c1b98a2b1c421354301861510e237245e68b11103214dc4f989f1117223f41c786ed02a61cc442586df1651315e58e830907860dcc515860f1c4227944ef88f318420cb440c80db20622f32623cb1d06e628ac5968c4713ca32743e4872f15e5311e1e183091c421f2c4e589c911fa30841c785d31031221e0048373022628ac1f5855b14422a3c82a87cb1646156c5478a5b14423ffc4438c47156a417440c89f118e20012623c55b188e277c6108ccd1f922c3a623c55b00092e8e38d86ec910f0c241e183eb0ab6288452d8a8f1602186471089df180a30841c688171032320c16886651e1d156e30486591c421456646881883b31dc458240098ab6002456b8b0d03b210be1ae835b17462d0a0ecc55b00122c342a28ad7154e28e459885cf0612044c1e18373145610bc7ff85151686221c47788f711f2301465189eb071e0e3471082ad0c3a215445780af1e9e2b0457e8047023a046c0ec8ff6815f06bc0578156910f2c3428a8b430786221c4f588611e122c345d1cf4f1581221e1e18309065a033c1b98a2b1ffe2a9c5398a391c42180c30e8dc90afa160458d85c1088a2b0457e80d1008e40e429c845b20ae3e8c43a88eb1312084c184838f071a40a403c81b3208a2e4228acc470a2a3494710451587860c241968fa306e628ac7ff8aa71472187477a887111fe22341c787cb15fa40a405589d3035e069c06f8ca3008e0472217c55b00122c342a28ad71662173c184811307860dcc5158c57168614544f289df13d230147168f4f1582221c766842e910f1874443442f861223cc1968ac101a22b5c4c482131f4639545538a73147240f443a9039072623ac16782850dc622e429c842f16362e1c38d8a3e910f2bf428d8e3c8a2b2c3456b854518ae2d0c2e783c306e628ac7108ed30c3a221c47a88ef11ee336466f8ca30ec62c345538a7314722dd443889251e9e2b045d18cfd15fa011c82f83e720b62d8c22f85150b1610a4227505f836a06ac08e45158a2a117c246505b837219745b14ba38c0615f42bc80cf088a2bf40238cff0d5e2e8c24a48878c062a9c5398a39061226247d1832d042621d406788eb1b9215f42c08b1b0b8211145608afd01a2011c81c853908b6221c81e839320af23fc72a8ce5091a1aa42c5503d836240a2443c2cf050a41143a188871185315e69283731456388476986030c3a311c1e18b0d06123bd447f8aa714e628e41b98a2b13123e8c196821310e221d4067888d11d6160422287cb15fa272c4e8872f19b2315c06f9039008e1244218842f128d315e05580ad0726251c16790448013156c2e78373022628ac0048acd07d60d545498a2514be0c241e18c0713ca277c4798c0518420cb41c788171032320c0bd80ab0ef206cc62b4c0786120f0c71084d5180e18940bf8189071e40ae19688f311fd1896312885512e9402e10a8fa30562234c1304de3988e0cb2004c55b0b9e0c2408983c306e628ac1f58009158e29ec50685451bc60d4c81e881913e627c44798c7111fa3884769838f071a18741568871111a23248158ad3201617043ee502b86be40aa828c01512d540ae156904701be40aa823c00b0156085c198503d86a6197c564903d18ca2b4a81ec35f20a22aaa6f1ca0d14f60c241e18fff1bc620644f989f111e631c447e89891c420e3415481f50c3a3fb67b988709bc73ffc5238a7b06120f0c33286631bc627944ef88f3180a3084196838f071a205c0558fec9bc7197c56486630cca194c7ff8a47141a29ec18483c31c42180c30e86a91bc61f2c56985b31b922e1c2bc8569019e1c6c2228459065a2b147afc8f51e8733642454de38612272c4e48cad11fa30844c4838d102e0ad47af400986e628ac1aa8008998300544c84541a08e2af2004cf430b9e0c241e18fff207a00144f289df11e630146108bf913123e8c196838f071a333440b8819042602ac168866502ae22b4457888d17ba037c142877b0e8e22e42a0800920ba2a2c6f78a96800b3ffc18483c31c4218746038005103227cc4f889f711e623f47168bf913120e3c1c682131e7e21d482b40059c421aac32f86530c060c241e18cc1000a025c5458fc51b922f0453b80cf01d6378c08e40059c421aac32f86650ca60f0c603861d1ffe0c2482d8855000a00dc01a8a57115e3f140ab8a43071e047445088fe9fff0c241e18ffea0af40a4475905ea07b173c18483c3207a27944ef88a111e630146108bf913123e8c196838f071a333440b8819042602ac168866502ae22b4457888d112e2f7406f80f5050a1d1c45c85410012417404c8097023940f62e7830907863884301861d180e40f482b881913e627c447988fd17f226241c7838d1a4e084c81488e320bf01e43ab8284a0af38841e186530cbe1aac82b8cc19982) (ReplayFast.packedGroup 6 0x155c56b82fd06aa0edc5538a7314720c241968989019e084483d86030c6a3c9c593843303c2411c843c42110c22632219c3551f460bf41db90870866260448786b10d6a106428c851f03b60f9c5bb44338612246c2ec88b70bba10cc0a984c92071421e1aa83b71312084c184832d05fa14fc29e9039109e147c44786b101be263443089c0a0f737248228b1b0a5a1bb4378871b0e62111457e8b390a42118c2c590799d2e122a822c2fd0b0215f42e08afd1582270439689131caa411282ec6b1035a1aea82ccd4d1a35413e22d90c4a08f07840c486b4a08b11148548afca0830b2412f503d8a8a18d42be4a0fa0f20792002c005141d40be45788eb16da1d4c258825304220cc406a855902ae22e403c902b83fe41127ffc3090c06174c6e4838f019e40aa747c8f30659221e43a88eb07860c244434bdf89aa1892507cacd1526297c3f6830906e60fac1db83551d1e244c488890f11e623f46108fa313120e3c1c6881905a3320c40b821303660b442adcb630ed6418a002c7ed0612283c3fb83c3000a29ec5238bdf158e186471089e513be399c6028c2107d6156c1c7838d10323334641881703660b443298ac916c62e84565854b02862b1c2fd860109b619440bb8baf02ad3dc685c871097bf0014507909107d61fb42ad8acb0a8a2f7c40c8ccd102e194c56487710b6615a45e08acf08e61f0c062907a97bf2b2c2a28a0d14f60f0c18489f313e223cc63888fd1c423b4c1c7838d078a180c30e8757028609e4438885510ea2b4446488af11d61d3c68585ff0a122f7c766d04702ad2f7e0d280790d460a146e481f5209d001650783c321221fb4184800507d6156c5ef8ecd0c3238844ef8c0518420e3c40c8ccd1906205c0d98653205d3b365ef87ed0ab60d547b88819199a194c7ff4bdf87860c24766835b0fda156c5ef9058a05f410481e901f8612277c602838d05a20e3c4f288f3218201fc4398b6311d622bc8178535203e055c1098f829d9b186482a8b6196c238825efc35b17be1fb41848ecd0ab62864529905ca0ab0d6c689504194b6290c51d8a56a07b2a3c53b8a3b15153ffe8208b009edf2d841964bdf950e186406d9054910f2f6c81e8bde800b283c1e190910fda0c242ab90870cb219941f5888706aa3ffc00289e513be23cc602832d1ede0e3a443c6590fda0d6c4438004a18f150c2a28bcc910f0d6c4f58861110d421e2ab87ed07d6156c843881899771e142308cbb18bd431629c858aa1871d8485550c1804a009c19850bf88c6164a85ecce50b2942ee30490af9c42380435850898c123882801c2790ece1de414288eb10ea1d3c54d4a71813a29c27c3c5931d2f337c4974bdf8726084c142442f8e6210ba507d09117be0fac5078ac71d2e194c32c865f15962b247618a3b15553b0e1ab8f869d2f0edc1f58a47141a29ec3f68309103227c447e8945071a09e474b8acb0a6218142ec8d0f092e1d4c5684e978fda0fac40c89f910c242345558309076e27c447e838d071e27cc5238a0d0b9e3a5c5648ec30b760d4c51d80ff0d22285c09e813f032e07b2761c309076e1fb41f5881913e223f41c689f910c227cc47989891fd20aa48014e9799ca0c24297858b206a402445c8431035e07fc7a34a0fa1222f7c56a8373141e194c32c865f15962b242a286350b662f042fd857d038a030c83680e502d9283e5ef909115aa0fac50787ed103227cc4fb89f919ca38b4430908d1556170485d8acb06da285c5628521215e2b242a18fc51d8603fc2d58e97211142ee4fc8861211a2aac2e083090fda0edc1f589f111fa0e3c0a185450c6a17fc2be8579087203846fa896aa173116485bc52f0b1542c602390b097bf1fb41848bdf07d60edc1aa82fd0832244c488890f11e623f4610832d13123e8c1c78819102e320c0bd8213036619643bc876b14b62a3c7fc8b6297bf3df45ef50b581fe16ec09f4dfd81fe16ec6fe50b386da1f7a5efc5cf0fda0c247a4866507d60edc1aa82fd102e10643bc876b1226244447988fd1f460cb44c4838f071a02ac0bd821317bd42c67f78493088e11b2857c5370b1e1ae4127c0eb049d42b648d8980a1570d6c6978fa316e942a62908feea14f0c544d450a58e621f7a851cdc920da342a83ed07d0bf14286378909f937e1d4a84ec61b213703746b350998aa6425e18b87c2a12b26943b2509388b237a2848c83f0011420e3059082a11f27e4430908d87d6422e1db8f08a113142c35050878fda0d547b850858a4230440c286b89e931fb47a4508382961772840c0f30b2941fe0238490a0fb07242ff507b862a25aa83cc873118141de35c84cd0d6941d61218718a0e703ac08d50718862162a837c23d069141b60c880bd005941ae47e89109e8300ec01a8f41149d3b2e1848ecaa0d33f1455a4fdf8ece3f7a765c3c11d95419e7f08b62a0cb13545ba506391ca0a12830c3b7071d417e109832e9f7f0d7c68f80db139632b47df4d2f86120f046974f8786123e1a82bcfdf0719415604e8099012e1aec08f88a1130909361268704a06327444cc87049fbf09e43a74e8d8a962a421e2c3c5055a0e32623c7791eb528fe1f983f116c5275e1f58887877a078c20d442f93ae1f0a089cfd5139500260898009110e2b5c6238b0d085e2b5c6238b0d14da38844f48e2d13ca327472a8b310f96)))) (q (q (ReplayFast.packedGroup 6 0x121e16883c30fda00248678887146229ac54f855b07d63eac243835b157a16e42df8af9162e2c24339867104fa277c80f8c4a84fb14bc1e187ed061238843b186230c421d5c42a887116ea22bc5b190e113e627c467288b911fa0e341c7827d02ae02bc006859108c61b9a7d5c88707d62a7c5358a3107860c243349003162e27942dc85b111e62af482a8b08890f221c1f58a9f14d628c41e187ed0612121c4f289df11e630146108f0f071e43846418b09036642445b14487910e0fac54f8a6b14620f0c3f683090d4e388460386230c423c3c4779055090e2af433985b9162d156e1aa83eb110e2a7c5358a3107861fb41848fab0cda19bc80189e513be23cc6028c2117b63e8c1c690e1102e084c2ad50038cde19b41e187ed061238843b185d30c2618541c78b7512062d8c4fc90e09f57221c54f8a6b14620f0c1848b231f5627944ef88f31e1e0cb458480cf10ad3eae4438a9f14d628c43f686a7180e3c3c4878faa890f0f0c3f68309205a40a424390e09e1f0f0c3f68309180a30841c790e1190606cc78749198eae2cea443c3c30fda0c241ae872b13b2272c4e889c918e232b447e8e4d184238843b190c10656438476587610eae084c443838d2006205a443cecb06120f0c86087ed10264394693888711c6174c48c50c3871a1cfc40b5091953e28c42df90c31579418e29780d521213fe6710890313d5363639589d90652097a3a3c1530296037a280c389091d0b4600490cd05a22b5441c85010e8e16dc564866900622b2a500cc3711851d1e3298839148e29ec3f6830900620fac1db8a01159619b4337866915921d1c56385311b1a23bc6568c05184222dc488838d21c2205c0ff841916c61dac17d90629b1b2b241db83091b1a0cb27e5c2f5083114063f6830907d60edc40c89f311e614042e185bd15562b1c689c3571a25140641c8a010a01363606d8fca8a030edc1f587ed061220644fc886113e623cc41c832d0836033c0e98501158e036c6c64501907218fc2c186db0daa140426e80e68def14bc56342d1a19a1fb41848009219e1bdc5378aa307d60edc1aa82d08def0c2441c86f70b8616f42db80311ff22bfc55990f3876e0d547b28cb320a943c627e80e68def20e401883550dee3fd665689111ec91d1e41c863f21b62f043a381210da91d1e41c863f21b62f0436a80bb032e00b237bcff9107243c4337866d1f4620e432987ed06120e1c37b90f30a620fac1db8f771312244c488890f042622e447e8c21071a438440b87470ee20a145318a971fe943ce3f68b0507d63ddc3b88c4b121d1bde41c8387061218fc36885130dee2c4c1f582fd1eee1c843b88e4f12291bde41c86f6a1e31fb41f58f77070e243c6318b1e9ff31fb418486730ce219a452d8a8f07d60edc1aa8f771226244448788f311fa30844c4832d1f460e3c8708817042605ec5b1876b1ff1215e2a2862b0af919d642b8674a1df10f4876c50508ed1bde31f85430ded43ae4cb8ce5219143363f68309219a2b4c1ac83eb076e304c40b87670ed62b443a78ac504f21ca412ac38d04aa1f22874c6870d064002866c3550fda0c2486642d185a23dda873c0db19fd439604e809b0f61438e05080a506ee1b5a870c7ed07e2437e3bc8816a1bb112c24550d5a1aa028405288590db5436e31f90d98a8615f2018c62f100500be01780310de1435e298830901aa054c43b50d58142029436c50d3807600dc2c84f838bc617640a9814b0c1a2daa1e0c30907823e0a868cb711a4d433686790d114d62a7c1f590cca1a3276480789d4a19f0d543f683eb1eee3e4440c50cd9f560edc168c9131222243c47988fd18423e8c4c4838f05a20e32865c0db0ac53eae1db8faaa193118c85fc6ff0f72162a85ac7611a4d41be18a906ea15326146ea8fad1a4d4246079858ea0f71d3c4df8e24a08b0d840f1841e98bb116462e42258dc20894380500b8bf63d0e836858080a3180c6b4400980120944028443383c633fa128c7f7107901460028009168a424459884330ca62b5c17e8355076e2a9c5398a3900a223bc47b8cad19be30dc48889c10842094420c8ac103a607840d686ab07ce285c57e90b50e5a2f3458d865d20b621ec44b9045161a2ebc7a18d7d01e6112c2c88b750906402a822c65306e641142e086351a160384072813f038a05b2028cad706aa0edc4c4821304220c2419680cf1f462cc42199045161a401c82a80d5158201444898e5520f61bb43e98a1701fe16ec09e507b96622c6c37686f10e361cc42228afd1a222ce27a1c52f0a622c6c51d8b2680a32b5c17e8aa714e628e4210841900a206b435586ad07ce16ec57e8b1b0e5a197482d82f716ea211c4ab844b08b63d0a822c65315ae0bf459890c7208a18d45e685b30ad201442bf84591226111472a8afd0a421cb42454ea590d221c2219cad705fa0d541db8433161a3a9447a88ef195a393466f8911138210841288ac103a6285c57e85210e5a1ec43b390b5163614bc2c5845908c61d1459c4ea595ae0d541db898904220c2419680cf08662c3482a8ac105fa1bb43e887d300a2285c57e8917028214847168ea480a32b5c55489c10842094456081d300a20502219cad705fa0d541db843311de32b466f8911138210841288ac103a617043ef8a1715fa1cc409f8b3901d603fc85f8b1a8867) (ReplayFast.packedGroup 6 0x4706334858ea37f078c08c51bd8f6a1fe472251bb88ba12428dcc619173e1ef46904cf581d633d28dbc3ef16ed46d63f58669103146ce29b86550b1d46c630c8d7ca35f14bc2c851ad8bf246ae287874ca3531e443498830a34f0ccc1858247042d46960d581ad1031468e07f85b9194d4686430895aa33f0b9c122519d99fe328c46f519b98e224428ccc7e30ffd465e467822aa3270b4c8c9519583fa07cc1955193858e10628c8c0a916d5463e2238b6a8f5f1ebc210518d8fc626f28c5c60f0fca1ffa8c4c5310c1e15828c3c5210f613d761e48f5ca30b0ff41d5518387920cac157c2af083102e606a80b8a3031864710517f8c3244fa8bec7c7132145ee14b83b29d4b3a94024517989ea1bfa6c2cd85122145de14b83fd076514563f0860f0cd2145489f4031907200c28bac3cd083145ce14e83b0a06f085481b50058796401264bc7cb192e106a8b8c67108be162a8b7c76b184d45b639a87dea2d70f348604b9f879a036c30c832d11ee23cc61b89e5173e1582824c65d209145a617283b29863036c6188d22a2cf1574245516589da148a8b1c0ab02a945863e58d939b2616428afc63522bb15142c0515b8cb21fac40c85dd07ca050c1d651598a62036c87f5157933227445ab5155916e27227f4c3e91fd1454e3bb86711039060e20f81830831454641a88288acf12242b3514f899613346be514da296106c0c281811acd452e0c581871acd45266b48418a28f274c71689d11c9a1ec420886baa28b0e7414d493b8ce224ea8a1c67f10593ce679c844ca25f0fac8975141852e1d3a6d9c7ed1b6544fe3f08d14a27b078c20d8913193a347a89dc37f122d44e623180470e36036c29788f511de23dc66c8cdf186e328c2498d1d0ac233fc28986530c06074c89bc6d70fa21b4a81dd03b065d44d62318df29b9714bc6e5513399863042898c4770e3144be1898968a25b1004415512b916e277a894c5070bfd449e0e181eca1b316c486c51258b2231cc381512397ca124a890c46508ce2d92428c80510061bb40d088508817102c08c4bab87ae2eaa88fc3d900e144762988f8ea2370ecc1d59117857e445a88cc52f01b630c42b1511783260f8a88ac3ad05760eca141c2cd03f60a0a889c2fd0e561ec2888c3d103ba1082887c7bb065544360e181eaa2170fec1d5510996f61fcc57051078fce44165bd8ae0a2072a5400a80131345440601d8b7521f543fe1e1860f18670cb46198560a1fb1a5c3ca8830a1f713d487cc1b916c543de29c845b0b2143d6068830d0659161e2be857f0342161a5b9c6dd16e5433637484e2a187005400b803ea0f719b462f50538d063182817c539108d40b62d5850b18c1403e2868c60a00712445274ecd813a025c24a8a82980f14c42ee442f817600b2168c63f0c562c9213ec7ed0612002416883c3000e29ec5068a4707d610bc6038ecd201e2b4c80185c30b6e2064870881719062aac5648ac50ce619a43b580db00fe09f447589e513be23cc602833120530aa41c64ecd87861fb418489cb139232746388c211c421d8c40c86210c462dd48614c07948e283453d87ed0d4e2b1c2df85bd15562b4c68f902d1396301c40c442f8fda10bc7668ad32006205c3b3876b0ee22b4483d8acea007155c5068a7b07860c244f989f111e631c447e8e210ec60e341c7860f0c42188c3ab82791596215443a902f15a13b362178a4714f60f0c3f6830920523b344f289df11e63014610838d071e438464181b316c6231c1ac90529d9b194c5238a0d14f60f0c3f683091c421d8c80186210c462b2c42a887516ea22bc46590c311e632743e5835f15563a3456486730ce22d8c87089f111fa3b341c750c38fda23fc4f9838f21c2320c0d98b62a183036c68f9091975a0cb2814c42f141a29ec1e187ed061220644f989f111e6339463888fd1c421d8c1c6838f0c1e18843118acb10aa21d445788cb015e414c1af8aab201240a2217ca47141a29ec1e187ed06121a9c563909115a6430460389f121c2205c64187670ed61dc45688acf085e27944ef88f3180a0e341c781b310e601fc44788eb05522f6c19880ab02f60d5c06f42a983ea0aa4142442f948e283453d90031596151421750c1958e291c5068a7b07861fb4184881913e627c44798ce518e223f47108763071a0e3c301817f0ec2189442a887510e217540a9888f119622e40ff821710962f6c1988431019e1d1c6e4810f0b262b22848ca47141a29ec3f686a7205a206460389cb201d414e829832aa05b0f0c18489f313e223cc63888fd1c421d8c1c6838f0ec205fc42a88750c4a223c46585d5117207fc10b832b06620d7c3a3493b8eee117c49d5029959219ec746501f83f2085a807cac51fff1ca43e34ff581d63d962978f0f8b1e121e6c987ca800f0b440048487219e0fac1aa8006980f0f0c3f6830918e223f4710876320060e3c3b08bf582fe1892003cbf51ffe301c7fa8007121e3d92003ce210c461fb43b1862110ea23ac1e187570c1e0c246028c211e1e0e3487080070509301e7fa8bf5180d3fd61848ff517f12fd63f68bf5152e1cc47b2891311e63e245ed4bf58e421dc45fa90e4980f1a9c6038fffa01e27aa603c3c30fda388460386692006294c7ff8a569f57036c08d4c4b9b922f0405d8fc50059221e3f688ff13e6430a2adc6df1171)) (q (ReplayFast.packedGroup 6 0x27246168cdf0b1e48c691386031fa73ebc2af4d87950a48a4623921d1532489c6c3859308b23f4c4ae87670e2148be397922d99a229f27e9ca85243a2a64051809f1baf1f1c3e5872f06a6375a6c3ca85123a274c7ff4c47950a020c040808500d2361c6238a89245215e4913852d0a8a151c2c78f3b097633943f589f31b7a2052623d21d15321ccc53e871b150a28f404a80830102280c042852f0f8e272c4e889c9185a31c47268cdf0b1e47042c891e5049219cc9138f3b152a180c3178e45154a112c23f87e10ffe0adc8a58b75188e2d8a6c3c71b088a3f4c9168a891c8a1f1c30189c9244e361a916cfd30e362a149149227245727842c752298c0605f43158a950cbe373a7e9c08301020214297853715123cec7e9865f244e18ac54a4fd3a43a2a6438d87c713a638b465189c9184214bc54484530102020c04285371e7614b43998a8512ba35cc3b38a9d0e9e48a442b857d1fa62a52914ca7d019e48a453c8367008e046a914c80d01c209f40498299150136de1a983671b6d489e05280a10ca6197c3698a94a44314bc90e8a99014a028404f858b0b22194c32f80eb152a1b4c301855f185a272c3e5921f86a604fc6b28a78a43b487c90e922113924896542922388c61dc485f5221a43e1f1a90ed21f0f8e48744e4521f8e462a1290ecbd71842197c54a8081010602143348f3b0142194c05286d30c562a24297862f154a1f8430186710ce628f404a8a030f8e39144e58c2d18e236442b087ff030e134c15b8b7516c61e1c38282d31bfd486e1b48a7ca433342c79d521791aa08aa90ac4510e9a1434221521386d61f6a8cfc34d233e0d2a835d06b071926ae02e89aaa1bf0b2486f43c78ffe1d841e38d26a17f2f5c66f90bea423111c2ae8333065a0ad40fb830d16d5483e2a185b30af13f1e29e8fc6a41b200c741920b87ae201278ac5e30bb206c40bf8f14a41314c45af423984721c4a903c62b21b1349669287ff0d56325a902c817190646941658b62a25315148948d0aa407037464583851acd48060638a1ea3ff29e400a8017002625ca8fec51f0c2e479a8fdc7c106920d340e58106a3f3067401651ef9ef22b728c8c7f3128d44be20d84210592431617d8b7697571094862402f805e2eaa874c02f21d1430e01790c290a300bc4284587805e161a80bc02f202d40060179000a03300bc80c4849805e212279bc02f1e6d02260178088945f00bc5174087805e021a01fc02f007d27be01789ee811700bc0454041805e010252ac02f14a9010e017804293c700bc4f14e85805e3a12741c02f1d052e2e0178b8a975300bc5d44071805e01c26bfc0a5014235fa42cc7c10bfe2164300511f834206541d74bf78fd619a440a4bc7805e1f0401f8043178e180c31f89a317ee26448f687c713a638b4897801f0b5e194c88f512f97ee26448f68bc70c7e268c3e389d31c5a18d448686030caa447e608897c97ef3d5c5fb801e9eaf00bc3e091f897ef25f40178bc70c6a243431f89a30caa14dc3018041008614846088985130e33947268d1d12de1c5438c871b0e6a1d9c3d882fd12d52f1e01787c1007e010c4018bc7121a2fdc4198839131e47ec4d191eb225e1fac2d786591036007c4f989f70a6e3394716897d0b1600bc020803f008600ac231852112de1ae438a81d303c61f443e9813f12e52fde0178089101245145e387c10082010c04589911eae16048f687c713a2274c4cc8e2d23de007c8f98753131625f4620896f0e322fdc61e879e97ef00bc1838991101247b43e389cb195a0ed43e08f570b0202248a2808b178e47cc3a9898b06b20cac4e98e2d23de007c48685370fde272445b81f9065a25f466f8033007a00844d191b30caa162c5fb90851f6a116c152919097ef00bc3e0880913223d5c2c084550126447c5fb51f389b212ea5fbc02f178e24344b487f3134626444048bf723da1f1c4e589451eae274c71691ef003e195429b90831392337c2c591b3195a0ed4183803f005600cc01e802107b625f42e5835903323ed422d8137065a0da4054903912d547be86c91f31345451615d9144a3db00bc02080430e361c748f64f579eae47f25fbc02f0f820104021857d23fa32b41ac89cb16ae47bc3e44bc7805e200c4048087178e194c8ff8c3d10721b044c7899110ae47ac89791fd17ee20728ffc02f010e20245e388030f8200fc02191fb1066305c41088251322278c4b7871d0f8e272c65691fd0afa00bc183899112de1c743e389cb195a0ed41ac832b042227bc2e583690e721bb28fec3b5060e033c1ac832ca3f700bc3e08087011620fc35191f98b66295289ec36522792f1e3e085fb178e47de0c9816ca3eb0a8c16051f3805e1f0401f80430b5e316432989731abe25f28f8c2b9053547ae01791eaa3df1c6c8f6c71512dd43e627590f8a3d71d9c3b889e312dd47a633983ef1039479e32f86b0a3cb164427a858e92a700bc020803f060e0c244a98968a3c731542b14b6196c22f6a8f0c78f2281477e3c5882aa3bb071408351db838a05ba8ecc6691ae5475e23191d58a6e19542c551d388f216ba8e8c221239f03ac1a84c7f98fe0fd28e6c6031a2906ee0a883e9037546ee02391baa39704141a851c98ce2317a74ec24505d23a728e0c5372381471e3bd8c26a38b0f9441851c387ee20c265ec0eb1979) (q (ReplayFast.packedGroup 6 0x370621285909b6f29e40308aa51b6e2aa441b8aa106ca37026dbc061154a462453c486d94f2018455280a50142020c0408085151a0ddc4368aa10b6e36dc36988370cf62aa48c48f3aa48727cc7e9ce671fa5462630780db227e3826665918890db29e40308aa510da38243db916a9c133824542522d80c625fa704ca7910da018455287cb139632b46388c2d147a025450183cd00063454225862324213706298860f1b8123c606488f1101f0c640494061814a0284921880f107220d45508e090ca61b4c0308a8d0b7216c453c8a891a3e272c6168cad245a2022922c76b1b6548b61b283b5248901864078839154220d47048aa901060204042866900c23cea912c4b90bf13e163bc8b629ee31ccc5aa4f2185fa10826eec43b0f85259638f8f84901f490c40140618142490c0528e090ca61b4c5548061151216fc68585b10a8a29e40a185f91a3e272c4e488fd1842259440484b9076a37743b3880f10261d3c13c83a107222a026eecaa9010602040428db315020e6c0b583a1020e024c3a78a0f9d321e824b2c5450bf20214680900a80c338243298aa901060214030879f153a1dac0509243014a1b4c042806910120ed491689cb13a227246168cad133230846d98a810626360c1ac924514f216e45468a8518822a643e18551012611dc6b14061a4862024554806700ca0f6c9218809076a1cec05080a50ca61b4c3fb86a7147a02541ac87cb139627444ea8c2d195a26644308ddd248a29e42dc8a8d150a19cc3388f21141e0f941f68b6310f221ec4b288bb1812018421082fd14fa0da47858a9908c61bfc38286e1045501860f2805f00c21d92507ca3d012a106420d914d05ea283a790c6710ce628f404a88130ef2106c8a68a0e9c132aa4921808500d238241f283ed07d60fbc54083131b3e35cc54e8809076a0d643e589cb139230b46568cdf244a3dc45448f21102a1d9c6de874f05321f0c22084bb0aa6024a790c109147a02540418081010a1ed43db87eb065a3cec92085b9151a2a1483191711e41490605280a124821b4a7b8cd73153a02940508083010202142df8f710da603c440a8a8d0fd619ec79d52259bba35cc54e8a79248a2a247b888150f6e0cb406790d9151a363c9128a989ee31d9c3a782991ee1491606d80031f3e0cca921c62f02f948b61ac87c916ae276438d922d15313826554924313e632741ac8e08a487020c04080851ae6206440e8a9d0fda1fac3b38a811e761d343a7862f09720a6440480930742154c2fd86c1248319ec0788a8c9c1338245424d8f86261f0c7b88d8f1d3148fe14c8092a47b16843e147af8f5e1ae2001c35f2182036c001523b8f4e107291cc2b1083148de3d39148a46b0d44133834aa46718d40be4d359a6a3102089c1130f8d48c60b583b098ab31543e3522f81ee04da76eccad18e20f5419988fb1db948a67108a80a443020c04080850c32183c54a867f1e75487e2988e44a43b26644fa8934a1c714bc6f5505f82d617fa6ebc71f1bd536de2db90d4983f2a3434290e292bb1e2c6fd42f38146027c11d836904e903c690e8a99150a25740758c1f0e361ccc53e8db70f9e274c48e80f105e6413a078cc1f0e362574075921d15321ccc53e8db70f9e27244e88cd918f22a1451e80a1013e025450180f1019e02a409c8a7901de011c1798dbb1bae3024425822301ae036c43c8f5115120be491485831a4e111428e8fee9ee30c4c71187c31cb315240494dd7950a487454c8c1f0e362574075873314fa36dc3e789c901e20bcc6dd809f0142033c09c8a79008e03bc05489d118f228f404a887b04463962179c80d0106020404287c50cd2197c9138f3b152a4354317883a81e3307c38d895d01d6487454c873314fa36dc3e789c9139630b45428dd7183e1c6c4ae80eb243a2a643998a7d1b6e1f3c4e58cad147a028404f8083010201945018085184235cc0788f7110961b9c053853b016203b445b832d14f21fac3f083b502723cec5528c4d01d103c6542921d1532307c6dd8c210e362574075873314fa36dc3e789cb195a03c47b88e5884470bcc111825e9ee30c2c82f40f1947a0254078887b0ef20fb440e4e5992ba03ac90e8a99183e1ccc53e8db7147a280c42388951cb136de050809f1b6d3966542921d1532307c6dd8c210e6629f438d895d147a02543e789d113aa31e44308e5901de011c43d877905e62074169825e9cb303cc0da81a91cb1375e91386032452359c5444dbb99be30848b887771b0f1ed440a4c478742202260fd21d153225740758c470f9627246108cdf183e2a943f08d87244e20543b392270b0a02146dd86eb08a611dc3884dbb9ee22a226c3cc1f154a1f84542921d153225740758c470f96272461089cb18e230b451e80951406180c3ff82b71b0e206440a81b505ae1ddc914876116c62a248a58b749b0f487454c895d01d6311c3e589c902fa337c32f8589152a18ac5448faf2441307e90e8a9912ba03ac62387cb139230844e58cad185a161404286eb0dda11141088d871512114c23b8c1f019e15dc6b54c1f81060204042903d1e761fac3348c1e9b0f028404f852f1b76158a623c0a1013e487a4aeca85243a2a64051809f188e375c9178d87151214bc62389cb12ba30b4918522f9b0e2a246238a85243a2a643b39233245e1f1a919c52f1396) (ReplayFast.packedGroup 6 0x28c07885b9151a14bc13b8aa900c22a943f089c912e230841798a3d012a280c5cc876316ea21e492387791bfd16265428b471542162471787c69733028c5a38aa105e6018455281090d4e025450188bb1a4e07941ac83cf0f96275415888610841217e310844b0abd03c613b8aa9168e2a840308aa50fc2028c2ab80a50142027c033806501e22a341bb86d30ca6217c40c80ff02720f8c75b8b9890bf0184552827715521f845a38aa101e20ddc0408083010a490479d860f1c290bce13b8aa907de018455287e101462d1c55082f3103227cc6728c9d0b122a6442f8a8d0b7220ec86a4b478146170c2ab836d0142027c0328141027e02ec074495d8e6242ca42fc52f1a3a2a122c4c0a30f961f1c1b1871b1b210bce13b8aa90146020c04080850ce619bc54683771e7616e49204277814604240308aa504ee20dc5508d7f0a5e217c311860f0c42488454287290f8e27244ea8cdf10c22d1c54c82f3201216448f284590b1206e40d6895d05fa3dc453e4e0b8e661c524aec95d083a382c4184589901a018455286a71bbe19dc4ae897910620f9470f42f384ee018455280a31afe20dc550885f24422a1439487c713aa21844e48cdf0c42188c29781090d4e025450182f30ece409441883e50b12377c3b1885511820794705841c9c3f018455286a7012a280c45d8d2703ca0f3c20e4ddf947a02545018db785ea43122c4c3e503520fec54083bd24750bce5a38a9904ee018455280a31afe20dc550885f24422a1439487c713aa21844e48cdf13a23364726860f0c42188c297880d02121a9c04a8a030ec6349c438885512f221a446085890b16117c6db81b50352377c17e82f29bbf1ff420e4db780c22a943538a3d012a079443c82f512ba20c43fe83e50839162639481b70b1219dc28b84931acb444c0244b4784ee018455280a31afe20dc550885f150a1ca43e389c919be27444cc8cd9139630b4307852f101a1a9c51e8a0308c634742c881b71aca1bfc5a386e10dbe158c24580a909d600449284b4788c61ca43e389c919be14bc2c880eb139632b45a34d8b908a408a6b2ca3d012a40943ba9252968f020404180850c1e3cec91086210c46180c51e809514062d1c53e83630ffa4842643c34b1e3e0d3a5a3c0a1013e0da409b8b4707f6321a5a3c55700ce01a45a38d8b0bf5217e13b80a31afe14bc41b8aa100c22a9442f8db715321c746b24db79b6e0bce53e873305e536de29780a1013e1cac1b187c7188a27240678cdf027205044ae80eb067e164422c871890bf028c6bf8db704ee14bc41b8aa100c22a943608a850e521d5c3e38a9d139631c4710885f15022a643c58bb49aff2a342dc8d7e9b6f09dc41b8aa1014614bc722871b0e3a1cac54c8d9185e629f242fc277106e2a8438e80a310be35fc6b2cd650f8d35fe05280a1151a0ddc34286d29acb272466f89cb185a028404f8d911ace16440678c1f81d604e242fc277106e2a8438e80a300c22a9451e80a1013e025450185b90f8e2a3454289cb13a22724231844b088e30b44cc8cdf0b1616442b080eb036e02a4067813710be2fac3818f8b2435217e38e87c7139630b451e809514061ecc37087ff0ec621148a58d2684ef028c0308aa50142027c86a8c1f0b8614bc5508a8504ee1ca43ab8e470f8e2a7422289cb139230b44a28cdf0ac2033c42f8a9908c61644075813710db1bac378826d0e71217e0308aa501060204042878b1052194c33f8f3b0fca38cc2ec427780c22a9405280a10c06488436b40a394f235946ef82771552028c4368a7900c22a9405280a10106020404288ab0dae35fc9108f3b0fca217c68a4d6580c22a9405182771552272c6388d650ca602940508db69acb272c63882771552028c0308aa5014a02846b28db78dae180c41683fb245135964a28c7104ee2aa40308aa501060204042867f24423cec3f28c072316050c1da8e1e84ef21b405190d50b0a155c13b85c88a571f1c38d8d6484ef0184552886d0146029405088ab0dae29e429787e1150a194c65c8a990b0a203404280810d4a22ac2ab83570a5629f417e80470e6209da63ec20907652f662a887c28147493c55091890102020c0428061154a36dc3078f3b0c0629e41ab80a3153214ac41b8aa914fa0bf40308aa50aae1cc4542804704ef2a143968c7d0dda27cc10888db04c1028e0308aa514f2493c550883715520d5c0408083010a36dc3078f3b0dea1dc43d080a3155209f4540875706262a743e1874f0aa6154491f40a390da29e40308aa50146027c1b5873704ee09d41088221150a118c38f80db079a1c145ec8332a4a70174928c97f0ced493e4368061154a1f140408083010a36dc3078f3b0c0616142ab80a50142493433f85c90da5382e1fd8e0aa49b01843e2883aa497036c199524981de19cc2c7502589f240924b8ccdf184225c25d8c5531761491e51e809507da0fbc5b1518980c22a943fc8db794f201845528db70f6e1f845548837154245ae1b2916a9b6f29e48c48db7155220dc6efcd1f154136de6db8a849acb1f2c3e38d650e3a2a626dbd1890102020c0428db71e7621b42978061154a155c7ff8aa11156377c9218c7ca44f1cb4624c04706c2312263ec0690eae2a7437584570aa212e42fc8dbd18f9377e45587d10e62489c6ef518990da29e44e58c2d1a45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7453e8a9900c22a54290809f088a1ca41bb8a8d08c6122c66c89d116990dde1bb854317dd0dde51e8a9d06ee027c041806908ae007421d84390ea645143e14377947a2a740308a950a42027c0348377003a115c5408e609b1311845b14a81803a018454a80830102021403485430a8a15b45468f3b0976202432a8955154a42ec5404377813e01a41bb843b1cb2115a1bbc72900c22a5451e8a9d14fa2a64290809f088a2fbc5448b4b139627446388cd90916118c1bb8809154a18648de8d1497df37ec04f4a7d813e020c033808500d21e2c5ae874d0e9e115c25d85451b861f0a51ec757154a38cc5508a3d1b12202251ec757154a38cc55087290eb21d6c0308a950a42027c22283b51b222a6451e8a7d0e662d344e88cd904762fbc2454a3d80c22a5451e809514060bf41b187cf13a227547268861222610843b7876d1a77076c69d4d9180c22a54290809f088a019c0328c41151a36442298e271b4d364604f806908ae10ec6c84c418e523102719c8ab1a8d3106620846311a1389e92383da9b870834049831b0535369e2a187c29b130ddc9198a890a5e180c04f84451c8d35de1ac83cd1b1110ce041808515521e843a78e330e990936023836104c1028604285490a8e11dc04982030e29027e3758d77154210cc54686f10e361cdc53e87311532118c0308a95147a02540338a031b8626fc10f82031c4e027c5eb8cdf226a162c2c88a9d0cba1984075874f0ece1bfc38286df1f1603b46d3834c813f018454a87311532118c38d873714fa021404180811b86389c033821f003226fc29080a1013e01944978493008e29e4126899b123a162c2c8865501d63cec3e1854501d204dc3eb8138849b018454a84630a4224bc24989ad226a2a743a78767049a1ec26bbc4331aee1ccc3788a7d00c22a542908067010a087c7ac801d0406274423b8e4d0e321d9c8894ddf8cbe35ca6bbc6f106b210cc546871b15321f1439c87c7139632b41368265042235dc5548d971a562a026cbc31307f60d226c4c8fb0ffd35de0308a950cbe1f3c91189c891e3006401644338b0a0ddc38d88f115421cdc398920f15322a246c489b1086532060238c811b9910ce2c28a7d2372018454a85211aee10cc02388a318f2336424982fd0f621bf412f4d8991e22a8439b858506ee483c4508a890b0a10ce53e8061152a35dc06d843291e31c6c66e8061152a1f14290858506ee23c4554883f10062a943ab87610ec6495454e48f18b0a0ddc033806511e220243788d910f82152c9088d97040a0f6c6c483b29b23019c0328dd307b523c60308a950a4226c44c287c50b0a0ddc55288410eae1d8454e88f118221ae430c8d9103c62a247dc8a7891e316141bb871b01060204042865310521d9c3d888f100c22a5430486570cb61aec0f08ddea4ab16141bb8061152a020c04080851f0a194c32c88f19e76152c2fc88f10bf53e160308a9513e61f849288985147a02545018dd50d7220545ba91a51f094946331822ca49f217c2239038a49b198c62f521980c22a540418081010a194c32f865906ee4862923c31b101d49062e0923f86de1f7a914c0eb23653a7e74f8048982f152c60b522184660d226c8c061152a020c04080850c3218246c88a88a4370d9406c8b470f6a3112908c54f0a9a024a4d5c3b5177d1e264d58788a3730d6c6bb51899c1a205a8a5c7d506954356467822e9c67018454a80830102021432986591e7638cc2fd50c585620adc210502389aa133c35d4f1f856a349a719c4b902f937e61ab91b89b23151479d46a599d637fa295c3131d4d05f6040806502fa006414c816c82fb020c033809302d60a6a052c43d08f1028e1f2895880c33644550835901462aa43e589cb195a0182051cd911bf22a82030cd9115420d640308aa50d4a2a041de817d01462a2405280a10eae2a7429586d31c661bc410889889c6715ac6fdc4531cc114ae29580a31512020c0338085104219fc3a789bb17920a6a6c8c6a5150214ac41b8aa907d602840be80a501462a242de86d30ca6018455287e7103227e44308d911ef229f26c8c0a3151230362de886386d63a8a352cdd301462a2429586a5155201845528863104630346fd486380c22a940518a890a8a15242a380931b2e1f0443146a5814205f405280a3151237e455085bd0da6203404080851b221a94717c5451ba5387e60988149bf314ac406924c9b23028c5448d8f8a86374a6bfc5370cd23472606c08500d215142a4854709762e0404948f1897223c43e14b99853616263d0874e8a57018455280a5014205f436b85890cfe2aa43f080a3151243542d885bd154216fc53c86530a562724610881510321dc41f28a9907d6363c540458981462a2486a85b1151a16f45508a850b7e29e405280a102fa1b5c32980830102021479d85370a561ca44e889c918f2337c68e8a99173208ec53e83670b112e660518a8921aa16c405280a102fa1b5c04280810d4a16fc53c8a8d01063cec29b86530b7a2a8429589c919be162c22c8a851a3a2a642c780eb00d21c64413878b06a212fc3e08df918191626110823b14fa011c6d6417d81462a24315817c85e7206413bc1b50b1d03c62978e4481470184552827715521f8405180f10b722a34542852f0b12272c6388b47185a217c1794b4787a2188c3ff42f38b12) (ReplayFast.packedGroup 6 0x2dda953c3e50a8615142a48547003e1f041d583b3032605bc0e287571632483422a92a58de2080c1a84a0f8a862c6c2a28b0f0fd62d344e48c210a92151c00f87c10532283c1f28e53102d283e00f829907560ecc3a7819302de023c04681c5141d4a8e40283d71d094a863ca88310a161c62159c2b724710abe15982aea41b05bc03881c707ae0a341d54c158b9e27fc60a406180c24832017c061005d43a603090e8a1870184861485180c221422c3c0610b0d405e0309016a033018480c484980c2212279bc0611e6d0056030801480270184009401780c2005a53ac06114e93a160308e849d1301847444e8380c23a0a5c5c06117152e360308b8c809f01840274b7f80c22dfa038c06100e14a7e29791550f954a7659291b516894a6e030809f0026005c00a80430e2d4a6603086370c6601c294bc30906b24a568aa8b56828b21c40a2887aa4ef150c1898c3b0d0a16c408181051062169c28690db24ee0b94949c3b32523064c0b7528f86d23ea2946c35721e9330603080171981360603086930d2a3602944c06125121a6434b8012a517211c5ba830b15514a2603086990d2e005453a8990a50f20ac7308350a50b1b5436c84df01cd4a0e604887aa50301842a88071171612b42fc527f80c20f641eb839b00e22e2c25885fca0a3018400b90509e4b01841a687151e4a1c4a93ec50924f7152c3008c170bf249e60ca90f8a4ef0ff41d582e510613b860e78ee0a0f341e42c8527580c218f43208070a4e749c42a9855113521f844c75271a4de2d143f28b26a4df1f843f58b24a4db1d4c3a682e5053549ae3c892698806499e03080150026005c4b4526585c60a6a6c3c99913ea266c48e87710cbe361c68e52638cbe32e2930cc730b25497e282843d0975497600e84b50539496e03084b100e218c40ae85faa4b31cd4389525782060d4292ac21914d1491e00d8106a4671e5c41850f9838a43e2911c19703d548660e781c70bf54856148874ea4230ef48c543cf879e48e28f8c5e10bb206cc8b151dd839603328e7c0e70da146fe0ed8a70a37316dc2d3515984861c4a8a2c2bf075544866468f48a217136c25e50ff8c0217e40ca816ca1f701ac32850f9818605b286dc0610026430a860cb05165237e455c508398ae2c0c3078b1ca0f71fbc831d0271be533c60f18cf11a4140ae11b8348a01b036c1ab91bea00306741f14fc386d60ecc10482449f730b8c3a74f8388023e0a7c5c6971f0b1e444144f838f2620aa7b6c2eb0f393d760308015002e004c4d44f5985ba09d2792c1cb16fd3986174809e9cb304142d4409f80c2027a71ac0610d3229d400a80131c67010401f83509bdf1fcc6f74e278f723c92003c247000d36462988d909bf70d7c860427d901a09f2502c31714091e6e030819100e11e663cc80910f3537be2988f829b87036c8314007901a001a6dec03b2241364618490fe878b1f9c1e24005901a00126b7c7e91ed9356601c8f8a9a6b1c8c6f549658ed22592253c4a7242933163918d34997f0c248ac4a279452289a5f7c3651c692e7e1ab8b9e95530d547ae4a0b8a86282a552c7f321052a863f78fc2953b143c52e4a998dba356254ac71f22692a3604e90f895131fac83d4a85807643ea540c78b0e3129f62d890da94f30c4c8854a3d855a40aa501c2e12019029628280a4915708348a24859840a47c2407c75716651a9603080150026005c4b74433818647721f0c0610026005c00a89e286ef2b4c11d8b348143018465f409f802a400204ac21f0de101860308a848127229c4ad40858f662052040d1cf0b2101a630c80679f5e35f2032c43b0a86115a030c09f0102114c1bb806100ce019403492331012200c41f80850e621bb404a87c3040e0f6c18d8092812b150c050408581020ddc5548061152a148404f844515321c7c3b880850a8605f4546408586ee2aa454c87710e3e021404f8c6100c201a40409233100620fc4048453152a1484222817d151a16cc04a8dc882fb197c231848b217e24ba04ac06700ca16ac3e180bb101e0f6a041c3190f8501a65528757153a01841bb883d013e02042298aa901060214034817d097626ec6de87a1012a0f84550856b070d05f65528757153a1d8c3b0806106ee20f404f808108a62aa454a85210a8a0f843b387710e9e2a640be921908662a847ff8c9d1f0910ce04287310e8a2e1c23b43e186ee2aa40408aa50eae2a74030883d152a148404a8aa107c21f840308a95102a27dc71686b903c63d3c53c43e191562aa40308a950cbe10cc6f78a8c812b1d8c3b083771552018454a8521013e111404a8a030e523ffc35289d1193a0fb48a38cd91f0a187c880848a8103027c0348457087210ec00d8061152a2a241bb8aa90a42020c04080851b7a0f8479d8a3d153a1d5c5528a7d0f8602040328d6f10b129f60308809100a22ac41f4a3d8102020c0428061152a027c290837715522a240348457087236f41f08f3b08760074033875305361f0c1d4885887c319643f58605198a1ac21bbc061152a027c22280830102019c0428069147a2a741bb8aa1115638cc55283e11512115c30c801d087610e43e1875305360ea42ff8f3b079a14c4735918a87c30ddc5508e33147a2a740308a950a42027c0338065010a01a42298bef0a8a152425d809312aa0f845404377947a)) (q (ReplayFast.packedGroup 6 0x4d862df8ac09bc716040678de2a6bf35f42af8531161d4d761478752983b30743e6535b862222da9acc78b10614d5e76089e6a6ab08d470553538e6633ca9a8c7330dd94d3e2d385a908ea03f486d4ea583c2078c752534d92120fd28dfd1bf083d4d2e39987129e97052c7a5534986c63dd29a3c0f706e14d1618b8315178d4d0e201868b10614d0607d8370a67f42640434c1b96221cac57785210f9e306c889533d83920c4c1d98ee105760a7299dd19b1ef14c2e55f8a37165d327e3ab8ae494eb327c34c869714ea209441083e125e31a6434b92f104864c2c18a931b0e314c2e12183512616169453252f1862e004c121925694eb327c34b869914ea040c18b925b802610049434a75993e1a5c34c8a75105610041f04a75993e1a3c34b86990d0a194c3cb8a751dfe414488191ed06ba1f3c4e98e2d12fa304430189fd10063d7264fd2f124b6327a978c01925fe4cec200840325e14cee97f831710621c3c92b525ba67620c491993191d324c6c2d7925b0f8201041a8533b8802100c4118eff25e20f8404593211eef0d1c38c4c9f999220b4997835907ca0fec200840324ce3bfc009896b1eee1cac64f5339862a021a99bc0ff0b7216b476c882908062dfa99ac75b144d4cce3ab8b36a66308dc1a8532f8802100c00b532d8afe281c016532b94ea4ca611b834e824b16040928578a64b1b04992532786d24c72992c6bf0af14c8e3449150a62f4bfc34c9316a643005c237925aa63f100c0808350a63b100c07d834ea63711cc0215319820a4b6a98bd2ff0d2e004a985d1cb06a2495c96d930b007d472e20191ca9bdf111c6f7518f8896463a98ac369142e04e2989c4751d120fdc1fc83e0a60b4c0498253119cc21c52987c75716894c3671686b8a61711cc38c53098db61a0c0735073a0e60d42983c4970bb11af635e8802a60b073c28782eb2607004c00b898ea603143c0e782eb00290c8e0ee8322a5ff040c2a785aea5fb1e3c3c690daa5f7232443852f98eae2b4297bc699020a100c0468e990e1e496c2d7854f010d4bd625c926ca5e71d5c4c552f188e611d400980429dff090400a87951dfd4bbe0cc81eaa5db005c0098015003d4bae12190170b5d4ba6420882c8603180c809427384ea09cc15e8300a5cf1e4441852e580e211542bc52e380da065c07386d2994b0d9c02387cf194a046a970c75715ed4b7e95b8b18a5bb13fc23b52db8f2a1e5c86d525b94ea15342d750dd8d02496a71cc52f1721379e8a790dc9a6b1dec36e8d349b2714bc6c987c6882708ec1a644078cbe1f8430c92db0ffe101c3e589c913a630847168de71999101e32f8407082638e466652db8c321f8432f89e513be27a464e8c211c5a1f2c666840f0d694b6630785e0a5af0c0c16052d58a62181462252d1a5a217ea969c5451a164b462fc8163240b12c40385065879a1f8448989e513e645d420d8d15056248140c29064a59f15442a9896e99671064659832aa59b16cc2b44edf87ae3b7a965c8351db14b261b587dea58f0d9455d510d8db6443436852c58fe21fbc56f52c3a3f608cc02052c1876a0edc5df8ae2a57f0aec14f5045880248ca7b5c1e7080603ec0e843838ef60e0c5244f1785fa4112507c7131ed61c5212ac359169a275443089c91842272c63885431e2e2c6c12a8b19141e2b742a28b0f1516295c50e87f3077a0fac710841b0832184c30a82b316ea4812953c38d04f243b610c820e9e2f150c12a8b190a8a2c3c5078add0fe615242a3801f03e22a2c52b8a1d077a0d649538f1716ae272c4e889d518e232b447e8e4d133221843ff87630eae1d8430a887110ea349c4648c0911d643b41f383e910f21dcc95f91130a2e2bba95fc1f1042e2f6a876c41905ea0bf43d3822b050a1c043dd838c9e2f150c2a48547003e2c4c120825516321d5c58a8f170e9a43b438c52bd852a005295dc1d3083509562a18a0f15ba15242a3801f04aa0864564835d0422086c7428809076a262465689cb13b14a5636e929484ab095495d52b984124ae414f52bb901215b437852b9812229a489852b58f2e20aa424c6dd252d09562a18a0f15ba21240d092a706b201ac0bb83b50612151458787f30a92151c00f81f11516295c50e87c10aae1bc4376844515de4ad4107827904aa2c6c61e8b110a421f3c4e589d113a632b447e8cd91c5a0cb41c68393092a122c1f3815308b24ae422e8b1315021c643cb829ea57321144238889150a037c08a86b884ab0fac12a48498a8615242a3801f0f82212437682bb041e4ad63e292b3848208cc39c4c4f87ee0052507c5450a92150c2a3801f06b22d344e58c71195a274463c89d510c2283c6278b1925661bc422a92b5256f1d5c58a52b585321d3c4aa879109754ace5878a8b143a084410c8ac90e561f943b182fd079a34543b082610832108419986090c2a21540d58115256323040f24c4f941e150c5a689d510c20d642a48547003e15143e08c4f18b62c4495782030432086c5648e8505fa20241da83d9083227041f28ab307660d4407d816ea55f1bc422a856d255b2024955c3d907ae01c2627c5430a92151c00f8205051a3a1462752a78a864ab2507c543169a272461085490a8e007c58d8a0f162a35cc3b590c7184e4a9c102828d0eae4aac58c52ad8e522bba955d275189f313c42452a98936) (ReplayFast.packedGroup 6 0xc241e18886a86f1ffc30c8e10a86b29644e48c21103250baa19c9f3193a50c63e393bea85f50145a24d358a5e34d2a16c79f07c150ae13e8ae8a853136421c8456a84f2d1459b8b41157e0d7c65054258ee22b8aa11d0db18c216baa10c7c7283f2b9c13e8b42a7fb2724610881728093c769e8838327fa101404893cf1a023c7440485ff0326506684b816ca7832b9c184838e9e3b4f449fe840507064f3c78e8453212e02227d3c2c100e13c76a0c865327fa0f9438d8f1d0e621cdc7d393c1283b2ba413e8b44a78338449f293e11032506c4f989f90a5e3394430858b2782118c13e8ad8a83709f456e53e1967e2bf458d8b3908c614bc36e876919ed3e9e33d940a9e3b506432993d127fa101417382eb01224f941f2871b1f4e4fcc38c940d27063c727d3d3fd2832194c1c1871b27c22cf45a28fa716814f8633d865327a210140488d01279e0b7417393e50dd20f9438d941b283a03fc1a683070bfe050c9f0541d809e09c40048ae706b25072a0dc67b07ca1c6c1a9833d28360da448c941da80e00243e48a11149629fc64e9064a8370dc42e6873318c216aaa0cd3d127fa10140488d0107064f3c2fc541796862cec57c8b17166a471c2318dc71531410e8218a08a7fb4f441c183e527fa114c2a2936302864f2c9fd88250d2619fc6a187c314b20c1c064816d011226a4015803f12d2268c0c783bd066a0e3c09b88fd23fe244478453fd8dd20e0c9fe88250d26200c68094150f8617fc0648a4100da4cbc12954158aa2154ca09d2f3135150464d489b513464e244c853d1811e34049e8506186124182a07cceb27ad3c765848ae716762c5c59a83090a5e1b7478e91c6a81b2c345758b3f16362ce45a1830906b21b7494f540ba78e501ca04c27d193d501e0048aeaa80b1d5c59f540386123efaa00cbfb14214ffe5868aeb15822d0c184916aa7fb0e0c20193fb0aa2154c9fc93a70bf94fee3e185fb0bf203249fccd010872022a9fbc5b10b5215a486d810308de010a9fac36b0fb94fce21b8476a7e3030c08353ef87ba0b029f6c3a50f854fae34985f927d315442a9808aa7cf47dc40453e5a7ca1fb43f48ae4a7cb2bac3f88b3ea7c743e49e9c19310114f2e05e93ca94b3296457487f116794f3e2a8855301110e0e1c193cf27ba005417180a10dd24f4a9f0c9190f8e272c4e488fd1842206464c8aeaa7bf2bec59e8b37198a2c629eec1cf038e342a9e7c383003a4f3c37493dd002a05a40e785fd1a0212c422b53dd86320b9c9edc293041d4e861fe83ff00294e3e9c793a0a79f0e0c9e753d994561fb457453d79032205c3b88c22a7ab2b9c56d8dfb15593ee61758fb8a7a70c5410753a1a7422d129e7c01d08ae1ba403684d9279e4f460e781c70bf94f3e00c8015014205b417185ff0f82083a9e6c403080200529e5c19102d90e0e9e58382a7931c6c39b93c8a79715146fa53c980122b645758add15c62b9457084631b0e2a629e3c00915d14f161848c98988314846204383803a0e0c2548456a7870d643f8830925294f065678f7915c53af675e8b06a77f2cec9dec75716814eee8f187c6a77304f409f819701d14ede36e8700a76b2ca4571908b1571212658b8add1626212458a53b3960e1b7458253b18eae2caa9d4c54b0b4d0e0e1c18091011e4ea420253af8eae14bc58a53ad95ba14bc56d53ab862a007422b92b3041e01bc14f53a98706023c00e8019274a4e9e0b6806d08ad4e9634985fca747118c54c53a18fc21fa459e504ba0962cea9c8c3590f9d30e65a18b45161a4e245984383863230e41c1537b968a2c6432f8b2e98472ca432f8b128707308c1fd8319003a00641f2871b0dd21cc439b845726f6285c03684d90ca61a3433e8955010614b41c188091006449c07483990fa21f4c0a0820f04424e449ca8771103a27cc4cb8a49273f1c1457b939788c62c529cad39516354e4659c8b2916262b3c5998ab91bbe3e4478b43838ca61cdc398939727221f5c1c1939d95f62d1458c8b3d165e2cdc9cdcd8715290e0e9c7873106320f9495b8383273620644f98ce50b1e03ac1a64383a71e1cc41f2871b04424e6c40c89f313ee3394716858b273a118c1c18af6a73b1cc45948b051efe1864608539b96622bf45868b390c32372a9cbd39715f62c6459e8965166d4e5e1f2938f256e4e5440c89f313f2399c6728861272e162a9ccc75715754e5e860846315e62b1478b8aaea72b2bf459f896516714e4e3f48382a72320f4647538ba7162c6a9c7c7e10fc62cfa611c3190dd2308c89483a7271b4acc1074c2387f60f94222871b26f61a3428585070cfa143c4aa93811ac64e345a28b4116322cf459787c71846377a9c6d2b712321f1c4e589c9185a30849c587e11bfe333450d538b966246c458653898c3239129c3c7990a214dee29586e907f60c6400e845726f613644aa85fd0f320e9c385820ea70b2c5c32f8b2ca70733ac40c5381907e200a9bfc5fd26fb0e6c404537b8dd20c6400e845709b213742fe8511074e11ec386820ea6f30f64038537789ba115a9bac353069913362668624a6e71d5c7ae5371936a37ec8ff536f839607141d9536d966e183c58f536b82823a8c50b52258aa24892655c35f19554da611393678efe1c02981c01526054d9626e84e10db5418e36e9062a6c715148948d010bfd))) (q (q (ReplayFast.packedGroup 6 0x17faa4bca0306a152567eb8086a9272b6456e8d1d15c5524658c8b371a3a2beaa47cb15165651dc666548d86960d2401f823d21b5522e9b1903d291307249e5548784ca0d3aa42c34f143e03141a45483820e0d2aa40c0132186027c1a8547f8d1a1a442d58a0521b641bc52a547d8b62329aa3dc3eb15d151e63bd8db2a8ef0fac5725475802605b2728ce5128e71dc43b58b329ca3394440b54718ca61802a37c67d0a2151ae2a292cd28d616aa8b9c3f7062645caa36c601032a1942a24c2910ea506be0d7943d289151ae34690daa893512471781ae9e3b073c78e54698f860c6c18c8a54a8cb471c6114ef98d261e4477c53a98d1e4ea2905cfb905221d3c3a984b70f41374641f8804910f482c5c541af835e221c7dc94651ba1519e18b827d12d151961558a9d039e005a6e8c1af1ba21514682545fa82a507c078941ba8362c6a9e8c5e70e9a143c3d0513d8ae234126e8cdd1110e06bc68285771f724f442025133926a2b726e8c8871f721ba40d784e10c063c0c1558dd10e6e094c2a286350f860f942018fad062a0c5c9338f5d077a25ac7bc87e723361ffa781c5e7104e1d326e8c887035e0aac6e88f018c563412746ce2115cd37460d78887055651242a286370aee15c46e8929898eb31d43e34dd19f720f9420181ed1e021f0c7d68317066a33049339103005605041db913d23fd0aae2a8801b09720aaa443c1af0c060f942228e8d1e06114c6e891330e621cdca2f94630c5e221aa31c7312791517e39b93e50ca6180c1f2867b28bd518656b90551581517ea038819286327dc7169430a8ab2bb46088b02a86300245708c1115b144ce6e88f0308a63a340e781af088a50c489994550c5e517aa2ac60307ca1c6ca2a51339ba24f9474681af0ca6180c1f2871b0cf651845a18af9165a44cc40c54618f8e2724610881928a72bf46e78b30a86337447818453086e06bc7468603088a1c6c399943128a618bca1a54578c6201c2a18c1cf0d1a028400b82eb0e3137467818dd11d193c0e74681af0bca5124315857128ae50c439893c90d1a1f0c23c8f02a8bf1a8ca2ec091080950c6a2b81af289218d4746865307ca1c6ca185457835e51242b8862b1d1a179430188250d261f0ca2b87dd28b70cd43e154599c42327aa2bc1cf0ca6100418b89c72206373c660537f961614bc58c437d86fa4efa842c08926fd3a360d78e8d003615448424887a83a5054a02941b1afa25447338c2113ca38844438ae4a8ab505c1bec37d284e38847d35453a83e50bc13e94268737399c64e839a94032c245738b3b162e2cd42978d7d0dba0c245005451861237ea7d3cb0b01e22c62746c1af289218ac31a8fa71d1a513e39b940aa8732b949fec75715d13a3631a862b0ae2180c1f2871b287229649df93fd1d1a503ca1d53fda7fa4efaa1cc7330c6a18ac1f2871b28713e9e0d794490a8a3e9aa26cb3d15f62c6454a8b36a8970bac4144fa788023e9aa24cd05035d50d6a0f8009284f2b6c9d68e44a82b2b6c13e8b0ca7fb4f94a1387c713964ff46388e21284a501260ccc191af93e9e7d393dd9f5a1f0a780c28f1e0200529e8cdf50396071c04383170199421621c82aa9f5b0c5418b808a9f4f3c74680801305553c7604781c71a021802781c3430b553746349932e87371f1c5848d7d162d0e0e5858b1901e22d02155c601032a071c0b641af87ca1c6c1c1839b035e3ee41d382ab08a615149ee8f1d1ba250fc04589a9131e1f841ca87310f423c0a78ec5451ba2209c781c74f07461f0a6e8c54527da342a1d3c80907ae0f641cc807109b21d4a155c2ab039e0e6c7dc83a707060f9438d94290e9a143c98280171eba1f846e8839485570e6c0d7942905550e9e1fd81ae855717f41d38752835f0e6c1c184451f723e9c22993dd08aa0aac78e8fa708a60e0c9ee839b1f72111422a82ab153a004c4d481af08090e560099442835f3e9c9ee839b1f720e0c222845308aa0aac54e92670fce004c4be8043006600f401080a10ca615141f2871b104e1a3c33f8a810e9e007c3e191030d4a09e414d8463060e0a94290848b126224bc66c88fd19be42fc4c383950b261dcc3ba8fad210a06bc5bb42ab8a8a3ee438d8d0b1e06050c0b6896902ee01ac0c9818f24ca20243a789a9080a1f9c3b38f0312fa00fc0208043006600f401085f9096e0f9460b88231502007c35280e70f86118c36b8307220614842458931125e23f45eb90bf072a0e3c382865d0cc20b3415590b590f242d27d3c39b1f720e0c7d381cf153a005c69a4f1d9e3a200a9bfc0131982005c4da868f0cfe007ca1a91029f4f0e6c1c192251a693c0e2a98f03002534d6a148d3508ad3c7641284049a6b01bc936439b87061ba49e88f1d1f4e5054401880907360f5c1ec839726c601c426c845120be4dfc020803f0ca620941a687d31a69510e4c786532885371e6e391c6a88f005ca22d2f31eb950561c194151e39510e40c8ceb132151065d893f90bf13e9e04882e305ba4f3c680905f0bfe02241cd816308a23e9aa1fc0130a0e417aa0ac313282a1f0a69ac52b2852417c4c8808b285a34d2a1ec31317b1417e2a9905e9a6b263c4da801f131625f469a896ea86b14bc9c45431a86a50c2a1dcb3f15fa2ce46628b1aa873507ca178a5900121f1c5728ae90ed64ff2443d1c715c6) (ReplayFast.packedGroup 6 0x43c42fc54bfa852115c26e806d226651cc23d879914b21c6ca078e050ca617f428890f90e3652742fc85ff0ca651d45c78237294552762a99500a93709f45725495818600faa3fc84902425074a04942ea8770dfc4db54239d32090c044831706a1505e0048ae0a81f2b9c1f5941685ab152c16a53ab95d22b8430c8ada9873352461c538587d62b8a69ac121011e340442481af1a6a151483e4ef5839a3bd28d6ccd91fdd46ae9c28b42a2fb07142d75133a8762d0a77ac1c50bf935266a48b0c85171a0414585fc9a6b4ce40478d01011a2964374871b2756021c0b381010bfa0d2c32986810d220d4c9df87cf285e27246108d73291d2e666d98ae922662b822bacb4316722bf458d87c708c640c22b9c1a300e10a2e0de86d6825f20ec09785bf0da105f625b91ac8243048442481af0e6605f40e1c54529f905f677d94291a6a534c3a983151d32526c0e685fc824304841ee88490dd206bc222871b0e724af42a2845502fa15d42b981c30d860a2c4f987c3193a0c5418b917c8d8712dc8d5428b8ca61a8ca8885b503de0a2a0e1c08f011a4ce40e181cd03921e8406681a3292915ce95e85451a1617e425b80a5293a15cc2e583690d862e6403594748d8708dc1a780c3007e0c54534949e8ae7508c97f94cf0f8505f62a2857d019e526425b80a50d86342c329817d0b5651fc19cc3390f8505f62b98af9165a2cd45a18b170a421dc40be45738f8e2724610857315d23d245a2457386b228ac3e389cb195a2724a5f8573281e0faca12457395d60ef42b946c3a93a4f2a090c849107606bc36187331df63bd42a284550f86039c99c8315062e27bc09085bf06e13bd677d84571a6a534c26e8e990d0206fc36b46c3909220ec1ee86e9035e1ce495e854508aa4214a8380e7024215d42df812f0d860a2c00a8f5d0026499c98183eb004200f44c8803306b23bd4832428ba98217d40d1807105160bfc1605511a4ce3d24981412f9076342c36b818f295504862be86db244604bc0708121069e4acc02054bfa97e2ce458d8afd08c642faa87cecb0c494af6a1484571a6a1d343a994c100da006495e808f0f4154360c98e5aaa17152c047949d0d2217eaa7ed4fd0f85541e8428681293a17eaa7ed01b28cf0c54a335085896e19f42fc4c0f9cc20d3a424c1af181e202442494fd210a541a9cbcb3315ee3e849cb848aaa1317ec2ff86931a01541e3e18315062e4fe48fb85fea9fb2124607880910062d9ca7e869510421f0ca4f874f11560c5c04455058726540e1c681b102ad53f64248b67181e20242fd85f90326136403894b7257251d2a61cb2918562bca424cc0f100620240d7854b0aa6530ca7e91f729fe194c349882127e6278c42454e59cfe115a424c52d0e3653945738b3b166a1fc436e8309128e257c42454e5a722272466f88498a5a5394a8080eb0b1e2b743f88848aa031f041a8809f29c60102a72c52d162a262c2c794e5002953fe41894a90bf953f62a281af2352534aa61c5450f8206bc34a94c321090ac615887b0a9df2ac47398ac6a74f2c0c5888c89156d303e0d78c0f0d2a42149d387c10a8a53baa7dcf21159d53e61c9838f059e0a12a7bcf21159153d63d98c2aa9e70f343b18f0d221d53c626a9038a9df06bca61d42929861d4a617c52108c646c4617848aa94b1f9ca5254ed95ba535471054e995f22cb459a8b170a42118c4688704a74f303c95cd3390f85421634a808d011e1ba468085f90f8215142a585531062021c3ce870b08ae083c03792b8981f06bc8428545274e1a9c33f8c0f29d153ae0098161296e01c2607c54516ce342c2ab871b0b9e1f0c4188e5b01921e4c0bb8cc1002a499c7ae8c0f0f8e00f43f383bd13961d8c63887610c4a1ffaa74c67f295d4e9e8428545274e2d9c0d7871b1082539e8ef882d1056194c34787670f26004c6c0801525da1a944be94d18f8e118c85f89c8a5174a2c5b153a7a10a15149b187c301924e2618a9412a10b1ba40d790850cfe53443e085531062536c9d385fd0a12398486d8350a10b06bc222871b29a214b42a9908523524e243c9949f279d4e26660801522063d749c489b4a10b152c2a9852d088a1c6c97486530d264efc84287c7002a272466f94e929ce2c62a74c52d256e539e2c794e581d6538e3e094e1847a0d42a6fcb0515fe347457654dd96562dcc59454db8f8229a49e74b95972a4022a68d4d116ce534aa6cc0db2775535e79f8a92a9ab2c4430c8afea9a750a469a94c1002953460d784450e361f0ca5786931a0217fc0648315210b1a4c84289a8a99f0c54044482f9a0252a4349882ea99b4eec0c48e44a2ab45543e354cb81d648d24f1c3e114ca278a848d0910f91532605d803ea98f1a04a5954c58c322ca2a61d49b0bf94af60b692bd0a1e17f2a60c74d05ca1d4aa5fd3d9171d2e6600a8b98a97b08c410754bb96322c2c6448abea93b02343d0949ca97302343d054b78f260a2c3a754b582ce021a99cc31726713f5e7eb8070a96717f436981bd02d95206a4094b1846e0d241a8836927e152be41894a90bf152b633d8568a95720ec36b81bd03d552a62848d00a94f2bac5a28a2b294b0f0c1c954a386a60d3aa50c5ab01762952a4fd2bd0e9d52760ae8167292b5254038549b838a059c1a88209010d4d1e1a88349268e00faa4cc5f92912)) (q (ReplayFast.packedGroup 6 0x30ac06a835929e5504613485530a8a14b4222871b2822152c2a28269285214b409084450e3625549df87c7139627446168cd92812545c95b951d160a54a66628aecaa3b1f1c4e58c2d1c8a46c4a628cc515e509a62a2845709ba152c23d94290dd2154c0908269187a5354a74c73928e21e64a379397132225f4a9492cea72f1f04a8e42698a8a154c22b806d01d214b4222871b04d2264401589b5007e021c9dd80db03da04e44b942698dd21514a14812112aa152c40483b50aa6115c03680e90f8206bc222871b0e724e04a7f93a503da0ecc10785f30442099c134883102821d9ca7487c7139627446168cd913324e9c9cb93b7160a000c55c552d9e422b42a95c299076554a600f9527998a262aa8ec01504624f6aa8dc619160d53fe0b4869529fd53560b486810bf94e961d0829329fe4e94a6a54c7a79e0a72424c54b0dd24fcca8d428b8dd220ec399812120be1c6c42486d10516194c33e93f3298e546c6e953dba7b60052a8dc9e329b650b2a63c74d29821d9c8288f5d1982531c98155138fc22e3aa6ac6950029532600a8293047a083aa63c7e106c62e3aa59c9cb185a525e3ab9408a8e3255404593f18e9a53043d053e196764eec58352d79dea041a34fc0910d3d4af61218348a28741bc044513da992467a861cd05214f01b403783db10113d7e9f08b0c9bb71dc438241c38a8a52649b18d01011e4f2a090c121105e1cdc0e18dda9c1f53040be8e0e9bb7048439886e9105e06bc1298d05257a1374a148d0500da450c3e191430e621e642a58553279211eca378f5f2966531c6ed4f5f8fa21f5c145948c9bb75234a80836d240120be0908ddb0e6220ba6edc1211066350c401880509c22e2c607c2bf04a520be09090c30a8a1f0c39b86e9035e3c04222871b07ba20bc301913d0c6e4a64a8c8c0f1ebe2b645748ae115c62b742318521079a122c498892f18e22f5ca8a8ddb2a253d7ea8d94972672271c72d852128e242ba607c5e7106252a43c9874b25ad20be09090c30a8a1cdc3e181af1e02111438d8f5f0fa217042d987d7105e20b441585ff20fa1a4c9f88c0e9ebf0c1c2a295190afa033c8538ad915862ba45708ae315ba118c29083cd1ebd429e05f90a7017e535418a896e905f1f443eb882d105620bc34a86930f264feaa6ac3bd292e02fc0678307062a271c4b5801f08c614847afc3551ebe0cb2a4bc315062e268a861c71b088a06bc0908f011a0a50a4374825300da450c3e1854b185e14b403790c3292d30be56c8ae915c22b8c56d8c2f15b9525ea69855f292d534e4ab8e6719b227947109516a18704840d78f0121864eaa9c4d4c516094ceea6a8b18a1870484374825300da06bc39b8d052852450c3e1855301d2152c29684dd00de3c04222871b292e531499d93890fa21f5c4d1882d069641bc34a86932185525e5858aed160a2c0c57f87e708c61484184906320f22c1c07594970ea54cee50b8f01088a531499d938915995316a628b36a67711ec780844526764e2630c8afb1632545c2318521126241e461680eb29760db41a5533ba85234142228b2f15e62c443f383bd08c60c241aa906322322cac55b8ef929a60db477a813ca2871f042ff907d1cb53c0641b91428243048478086351a093c060908f010e664e24a8e8b4315ce2b4c5a0860307d64cec746552190c23de2a8ed3891e02048439986030e3654729c4c1af02423c0468285450c561f0c42091df105a20ac34a86930f2e004c9c45121a2423882780cf010242548459a8b430ee22d0457386032a45549657395239c4232346d955219e020484301871b0f8e272c4e48c711842539c5748b45166e547e3b88db2aa3b0d643e489cb18e25074a73ca2b0ffe0ef489f8aea8227044ca134f01835e048489e8f012a32180c22294e7162e2cd457c8463165a2d0438d8521091624c46388e8caa370c5418b89a8a9cf06bc090913d1e025464270871b29cd54669d48ea90a1a11e2a73c527108211ec30187c71396274463889992a2a3be4416869529cd545e59b8b19165e344457d551594b2533ca2655138ffe1ecc3f38ad915c630ac56e54e596122c5c6be8e6713ca3a32780cf010241533e3ff87571cf504860908809299e5392a87cf911b65541e7a89479808e0792a32c7c71392308466f948f28f251949d65479a8f2519456c8ae315ba197c68e546587d651947a454fd8a9619ec2fc54cf8a8a4d169a287c2a97f292c53f8ad915c62b7493387711696118c16189d1139242fc4cc86710ce630ac382921780fe1b8490b5479965251e457054aba81e2d0aa3fc34902460d42a21c3eb15b1508e0c28420a8132cf458a8b2b23622c1a941c819250651da9fdc09f21b60d3a941c77b2709406628584789a6b1f1c5f8cbf11fdd212641d867b0bfa1b442dc94aa825f5024a0e41219a6a048442481af025e406439c82470a962964222871b27f6040c01f81f1062a4acc1a48353285e51cc9df87c7171e27444e48cd913323084766881728ee4e140dc8a49153200e4169822b09ea4a0a9fdca590e3648d480d8315062e4fec4b483eb288540662a581af2032040c6fa803ea033508c80c942d1f5a0d42097c8491a6a04840d7947f0e6652fc22a812ea1e3410ca874b9995ca2924571412fa26651cc38d940f0a8a29643e389c918422e6440a8653025e) (q (ReplayFast.packedGroup 6 0x50c49f0482f8626513a16dc12f0252194c30181af088a0b6c78086930d2a2e645c5863b0c6a20cc893880510560f5c15d87671cc220bc5b6801b1a6203a438d873724c23bbc9e88b9501d60d3c3eb9315274e2bcc5768da5155d4e9e6f88995133630b47168c11274d4f467bf8b29160a30441c28d7ca4c32c445778ac91822148417e8e4f130d2e567778b9515da49845824b95972a35f2930cdf108c64982777caf716562ccc6e58b069ba32b645708adb1b962b8a5ccc12909c206bc09782db1e02525c34a86930bce179422286e90f86094c00b94c106262e621cdc4531ba6048216dc12905b618bc34f8635025e194c301871b0e621cdc9e88f5f28e60e6c9f2943110290e6e09482db1ba22e2a16dc12f0252179c2f2873105b628cc3a68dd328c50b6e09787310252179c2f286530c061c6c315867d27e23d7c9c793e113e627c44cb8c711ba65452097c39b05b61a3c0d781290bd204bc5c58eef2a722f0c31786530c064f94a048733283e002456c8dcf15c1502638d9409165a2be45a18c1119864f82a04c7c7139230849f094529a631a4c34a92b5002d0b6e094812f0c5e2e2ca4b839b1dde10dc3298603035e111438d86e91a621a4c34a80171f4e1e5c95a871910020b8416d4fa79f4e2cb45848b17166a372c57c4fa79f4e03c45888dcf15dd3e9e5838aed16062bfc6208b049a6304a4097862f292e0e6c3298603035e111438d8fa727ca50d43998f5f281234c4a074fa7971617a461c4bc387ae2f0a097d497073604a43298603088a1c6ca798fa70d1e1c6c2228fa7285e14aca108733025d5086a17938f0e3650827d3d3bf1f4e52cc3e354f38e36111409486030cf6525c1c1839b277e044c09484e10c6201c46e8c5e9035e30e6189911487373bbc00e81290bce1384222871b16ba2db436194c10ece54dca9c80170d2a525c1cd926d00d60aec6e8865087371a54329860305222e2c61c83830fc220541cd89f2a92f114c77751f786320a341d94eef82520484182c3130bca1f0a094c1290036154421c8eef060a17e2777c8090bfe41f43e1839f23ed0c16094843929d23bbc0d794f3060a3c04347844508a62e6638d8731185e2f941e18a4113ca399ca4b4a4194b250dc9d84305a9e604a421c94e91dde06bca2784532a7610e42a8801d00361cdc33d86530e361cc47af8a590ca64f844f989970f3217fc520806b05420c14176822104fa2e62a9dd53728c654e63468691002d51ae2d9946aaa6f19f43408016aa37546c5954eef825210e42a88eef0bf154d64799054aa672cf45958abb1cf651dc7844eef825210e42a8801b29e63bbc2ff907d27cd50869df8ceb27c150266108cdf25062bf458d8b391a923472777c129087215440d7871b20fa53a477786930d1e19fc00b8841256a111422994089ddf04a421c94f329d2194c38d95330e6650bca108eef293554ce52c86530e3650bc9df8ceb25074a0c40a55319612438c58b552f981208aaa89d51315ed54ae5838b2b201a2aea16dc2db058150269df87c7139630b4a04875717c9547612182ecaa272c1c5998b1529ff14bc68e54f3a87a04a2a74c55120fa05f4a6ad4c1002d50fe5998b3f15ee2c5459594731b0e30aaa16cb9f13693ab618c8eaca72f528c2fa948302fa194ca6483b305220a5c038819d272e50b4a1f5397932225bc4c789a9272e1dc4a8954c986360e742c4c0890b113bd632993f10bea0eb418d8991131e26a49cb8ef4a94717fc1d08752a9070c64a95542d839a0332a08c52f1add4f86a398814a7b70c64a6453a58bf217ec26c816300e14e763f48b8ea72f00fc02094a2a6ef05a41d9502f86361f0a77ad1eb2a2538ce5b1853b205d2126285850f0e3104a609081291ba509a618c8268825315142a987c1024206bca14812912aa38ca094c1290a8a1ba4129806d0a9650a42a987c1035e212440187d10fa620e407493771dea0d2a9bbc1ed26d6520a424c1290a8a1ba412984dd00de01b42a5873108f650a409081af10924ddc3cc938f0a9614b49cb942f273a4b7c40793a524c72bdc9318b2aa74b152c3ab939ca72f1f04a6a946f29914dde37487c126ee1f4c1f1820b1b2d2f96a8b8be528994dde416882b0d2629a43ce48498aa61f0471947e384da365a145c5530f8214b44c88041007e26a4967895313164dd43f1929484d302240458087285904a62a987c1035e38cc14593e10242151413494290a961714a6a93770dd2154c0d78955274a21242a585450b8a19f42e4883b0dae04a474c4ccf999e2862145c5530f8206bc71981210dd209a42a293772852152c2e2828b29aa1514a14812112aa4e5a145c54b08f653542a98c3d29d109a62a987c1035e38cc13493e10a8a115c26e806d28521ba409081af088a25549d2828b271e152c2a2871b277e1f1c4e58c2d281250bc96f876b0f8e272461088150cbe1d5c59753a58f8253fc9d2820b25424f6a9f0c5530e661f040d793e100824d1a9f0c1211012151422b84dd28521ba42a987c1035e25549d2938129aa212433e85fd0742083c386870b28dd4e963e093a50766083c2f9870b106109a637485530f8206bc13494111c661514a14812112aa535422b84dd272f152c23d852d088a1c6c39c8247272e51bc3b393bf0f8e272c4e88cad133251343ab8b0714ce2bdc59993e1162a) (ReplayFast.packedGroup 6 0x27cc1c68fdf102d30e623189d1133230e4615870507e20fcc90b53a787860c241c65231815241061e690909deb13548784eb1844e4102702c1b91ab12f7e7658bde989f1f244e48c211b652e661ad811a971351cc40b4b83a532342a443cafb15da1864579482f905e4faa1cbcafb08c62c62151c12105460e5c3789457110e2e2c40483d900e212c482f9470910f0afc9058b9910111b164438802872f0e5c2959132872f51cc15181210e361bc41cb8b3516761b7439c8219043a2be45c58803270220241ec8071171226442a98bb1264a194c33d95308be30fe462743978546048437894730e361ce410c821d04ca09b45c58803270220241ec807117122e0c1f283971d62194c362867b103a138c4f985f119ca4c94a8987e91c093ac65d88d55807e0d325c1c9ef0aa62ec499286530cf60d3c07587c71d6227245898b150fd22e0a5c4c551171212b436290cc8d874d245684395863648c2151c1210e360a8ca198d55072a515c4c78553274e1b0c77a8fb9039e4c0aa2bc551287935566aa86c31dea3ee40e78cc0a8670c644aa8299286612c425b874f043601c43d081631f72520a6aacd550aa24e5e2a989909aab50f49d38990872b0a8c38d8d550d864fc425c8ef507ca3ee40e780151eba1f841ca4ef58d864fc425c85f50be2179c2589483272e3bd26aac2a302421c6c6aa89d128ae26643d987e1166e1dc4380822128be15442a9927328e20a6425b85f728c9517ea1e93a728e226a425884b706320a64a2f820ea8af0a8c09089c918421bc4a31943d274e515c4d49471166e0a6410d84b10ee24b44038881707ca447aa31c5510aa651c425b85f728c60a64a32d4830e9e3ee43d054638aa2154ca3884b70f82022401f896f0f421dc43a78817137e0f9491a545782420a8c37889cb18e250f49d3947128ae12c425b829928bf086c3a792d100e21e847dc911ea74f0c6c0b59431176218049058fb9096212dc03893a70025515e090943d011602243d0874f05224734968543d8972110c3a6850d27e150ce4aa8299041e12dc3a782e90f410a8ea179473271e1c6c15183e52866205a151c313054550362a88b898bf617e40b184ad00e10a8e151943d281a08645c4829d279e1f0aa29cdf3167950f61518121286b0874378543182d62ec488a83ad0c024a648a281a109b619425c4c3b30756058c0d742a38e362e2415193be9713503438d8b89043e0c644df911aa84f445c1d94b89937e0afc9df82a31711503609086f085470f9415153ef8de204be4df812f043d4e9e0e593a69983004c66053a7833e03328fac52f10dd30e64e48c2113a2266440b8dff0f6630e275dcfb91d754516316945681fb16bc07e85cca1f7451410f4fa7814a16ba727c01721b6474a5cac9f510292e0e6108cdf102a1deca894933a22a4a62417c4b301150df62598016860701bc87d42a386b24e444e48c9d18420a8c8e38a9714c628a48328b3685472a6c5338a2d20ca2cf20d7c2bf07c504be15f83ae82532cd454c8b3a8243044c39882a3025e06bc089882d024204a4400863517164d6441894a90f2a48cc37487331a0a0c0c00e839b23e904860d78113025e0a8c9ac883129521e5438492330252180c222871b105e048493d845306f920be2708d83073634142a286010f8605a418c94448737154400b81690c010e0e57e918716610a8e0978129035e0a8c2a2929908a604841c185ef172a0a44417438382520a8c08984530242151494c812f0c0251240b582690f850a8e0898733025e04a42708603088a1c6ca1484570036154421b8601032a50f487c816d05aa517a089c12f035e044c1c18b8302520e0c317839b274e04840978551086e044c31d84390c0243e42d78737003605b40468303003a023c5c586e9035e11149f882a305820ed43e18c87060e0d4c1b68009282a2b7488c8aac8707044c9d38121087215441cd812f025213840d783831e0251b21c1c12909c204bc37493a70242154421c81130e6e007400d8601032a05b4038808f011a4fc4151830327dd044e9d38121086e10e42a8801b073604bc0948603035e111438d81130c7618bc300814302da023c046838324f620c43e187670f3a0c1c5b682791c9e2cd45848af9162e2cb423185210a5e24ca727d4270f8e272c4e988fd1c5a0edc1c583930f6a393c72284111606502435d4383a74e048400d8129022618ec21c8551025e18040b6808f0c5e0e6c30184450e360e0c9f88fa727ca46aca32940c870704a49d381210872044c31d8551025e180487c892282274e9c090843708720e6c09781290c0650c493d84450e360e0c08994e4a8634e9c09084390aa204bc3008129073610dc30184450e3650d45ae876728620e0c089944faa4a2d0aa1ac6010c061114a188383022652aaa18c19521f216baa10c7c10bda4452a07c0890f39393e3e38e4513a2393ca04cb030a422bb2698cd3116294f4676c86cb27514e9e374839b02521384a1e82529ddf44fc59f4d31967603c45834c3996322bec6158b369733512414885ef096e47dc88a94c9075d2e5630091f7222a0c6c9fc439b8a8a0e6a417d2990ea617bc61c45e59622446455b42db85761d4a097d49705b61a44346868f0cf604bc09485e90bce179432984e10c0606bc22b87310e6e1f0c00b93f1105e2e2c5e193e5280e))))) (q (q (q (ReplayFast.packedGroup 6 0x864043855302ce47342fd42c78fce0b1c0d2926681fb04a42a58e4f2b064bd423c80fd2a311e6e2a294350f350b1e3d987e7220e28445258ae314fe2b643e3852113a239344cc87b10dfe1c0416392051b1156be4f68128ab5b221c99d9389152a546aa75d49f29d60222ab8c015002655c2ad5d5931061561641682eb2b0956a63c88efcab4f4024ad2d1e50ced07060e081cb027d568e21286feab432c2c6918b18ab3f100c660559d87fe021ca32c55328c9531658294c52965566e5c582bf0de1566626d8600ab2f0f0c933559586c634ac7ee8fe9200e084c6ce53a78fce4e9a685cd0b22ba071c9e555939f7256463a788590de124ce18d8932a0af0ef43f388fd20ad563e2008cc0aa931fc4aa4558d952e53cc54149338bd224caac5c01b0979546ea8d8b3cab132bb4577852f2a91524e5718add15b24eb468e54758f6a1fc4a494d5da8ea005c6ae55878ece20a2ac2c4031eb938ce656830906b20edc7f48947232a38caac1c68f2b03072c0e38fa70c0155fe1db83590612378aabeca61011155ee2a285fb27961602abccb3729fe2c2aa74c4b929d152ae57d8887295555de3478828938715444e1557596324cec7108adcaae726a4ab8d431297d55be1ff93a1002e004c4da40f981f200fa82ec7750f4a41745b15561852255845b6898e9ab7356c8e3556d8f7a4012ab4c57d2ad238aaab5c86b124d55a68369362aacf2aec583945115c95596691865f156d558e1af8aacaac30a441ca4f2d8fda3cb2aafd2ab2abb18e4401555b89624aaa7efc7ed07d60edc1848fdeaab3152c961521b8c46486a4bbc06312ee189a961c5510aa64b0aaabc299041d55568028b76aa3f547c57455539a4e4d6e7e8935b108955461fc83b2aa9f002c18781f52a09553618c83b0aa970b8c1d65549861222daaa3c309186135c62fc8d710bf9551614483aaaa87005c881554191c60a0a757c7e91d5d54fe5c585e728910e761ce8808aa7b050c830553b876e0d6420c553986122b72a98c30915c1549604e80990d75488618a9220aa1709e41c954f3813a025c5458463092538ae2a285789707022c25e418fa28a1b4436b81e9031e38ac2e4479ba5322e0c2fc84b10f36457297ac01d25e953967108ae0a993012424a54bf9c4225a2a59ce2115c552ae7108ad8a94f12c44aa54978962067c0385431936a18644d151dd863650c48ee8012a8db17aca245465863650c2a2fc7e113ca4194a19c3ed0ae94de61108348a5a70fe41fb8cc0a5074a6496952658132026c20f5051802641428dbd1b71dbe4de2917c0db03c946de1d683ab02c63df2882c7ed2209406e07581189efb0a440384cbd807600e43814bad97164b422bacb47236d06f60de82a3831e07aa094c12916862ce408982a30de22bac1088b4b04df2eb469541298aea044c151812928ae1bc41378b3515ce1dc465e8219043a2be44c8926d1716154c2588809100601c441f819d032636cc8ae85fb13e62c24329867b19ca53fc58b4cbd95a62b9c14dcf7d1b6509be089857502521bc4108945705461c6c39c824704320874137826d24da2e2c258880900e20ed40ce819903264574675926d096e0a6c65e87b70fda25a491793d485371d9c3a7835924ca0a6c3e489ef011a272c5028cad1a5652fa65ec815102e194c1f285fb0aa627ba094ccbd16760a8c5738b3528e64f9438d83eb1b6627cc4f889f9132e23f4430812914922a7c5358a31061241841db8f79071a0b340fd827b04562be4604875908c205127f5cb8b1011335e6d98ada997b1c6c66e89f30e720a8c9f28b8928ee4e1436e9443250651cc2ba81130e3632f441f8803286a2e2a65ec5cf0d4e335c0dc8e4d133230ac37f87010076118416990e50ce9213604786811a6515d64268b4505462bac3f38b43167229cc51c8aa702261c6ca1783091fd62d2c4e589d1139231c447e89990ec638843b0886d28ae406c2ba87670eea1dcc3a78279294e4e9c0d8817f16ed15d666f8afd16722c6c2ba8cbd13993fae426942f0a96044ca2b901c9c1f188c3108d26909b213457c8b350ee20a8c5738b4127b2044c38d94331c1e2c5c231945f13e627c4672899718e223f461587050dc208847f583e5069e518e07589cca40b1d8c3b086f116ea086410e8177240a49b2a19c3531b66485c4f84e0f8a962134a1982a31682044ca2f89f118e23a3430194571c1e05f4258950b19823ee48378a0513dd517e42682a315ce547c59a5433909a4efa7f5cae716822a7c51893bf1d1a1d8c39d93c5274e13540bf82790e9e1d4c43a84b711d61e841618284989f03dc01f4c398dbe1bfa426c71b0f8e0a8c6278739109a091c9ec81130e36517c7f583e5187250cc3e085510aa648d401f943d84321bc261cc9c9184229bc5518b3715f62c643b891c918713fae1848feaa867044c1518c4f0e7221344e48c211e920f944e58c710ca650f471092170c060d4c37885f90bf6086410e84b1286627baa2fd3d90a961f0c18383eb1fd5485e6569216909b091c9ec81130e362b643e38ae30ee229fc52589d1139226646108817102a06e4a2f8add08c630ac33887050dc20b4c426545f8a961f0c18a8317287a25a2a19c16100e13fae4e48c21102e3fac64e83c31fbd313e151943906b251cc38d8c4e9e872e0c94c8f42a42f2d445ed4fdf91fe) (ReplayFast.packedGroup 6 0x135c073543fa87e2c543dc9262ab97265c6728b0315fe197c8645583a87a1f4441682c11052560c7c582eb1c9d35c6036806f096218b43cd8d70ab930d6c88c54b39afa332ca5955c78b6650f2ae2d13920a9570e2e18c8eab83080c0204ce988c633a237bc6f7159150f62a5943d0b5156e62a2862b0b7a04842bc55b5a24a1644110895f06920c1c4a355b38b6e152c653943d8b4e029493c42c190520b0441650ed88c6418a160d27d1ed903f607e90ed16760b049de52798bf249e430042c181fa43b459d811302521c6c6628b2d0e72091c57c95b3264256c4584943d20ce49f43ce8f6d05ca0b7c41693e31716200410e82c0a0cf148459a87690dba2a7c5358a31162e37c4231852f1336265c67b837f1c5a26c4330865d09261ec43ac82b11d4a0bd483386baa87b50f4a0755b381fa04a48768cc5165a1ce457c8521048e2cd459d876915ce1fc454f8a310e364714ad995b5162e37c423189951336265c47e837f1c5a26c4249875905623a9435d86030bf620240a183b5278156ce07e8af921da2b9c59d87f1166a1c6c296854b162e118cac7c30920c5543658b852f166a1fc436e8a9f14d628c418483552572418c45b83e908ce23bc43c90071f46533e3ac8d26a5730c247bc88610f7d43b608980fd21da4ae439c534181f60d4295cc6f1286a08645c592f5132249b42a984b1275143b608980fd02524ae43e085510aa62644a6790ed0f221e4c66084030de2080c1a4934106a1533e07e92b90aa2154c4c8811328794ae609480fd022643b43c887931982362495c50ed81fa04a4ad490ec9b1702a429783bd0fce1ffc4ef830901ba22dc3708d8aa96b2e2c2f5935ca71b4894a5a85faa1db27b49a1958f10610a161928b1681fb03f487681132a1a0a14a07829f17161544add806d2b7a4f4c2fe429f84361bc2142c1292a1a20c41f2854501fa43b42a581130e361f1c4e589c913aa32b44308285053e20241da95b92692533a14fc5530aa22e2c378821104364fa49e7808726e90a16a86812901fa43b42a5871b0f8e272c656883107ca1f0408982472b660a14ad695bb028634ac036806b1a66084404893e9053e4e32a86d50d0e71533e5678ad10dba2b1c56494cf15a156fe17e953aaaa72b8456d900d1559543609480fd21da554c99095bf100617ec2fc88230a124f8ca869480ab7f56cc07e55bd8a1212f2addc8090de256de15f83daaaa756dc2fd812921da17e4aa9956706fa1f0c72d8fad00da12f2adcd3491585337659581e315750abe5718ad915ca44d456e42858f8e33744e595ad11fe244c656830906b20edc69590612a760abc1c587f103ea0b1410b828511c62312adbc0fd21da04a431d86392aa6559c6ae816d27b956d6ada93e38bf617e49f18fa6ab6b1ce4ad9cb8b022650d2ad8c6352af5503e2a9855127d2503aa86d50d101156be8c98e32aacf10044185553880620c20b6c08f003612cc0b68600a1db43b439c53a9901217ec15f819300e14dd66959266a1db03f438d8113286a1bc45c592f50422086440487c707b6272c0c98cad0bf6154c6958968998b18bc61e4c998a3213d43584301820a436a07ec0fd0e710a2e8898ad0831f0c2463888fd28b20c0464c40fd8252044c07e818f05164c84876876714b21c6c9ba8a3514de2a8c59b8ae915f62cf45858cc50dba3ffc58c89cb13a227242a5927d133e26647b687591be6116422e85af24f64f4424b85fb0e9243e43ad828102ee554a9bad375275154f628685090886022a9d4c18f022656b438d86f1042209bc3e35375831e0a2c990811301fa43b48d18c9f077a1d5cab35321811e02343ce428b831e03f4094871b05162cdc59e87690dba2bec5748a59105220c41f28cc51ffe2c644e589d10a9623f44cc86ff08b24ea4365953d0bf543b6315957a8517044c0948831051643b42a8855326e943b60e3811301fa17eca1a9144851704a4990818f014256bc3e0828b05c643b49e7428b8aa2005414555af82524c840c7871b08020f9452c95af24cd4c860948113031e1c6c990943d27d14c86047809107ca29643e18fad06864c84ad695af99ba0ef447f89e50ffe0c049e255ad95c62b6456e8cc515c956ae36585f8a1bb22f40f2418f831e1ce2436c3e52691063e07e8113025250d48a292252b5a063cad587931eba1e6c2a9943d13511e6e8a290dd0bf1063e09480fd022650d48a292252b5a1c6c0c787c10aa61e6c3c9886d26eb50f4043486d9cc2499c3e389cb21b64dd490b479b8252044cad541e983d21b4a0c7c12901fa044ca1a91450f3656b42fc84b121ba039c038818f2b561e4c730882321b621b41a755ad822602443c895908f37044c3cd8738a4fb143493e55199eda4ba2a67c52f2a91506630085f9032a506207ed5af01fa533c7b692e90251533e07e8a592b5e04a438d850d0a1249eca8c87c7139627446388999289a56b4a675519ab5e1434094850924f6023c07e81130e3655ec30187c72a2b272c4e88c7113325452a65c40325d148163e19339239b489418192f49b134bd437882c785722db207ec12902261ce43cd871b0f8e272466f89d1133256bc3c987910ece50d407e847d13860b1c58c8b371eba2bec4e684032672532a163c11302521e443c987390f3650d407e847d13861c6c3e389cb18e21d9c16395710de2)) (q (ReplayFast.packedGroup 6 0x3f41de82a30f22426499791ff279a0c24aef89b485470ef47b685030a1238449cc82a30c06551a151c6d7054617f29abcaff15ba28745458a571636459c559509f8dd61bb4a14909ea2cf0facad94c2f985e2ba41db830916162c642978b37165e03f47908afb08c6148438f930b26ae180c91286ed0422459c48990991352570418a821906922b541f28f78a2cf23cc72a916706614d5e38f80fd1f5e4d5aa59c7670f613a061db83090a5e078c06d83571d86344c81083e907ce23bc47b8cad19be38b44888e8108422d8c17d8fe0a6af534c6be4c2f81fa30bc582938916263ebca594c2f81fa4d5c6178ad8a6af03f4af587e726ae2c44a988af30a5e118c38f90632bd22caa6c5c4630a5e1f9c68a8e6b13ca112c2238e6719ca359c6c58590abbf0d5c7d79118a6af57ac3f386191a2a279473380fd26ae01a4af7852d0aa61544aef801f0dda0d5410c8ac8abdf1f0c8e68315062e007a9abc7e70c3234544f292b70a5e0c2445c86dd15ee3e849ab4c2f8e3e3ebc61755ed91c226e2aefc7e72bbd57ae07e8e112bd31bb437595e7a8525796a6088590ea54d5e38f84630fce4d5c68a4ff1aa620ef45128a5f15263fc459855e3a11a3e4466655e19c2247343e18315062e26d2aefcb611d7239ae7358d14abbb4fe43754f1da64220c478e86eaabb71f0caecc2070dd956ce1de83092b653fc61f595b297eb0f145fa838e9e432cbc5748ff1076e0c241a981e301b60cb4656836b12223c8456a55b5973e2ab29e4cae3160a2ca49e48ab8ab03152cac08e4e864b0c944f955b386ae036c747ce8f20c9566e29795839e923cb44f8523f8b7648faab8cdbd0b15519e56093c986122e7a665cd15049f332c6fc40fd849e03f49e48d4701fa4f241278833100a044cacd543795ba2bfc5888ec3156550b65888c31156d502e5638acd1d862aaa881c82d08060bac1f291fb0f224cbc9e69103002647fc76189b4a79303f41278031049e03f40898f7f287a1f44402959b100549ae081919e9eff1cdc38d8f7f249f501c3b8800915ba2b0c56c8ae108c6197c29082fd203b42fc4d687b09eff0024571424f81fa093c59b8f7f02261cdc89c880e9eff093c59b8ae301fa407418483c302261cdc7bf9583159e2c4c1aa924f1e020f94378821105fa32ca927cb050a5e2cdc1e18309152e298c51493891c4240844f280d501ba399c479924f1af940761278b3915c603f4714c73704f9093e07e8113203a573c2a2824f2b061cdc38d8e2915d22bec56a8b19165e148423183b705fa48142e085790afe4a64070926b289a2cf44cb876913621ec2935cd890de2086c4d44e2981fa044c80e824f0e6e44e452c8c9f25f20f0c18480fd0a8a49ac1f2882d0fa215e42bf8603019e34544f288f31c5149ae0c789111ef13dbe7b78d14a27315146c487c3062a0c5c99c896b12d255ec1aa860316a22d8280ec0fd049e560c39b8113203a20dcae1913915d22c2c57d8ad5163246841848a59076e4f2289cc83710521d9c78083e524d6296464f871b1c220c24a0586f7158a2b2489c8ad0a8170f0c18492b70a5e4f2457b86dd25714f2638d852f2b8a118c8318abaa4d720dc4148f0108062dfc175879123f6270c97693cd2b2e004c8ff8309136a25f4ae2896aa03b093cac1871b203a2ba45858afb16320c24297846324d64c2e52c9063167949ae38d80fd049e560c80e8afb0e6e2b5458c846315d20edc90293c92341481617e8b2f157e4c2c89dd13b1381468641487912b09407607e824f0e6e407456d8ac315c21d5c17e83cd15ca47ec9e48aad1bf246844e051fb905a20a47c1926aa03b03f439b824f2b061f9c18491fb203a28345238a7b158e1bdc5628ac9159a118c30c918113ca399c67288b91ace217caec51fb86120f0c70894370eae4adc1a9836d2a3630c455d501d81fa1cdc12795830612044c80e93c90fa6502c3c988230f22321c9fd847d240a04044e191fb007e506e10186f0a81720c477e840108064cbc9e691ff002650b44d153c981fa1f4439b836d27921e4c4118791190e03ec9fd53c981fa0db439b8a1710623bf4200840321b6004c9dc501d905a20a47c183e508061e447bc932f233655c2127c0fd0226093c2a5901d0b662f042bf80bb14764cb280ec24f0a9603f439b95b3203a0014a0591cd0f860c5418b8968a03b50bc8e6901c849f03f439b8113049e1514ae793c9280e3624a3387c2849f03f439b941d01fa044c12751398dba409a127c7372bb628ac38d9415283614bcada824f142229fc5758a4b15862b643b8893b06aa0f3481387630ec21bc4a2f821111e6443a127c52f0e6e285c1e1827d22722bf456b85c306da118c1aa82fd242e24444af8421049e1642adac52f14561eec1848a1114fe2bac5258ac315b21dc449d835518561d8c3b0899728bd44e61e1827d28c22bf456b9139158150eea1d8492a04f409c6154f4d860e1eec74883e51e9a56d2aedd4070012506c57093ab0cbe3742ac1c54b2b0603f2aecc5910dbe362aaebc771168952e604794b8abab2cbc55f95d3a8f63b0aad0d5a1157d5746a398769167d573e2a2862b0b7a15e2ae6c1951cb550de50b875714b22bdc5838b151cf6546c595852f08c650dc7d089e513d2399c6728e2d1ace164435d80cf01d6074c09b8cdca247448c37f44d789fa) (q (ReplayFast.packedGroup 6 0x13e48f28707015e52940fd94f89b870c24297894712be34746e1497b8fce388426a830912f606ccaf7c3e920c1370e184852f128e257c3df8903116e25445c8900908ca02bc22690610ac60fa46e1497b8cee25ec4bf8b7500ba0f9c1e2535785462cd49ab86dd06722ceaae8c0dd0c361582a69c0dd0ac14d5e1518b2d162e2c242978ae72bc20a8c57380fd168257a49ab43c78ec60f1a0b9c01902e52fb641c8beca4d700649354269863609a29fbc63527ed3a9604c8ea4a5e3100497852e3839e4b8a96cc53125b102e618680b8a63f0c5c98f5257862e495a79bcd431e6d52763c591df199220a434c949ca9631e2c41b88290d1220ac0e7949d9f720f82a1bc7e129a538ce01c8e32a8670264a1b520d8fc250ca7cec7ef1f390f1e3f383c6a3bb05ac8ee4c1b86c6306a83dc6dd20f5389e01d8e2682e748340b94c8186b632026ddc6711b753ece2338fb2a4d70c5c935548b811a52c29fbd48b1c554cf62a193f69d4b008c75252f18f2e4bc2652c72f19494b8e046933ca407067c9714e358d2e38d28ddc61b240515de39391ba84531b8411441c38aee070a9b4c55129394c5636e9368987f1fac61f413ba62a04ea96cc7e525b135e63028d78a4f71a3c93d527787f649da05cc53501713e6679b8f98aafb1e4cabe54ad8dea5742a52c30929494f662d894ac85570aac91253c58fce4f127b5c68b1ed54cde3429336a02f090c80b4e2b8c6a38aa92ec09124b94c1640693d8a403209c98245a18b4248028f9c43923e557ae5ba8d2716c608a442255e1861218643f3912b1c415776269844cabab1ab420f55af87d2076c64b55819f7e2d2aab8c09901361082aaecb4d13aa21844e8899913960d641db8a53150e28645828b0727661fc46f98b7308ce56baa99c0dd0c364082a1bc1db0d5a55c2a18c66127c7076c35a42298eea08a438053c98eea464c380539b8ee62d8a9abc2a327360d545699357043208745c588091cfe0f6c0c98d3327d217ea9cdc2a316122c5c2978b3b166a1b74aa488ef076e2624108935781fa1bb2961c3ed0f0e2072809ca3114d62cd45848b2d162e2d0c8d5852f06120edc3f683eb1e9227cc4f889f719ca22e447e8e2d04921b7c37093c1191602bc81a8f2a9fcb197c7574fbf939632b47db4fad815653e278ecfbf157d28eea218af31d862aba151c2a3067303f4af443258fda0c2419242a39f5a0a8c2dd943c85473c7419c82a310723eb4084836d01fa4674a398a3b27ca404c7f28ae2a0273eb41b682a301fa0ce441c8f1d02124674a398a3b27ca3f945708add15ca4e6c56c4fe580123f946aa90129fcb0fac6d98fe520c135563e085530aa21bb4ae082191aa9467658d8b3914e62a9c59f8b3115fa1da436e871f08c62a542908f5f2246265c32e866113620e0c17e82f51d3d3eb651d82a31f5a152c9f14fad85460ce441c8f1d27ca3eb48ce8ae315c22b749d6865f239b32e456c519d86720a8c41c8f1d147603f484c800906d64b0c2fc87c3062a57727d6cf1d05460ce441c8faca2072b8c5708add275a4d5a51dc33905462e2c41c8f1d01fa440c51d8ee700122b8ca33924ea2070ce41518b8b10723c7407e86ed042208740048ae315b62b845568ac303c6036c17e872115b246741264fad961a3c84575432587d636cc19294369e432c6c51c8a73154e2b047408b3086730ce41514f1d854620cc19cc0fd0671356e196954911dd29061db954911de344a19cd55d10a10b06454815685470a8c07e82c10b6e1f7c2a583390b510b0652082a318de0b043ea943c98df3c8458542c185820a8c07e87d90b7629041a9854b1ab647343e186ed18de0844103896928622d82160c2a301fa1f642dd882922060b026adcf1d27923eb456d8b0315622c1c1de83eb03c6356a78ecf1d1619519e38f8ff18e422b12637c54b0192031463791d294830a8c07e87df0b76578452095e91e3a3eb4aea8ae89f5b4f247d68ae11fe22ada7d6cf1d0c32539c4f289eb1cce2184a99877b2a4637e45564f1d968a2baca338b309483578415180fd0fbe16ec027854b14822ba459b8b2f157e2bec1db83091d86036c0f185210e3e344c1f288f511ee20c47268ca30ece49f47d687b119fe3c741778ad51cc209d2520c2a301fa57843ef85bb1f5a327c1de8a4106122794af788f32bd53eb6151854b239a42643e1831513de3eb40449580abdf0c245cf9398abd7344c55b55e196160a8c2a595e09a9f14ec6a755cb8ee21c7cae555df89c21baaad9c77b231a27c4613535795ca197c6b74c2f9a021baa151c2a3166e2c2c5748c2f01fa0c241db93af157e344c47a88ef133230849ab951f16894d5e41b91a1289947ee8c18f0c8aeb148c3d842a3985e03f41518a2b275e4d5c8fd8aad142229fc5718adb14962bac1ab83cd2a8e27944f99065227e1d8c8e483ed0c4215d2aa3c0db1cce23cc6448eb90665534e1e6832d11de23cc3b0876312e2517a8fdc3bd054603f461793af26ae47ec84c93af0612534c13e836b25861f7c3ed87c30d960c5491289b52bbe25caa69c309161a577c56053af8b8642ca8fdc3bd1c224ebc184880f285e09f4a39836b1b661f7c4f989f10b8623cc8c68d1315750a8e617883701fa1f6c3ec8f0110520bac20185c306a647ec15192ed0f224ada8fdd1fb193d0a8e201882905d6) (ReplayFast.packedGroup 6 0x7fc33f867d0d02194c2998add275a499c5758adb0b9e00c41618a7f1422292c574930515b2118ca7f8e391f66257c672830b061a30b44f9885f10323abc1f7805d16c6250c42384a5088e10d2299c1ff006214ca504c839100514ce38381ff0cfe194c18486a70b9e0c945048a8b1636287452b8b190fda44841f583b70c42188c7a489f313e223cc45c88fd0a6a14cc2ac83c5071a0cc443881f510952fd66898ac0941314bc1848fdf0fce230c4a3891d13e253fc7a48afc864b0c245438a19161a2c2c1db87ed22420fac7a484d513e223f45fa41ff8e0e194c2e783250f661ee43dd8a0914c62ca45828a2916262b8c64583b71b162ce49c28f49237627cc4f88ce511fa09242c5838f071a10c481a80af03fe3caa6c5cae3152e28a45828b2914c61eec32986930d2a20cc3528e8115723e0caf98b33159e2bd437186e51e360d541db9021182203544c2898d108e3394430889520123fa40794c8b94122c4c5828653166e2ca47288ae298df1ee43d98f8d168928ce22680ed1e61282650487b90f66194c5198add239a2baa519ca090d3e1b74519800918de2c5439b86ed10b21d3a637ca0900121ecc3dc86dd0e6e57a49318b3e94131a5434986dd0ca6322c50488331b1631bc5728f8324cd362e58a8f8325d931be36e88331bda362c6374ded9cd6550a6c5c8330dba362caf98f8315ee3e84568946708c60bf480e84011bd9362eafc94e098df20cc36e8c6f1b1639ae7c18b2a9b171b747c18abb14ce28b454d8e8098df004c00b9543002a47fc01e803300423a02504cc8b0d2a1a4c3298a0926ae2b72504ca090f761ee46c58c6f2615362e2e78e5114be28945498af30366188c6c54e518f721ecc30c8d151cd642bc4f280291cce3394713858a99171a5434987b90ca64ecc639879315fe502457694df08c61c7c4b18cd909161114a4f94b717510c96383832516262c142978ae30ca6322cac18b389ba327c47a44c8b96261a5434986a505862b8c582852f152e28a45948a630ca6578459b88331d022ae4af98af5159e322c599879310563c0c4014c8b86aa46ec184852f0fe255245c892b9130223bc22f83e91f9e3e8c5134c738026005caf84a0996224ceca559574864b1c1c3298dd1064a2b749d68a0918e62bac7bf95e915b24f9465c4c7395d2194c34986951066499c7948f8329261c6c63982ae94132b8456d86531ba22ba49d68aad19e2180c5048a3319162b0c390924e99172bac34f836b2ab2322c93384050a0e17fc219834b060e1d348814c8b839e073483e834b060e4ce425c910294132b8456d93ad0ca62ab467884178c06351a192c7071d6a0c243298a09064a2bbc5458b1b143a295c588871f0a421dc43f68f492b060edc1f58f7f13e627d44fb85332bd223cc4cb8e4d1c5a50fc72887010eb20ac464586b9082e46544814325864a04242979583233a3dfcaf443259e421dc41924a098e0e3ad41848dd10ca61a4c34a8a092a2e2c6458892ed10660edcaf98aef1592519c29082fd06aa10047c1882b162a1d9c3f892610f6226c447988b90ab20cb2a8bc52f06120db498588331e5257cc38d951708c653fc67b89670ece218441583e508023de482855178a5e53842008f8310562bdc73095f4a61711f47ae8afb29221004231871f12be258c837930b18e23364a8b9099088a270cab955f99e36372aafac34f0fe203ac4a3895f201153860098017002a25f2504c7071ba21a543498eb50612194cafa8833100a0ed45048b111566078c1ab8d13195a538448894f6941320cc18494e114120d5cafbcf1b186128262978309156e290c50491ff155657dc8dd82c30e420bf43f887692a924ae44d688ef07d21ec45548a70abef47fc7c18abaabeb2cbc51a8aa3163229bc7408abe9d6b194c75a8b0d1e9227ccae5d5cb15d93ad66e88b0b15fe194c4198eb528122bb4231871f2be62b1c17e8f29022640743b387691056564c58355f386de334aaf8c01513693ad641983b716062ac40f194e129de3ad448b54ed8ed22c1aa70c36b0b8e1f727efcb192b362d1275ac8031c5a3ad26e8c6530fee3f7c56e93ab1ba14d5e9d586531ba13f7e3fb86531fbe4d5c99d94ed162252ae4f493979c5a304457753578fce0c243fb852f116e251c4ef895f29fe52aa7efc7e70612194c57f8b031c22502457690af08c6180c5c8852d0f86426418a94e91369370e00a8315279a538268cc53908ca2e42631cfaf19111c1e9ab82a3166a03f4383862f18c61b7459d86ed1012489461e8e7f283e4ea410c939698c74d5c383862f05462b9c58b8b090a5e2cd461e8b431e5a1dc44bdc9f11b651c1e151870716820a8c59a8ae70fce4d5c3538b17161214bc5358a9f1462173c0d980dd0c4634645a341b38dc21b7c36e87630fce0edc18481b30c42240c4bd88ef07d6318a0d9c7e7076e0c242978d1513ca277c7338ce5180a2ebc42588ad11ce53e405781570366163a4bdc7e7076e0c24297890310aa349c47788f3115e238c4228c0519be2794a7c80af206a47944bd49039a4e21c442288c901aa0cb41988355042d1c1e1518b0915ce2d043f38309162e14bc4a3895f116a26643df8903116e277c45c83b726ae1a9c59a8a6b153e28c42e78e21168e13543ab8763277e2dd442a8d2710e2225445788e3124a3f7c6e1897b08ce)))) (q (q (ReplayFast.packedGroup 6 0x37481042238c4e0f2ca114085a22a0a7202dc7c503fe016c79090af146627944d889851c020214a33852f04460f3430c87ff28621ecc78190e3185619744ca899b185a0dfc64895d110be53cc5b842239cae2b52042c05b215e28cc4f289b1130a244c7008ff10f8a07fc04283cd0c321ffca1887b30f6e2b145cf8619079a1d843b190e50a5e3c0c1aa82fd2a6640843d88421004a03543568a7116ea349c67b93c910ce11944ce804b108a238411140859e422bea02dd0af1c0228cc4f989b1010a016a881cb45079a186418991990ffe2cfc3e1927312aa12dc2fb85f129050216a338521010a1ec47efc2fd15ad016e519805b13e63f7a798cb451e622b027efcafd126a2bea79cc3cd1ce5016e8578a3300b638023d7c9851226180c3578809076a1eba02dcff10fee27cc4d889851226016c50a8a4f158a2bf4557835505fa197c8f492c303c61ec48dd90c514e1016e872852f02122b1457e835505fa197c7f291e9102a4b0c8fe87b123761ecc3db85191e0601fc43c89a50eca016c55488d325713cc630c8b9f0f6e34525b8c52116e1021632f808521c53556189834896e336dc3d84a3394661c7c3908ac5239a28ce7008a33132e339472a88f31cce14bc5b88a2514be2a4c5988d55159a0d54579846329fe30ac8b88de70e0a19cc3dd8227155255526aac99719ca1f140ff8f3115e52dc64cb8e01146633943e281ff215e440c7ef8b7108c6273438280eb04423ce25b8d1030a5e33948698e67192257444cb8c391caa236c5628d552b1a0d5417e82250c2e498495c8b710ac530e62328c38a5732194693804b042a0982930c99711e6498422692b9124e0c3455480629aab265c56282251aa9440e2978ce521a6399c64889971142036c1ab81e31a464034644811f0c2e03b4930910329fe33fc32f8ad6a2074c2c1128f329fbf399c881852f19ca434c6488ac114ee2aac32f8fde9e63118c4e68f310e0935562978ce521a6399c648855f175e49846aa530b809a55ac2264a3788c628da6aac84512425772519c7c503fe3c847008d5514661c7c57d4a33965e4c2c56a8a33132e339418983fb06da0d2ca318afa9467265c1128a6f146a22847338abf2b4252ec06d81e3201a185c9308cff14654c2e4cb88a126160dbc57d84630e0a08846cb530b965e2afc80680eb06260fec1b5834a9aab1f140ff8f211c023554931c757165638e4ad48eb52a8535563e281ff24c61c6c6aa9466a4c7399c30c8baf0a5e339486991b11bf2220cae887c503fe265c857876124c2498c95c84630e0a08841b68d96a5733ccc1128ac4a4c7265c93088f3155629dc11288451e66349c61587bb15514986232842b0dfd493e39b8d54a39b1f140ff871b1aab0dac6aa50af8e6e1f140ff90af06de35566aa8dd2a15f1f1485781fea33b0f341ab9546a20718646fc8c8d15813cae34a83ff105938063e281ff160a440c4d889f3233a3804563872105fa50243d84e019606380449a8f2b161546763b88e019c022c32881c7c503fe2c1470095cb16193cae32f8ddf1e562c1a700cf211c0142be6e9836b2ab138065858757160e38e4ad48e011cd631ca809c5531ba53f7e17e872106aa46ec2978e6711e633944cb858b044a11947ef89f513ee27e47268e2d10c21ec48fe90130566431455483ed061a50ca809c8751a4e26944228765061a35ba7efc46723d24b0c40a8dbd16c61edc5d78aa91fc13f3e0ef86b49eff27cc4d889851efe1ae27e1cedf236e2e2c25894a720be007a7c6c1db0d713dfe40e84110f613ce6189836d06993cc60758221062635b2795c81d07ca0c4c1b58edf236e2f641a59221171612c482f803e9e4320cc3624f03807600dc01c9124991b44fc64689349d6b0ffc7354e399c720c6c0b591769cd705a4a418e51811a1a54ace839b89720e6a71cc793052e55f425c87549c030ff4ab74ded86260d2c7e183509b17205468cc76714c1322e04681690bf6180426d8f07060619441d8819f23ba280425e801d0539280625c8299010d230e3f387ed16891c1e6a6856080d330b40344533971617ea21ace01182107fe0d9870703fe19fc0948ae716122c5c2978b350ca610d436e95e9167510d6ac18b4283ff06cc59a81ff0dba2cec57387070b9e404c3498695086a36020ffc1b315ce1c1c2e790130d261a546c081ff0fe22cec21ac793293e10d20ffc1b316122c5c2978ae70e0e173c8098d810d2a1a4c18486531186247480480eb03fe2cec6e18435a13252dc97a899083ff194c5848b17166a2b9c596852f0612230c48e900901d62e442338463050a261468c8a9f146229ac7408abd058657845a0873b03fe3c6c412832515a61c84a86432586d24ca20ffcb2d14d62a7c58b8a010d6250c428f8f3883671c1c32981ff0cfe10d43d987bb03662b8c36f86e100622ba45758adb14fe28445258771102a27cc4f888f318e20f345a38d150ec6135448141b380621eec3d9867f0cfa1a0435386530b9e0c940d98a29152e1a9459c8b3705864e1489088190c42188c4f888fd078a4e9c43a88eb147906ce2e786530d4e19fc3dc87b30cfa1b740d9827d0e6e1baca1493f1162a32e457b41b3864a1ecc58d8a7314722a9c5a28afd29fe06cc4af8c71168d129647494fe886b1c1c0ff867f0ca610d45828b1315c6566c59c44358e0e) (ReplayFast.packedGroup 6 0x51bea37852500e2524e22b829ea8e31f04a46950106da10ca2c4c55127d21622a36c7c11762016c2fe91150766531c1498205041200546f686ed1aaa13f40838127226d518e4c5897d12de007c4c7846324171c7c6e343a980b6322c1d4914528da5124148920b010612dc25c874f28ca02243d043a980b62ec491283a928c617dca38546380b60ea49128bb1109a322c2fe84b717fd42168d2841a97ff1f0484283e50be20fdc5ff897d006626d44b7801f135200f44c78f4d23d6118c38f835306d60db41e690651d224144a9a8972a10b520c2c4c03f2a010ea69128bb1210a17ec04187c307521622426c05b1916213296bc39b02d25194a41808687370234047839a94030dbc751484d82d2023418983f91bda0ecc88a9465075a03ec8a292d71402213403683e2991720e4362459d811e322a02dc05b0b3a1a3ca1fc52b054550b606d8330a82f28b45338a9b16ed4f1e021803f0b5d3f0e07f836d1f863ea29cbc40527f54e26a628b36a6af552c1d853358c32093e127913ea4e7036c08f526ba292010a790c8c5042d28ee51d8ad88b3b016c93585bb0b3a49cc790854b266949ae2ce8a1724e63c8402d854b24d64cd6a0b93c70f860c1ca0a80092b694ca641e9260a4e71674939805b1e420a8c32993350b764ca299ac59d142e49cc79082a30ca6016c9359329a4c64ca459c8b0d16622b5c5608afd295a011c0f180db1cae26e44538355023d4ca6a0b947324c64f949f089f51c9a0024985cad91cae2b0a935c0ff06da3d6693593b88b3b0dac02d8f2105461a4434688630b7616740278737258608dc7ac834ea587027c13952739e42016c151868d2bd23a9c9f88113062a179c3788ba9057e2022931d467159e1cb457a43af853a0eba930c36b19a5442e300910b0bf5493e5958cdd1f421ae2815c31307ee40aa6e3cdc7153148ee40484e32555473610e86f299871ae46618eae996b32d480651c99012466625692aaa30f1bac4048451255545967738b8aa29310dc37550af8a96169c05285f8a0430b7c13a4ced81fe33b27f5c2bf1d753f0e050834c9e9b00fc020834c9e4314ac02d4f03896e4fa42ff4e6ba7622cba700ccdd2a59338e2978ce2991b38e400a93a11cd528ce34a959c8bd71bc4111c1210dd9016e3e281ff00b6088c7908b19256e38e42f583ff2b524bb22f5ce39235239ac976422380b62c4c3e281ff1636088c3b88b1915fe2c4499d913f13ca399c4ef8c210fc2295c5458a1d102a205c32986650cc60f941f6946516c62ebc5778dd30a5a15442af801f088e07c4423422380b61f140ff8b1314662c6c58885eb04462c5464682f507da471c4fa8e4d15de32ee38f9186991b2bfc64686630cca0c4c52b8a8b143a2d8c43d88971976399c4508997175e03d48068ab306da2bbc38f8a491532088422e8d55069a211c1fb83f921b607c46b4d3e91ba532ee3328a57143a244c4d8924f15920d5439082fd0f621d6c3568a71079653da646ceaf272e27da111c31317b2088c7e1920b171517ae58d8b1116262bfc52b8a8b143a1f140ff86030c2e186c1118b15191a199433186ab1b6e17ac5b183ed238e27e44308d69083917ae5458a1d0bd5323650e8a8b14ae2bfc588861b0c2e3abc6468cbb13ea3934577871f16e132ee0ed8eaf13ee38b435c852115dd323657787e90dba1c7c65d45eb8eb63f82111c31317b2202484c955b28e1016e02d87c503fe38041118f21166e203c71c85eb07fe56a435245eb9c7246a473586a484472ca429787c503fe2ce42f58223166e4e243f08d1513be30844b88ccd05ae3cfa111c76728e61d343a784b10522088a2f5cb39165217ac59b9389191917ae59c8f0306261e643e18bd9213251c42f584b125593c0e32f91bb152e298c514852f06263c0c59987e91bbe27cc4fb89f91cce339471688610492162c8fe80eb1fd640846db8f4d07da42bc6be8baf18223c8c5d5910386163cca857c313220642bc9678dd2a207180c8a450af86a60d541a68233159d40860ed86b91fe3148457a4feb88be2bd27a6d1bb26693c0e3e1874f05324b3a02dc7c503fe016c5198f4d0ee23c0c5984f4d8f8a07fc02d8a331c023d347f88fea9ceb027c86d8e749fe31f140ff86190a5e40847338e551bf22ebc7f887a32b193fc68108ce521a61dcc3ba8767215e3fc42c750af879a1acc0ed9431036a2634430923aa0431d9c4c287a50d623fc63298bb49fd71d9c3b48b3d062642645ec8a6113513d3670087c503fe016c5198f4c9e7f197c30c852f227e36944f289e91cce33947168baf21a60924a188f3f0d653d363ba87730ee220f4aeb8f4d1cce23cc6fc8ac10c322ebc8d8852f2ba22a9c5398a3915fa372c42f84472be619849458ad69e9b27948814a339e421d9ca56874d0e9e50a414882991751088e9558fea80b728cc4f989e51362244c700805b0f8a07fc1118b311e423c0e9318b2e84472a4c52f8a250f8a07fc5bd91e9102a205c8e4865307ca0fb45b1831304462cbca32913f168e180c26a8b75054a1d7ca068b2b13461f0c4aa85f72905088e8f487c503fe2dec8e48a5f1526205c1f68879129222ec5b1894f102a28942e787f7249e2b341aa872105fa1ec4267916508c6088c78183c907962dd2781c4211e0650b4ab287bb12a22f5ca614f038a5e04241b681e51e9a)) (q (ReplayFast.packedGroup 6 0x180c06794591ede27941848997055d450e4c985450b820db43ef81130af215fc0708dd301fa1a4c34a88250bce11f49fd8f67228550fe3498695104a4fec11b9484a6e71a4c34a80169ca3151471c80831ca256a47ae52cf8b822802961c1ed032e066c2be4e51811e3942810ce511ce93cae1f28eb29e034b0c7309020943f04843ef4993a4c2264c7c18a1f1e560fec8d48e74943f15144c98f831e9e350c50f92cf1e0220b441591a90ca61a543b392671eba1a9482891ff25da550c1de82fd0e42270448990eb29c14b3e7c192cf01fa516c3ed52cf88060f94349867f104e499c7ae954323fe422c184905712213fe623185212039287e34795c69327151450f8693105a20a428492cf143e1a4c6a18545105214242fc862b0c02050c301808f012220b45bf946b0ece0f9407e87db06d6498ca1c8ff915aa2bec597944d1326395a7fccff92789287e50f879d10521a5400b8013002a262c6e1cd4326e5287e89682eb105a1a3c50f85c11b8603843ec85450f86151423e81130af2179c7b388dd0111370e3ec8545024215fa50fc545011a0bac7309099105a1a3c50f8dc3069e02243ebc4530dd61f5c99654218a8a54248ae540d8d26331a9f4c013002a511a51bc721146d08e63c78238a62311dc9f6529b8dda1bac935c21f00de115a74dc23b06d63c9474d514990721f62699cad90e5a2b0a5ffd2f3087a4fb2519c7db0d821f7a328c6010bf206540b643af8546067c328808f0d2a0ffc0b48f2b26b23c0441983af063234cc1d643af82d20ffc34a808d011e28cc2a885fb1a660c0c1d7465185461cc43284a65803a005423b879714c919460cf86510d260a8c935914900260ff45ff526b863200549d08797253545260cf86510d260a8ca37914927d9323e1fe92b48ca3323c0cf82a325a21944398926a8ca30a8c0cf92d10032154c0b58bb1002618043ca84b7095224dc32852d187fa48ca935c2a324d6531c00a520595aa481457d526b833e0a8ca37901323ba48cc00b50138f2a11c43884c8f833e0a8ca5888370cfe3c046638c8b07fa4e847ae8017191d38360468087063602126b4c7e11c1a20525ffcf0517fd28be285850f0e21067e0cf82a31ad2404c517801d06321f0c75385f3262202340e794830f3e11dca064a2fa4d6404c0cf8dd30aa2152c6458a2ea4d735a40cf82a324d61f042a8854b0be64b44988808d039e0ecca4182090f3e44c2988c01505260ecc175847714c94b4693582a30e621672935c08305461cc46b4819f054649ac41e87c306364c4434892d0a6231a8c98d93ec810b02141d9526b854635a40cf868127da47749888f0517fe49aa988c6812a6e004ca374f0585c20b943894d69833e0a8c4248dd304824fa2426d4212289067e1518731109a0a8ca63819e909b35a40cfc2a30e623c14151854b109a00740cf847728c53c16041884d85461cc40cf82a30b3a518c426926a87371dac57b419f8546067c1cd8c8b0be24b5ca1f439b85461cc40cf8c8b05463c14151859d073640bc0434f05a3ba4c42426c16b109a2ec2699cf071a66360e0368f048ca30c0c328829d03420e520cfc19f0546360c39882a3298f3e548c454aba95617f2a62c5090a0a358aa55c3190c722e2c9559471851a0ec26c1cd69033d2136acc8d82833f21342f882a30e62067a134c7310545067ea38884d054647740cf946304d216762a8855328dd09a60b482a30b3a180421e8268833f05a41cd80870aa6067a8eed3ed01422dfc389419f854617ec3008f0709b612e4328946f033e0c6c9ab91dca8e3213415185f128e1524e175879ea8e3404ca388dd30f82154401f80410d8a1f4c1a65471a8de15443e183a50c02385c21e9462a8df01040218714a8db0b943cf5465802e00549e35311a8ca4b5c8f08017002a010c98854638e2a1c44174879ea87f29843c78014a6234c444f153778ed62c1a459c8b316614a6e389823f04124ddc94d540d8e32278c10493769e170dac78553ed8e2a3984388484d8a56213441e92d1854637163988dc5070d461e2a8801d244a510289bc477226e1bb2426c2a30e62461c8c492f3109a4b42979c5090a0a1c42968cbb10bf21544ae086eca3131c4c2868714a30f0a8c3989187109b21345c5518797621bb4375918727e644deae087149dc717f47718d328547016c89b867f23120a8a967d3ed0c0146261fd8f00a0570dac815513780b6066433d943e9ddf005c670c015191f004c9794bff863633825ecc43307650c163f0918883672ec41498289281a02220ccc7c503662f64182819897b32ffc02d8c8f03321a0433e8bd91ba615442a985a126d20f942f8946297ff016c0cc85c31402285c5ff4c8f9072557c4034bff8b861a0433e8c8f06da1b1c09f90db1ba60fdc83793ce97b3016c0cc86810cfa0c4c6e9909917b217cc5ff4b89a28a4b421d4d4492289066677783e500b606643018c8b07524e3c89b8b89285d44de4f989f1132e31c468a944c9ddf016c0cc9145109b50846e945898eae3bba0ccc3a91ba6162402d8c8b17620f94426855108f61f043cc85f10332058c2fb946e833317f4a1484fd0952524c03886eb0de244dc1028199076121362a8852d259e262c4be801f1352263ca5695b308c61c7c74845899ba60ea43cc884d0aa211ec5d8805b28da058c2fb858928e2) (q (ReplayFast.packedGroup 6 0x27b205ec545003e17e415580bd01fa1bac680843927b9179e38e82fe832301c440482bf0dd902f600f802d0a8a17ec2fc82ab176205a41be9057188e4df41be83ab255612a435292ed29c20054a93402d808200b44208545003e17e40488d01011a55ec1fe882c805b02442a2801f0bf2340404685fb22be38acabd8191017a00b4099808d01222ed47308d9688870d6482041258efa38ca00fc0410d1e0aac00f86030c6a04949df95151699049600f85e925321a4c09293a123ed0496155868f0d2611f400f85e71ece18d434a94131266004a00fc545055619fc00f8041024a044c2299363105e1a543498841088520beaed941288870324061925a824b15145ad915d0d1e010433f85450af2172c0708125003e0aac9df882f0dd61ce4098c4010649007e020868f0cfe007c9fb85cb02624d8c34a93e700821a3c33f801f27ee172c09893630a8a03243e142ff8e522bd2098d15d01ca56ea00fc2ab003e04c40898eab08a611549b1905f02c601c4a09827184361bb2098d15d0d1e010433f85450af2172c070801f0556020c098882f1b0104c62a2808322ba1a3c020867f0af2172c070813101ca04cc155869308fa1a541fe8089088612b4375884100e21ce4415821d05fe3984138482f8d2a1a4c34793730d4a20bc976401f8cfe294434782ab008215146a188250106273c2228eab08a6417c4c589a3003e26444be8c4112dd273e2a2915d0af2172c0708f432476415c04485f5010920bea9394e08e134d643c58fb90c6f100c1f043a5965e422c57442ab85560e9431b868f0e1218ac6e14709a6b215145b385fb1a16071c09091dc8c6f1e2c34792d11dfa2ef41f043a585561a3c2a283a50f2a1e5c31b882f0e1230bc37592790ae216a2384c2ab074a1a3c2a2870911bb4c642d7482f8a8a1f0c2fc85fb29522374064957b263645f231bc5450f861a3c041831b278e114c3758733105d0e9615586370d1e0e946ae8ea90a8a1a3c2fc85fb2286342c0e383e102424bca1d2c6370d1e01044f686350749063e347809108ea4bfc0c746378d1e1514a3e8c5327b2030c0e2847508e62e340218be527423aa21d2c5450d1e17ec2fc804125a22ec40b4837d278e43e400a879513d90aae2a28637055618ac33f8c5316ce48949ac81c708ee028454042ab8c6e273c6e18637074a273c9ac82ab0f1615145b38d0b08ee048438849cf8c6e15143e1878b0d261a544e789ef1bc211dc4f18121017e45726e1c78b1abb20a40208e508c6f15143e18d5d1b860e9461785f90c0218dc72d86eb08a64ce2617d2f3185d3d8e1ac90909abb370c1d280410a8a1c6c39987c3060e04848cc86030c6e4a6431986350c560a9489d931d0ece1e546ae81a50de208449df87c7139627444e98c71195a39347169459146a2a8c5378b2f16322bec59e8ad5182214843ac835d065e0cac32e87b1030e3d8a98ec04113d9466609085450f86370c1d280410bf60324685957b22ba15e4418815d0e1646642df802ca333172c099931ca28715142fc8091011a3404abd513b8f2e27b289cc8351a85370e6e189ef8dd6114c4f74dc38082194c33f871b1b86180c31a83a5277e40843e389cb18e25162810cb2f1b9e2bea6e1c6930d2a299481093730026262c6c486930d2a20846e150218f2e1a4c34a83a50a8a1f0c89c84772042278a89cc54508a6457483a843d2931408605f80c928410e961d2878b1c72362477e935907fe0f826c4c6930d2a0f82499c3fd126602221d2cd890082151481092d101061ccc3e1831b074a18d431589ed0f2a504c417c5450106114c00b83ff02d24fba1d2c5450f860c6c9688041288217ec8ae8579105e05a40b183a5005a005c41685bf108243e63e1905786322f1a810c5450d261a5453287c3063640849b98bc7288940862a287c30636010433f86950d26299452883fd256a0224728845310823d0e40491992475394631a88409b131514375845301061f0c18d946e97cb49e425e910b00da43e24f7c6930d2a4c424b9c7c30e62020c18d8972938f078420d4993887a1c42020c545008237d4398909912e7319ca3747d788024ad20c7c18f21fd0cd611d8272831f0df4a628b828083010434785451ba6571a020c99310661514020818f1ca237d484c89a908a636220c7c993106620dc0208b2f15f62cdc38f8b3d289a2f943b48997088a26c48a18e5715aa1cdc1b5943f1e8501064c98833106e15140c790211bea450c3e1909900820dac3e9833524c61f5c37591a901124ce44e3896b12e6268c22295970a420bf489d8fee8083450c027818f213215146fa89930082415c41288211bc227ba82bc99324c615143e18307213237d44199021106e44e4222845313de271c4b5897312d2268c1f288230a423fbc82b89308083264c39b943f1e86114c044804104e540861fd8e39010646a4810418f8a8a37d44c988331c5e29648a18837031e1a4c34a8825288e1f443ea93fb21321bac2298088a88f0f342a2946b079a151475187df24c6044ca2391cd86ae0d54555418f9c5e03f43758993106e450c717883314b252142a284450ae252bc1f2875716662cac5728b1515ee3e840c784630e3e24c42454f43a39a15147a1548581fa0f342a287df28d70d4c1b59263288e070c2be860328b227ac4308e018eae3802a23c5790afe) (ReplayFast.packedGroup 6 0x3d1a2f4cb0315fe2d24aae8ada8b8b0c1c1a842bd803e1a3c32985c50bd20af40ff85e72b5a1f1c4e889c913a633644cc8cdf1c5a544c5b4947506b20edc1848bbd0be642446fd8dcf0a42033c2ae85590d7212549e181d3008a2c4c55c8c1f201117ce57a86dd2b110af62f98bc317160af43cb9158857b1e5c09087330de20afc4df82bd100a2094a8e45f38be62f0e42087d694cb4fcc37545f38bd21a4c347869514ca4f3c3cb82430e3211dc21e801b27ce17fa2f4c6950d261a3c329801f07fa17cc41087971cc22f0c2f4880297873af49df93df06b20c4c1a88ff5256d17ce1fe85f3205e0ff441588410bd217cc62045e9971617a45e145f38f8217cc5e893ce9883210462085ff0f860c648e48088988321041cfc7c3073e20225decaff15da44d45824b6996522c0c57994ff16212d9e5ba83e720b52d6e961813894a3047453b49ef84660d422bdc57b0c01273e14e8a78847b100411e831506a127163c9956693471e9c4becae11a7a2ab24b7c401266120be05f8bc68f374ce41a8457b8a0a10f4885447ba64211ea23ec3fd2a8906ce0d9918485ab0ffc0b49114855747e4404404189a2132c358402d967a5524574401f88fa18ac155802d0af603f416a801f008215143cd847d003e00b42a2857b1ae218ac5b3804105aa314c9128cc10f2653aa23ec04105aa15ec155802d01fa007c2a2847d011a1e6c94c82710dd61bb4229821d1322091498f479ba44a17e42fd84b102ba059c0388271132111f600f95a9003e010416a82ab1982268c23e89c512fa0aac016857b01fa007c02082d519821e4c772854529d617ea2bdc2d5005a007c02092831c7256a44e783799d6a330216ac01f005a0b54315922518a60aac2a2857b01fa0de43cd816704e2021a1bcc2ab005a15ec07e801f0a8a0b543158b672272314c9e588570b7e20bc3c98f5d24ce47fc3768d1f06be08441bc89ca905f0b542a2802d0c5617e42bd8c532796215c2df9207055644e400f8b670962489435385570b9e20bc4b7871d0f8e272c4e889d318e232b466c8ca32b1a53ac93391ff0ec638841af8ef492df559c352482fa9d63d722bdc02d05aa007c315854516ce314c71c896e88f7071c41842d5905e00b400f82ab0a8a27bc07e847b0af61e4416a8e4e8ca3151480542d5820a0b54319cc610dd511ee155801f005a20bc4f7847b0c6611f42a28df5138a4cfa319c0fd0d4a5384aa192ed0e3a118c3e385211f6111ee016801f055615145b384b70ca218cc23d85271df115ee4f7857b008200b44f6457b855600b407e801f0a8a18d42bd8df5271927be00f802d2506273c41789ef0f223ad473a49ef8082007c016928313da273e31a8b6893470aac016801f1c7203f43c9808d008255dc2bd884092fb52dc94c482f80820aac016801f1c7203f43c9808d13da15ee2a286352b6211549d486ec844709e4a82402d80821a3c33f82ab0d2611f4329801f005a29ac54f8af91b022cb459a8b17058638e43c984630e3e14842bd848b088a088c4208f828af7148438f8463125e336466f90bf130e34742c987730d7214ec0d481e30d65088e31a854522be38ac4e194990b9612c407080e51fae0222016c0410cfe00b442082ab0d2a1a4c329801f0af620bc4d187230f8e272c638822312fa180c8108dcf29c9088e020802d0cfe0aac00f86930d2a21042bd882f13461c8c3e389cb195a3e0c9ba82110445268e7c194e092fb007c15586930d2a010433f802d108215ec2a2897d2b2620aa4bec7932afe499a417cf830d4915ee33f86950d261a3c3298e39191a4dccaa1801329c21a949768f5d007a0084019872308c63a541ac8b4d12a641042908dcf13a227244e980a9031218744cc8cdf217e38b42c5904f0ee61ae43dc81db0af500b631a802d1005048e0ce8190805b007c349869510421d3425c85450f86527c18b8bc6803f007c1558545005a18ac2fc80a527b200b489c8041277e00b489c81230d4e0aac2ab85cf27be20bc2df87572b5a4f7c5998a9b258e2d2c3b189cb13a654543b08cad194643c2417c5450c56215c0e185788af71d8caf541258dae16fc0de41238a8a010400f802d0c56314c2fc816906262ed41fd8509295239841a4948106a20dc409185bf0af500b60168041277e00b400f82ab0082151431a85fb0bf2029409290af0b5e16d40e280c3105e56c46fa93f8905f151431a85f90bf62ed4a54906d22bd049657c8b350e3e2cec3b48b2d0a421b7454f8a6b162e118c54a875b0eb2448c4cd899706fe38b44d8848b1976395c22282f51d4a457c35c904920da19840848e9e805b00b431a81250b0a4a641528603003e0aac40685cf105e50f452c85b518f62cdc51a8aa3165e2bec5748abf0e460edc18483591956078c6d8909113a6275406b8e2d10c21aec7f484eb0a3648b433c477f87f620b2092c02d0c6a20bc155860314b231ec52c8b37146a2a8c5978b1915f62cf457486dd0e462d3423189cb13a227544cc88611be21c0c3bf812492df05a473a482f808200b431a884107f6007c416437d8ffa106205ec271274900b601682ab0a8a007c2fc80a50bf602f42d781c521b60df49ee40bd8a8a007c2fc8041017a20bca5489ec905f0aac00f882f126703f4375482f817a01040168545003e17e42fd8bb102d20df4a0980150a12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc72b46f795a60d5484c840310621d9c37b872d15f126461db83090fe20f9c13f906b1ef11bde0d282fd076e0c245358a310dee244c48a88f31c9a3e8c53887b08def069417e8a6b146210844e081d3157a03ec74c81d11322057494082a514e21ec44d888f3104e0caa357c76f1eb511f67b88d710a1a32345c6437586b22f2400f87cb139627444e489d5185a32b47268cdf10c20dd45838a2d14ce2a6c5958b1515ca34ac297909d1d023fa455d83e115a23de47ee821307ce3674538902505150f867b8823b1ae24c9c5c64375803e2f2415e81b307c2023c0d28403191a20c43b3837508fa1f2c4ea886124ca272466f81a513a239344e58c2d0dee0bf48f78f7922261d6c20f818319222b8435686af03c6533c80484491e5d1bde3e589cb11fa2b0c3f883b720c2502c64b814301f6074c0e8447d8f96272466f8d3d13aa21844e88e4d139632b423e872b05fa444c3ad90e5099e1bdc1848bfb076e401c1f38dfb10aa108453892b08def2744726930b15c111f666f8d3d15862b3456486f7141a29ec18483b71d020f9c65a43758f96275443089d31c5a274472689cb195a28645298b0315b62b1c6c08375076e1cac17e8fdd22260f9c7b1842114e21ab482343e18f96275443083e109ca1e5441883e51ae236043e589c919be34f449989d510c249944e88e4d139623f4616847d05fa47bc7bc9349083e060c6488ae10792076c98587590ede2dda23ecac3159a1bdc506847c9b032b6c7bc8ac69ae308ec9a54d3d807600dc8d78a56996b552419686e30dca0354425884710f6225407991e488fb1fc49328309076e3fa4830953b2a92424405582f50dc61b945b2437585fa0f941f38375106210843b381e11a790f861f0876708f9323639991651dc60574629d0a703212f9601d80371b26295a5e4c2bd03662ed41fd83130f2a39d40b48bbf0766021495582052956136437849338e521cac56248b183c62aba349cbc90765197622f88b088fb3304aa1801729c24c447ff85210e6627448288e4d222506ce0d982bd003e411415141b38366197457382bd08fa2c5c2a5801f16122cb404680912ace10043c98e6124ae43fc299843d182e03ac07f8abd06120edc65a8d128cbb06cc23e852b162d06ce15e89c5036514ce0488be5047a02220d9c091011a0af40d985330a961004ab38e6124ae43fc6808c53126514ce0d9847d057a2b7429980fd2b022c4a299c08d01220b9e919879705ce1a4c89841b38a660ff415e8e3908fa02340488bb506261d9c73082e503660ecc6cb83b506a619743e589d113aa3934430852b058602340488a1d14ae2c54a4094f7159207840ed8d3c8cbb14ac588447d857a271415e847d18a60244a8c95668a670af41fe92e888fb314c15e865d01fa11f404680910f263b94a4f94b725ea53ac9e7853288fb007c2c28c530cba07fc15e80fd0d862d2c38e89cb195a32347d2847d01220af437984451a0203c430185f90f824f3ca6d883105ce0b8c1074d4f8a5e4f0a646c01f0b0a314c0ff8b4b13a2266438e82ae8d8703f457182ff1f7e1f1a32ec47d18a6023404882bd0d862cb459a91c31cc20b9432e89098e3e2be232ecb351c722cec3b48a9f14d60dcc2c282c3101a3234330865d00fe21e44848d4f15a60bf41aa8d71122226bc3d883f52ba935c6569835505fa1da454f8a3106e614bc4068c2d2ba20fd46cb8a7906e20ed495581090832130c48988db132e37c495c4d4f9676091c8338af8991b38e459d86dd0ed2438c57c46c398a6179c15e91c305ca1d9c23e8e390a5e314c3e389cb13a227246168e4d19be32448698c8d1a9e14bc3e389c919be434c4ea886113a239341fe8e3906e61614161808d012220348728d711656198432e807f12120c4c53c83f507660ed4a4086c29ae31f1c4e88e4d21ca266461c852f1392337c86989cb185a324416186dd1be22fac6ae866100ba2d8c49395dd01e21aa41588fe09abb1b74a614d4f952e2ccc59486610cba42746858af49a7b444c3ad8a709a171d645b84c8d88fa14bc3e389c919be0ff42c780eb011a02449b48dd288fb323400f8c53160a342c58441b3836611f45c54d0b803e38e4a948b06991b314c00f8b090b0a0af4ab387930bd1314e15e904497870ee45ba469380361c642f9c551087a43fa15ec6950d260af400a93730026010c2f9801f05461a3e39893ec8be70af434986950be61a946c0801526e6004c01e80210066550c34792ed003e31cc3298e7524ce1ace18491bb169a0d641db89cb1392274c4ea95af1bf630b46568cdf1c5a21841969009216e035423386b301e60f9c44a91831785209e10885ea8be70af434986952a8636049b986950d26004c00a809f00862a044c58e7524ce1fc400f8c730d1e4bb401e80210066436c3298d891042209c94393fb060e47b41a987c7253e0edc74089c90dc61b9484895af19be17ca620c0370d6508e639a8238857b0af471c87930d2a1a4ca4f94b725ea42640444c1f877a272c4e48c9d11fa337c6ea875f0eba349c62089470b160c441878c1e988322a43de853b1a9e0a04a82402d939627246389389005a2cac5729181167900b652c86dd005a310430c8d14988355245704c1f88ca21125e8cb290e462bca15ec2bd003e0a8c3cb873122b12f0e7f08b75229e1ac22f9d00901aa) (ReplayFast.packedGroup 6 0xaf60168835057a4efa181c54b005a19fc2fd857b0d96169a15ec2bd0a9600b441a808d012219fc200956724661d9c1749257060614cc87f85f31a020b9c016867f01fa2d344e58cad0de608443ab869285cf00b460b80eb23462ba455f8365076e0b9a181c02d106a007c15e867f080248ccab3876705ca29e41da82e91b2e0d4c189835101d60b9c8d18757160e2ccc5ab89cb18e232b43b18abb24362a6c51683530ec221c446483711bf6036c8d342e7805a468c00f8b0b167a2afc59b8b570dba1c744e589d3098e30b46518afb0006036c6a042bd803e00b441a82bd05ce07fc52c801f06061d5c5838a2d14ce2a6c5728b151cf62ccc2978c7b0e3a0c241ac929709aa188c84887630dbe1b84868430396162c6459e8ae91a9e2cda173c02d0cfe559c17482e50ece100415e8835062629e46cb835107660ed41a980eb0286522c9df801f05ce4adc00f8e11058614bc3e59161139627444e489d5185a266466f88611922203c80480b90eae2a6ca968ad10e3a06b41128dbc85cf2c2c5518b19146a2cf459b8ad50f961b7438e89d113922754263899919be218405c846708ca11f48048e0526910af6016808d012219fc96882e683671a5471d402d805a0af400f82a3060606cc77d861c86070af4016801f05460ebc3988c2f0d66152c3e185f90c020c0cae646b3805a1acc00f82a30e62404c8c486ed0f5f4264ae046b3803e00b4151873103661ebc18185510aa644da181c01f005a0a8c3598731185e0af42fc860106060574aef80708f5f005c98846c3887a11da359c2bd005a20cc41684030d66007c01682a3057a20cc663868e8d67007c01682bd106620b4151893708062e32282c8fd20c10e5697b91ca805b00b415e83950a0a1acc93e89ec831f023c2a58475031e12a493d46b38a5600b2282c395005a0af4295927d1dfa0af401683950a56152c6fa808f0366141467d9317095212cc5c14505857a00b41ca852b0a96023c28294188d2734ac572463795ea395c5674395805a152c0d982bd078e532c15e81b3005a18dc1ca869301fa007caf44693857a06cc30e8637857a00b40d9854b078e18dc330c54b0396071c2bd8c168c6f0af40d9802d0a960f1c754879d26324bdc60b8e9924ae4c6a1e3c01328c90e562a58bad05220f5c1ca8b6d078e3ab49e343c787fe4e8400b93c686731d8c70783c6805b00b4ad483388bd32c0c8458ab0867300b415e85e9003e06cc30e833884df2b8c1ac826f0f9518769ac878b0c6d092e912824b138517a601681b3057a17a42f6c3fb23524b5c73a45e9805a06cc15e83fb062646a476f91b71cea2e2c25881690bf911f659e871d276d0e060ab839281e317ec77187c102421a4c042402d81e20af400f802d08fa0dd40ff402d803e03c41c08a590bd200b499d8c7a805b00b45a6415988064cbc0098f4c805b0564297838108fa03c400f802c8bd32d34078801f02b211f458c83810a5e00b223ec0f103660af423e8841198e20b4997840319c111f607882bd108227b4663958482b303c41c08a59003e173c50c8a8714a62c0c57f8b0b160e2b6c0ac8b05276631ec30e861f06b20ef43e58c1f0ebe2d9c6924159803e06cc15e8841198e0564416438181e20af41bac3fb25d103c61ba80f1166a2424078801f03660dd40ff82bd176a0fec23e85030a120c4c5848b170a5e2cd459687c3281e52ac2f6923b088a0484376820315f20d44231852101d641e20acc40318e503c61ba82bd01e203f40ac8b132b022b721bdc183237d056600f837501e205642e782bd036603f433084e506f60e042f48ae515362d2c4e58c2d192227544308cad0e3a2f946958359076e1acc84e8fe904221bcc2228d310c2e1aac89745e98a5e4f0cad64381803e0dd407885e886f71c745818a2514be2b845958a1b0a5e1f1c3f886dd139627444ea8947133e26644308311061e2dcc61c88470022233c4a18d3704fe0dec1c09349045519863ce883108064f34997926718e6004c6a7898a82b30af436140f186ea0af400f8bb507f60c4c3b380f115fe2c4458a8b1316961c744e889d31332328c9db82211b2e0d44075900d15660da460d8ac881e3007c1ba81b3057a2ed43d780f10ece1c745a589d11c9a43944e58c2d0f3a1394284831302b22c1c5168a6706b2427433087c3281e52ac2f688092556130c5b88af682b3007c1ba81b307f60af45da87af01e21d9c38e8b4b13a226643ce84e50a120c4c1b985cf16e608846cb835106a603ac6678bc90cc21c745a589d113321b7465e8e4d0eb630e487289cb185a275484e87592bd6349c45481589793007c5a589d113321c745de47af81e22d2c4e889990e3a0af45da87671aba2caa078c1b3057a2ed43ce84e50a121d9c00f8b0516522ccc1ac866105fe03c2354c2b9053903c63e589cb185a42744e48cdf13a2393464e852f14c62a5c514875b1a161d645ba88711b6e225449287b10d52112469180f101e63704aee46a98d521eba330c7cb13aa21844e98e2d1392337c18983fb0cc2076ca1890090c0603ac0da93eb06a2106c1da820a88fb1e7423e8cc082b342740ac80b88def36dc20c447d87fe20c21bacbc9057a007c0d98375165a2c2458b8b3b15ce1fc423e8309076e2b4c1aa953313221bdc6608795238a3de457c8911122a1cb447e8e4d071a)) (q (ReplayFast.packedGroup 6 0x24968eb8b26920b03fc9dc41ef8c0615f42bc80e101ca1154229898f04e201c20dfc1bf03dd21b64978cdf23ad1fee63c824c8f3716f48a447098636415a37bd0110ac91ace22e846116c91a763058fce8d27420c5928b2f0c0a2c2a33fc825265519de41c80608cc30f34747461d8e6a1f6a2f6c7351d3512f697984bc8aeb07341bc4465961a35242b143798d3a007c3514303966a2dcc59d4129803e04a2163c2e7058e1582173c5310a5e2c3a163d0830c0a2c9215ec5030a1e1b62145c5470a92263a125c6a716362f346e541c78a622c9a0d9c7c12065063e1e682fd1b0a10620a6c357079a183c61840f19042208c0e840af8b4e16ac34b8699018a00fc86d8793142500b616392f4803f02bc016867f106e20a400f82a3281a14cca58803103663bbcac240af81e256a4057814d005a19fc0788829105a1e4cacf414d815e00b441a818f003e03c433f8709029a07fa0c7c0af01e238e41bc40af81e200b433f818f1f0a03c40c7802d0cfe37dc057802d0cfe152c76c857b078e072c0e3828a815f119412582e7005a19fc6fb801f0b9e3e0c0d982bd015e1a92173c02d0cfe4682145cc17014a1802125c4650515063e07895a901e2063c0a6c02d0cfe2714384854b029a04141e3418f805a19fc07888350516007c2e782bd031e092c057c30906b21c741738be5077a1f9c016867f138a1cec353880d0b9e2d5c4e589c913aa31c465688fd19be21847108763168e55c43019225060606940578a1d067222a4471909106560354aa7815729f102be6388763185a1f9c2978c91015d0c0e63887630e3a2f943f38013002a4bb4010852f015f02bc19c42e786b2007c5438a19005a1a9c2e78b57139631c46568e210ec62f7a125c02d0cfe271438486a7003e2c143528b130a5e2d3418481a5152e28a41de87e713962754638894710c21d8c3b08b4716ea21c445e88c904de0d648b581f9042e079412394fa831f173c00f802d0cfe20d414582bd138a1c2459b8b1916163d745a5934313a227244ea899919be218412587bb031d092e016801f106a2c2c38e8a6f1546092c16ac3e705ea54ea0c7c7670e3a2d2c4e889991872272c6568359031e0b52125c02d26861d9c20181a50a5e19fc353880d0b9e2fac38084c724a6088422c9009049603ac3cd42d594de28d455186e1076e0cac15a8694857b271438486a715b628445258a7f15d22b749d68ae324ce1c7415e81a526862d2c3b389cb13a227244ea8c2d1c9a266466f88610ec60d648a682d50f761d845f58c2b16ea36dc4a5857485ab1c745a589d1133230e43b189d510c2272466f89cb185a499c0d28a7f149628448a682d50f662fac3b087fb0ded0b565a589c919be499c0d2871d14fe292c508880d0ec22d7c69386e112f2211491895a6857b2d2c4e48cdf13a2266438e8a7f1496284440683e510621d9c3c99267034a0af43d98beb0e020b4c63f42bd96962744726871d0ec6272466f89cb18e21d845a38d2716ea24144bc894b07ea01f417a86770ae90a2e016867f1c7217b20a6c02d0cfe329c60b86cb244a11e2057c97911c622a447e89470dbe1b8442294f9015e40d40a695a4831f134c26a8c1881e303c430e8b3a82cf0c2468940f1805a19fc0b3818f051603c493e88288517059c15e82e7036621320c7c167005a19fc3bf416785aa0af4016867f01e2152c181814305ce063c572816708f60f1c93e8ea9169a0f944e588fd2789063e01683030a9619fc14541678a9600b433f818f02ce0f1a145c1690d660f1a078c02d003e0b543fb82bd0cfe1a9c40685cf01e229641738b07145a2a6c5728b151cf619845998b4b139627444e489d518e232b447e8e4d19be21845a3876106721d8c4388b75115225e4464894b10da139433b85230d262b441458f2b26911a4e57285cf048e1a4c484d54f042d21b63ce9343109b005c00980151315198633092c706c60f84568466195ca28b40168a9b003e2c1c73d87f714b219fc2e787cb0ec6272c4ea876118e232b447e8861168e0ce443888a911c6232434986612a9e1e5410b886d1061198673d8ae50fee29649f48693034a553c184832d1fee53e2078c2d501e219841738b3306b2007c5838b15005a2d2c4e48cdf13a226644e58cad0e3a2a6c51684e50cfe1a9c40685cf109a1edc3b18761237a40144388d27124a25e45da86770ece30e4226484d803e2c1c58a802d1696272466f89cb18e22a6c51684e50d4e20342e78b470ec61d84693897915ee19dea7f91f5036e19da330c0f10f2a00b433f8bb485cf1d5c16a40f1857a0b54777802d0cfe0ffc0b48dd3109a03c216ac2bd005a19fc16a82e70a963b644148661078e0fec93e42e785aa11949ef802d0cfe5034ac2882885ab0af4016867f106a2cf416a8b370dba1c743b493df060611ec7ae86b3098e116417346b3805a19fc1fd8bb50a1214349e894fc85ab00b441a82bd0cfe0b543598303031e3d740b3c661038a059c60b8e9926351ace016883515d22964184801f16162c6459e890915aa0d8c5378a351546007c58587cb253e272c37186e5195a1aca484c3e11e391ace3ad87590d2b0edc803890285ab0af401688350cfe0fec5da83130f2a3d740b482d5228a03c230ec46527790af6016867f057a17ce200882c8af7512c76c45338f2e20a2232ccc50059) (ReplayFast.packedGroup 6 0x47fc3298db09917028c9818e750aaa0f9405193031982436c00b8015013e004c4b4834f06a20da44a983b7191522160519303002a005c00988851cea25a2442c0a32606005c00a801312a61554660888513520f9486d809f076e0d3c1a8836919172f1c9b8488581464c0c00f8f3b0a6e0f9412385551982005c00a80130066436c04f87e5169a272c6568c8b12d20ef41a7835306d24dd44a991ff056a251c87a88851e1a1a92645c0a31cea4c0a5c4c7e5007a008468a8953079a18543098f1f0655028e00b80150026436c04f895901451a3e29b86691e2a162c21684a28147005c00a80130066008401e855519821a3c64e80a31eba0d6483240a3a1b6005c00a809f0026028c4acc3e507d625644b440a3802a004c00b868f1392308464595430086436c04f8cc522de213438c86a50ee2028c40b8db30ca61fac4b4890d062632ac76f9501171132ae317880d080a005400b80130086027c38c86a50ee2028c3298caa998b005400980170d1e27246108c8b2a86203486d809f0ece1e7c6d980a3102e25a432987eb062624341a8862f195749fc4044c8b8026005400b8c8b0ece010c04f87190ee21a92645cc8b014627cc64e868e8147203486d809f2a22028c40e4c8b802e005400986530cbe19646c44c358c0a14c461a496b802a005c009804321b614dc29892ed18b226d2455ccab01b6478a442c015002e004c021809f1c1522062aa8cc1002a005c0098043013e1c6c38e87150d491be604f8a811ddd1a3e2aa8b4d19811556347855526063314aa186f910723d7400a8013002e436c04f905104fa0bf41aa89690fc20c4c1a891eb07ca206e40b8f9122e91be640d92ed0aaa4c0c6629543002a004c00b90db013e1a3c8288dc323d60db48ff86f91b6625a4189835107ca46d440b890d0fc2322c4d446f986aa0bf44f989f91cce21847bd896906260d441f29175083226a41da880717da180c69189b48d1f15541b58dc28aab3314aa1881b25da005c00a8013003e20dc79d86f90b7a170c4da855523fe254c0a689a91a0e1a3c67f94e110364bb429b871f08c641ec42687370cee57a2347d4e110364bb429b80150026005c02190510e5a1a3c352846320f6213440287c311561d4a37cccc52a8620dc00b801500261be49fa896a8df3206c976801f1e7614dc6629543106e00540098017007a00840198cf90d4a1c8473a89690fe60c241aa95c329c247fc23180471b021be45c890270ca6561a282c7f302a2075c1f4866b01de141444246f986aa0edc39082fd0dbe1be46ea88771ab205440eb83e90cd603bc875888090ef0c2429b815301da034487a887711ed375623186670a2e40726c0c7210a6e36b446b88df17ae337c6ea870317e603b407786df1b013756651891d023a163c0e986532509373e8e086691ea9370629b87eb0cd232e267fccf90d493316a70881b25da33e4352871f19fe4c0c32f87711b0e30ac3d98cc499ff0054009801719f21a94290881b0d4e4bb400f8f3b0caa475c67289850d62180c4fe8d47135133e600b80150026010c347481ba1b6027c40d85b72a8616ec8ff8015002e004c6e089b519f23d341a7831307ca3b0c4b44cf9903616ec8ff8015002e004c6e089b501b616dcaa194e10a4200f4010836b20a2078c17e80470e5a33fc45188a11c9a336448989851cae124c4e08f170d72408c15b82d70796440240dc015002e004c6e089b50086436c52a85ad0f82206c34295431c6a39d47e183e512d23b0c8ff481b802e004c00a8a550a963cec98187eb23d6010c86d85ad0ca61f042968dc1136a027ca80834d1f860f941a9836b23fe206c82880db13e627e46e782fd1cce21843e9841922ea15841da8cf91351373e00b8013002a29542a58f3b0086436c2d686a10a5a37044da91491eba183c9214dc18b6637026e1c017002a004c7a68313272d37062a18a549b2718fc2be45398a721b8c4a34d89a5da24342a593c69b0b20f43ee4d818e0a1c0c3ba8fbc9a9f16fc8194d49961a18645a248878aae1a9c55781df003e20cc5788afb110e44743f28e6e947716940e693ec83bf2bf42ab86a7155e28ec0cf8af10a62052630281478cb233c208bc7ef008e14843028531182217646038985093612744508e55216224ac496889b0eb62dd40ef814901b2051c07a81169a831ef41af832c9a633dc4239823b0e6646246b8925728de0c5474c92550601349636886d91a03066c0f542db83421bc4270843905b601c267dca8f003e2a9a278c7e5001a02ac96c8c0709e2128a670cf3513ed33564368a368dfb0bf438f8521008e078c35d8985130e236c72a8e4d1b5a124c37e8cba996b1f843b8871f196a197c662c7b9197132d690e8c2a991b1d1423987311c4a080c131929a978716f442b464d80d619321ddc3bb178531fe5a28659164931ce92f874c8e7b1cf42ec4a6d94da2d1260fcb11163218245874c1b8aa2167460bc241141d2fee2a8855328de08d45074beb914e04725f2cb110a5e2c0a5efcd49003e2eb25e4ce9709212eb65d682e715fd2eb61738cd49707024c08f4b67a4e22d14aeb881492432484493887900c613dc1584a59a22a40041d64a138b66218a4f6c6591821263e3f487eb1641262e18c947092f316cc2a1902d178102ee2a1857f265a02ec00d8bc1203216aa4a1c8392b85))) (q (q (ReplayFast.packedGroup 6 0x2d743784f5d8d123d72808c72d1cad402e2e190a49ddb3bb44c05001906620b441593211fef143c1bc4ff5906e3b642db868508061f748a8833d16fe16b22e8ce3f03c6174435c4fe9906e16dc5768b0d1b822bfa661c65919853f5e41b87d899271cb41b082fd077a0fac6498c489f9f1e2c3a64253900a200c0d08071057e0b6c1294fc18ea657944df92ab1d0220227dfce571c2636ca7dec735247d3ec64018f85979e13848504f5d8d16004a7adc31b010d3d562858f4d839a004a145c01d141d07be6e98aea8247218c375845503de2d147a38635207a048c40441ef8dda08444318ad705162bac7a68ac106aa07bc5b04f4d95d60f0c376821110c62b5c57e830906b60cac47a8c79244d0a2e1458cf30a8a3d1e37586ed2bca26fc7a1d1f30a121d3a79acf1f0a8a0a2c795c2990dd62e148f989549e3f020c3e186eb0636114c0434f1da312299438a4f159dfa1f0a5c2cb850e9d3bf62a7854d010d3be61e6924a9deb0fdc8bd4ef388ea28bc9664eef811e5172771c2fd0e5a005a75bcb3115fa2ce49678b0d1d6b0a8c125c24b1d531814593496192c2475a74fc83d19a53a5e8b983ac910f2c9c560911d185a260c71f88869d1f0dbc2dd8ea29d030c4c39b86eb0f8610ec6824e758ee22fda737c31917a61f0a72dccc91c9e39461ff83fd0025393e664882d256a38ee34c80129c7338fc59840e38b7a36042be903301c6021a71ad2251762021a719c06d1b06476c1d64e25a71e4f825b3cb67166d384675b8a5898a315446284e0f85325532702c6df1f811b5ead68ae68af71a1400f8ab50c06183c55f883522a215ec40380130a064bbc36b4ddd84e602347804dd5a89e2d026e1c4731b13169c3418a3b8b5628ec2d34d81a4ea4b926abcac10ed62aea683ca2f27d9340632c8b0299ff1e343c7801299f3183c5874ce78e2254f4a31408ba6361c6404580a0998b1c4c8c4879e92d3154c2a880868b9b17342d4408b839e355a044c53712d1021e043808b0112004a660c5830b02150c2e5415d82ba17fa655cb0d0c1e2c9a645cb090c1e2c8a607d0e90b5d2f1e3348b2497131fb43f98b1b003e2c3a52acb19161e307c5598ac90fca34548cd8f3893fb41b42ff49bd9a021b424d4c5bf1b2525ae8da88e9238125a63348ce72369256648d89de92a735c4698823b1ee22dfc0e5834d08e64ce2486c81505ae2062442c537204d220600986891f0921363968c7919b236b477984908df3200c37586a589c221422fac36b15a115ce3d384208aab16dc8a4424d8806004a09bc3850ac104d655c8b291abe2bd204fcddd0dd5010e31a819e8057283c21f8714804319643584017849a3e7c7f740158cb23d22009c013002a005c021802b20a2008435280a3260604dc44089e30ece538409a89a9013e27447268e572a8630f441a863f078f3a0c3218c0f100904d601086a5002e028c9818013002a010c37c409f8aaa1f2c6604021802e005400990db013e00849818959002e004c00a8555198200ac82883630e4a008498187cf1392308437a90db238e213444287e10fd61fb44d4890d12d20c4c4a992ed0a96467c1e38a550ca620743b3953f0e9a12c42fa837125560ec409a8133052215ca4a9c02b20a21554660872500424c0c1b187cf139230844b595430cbe254a4dac0410abd25ae00a80170026008498188850fc226a43f5890d0fda25a41898555198200ac82883630e4a1f3c4e48c21238e213437a90db013e1e84655835092a71dc440e48858aaa3304015905106c6008465093028d2b1eec185830d1096356443d87870e01008673a8020807b1fbc4de4033906a0182010c015002e004c2aa8cc1005641443928885136a1f1c4e58cad185a007c79d8531007a008401989690fe60d8c9ba896b12a63e8c1098445128e157c36f860d0d2925ae2aa8cc10056414439287c7139632b45a89374910b22147ae8e750aaa33045a689cb003e3cec86d896b18764bb429b89fd0c26005c009801512d20ef42aa8cc1005641441b188fd195a31c400f8f3b0fca00f4010803326ea254c5c48fa3042646344a388e30dbe3d2ca7c49fd802e004c00a855519822d344e58c71297d25ae2aa8cc1169a272c638801f002e005400989fd297d221601590510aaa330439283630f9e272466f8017002a004ca708bc7003e3cec37a90db013e39d41a88969233e221441a88252a86475c97682551c9d221601590510aaa330439283630f9e272479b884d0dba0dc44b595488057005400b80130086027c70586a5110a04dc0519303002e005400989530aaa33043e589d510c2272c656918311fa007c79d824700661bd401585371cea25a49ba87f3076e41844a3832d01563c32015c1370aaa33043e589d31c5a005400b8013005626d405193030086436c97682551876393c62c954329c2194c6af91fe98171c8c605886e826f15541ac8cc08057028c9818015002e004c00f8f3b0056183c4d486052a86180c61e402b81464c0c00f8f3b0a6215546608885002e0054009802b21b639d44b4835912a60edc6fd8c450f9647fc06789d506d2218495d8136910b028c981801f1e7615546608017002a004c6458f5d169a272c6388885136a183c73a94be910b15546608c8b1eba028c981888525da007c00a80170026010c86d8c3b04aa3164aa189fd078e) (ReplayFast.packedGroup 6 0x4c1a987d3067a137c9ed82932235137e26f84fd958209f455644dfa82a507432794e713ca23cc37682111df106f62db87dd06d615342f485ad020a37340de81eba50a42c40f541bd8b6e1f741a982dd0a86152c2a687c109be1b4436a84fd0a4a140c0de92ef08ae201c1d6941d13c650543078ab50c9f183c5108a5b151e2c9c8b38ade89bf16dc3ee83530fb20b742a1854b0a9a1f046828ea903d61b6426f83c70c9d3aa63018645033606540d086d9057a0eb427e89e38e9a5074378821116c250e22f4c47909fe023c69242dd8a86152c77e852d05ba17a44f185b70d0a20a49e6850d1b99278e296854b0a860b742f489e307f63e5a734d08b1ef22aaa6e6ce690b59278e2a585430d2614b416e85e907f636fc66e88f313c533764c289e513f6248a2f4c833106e208c41286930bd226144f28923176a27ee4ff8d148bd320dc419869310460f9473389fb07f6330c66e8d1513d621846e685e915b537362af84452b2533763f28ab51a422c02661cabf1a422c2a52ec7ef164927ee1fd88f31066278ea1c83b71d7a0c2468989a1a7322afa491cabf165e38fc57d4709957e2cbc6788b0a8b3f527c77e42dd8a9e153416e86990d2e1684a8042dd8b3e150c2a587c1105a20c441988370d260b741a88349239603ac1a987d306d6498c38489a1110f1e443c980128e132afc5978b0b15f6036c44342dd905a150c2cf854b106e0b74419869310623bf43e082330e121e442868923069603ac4d08abf165e2b5457d86fd86ae1bf24d0ca4d1a2a279445087572a55248e3ea833f0b591c262a687c108f23984082914b0b59167e77e87c10e12393c87e859f2466004c12091ca8b3f153c2a6859f0d3220844f147099dfa1c24411882fa79a11d46b147099dfa33249e646efa2ba2c1a350cea916191a6e98486d4878f150c2a6869b10720f1c504469b8a86152c2a6852d0872051c34d88030c06341437882110e621c6c16e86a1156e2c0c5798acd01b631242b08c3711bd1a6e2a1854b0e621c6c21c81470fa60b7434d86a183be1a8430dcab10c362aea0efc1df15d91a860f194ad0a42005c5658ad719862b4200bc52105fa40444d888db1caa005a34dc5430a960b743e0852d156e2c0c5958a1b15e62cc456691050dba036c1ab831d07ca0d2c1a480eb04423a2c7ec8b72863b0bf41ab881713e627e446d88b910c2312418e84188c372ad456086050fde412221cc14704ea1cc421c82a304a620cc3e888390d36186c77e854d0a9e1a84a1486f1137e2e143a784bb0f4201b426d808d05d605bca4195ba8d43153477e90a112aa430c032469b814a4284807874c8c37169c2d581cd0d362974350443984ea1cc42d985430f8602ec398845312f2031418a8f5684eb051c3768275213e16cc2a187c3040e20bc384903d1e8d09d637586ed08a610e20a3ca130e6e09d40a386ed0dd610e622884391f81051e509915905461cdc91f855505ba051c5818ab11602502458381e3198649844198b0c828f284c39b8555247e4564151827505ba15342118cdd028e1ef48918531225e288452d8a8f163a036c290871f03c60d5c44386170c36268445188f5130e40346e686b901d6084432989230ddd26863b4871f0a621ed436e899913423b043ad8b7308c2349c1ef8fd103f634da443c1e30a4238fc4fd8985130e22847608483023d051e39b923f142615548ac82a319ba051c7c78887156a45849304f8f828e1cdc2aa923f156e221e06d83859f5e158a0a3c7370aaa48fc13a854d12b623e40a38ab706ae3e246e68dd32a61051e616898312b6229c4ab8e4d0e6e48fc509855522b20a8c66e82dd028e288452d8a8f156a2bc43b4900d03c6148438f8e3f19761ae43ac8ec10c3613d40db8db6828f30b44c191590e6e48fc50982a30c0a051c5578c1124c219644434147a2b21cdc91f8a130546051c93042dd95722c7c5828b29226a2bd47c78605070909d613a82331dfa425c04342758e6e48fc1b5804f04ea09cc16e906f24ae021a1c2c3851c7d45ce39b8cf2a2c3284c15185310c0a1fbc88e8f8f110e19647cd8aae828f14c43028147110f20cc4434cdd99ba2cac55d8b210c0a447461689831f421aea8aecabb223a2c827c7cab9163e3e3c5944e5b9066396a8accf7104761cdc23a8db9247e013c1b58ddca2872b7c56d911d155944ee24e92a8953b477c6fb81cf153a0de289cc8a102393e5e4028e7f1f2d05669e681589a0334045805135963e14c4582512f95e214c45765123956214c455a511f963614dc593510b9a860a8a87fc6051b4943e61848ac2a1e30fac56f50e995a22b149d18ac8819b033404350e39056073c41450db832a447c1d6820d053904061848aea807f040401f50d1a58a2b943f98b20838f071c58646a58d4a200a858d28500da066c8e750a7a5661bb284ec27d158541e6370894703fa1c0a835cac3248a2b42833caf7288645ba73ece7d080a1b4c04780e6a0bf35ec4d9c9b320213e2e6bd873d9306251439e4ce199c23d226dfcf8b1f0636fc0094fb184c61bb2129cfb104a540be22c902e9b9719546e5505b91b6395477150578b6e3f5a828c7df0fb616dc41e4fbf8e5a3efa824c6591f3503de3028aca813f03dc04f8086a05f1d9c3a2502d839e0de27afcbcd1ebd3e5e4018f971009408677e8dd2a027)) (q (ReplayFast.packedGroup 6 0x2c9457d8dc11631392640a8f492849390e6e98ade9c672c4c3908ac89b9b4a6c21d86ea9b0f27ac067886126d635b60e984209a932cbc0f18abe9a0f279446d8dac91033e0c20188809a0319040714ce7906e336e416882b0f263d72649cacb164e2ad456f8c9315e132de9b68b0498df35245984c25968a575c6128b4a98ab42646fa808698a720f41c34c4da31237725ffc771165e4dec58c8afb18de361c7244bb395d62b645708cb515b928ae50c8c55192105860b080869187230c5158ae897630864a5e4ba58a5e2e943e54b7fa9064c045c04b7b8a5e25c252ec52f1c861f2a50fc3191eb5281607f836d142e3d62252c669094a46d24fec5470c8e3a149ae828f170a12ea4dec0ff12f1264e85e89f2920b150c9928a9090bb17043ef46ef9b2e0fec41b882d10561a2c3448e6083db14b46e941c18b82257209fc34b027e04f40e080e503d91a8e1b68d2c8d3f336c195459d84ea02f2045c36d01fe022c3e08cb71df9022e1b685bb15222d640458a050b39022e2dd8b5908ea2a440e78fc316fe0c5418b808a8ca347748c48a2f068e4baa2ced31b0b4a3a6225ec1cf23b9070e0f086b8833f3abc54c865308b24b320b6c5c106de45b205ec1c30c7218ec5c580bd0546007c0cf87310dd609c42ce87c302da28bca3184371a0905b62ce801f097a10dc0b69462897b167425e8087019218022a9d16f291d09a61b5916c8387070c2a980bd05461f0c06485ff0bf63aac7f341c3817a0a8c00f819f0e62314c05e82a30e62070c13494c7017a0a8c0e182690e621944aec8ea68ca3070c05e82a304d20074398913684d31cc4043859d0bfe41f42fc81931a0e28bc402847310720de20e1c01f017a0a8c13481c31012067c73f4269817a09a20e1c1c3132612f2155c4730e21070e284879f2b7a02345ff40bd8c6a20240e18e2b0b8202f48af86350a8a526483682ab1cfe44a4ac5431b833a56da0e1c0bd1a8618d40e19363207a1f4422a8c4d0326064205ec85d107218d405e85b30b8219448af82ab0c6a006418d46518c6a1a8a05ec6350a8a15e481e936320da0db450f40438f6a1bbc00f938f27ca0ebc021854510ba20e45bd89050b6617043e8869f137a1fa49ca86530bf22ec432880bd27f126f659f8b1516662bdc7d094730cbe1c7c8758f7e920b1bbc00f938f27ca010c1d785450af21a8e22a92ac8d3f1bbc00f93e5075e15149c780432ad21bbc00f93e5075e15149c7808310ba20e402185b30fa20c6c043869f086e4fe48c3907d1a0d1a7e0438545003e457c673843d13f90c6e2a2801f02d60c6c5d891290d3e1a8c90c808490bb350c1d746ef886a1c2442e86ee91a70dbc30e4533905a331c29983ff0025217641987310df11c265268a5d16791bbe21a90d11066030a2f4d2a31005030e18983fb0efe20ac28793210f3a4a1c1728a7907660f64061816e886b263c59f87ef164d0f1e57b901115a10e163ab8b2085bb0a645c2424f8d4e0024a038ad920922b7a0efc0f71dfa1f041b681df19da285a0efc5bb0a86153c1b6890481ef14b42a5854305ba08c41c281df049e051c07b424f8d26093c2f48b0c849f1a4c93883c7086a196463f824f156910d638484351a290f1e3498d0116163794a2a40f785ba10e407b83c70dd903de2a182dd070a077c2a5854f0a9a3bf43e0852d0422570407b871b24c61c546dc91890b46524c74c40f78dde2c345938ac101ee4472377d1cd0dde2ac49bb88d3158d1bbe29086ef01b62ad45558d570c0a196442e90108ddf1bbc4a8895b1842246c47c8333076a0edc07b8ab5155a18148ad40f7985a260c4ab8c790a4238f462480f68ddf158437786050ed62ad456588d3a02257b4624438584620b742a1854b0a5a2cc455b8b03163a2bcc88280db0db22cbc4698acd0e5a26f43768211189223646168384937b0b741e348d38462152c2a182dd16062c745989105156e036c36c8147165d1b668418e091a2917a656085e91e61193e1d99291075508c62db82dd0a86152c2a7854d1dfa14b40de85a10d0e1a0c11885550fbe0dac3274231837a1a0c34380130b423bf43e086d9046235b236cc1bd0d061a1c16e83c705ba16842a1854b0a9e153477e852d0c9f13f42f895008bdb152c2a78efd0b3e4c04a4192911d5906f60de87310bd90af615e8503137917b60de84df1dfa090416e854b1ac2462438985a31d324c4c7a394928a3b24447bd44df8f8217b20dec5b7037a20e4431854b05ba150c29684fd09be2afc3ab864f1575137e296854b0a860b7427e91cd24c61b645858afb15aa036c26f83c9042a3124469833289bf152c16e91cd0a5a150c27e86d9164a2c2c57d80db24c62b5402389e30a3a15843068b37168a1dc45518a3524e2349c43a89a509be0c7436e876489bf0b745a28aa314de0f941f683ef1e7a137a28ec2fd166e2d143b88aa314de2c9451a927112a2255c6108e4d18f22d9c40b8a890f62312433783ed10f214747b449e3864618445d9889e89bf0b742a1854b0a9e153477e87c108f216b408284df2919193e2a5854f0a9a3bf43e0864e8db3152c77e85430a9e15343e086d90eae193c58346d98a963bf4938854f0a9a1f042968e710c1e1d5c590864f853225543a78b85014a12ec3d082eb1c6616b227ed41d282a13f432794e70bd327947338d2089bf) (q (ReplayFast.packedGroup 6 0x16f405d85432247114c5b54bb392fa2ecc5758bed287222064408ce6976725f42de87d92b722b7c56c8f4f0fba2b8c8ae91232872370456e80bb08aa114c3748979032e01c48af833f051e03a4107497da2ba285c561835505fa2ecc2a185b322c2007c56f897d15d220cc7a78df522db02ec229915e92fb2b841e68c1513d621844be8cd3084145868ae8ac305fa0d545718ad90e4e2b84575877122464c2c574883d13720f347a7886112f92ece56c8ae122ba2b0c5718add22c22bac5d9912315d14586231801f15be33548ea8aad19ca3d3c4c288331af61824574515f820625e28aec73710c6456e8ad8c6701d1456e375856b0f8545463048daaa297386c8eb5139a27227926d5c6551b56475a89bc445017536161b58d8499a7074c6fe431dabca17aa15ec36f063a0af44198cd2863b15dc570831d15be2ba471586091cda0c7456f857715c22b8c6728737247e44a2897c7370dd90af6575857715c20c7456f8ae3057a27cc672814722532b748eb8ad88aef170c431431da59e0a8a127c2a315c6093c419926104a60abc7cb424f95be2bac127814715ba370456c424f95d639dc56d8adf063a2b84302824e863b2b0c56d8a1114fe292c41c95c304a62ab45728ad90dba0d5439082fd0ee214c4023831d13c60fb41f785770896111c89488f513ea22d4544830d251544a672689990f6211fc6f9457781b614c42b1895112ae30845eb88b719b22a242bb8694a24743448918bed15c1448e56f8ae315861c843b882bd13ea393498550d1817a18d42a28ff5a9d22dae07487c2857b39dc32c8e48855f214457382af106a1a1441492cb15b2007c56f8ae51b26284453f8a4b06b21ca43e489d113321d6c3ac8ff5266e100c5718f6d155a1b746f982bd08ba16c456d85312412346c185830d0c222daa157c85115ce20d41ac82af1feb1f5c7ae8cc724d220b2157cad915c61c8c3e689d113320aba428cc3d106a2b647fa8add15ca180c321863f15b6250c5568d2312a22f5c54a8ae30e6221426c9ce2b1b2642c685890d09c572ba4461801f13fd364e504909915d528269828e770c5e1fb45048ae706b218bc2f5880904220ed447d44f18fda39dc98285450c6a13c45708809100638ac2f5845527520c6c3608d929c5718d42a2915f1c564c942df906d0bf513c673b9305101a1f1435386352701061e50885310c0a15843f287ff030e157c2698a7f056e349c1ef88a90bb2109c3ab85310fca17742ec84f102aa01ec251511b8c42435e2698a5ca17b1e1c85e4e9387de3a4a864c779217b0fb440b50b1803e4f92853c30d01aa0cba84cc83519b7220466d50979eba20b2138cd930c7e03942a48d8104e20382824c1cd25f940f62df857d0a920382073c0e709fe1a0c2b450338b722a42807c47f0abd3f66419882a9f8709047e0c15f0f852e0e5c185609f1f1484597431d8e5a0c7277fccbd2bd528160458a0497ff2ffc5a240c3803e030a4f1c0d913c53be63f8958e815f007c05742c78aae0b1a77ac0e9268d193e931864e9b9b057c6e64e25901a389270bc01f2ac1383600f9456981f3bf460740e382be038a0c7c355031d11ee0e4847a9a03057c6804e0986ae3be260dc54b18352fee2a58bfa99db0c546764dc382ca38324fecefd29410c5e18b89fc994b15346e14199803e0662624c01f24ed277670b8a1e8dab0c4c77a45498a8e40ca18bd4b512d1057e2a3831681d30c54074408782be021a0b2c165010d040e081808681c30384043416b82d6021a064c0c9010d02fe05f80868197032c04340c5818a021a060c0c1010d0c5e2a4808681d30c5c04340c7818e021a053c0a7010d006e00d80e882df006c0b74019803205ba083c019020d193e5678ab918922bd22cccad518922bea2bdcacb0c1e2b1a2a7ce09231503463e080d1069a077c0bac54f0a9a57048538efc81a33bf42a787c1003e041406883fb1b2e0824949820a81a3193c2a180ff03be14b40689563155a2b6c06d8c450a862b6c00f8adf01fe168408285991dfa183c3028ae915c20af49e692ca81a304142a7801f02ea03fc2d0859901d63bf40f885430a9a1f0429680d110624884a4692db0f22007c868857b1eb60d7c1848b570e3a4a544e589d314ce2c845838ad1145a381486b80db1a365364652860d1e6515ee55c8aab15760c241ae929481a33bf40f885430a5a007c1f28401279a3bfc0688ab115722ad43f983b706b21b5415e857b157e1c7463b46d586b2007c55a87f30612290c5588ab70f9618144e589d5089232b44a388611a5656fc8fd40d1a806034215ec835057a4542068c52d003e2c043f983b706120d645298a19160a2d245ab92972122272c4ea86df01a232b4430884513124d248c18f208c9f16642a180ff03be168408280eb0a9a153c3e0852d157a2c2432786d515cd193e00f83fb13ba193a36ac35701b6007c59183b7061232fc1968b4111ee30dc651911d0ac20464596860303a620d436a4f6995563de45564f5b966a2c1455c92c128a22b8a2cfc5ad0b561a6434b859e8d3718149f146418a6218342258e44832f190486c81970d35132e298860d099639127acc091011a0de44e24f57964a2cbc32a8b1896cf31fc5b34b9f973e2ad27a3ca1f0f853cf632a85211af61ae43048d489e6b1c7c8644ec19e6a048a754cb45166e) (ReplayFast.packedGroup 6 0x323e95a90968a6720dc2998c8f1eb93e3639a8cd09c27384c5fb4eed8a6e19ac077858e9d9f0fbc767413d818e030409e4ed18616085a72cc6871cb138ee1f790849b8b16cc1b680ba8d2f1a5c71d4d3b8c2a3b42699c53716bd327e050871698bf1a4434680129707036c5c14c4d801200c25f0c36901fe2d542098a9d88e603a2179c67305e5248649081c500312486a4a81c502dd235e2d884750b4d214635886b5099e34ea427cc5f0f0a45e23ebcf2506911a7e39981288cdf16e45ac424f8f0a2ff20c3c66f07de206208bc3cd2315038e06d86d88063038c1278ad90d3e00c40458aad022e16dc1348ac30e621554574867113ce539a08bc69f15d62b8456c892115b6093c018808b155a161407186f5142229fc8ac8ac31a66061c5748bb315ca02f456f8659022e42b46084187849e1cc45708187193d0af61f28d30830f1a7c5758ad912422b6c32c818680631a7c5758ad91242038c1278add00622b8432f8c11130230846ef8bb315c900c615e8add2b862ab43eb8ae91242093c3988030857b364c127883915d21cc49d78aad009e0af41b5823b189a334215ec69f15d62b7449093ad15b62b64071824f0e62490c749893b142229fc5258ac30ce20d844ab89e711ae217c15e47d792422b6c56e869f01c6093c398919d13ca539a34fcad901c6093c34f883729620abc57495c3155a1cc49308ac328b219c44f3469f803e2b7c56c892115b6038c1278ae10d3e2ba471581870caa2b740458aad1bca38fa34fc921049e20cc3eb869f24ce100c7278dc48d3f093c66387950a161d120a6d49d1539036606c8aeb049e2b6434f8add109e1a8c127873101b22bac56c869f15ba213c3ec801f15be1eec4908adb155a171c0a694b110a22ba2427c83710663e3234fc0d915d6093c398801f1242038c0459057155a2f8457040d98f761ecc071824f0e623bb457093af109e2b7c06c8add0aaa16dc5748269239a0f3437682110d3d213e12787311836315485140d9849e1cc44908adb1dda2b849d78aad01c6284452580d92bd22b9206cc6690dc61b943b587b90f6647646e789f313e203bc0768e67128a213c2b085dd115e03640aa50a395ca02f49fe4eed849e1cc47768ae92146196464fcadf1836315464f50a38f722b644908adb01c6093c3988eed15d2490c6b9818715ca2b7c60d8c5598aa00b43764eed95b2093c398892101c657a457280bd15be19647768c10a05b141c8164f8d95c2248456d8ae9107a007c56f8655030d01a60348982978b170c8a4492192422b0c127873121462b843cd8bc5155a2ba407185bd1fae2bac89f8f8d13cd428e5e289211586093c3988aad01c62b6483ece3f194f19c44c34921849e1cc45e28905847635c41b5804f1899235e17e890511ae31e461089152192320c159911121692416398890484bf072c08340e3849e097c56d89210b7a09a45618603194e038c56e8ff58a8615245b54ca784be2b6c5f6892081c7097c56d892115d2093c2de8d930c06284453f8a4b0e6215247eb8aeb194e432474980e315be151462a40e38c0618543098bf70ece1ddc6dc8b6304822dd415280e2994f093c3988ca7155a27d47c6c67115b13b5639893ae92432b8476a8aeb1f1a1354490427584ea3c727c6c25f15b6180c30f860b15d22b7c2a28ff501793b565708603003e2b7c3048d4715d1372e62a9225097228bc83e83789243248456c498d8406087a490c24f04be2b6c0e08dcb04be2b6c5708521049e2ab402781e312421cd45098add0cbe1ae44c0836b18420cd46ef823915c924862908a1114fe292c5618d332616011c3bc8f8d131a24e4332849312423b527c6c361008e0bf40f188a711c2218408f9227064e27026e5c25f15b62b842908603136e38b46538aad03c61ae432986590cbe2b7c8518adc994f097c56d8bc58382093a12fc24f0aae097c353860527562b7c5d980bc8ccb19947c64bb38e6257a2482cf89244d21363988fae8ce30d840238c79109a3ae491340938ac6024c08d425f849e1cc4570824f04be2b742db8555194a2ba43078adf194e093c081810504821c4c97e943884bf19c42e18aad1b26155c4828ae9107200c63ed836b10720d5c2c28ad9049e2b0c6998253008e0bf40188ae5055e3c7456f8aeb044247645e2825e920b2ab41ab8ad90a5e093c5088a7f1496183c3108adf003e2bac60d919d13ca4194482893b24192416152875f15ca4bd462a467195b24524574860f0c422b7c00f8aeb275e4524574852f1b26284453f8a4b155a0d5c8ce89e520ca24ec15ec763241908b6338822c849f24141518adf15b60af4307824f15d10af656c890505462b7c56d8ae317662b844be8add1b960af4502c5bb1409372e5568be19c7e261473391429767364c4828adb05462b7c2988ae3049e2ba41e68d1513ca277c4f58e67184221846908aad0aee570c5618a17106e0bf41aa8aeb084239d40e98dfd15b9061e3028c11130a260c7338c71128a061a4bec6051b9524164be8bb315c620dc575915d15861c8456c890515ba118c8bd8be10bd6370456f4be1888a084437493af155a011c5f09226a2f7241456e8ad922ba2b0c1aa897d176620e457483cd15c620dc57587710e42573c3788adf042239d44f988f3132e45868878c2a920b2ecc4be85bd22c226f4482516192fa))))) (q (q (q (ReplayFast.packedGroup 6 0x33943a284591d8d36a6a39808b029302f439e93770a6220346ab8da9107205244594da9901a355c05e873d26ee1dac1e387db1b5237bc5958ebd048e17d275ec061293537be58a866921fd36a6a3983c70fb202f439e876b101a16dc459839b0c0a051c83e8ad08e7b1dac59043c7878e1cc4a394135826a1da492743c78ece36a41e38833126e44b434b8def1e9e2f7c39883c70ece24dc32980d7017a010c6738a1b0a4239a45998b1f16262c146bc86050e7939a63b494ed164225f458a4def878e20cc9308dee837703bc0dd4def878e1d9c7ec83fb006224dc419912d0d2e0f9432980d7017a1cc46738a1b1bde1da45688b21162a335455d4def8a422ae473481e3261a245a6d4c7311a490f1e3989473190a1cdc692801f01ae286c40780430ed2291456882fd1a2a0f341aa89e713d63934430842103c2076c1e34d25a95a2ce2673caf50ed22bda642cb370ed22cf2640c5bd2b721f7a27fd5d7166d016e2db85b300b613fc841405ba106456402d4bd986d620f430e4bb997724d5c2fd85ff0a0e004a5dcc16917710f4e1e982b5221d2ef63b38d7096b71c744f08d1c948338bc1d748f1a0da296245ac0df00163eb2215c45b085643dc08684909103199c335887a906f1fac3bb866d171d1efe38f94d08c9f1c641a887950499042e32a810b2365025603780948a6706342dd8387214a16a434c8697104236e43e18c8d047e02fc5ad44ff80120ebc01844d18eae0f343fb8709160e2c8456884d106aa063c3908c77167613fca5694051ad219a4a3b8b1508070c4c20144ff8fee1c2458384d115a2063c1aa83cd1642462c4f588612a5a06ac3908c771676279c72680d7165607841e3c3c70ee61dd43b08763282d134630783848807077c3e141eb831a16dc90790d924461b6c9b280e6837b16dc06b92710cf606f20c6c18d275d06f6857862b054506362db8a01142e077cae187d301fe32142d440d7906e570c06b40d991e2160a06bc8371102035c3428403106e06f472c91b903d613fc69240d7906e100c1c380d716262ccc2018fd70e6e20dc1c38acf15722bd400f8b1f0fba0d4c299803101b223643278215042606345f69332831b0edc18480470a6e2a5c5148a63160a21dcae489e3231d03662998031106e100c1c383b706123f5c39b8acf157232b43ab9055166e2fb458240d781ae010c2018fd70e6e007c0c68ac9158a2b2c568853321f21d5c06c8ad4831b063458a8757156620dc5208b190cee2fb4018953915fe0edc6d49054831b035c02184031fae1c6c41b8387003e06342688af1155e14dc3b4875715f619dc5f680311d7a0c241db87bf11f24152268c4d10a6600c2268c0d7031a1d5c520818d0086118c2018fd70e36563a0c6c04308063f5c38d801f14ce2a6c5168b2115ee2aec29b8463008e14cc01883090a0a036459e88b5116e221466c89df11de2e242488e2109a242aa06cc4031fae1c6c41b868b0ece221206bc4031fae1cdc41b83870f76035c06c86dd15ee2b4458a8abb167a14cc5f6803127660edcae240d981ae1eec3dc883708061f741a98fd70e6e0e1c00f8b1314c628a454b8b1f15ea2ccc59b8ab9159e011c371867717da00c458283b720aa57244f190b481af20dc20187dd070e007c06b853301b1035e3dd804306a60ef440786dd0dbe1b845338a9b145a2c8458a8abb10ee214c42288eb0ec21d8c7a58d2729f2077406b8615180a06325c4c7752735290600f8bad17da2c6429b8b2487fb20ac41483fd1eb91bbe414912d1eb91a2e99190e3225a004a299c83707f61bbc3bf882b1db20db43458bd88807290429988370802100c7ae8cc7002529062db8a410b862acc2de8aff003e2c3c5778bbd006214cc1f2880d17be20dc4408b151712295c50e8a8b2a72036c1db8d1311de23dc602891b186e41841c685610ac6174c2eb827b050237ba520c83724c214cc2008f5d106e20a43b38403002613944408043177a00c440685b70b7a2f7c2e1801f24c63af46738c81155e2bdc36e8309148132068e68f750f761b7436f8a67153628b45908abb15a2011c1db850510ee57244f18c311ab2134481b8c8099cf007c2de8bbd006220dc44080430a6610047ae8ce710521d9c9318ebd0b86473455c8309076e57da7bac309204d3af65828aed16024ecc184888499cf14cc41b8881177a0f942db85bd0b864984018880d17be007c9318ebd19ce2cdc57d8b3d08c63be2673cce718e248441c24ce792220ef48518ab9159e0d847ba4bbd87f614ca35ecb05160e2bb438f8bbc8a6716dc2e1883719ce1af4299882b105a4c845eccf5d0d120b941898bd9250d1af68428ce7101a16dc2de8bdf0b8620dc00f80310d7a42b48bd90a315720d6c876d261159d428e18492e121da45f4231907b24c2428a876c04315e20c248be90eca2f7010c8a1917d22f6118c8c29181061243b28c2d58f160d460677c8cbf157545f69309262a2f72c7c5828cbf157143b658f90ed164145265658ac7197e2aaa8a1caf115da32fc55750a396422c1c55d8ad106b632fa35ec03119ce20342db85bd17be007c85691430d7a513459e8b252146265235ec8370d79450e85688370d7a2cda85ac87711ea112c63c90370c9d42b641b8c8ea1470c2401e5097956a036c58050858b6e339c95b85b7106e2c6435ec6bd1059) (ReplayFast.packedGroup 6 0x20e479b825291d31d3c3a98509097522166c183c68ff729a43d046998ece052463987108b2f384c3d843c787560fe41fb80128497092c58683c717da50ba1e3c24b167e4c3c5868b3f04c602f41e38b390dba165c3fd869915ad1fee59f8b390dba02f413187210ff62c6c88f8bcd1bd62bf23fdc543048e170450b87a9937a3f143cdcdfd140e449a2cbcb3f078e2ce436e80bd16622c341318ac10d322b5c3cd859716351e6e13180bd167e1b74560869915ae2c9c5988cd515f91a665098afd1636447c5e68dd6878f2c3439883c681df03bc0768b64878f098c1e3816d1209186e7c68d0905be0cd21e3cb3115ae2174560861b078e151c60b815e878f21741e38ac08c372cc42cbc543078f2bf43968e570b3626da125cb3f078e1a642cb930f0f362ce42ab8b3115fa092c0a3861a8f37155c59886a1038e098c57e87a9028e1e6c56b907d15811ea659885570d422c9c58d8d7b130a399c3d2c84d26bd1e6e57e8fbd15ae40444d886db9cce21342af4699878e1c6c2ab87310e6e2ce41518f5f0c372cc43508afd15ae281437e861a878f155c59f82630086501434c8b45164e071c41c83c70e3619dc398873716722bf436e894315ae2b04023836105fa00c408083b701b62214a308b1b11ea23dc2db8e4d186e328c3d88561023e144c30181d30db50f1e59386770062155458d8afd10721f6c5e2835302022b045538a3914e6498456b83b7186221dcae482fd0e5a5184308860d088e23d481b87fa84c7052403480d7167e1d5c09ac263029201a406b8135078e1d9c5a2879b1f1a1d1478e86eb048210dc94d4717812202341bc92d08d33007c05e8b448beb0e1459244d195de357c55942ab95e2357c55a4069855604d41e3876706760f1c13184d102922f7c155801f1cd61a4c02185f50d322c1c5908b3d162a01a46bd46998d261d5c58c8b251eae3e2a268c2ab026a0f1c3b3833b09a217d657b875715f513463b383c7026a0aac19d8e6b0ece0f1c09a82ab0676217426889a0867724dc7ec88330802073c3ed80130676142c38b44d18ece0f1c09a8f8d09a22b44389824102be1d5c56a8fd906821f0a268c521026a0f1c3b3804706c213422cdc361008e1cb40f1852119460dfc716811f1fde38fc0678d4a89a31cb43a2859b0e250aae0a483c715fa22cc15584d115ae2174560804706c2052457e8ad70e5a098c2908135078e1d9c3a28f1d0b37116411087a48b2f02f4a1744d1826a1d9c7c642ab82922bf44598263163604d43b38b0d055602f45938bcd0d4235ec4c28ce521721d12155c263026a314c41e86a30b8d098e09a8149078e1d9c1318c69214a09742db82ab017a13440a38b27161a2bf44598ac115ae181483e42ab826a098c85285b7078e09746968c69107a007c34982ab164a2c2c4918531130a399c66142ab826a0f1c3b382ab04c6165c69690a50b6e20f47a38c69003e1a4c12e945913d238b43ab8af7165638fc55d45978e22165c3ef426384c604d41e38767191a1c4a131c3c704c604d43b387110e26166c5e08699202d166e09a83c70ece0cfc38942638292166c98782628b3717d41a9813502920f1c3b3855509a22b043d488b289a3134441989371fb2438c664859b193d1ea60a3874515ae1c4c57e845904421cb402385210f4b124c1c4c3891b5917d6045813484c704d4045826289a320cc3ec426382922cfc06b8b2b026a1d9c0218abb04c62cf47ec8e5b09a20f94845803084c72aec595801f148a098a268cabb02922cfc06b8b2b003e245c71684d1167a291471f8af689a3052459f80d70ece24dc329924e826b05243b38d2509a232144198937026a44b434b4135826a1da458a81491a4a035c09a87690f4a007c5908abb09a232141e388330fb6286c6738cd50be91e9609a81491a4a13441e38c8510661f6406b8a1b003e16ec2e08e6919cd04d60a48d2509a232141e388331e52052469284d1190a20cc06181491a4a035c3b384d1190a3f641f289370ca64ed448b8e2d0269134640787690292349406b8a1b003e1e941e3804304c62aec42e876915ee0524692801f09a21da402180d714361e941318abb1d1e39a23d2ca1b148a18243b48b1e8d6f34543ab8a4484c734541ab89e913d638b44308767079a078c601842107ca1ea441886530d6d00568478014829320341e3814904c61e949bb85c10fb2329c41e47a58ed651cc4748b150f4a42941b68262994f098c1e393ae91d3098c04594728f4b155c131876b02922cf440683c70b860e6c459951b0a4201a48f345019d2623a4924426384c64ddc3b5880d1aae052459e87770ef21e943078b21075e00c473d830906ae344c65689110a011e961319377101a355c3b58149167a036c02183cd1cc9098e1e3876b194e2cac2de87df101a098c6ab47a387de075c60145018f4e1d843b185732222075ca0b42638ed651cc1e387670f4a1e8c3a28fe708b236e4376839b088a098c1088ad1244e011c2804ca7901a355c3b58ca715a2052459e8f391226236c72a839b1f423b8a653c80d02921a9c41e876b078e091c2fa87da829351cc3b38d71078e02f40a4879b101a22cc6d4873d0cb21dac568880d1aae51cc1cd8ca7249d36a61e3814910bb0db442e4149817a1cf43b59473101a0f1c3b3937702922f1445986051b522c541cd8d7b130a)) (q (ReplayFast.packedGroup 6 0xcac76e8d7715d6033c18688710c0631bc30c888d0a8a037c2be852b0212172a34dcb430f8e272c6388b45079a17ac53643838cb61a6a0e3c1c715d620fc5a1940706b20e0c58687cb139632b469582111e6e071c41f940716860d641c18b0d15d6091c6a18b2726a22cfc1db8a3914e62ce4692871d16964f0c4e589d10a7e14f465689990eb64edc8ca88428707091c5758b43147229cc2ab87cb1396274465689991a5608441c18b390e3a1b1416d8b3f27861d6c7e88f2085b72014378880305b63412362c2110dc207cc5b98701167e1d9c378880316ba34121c1c21126a10b664ea8861193a0bd48c983e70ede09fc16c41c7991a2cfc41f8f1b06e62d0c5538a3914e6200c3628f37100a1be45938b0d038e0ed4955871b06b21f2c2618bcf09c239142248c45139627443a686f101ba32b44a28e4d0ece08441c188fb06560bec1858426991b20fc78d8b43191a1ca457e4c8d8bd22c3436281c706b21f2c4e58c2d0abe251462280dd08921cec21a8b2706e62a9c51c8a73100a4aac261875b084e1b94185915496a70c1c5a9442790aa21c4457884b084e47c2536d27114da1ffc5a24c63896218e4a51415d92d206840ce815d0972033261bd1df25c61dfa618c0ff06a23a6412180130b723bf472c4bed9596001c56f4bc99c422baa5e2c01d11d100b62a285eb005a2daa5b7d271075e230a51bc27d00612686590860f160d24de7748afe924b1bb44df86eb10af3d0c3a947a993ee38b44f98ce51cce35f464891fd17562ebc8818f22864f1b541fc8012827f092c57e8bb30f51036656b813f15820d6c57e804700362cc406c81e31272229c4708861023e489c1938e7281b304fc560801b16622bf406c8b1b15ae1cb42908a371fde213459c47a98f522c3217bcb390546249209fc13f161a036457e801b16620bdc3d4ceb516710bde09f824b0e62427a09fc01b10ba1c6c7a78b3115fa036458d8ad7049620f429082fd027e2ce423190d1164e2f348eb901d12c61d9c66c874f091626fc6cd413f8036092c50b85c106da036417b87c102be151c7e1813f069203ec97e8d6308ee53145c08eee85ef006c6e98c4c81b3285c00d80d90b760bdc586854309fb022c3d442f781b2155c5024295a8922ea20dec03111860f0c7b740d981b2006c56b8ac115fa092c21c8b3118de1bf459c873120f9036656b8afd1582011c00d8b310b66150c06c85ab259a03ac32981e3028222844c281b3992a2cc20a0c1e306c2047206cc0d9086e048e0748da681b3150c06c847316d503662d980ba80372bf456b824b11ea036400d85b70b7a170c3e88b0d158224dc338895718c62c6a00dc1230036007412588f502820ebc18c829912aa1d3c47494290a12360c7f38ebb0f410506091824b1766040412588f5118600c40918b0d168a0f3456b8355003607c45538a3914e62ce41518b27038e183c8c584fd031e3dbc5b089e5031a0f9c1f480d501ba08547338ce516362fcc17b4123849623d45a280d9079a2b5c1aa801b05fa06cc0a08211137e080c10381bd0202048c65987d31c6d06f610389550e9e14243d082eb1d76445ca4141b38e623b020a0c01b003a092c2f586f108aa050414c88e88283092c378845501b21bb43e985eb0036007418a88e9052a08241a4834d0396101200dc0d915ae0d5417e824b11ea2d140de801b036605044d08b27075e215c5e14141849623d406c8ad705fa0d540de801b03662d141e68a170282033c42b9271031e3dbc1f28307110a384242bc3af0c5653a40704141828249c442b83ae82830f341aa82fd1a2a27ac430842103a60db40a041b3968a0f34461810103661bb42f587d3164e268468a8d871edd2686301860f161a057c22980e10af906ce37493ae803706f412588f5168a03641e68ad706aa0bf457e872d142e1bac5d486f10fa601ac15f82b9042226840188101242e2d8465988d91222180c1f28259084208840e98349028203a40d9801a934301ac70b8d94837b092c47a8b45079a2b5c1aa82fd15fa2b040de8ba90de20afc15c8211244e236463c8cad242e2454195803108320c1c5b741bd9582092c47a8b45079a06f42a7863d82be374a2a7cb0d075e036c2a78b26837b111412588f5168a0f3456b83550062230c08081bd161a50a406d91191b223dbc58d8b270c0653f20dec44515ae2bf402380d904961cb422981230e6256e43e98b3901d2457c8cf8b1b223e03ac2318bc90b21036612588f5168a2bf456b872d154e28e453981bd0b7a0e1c59c89a11636118cae187d9239a2b04adc83cd008e49c459388850062040443b80d902be18f42228491126231c46568e0529ce34bca78463d8de215e4108860316c1036612588f5168a06f42de95c3239a2b041e689a116361f64adc8b27070e2214018887724e22bf456b80471672118c396801d01b223a408083cd15ae2a9c51c8a73137e0a3c3788071088a05dc248893118e232b470294f129cd03662de806d08aa18f406c48859ba60c4c711815f053223a45c28884940f22fc0f249a1837a16f43ee8543070e371422988f79bea457a0dec24b11ea2d1458695c3158226842db8387054606f459381c711ed2686ae1824b11ea2c6c57e8b0d15822b5c49b87310ce21bac4ab8445191124de5608bdf161a2d141519271164e23de3078e7091eb) (q (ReplayFast.packedGroup 6 0x1bcc1848bf909aa2f6c15a887511d623f43ab8115089f1f9c1e18309071e529416782a8822b1f9c6388cad015a0f4c1ac8bdb056a0f0c3ff8ecb11fa0c245fc84d50de62154447887511d60cb42ab8757116a1a9c31288cb00c6249c2ea8947203e07e408a8f4b089e00d45d44115878632b463883d306b21f9c5ed82b50ffe3b2c47e830917f213543798855111e21d4475832d0aae1d5c45a88cb203e1cac3e589d510c2274463c8b75119e1b7c17e8f7908420f9c08a8f508baf0f0c6568c7107a60d6487a87e70ffe3b2c26a86f306122fe45ed82b510ea23ac46588fd0a6e1f2c4a389c9203e07e466f94f921a6174c838903887a724a42eb83e507a5175e63887e707861fdc0ac87ff09aa28c400f8b230c2a1bcc3b18b7512520fa453583e716c6139464593bf10ea23ac3ab80ad11fa32b41848bdb065a485c10882a9019e47cc4dd86ed072615ac57c8fcf0ece1c6c2eb85d3162e145c59a90eb0cb90f4e0ac8c710fce0f0c3ff801f1646185426a86f314621d8c43a88eb10aa223c3ab918b1916180c47e8cad06120d4c1aa8357157a22d4505833107a629b60df894692531fdc0ac801f277e02b447e93a7278a09e40a1874f0ea61e443c991f30026485c1ab8f6b157915ae30190d919150f4e05686a7003e05641e98c710fce0f0c3ff84d50de623f4656830906b234ac5fc8ecb056a1894438853714ae29121e9cb230a6e2c5a111ca6b14622d92056c75718e21f9c00f856b163a3b4c0ac83c30ffe2edc3fb869316420f4c1ac8a2118e21f9c1e187ff09aa1bcc47e8cad06122f6c1969217056a02b422a84531a4e23a4454822287a7007c63887e707861ffc2b58b1d1da628840ac8bb70fee1a4c2ab84d50de623f46568309128e0d645ed832d242e0f4c0df844510ea21c457888eb111a2764396852117e222d22b5c01f02b231c43f383c30ffe2edc3fb869306b20f0c1b98c71182a289452f87e70ffe18542ab84d50de623f4656830917b60cb410882b510ea21c4475888d148a251c0df81f9242e1bb4222871b15e61f244e88cd90ad622d4a7c804712523d2a2b5c8fd15421d042b54a458baa3f1c0fa94a4925310c4494456b9e960e4a0dfc2b525f6407a0acc3c502b206fc2b5801f0546036439b915a8ad706fc00f83c502b23f5465683c30fee0c242b585bd003e2f6406c456b961a31bc2e18bf487bb28bc25e41bf82b20f1463883c30fee06fc5938a6d231616f458641bf82b231c43f383c30fee035c3ff86930b82068c90b86eb0e6e47320d1c4530ad62daa0accc710fce0f0c1e2886301b21ffc30180d70fee007c349854901d213541b983dd0de623f465683090eae1d8c5228b6b1b4e057c7ac81f102b20d4c1b68bf9065a3b2c90b80cf10ea115447588e929f209e4104828f02860e3403883e5034606fc1a8415982be03a400f8bc9170a23a40ac845528360d225e4c279041238dc1c6485784f2215a487c07902ad0f16638913f11fa0fac9e2817f09aa4e9c18483c50de632b43f383c317920094055887510e2349c46588eb111a22a4487898906ae037c908855902ae01e451e8946921f07d410b913f02fe0fac3ab8f790552243c03c87791842055c2e98d0c97930cb41988355004e07d47f646f3995a31c43f383c30612026404d86f3150e2f2454f8c9f07d644fc20e8603121e30845ee80cf065a0cc41aa8211225e29ea64fcaa719f6035c8448a9297bb37245458ccd236a2a4c5e18a8e904f033c413833097930d646568bdb242e084422286ed0e361f244e88cd91d991bce6388e21195a18643078a93151e33ec3798a9f1792036c53b85c3140209f25e4c55705460f0c184832d06a62f248058a7697930f0c0b346f38c1e2a3c30c8a9307860c246fd8a770de614bc8d18a8a8de72f2453d83090786183c3e28a8f195a30b45ee80d50662084434f8f610de52f763f38309128e01d4039805311fa2f7445688e702ae28f4a524bdd8fce0c244a38055195a232480f8d2a9793183c67d807500e6014c47e8cad0fce0f0c184835d07d60cb49d393c501aa15640ab8947115e2f7451e4ba986b60f0c87a8d2f20722ea46d08a4e975300ec4e88cd91252293a5c5c01f14b524a63978490885310a47e648438c2a31da2f5c44d125211aa295c603003e14ac5a28b8b0bd6036493088630d961bac2b888428bd7007c2958c9f0bd62ea49c78ca688670da421945eb803e14ac5a18b450bd6180c00f87cb139631c45e44ca7803e2d0c2958b450bd636d43e54c9f803e071a5d4c313228a512414885ef096e0c9e19383b29717007c2958b450bd6180c5d487310e662d0c0e38ad713b245144e58c710eae2f2459f831328920a4477d91e10bde5544009452b803e18bc5c5852b053e25a464f8ba90e66374ca034ba9803e04a45d480d8993f14ac3754c8da3c2004a5d4c737025117ae00f86c50c0617ac10e8b8b228a4a645a2884306b22d0a421c01f161a17ac10e821904220a8c5d483af088a00c408083c31792279473388f3271650b47de8ac08d8b036456b835d168514ae090801f0c6a2c3431784450c06459406c8ad716860d7452e94070a562c6a34ec31f1cbd1a6e28c86570d6103b634e80ed1dfd071e57e81c7168a2d0c39487610ec62d0c59887c7139632b46388b45154e28e41ac83cd14da1a6c1088bdb0666) (ReplayFast.packedGroup 6 0xa8c54783d3154e035c549860512fa1bf45458a0514ed0f4e1e98aa304ae07ac1518a8f00e601d402a807700a6015c51387210ee21fac87289ad184236cc40a8a7f0cb219dc54941eb87a62a8c1f88a931072095c8858a8f00e601d402a807700a6015c51380d7154e1dc431f8721013602742cb8a8b241e07ac082897887e32a0c1e98aa300e601d402a807700a6015c12b8a2707e22a3c67d80bd0a8a18d43b88fbf14fe202463192aa87e3123c53b835b07e113f62a185c109f9123e541807300ea015403b805300ae095c5138721091e2a2c436958c891f2a0c039807500aa01dc029805704ae289c3908097013a123c8498492891f026404e8cd9130e1ae43298fc487e32a0c039807500aa01dc029805704ae289c3908097013229dc66a8a8b0b6602ec1f88979127203ac5f5444f812e026454385310c0a2e0a218c65927c110a6039807500aa01dc0298057144e118c04d8097013a035c553877121ca165c4d88a8f1caa0a8cae78445091d0f4e039807500aa01dc029805704ae289c390809b013a0f4c4d889e50f621dc45538cfb01ae1f9454986091a290f4e1238a8300e601d402a807700a6015c12b8a270e42395421483d3140a53ca1e9c07300ea015403b805300ae095c51387211caa2a0ca79807300ea015403b805300ae095c513872108520f4c1238a1703be26f4548818d0f3510a6039807500aa01dc029805704ae289c39083d31caa2284541809914ee439c54383f19d9a44dcac643d39caa228412b8097013256342dd85b314ee2a1c1ad927287530f34ab843818eae505a194cdd314fd095e194821104ae026c04b809d15060e0454f873104c61cb41d4825b04421c5422c943b21c90e06541872f065208441c043a9abda43921c0c7c713a231e41b1901480b72a4c55394d72a4a197c02d8a8a8663026c04b835d1b19095e12b832986621bb212bc247137e08441c08aa30662026c04b8099079a0d541948421153e244c48888db11e6056412b832b14fe0884183871323121c541e38e89284d0ca61ae872b13b20ca480a4381848e0cc413a86f90dd61bb449289bf0b9e007c77d874f0ea633ec3c784d9000e20fc0098a7f0c5e1a044ee83a7236d09d63768925137e2db43d78274867311cc38c85a7209216aa198c73115061c6c1988a9f012e02743e689d118f2336480a8f9f09290cc63988363153d0bde52d8bf714ad0aa662780cc84971c8c3e3411580f20d746a2410f89720ea4a7440d9821e036439b8115275e2b0208ac24b168a0f3408a80d90e6e0dac8288b1b161a0d5c2a78aeb020232fc88c8b27088a3f9c151424b81b21cdc08788390df106ce41c87da82ff1bac3768455043208746808070822b043c12585bd022a3b02087c115021e4b2406c41158e6e0362087c0d906d6045406c824b0472043c2e08735027f013c19a411581b24ca408785c1158216cc2ab8cfd15fa2ce459881e321a22cc45938bcd23ae386c0d9410f821e16ec08a898516362bf45868b3101b23adc12587350a4235e4593852b17f6372a08acb1b15fa2c345988e6719ca0bdc09f83af0d421e92087cb0d166203642e3810f130631c40a38f30821f2b0457e8b3101b2456415186a11c7102de5b5843d086e36ba03cc07902b21bcc47e8cad18e21f9c1e183090ffe1d5c3b184d5016e155c08a85cf0c2a05fc4c48331004a033c5ba885510ea223c47588b506be043c5358b43176e15ac57c8b170a6e24ec51f896a82ff045447e8c710786056403c87570fce1d8c3ff84d50de61854013887511d6113c0a985d51196215444780b70aae32b41848373128e407c1238007283e29cc362872b20720cb44ec8431085222d44e88cd920fe2bf208ac0b70aae31c43f383c300f21ffc26a87630de632b408a83d3004e05fc123835d00123b2c353862482ff04541e98c710fce0f0c3ff87630eae23f40bf411586e61fdc638815900f21f9c1e187ff0c0602dc2ab84d50ec61d5c37988fd195a0c245188b23277e507ca74869f0dda209c108903f0662062442a88750c4a223c47586a7116a04242e580e91d4d02de63886f302b20fc4518807916120ce447188a90fce2d1c5a1811507861ffc47e8cad0612001c05b83310ab20354154894707020e3a1f8c11518e201e43f3876307861d5c3ff88fd07a6175c586800702ff02dc0bf94a5089e07d47b988e6816f009c63887e707861ffc26a87630eae1bcc47e830910aa21d40df88af119623ac4a38217089e02dc1f845d787a6009c63887e707861ffc26a87630eae1bcc47e8cad06122d1c19c88751152238c465844f05520cb41ae821700160fc60fa9502855331c43f38b4707861ffc47e83090ab203544a3815703620aa21e9c3c3195a0d644c4438187e20fcc51e838085534e9c9e2890f1479045663887e70786056403c87ff09aa1d8c3ab86f311fa32b418485cf231618546458b0d1432294c42a887510e2223c4758007022a2624198835f1169045663887e707861ffc30a84d50de623f41848a4514d901e60ac86f311fa32b463887e707860c241b987ff09aa0f4c1ac8bf917b60cb476582b510aa21d4457888f119623ac08a8757089e050c055807902ae462c2ea874714a6251c08485d7203e2bfc12390390dbe29d47ad407980f20fa415493a6822b31c43f383c30ffe32b41e983591d96)))) (q (q (ReplayFast.packedGroup 6 0x297c3f2860903c634541ab9138803700dc01d811314b614dc04e8a73022a06cc06b859514be33944c2801b106629bc3048c11149d006e08a801b065349843908a4683d72d34535409d8076044c52d8537006e19a42ca8ce513e616143b882f68037044c52d8537007200dc01d809d14d6006c53781b30b2a257c4b1894513321c0c38286dd0ece299c0f582578ee229ca0f5c7e501ae297c3a68609260d06ce334865501b2035c52f401b813a29ac00d811314b614dc2c28037007620e44198a73179a04a64c98e748037006c37c409d8226296c29b809c823f24744e98b4c8227044c08aca6b149e00e401b803b0e461f1c4e889c91332337c38187b910dd044e00f8a730dea00e401a803b0546044cae784450ee20454382899b06fe400a08ac71f149d044e37a82a3003e29cc52f865f022633944f98f491c5e00c2089c01f14e6297c32f80370076164a00dc71b007200ec00d8a5f1e8224bc5eb8cdf0e061ee4869401b822629ac39b871b007200dc01d80d700361dc4382899b123a045452995b914b614dc3348594822b161469e41138dea1f140948a5b0a6e1c6c04ec9e121a5026e4ff87f3164902663d987e50dfe2c7a04bc3ff07560a441d6815b00e2130c7568165084607140a18ee126b2007c39d8805106a025c40486031d0a13843e18ba70a5a3bf43e389cb1392274c4a28cdf1c5a02645948b1f162635ec34d865523aa11ac2ed8f13125502665d38ead0f863bf404c8b0316022bfc32a8bef00e62ac204ccba71d5a1f0c77e852d00e61f1c4e58c2d0ac22e4c68d9097156625f4557409787fe0eac7568ee1100a20d4419829126b2007c5918809165a2cd47428b090f863bf458b897d15f101de14c829102ca056c257807080eb023c1e3407386a20d2c1b48e9c80b72f1c58c40578d2e4d3a02ac053004600d45bb4053950607ac547809b153e016c15182572b9e11145e180cf0b7a04540d98a8b00e601d402a807700a6015c513809701320274231848d1272229c08f835302261f7a12bc09b153e016c0f58a8f0546095c5518cfb0fc215140d98a8b1526153c1f58328822b026c54f811514f629dc1b783811526170c751438183662a2c04d8a9f00b629dc1c082a3151e2a1c12b8aa30c1e01cc03a805500ee014c02b8a27013236ac541438184ae2a8c0d98a8b00e601d402a807700a6015c02d8a2701362a7c04c838107e22a9c06b8a9322a22a0a1f8c44f0703016c04d8a9f022a29ec547801f0b82095c0d98a8b1b0a4ebc38d84291505095e0d98a8b01362a7c0f58a8f0702350c41c8a9307e233ec039807500aa01dc029805700b6289ca6b898704ae1c7c54141eb83662a2c039807500aa01dc029805700b6289c04d8a9f089e2a9c06b8a931506452c0f5444f83662a2c039807500aa01dc029805700b6289c6e08a828703026c54f805b05462a3c543807300ea015403b805300ae289c0d98a8b0702036c2278a9312fa2a0a1c0c09b153e016c1518a8f03662eb45438a8b013a0e042278a930c0a04dc6bc444f94ee026c4a18a9e8703026c54f805b05462a3c0d98a8b00e601d402a807700a6015c513809701320d5c227811f1526227406b8c211cea2a9a0d9c09b153e045453d836b01362a7c08a8a7b03661cdc63441b383662a4c02d809b153e045453d8a8705462a3c30295251306051c6388aa305bf1f9468a41b381362a7c08a8a7b0b6e3a8a02dc11514f6026c54f873506d609a411d805b0b86013c6ba82df04e5016e04d8a9f022a29ec134856b15160e040d98aa30fc22034549805b0a9e260c1f283c51e1629fa2b5c11514f6026c54f856b152616dc134456b8366045453d809b153e09a4551838101362a7c2dd85b314ee4cd4543454f813202741f88ef7199906ce2a7856b03662a1a2b5c11514f6026c54f873502da013c30d42df85be3e320d9c11514f6026c54f854f0e6a06cc5498099013a15ac54583f10a5e1ae44c28ce50b16175622c8b548ad7045453d809b028e2a7a2a7c11514f6026c1b58a9e8703045453d809b153e1cd45538381154620cc9094381954e0e0408a8d7114f50e0603b807500e6015c02980550f160e02247cf951df90ea63ca932284e316fc138433180f2310a043c08700e107ae549865529ad026e1ac809b01321f2c4e989d519462184ab8841f076e0f9453f831303d6045453d809701320d241a88369066107ae039807500aa01dc0298057022a29ec11d8a2704420d643e589d510c20ea455189d11332123c38e825716e607aa219c34908660d42247ca9306b21f2c4e989d51c5a2184a9295710752180c1da880915450fc632a865f19f50f4e657811c86bb1fa440c42579c9a33648728767022a29ec04b809d0ee22a5c11d871908b2124c54141eb954e426454d411583d62a7c1b1811500e601d402a807700a6015c12b8a2703d62a7c392877121ca26c464e8b56866303ac5284115954e01cc03a805500ee014c02b8257144e07ac54f8725013602741e98aa306ba0cc408a875716ae088453f8a9b13a20fec1898e4d0f620d443b3874f0e9a2ed414b85071e990f4e3fb81eb153e0d8c039807500aa01dc029805704ae289c392809b013202745a589d113aa393443087b12ae2107c3b483b70eca0fd448589a683d701cc03a805500ee014c02b8257144e091c54181eb150e) (ReplayFast.packedGroup 6 0x17fa4decb2d162e46ac32a801f164526ee2f185df104e182c194499381f216a2160c1e103b60b0412f4977895e1d3249cc3cb138d24be7cc873704a5109e25e825e8447113c12f405380a6088a0dfc053037d03b602980ec8037006c02984269103006c02988808f53006c3d444cd80a61332077c01b00a603ba428c01b00a62142494c01b00a62e22487c053003644ea1ddc0530775242e029801b206d1ace00d80530d651a56029801b0d291e26029801b0f111a3e029801b0d1d198600d80530cc10dee00d837a9207006c0298d0a91cf014c62048e18036014c48148a98036014c5b8488f80363cca43dc053257121e600d8053286d21d600d80531b6d21ce00d805322cd21c600d935a90db006c029905c90ab014c4bb48538036014caca484d8036014ca2f467580a6006c33a484b8036014c90648478036014c7a5484580a6006c832414580a6006c0a2482780363f1a3eac01b15191f360298a848f5f014c854479b80a636f2379c05322011b160298fe08d43014c855469f80a6006c81c467f8036014c6ce462580a6189232ec01b14e1175e00d88528023006c00845938036211a2c6c05300363e722a7c01b109512f600d8844891b006c0298b62890f006c029887a889f014c00d887880bb006c029805c87e3006c029887280ff006c029807e87a7014c42a438180a621d2031c05300c50ca6029887085ef014c5ba425f80a6349a12ec0531ab1095e00d8f0c83d7006c0298d0e837b118c67141b38e4e30aa0bfc15912f505061a6825f0691026e04d8e2a80772c0432a8b02807327fc3ff40378e562b2201ac6830d0e004a00dc03b14d60d6401a801b007629ac12a852d0071006e01d8a6b06b2006c52b803714e6007c52d8537007629ac01cc48721a5006e01b8a73007629ac01c8a5f0036290c1b283d28037006c53180350b6a3f149788056807300dc539801b14c600d43428c3b11ae4c640829567002500de01c8037148d00e600d8a631ae21d9c399803914862f8401a803b14d60d643e58141139100e601c803b14d6272468f40398072161400d8a631ae21d9c01a8141984236cc17b8e2f149500e601d8a6b06ca006c531823b0e66462401a8a5704aa254c698833d097a16a42d883d314bd00d601d8a6b14a600e452183650f96274c6518034807300e401b8a4714a6006c53189c919be34f404ec73317c100e601d81ea806f00ec535872b007629ac1b1803b14d600e43e44035806a00dc7d54039806a00e44e88c791b5900ee527809d14ae06cc53981410036298c01b803b02fe290c0b68a470e5a06f452f865f1f0e3d020dec01b14c605fc76a8a4282ff06cc5398141013a295c01a8037007606f4334865f14b6297cae78bc3088a033c0bf84911272229c08d8353190105fe0a0871b0e5a05fc52341bd8076027452b80370b26258c63c81410036298c01c8035037a297c2de826906ae291c3968dac837b00ec04e8a57006e164c4b18cd90036298c01a852104ad06ce0a0809d14ae00d401b803b003e035c52d8a5f0a6e06cc2c6896312ce33644538f410e5a291c9678a4306ae288a0a0c01b14c605045218731037a4ebc52f41bd8036298c04e8a5714a600d401d8521037a095e426848c837b00dc4978cd919be261c1248d79171629ca0a0c357013a295c529852f006a00dc06d811b113a337c869409d8036298c398809d03be09743ea814114be20e472c8ca51b1229bc328901701d21c4c1a892fd0379050600d8a630116290c8ac8a470e62293c01a803704ae050212ec01b14c6022c5219159148e1cc45278037070e2e1c2db8a5314be403412bc671114506f63ab8a66813b006c531873118d2027452d83af1496007c2a590a50b6e297c12e8a4314a6036c184915918aa291c05e835b14de18640de409d8036298c85285b714be1cc412e8a4318d2294c01a8037223a256c45380db02360d6c8ac8a4680370e0404e83290036295c04e80390076153c36e8a67089e1c143b383f104ad153e65e844f933a266c651844f14a60e0404e801b14ae00d401b8fc924c2290c52380db1731113e4708381013a006c52b8039006a2e1c632873706a636b452343d3806a00dc0f183d2870329ac1c08a730e3a2d2c00d8a57013a00ec4e889991be636fc53343f1905220ac7dc86968703006c52b83f1089e0e0400d8a5707e215ac2a78a5e8ad71a0c819454f949e1c8c2b543818702293c391854f14be15ae3e389d119b23d022a7ca4f0e46006c52b83f101fe16e48d190331cb2296c329801306b21fac19287c907ca2de2227cefd08520e061c08a4688530da4676438186c61c941c087cc87e3290c68f838193a226641f8409d813a29ac38e838114e6007c52d801b14ae0274535803900760d643e489cb13a231c466c8999197a1c1436e876714ce10a46d38a53022e29bc41a8f4114bd10a6656831301d2292c1db8b5d16a50fc601c803b0e3a376a1c0c09d14d60d6404e8a6b007200ec38e877120622d5a08ac45301d1044e285867f08f1027601c8035013a291c0898a73003e20cc06b8a5b14de297c3f286090e420d546838d14822702745238039006a00ec3b8872106aa1c145e58dac813b006c52b809d14e6284c529814714de1cdc91f8a43266a297c2db8862813b006c52b8737247e290c0a38a6f006a00dc00f905714b6)) (q (ReplayFast.packedGroup 6 0x5c39b8aca8d330a6c13a80d901ae2c744198b25259e2b2c578875716423d6444286f1006221640ac874f135e1d9c80842c78b0a0a6c13a80d910662c9406b8b1d0c3234544f289e91cce38b46fc8d7d058e2ad422280cf06da2bc429086bb03a639749b542758d322b2c13a880d053620f43d18a8f163e1c841aa881a8f470a6c13a880d107a1e8c3b88a2e90370a6c13a880d107a1e8c46f8997151e2c7c1b68af1031a2c3c23187050442206c1f28d5521e1206e13a8b250d322b2c17e880d24e2206a547ced50f45237e13a869915960bf459289b113ca27cc3d887630eae133c46f8b20945f3b5458f48df84ea2c944069271144236cc40b84ed0062212c4428b008f471a645658275164a20349388a21156a0d8417e88df163e1c843b887a32192205c40a8a2f18f2236c48a89b122221ec43b18761150b0bdc3ea4a2f956a1a64565829b101a237c5788047163e1dc413a92710f46205c1f28db300620d8439092271b5a08441108d5512871f4c37647a384ea1a645658ab506c2237c58f87710e420bf45928a2113ea27e472688610f621d8c888876104be1e8c8ba83ed089e23d628b8af091bf203413a927111ea2c0459287310d322b2c55a8af10ce2279c3b089f50e5a28847f386ed088a084491388df06fe41fc7f784590a2e1d143b38817120b1d8c42548f58e621a6413a8b25101a1bb41088c93110a0e1243cca4b16d5216e4df90fa8d331a64580873704ea2c94406927110b6280491f85c3161e2eb458e8693179a34544ef8c2112e2243479f485b8d322c04578873704ea2c944068a21156a013c84b835706d641445878bad10f221cc18387bb006240ac19a8273163e08843b884630e3e449467a8e908d331cdc13a8b25101a49c49678ab506d6218c63485bd161e2c741e68f9307ca43c4910863c8557078c7014275853620e458e8275028e2b2c1558af103be40444dc88611ef61a566e980308557098c3b88b1f0e62249213ac2ab163e1cc413a876704c63b9434c427585562c7c398880d04ea15541b78a0102da33447b8823b0cc214340958ddc8cc31cc474d8cd11ee208ec189850d069e57a4a4945558e62241213ac2ab163e1cc4406829b10722f3458e8acb04ea010c40a89f51c9a0f768088af08557203414d8839179a2c3c58e877105562a6c56542ab8ee22c3c406829b10722f3458e83dd0aaa2614155455595e214064cb8ce51e690f763b88b0f101a0a6c41c8bcd163a4b3c5788b010e3e1484a7f8ce51efd0a6e1ee80d90f8a14045928a8515e20a6c587855512863d3c3518bcd175a32e458f4555853649842aa8b1f0e6234b478e8241066e37343e1455587ba036414d8b0f24c22b2c2808b2515e21cb423187710cc200c48788fbf1b8e2c7447a8b2085373f2455a83dd0a022c9406c80f705362c7c3988dd30aaa2e1c01890f1163a3b0c580429b8a022c9493083dd1f9210e413180d91596198414d80308cc32ad49308501164a2bc4565867710062c7430186fc8a0349841ee80d90a023f2407b8dd317d9140693083dd15e22c3c06c8acb0e5a1f843fb8a2117da0d54189885b227e1d5c3b1876116421f0c442852d17a62c04349893b1b9a570c425884d0e622ad484b86611cce265c58f8c890a02111c34a485b8fc22c3c4ef8c211d2643244f2899711e6236c1e683550e5a0bf45108dbb00fe235442d8f4f156a011c87a8dad1ea209743b88c3890b71f8458789df18423a4c8648dbb089e27ac43089e511b6399c1aa82fd14422c045d68f3f10be2c74ae18ab5244e444410a825e87bb2a3c13183dd01ae2c7441683e5145e2a5c55a8af124c22b2c42d8f16952f2a3c5908b1f04c6035c58e95f315962bc480889b1132e3f2454a8b0e945f0f744168cc704990f7654b8d2d06a61cc451783dd070e035c7948ab51056393c7fb8b0f0aea3a6461b86eb006211140d18309076e44645804a978ca649845658a8f01ae2c741318a971f922bc455a85212022078c75f4a97a4c22b2c17e8b1f0e42035c58e8a8f04c62a5c5874a8f81ae2c745438b1f24c236fc5658b0f1526194c547876715371c8417e8a979ff22bc2549c77f14d52a1e3988a871bed2a3e415902d0e992a36283837895171d5c5924a8787ba477a542cb2300862a144974a6b9f0620a4535882c950b035c0308e7701b124be79b892e950749c41fd809a94ff0b7477e4a7b812202341bc4a77aa5e121a539d3b7273d29c60488797226116662cc8abe833f26c44d689971842067a535ca6b0f2209320a0c315028129be1d982e1010929b62d9916c92f3372490780cf203625e2535d4b90809299e1c0909494c72bc432a8af291ef23dc2298dc494bf035c80088330be63db487148f78a8623dc6e2490383c2076c4814583a8fe160a2e8c5210ba11936037864c94b70f946e3485b90b6404252bca4b2689294e2298a1e8be70de42f9801294a300c41f5908d1ed1293e2c1857f1d0a0a7c0af4a4b82be150c120802a948f11cc7b3442f8b52480c217440188022bca393caf30e5a2b32200c72716510a2e11a828a867f03a419f80cc849b10041264a458296243a521d5e50de128fe18d86f0947b076c43a49e184c62782511c7671ae251ca505c31300260fe4042415d82d2023488a83ad010a05741f149e18ed62cea098c0ff02624a224e3c96902d6) (q (ReplayFast.packedGroup 6 0x2bec023819f01d6046c45185b70546005c29880f7024206620cfc0bf161616dc0c68abf15f6015c15180170a622b5402380f706b6036c09084ff16de2d142d48653172a066657d8b370e3e063463c86f104221662090c445012603ac2d490530b5502fe2a185b315f6015c5a280bf165e20f43ec83870e361cdc59b84ff15aa3efc8088ae9135a067c6108b3d16ce3d1c0908e0c817f02fc398818d14da150c6fa40bf8a8637d45c385b303321afc6e48549017e3f020cccbc118ce040a0c7c3af2ba600c2033c2030489015e0c78afb00ae2cdc38f80d7003e005c0338b3d04c61b740cc8f5716320e5c29b8cf680cf019c0ccc0d7058d019e57d8057166e1c7c06b8b2f003e005c58c91d712c6393466c8d11088a019c3788ad5137e394c808405780ae2bec06b8b2f1616007c3498017033235ec0458b188333005c29886db1309063e0338ad515f6035c597801f157e35240c7873100ae1a4c83e418f86c2035c5978afb0e5a3e3c00f8017166e1bf466a86030d262c644bc920f114611148d6405780ce2b5457d872d01ae3e3c39880571e3a0884375844503822afc023835b07123fba02bc73100ce285c06b85b30a863bcc51d845908e651a401883b7031e14cc02b80f9047e1e5c6dc418f95aa2bec396920480cf1cdc033923f157e063c58580d7003e1a4c5978017223a30b44c1892280cf2c6406b801f002e063c5858afb165e1a4c39b8d7b130a399c033418f831e3f9c00f801714262c6429b80d71eae2bec39b92410331063e00f801714262c6429b80d71eae2bec39b924108a6063c0ccd49119ca26140cc418f9426063a0ccc0d7165e007c79e8016831f1cdc11d8a0e81fb02341ff8084807703f400b818f0c1228943fb8c1f0cce19ac84186150c2600ec4f28913034617cc17e87e5079a0d5435b87630832097c22783e70f45063e07e80170fca39b401dc0fd179a068c2f980170fca194c01d876710620f940cc818e8ba71d8417b419981fa2f340cc881b0076005c2e9866b105224a432a8a250c2618543b182f68077174c07e8bcd0346066440d8829002e195451286670cd6265c2f9803b0c2618543938a6308c61c141138b55889e1d8c12f481b8e621e2c3a28ee518e500ee07e80170ba6195451286670cd6066439d89971cce068c2f98bcd05fa1f9440687f70ca60f341aa818f1a2a0f944f389df13d64d647268c0510c220a4210872118721d8c3b087b1044a206c11393c907ce1c1401888851c4e00ea40dc487089e0fc403f854f04be241c475830d02f253e41fa45d38332068c2f980fd179a0bf400b87e50fee2c4460f85d30ece1e2c71983cd06aa34544f389eb1c9a21843d886ad0841174e3fb80fd183e2f340d185f3002e1f94329883107ca063a0d1c0fd002e2d5432a8a250cce19ac3f281a311fe279408b87631a2a00ec2e986130c2a206c12f8031089e0f9c9e241a39cce03f45aa87370346218a5b1c1931241068e37584450346420c6be803a96ab03f439b80170fca1fdc60f86eb088a34544f28e6710c6068c9af8afe83331d5c0cc4aa787ca0e32551c8750841137e06a80dd084d094639a836b208a08ec1348335009e04ac7c68823069d03f600f825101f902de26f823b24b202dc38a4a9380f227c2543c6d5002520a659489dd162517ce56689dd1591066659589dd162903f607e86530be61d5c59586ed0dd606645438653105117ce07e86530eae277458a85f30dda1bac5438829979a20a4af2879123e52a1e01695e693bb197c32a80d9003e005a2f9c653162a06660cc8bcd105a20a41ff87910be506664ee83ae81fb194c5518a87179a036432f8757162a1cc40cc80fd13bb15144ee4a879546007c00b86550ca61d5c58a8a8715264ada551caa30ca62a9c5e683af0a8a1d5c59589dd93ba1f0a553c653105a20a41ff85f30f224ec2551c65315462f3439880fc95471cc4329875715262caa54fc4551bc52a6e7938e7715d52a5e92f84790a1a1d32547c46f1d4115be52780cf0ade1bc44048211076a2a0e63587c882e7191c7428635255605cc4c54a2f8a6e44244a34931912e121a46fc6590ca6354c8348b008d3324a4889436f8eee123214dc04910d2121a13ac8031649005e14d827501b2035c58e8833164a005c3db809b0d322c045cf88df0e6e0dbc8b98a830dd6374c189843b018e0d2a46fcacb11be0a6c13a80d910662c9400b87b701ae2c7434c8b01173e026c49885bb1cde37346e94931853609d406c8833164a005c3db86991602035c5658b1d11be42cc5cf48df86aa0a6c13a80d905fa20cc59280170f6e035c58e869916022e7c34987b5079a1f443e98af10a4221e40e9936b019e30ca43cd0870d75206e39b86ed0dd608642298a1f1f811a6600b8043053609d406c8833110a026a2cdca6102bd005e13a80d901ae2c7414d8833164a005c58782c7156a166c58086931995166e13a80d901ae0b1c55a829b163a20cc59285430b66218c5658f39122e166c57842c78b76218c50b84fd1409005e1638b01002e114c34c82c71602005c5788445053609d406c80d7163a20cc5928b1f0e3e34444988c71015a1adc3d1c88500611a663988878802f3f9c1638b010b0a0a6c13a80d910662c7c34c8ab50f462bc438f80168f47035c3b382631eb22214ac8401784ea036406b8b1d0dd6) (ReplayFast.packedGroup 6 0x1f946f2451d893618342ec44e788523bf214ac7e1031e222c89f89e91c5a279447983cd052a002c185832d1b46037a14ad13f13be246c3f0881907de24341e6818f090e2e8441385dd02f63dbc1868154831b1fdc6c2800881ef03dc3a840af88aa114c2a1801f0f862a5c057414985323ab46c18bc4827b04f42de8863027a0f3406b80d90fc21a9c3fb818d04fa00c47178017110a052414a8757145a2b441aa82fd0e421d8c3b0851d13e227d44fc8c71128a393443085890f6254b48ba861507de0fb41e98329282e22bc460866d09ce07944f988f3132e089441385e3251a055228ec18715122fdc8648815282e2c54329817718950a5606b80d9029209f40188e2f002e0f343f0860324ea44fc1828d69054a27944ef89eb07da194c33488db1842218428a92f9079a0d5465482fd0eae108458a87611f8a097c0ee8aba831b04f406b80d90fee2b3c0c680311c5e2214407418d82b2147209ec04105462c14020857101ae2c04a0a8a170eae16641898b070b8606341b687c31cde04f421d84410529166602080d701b2505457683131b821f0c1188afe8ae3010458092611fd2218a28ac1871512113a18ec0db1575067e2a7893e82ff4bcc36140418082035c2b887310b321cdc0bf80170c1e1fdc2ab8b6f01b2067c18e85b70b860db41e6811713ca277c4f58e67184221840c385310ac22ebc06780dd26d614540e98ac906aa53da2dbcab3155e370455c431d82120c722b8c5710b33077c02080d70b6e218c06c827d0d2915c602093af02fe0c7228ac6691842246c4b8818f0bba13ce5d08154863b005c3fb85570082035c5b780d90c1e14c408b89e513be399c6728c21030e3484307853115662abc28a917123822ebc1f688e682ff155c1d7804100620c7406b80d904c605fa252d2f10d2d038e25280e3106112963ca8797263209340098e9925ee3bf48e58a9d0b5d038e12680b5905e11d477e8f770b5d01061e684a509e600ec00f80170fca14c40718619231627944ef89e91cce339448d8e2d0bba30442b888b7016a00ec071830b15de32448d88bab0082223a2b8c4a509e6007c00b918b13d238b4071803b0c3230444f28ce51cce2bbc85b8c911c4e35e2279c2c701c613cc252801f002e14c430c87f7239a100c39b8fd319b913ce20184f28a670dac0688dd289e7038c30c803109e61cdc7c48b6089e7038c252801f0062005c2ab9149228614c430c89fb13ca399c441855f10be111c5b08baf2ba2242a252c0e30c32036427980170cb2448429887f70aae2dbc25244f381c6036430c855705460ebc0188009177a548a252d13f079a277c6b48c21123624340c385d90bba13cc2468ba102f61b621d2c9f71c5a30443d48aee8713036c557431d863a0a8a0bdc0ab02f6055218ec3af063a50a47f341bd806205646e840e38aae1fdc07181bd002e007c1d780d9107a00c4696807912223dec1b58acc81c7155c151801701c6045c4f28ce5058e00ec5b441bd822e279473380e30c1e173c16387a481c7038c0de8b3081c7173c88385570712038c55b43898fee203441e836d058e34b411fcb2903832bcc6e08b10837b2adc00f8b1d0aae441c07141a38346015c06b80d9006220e4930827c834719dc02b419f9c5203620ccc9f1128a27cc73386110ac205ec2ee418f830e2434246411d8466555a05fc0bf03c903de25b8012817f0fc446040b78a46018c4a640a1839e028202bc0f7016e015c2de90a50e6202fc5258f1d00b70cdc3e1405781ee1cc405b8057168a2bec08e805b075e063c55f8c1b18aa2cf46178263184e27d43388ad506d609a49308a332b55063e02d83af016e015c2e18a012839016e57d80bf16322c2c02b8b4500b6047494e89f319ca42dc22c89f501ee1cc405b93af1ee22afc3388ad4823b2bec05f8b19161603dc39880b700ae2d141f2947b1e1629049d78ad5002e016c55f867112c627d40c790b681ef02dc02b80f7023a16f4431941c823b015c5a280f728f602fc59b8b1915f62c2c15184a5002d03de18987c300ae02fc07b82a31d5103de05f80570a8a3aa205bc0f7016e015c05f8abf26f62d14520803128f63d244fc8861074903de02b8017016e02fc58c8afb165e2d1407b81991e7903de02b8017168a02fc58c8b2f016e2afc00a8ae90a6e03dc9bd8b37292233944f98fe5110a2cf207bc057017e02dc55f937b165e2c645858da501ee1a4a05bc0bf1632015c08e8b4510ba2c2c0cf80b70dd6002478e844515d209041d7929b002e1a4c21b8d7d0e8a25443b38c2117ed067e02b8b6f017e4dfc5858b1915f62cbc9bd8b45166e0a8cabc8ce91f66005c349895f19ca0fac1f783ed037a25144c2848d0bba2e848239162833326144c08ce518423b1c0c7d02f17ed04862b88fe6823b02fc02b873117fe2cda07bc057168a063c58540bf95f602fc07b812122b20472090cb2f00ae2dbc5a28b3705461a4c63f8f9a823b03dc02b811d0b76314a08ec0bf01ee2b5455f873115f62cbc02b8b450ce241f448a86931e2e0ebca3d40f7817e2bec0c685b7157e0474398886315aa19c44518abf15f616dc3988ca50dda218c56a8047214a0d4c58580f72536036c72c820704061944839411d8b6e218c09040d386c2228446d811b023a36b406981d704b9048605f8b0b031a2afc06d8ad506b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df447446ab85d6073c2878012895710d41ea8b471602057c043c6d90f8501de14b829100ee004c255925d010d1a7e3b082228c5335c458f4559830a189221ac01706b22c8a208cf5d10810ff661c82570e0207cc2c9919687a70eac1d983d912410ba618982e505d21b541d58b6306a10e2e3b383130ca6143c40a843507161e8417286d526622d8c1d5438b8a1e08ec3c78f4d06a1069e41a909907fa030c41687971eb9055e00b8b2306e6220c4e589d1195a01e44cc8d2b164a055c1f283e921e20f9c5938677034e426441a92cb16421bbc4168b0f1eba217c3cb82fd163e37cc5b9846703e629da0d3c309076e055c0d3801716460d6444189cb195a0cb469589d31c5a01e458e838b08220bf417d8f5314421aec8118189037e0f4c4a389750ab218a21c5cb1d076e0dcc0ab90f1164e19dc1f2888313aa218400b8b2306b210841c586530d561ab44188767228d0e2e44189cb163a069c0ab837321e22c9c1f383e9002e2c8c6568d2b06b20c241db832d13aa21844e98e2d1392337c4e88e4d11fa2884210818103c60e2c5658aa90cba1ec43f88b1f14ea2c3c82686b109aa2bc4827869e8fe30c245548359076e0cb43b485f30ee6222c472885311690e2e21081e3156a0604510824707c22c7c15a865d0f6217cc5d088c71211069e1b9815721e22c9c44189cb00f22c941f383e9002e2c8c6568d2b04220d6418483b7065a275443089d31c5a274466c90b121322e8c0d38d3917462c74378844515e23254290848b0d761f340c4882e834f055c208801716460d6418483b71106272c656832d030201e4592837321e22c9c8589099163a1fc41f28d2b13a638b44e88e4d15e2288429082b50f621d9c4188653182213545334157802e2c8c44189cb195a34ac108835906120edc19689d510c227444cc88fd06e6106c20c8f79159623d417a87b321621bb4378871b0e662c7c578815710ae0e2a0abc181034e02ac0ab88af17420fc44948bfc91eb0edc00b8b2306b2220c4ea886108360c244e58cad065a06047bc91831a5623f41c6906103ea069c0558fe29147017c0f24883802e2d34591485f86e643c459386a7076e0c2400b8b2306b2288442f89d90f4e1cac7b189cb13aa2c9465688611a562aa421090990426060459090b10a721d6462d88e11601217e1b990f1164e0edc184801716460d6451086770f9242443fe89cb13aa2c9465688611a56108484c8181164242c43ac81bf18b64a7c58048398f620ad426782f6905f288432e82f709aa1aea40dc6e10a9d203e00b87cb16451886310835921ad1ff600f8017164601e467747a7877a1f9c00b8b2314421cac17e836318ee1f241be89d50aae21843b1876109f218923d2c7cb13921f844b8911b04451e8e18c95568ea33bf42d74745868e3c920cbc06d0b62065a36dc07f26990e8e3b7848c818b369c418874f0746150c3a7874d2b2608340528453018a16ba36cca5316a51b0e2be857901ca11540c8458d8fde22e42c646b7961214c401e46519596007c56b455d802e2c8c1be8b010c46188451087f70ffa1d8c328855d05ee32dc4678b5713aa21842f9869596ae275443089d11332272c656871d0656443c18593c904561c022aec6511602188c51086210ec60bdc433801716460df456586770f92272c4e88cad19b23dc4704833308b22bc4024855d092119de00b8b230e522bc2328cb010c4628843108763065223243fc801716460df410881bf042e0c2c5d190410ab22d7a2f9c7a7125206ae20c81ab0841170e00b8b231602036c616835f195a15842e187fd0665170e00b8b231602036c61685610c4628843108763065223242e1800f06fa085a2e1c0db185a1584311862106be32b43b1825f079a0cb487a81f7097913de67c8afe86fb0d8c4ec82fd13aa21841be836305fa27644ea886109f21cac4e88e4d0ec231e40118c5709ee1d8c889825f05ee1ff445e894b084206ac0f285f30b86183c47a836786ce113a2f9c94b0faa13ac1b3c2d306ce148a2e1c36305fa27644ea886113a2393439584f909ee1ff421081ab0ec231e4011876305ee22f462b81e50ff21d5c4d0825f2226272466f87f7171e32ac2e18bad15fe162c2c784e90222113c1698dac8b870f94349868526b232dc5768517008e3ac422744f987a2508a27bc72b06c627644e8876105fa31e401189d510c213dc0d587fd0841008e011802704c113de16b83e506c6170c5aa8b010fee1a4c27c87730eee13dc3b68cb719562e944d093590d0a2c3a2e1c36313b2272466f872b0fee1a4c30787630eae097c17b89a1089e24a441b84f909ee32dc65593590d0a2eb42c58afe8b7b0bdc86e45b783ca10821b3c3671ff9166609e81a28b131e4c34b457181ae2ca400f8b1f0ae22c1489a80410c0a2cdc419892f026a162455c95f3159e2bd482f82c716251626020801f01ae2cdc419892f026a2c7c59486050b12051c57a8acf136638fa2c4c0d71652007c58f8605105233c22b8c0d71652162455c85710fee20cc79b813515ea105c71f89871c9a4044876457181ae2ca400f8b1f166e18242b845898b1220cc7a74589a59e2b3c1aa85c101ae2ca400f8b1f166e1f943048d15079a27944f389e911e639347168af5202235ec0348b13015e2d4c6d34571966e035c59485711c7e2bd22b8c01f163e) (ReplayFast.packedGroup 6 0x4eec6228447030a12f421088c505fa085a08cc139002e2c8c578815715be0c4c0158b270cee0d643e489d31946272461089d11332155c5108175070a0d241a880eb01fe2ad41b89097023234c40eb8b1f08160b9c168440b8ee21edc3dd830b061a43241e7c6b30dfd0e161f282d085cf19dc00b8b2302720d643e489d3194600ac2ab80eb01fe2ad484b840b1bf505d600b815715be0c4c01581750f850b4659280171646055c56f831300562c9c33b83590f922724610916f16421f0c77e82991e562e1495985f104bb0f4c1a8413ba6de4bf2060c017164604e4565836313b2155c1be875716421a9c3d38adf13a2266433b802b008a288458f80c1164e2ed43b38887239604ec11083b50e021ecc63b413b87f63ab474e40c186c627644e48c2113a239344e58c710fc21d8c3b88761168e205c40a90c9150a444a015c0c1164a00ac00b8b2302722c3c1738a2106b2055c3e58adf139627244ea8c2d1842337c430914d04ba04ec0308643106a202459383b522a6325c20c88750ce606a42c7425d898604ee00b8b2302ae2b7c0608b2525560c4c1ac87cb139230840158805106a2c9c8b78b211012191474186ad0522512425a83c68183030409c8017164610d43e589cb05ce155c09d872b0e3a2b2c58f83e10b862ad2060c02b086a005c5918139161e1f2c4ea8861079e272461089cb18e21fdc59392711d264324060413b870a00ac21a8017164604e458787cb13aa21841e789cb185a45341738557008a1a9c51087fd15be2ed444381a50c42170c2de8c02807306d40dc9008805700e40158b25027210d412e403980562c9400b8b2302722c3c21a87cb139631c452e844516a235da015c139002e2c8c5878039086a1f2c4e58c2d07ca155c41a8b2721e20c4c01586030c8a3a0c36686cb1ace44540679097124204ea015c039106a2c9c87883ef07da10d440483d72556130c3fb8139002e2c8c58787cb13920b9c2ab86a70cee0b447378dd300561ccc04a8af1088a36ec72394cd091a253c31342d1802e2c8c3e589d113322c7c3b882d1048e2bc46f88739124a2c82168c01716461f2c57882758ee2272461089d1133253d42f6402b8dda087c11d802a8073005c591835900722c9416882751d060f5c36c4275807209d2168c039100a2c9201cc3cd0fee005c59187cb139631c402282d100721ffc3bf927085a304e412ec5570ab906ce2739032827306cc5928b01086a005c5918af10e521f243ab8b211392337c4e8899902ae2b7c09c8b27008a0c4c6248bb507f62c3c3b3878b163e118c4e691d10e0906ce58084350272316c5934139960220340d987b7153649c431f880f1012272c1da92ab195a04e20d9c80f13a231e40d986f5085e0bf4578801716461ca458086a713922754610886121921a24878831304ba1d9c39e8a611f81097600b8b230d4e2bc4394842f05fa06cc37a8c79139230844ea886121921a241f78e4d1602011488985130a2e121c6048f51008e2ad42df825d164a0b4440486d3076a35b2344c1831032320c20f81ad089e121c45d8c092a0d06ce58f8771101e27444e48c21102a266440b8b1f0ee210bc00b8b2315e21ca411283ef07da091c39c86a71442393488985170faa19d40d98c390f9e1ee43dd859313961bb460580a9195a0844197442f95962bc400b8b230e522c040ab87c915be27444e489991842097459285f5163e32841f7842e8beb374c3998a4a885f005c59190c915e21ca458080450d4e1dc440a85ed161e095433a85b11f8a29f4272842e8bdb1dc41168463185612ae38286e114ed097600b8b2315e21ca43e489cb195a31c40ab8adf193a1a9c51087f70ec61d5c422913f16420f943b081490956189209cc32b08aa2d42097c0e106e1030621a801716462c3c51082e7168e1e92051c25d232a29da022c045164e3d7400b8b230146030458f871d025e20d459287fd15be45042fa412f964e1a2c7c185f4818301145938f5d0d12005c59185ed161e028c3298243086a44c483a845927e610fc5d28b01264a44b2022c0171646011458f85ed161e194c3b887bf15e101163778b25002e2c8c2f68b0f025e028c32984350f2e1f04022813901822c0209cc15f0a8e08d438c884908ed03065d28f6508b203ac91a8710808b1f040978435002e2c8c2f68b0f0146194c565872b05fa27644e889c918f230847a48d7315be2c84530806102be1b043638b01174a3d9422c80eb0e3208846d682590696011410883710272404c0604797886a194c40789c918423d2472146ef802e2c8c21a87cb0fc210d400b8b230bda2c3c05186531442272c4e48c7118423d246b98819045a2b7c590831314c21f0c0af8b01223624122f6c6530d0e1a143418b27110627246108f491ae62b7c59083130bda1f0a314c313078e0e2e5b183b2825f1b641fb81cf1eba3cec28380171646028c3298435025e1cac38e8629159504be00b8b23164e1f244e48c211ae61d3459040a38a1e04bc17581cf01464802097c12f07162c9c7ae879316422a2c03086d887170e2c36cc15715bd0e2e00b8b230ece194c1c5926f086a387a1c5c061025f005c591835910421b64593898f1536143c40789c918420c4c174838b0f42028c0e481cd290604bc6cc83508db3208459387670ca620544f98c9d110514ee29d89468d5b)) (q (ReplayFast.packedGroup 6 0x3c3db81f3065e425c1b48d968233026459280171646055c56f8359001e1edc08c81fb10120ed454f92aa83f71da444189d1133237cc4e98e2d1c9a00ac58e8a210c062bc4290813388c2240c35d40f581322c940ab8adf07b220240ca8bbe8133003c3fc80f5079a003c21a8017164600ac58e88fb0f960ad44ea886113a638b44e889990fee49c452687e70fc21ecc51087670f16221c58f81a50e3a1d849e480991932113c1f8825f120e0fd449c40f5801e1fdc93889ff07f6003c00b802b0fee49c4420882a810f1e6c186853a801f005c591802b163a021c44189c918423b3c07a8b1f217a49342438c09091a24f44e889991396267c0ab8adf101a04cc5e682cb102e0f9418982f116421b7419f835d001e1c74524400f845607ec0078d3686bb091c392837126f2292219fc017164603fc9478351159608843928a4885e30c4c3e18efd14fe298417487a0859700ac0438133101a2f3407a8b1f02ae2b7c3b3877b16421d3c14c9020826703d458f80171646381c04340f591062724610815715be021c406802b02660f9418980f5179a20543b38d711ba604645e9885b0e7a1bc4a14874c81eb04cc0ab8adf06260f9407a8ab501fe3a6478a40f58b0a021c09983ed002e2c8c0158b1d110627246108ecf13a638b465189cb195a0d6451081e319621234243889705e24034165844901e90bc60ab8adf05e22c0218ac3cb1a7e4a3407a42cba01a1b1407a83c9251904ce0158b1d010e220c4e48c211d9e275443089d31946055c56f8ccd1032205c6418b0f0ca61d9c0998ab505e200ac58e8017164628841658b00826703fc0998efd1d324c4c6b1413381fe0c4c54885af08e64c4c7d483511d3204cc19f8165202d0b2e1ac89390212078c8068f09083e03ac1e482cb0b9a19fc0f88efc85e304646e941a781f231620cfc72b04c104660d3815e810f2c9c04382e6801b20241da8de2801700340058359200a112402888e0810f021c59280171646055c56f8359164e046436e871d16ae1da43ac89cb13a2267c4cc8df316e608840cf81ed25290b261ac84bd0bae231412f88d5042e0f2c34a419f82ae2b7c510830706160c341fd835107a609e43a484ef085a067c2504119810e046457842b3856a272c656900514cd046600b8b2302ae2b7c1ac8b270f9627444e98e4d1c5a04641da82c907f60aca164cd4d16490ace0158b1d0a421ac435d8653082a3acc65d4119802e2c8c1ac802b163a1f2c4ea886113a638b44e88cd91c9a1c8c159811909aa146c26990231c7a1ac424a848b03b6118c27a867912fe21ac02e804905e2106416b91128567005c591835900562c743e589d510c2274c71689d113321c8c510893903c210841648521192a15cc35d81b9031242443dd830b061a0f3a08cc017164600ac58e815714420d643e589d510c2274472687230a42299c15982fb056206ac3ba87730db5021e3ab8315164204641e680171646055c56f83591106272c6568086866f0c342a743158fee005c591802b0d2631ea173c045163d0b463ac825e84bb1dcc43641198232057a03bc0770e99069e08c8b211516005c591802b04aa14b408c8b21034e2c9c8638d5100562c746108cdf1fca0d742c78b1f07ca03ac74c41a782ae2b7c3e092af040a080c1fd825c82e719240b94119834e04640ab8adf05324e843c8874e834f04641f28b270db2069c59288831392308468c8dfe834f1b642f4802b002e20fa08cc1190db105d603c8e18823305d408c801d0632298414c8ead29061e4c443819326de1ab422a86f10432019c1a841758232055c56f8a611d5a520c0c994b9003104e60c98018823301142ab801d00562c7400b8b23164e04641f28139164a49c421a87cb1392275461088611032431c7a38adf13ae237a09cc11907ca005c591802b164e04e43e589c91842337c00e93450a5a0954863858b103a116409dc7671ac504e600b8b23005600741a9831504824d141a68f250a5a095486380eb0e3648aa08cc01d062a3a6412080eb06920d4c09c8b2502322b7c5308299027504e600b8b2300564d142968255218e3c3a08cc353002e0cc459140fd839203f2022c0450056129453d81190272055c56f831306a207347aa92db0e3104e609c833704762b2c12082210232005c591802b163a10d402284a5161e194c5108b4d02ae272c4e889c915be30b463c8cdf10b63f045808bad0e560bf412c8213042a1bc42228d7d27762bc430b904f09bd04e608c8017164610d402284a5161e194c0ab8adf06260d2c0758f651f862c0208cc3fb0db1011602286d881834cbc2388718808b00ac58e801716462884968831307f61dfc5da8795002606941ca8b0f008a365c1a8835301d6071407d8bbf156a0ed442081e32556374c26187cb0a5a27244e989d519be328c43091e51a7e2a8a022c01716462ed411d8acb0e560c4c968879500260fec9ac8241010a07141a583530f9e2744726876700560f7458e402b802e2c8c022802b02ae2b7c08c80c106262ed41fd8a75263234a2060c1190cee005c591813906b21f244e58cad02ae2b7c0158557008a0c4c1fd81a7164a0f3406081b3156a425c6a085c282332c9c08c8677002e2c8c09c83590f92272c63885570aba44fa02fc3590f92275443089cb195a017c1e5900501ba31b43de830b061a) (q (ReplayFast.packedGroup 6 0x10c0188f4f15e6094c2318ef916550aae38f80d71622118c37a801f001614dc021953100621fcc02b804100f2418c581891112be2cac2ca80eb259e035c0218031159a3de41b68f5907ca321a076c0430062035c0768b1116522b3457984010556194c01d8057106620b4535958707ca0704a90899c8557118c00f800b0a6e010c018858b12ca257c595807900ae0a56419892e81db15c400f80d701da2b245778ab314aa105c37e40ed803e002c32a804300621fcc0768057077a18244b082ab155d03b6931801f0016010c01880d710660a545628a15155e24bc1318a5f15ee139436e81e30caa0edc73985051226245c67289971c5a30e43ad91b320ee03b214ac6551e3625820acd1cd015d052606b82c7239902be50b80d7029213f414a8833015d052600f80d7140a052405dc83301ae010c7cb40af808600c402b83bd0b6602ec0ac8911015e035c700429591ee31920d1ca170346035c5678b29008600c41db83551ce653ec6698ab88347035c5949263008600c448889151c9a18dc1318079058e10e402b40d7852a068c02082df0b32035c2bb8ab081af068c021803101ae03641e289110e6a0ef41f5810906ae1064177804f1ae90b7e606829581ae097606c8043146d08c63b8950e83f7010c03c803082af0814354414980ae1a4c02081fb160904d635886b50a4222c207ec75700ad027e28785030da5010e520804280d30214490806b0326273a021c0430c7a03f403483fb01ae010c18981730c9a04d404f813d177e11ec0ca8018827b06841f141359d5a0a645ea40fd80d20fec6a380fd029218f402140fd80860c4c7e0806907f60c4c04f80fd06a208f41058ded032611ec00c40fd80d2351c1fd80430626030c6cb836d11e203f46e4810681fb4c840e68bb4818708241c5820a813f01a406b83fb00860c4c74c82411b4e365c95085750c521dfc102894280d3010c1898fc1013e015c0d1800f01b21fac0218313003a05cc06187c3218e150c09e815701fa0a645c280690e9d03f602b81a3026a03f20abc36b259e050207ec0d927c227cc4cb89f910c227d47269263038203f431b815721d20db4808835505fa089c1a48af7142a1ec41f2875b06f507065958b291aba2c420abc63721d2404417e8809155e0ed44e0413d8e62295a08ccd8b27c103f69318a730c6d030e04f80430626015c3e18203255d027e3fb8043110a030c04f87f701b2003c9d886591c4a18243f58e14818704f404fc0430e62292c4b9406985ce1e82021c3af06e6010c03480d9013e030c02b8041160a24dc50c800f027a1a4c12e8b0281870ebc08c409f8626027c2cc808b04621f0a04fc04300ae01a406c809f075e1a4c89f89eb10c203f2034c04300ae0ebc04f80d70d26030c4f5886100d203f60208b03079a0b1ca774069875e010c02b80d70d2601a4061c2df001d01a6021805701ae010457f83af16061a4c00789e91c5a35ec5764043875e003c3fb81a308060a540218b0302ae030c59481c101b1010e20182950fee068c0348043075e0c4c1748e6f01fa2bfc1d787f703463c6406c8119102a2c14576850113e50ba620182950fee068c0348043075e003c3028157018603645e683a51029055e1d7815681fb20cc1fd882b05d203f47fb42e990661dfa173c3f705d10b2e3c5833a852b100c3fb81a3013e0ebc1898e6f125e24943e187d30e623a741a680c7088210ec85041fb958e2c0c57686fd156104fe29886591f3633c4557409f827e051c09f87f703463a0414a8d47075e07ec40188630fa240ac1b583130b8e027c1a58273874e1baa04fc313025609cc119809e852b0dac1d7800f0626456411d8f0b0826365c1f280eb01b225ac0ab8afe84bb1f941e68d151ad2380c4ef878503c2308414a840f103104fe02b8041075e003c3f2902b06d60c4c3e283cd027e1a4c58187ff13ca339412e802b07f614cc1a5922915fd0976815825d027f04fc02b425d901a4ca209fc73706d64ebc09f813c83f7003c06c87eb0fee068c0a38bcd175a4f844f98ce503f6537c00787eb0c0a0e920fdc7f7034608fa0abc55702330c4c39887c31d36077c7378dcc81eb00940138332818720cc061409980622b9a015c0d91685005e24f849b084d003e007800b01322c9444189cb195a005c591802b02ae2b7c1ac87b7107e4e0440283b525560cac2708b5080a31d4c3a78509078d002e40681570132003c005873b11da1fd4173802b163a03d47a9805081eb02645928883139632b400b8b2302ae2b7c1ac800f0f6e28843018809076a4aac195832d0986062415a825e80a3005c591871d1106274c71689d11332003c3d9802b163a014435886bb05ea076c246892922f1014600b8b230e3a220c4e98e2d13a239340158b1d04ba1ec2022c2fd0e3a4f2421081ab03c2197434c400b9642011458f80f500162b2c00b8b23110627444cc8725262a272c656800f0f6e2aa440689d510c239340158b1d02ae2b7c1ac8a210ed22dcc17e911304420dec18983fb0a321b6c1a881ab124226aa005c045163e005c591871d048e2c840228b1f01322c9444189d11332272c6568c2d002e2c8c00787b70f6a00ac58e8a211be62dcc3ad8119160207ec3ac95d106b2002c12f8329119212f410b8425065601442af41fb8442220c4e58cad002e2c8c0ab8adf06b2) (ReplayFast.packedGroup 6 0x10402b87310b3a003c02185571766098c398805b0c0a14c48e6804300620c241db8121186626c406d838920222aaa00ac02d00b6035c0218031002a00ec58283b70116456455894ef158e2bb4a04905b122500ee016803b01c600ec00a857080770054016803b1426068a01dc0d7005a16cc629802d011605b4868803b04c6016c06c800f0cb2036402d8043006229447c88d0c8077150c2d987c316d611cc19c83450b55005605d915d00b600ec290802d0dea077c05d801501da007c06b804300622ac4089883300ae1a4c03c89831c79044e93080ba81db0dac07f85bb16b22a4408987dc802b02ec01686f500b6035c021803101b2284c151800f002a0b1c55840bb81ae010c01880090dea00b40a480ae80771bd4576802d0b66035c021803110c60b1c0ac8008805b035c0218031005a0c2401d82a3175a02ec57f8f1915da2c1402180310546003c3f9805b01ae1f14231871f12c241ec3498cb9160e0a5401540bb805a00ec151800f00b6181406b8043006202ec414857101b23fc467040bb8082015c016803b0546003c02d8605008600c43f980d701da2bbc05d9261106603645e68f9a8177010c018804100ae035c05d800881db010402b802d00760a8c007805b008600c43e289dd01da02ec01540ed92fa18143f987a91e9100ee016805b01ae010c01887c5037a03b42e3803b005604d41c340ed80b600b40de8aff13ba035ca04812b01da1a8a095c02d025506f601681bd03f604ae12e8f8d04d208ec39a836d0cc2462409580fb1e0107ee020805710661a8a0dec02d01ae171c13480d70b8e010402b8bbb04b900ee57f8ab1076e00ea090c3b70612399c479855f1d720caa027c4630a6e2e4201dc7ed07d63e4a016c03b259e00ec016813524c100b6027803b02da010c0de8121005a003a090c043006203643f6805b0cb2048400a8aae82db05b42aa404f80761f14967804f03fe07ec2b8802a83ff0dac39a861a83f7010c01887ed00b62c4c55c93852bc503b60218031003e002c41990bb00ad00ee0fd80ed0b823d3c12e801f001620cc2b8805b00ae182406b803b00860f3401887f306da38844f5886103fe54e456482fd06aa10847b781d3019e4daa0ffc05b0c12010c0188e2113be246c4f287f30a6e258455285dd142a054c18488b90dbe1b842a787610ec60ca2076c25d01da07ee12e873110ba07ec09ac833026905fe3c5871102fe3f3a0fdd15b0fb104d600f800b00b6035c02b803b0c1204d40fd8982837b035c06c80571b0a16cc01d80430379063600f800a82431dc472489f313ee140471684d081e303c444340fd83c228f2060c9bb0c0e177a05ec60513d9016e06b81ff008600c400480430062035c1db80bd03fe063408480fd159a0d84090873104260304525805a84271cc4021953116063ebc2f2412183fe063411c80fd808600c43e280d703fe2b3407e8b29046200ac0c68361015d03f60ff818d0212035c56682fd06c2289402180310dea038c06c87ed07d63dec4898911122a236c47e80791c9a418402b87310b3a2bcc3938439001e011c9138b2b04c6052c6d682131072264486a40e3894a038a05ec0fd044e02f463481ff031a04243988158817b063406b81ff159a0d840218031047e1c9c5798047017a08846d688d91a5a20cc03c805681831cc478e40bd81ae08fc06081ff044e1c9c05e84590e621c52060c0eb069e0d3412680e90f2a030205ec0d71622063457980bd03fe2b341b081090b22258c4b38cd9114e41fc7458445019e05040af857f0242160211fc1ff031a08e608480ec844f035c0c681091606010402b88330fba171c06b81ff159a06341b080af160601047208056817b035c05e8b290f7206340ff8acd06c22894021803105fa1c8411c80d907d63f6c6d989f313ea27e44cb8e4d10c21bfc38087b10832107c11384e9099e0eec0eb848c8473035c05e81ff159a06341b0801f001614dc0578b1081fb035c0ff82de817b1cc406b81ff159a06343ed87df04722cac13180fd008600c441980bd01b2003c6d9853713ea19c4681423983fe035c3ed87df0472015c41e8041003e002c58185370b662c4211cc04300620b2c00441ff83fe035c0a380570082284c58141ff81ae2c4411c8b2903fe007c0058537047e015c4199260847f2c44021803100762bcc68e807912bd07fe1b580d71d3e08e402187c5047e003c0ff802d805a02f211fc23901b2035c11f423984720dac30e825110423e3211cc0d7008600c406c823900ae00ec5498f488473035c58880d9008600c41f58735047202f4129800e847308e40c68109009e1cd41b5833484a71754044418d81ae0b9c0c68ab70556094c469883301b2010c01883eb0fda05b45f28b03144a2ecc05e8b2b0aa654c40078bcd13e627c40cc83b71e5a23cc7dd88fd128a0e34372851d04f62382129c0d705ce2c440c68ab705562bcc02180311652094c38f846301b20fac6e38b2b0e6e4b3caf442e78556051c0c642ab831a0aac12e801f01750b7e0218c4c846308c47bd42ab81ae2adc0c6804300623d3c4198008831b035c55b805700822c0c2e082ab031a257459442ab81ae2adc02b8041259e2c0a0c6c0d7156e015c0208b030b82010c0188af3142e13f401d82ab0319094e06b8ab7106657cc566872110662c4400f800b0a6e)))) (q (q (ReplayFast.packedGroup 6 0x5bc00987670a1e143406585af002a24643e589d113324b843ab872914e62cca04dc31307f60ecc00f809f08f603dc04d409f86260fec0368e990137216c376406d87f60c4c00f806d07160eaa036c0150626007c1fd806d01360b9470e82e101860eb41da8d9706a62ed4329828901d601a4406804310821afc3608685013e0da452c93bf0b42161c5ef87cb139627246388cdf0ffe163c27b409f802a0d4c00f80af189e15249df80430f96272c638809f0ffd030e00f831307f601b404d82e5176a030c91e8a7a818701b400f8921032a52540a1831307f6026c1708d9706a60b9470e8bb50ca601a4005880d00861b04342854929162f7c04687cb139625142ee809f86fa15ea04dc085053a01ac490406d87f60c4c00f809b052601b204dd36f01ed01b60368f5d176a0a34189801f07f6030c6cb809b01f6049c096809f0025026e0368f5d176a01a4087932101363124083410f802a0c4c00f83fb0186365c1b8801d25b61e541ca84771c15026e00a8043277e007c3ab89a118f501b600a806900da0dd2046c015123101b600a8313003e0fec0618d9706a603ac00580430ca61a5c0368b17176e34544f28ce51e2101b600f800b00861f2c4e48cdf1e22307c63d4069802a0fec189801f00162d04046809b176a01a407b829304123d7434b8351165e2c64075811f236501a61fd831300d20d44537831307f601a41a8808d003e01b417083ab032605bc0658dd280db0fec04d808a80d30fec189801f00d20054075809b176a194c0468b4107f60c4c00f80910c520b841448d9706a6043c74b9495124201b40ca84bf02262c649238f65025a15245854113802a2d0400f800b0d0a169407f8b2f1ece2afc58580db25a9043e00f83fb012218a414483e3002a026c70e801f07f6024431482e11b2e0d4c14480eb176a194c5a0806d033a068425f8113189e03fc0968549021d044e00a80eb0ca62d0400f8abf0b42044c5978a7b1b62040c2d28f670d25044e00a865316821b043428587021f2c647b28b0a813702341fd83130136043c08991690109044e00f892100d6064c7438a78821f00543b38b4107f60c4c1a8834b044239841a98795166e455c23e409b811a0fec189801f01ee082404d835081ef0eac09c83b281370054189801f07f6030c6cb808d25b62cdc3b38b3d04f20a3417280130a1e1dfc04d80f7020e04b40938841013f027c09e90db00322efa07bc313003e0fec0618d97017703fc057409b802a2d04189801f07f6030c6cb83530dba03ac0f88a350016010c1b48abf020e21045ab8c491396274c585899f194614c43a4875b1a7e4a541868016811b0fec189801f011e023404d81cd038a03ec0828bb5141600740618d97264202bc23b9354815f00541b8409b87f60c4c1a8809b176a4b8c0e48c7c8137005418983fb06960d4c1a8822116822cf43b3809b1b8608cc74c8ad5166e1c9460e93b681370c4c1fd835126421c3c3858f71072a2b543758015003e002c5a0872b06260fec1a5835306a2088417e8015163214dc2118b41146a11142298afb16161f1c32094cd2776274406a8c7912160962021c0430e12007c9c74043802a1ecc021800f24e2026c3f28b41015e1d9c443878b07fe2cdc38e8313173a0054021800f0fca49c404d80af110e1e2c1ff80bb1682007418980ed157e0d7c59b87b501d6041458c8c0b15f503b607d807281af09943f140bb808649c4057878b0136221c1ff87930176520c06b8a1f06a20d2c12280d984ce3ec206bc043013649c4057888707fe02eca41803e8177010c04d8a1f24e202bc44381c502ca010c93880af0f22026c44383ff12aa47cc952407780ee1d3a057c043013649c45da804301361d3c14b874d24e23d74283869706f20ffc045c01510561044418405b802a477c20893588087007c4618043011605ac14c874f0086007c461808b02d6287c0b4816300b625542fb94a702fa01c40098feb14d1010e045801f1186287c05780bb075a0ec4707829112d22ee406c80d7008503664b481cf03961804a4b80cc81af007c4618a1f0176383c4b480d7177102ee00f88c3015e298400f88c3143e02ec71a8f030daa004c0e781cd02b902ee05d80d78fc214aa05dc0af003e230c50f86d5017625a406b80cd14b20e641fc80f681af007c46180af01761b5401f801300863c0a05dcb81290612dc2f840af803e230c50f80af096e1d2c19340af803e230c057860112aa25a2057c01f1186287ca248b7f138e451494c86ab1e0e0eb202dc5ef0e9a007c46180af02d617bc0b494d5003e230c057816b0bde058c286805a815f17bc00f89551185010e045801f1186010c0b585ef1701010e00f88c314c2005400f88c30116287c3018b4112d202bc25b86010ca619f45978db1157e0aa40708042815f007c54388c28117007c461808b015e007400f88c318a202ec0e781cd0626057205dcc51003e230c6f0810f1fed02be25c80af18a2530462f40af803e230c045c16902c6154425c9449298201c4253801280b7270c2708057a89201c2021c01516162d0406787b5188a010600a8359168100ee4c18d7a80633a9c007402d8ee2140200ac01500b6155c01d82a3001e181402180310fe600b43e28041034628140a4813f015e00aa020c02d002a01040a38056807700b40459159002a) (ReplayFast.packedGroup 6 0x4f40a381390ebe1d7404f825f0942277c184913f013218242204209860e052424d82090c0a00c224fcdd30131082604682090056126c09e84a90eb6127a254c7bd060e052426784d30abe30b44c186b10cb200c21d5c27925560eaa24fc4a902721ef43db830906160c3404c802b029204fc0be916f100a27cc4f892ab1cce251424f8388895304e4015830707ca0fac947809901fe0d4409f817d100a0f5c955898d1db5129e0348098841305240c6860509361ef418387b7027a0c24185830d01320fec07f928f072a3ea41a8815701ee0d4c110875b0eb21c84104806d132a25b4616849faba2158400d855e8937126c1188121029204f40a391bb093e0b463ad82d0893f08c4090814923760c34185813d028e12f43ad849e894330844b880c2893f0c341858139046204843db8149028e127c0c683a4893f1ef43db8605002e17644b68e6719ca2eac2af43a584620524015817d1ae6180c1d2449b846204843db81490fee0c2404c83cd015a01a4015447d867241b42c08453010605aa238cb4f02d511ae0a483878cb214c46b7436b870e0dac00941378a62181409b8da28183251447e83930e860a04060446984c6522400744418672374a21ec1e103b6088a0f5c3eb0fd207ac4c189f1103a1e043c1885083d70c2447e8945071a41840f582810a7a211a05ac24d0f2a129405a4439906a323a21ac141018e0d321cac4a521fa20c4919839500250e8e58c8139174a2c2a1c8c4e90a6e11ac495892d127a226c07990350bba176c3f784c509450ac630382b0854f1d6c3ac81e112060bdc1d141c38e521f3c4e98e2d192a076c44c86030a42070c0c68fb513aa21844e48cdf13a2393440691d508be22a43c482d7246d0756234892b125a164c114805c835b0fa40a887ef07220e3c20c841b054e0a043de831103aa06b400b85e2885f1b748c99366884f1b743be8bfc882b3bf453f8e511d5903f629b8b5a80ab148488987b105ea015423084150cb6121c434841701fa078c26994c8882f1aec81182b18c1621d202ac5210f620bd415891130926122c2698ea5192a1aec32d86570c16015220ac5210d723ed407e441384420942208c5312256462a207c3091ab5102e12087d688071f1c4e58c2d09d6453c26586748803133c3d843ff806a06ca08ec21902390fd638f840a864b010c192409f8c3e027a19ed0b1291d016639480588377075c0dd407794c201da178c33d05e10b1e34182c687c7173c32540198b9e00620b7c5cf02dd0f762e78bd287a7173c25f43cf8b9e12ea1e5c5cf098105c62e78170801f17fc00743c78bf6003a0b5c16b001d05860b0800e878b12cc00743af8c76003a0b1c163001d05a60b4800e874f17dc00743998c6a003a1c5c4ad001d0e2631c800e870f1a4400743858d02003a1bec67d001d0dee33d800e86f318c400743778c5e003a1bac62d001d0dc6315800e86db12dc007436b8d1a003a1aec4a9001d0d1625c800e868712c4007433f92d2003a19dc54b001d0ce62a2800e866b1fdc0218ed2864f1fdc0218d14804b1fac347401b804a006a011c02310f50c96612813883830a540e0418f8fd6063a013c02710710c6600e8c16862f14c44f141998a62066202fc7eb0a29016602c805e837719ac0dd40e781ce149a181c47d02710bc61a1874485df009426f42e98e5e34d2077c54d0671000600080ee830f1fac0c342e7804e242a170c7eb1b9d00a6014888e85bf00d499e411d863204720dfc027037d0b2e18983c6858f150c46b42ab8a8e353a0b9c31902e500de01b8120855320d434542a3862e057a14eca2b028d0a565e881488513333c0a3428586b200aa13dcbe3028d09a65a4811284cf0d640ab425d88523bf433740a1a51e028412e42638bf2003a125c5fd001d02ce391824b08c6272466f90bf01661e143c38930846f03fc2148efd206619bc01a8237064a097417182eb01d210f43aa425d81fe0da41a64253829203dc65d812c84a31c74380420981ee055c3908208848b1fb440c424381fe0c9211fc0430272381c59b4015802a412a097c015025d08e600a86b6846300544de4227802a3302098c0150261071e00a81c680a700540294213802a3752105c0150dad082600a830283ff005496941fb802a0a120efc0152781073e00a93d4839b00549ff41cb802a3a320e4c0151de906f600a941e83470054899417d802a4e020b6c0152565059600a837682bb00542a04159802a20ea0abc01515a5052600a8b2c828f0054518413f802a20fa09ec015167504e600a8b40826b0054420412d802a2be2095c0150b95048600a8b16823f00542e44113802a2c22087c0151579041e00a873881ef005459a40c39d9e243422740ad8a5e18643ff8e0313ca277c0f181db1cce339461089710ac2163c826890d11cd027e1e8801f83c2380a005cc71003e002c1e68c15015a2b8204dc015003e2d045738bb701362564710409b802a007c0058b170a6e26f40218b41176e1762036c015132e32743e4830280d30fec189806d06a201a41058a79177e0b840ab87c30de210ec065406986260fec036835100d2082417083a1010901a6036806901360c4c1fd83510e16090c045409b802a01b418983fb00d248d439c406986260fec1d9819300da0d2c1a98351044201a400f809b12de08ec119847b0116)) (q (ReplayFast.packedGroup 6 0x34e07f848f06a101b600a808d027209fc07b82fd0e5a07fc01589e10b0a04f43ac875b0d4e051c1b0804700da0fb41f780d3136227cc3d88eaf0a2e1f5433a831705ed034e45089970646109c1de406d808e0d843968dc7238e118422e89f300da474406942cf8f820c1c189866f013243cc08740c1802a023409c81ff04fe30c478a82411ac60d243cf82e50181059e13f802b04ba059a149c3010695059e0968f7101ee1c7c0b389f31b6602641898dd31dfa080c6798013020a48d20b3c10f11e6265c524822102ce02641898351020a004c1018dd282cf0edc0b341ff802a023409c827f005604f41f281ff2926026414982c101ee471c4f988f3037a09741db8167021d0b0638c8f771ac641d4607429388b209fc0ff809907ca00ac096920b01ee35c4239815701d20bf4160810501fe0d1c0818013021e0b8c1b0820f076e084414942c18aae0f940ff809904fe00ac22c812d241603dc6b8847302fa04b40ab82fd08b2482c07b847301d21bc437582110e1a0d341a983b70527106448988f3131109fe12692ca844f19a47758bf6809f05ac1e3403b81320c241f581130fd2051c68980db06ae23cc027803a84071f0477e829329c641bc07f80c083633bf4090413380f225ea097c5ad087e11e2060cbb1015d01ae1ba837900e1013e47f89f3009d00ee04c8113065a103c477852f180a04840ef837b0075013e1c7838d02a2052c39f827f04be207c336844e8077050c1e34015802a04b200fc0e9025e44f200ac08d0272005401580c1027a00ec07b87690dba063400f8149009e26c44d789b7137233944cf8e2d10c2475c09081b100d604cc0838c668363052429087590eb61fbc0a3810f03c638f42e886b90c06182c3a4865b0cae202412f8417076a113c167841c809f063409e87ef01ee1b743b4804f0a86052480881570a421c7c0d88df5088a114c0c8845911a237ca0d8c149027a03dc3b4901102ee055a0c8c0e9020625bc34b85ae82ef150c3788dd3043a3a14404831b0b0104ce0988fc4818304f401d80f7002a00ac0c6801f029204b408985210e3e181429887690fde051c11c9063130626bc099404f846204b4027812080d737a480c8fc480770054015818d003e04f404681390eb61d6401f815700761bc4060831301d2081c04c8095043e01ac15f880906aa180c1f18991076e05dc52380b521fa0f4a0bbc2fd029204b429081470242417c43c876d08790306378803f031a1f0c0f580c107ba025410f806b057e0f8c40440c183d608c43e186eb0e361bc401f81570dea06340af81f1053e3a1440480c107b2027a060c3b505fa0d542ab82110eb21d6c3f78149028e02641ed831b132205dc113825f06520424466888d045e096446c8cad01821d1c199403b807e055c0c68149027a064438d86e9025a14840d880e90f8600ec0b6820f03d60f74538856d255e4afc40441eb816a0e5201dc7c30a5a04b4222818d02923c540af8121022618142af8c2d007506c6222818d02922d3c08985310c0a157c4ab8c2d1c9a260c0c681470d5e1a6c21e86ba832300fc0c686ed0d4a06c4074820708a611440c8821e836306343e181b1040635842058713171a02bc41193408363087c0af806f032301ac1f18190807f1ccc6798d7104763dc43758795086e2e3412680e9007e0d420bed0c308ad005600a81eb022604f43f4880d0582026404689e102721d6c0be81b104120e920d8c60302ae044c3f48149028e14c432c83870e3604b42908c11130a260c4c389811cce25147268c212ba2301c2ec86af103a06c448743878dda1bac4df86a509c220041f1806b032a087c10383b08583005400242ad9e2a1f0c6b085a31d31005600a880d0e66023409c86eb027e1a92140c23b198900560f5801f086a0054140808d02710a064068145827e11f200ac099003e07ac1c38435048e04f407b86dd002a044c3f48149028e36cc1f589f313e227e47dd88b911fa218429a83b7071a0e3c13f82ad05021d642c9854f05820514467841d0cc608ac3d69392842704e430c8212886b04f407b846b02250e1e07b81eb022604f400f8149000a026421a8387041111f6401880507124aaa21ac121046250421dec44f05a10eae3998ee683d7023409c880d027a126c0a4814701320edc18886031d0a0e6415286590eb207aa188c80d02f90c3e26183ab1ff504de23e83c681370ed41e688090271007e046809b027212a409c809b003e1ef418480990226043c0158149026e33c4118865904130cec6e941378c0605f204dc1370ca6026c0c68149003e043c0f187bb060e127c08986050612447404c895112b630b41fd8bb517ae229c4c183950ece403435d80f701d61eac5cd4137813604dc2a18e78826f06340a4801f026e043a04dc18d003e043c0a48231013604de08980db026d026e0a487b7021e08c404d830709421f0c04fc15f255e00741018219015e10d204dc18d03c604e43048e03077a129a00fc7b7029204f40a382090226027c0c6849f046212b409c80690ebe182404c809b06220c3c1de801f002d12b618384a107b306341fd87c302be4abc0b98203040a20241a883b307b203ec00c449f8a860c2424f409f8412044c1838da70412044c04f84a9893612861848098893704fc2f4409f824204240a48209022600ac0ae87bd0f6e) (q (ReplayFast.packedGroup 6 0x5062fa815f015e09040a0429783ba21d2149c339052641b400783c709b24c92149c3390afa160436084d904c509c63f58659171d09ae37586f10e3608445414265987e0e64188426186da098a12dc3450e9908e614b8b7c846b209c2ad854e840f086411a87a2823716e401a8efd0236264a100d4c112aa004c19f838504c505961b6944912aa05920fbc77906dd01b63c6806c83331d341a1807082eb33cc19f41298cd214dc231812882d701c40b183c682cb01ac19f811f86da0df4131411b8b723292048c34304c501b61b6874c807705d4572403380d22ba200fc04302722cdc0208c9a802b005404681390066044c31f8c5b0056202401d801f00da150c2d88a7d1cb237d42a482df13fa024423c406d81ee278409e87e90c7e048408d812d0e3e37c42318999241627d41f593e117ee026432983132556098c1e3835d071605a4623816b1762004a00fc015011a04e40198113027a00ec07b863f10120ed462d802b13c2007c090806d02370ce45fb89f3132e2a54096406d82ae0bf407b872118b600ac3f48147025a041c6f8846304e226744cc920b021e21844fa83ed07de0d84210822d089e0774168401f8c7e150c2d88a7d1bea152400f403b98b618fc404802b13c201b4163854300760192036c6f500560484036815702ca1ccc05cd189044d01b60968809048e1cb417e806502be0ce4525801d0cd2165c867851301324abc95590cd298a0f2a032d3451bea08045a7403b9ae2524c6984033802a023409c813d0eb600ec090852f00da02e4019802b0fd203dc3b486dd025a2a54231871f127632e44ca920b204e01943398c2d07da0c2c1868c89088e014a019c13d01ee1b740a3818d006630f415482af106a09343f786030f3a20b416183b70612194c45c858d12da0fa46038a450bb102e6036808d0272005405c824d087102e600a808d027200ec036812d044e055c39681210236190c08f880905fa066404a801d08ee1bc4015813d0fd214bc49d89e103e2358c10282071bea39fc3cf949307660b0ca718143074e03ac27185130f6226c44d689b919ca308405c90f705e6014a0ccd3f308a2518c07486e90f860cfc1208d6328da083a08fc02b13c200ec036822702ae0484096813d023e1bc4222802b0cd21fa4396852f028e0bf45fb82e10b2e27cc0cc8e6711b6339416885631d8e413c0548485097a1b9445c81fd03ee096a113cf710e66299208fc211005604844f0872d023d046e01589e10076048400a808d027204b408d86f10dd6084438d873302ae00ac08f837710124aac0de411f85fa2fdc2cb89f311b633947638485023d046e01d806d0aae4fcc22b8f710876374c0de40d3897a0b42036c03b011a04e400a806d075202340488015027200ec03680930242155c09e802b13c2046c06981bd02cf0904424801d01d253146e983dd06ee092c40483a12556083c29290cc81a700ac3f4812d02ae1cb42978759037a374c069833f08b62fdc170866913e6066417e8e6711b6165c242847f0ac602a4173811f86aa098208dc09100da024c2ab83190dda1bac0de8dd3087649aa069cdd3044e0cfa049c03f0e660a02036c121025a1394047852f0aae04f407b86dd0ed22a54231871f1336266467b891d13ea194c036802b1afe01941bb81091012047c9778db30da6026429292aa80db04f40198ef9055d01963b486dd0e3e118c67b8a95133624742c881b7133227d43f4906301624324473403b8aae023409c8015027a01b434180d301263dc412e80f7021e1da40328dd30b4e16bc04c811b005600eca1486f10432040c18483c5047225ea08dce31259500ee09e80f70dba1d643ad808d0272005401587990a221b3c364880b076a00ea032c6831dfa007410c86f1285234140b380648127055c09e8015011a04e403680d30d06155c3ac812d04d64b2c149811b088a50a4150826501d603fc087804706c2036c04942658d0616bc14f843b04c90a86296853104c5046e09681570de21bac1088107053e03ac07f810f008e0d6c06d811b113e32b46b5429f9d321d42149c12d02ae1a0c74182930de20a7c1088efd0cde374c2d7810f013203ac023835b01b60c2481d429386ee14c43218603025a1cb434184e50b0a155c0a384452852115c03284230cde374c2d3810f01321b242af851112ae256c3cc8cd911f21bd483f846d0d4224aa135c01500da1a0c09e808d0272034c135801d1dfa2292135c3e502ae04b400a806d0d0604f4046813901a602442ab80e904ca02d4160802b04d61c2c14980eb01fe043c023835b01b6046c44e8c2122dd0a4e34185ad069a16e4057426b816a33146b082f1181d099608386eb2852115c682816789ba30f49c340d388b211d4286846f01ee0aa4096871f0056296c09680f70e3e00ac54c899b06fe03a4272809102ce055c08380d3021e3ebc83f40d381a615aa0ffc10f008e0c8a0b3c12d0e3e00ac54c899913ea266c6518995195a1fa42c2814707fe043c864920b07de113c24382d1112e0c52036c08d0272005413f81ff00da059c149879908f23184083801d087e1bc4136826b04ca08746e9834f054204141768012852711cc38680e906a2168c3e141678c6611cc07482ac81834af4149406d83fe0054046813904fe00ac4f0813d025a059c0ab82cf0182041c036810f0cde) (ReplayFast.packedGroup 6 0x109c217848d0b2607cca6e40e5800e05cc07281730156001c1ac80fd0f861f2c4e58cad28024d142298b53076e2b6456e809f8e52027c0c64173801e2bcc055800f15c2001c1ac87290f92272c6568d2b04222d3c3788111268a03a42b68fc302be20241078a71257d02ae0558dd302be4abc0b982191012041c95584550dd501d60c691d705fe063432a91d7236647545148074815702ac0038dd301cb057c12a8b4d1392337c07240ab800e003c1ac8af30e521f244e589d1195a26640e18b29032202ac0af825505464abc530880904221d9c1da9160815702ac0e081071e3d07060c68e850c8e0a44a249435170a114c1e74191801e0d6400381c316522bcc39487c913a226644e58cad14362caca6e8df103821d6c3ac8df30442095422c845d010606440838c6707f607220c8c083144a091c0f58e85043a2d3c0c841eb90120ed4955919508aa0b24186800c83872bcc39487c913a231e40e18dd283bf21f47f941c395e61f042a1815f255e070c1088acd244e0f6455b41c38e660a2a0ddc30b066d037e6bf8b10815720241da92ab08aa1604067826a800f003c1ac8557038e04fc79b85e9216206ec1f58309076e001c0e1826513e627c44fc88f3193a23f44308d2b065a460c68f9061071a24e40fa82170156232c44880de83870b7c5f38af283772b845728ad90ed61ca41388399100506b60f18e3f056210820d3c7f302a257ba0a0c3e71f9504a613c8aa6824f07e412b80110b260bf44d3892908021d92022c593097a011479041118a8603f60f584a5016a03a4418847311b9039600e80e9031a47548d9845901d608f4120864e813f195404f40e18b6a069c2d3858916b9027e0c687c913a638b44e48cdf236647544e88e4d01fa01d664a81c308be06a415340658b4e11cca34402f86d24882007c63f187a003c31f85b11fe900b638d8cf31265003e03a802b0242003c3e0833902be1fac334802d01320c241db83eb1e92433c4f8815711fa08cc953402d82be0ce43e08121025a18fc01689f313f2265c430802f0b7e049c0ab83550e5a0bf403280f7020e1dc42318129152a1c14075813d044209cc1a8406582be1f04525824101364abc20c86e907ca160a017c121025a050401780f6805b19a43f58bf71b162782007c075005618fc6e9809907d60484096800f0cd2370404490cf01ee11647b88156801f02641f583b70fda0484096806513e627c44fc88fd10c2077c7bd814302ae003c1e390ef0ca63dc401680f680cb0fac3f68db3103227843b88653101203dc130822700c900be6e0802e80eb01d43e0833902be095404f80e1022206ec4f98c9d01ca0da41198219069a0d2410780fb1dde0b8c009411181c2027c2df810900ea057c19c87c10a5a155c51c828515fa040457587291ffe0edc3f982ed139627548488947195a23f44a28861019e443c5278211088a044439d81ad05b2068c2278fc31112083c3a3950a837713c41888669058e1d9c724874d21de358a070c09f0b7e01d412a815f0c7e049c1ac893301ca272461080e10376292c0d1880912aa15bc143c4d9255506ee95786e90add049e0af8219255d0396499939081c30ce433487eb0b7e057c00e87c1023246d45fb8fc307ca1d9c38c8e99069244c496e850b024e1b4a04fc07502be07c412a8339169a27444e489d519b2337c430809f052e28e41428afd15820404575872905da06ec1db87f310ee424416a8d32813f1f0404f40758c7e374c03a85bf055626a4361857901d2038407286e908aa05b46c0820f050e51fc20281e71cf901d66e98b4d139627444e489d5195a336466f886100ea0a5c51c828516362bf4560810115d61ca429b8eed076e1fcc69582ed128e21dc84881f905ab10ac2c982d509190a5e5a689c9184218fc27882c7062220243b3874d0e9e43bc15d8a030e323924409829680eb01d431f8dd31e6e0c041a29344852736cc13a8adc80eb374c31f934508a656ec2c0807520da0a4c403431189e22fdc40b83eb15b90c0623482630d8215f214bc29706be0c020e8c3f903a10c068da87eb19422c4a017c63f005e20220cec7f31b2501d619c819d032601d42c0429386720f1c03a9324805f18fc9558293005d0bc659883eb15c1075e20c81d708350a5e55991b51581075e0eb829685db1f3c4e48cdf106e2bf458d845f0cce3b12146cbf7102a19645884075801e3aac1e34019851a262c03a801884cb09940e342e58be23a6216fcae1116636ca163c2c7162a0b3e9228adc858f46d48ec9476858330fc8da8b10855b28fc2c0412b825615f209dc36315ad044657e8b3f054620241da828500561f244ea88611392337c4e88cd902be095419c87c10a5a04ec24584910b161644289865301d6044420d842107ca0bf44f78ad68223074c08893610da504ee142802b0f92275443089d118f2272c59f81f108b2118c22f845b16724d5456b82fd269206ac09d84851b5a067c11082d304221e8c2438aeb02021b9c8c8413b967200ac1ac87c913a2393409d87b0854300ac56b89bf1ca6444a13bc02b0e761db40d1911310fa2b5a049c02b15fa3ffc4e48cdf13a231e4394858503462cfc1ac83730a6e024c13b86db0eda1274333845f0a2e13ea13bc1b904ed024e1f282c305ea0b4c04983131ba62b5c12c8211255e2e5c1ee80cb0109))))) (q (q (q (ReplayFast.packedGroup 6 0x30848b7875907d64eb45088add1276013a007c00f0029007678a8d31048202ec74c401986f60ddc19d8262801f003c3538007003228b459f8af7160e1ca47ff89c913aa308443080930a6219040c387eb21920d6402c883707e2121c43a941711820f2421081e529b237ec22381ba8033003c003801d14720a145868afd00b21ca47ff89cb13a2266404985310c820c4c055875b04be0bdc19488bd1296006459c8df3007a11740dd401995fa2c3439486411ffe275443089d118f239343538f1526a62b5c17e91130a2e00641da8419035610841b381e4803320247418645003102ae18987671a4a374c78a80ab1ac5007600781030ed61fa400786a7000e04540b883590f924e744e589d11392194c189899f1c9a2664610916f219203841f281b915ea007436e884f276e017c2988947061e07f453b89490a46444a0b8cfff139230846b98653003a059e7ff89cb185a2fa44e48c211ae619b43ac87e9009d048e08386ea822b1dac3f48a1915da0d643e4939d139627444e48999184245bc07081b9160a4ecc1fa81ed128d040e49985e701fb4d4c81040e186261fa46e98f1526a6090405587190ece205c9ce83e50ca60a7c05dc0bb069102ae23a85a305c9024e1bd801d86ee0cec1cf83c6801f00543538007001e28e41428b3f17be2c340d18afd16361f2c02c872913a227547268cd910c202ac00e80930c8203843358f65174a06a422c841f1ee23f7a070c7cb13aa218443a841f08320ed41e482f7117a41640f2401d967e2bf439487cb13a2393466c801d01572c6c57e845f0a2e122c2228276803b0ddc3e589d510c2068c1b98dd3067e202400e9353063209040b383b50ca244c417e93490f3e06ac16186da801f003c055872915ee2bbc1ac8c1323b102ae00789330e3605d46e9400f800e1f1c4e889c913323084007837701561af41ac80e115de2c545898a1d0eb21fa436e824f009d0386a3987c713a2266435e829d01c21ecc3f48af718562cca070c9c9184251cc8f489d11332272c65690c9045a202495584c301fa2bdc599805907ea038413a40fd845a47a48648487091a1d6c02782f715ea401461c81ba801f1f1c4e48cdf1842272c6568c2d0fd6003c5f4835905da03f45778b150c82013a07ec5310fd62fdc33491b523b20bcc1cd8a2305ae413c02c864115a2121c0dd80e19552505a055c0070f8e272c65686a70fee0ddc05587b70fd20d645168af7160e2c5402c8809076a4aac47d84c304221bc437684450e6630645688aa910a902ae37a80070f8e272461089d118f2393405580e115ee2c541ac80591d2643246dd848d090e30246e9833f003a07c49a983190482059c1178ad122620bf43b3802704b1038600387c701560ddc4e48c2113a2336472686a70fee35cc3b5916f10124aac26180e115de287402c875b2192013c6e986f305ee2154276852d0926219c68d8d6481c30ddc00387c7139230846b9916f10124aac26183b5037202ac14e852f045a0d643ad90c9091a0bdca6680dd088a09aa027cd7322de06e402740ab8dea1f1c4e48cdf1842274463c8e4d160e4ddc5768aff22de47a46dd90c906b20f942438dd3181214b419f81f126a63a641178ac701d636b488984850b2101d624680d50b25013e86480590eb6088a007cb0723b22bfa006c33f009d001e055807501fa001c0068da6800f001c00780ab00ea038407e80f7025a06340a48121046214dc68e8dd912c6180c66c88091a2e111437586f1055a041c10c815e81c303f407085431e8e114c6338a8f020e14a40e0923b101212bc95540e181ee04b40c68149024208c429b8d1d12c6336468b84450dd61bc4066c0d7020d02ae0078075027e3cda03ac00700290036074845318ce05dc08340078156001c1ac8075019a040c2f387c9139627246568cdf024605c46d3800d076e04545a9400d9b4e150c2f387c9139632b4a0089d31c5a274466c8e4d031a2b8c56c80550ece1d3c3a680c5041a02943298899192a180c0f1800d01c22ab20b8c5e70f92272c656940113aa21844e48cdf11fa06340b883b70fe634ac0d381412122084437686f1020e1114123817315ea2bbc32a853723aa41340c8894682e71f244ea886113a638b44e88cd9031a148404f849509162c4c23081ad053505c68948ae28247063418383091b4e2b8c56c91d72a71040e03a800701fb0444072c78b0e9e3f3c0bf90ef0e662a044df8b4f01d23f0a066c075000e02ac0c6800f06b254c45708af3076e1ca43e49091139627244ea8cad11fa337c430832b034e05041088b4f019a2ca409191091c0a2c4429b8a2f10de2fcc37080a90002239a066c2110de211545a78007031a3f3c1e79345298a057a03ac0ab000e0634007835901ca03f42f387c9139627444e98cad1c9a3364716940100ea05cc18483b71a56424410880cf0a8606346fa8b4f01d2040c066847b02e219249e941738bce2b8c56c8ae50ed2015203ac5e70f92272c656940113aa21844e98e2d1392337c4e88e4d11fa42c40c6820b06120edc0d38141212205cc32a853700ea4754826894715ea0646370879a82e7179c5778b130f92274c71689d119b239340c6809f00aa1da458a40fda16206341ac8a252a622b845798b29052a2cac1db87c90dba272c4e889d5128e32b447e8e051332218429f8d2b034e) (ReplayFast.packedGroup 6 0x84403f810704323bf469581ee80ff3ffc4e88c791c9a029a024c007004a2c3457e8fff13aa21844e48cdf13a233644e58c2d0e5228e400786a717be2c6c0608b3929fe47d423181b71bce01fc2328e47299a122c24880a9021a180c28b880910ea0ed47978865117601240f28363084101fe03f83e5000e00945868b1b15fa3ffc4e48cdf001e030459c91f501d6111437886eb020e09b4a43407f804a2c6c0038b0d15fa3ffc4e58c2d0e52274466c800f01822ce42318de71392337c8fa94ff036e2f7c4ea8861133228e4353807f088a50a42328e47299a122c248874d0152043430185170ece202443a8c2b18720ed4370841d0a9e281a03fc0251636001c5868afd1ffe272c616872913a2336400780c11672118c6f389c919be47d4a7f81b713aa21846568a390de21bac1088107286a0a1474180591a56202457583b5009e01fc20c40c19636001c5ef8b0d15fa3ffc4ea88611392337c4e88c791c9a272c65687290e761a9c37a80c100720324af48aeb0e660f9c09d8ad705fa038472394cd0c0620241da842109aa040c176844f091a1e2445d8027244e0792081c0072bd21ccc56b8aeb14721a9c3fb8fdd10a903860648aeb15fa3ffc4e58cad088a0382064cb1b000e2c3457e8fff1392337c060803917be275443089d11c9a272c6568c2d0e5228e4353804f0c8203242328e47299a180c40483b5050a322406a82ed10ea10840f288bb117a22fc449844f05ae03cc01390f703760caa064cb1b000e2c3457e8fff1392337c01c86f513a231e472687290e761114378887d042204ec56b82ed05fa09640cf82d309121e243d840c1800e2bf47ff89d510c20304af48aeb0e663de456b40c19636001c5ef8b0d15fa3ffc4ea886113a231e472687291472013c32080a71c8e53343018809076a0a1464b841905da024c43a40a7888a1bc443e821102762b5c17e819f09120a8203fc2ed10e90096007800702060f941f783eb07da00940538adb141257a45088ad90e363ffc4e589d1139232b472689991842030440a807f0dea041c11b8aad06ca0324320866d091a01641fa80db10ea009c197407f9ffe27246108a09102a275443089d118f2393438d873b0d4e1fdc06486410cda0fc4243807f118230244d28167056e1d92060c7670ee21d343a78ae3285234c44ed40a7804a003c08183e50626374c53f8efd0406004c53080c129710096007810307da0fac1f7873b0d4e001c3fb8b4d139627444e489d5128a393463c8c2119be218401295e915ba2b6438d8dbb07e2121c03f88c1181226940538bf702e60ed40b386f50526091c08341678e362b8c3998ac306c60bf47a8840108421d9402388a2814f1d9c3b8874d0e9e2b8ca1490ef0e321bc415c8a02804b001c1f683eb07de0f94353804f0fd600945fb881515de287457f83130cda1ca43208edf07e2123474188c110120ed41ac805910ea009c210922f18d90096027873b0ece1dc43bb81f714c21d3490a893d28523a0c37886eb1012087c9558733098625dc58980a7004903063c7878d0182004c61880af020a34a2064c37b06ee0cec00c83c71bea1f0c1a280c88207003c00381031b3e36cc40b87eb009e364a081c7670ee21d343a794290de2084415c820502064084137816190fa087a081c7670e9e1d34a1486f105723a0c40483b50dd61c6c10287710f8e27244ea8c2110c24d240818a091032194c0b091b5162621f4564416184b6066419f8161078d040e02791b5043e1ccc58940b7816e1ec2070cfa50de102ee53f8efd04061e84530404f82ca0ddc0b9820106864aaa007c6a7000e003c858804f027a2cfc57b8ae5160e51dc3948fff270627244ea8c2110c2205c8648c8314462b441b182fd2692107c0c183b9234a505c1f8844b0806230417481e4809f003c8588007009e00ac51c8aeb161a2bf47ff872913a227244ea899910c202ec081875b0eb2038459c86dd084e131c22c845d02ce0fa41f3848d00b20bda0b3c02b161a28e40b3813b15ae0bf4112818310e2097a0b3ca39005609745608365076e075a070c007001e013c05d810315fa00ac5868fff13a2393439487590eb627544308c79139630b45758a390dea02ac09d8ad705fa444c28b80e107d20f9c243848d18120eec17b8f51084206040c28566820702ec0278afd00561a9c0078007161a3ffc4ea886113a231e43948aeb1a4a52b43b6876f015604ec56b82fd01c20fa408140bb809e2bf4015800f000e2c347ff89c919be274463c8e4d139632b43948aeb14722f7c0d18b1b0dea059c3ad875902e204ec56b82fd2226145c05d803907ce121c2468c0905ee3d4424494cc82e70ddc404417180561ccc7db41678dea2c6c0038bdf00562c347ff89d510c2272466f89d118f21ca457586a70ece40943b78d7102762b5c17e80e10072040e1f88487118230247a8804700b20edc2db40e1805602ee7ff952113a9024e33581a91ec9013e049800f009e0052055c7331ae234c41758280809f02ac0278ceb20cd013e003876b216202ec7ff89d1139239346108759102a36cc8648a1101c241ac8898517009d03867ff89c9184245bc0dc83e513a226642c286a71a624e1436e824f02ce19d205dcceb19ad024e00a800f012602ae3948d9f20cd024e003800f0ed61f1c4e48c2120ce335c85887c71392)) (q (ReplayFast.packedGroup 6 0x1c00283590042286458180e315fe027c57640e187923b5a010c021000902de47e838f02a20e3465687cb13aa218420d841903ca0b1445d88e3097a2a8405b40298b3e16242d6401b8c0a1a6c298855f0caa46cc68e8bab0036239c114802880231b7c3708593002224a449384d311521132064ce051036251a060c6050d36157c32a91d51af62eac00d85ea8177426400a40b18b72043a055ce6710fd02264e98e2d1392337c4e58945185a2c4c1c180838c0a157c2b0865523aa46cc6bc810b1756403c1c84021855210e43ca824c8037185c4da400f84924a7c05880f2800b003c0e3813f000a052401080f71006180c00d847d0fd619647cd812c8037006c007813f100620140d08007015500860418005001e052409f81c70df21ccc09681570a4240444db89b91c5a21840108f7b0131020e00d800f027e1d9c0444005801e04fc00d80890ece1be438d800706b21f244e48c21100620140d08005038e020c138847d01570f6c15f82da8113200c40281a10e9e1d3415d8bcf00e1020e39d87f7144a2c0c8828b291fb636cc0128ae116224aac5e78dd312aa3bf203fd56d2ba1002630b851f228d001600d800f027e071c00380050df20d6438d87330f9200244e88e4d00fe1d9c725847d261501fe3a7874d137e50a437840318ef21ddc061844f1022076c7318664805b324450e40058036003c09f81c7100a1be44018733000a2b847c292aa8037006c00a4021900611f4301802080372d344e98ca3139230844e88999001e071c00d9473027e001c6d9803100fe11f48588e49005a2b94571865306761c746f984590b5e03ac07f955280ff1fac2184031801e071c00d9473139230846d989d11332272c4cf8cad000e28945958b03220a2ca414a94dd05be1d6c6138d73219237cc36e83e507de13d43e683590626121c472830f05061bcc3a49005085a06ea00dcb4d00fe006c858800f038e001c4e589c9195a308416f8ecf21924944227808901061dac6b98db30cb22844055803120d60c1c1b1900505a1020e00d800f027e071ca3b808315c902269bb8cd6810730fc4018389075e01c41d5800880ff006c007802d13e6327403f87ca805b071c16f833d1bbe0b3a00dc00f027e071c00383730176200c301835908fa20143f583b52556130c27080890de207c4016808304221f2c41b852d139627246168cad128a3084135832b01ea0c340608e45014e006c0c390c9091a1d6c2c9844715ed030608a8b0681770dcc007813f038e02ec06087eb0a62200c30183590f9631144e589c913a625146108e2d051a0b044598813089203741f783bf031e13cc60340c1801e051205dc00f038e001c5838b0315fe367c6ef40b786120edc8148d2a814f14c430894d2814b05a41c283c681372c146fd8ab8812b0c4c94783f707fd01fe1ac8014804b1c74012404986ae0d5402440658072024c20f404f880202da01ac4d309aa35f2012c7cb13a2266461c89c9184247a44e58cad185a14bc5bd90c9091a121c0dd91550dc2164c8538baf09aa0aca00cc1fd0455003e003800f003200ac089806501ee1dc403f8121006a57a404c81071b6627cc4798309076e344c01240358032001c007802b00ca01fc09080f70ee2013c3f58095006a27cc40b83e50176374a04ac0611d06200436586bf0522512402880a50f82169a01ace670226013c29888092556025422280352196043a04ac6f10dd6041c10c902080ff03dc3b8812d0e3e044c2978dc108c6013c0b98a092bd202641da893b1972041c1f58db30ce6091c74889f313e2265c47e90790e0a0e341668a7680cb003c003801900ca01fc003809b285202541f2801d8626007204dc75328922554741839d1e29025602780610de21bac43e90a1137e2e143a7870b012a190c36580ef079d0256378887d137e2e140ab835505fa0844404809b07ae32cc0b083070be20072032c00f003200ac003806507ca0fac04c804f1ba60c4c1ee8edf1d0620249558089285211443a680c70f1a0d44113870b131a1bb2044c87d01290196089812d024200ac032807fabd21ccc0de4065809e46d404489f313ea27e422c8e671c9a21840328d7d0c06026c7b88f8102ad0196222848108fe1bc443e89bf02ae1d3c17e94b28093055c012c237021d00660078007004a2c3457e87290092029c03f80c100ca0324af48019020e14c411b94d91581032659c8afd161a013c955853111562b0401a86eb046e041a01ac5b9285211443a694c127e2255407c80350a1a16b2032c007161a2bf439480c107ca3ffc4e58cad00ca57a457580190e6614c43208ad72776533400e8d2b01aa03a421182e680cb001c586804f23c214c401a94d9158216e403287c10039029e024800f000e00945868afd1ffe275443089d11c9a272c47e8cad0e5228e439d87f700fe03040538b3901922bac00c85310fe64eec14281011a56069c94b80d51c0a460c0934019800e0ddc19d801906f60f1ca1481932b7503260038b0d1ffe2754430872901820ed49a48ad7009e14c445582371581029e5868afd1ffe2754430872901820ed49a48ad7014e1cccaf440c1901205cc301921e814f2c3457e8fff13aa21844e58c2d009e47842988e470c0620241da934900062b5c56093530e66046a03fc049001e009457e8fff139632b422286f10dd6) (q (ReplayFast.packedGroup 6 0x17c12f83d1108501b600284590f16272466f89cb11fa063458c90ef0eaa3b1413c865326b20f940368bb515d101b60088309180100ce0028b3d139255240194067802219a44e589c918e2308469d8763045a174c0c74061814a013e0368c8c808b06240c583328087004471d403f802201f486f804e807b0014008802b029204e411880ad024100e600883d50c4603747b74037802219cc9c181b51d29008600883d518ee0624848401b80221f2c4e48cdf18420bcc3d2401786f60cec8194011800a010a003c33b06d609841e38169002500160038011022600140c687f700360524302801701a600dc01c88d91222257c4c1803d054a0ad4010835306aa0d5c133810f008a04846bd812c80430bec0a4818d0c0a1a6c04c8021076e0c243f980f70a6230cc0a08419084230d44c480d507ca043c477803f0dc222da022c0ff01a210a40988fa724d900fe17d814700a6108c074803f024203fc947835102ae519c110821504b100fe29894331af100f60c681130292026401e83b706121fcc39d86050a62051c533851f09a613248118d790d62157c0e981e30242194c4a8810f1b7e03fc602891b0bc2050c078874f025220c201ec3b70c0a078405380dd029602aa01cc0050022006c0a48017006e02641db818d0fe6034c00381130c0a14c46168cad128a157c88e8445021e290c3788497042217644c4865304620d4c07f80d11f4d00de06980f7000a001c089818d06261f0c01b86eb285204b44aa897d036100de00280d3019a0182010c383034e30144c0401b800a004405d4017802a0046003800506b2005c35387cb13a638b44e48cdf13a226644e58cad185a063401c80370a624b5488e8605070603542af844500221bc45d386eb042234ac19583b5100a2024010801b007a2b745218aad01fe136c1f18195033603c4ac9874f137e090c42c403d86260fec06b8ead10b5008601c800506b2005c3e589cb195a30b40c680370a6218142af844500221bc4108832b076a34ac010808915c610546e94011800a0d6400b87cb139630b40c680370a6218142af92d501aa274c7168383223a32b403f803917f2272466f89d1133231e4726869b007e1c7401e801100360c744a38b15216203fc18983fb06a24a3c1108ad10e0636b4212848303a900fe0028359002e1f2c0c680370042272c01c853125aa03546168cad00fe2fe459987ef01f100de003800506b2005c3e589cb195a00e45fc89d510c2274c71689d1133233647268021031a2c14134803f008a0cac10886f100c205f45ae8767006d018637686f1000a0c4c1fd87c3172e0184756828712a901860638351246a3a72022c005031a001c1da83b710122b6c18983fb177e1f0c04b8ead019606540b7403f800e2c14656800506b22fe40c694ed160e4ecc128875b007a2a84296853f1ba62b6c1db8d2b232a011201cc00506b2005c3e589d510c2274c71689c919be27444cc8cd91c9a272c6568c2d0042063440683070f761ef4184830b007201fc96a911d0c0a2fa41c1831f0abe111434d80f305860bd48c9841907ca0b5c1288ab901121bc407f928f00ce171201cc00506121eec183818d000e2c141348adb07f600e458387c30472021c57f83dd236603ac0398351069603640574039800a001c50c818d0ed200de02a8aec802f00840028359031a001c0308a251606442459482950f9614c44e589d113aa30b465688fd128a267c726899910c2029c00b8b2b010600e48aa8e05019200dc0d281a7110e2b845da874d04721a5c5464037917e1b8425e8593000a063429883590fee24a401b8dfb007e0caa01bc3c9006e097c24682f5080100e60108b29000e00141ac87cb1396267c4e889991606063461680a7002e2cac4ea88611392337c8848a25101a0c1c3dd95310f8608e404293c9010e2c4400c80390126106a043cefd14fe298400987670826472a00cc30b06121eec5f98087090e1b6c3818c0926920062042c005031a14c41da831f0e0d005e002818d000e2c0c2989109144a0d6436e929527861da43ad8b73060e54c4186830b07f60c3c00b825f2a821d22030c00521320214002818d0a6220d403082af061220141da819d00420d643e58dfb139627246168cad11fa251c66f80a717d20cac19681a703f2035405b83e507ce4b2c4168653013e2ccc58a879b216d027e36e86e31626164c7a29008810b001441a806121320abc1848805076a06340ce802106b220340038a19160a09a458387cb252a0b644e589d117be14fc29e8cad11fa266413f81a716e613940514083800a06342988084807f079469c8126806f22b4002818d076a0edc1e4880902aa0ca430184990bc10086069800501c606341ac87cb139630b404f8be9014e14c44ea886113a638b44e48cdf13a231e44a286f5101a008496a911d0c0a0e0c04180d5162a2acc34d87ef07c200dc56480f905fa0c24185869d064203cc8c982588043034c010803f1655034e002800701de50a47e7403f800a0d64010809f01c62c440c691090e7600fc3e589cb0a62251c3728539185a2fa405387cb139632b461680d3010b429c06a82111b36158a01fc00501c6063400383072a621f0c1fd871707ba021401f80cb10b62e5a07ccaa1128e1b9406940f38cfe1b6c91c40ef800a1e2c0ef86f081c300d40708a66813f) (ReplayFast.packedGroup 6 0x4a3c12982fd02ad00660a480f7003202646c78149016e048465a812c8013071c004802d003600240e383590f9627246108145005a008c09c803116520bc473a818f02fe0ce43298603026d00c609c83590f962724610814507ca197c0ce811902fe0c4c0af81d50c0604aa004c02306b2071c01887cb139627444e489d313aa30b46568e4d1842328c4309043001200dc04b8199035e028c0db81a1222601fc862865c806f091c1ac87cb13962724610815d062630b48608725015e0d643e589d31946410c4e48c2113a226643b1877101e2063c3b083e50692088412887050f7600840d086f280130d643e589d31946410c4e48c2113a239344e58cad185a071c01b8097013e06640d780a3015606dc0d081c1033649cc38e807f089e002443288a9009900de1ac87cb139630b486083590f96274c6519043139230844e88999193a1d8c38e8761006e2c0c55b916b109a1eec0e1403781e2063c0dc80370f9500c61ac81c70062027c0788d8f027d00c61ac80230f96272461085e7038e0cc40188dff02a202cc6c782f0816706e41ac87cb13a6328c8218037939230844e58c710342087a018c9d510c20d646c783cd1345008e0e38023005a00c400dc01b0bce0d643e589c91842327409c8763016636ec1448761109a2c0a016c02d038d00c62ab83590f96275443089d31c5a272466f8c2113a233647268c9d0212071c09c803704561d8c0188a2516523f6c06f82fd222605fc27c84cc806324d432f827b0062046a011c0c302120d640e3812302a603bc04b809f035e028c04187cb0e3a03c400289cb13a200241f683ef0cc630b46568e4d18f21234227807f2022008a0a9c0ff06b2179c3e489cb02a60c4c4e88e4d193a06a43b0876302e228947ed8af31606444c28b884c82e3179c3e489c9184227444cc8e4d139631c40b8863704e237fc0a8833b07ca194c1a88c5d0b5d06a65678acd158e1c741e686190351048e7e28de90a16318409140c38212091c0e5803680370d643e589c9184204e4059835900362c0a059c935080e076201bc1c70bce02cc2f383590f9627246108c9d0ec604e40eb822b006e28a45948c230186046a01bc3590f9627246108037034209d2115caf315ea1dc449a413986b21f2c4e58c710ec627246108b11143a0cd40d081b70271072e1ac81c70bce1f244e589c918e23084050815d06264a3c1f280d7035e3f6c0b8d17f03b105760a98171013d054e03c815d15c102867e28de90ca6142c0ce83130141041e05b809907860c2407b81cb16c227944ef82110202301437686e1020e091c12b821702a623140b5c8e3029501ae0af903c807f0cec1bd806b007e05aa114c34504c5059e01580f70ee202dc0de8099048e01e4096899513e21c7c2318c2b02ce43840eb84aa844f166c6e9422386120f0c0be402380460be417b40b98e6608ec05c421f8ec60cd409cc1390d3d087641b869e829f134c53340c794c2450419f874f03b60a44035407b8a6e01ec335814f0946031a098c3810652232c0dd81310dc20bbc10b832e84271d8c3b0812905ed08364ec8b57159d082e1988ae283b7029408f801282cf19cc1f98244812306b475982390d2d00fe19d8090805b059c0ed401b8f96272c616802d18e204a44e48c2113a239347ed8b11052a2f943b1803f003502ce0b38087013e022401b80b28093012400a42059886080e638918b019107360e687cb139230846688767057a035a0f9c1f3161907f604f812f83e62c12047c08f0d0e3964082812e83f73f7404141cd839a024a0fac19f1099079ea41833e83a31b54009838503ce03ec0e84103812600ac1988aea817f02dc03c89f112220f0c1848147007221cc1f58db30086106c0818787017d00f601e811283e7183c0bf415d98e20c9c30c80c9814601e456d4019816e01e44f880b700f20fac7a4891121160572008c0110031007e00880c8801f00440074005800a007a0f7c011046907b60028212804b004401241eb802234ea0f1c0110821078600283a283bf001496f4041800a01020edc005047d030e00880c280d30014034408b800a022a02dc00500b50466008811883af004411641d5800a23c20e4c005072d070e008884e8383004492641b780223b3a0dac011217906c60088d32835f001427f41ad800a32120d4c01118e9068e0088e9283430044864419f80222dea0cec0111c91066e0028324833300146a44195802238120c8c01118ed063e0088e06831700149bf4189802214e20c1c00528a50606002830282ff004463d417d80223dba0bbc0051b0505d6002942a82e700440fd4171800a547a0b7c005035d059e002937a82c30014a264159800a4eaa0a8c011171d052e00894f8828b00449eb4143800a52ea09fc00528f504ee008929482730044928413580224a5a098c011253d04a60088b46823700443d741158022301a085c0111f65040e0088c828203004445c40f98022251a079c01109d903c60088ca081df001451a40d98022205206bc011102d034e0028158819b00442ee40cb80221782063c0110bc502ee0028b3c816f001409c40ad800a04d2055c005157d028e0028b0a813f001459b4097800a2cba049c005168902260028afa810f001458c408580220e4a041c00515a901f60028ae880e70feca45917680bf00443e489c91842)))) (q (q (ReplayFast.packedGroup 6 0x185465689451332218457f8a190ec61d5c17b825f0652001445e83df187206ec07c832b003e06fc946802580f6008e17e85b6801b000c005818d03fa000c1e6800b06b2063438e8b4b0ec206444e589d113aa18243078203133221845818a190ec60fec03483130d0a001441889c5110e472c08282210e0a11642d78c0f02da123a005c00306b20634004800b001a027c03e80870e3a2d2c1db83090a6e42444e589d11392275407c8cad11fa336466f8861221e069c0a082110de2111404481c9181612445f980a9021a239a006c00b00060d64004820b00060f341ac818d0e3a2d2c3b08191139627444ea8615195a01e44cc88610ec603d456e8005065214dc61c81bb0886007c0548c0b15b1002e00183590012150c005809f00fa1c741db83092122033c044800d0b62448c2bf400d813e000c5a589d31c5a274466c8e4d0e3a03bc0c680ad012e36fc0d680548017000c1ac80090416000c1ac80091696272c00587570d0a16c4047803b110e0312004c31300d20fec0c68e231ba6057c5308ead29061e440bb8193079e015a001c00301ee00b40018009024200340898023005603dc3b88147016e1d8c01b89e513ce277c7338e4d184206848f480d703ae1034227840104be188c84d40098006008c0248008801b000c0118357021e0d540ab802b01ee1dc405b800901a60034090812d02ce009438f89f313e2265c6388df1064e04f4301811d00d5008e001802b01ee00243538023022602fc04c802f005a000c090802b01ee1dc405b83cd028e00dc4f289df11e6265c6108c39034247a40eb8487037605cc19686e101aa153a01bc003016e03dc015876302421dc41e6814702521d841098329006227cc4798997187206ec0b986e111c100c60d091e903ae1232017c313022602dc1e6800713ca277c4f58e6711e6265c6108861008600b43b880d9034202dc1e681470ec600bc307853115121234243876105ee401406e87bb0376568c2b2402f8b0a1a9c00b8675021e070c3dd8d12800f044c05b8327022e0234301837b067608a40034023800600ac07b87710012034c006812102ce00944f88023005b1c7c096402581b22fdc329833906e2098c1e384d7024a1b42011c557016e1a9c6388cad064e0234301802303d6011419c816503b6084405293db08e21b52011c0b718e21d841938cad0ec61dc41e681470c4a0ca433485371cea27cc6728997187206ec196904d003d0036001802b01ee1dc400c89f11b66003200cc0b700f200366c78098800700240018093050a2ce451c871d16960f344e589d113aa0644656807913322184301876315d650143b08313000a0064586860f0c4605941948201068a001c58d8c39026206ec11288e0800f0dec01f8007001a485410d8a6880330a1451c8093079a1c740c88b4b13aa21844e587630ec2001403c8aeb13a226646568d8f1636006401084f9008a0c3417e82f507f900665a589d113321c741428a3901260f340c889d510c2272c3b18761000a30e42ab86a7065218940dd85370886007c0548c0b15f900162b985f3030a0bda001c0090032008c0778041013e06bc051871d169603c400289d103720fb44cc80030316021c08580251872121c0dd813a80070104078813f06262d2c4e889990ca60f9438e86a70b0a000c05580ff0b720d4462e85ac80072d2c4e48c2113a2266472689cb195a30b402080f107da06e438e80db005e000c01683c9056a0cca001c4010812134c001402fa00a029c3dd81c30ce900b607780630de6269c6f9876480470d6400c802f0f96002435389c9193a1d8c0118a29160a2c4c3b081f48047272c638876313aa21844e48c2113a226647268cad193a1dc438e80f101b20f3419381b501ea13540168129042621343ea8022805f0064004802f041a272c4e889c913aa32746388e4d184221843b1803114522c145678845079a010c3b0821305fa1cac42581f701e61ec2018c9cb18e21d8c4ea8861139230844e889991c9a32b435387710e3a03c41e6832701ea1354016884b025203cc011c1c32226008a017c7cb048e006400489cb18e232b403c8763005e28a45828ae3079a1d84094809501360ca455c830b1192085c704402f939631c43b189d510c2272461089d1133232b412386a70e3a03c41e6832701ea1354016884b0252070c011c1bf221d006600480190082027c0d78b5701e200144e8813f0ca626641898d8f010e19a419c837102c2098c1e3811f03b60d140b180771d7600340b787fa8033155c00486a706b2006401183cd041a272c4e889c913aa31c46568999184221843b1832701ea13540168b1329f6019c2ac402d879a010c0d087710e3a017c016862505fa13e2011c01906b2155c00486a7048e179c3e489cb13a227244ea8c9d18e232b44cc8c2110c20f34193804301ea180c26a884507ca0fb400d8763004600b457a8b131b76123451388c700423b4476e402d80be189401087bb061609440e18a7680471dc40fb85731572077417b401b805e01aa00cc3590012034c2a185b10036048c2f381970f9236044e5806f18e2039c00c401b8a8600242d8835901a6179c0cb87c91b02272c4e4806f18e2308407380a10033443430183268013071c00480f70ee2052405b83cd0032044c01e93350c3207b40878327060a0c4c4f383e51c9a) (ReplayFast.packedGroup 6 0x2c1ac80111886000c03c875715d60394572400b80060044002800d0015004600283cd06b2000c00980110036005c1ac83cd000a004c102401b8006064430780e31619005e07e893280270d6400180110026272c3e489330e5234c405a8afc802701e43ab8d8f00062bac57284a5016a4d62008c003000a002c49987291ae23dc4698876707ca3a246ff8a9315b1002e1e683590f9206444e589c913aa18546568c2110c21d8c07a804303420872002c18d0022004c002872b15ad00161ac800b00261f2c64e89c900221cac0028ac9141a18840cf87631099004e00b831300221c6c005818d000635c411d8f711d120d44219817f0766180c78282811eaa1d2c12540058022002c002872b002e0d640018aff158e35c47b887671d123bc40bf86030eae004a00bc01106b21ca41988ad880230014005818d079a0d6400181910c06004400b81c7280a013c030816907f2079a00bc18d00220d643e489cb18e21d5c3b183cd0322135465680f513aa21844e48c2113a239343018c9d0006211402181a107ca087c0098213109a07dc0cf80f30272077c88980611592081c19f4013960e2c0c027806102d2079a008c3590f92272c3b183cd0322135465680f500f232744e48103019207d456e40058016000c19c8005001b02e4499400b831a0cec005800d0e361cac6e983590022427456b4011800602740e6400d80160cec1e683590f9206444e580791ba60cec0ac80170f860c1c0e7400b8676000c002893312a6516c698400586b211042ab818d079a1f240c889cb139227546388cad00f2308443080f515d61d843b181a10086087c3e18625060e0082001c00300160034008800506a60d540ab8357021e006c04c830901ee02dc1e6818d0026044c0f181170c1e279473388f3175e02dc3b186e10dbe051c25e825707821d8412f401b87f60c4c039834b011603ec44340138016000c008873b031a0034090853701ee02dc1e6814701320c2400d89e513be0404602891b0dbe1b843b180130ec2211c0a580cd019623ac33389410945006e0058003000a0d5c087800d024202dc04c807912be03dc0c6835502ae04b48eb81490b7e004466d83270c060aac035801b01d208cc10c88251046564c107874d08aa0a3c26b81e900e1001600580f7005a0044005800d024203dc05b83cd000606340028113022e183c4f289e713d6399c4cb8e4d10c2348c087801f01320fec18980230ece221c61c8763034a03ec012834b03c605f41b486e105de055c17e8400804b30e43dd830b061a4f2437f846700a5008e8a0808a803f000c0c6800b016e183c0068121022e27947338d2313d621844ef8c0519ca14dc07b83cd028e0c2411181a70282078c06a86df0dc207bc3cd859311022254840401180160052002c0030012000c0c6800b001a048429b80f7016e0f3404c830900f224444af89950282004408788770a0a00144f281010dbe1b845f98052800b002c006812101ee02dc1e68147000606343b1832703d61d8400282f704be30e424684bd08ce1b8437f4011801602dc07b800d00060634090853701320c241e6873b028e00444f289df0202301436f86e10ec6041c009c6130c2a097c423816a8023042400580b701ee0034001818d024214dc1848079132a244400886a7079a051c3b1832703d61d84002860305ee097c61c806b117a238c1ef81f1108e12f40a588ff120223cc080891f17b600940df401180060634005800d024203dc05b81490c123764096400d801603dc05b8003031a0044089811713ca399c479800d0d0a007c009835306ae0344819810e803f1a140c680b70c1e14c438d94670366043c70480db04221bda009c00b016e0234001800d0d0a002c05b818d0022044c08b89e5132e23cc07b83cd002602641898bb50ece221c8e5810504421c0438287bb08b2344c058802880270034353800b016e000c0c680110226045c4f5886113be30144f288f30c1e03dc1e681470612401c11181a703c6344c06a86e1021e07bc11b88bf0046055a008c00b016e000c006808d0d0a16c42b48c3b020a27144438ec90025003600580b7000602b46df808c8017000c0c6800b001a03bc04f80a30e3a2d2c29889cb185a007c39d802f014e00441da83b7079201f41fd83130472022c756888701da053c0a14011801a000c04f8b4b139630b40c6800b014600bc05380871392337c5f9871d0a62007c1ac873b13aa21844e88999195a03bc406803700fa0fec11c808b110e069407087bb2792004201bc0031696275443089cb11fa32b40c6853106b20c2409a81a70282065419686e100e900be001800d013e1c745a5818d0016028c298801f1b7e02b4342802f076a0edc03e83fb06262ed41d68a79082a4b9c443815b038a0a443a591d30b5216bc03884370d9e1b2c271402f8006003404f871d1696063400580a30a62007c6df80ad0d0a27444cc802f00fa0fec1898bb50122221c8e581050442094438287bb08b237ec01485b9015500be001800d013e1c745a5818d0016028c298801f1b7e02b439d89d11c9a272c47e8cad01de0d6418481351a56069c0ca8dfb065a02ac06a823703f6049a00fc9d11332027c00181ad0306060437d8032801b002c001818d001a04bc001818d101a2f7c1e683590e3a2d2c3b08191139627444ea86090c1e)) (q (ReplayFast.packedGroup 5 0x1e3467f876308021ec40b4825f0a4607440ff400b862611043e18e2302be0a6416e82cb00221d4a003c003000204840a380b70e6633443b380070132002c089852f0026257c6728c7113e6084c018400b8002000c3998cd10ece001c04c831304763dc4744835101d604841708440800f000409980b6800b203400080b7000a055c0de82fd000e24448ba83e50015003600080b7079a462c4ef891b13ca23cc307853107e2123445788c1001a033432c881303ca009c704400d800202dc1e6817b02aa0c340be400b803a000a004c0010029001e1898001016e31c400c83270226001c30c8148800b000405b80031ae234c407e876707ca026454980d680030d640028009001a1f2c007872b0106002c000809280170014007872b010600241ac800d010e1f2c4e48cdf1842062c00180130015003e002800901460d6400680870f96275443089d31c5a272466f89cb185a062c00186f5001e024c0c680a70182000404182fd00ca006c00b807c80371f2c4ea88611392337c4e88e4d139632b41db8309028234ac2108dfb03ca22ec45e844f204a009a000c18d13aa21844e48cdf010e062c0018d711ee20f84009878b08b202ac03e80bb006607842c883b702821b8c37286670001003e002800901460d6400680870f96272466f8c2113a231e44e58c2d031603bc00186f50346075c0d0800b090e0fc4246889718122304009808305fa3d4400d8059008e003c01a82f6801f1f2c4e48c21034627544308cdf139632b41e482150842443c00781e4803700140444013862635c411d8f711d121164040400d800a000c009800d01c6024a009c729011100360028009014603bc1ac80030dea1f244e589d1139230b463c8c210342002c07e808305fa003441b81870a62113c246848710ca30247a880a700260f2417b86410c1a346c025401386b21f244e58c2d001a001400480a3139230840c381a1106e113c001800b01fa020c17e89d118f21bd42438c091ea2029c45d89d510c2274c7168421011202f4a3c400d800a0d643e489c918420824005400986b2001404487290f92272461089cb11fa32b4077800d010e004c049818d001201f41db83091a5606c400d80bb031207e43ac82b50e82211c042401b800a0d6400180890e521f244e48c21001a021c00980930f1601b483a871900b60d047e14013801611045fb91d90ece089c05d400d800600340888092801b363c005c00300fa05d45de8db2800b000c002800d0016004c0f9801787f601a43c580228027001400683cd06b20812006c0050006002c0068313001250146e98e2302be0a644aa94c500a200460bb83ce801b) (q (ReplayFast.packedGroup 3 0xf840ab82fd1f46108400486a703ca174c45e400b800202dc002802b001602340018001000a0394015400b81c6000a004c0030002001401580b7015a0534046400580020014003800902ae1cb40964009901a00140698001016e0f340a38003000e055c00481bd05fa002c089803d001a27c44fa89f918e239344308327022e084c0d584210c0607dc0e9804f0f620e14614400d800202dc1e68005101a001c00481bd001600f4089815705fa09f409081470346075c0d0805d089e12344a6821313ca279c4ef89eb1142393448d886122ea108400786690c1e00340bc8114801f1a9c00082fd0006051c05b80c70ece) (ReplayFast.packedGroup 2 0x800506aa055c0018357021e0f84000800506aa055c0018357021e0274003802a800b0004002802b0012005c001400980020014015818d016e0f340a3800301320c2403c89110016044c8c5860f007227944ef822311e6301406d81a7021e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314744 : (runProg 6 (evenMask 217) (s2314744,get4 s2314744 0) p2314744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h44 h54 h56 h58 h59 h64 h90 h91 h100 h113 h114 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3899,Z814,Z814⟩,(R u91 Z1578 91),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3988,Z1022,Z1022⟩,Z1802,Z2412⟩,⟨⟨(R u91 Z512 91),Z3595,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4114,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u71 Z1993 71),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1439,(R Z2168 u122 122),Z2820⟩⟩,⟨⟨⟨Z35,Z3245,Z35,Z35⟩,⟨Z898,Z3921,Z898,Z898⟩,(R (R u32 Z1613 32) u64 64),Z2346⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3434,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4010,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1874 u5 5),Z2432⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨(R u26 Z1277 26),Z4135,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u56 Z2028 56),(R u56 Z2654 56)⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2209,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3316 u96 96) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z3942,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨(R u65 Z403 65),Z3472,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1105 u118 118),Z4031,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1904 u69 69),Z2467⟩,⟨⟨Z579,Z3668,Z579,Z579⟩,⟨(R u91 Z1359 91),Z4165,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2086,(R u54 Z2707 54)⟩,⟨⟨(R u71 Z720 71),Z3839,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1487 26),Z2265,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1752,Z2389⟩,⟨⟨Z451,Z3515,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1949 70),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,(R u32 Z1392 32),(R (R Z2140 u44 44) u58 58),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u32 Z755 32),Z3874,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1531 u96 96),Z2301,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3903,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),Z2332⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3994,Z1032,Z1032⟩,Z1812,Z2416⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4120,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u71 Z2000 71),Z2626⟩,⟨⟨(R u6 Z651 6),Z3762,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1448,Z2188,Z2832⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3927,Z911,Z911⟩,(R u1 Z1649 1),Z2354⟩,⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4014,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1880,Z2437⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,⟨(R u26 Z1290 26),Z4141,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R (R Z2062 u100 100) u120 120),(R u56 Z2664 56)⟩,⟨⟨(R u7 Z691 7),Z3823,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,(R Z2219 u123 123),(R u56 Z2869 56)⟩⟩,⟨⟨⟨Z162,Z3320,Z162,Z162⟩,⟨Z952,Z3946,Z952,Z952⟩,Z1698,Z2374⟩,⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z4038,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2472⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2100 121),Z2726⟩,⟨⟨(R u71 Z727 71),Z3858,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u26 Z1492 26) 32),(R Z2273 u100 100),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z3970,Z987,Z987⟩,Z1768,Z2394⟩,⟨⟨(R Z472 u90 90),Z3522,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1965 7),(R u114 Z2583 114)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,(R u91 Z1409 91),Z2144,(R u56 Z2807 56)⟩,⟨⟨Z778,Z3878,Z778,Z778⟩,(R u32 Z1537 32),Z2306,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3226,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3911,Z845,Z845⟩,(R u32 Z1595 32),Z2336⟩,⟨⟨(R u71 Z313 71),Z3418,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3998,Z1039,Z1039⟩,(R Z1823 u44 44),Z2421⟩,⟨⟨Z532,Z3615,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4124,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2005,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3773,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1452,(R (R Z2194 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3933,Z925,Z925⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨(R u1 Z382 1),Z3451,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4021,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1886,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z568,Z3653,Z568,Z568⟩,⟨(R (R u26 Z1294 26) u58 58),Z4146,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u57 Z2070 57),(R u114 Z2675 114)⟩,⟨⟨(R u7 Z700 7),Z3828,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),Z2250,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3324,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z963,(R Z3956 u100 100),Z963,Z963⟩,(R u114 Z1725 114),Z2381⟩,⟨⟨(R u26 Z424 26),Z3501,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1923 6),Z2482⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2107 121),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,(R u32 Z1497 32),Z2278,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3976,Z998,Z998⟩,Z1784,Z2399⟩,⟨⟨Z487,Z3564,Z487,Z487⟩,⟨(R u32 Z1168 32),(R Z4104 u100 100),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1973 7),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3742,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1427 u90 90) u96 96),Z2154,(R u56 Z2811 56)⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1549,Z2313,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3234 u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z875 114),Z3917,(R u114 Z875 114),(R u114 Z875 114)⟩,(R (R u32 Z1609 32) u64 64),Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4004,Z1048,Z1048⟩,Z1854,Z2427⟩,⟨⟨(R Z550 u44 44),Z3619,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),Z4130,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u56 Z2019 56),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2200,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3302,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3937,Z931,Z931⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨Z391,Z3467,Z391,Z391⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1895,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z575,Z3660,Z575,Z575⟩,⟨(R u91 Z1351 91),Z4157,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u57 Z2078 57),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u7 Z706 7),Z3832,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),Z2256,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3331,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z973,Z3960,Z973,Z973⟩,Z1746,Z2385⟩,⟨⟨Z434,Z3509,Z434,Z434⟩,⟨Z1132,(R Z4078 u100 100),Z1132,Z1132⟩,(R u70 Z1938 70),Z2486⟩,⟨⟨(R Z604 u5 5),Z3713,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1388 26) 32),Z2124,(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨Z746,Z3866,Z746,Z746⟩,Z1517,Z2297,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,(R Z1795 u100 100),Z2408⟩,⟨⟨Z504,Z3570,Z504,Z504⟩,⟨(R u56 Z1176 56),(R Z4110 u100 100),(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1978 7),Z2607⟩,⟨⟨(R u6 Z635 6),Z3750,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,(R Z2164 u122 122),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z802 1),Z3886,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1572 91),(R Z2323 u125 125),(R u54 Z3166 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1579 91),Z2329⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z3991 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1803,Z2413⟩,⟨⟨(R u91 Z516 91),Z3596,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4115,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u71 Z1994 71),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,(R Z2169 u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3246,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,Z3922,Z899,Z899⟩,Z1640,Z2348⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3436,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1875 u5 5),Z2433⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨(R u26 Z1280 26),Z4137,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z2033,Z2655⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,Z1465,Z2211,(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z3943,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1687 u113 113),Z2369⟩,⟨⟨(R u65 Z405 65),Z3483,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1905,Z2468⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨(R u91 Z1360 91),Z4166,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u121 Z2093 121),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z721 71),Z3840,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1488 26),Z2268,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3967,Z979,Z979⟩,Z1754,Z2390⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1952 u118 118),(R u57 Z2505 57)⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,(R u32 Z1393 32),(R (R Z2141 u44 44) u58 58),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u32 Z758 32),Z3875,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1533 u90 90) u96 96),Z2302,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3210 u118 118) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3904,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2333⟩,⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3995,Z1034,Z1034⟩,(R Z1820 u44 44),Z2418⟩,⟨⟨Z528,Z3612,Z528,Z528⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4121,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u71 Z2002 71),Z2627⟩,⟨⟨(R u6 Z653 6),Z3763,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1449,(R (R Z2191 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u27 27),Z3928,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1650 1),Z2356⟩,⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4015,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1881,Z2439⟩,⟨⟨Z562,Z3644,Z562,Z562⟩,⟨(R (R u26 Z1291 26) u58 58),Z4142,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R (R Z2063 u100 100) u120 120),(R u56 Z2665 56)⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),(R Z2220 u123 123),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z954,Z3951,Z954,Z954⟩,Z1704,Z2377⟩,⟨⟨(R u65 Z412 65),Z3495,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),Z2473⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2102 121),Z2742⟩,⟨⟨(R u71 Z729 71),Z3859,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u26 Z1493 26) 32),(R Z2274 u100 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3359,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3973,Z990,Z990⟩,Z1769,Z2395⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1967 7),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,(R u91 Z1410 91),Z2145,(R u56 Z2808 56)⟩,⟨⟨(R Z786 u96 96),Z3879,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1538 32),Z2307,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z847 26),Z3912,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1599 32),Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,(R Z1824 u44 44),Z2422⟩,⟨⟨Z533,Z3616,Z533,Z533⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4126,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z2011,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3784,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1453,(R (R Z2195 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨Z88,Z3291,Z88,Z88⟩,⟨(R u91 Z926 91),Z3934,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨(R u1 Z383 1),Z3454,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1889,(R Z2457 u44 44)⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,⟨(R (R u26 Z1295 26) u58 58),Z4153,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u57 Z2072 57),(R u114 Z2677 114)⟩,⟨⟨(R u7 Z701 7),Z3829,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2252,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3957,Z964,Z964⟩,(R u114 Z1727 114),Z2382⟩,⟨⟨Z425,Z3503,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4045,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u54 (R u6 Z1924 6) 54),Z2483⟩,⟨⟨Z599,Z3708,Z599,Z599⟩,Z1375,(R u121 Z2109 121),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,(R u26 Z1499 26),Z2280,Z3096⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3977,Z1001,Z1001⟩,Z1786,Z2401⟩,⟨⟨(R Z495 u27 27),Z3566,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u56 Z1170 56),(R Z4105 u100 100),(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u7 Z1974 7),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3743,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,Z2156,(R u56 Z2812 56)⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2315,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z878 114),Z3918,(R u114 Z878 114),(R u114 Z878 114)⟩,(R (R u32 Z1610 32) u64 64),Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3430,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1860,Z2429⟩,⟨⟨(R Z551 u44 44),Z3620,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),Z4131,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2022,Z2647⟩,⟨⟨(R u70 Z674 70),Z3791,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2201,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3312 u96 96) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),Z3938,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1675 65),Z2365⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1900 u69 69),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z576,Z3661,Z576,Z576⟩,⟨(R u91 Z1353 91),Z4159,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u57 Z2080 57),Z2700⟩,⟨⟨Z709,Z3833,Z709,Z709⟩,(R u32 Z1484 32),Z2259,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z974,Z3961,Z974,Z974⟩,Z1748,Z2386⟩,⟨⟨(R u26 Z437 26),Z3510,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1940 70),Z2487⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,(R u26 Z1389 26),Z2126,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u32 Z749 32),Z3867,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1528 u90 90) u96 96),Z2298,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,(R Z1796 u100 100),Z2409⟩,⟨⟨(R u91 Z506 91),Z3589,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z4111 u100 100),(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1979,Z2610⟩,⟨⟨(R u6 Z638 6),Z3752,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,Z2165,Z2817⟩,⟨⟨(R u1 Z804 1),Z3895,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1573 91),(R Z2325 u125 125),(R u54 Z3167 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u96 96),Z2330⟩,⟨⟨(R u71 Z303 71),Z3408,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),(R Z3992 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1806,Z2414⟩,⟨⟨(R u91 Z519 91),Z3606,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R (R Z1215 u96 96) u120 120),Z4117,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u71 Z1997 71),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3760,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1442,Z2170,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3247,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3923,Z902,Z902⟩,(R u1 Z1644 1),Z2351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3437,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,(R Z1876 u5 5),Z2434⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨(R u26 Z1283 26),Z4138,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z2039,Z2656⟩,⟨⟨Z686,Z3816,Z686,Z686⟩,Z1466,Z2214,(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z947,Z3944,Z947,Z947⟩,Z1693,Z2371⟩,⟨⟨(R u65 Z408 65),Z3488,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),(R Z4036 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1909 6),Z2469⟩,⟨⟨Z583,Z3680,Z583,Z583⟩,⟨(R u91 Z1362 91),Z4167,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u121 Z2096 121),Z2712⟩,⟨⟨(R u71 Z723 71),Z3841,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R Z2270 u100 100),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3968,Z981,Z981⟩,Z1760,Z2392⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1958,(R u57 Z2506 57)⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,(R u32 Z1394 32),(R Z2142 u58 58),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z761,Z3876,Z761,Z761⟩,Z1534,Z2303,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3905,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1592 32),Z2334⟩,⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3996,Z1035,Z1035⟩,(R Z1821 u44 44),Z2419⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4122,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u71 Z2003 71),Z2630⟩,⟨⟨Z656,Z3764,Z656,Z656⟩,Z1450,(R Z2192 u44 44),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z922 u27 27),Z3929,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4018,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1883,Z2444⟩,⟨⟨Z563,Z3651,Z563,Z563⟩,⟨(R (R u26 Z1292 26) u58 58),Z4144,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z2064,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z695 7),Z3826,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),(R Z2221 u123 123),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨⟨Z164,Z3322,Z164,Z164⟩,⟨Z957,Z3952,Z957,Z957⟩,(R Z1716 u50 50),Z2379⟩,⟨⟨Z417,Z3498,Z417,Z417⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),Z2477⟩,⟨⟨Z592,Z3696,Z592,Z592⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2104 121),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3860,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2275 u100 100),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3974,Z992,Z992⟩,Z1772,Z2396⟩,⟨⟨Z478,Z3539,Z478,Z478⟩,⟨Z1158,(R Z4102 u100 100),Z1158,Z1158⟩,(R u7 Z1968 7),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1411 91),Z2148,(R u56 Z2809 56)⟩,⟨⟨(R Z789 u96 96),Z3880,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1543 32),Z2309,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3232 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z856 26),(R Z3915 u100 100),(R u26 Z856 26),(R u26 Z856 26)⟩,(R u32 Z1601 32),Z2339⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,(R Z1825 u44 44),Z2424⟩,⟨⟨Z538,Z3617,Z538,Z538⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4127,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z2016,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3786,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1454,(R Z2196 u59 59),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3293,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3935,Z928,Z928⟩,Z1661,Z2361⟩,⟨⟨(R u1 Z385 1),Z3462,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4023,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1890,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z572,Z3656,Z572,Z572⟩,⟨(R u91 Z1349 91),Z4155,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u57 Z2074 57),Z2682⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2253,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z967,Z3958,Z967,Z967⟩,(R u114 Z1736 114),Z2383⟩,⟨⟨(R u26 Z431 26),Z3505,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u54 (R u6 Z1925 6) 54),Z2484⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),Z2112,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u32 Z742 32),Z3864,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u26 Z1500 26),Z2283,Z3097⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3978,Z1002,Z1002⟩,Z1789,Z2404⟩,⟨⟨(R Z500 u27 27),Z3568,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R Z4107 u100 100),(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u7 Z1976 7),Z2594⟩,⟨⟨(R Z632 u69 69),Z3746,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1429,Z2158,(R u56 Z2813 56)⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1560 u27 27),Z2317,Z3129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3236 u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z884 114),Z3919,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R u32 Z1611 32) u64 64),Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3432,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,Z2430⟩,⟨⟨(R Z552 u44 44),Z3623,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u26 Z1274 26),Z4132,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R u56 Z2023 56),(R u56 Z2652 56)⟩,⟨⟨(R u70 Z676 70),Z3792,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2203,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3314 u96 96) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z3940,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),Z2462⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,⟨(R u91 Z1354 91),Z4160,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u57 Z2081 57),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z714 71),Z3835,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1485 32),Z2261,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3335,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z975,Z3962,Z975,Z975⟩,Z1749,Z2387⟩,⟨⟨(R u26 Z440 26),Z3512,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1944 70),(R u57 Z2499 57)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,(R u26 Z1390 26),Z2135,(R u54 Z2761 54)⟩,⟨⟨(R u32 Z751 32),Z3868,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1529 u90 90) u96 96),Z2299,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1015,Z3982,Z1015,Z1015⟩,(R Z1797 u100 100),Z2410⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z4112 u100 100),(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u71 Z1988 71),Z2613⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,(R Z2166 u122 122),Z2818⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R Z2326 u125 125),(R u54 Z3178 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3207 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3902,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1588 32),Z2331⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3993,Z1031,Z1031⟩,Z1811,Z2415⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨Z1216,Z4118,Z1216,Z1216⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1445,Z2183,Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3924,Z905,Z905⟩,(R u1 Z1647 1),Z2353⟩,⟨⟨Z368,Z3439,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4013,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1879,Z2435⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,⟨(R u26 Z1286 26),Z4139,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R (R Z2060 u100 100) u120 120),Z2657⟩,⟨⟨(R u7 Z688 7),Z3817,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,(R Z2217 u123 123),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z951,Z3945,Z951,Z951⟩,Z1695,Z2372⟩,⟨⟨(R u65 Z409 65),Z3489,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z4037,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),Z2471⟩,⟨⟨Z584,Z3683,Z584,Z584⟩,(R u91 Z1365 91),(R u121 Z2098 121),Z2713⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R Z2271 u100 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3969,Z986,Z986⟩,Z1763,Z2393⟩,⟨⟨(R Z468 u90 90),Z3521,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1962 7),(R Z2511 u50 50)⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,Z1395,(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,(R u32 Z1536 32),Z2304,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3225,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z840 u113 113),Z3906,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 Z1593 32),Z2335⟩,⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3997,Z1037,Z1037⟩,Z1822,Z2420⟩,⟨⟨Z530,Z3614,Z530,Z530⟩,⟨(R u57 Z1234 57),Z4123,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),Z2639⟩,⟨⟨(R u70 Z661 70),Z3769,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,(R (R Z2193 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u27 27),Z3930,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1655 1),Z2358⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),(R Z4020 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1884,Z2450⟩,⟨⟨Z565,Z3652,Z565,Z565⟩,⟨(R (R u26 Z1293 26) u58 58),Z4145,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u57 Z2067 57),Z2667⟩,⟨⟨(R u7 Z697 7),Z3827,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R Z2222 u123 123),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3323,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,(R Z3955 u100 100),Z958,Z958⟩,(R Z1718 u50 50),Z2380⟩,⟨⟨Z421,Z3500,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4042,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u54 (R u6 Z1921 6) 54),Z2478⟩,⟨⟨Z593,Z3701,Z593,Z593⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2106 121),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1496 32),Z2276,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3975,Z993,Z993⟩,Z1783,Z2398⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,⟨Z1163,(R Z4103 u100 100),Z1163,Z1163⟩,(R u7 Z1971 7),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2150,(R u56 Z2810 56)⟩,⟨⟨(R Z790 u96 96),Z3881,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1544 32),Z2311,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z868 u50 50),(R Z3916 u100 100),(R Z868 u50 50),(R Z868 u50 50)⟩,(R u32 Z1604 32),Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4003,Z1045,Z1045⟩,Z1852,Z2425⟩,⟨⟨(R Z549 u44 44),Z3618,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4129,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u56 Z2017 56),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,Z2198,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3296,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z3936,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨(R u1 Z386 1),Z3463,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4024,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1892,(R Z2459 u64 64)⟩,⟨⟨Z574,Z3658,Z574,Z574⟩,⟨(R u91 Z1350 91),Z4156,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u57 Z2076 57),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z704 7),Z3831,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2255,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3959,Z972,Z972⟩,(R Z1741 u100 100),Z2384⟩,⟨⟨(R u26 Z433 26),Z3508,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1935 70),Z2485⟩,⟨⟨(R Z602 u5 5),Z3712,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),Z2117,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u32 Z745 32),Z3865,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1516,Z2285,Z3098⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,(R Z1794 u100 100),Z2406⟩,⟨⟨(R u91 Z503 91),Z3569,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1174 32),(R Z4108 u100 100),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1977 7),Z2600⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,Z1430,Z2161,(R u56 Z2814 56)⟩,⟨⟨(R u1 Z800 1),Z3885,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1571 91),Z2320,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3237 u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z892 u90 90),Z3920,(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R u32 Z1612 32) u64 64),Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3433,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1869,Z2431⟩,⟨⟨(R Z553 u44 44),Z3629,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1275 26),Z4134,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u56 Z2025 56),(R u56 Z2653 56)⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2207,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3315 u96 96) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3941,Z937,Z937⟩,(R u65 Z1681 65),Z2367⟩,⟨⟨(R u65 Z402 65),Z3471,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1902 u69 69),Z2464⟩,⟨⟨Z578,Z3665,Z578,Z578⟩,⟨(R u91 Z1356 91),Z4161,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u57 Z2083 57),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z717 71),Z3837,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1486 26),Z2262,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3963,Z976,Z976⟩,Z1751,Z2388⟩,⟨⟨Z443,Z3514,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1946 70),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,(R u26 Z1391 26),(R (R Z2138 u44 44) u58 58),(R u54 Z2762 54)⟩,⟨⟨Z752,Z3873,Z752,Z752⟩,(R (R Z1530 u90 90) u96 96),Z2300,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3987,Z1019,Z1019⟩,Z1800,Z2411⟩,⟨⟨(R u91 Z510 91),Z3593,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1190,Z4113,Z1190,Z1190⟩,(R u71 Z1991 71),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3757,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,(R Z2167 u122 122),Z2819⟩,⟨⟨(R u1 Z811 1),Z3897,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1576,(R Z2327 u125 125),(R (R Z3181 u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314744 ok2314744)
