import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754200363192) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1187845) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 12765570287955624935450)) (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 89464347790445215167578120) (lf 10201735192) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 15772442819)) (node (node (lf 837756402579759250) (lf 3375457) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819259559) (lf 123159329751184) (lf 130857655943338))) (node (node (node (lf 1335443) (lf 210015244632158) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 14630821978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 990912328639266970)) (node (node (lf 1695919) (lf 3211543) (lf 1695919) (lf 1695919)) (node (lf 32438747504683) (lf 15436226662) (lf 32438747504683) (lf 32438747504683)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 10671546515) (lf 3490115) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914660876304) (lf 16912449608) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 630859) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 1515701) (lf 14698569875) (lf 62129856897103))) (node (node (node (lf 319495) (lf 17249067261) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 119856968712216) (lf 129205167022243) (lf 129205167022243)) (lf 5302198343) (lf 1585320401457348640)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 1532083) (lf 139652607492186) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 1071983720075411622)) (node (node (lf 4228112411) (lf 3424627) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 121510599237781) (lf 140203773485231))) (node (node (node (lf 237573) (lf 3285391) (lf 237573) (lf 237573)) (node (lf 15503515811) (lf 14630838362) (lf 15503515811) (lf 15503515811)) (lf 17248542905) (lf 123709890928845)) (node (node (lf 29138736029715) (lf 3506473) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 11275206696) (lf 12684992683) (lf 12684992683)) (lf 44535120437257) (lf 9445746397715736690848)) (node (node (lf 32437539397651) (lf 3408215) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 16643981424) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 16712016041)) (node (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 136904298930389) (lf 679987)))) (node (node (node (node (lf 286727) (lf 2072701) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 122610379350219)) (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 15235326117)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 104465954128038) (lf 6107603027) (lf 7584178253))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 15436128358) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139100905971885) (lf 53332555817037)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 1187952) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 13745439023113) (lf 3342661) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686313) (lf 126458065109076) (lf 11879686313) (lf 11879686313)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 1515689) (lf 51132995624981) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 141304224751841) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 10201653272) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 3326241) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 10201464856) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6912860231) (lf 123710025212121)) (node (node (lf 119309428007063) (lf 3359055) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 62129454243881)) (node (node (lf 6375858207) (lf 3252619) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 990910679573217428) (lf 1144045712696983726))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 15436144742) (lf 31338833174565) (lf 31338833174565)) (lf 17248526513) (lf 139103322218653)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 846773498580123812) (lf 102266661453876) (lf 846773498580123812) (lf 846773498580123812)) (lf 12101532526851584983048) (lf 6913024067)) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (lf 53331750412361) (lf 7449960523)) (node (node (lf 53328528777241) (lf 3539325) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276715) (lf 136354476007636) (lf 1728691)))) (node (node (node (node (lf 548899) (lf 17181941980) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 121510733373595)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 1187912) (lf 128104984289445) (lf 128104984289445)) (lf 97322144410151951708749891) (lf 6376087583)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 127558517031076)) (node (node (lf 2214830101) (lf 3228003) (lf 2214830101) (lf 2214830101)) (lf 104465551376534) (lf 680003) (lf 8389533773))) (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 1089648) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 68725718605909)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 1144037465621381278)) (node (node (lf 31337759301641) (lf 3342663) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187619) (lf 138552693194836) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (lf 16711622825) (lf 1531270608053633044) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 1157564759124410592) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12080701492) (lf 96218610196643) (lf 96218610196643)) (lf 17114325179) (lf 123709890977997)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 126457193447558) (lf 123710025179297)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 15435956326) (lf 33538661834789) (lf 33538661834789)) (lf 100949364644900102929465414) (lf 66528037642313)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 33539064422427) (lf 5570617367) (lf 7584211049))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 1106032) (lf 57727649128487) (lf 57727649128487)) (lf 17248493729) (lf 8265136760400524181660)) (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 13060772241828601151522)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 62127843418185) (lf 7181262891)) (node (node (lf 10805829789) (lf 3441023) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 136354476007576) (lf 206716307046456)))) (node (node (node (node (lf 1597573) (lf 16980345020) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1089608) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 120410684874907)) (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 8523603999)) (node (node (lf 2080579607) (lf 3309887) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 15435874376) (lf 62125695688745) (lf 62125695688745)) (lf 1053962173398221003) (lf 61029942616163)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14698586323) (lf 1957999))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 11611218085) (lf 16912523388) (lf 11611218085) (lf 11611218085)) (lf 1432213954964602910) (lf 53332555767885)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 53332690051105)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482931) (lf 128657491050586) (lf 1482931) (lf 1482931)) (lf 14832738501) (lf 1071984270166999238)) (node (node (lf 2214846487) (lf 3506545) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 119311307530437) (lf 140203773485287))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338443943) (lf 1105992) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 139103053766869)) (node (node (lf 12013756563) (lf 3375401) (lf 12013756563) (lf 12013756563)) (node (lf 368677) (lf 119858042454056) (lf 368677) (lf 368677)) (lf 40136939708425) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3473749) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 15704391786) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 13282196226605860044872)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 188022797254678) (lf 7583965233))) (node (node (node (lf 1679533) (lf 3293449) (lf 1679533) (lf 1679533)) (node (lf 57728185999397) (lf 16912539772) (lf 57728185999397) (lf 57728185999397)) (lf 1153025970829394080) (lf 9298167940976408625308)) (node (node (lf 86321931657363) (lf 3391797) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1859747)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 101553901283135817486237712) (lf 131407411962059)) (node (node (lf 15100813469) (lf 57349) (lf 15100813469) (lf 15100813469)) (lf 855786745484361882) (lf 51133398212635) (lf 141303956185305))))) (node (node (node (node (node (lf 286725) (lf 140754200232120) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1089553) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 12765561280206010400794)) (node (node (lf 253959) (lf 3260685) (lf 253959) (lf 253959)) (node (lf 89464347826474012186542088) (lf 11274616849) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033730115) (lf 6510338127)) (node (node (lf 117110136283283) (lf 3211577) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 15772442787)) (node (node (lf 981871590655615122) (lf 3408225) (lf 981871590655615122) (lf 981871590655615122)) (lf 12013854871) (lf 123159329734800) (lf 129207784521898))) (node (node (node (lf 1597587) (lf 210015244632126) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 999919527894007962)) (node (node (lf 927837191354318982) (lf 3227927) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438613270563) (lf 15704342545) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 140202833862863)) (node (node (lf 711652314142883974) (lf 3178821) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318524526761) (lf 17046683720) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3309929) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 981901281160872082) (lf 62129856897071))) (node (node (node (lf 581639) (lf 141304358969569) (lf 581639) (lf 581639)) (node (lf 25841275035683) (lf 1105937) (lf 25841275035683) (lf 25841275035683)) (lf 1564847) (lf 68725718556749)) (node (node (lf 3422740499) (lf 3211553) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 123155503644696) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 101715631349911) (lf 3244363) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466531) (lf 126458870415456) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 1908841)) (node (node (lf 6375596059) (lf 3473779) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 119311307415701) (lf 140203773452495))) (node (node (node (lf 368645) (lf 3326211) (lf 368645) (lf 368645)) (node (lf 15503581351) (lf 15033171975) (lf 15503581351) (lf 15503581351)) (lf 17248542897) (lf 139103322218709)) (node (node (lf 46730922074131) (lf 3522857) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023300) (lf 9445746396616225063072)) (node (node (lf 50031738724379) (lf 3424599) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 16912449648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 136355080093864)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 123709622493337) (lf 203416228479026)))) (node (node (node (node (lf 548871) (lf 8389369917) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 11274616837) (lf 3422871587) (lf 3422871587)) (lf 11658617006051033448476) (lf 122610379350171)) (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 12482723857) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 117110136348821) (lf 3440955) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 12483166266) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 15637979301)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 104465954128022) (lf 5704933443) (lf 7584178221))) (node (node (node (lf 73733) (lf 141304358887647) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 15704342533) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 68725987057755)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 16643981329) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953832472922519257092) (lf 1144037465621479630)) (node (node (lf 31337759301653) (lf 3162439) (lf 31337759301653) (lf 31337759301653)) (node (lf 797232803100295312) (lf 128657088397396) (lf 797232803100295312) (lf 797232803100295312)) (lf 630853) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 1515673) (lf 51132995510293) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 17249050873) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 11274616839) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325151) (lf 105181121531399715726917660)) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 119307817394325) (lf 3457359) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 66527500755017)) (node (node (lf 86441664369572614550798358) (lf 3375481) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399027) (lf 972894631594852500) (lf 1076488969238724782))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 15704342535) (lf 22542605918217) (lf 22542605918217)) (lf 17248526497) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 12080185396) (lf 1433647) (lf 1433647)) (lf 12101532530700077023240) (lf 6913024035)) (node (node (lf 10404224882845128286226) (lf 3359067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (lf 62127843434569) (lf 7449960491)) (node (node (lf 10625473221738958618640) (lf 3359103) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276699) (lf 123159866671256) (lf 15168323762)))) (node (node (node (node (lf 9518817198302440767492) (lf 17181941948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 12482723845) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 122610245066955)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 14227767313) (lf 128105521160357) (lf 128105521160357)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 7822230220957885309060) (lf 3162431) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 14227767368) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 15168209060)) (node (node (lf 4093911069) (lf 3260771) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 679955) (lf 8389533741))) (node (node (node (lf 1122437) (lf 140754603065566) (lf 1122437) (lf 1122437)) (node (lf 11611185315) (lf 16643981317) (lf 11611185315) (lf 11611185315)) (lf 69823216705567) (lf 51133398294557)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 14295802051) (lf 1144036915530023070)) (node (node (lf 18143619751945) (lf 3375433) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11342766243) (lf 12482723847) (lf 11342766243) (lf 11342766243)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 368683) (lf 102265856147496) (lf 368683) (lf 368683)) (lf 126457663250566) (lf 141302345474265)) (node (node (lf 7969714099905612644488) (lf 3375445) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 66528037642281)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 6375923735) (lf 7584211025))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 16643981319) (lf 31339370061861) (lf 31339370061861)) (lf 855787295642878112) (lf 9298167940976811344028)) (node (node (lf 83417800140907063963435012) (lf 3211569) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 1892579)) (node (node (lf 102814874558611) (lf 3539291) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 62128917192781) (lf 61030076801099)) (node (node (lf 10805829785) (lf 3473791) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 1794139) (lf 25233924152)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 14227767301) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 999920078253867210)) (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 15033171985) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 105785658228184424664121374)) (node (node (lf 10256524826167014998022) (lf 3350935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695672361) (lf 15704342600) (lf 62125695672361) (lf 62125695672361)) (lf 1679437) (lf 61029942616135)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 14295916739) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 140203706269886) (lf 1105927) (lf 1105927)) (node (lf 12148088997) (lf 17046683653) (lf 12148088997) (lf 12148088997)) (lf 1564859) (lf 68725987057749)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 43435608825923) (lf 53332555735073)) (node (node (lf 10330428896601853558792) (lf 3490121) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550840499) (lf 14630649946) (lf 12550840499) (lf 12550840499)) (lf 990906280989769924) (lf 1071984270166999206)) (node (node (lf 4228128799) (lf 3539313) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 121510330785989) (lf 131407411994831))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 15503532199) (lf 14227767303) (lf 15503532199) (lf 15503532199)) (lf 12819341497) (lf 121510733455517)) (node (node (lf 14161240211) (lf 3408169) (lf 14161240211) (lf 14161240211)) (node (lf 499757) (lf 123156577386536) (lf 499757) (lf 499757)) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3490133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93089501971846011145191444) (lf 136355146301546) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14966972619) (lf 16712016103)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 188021991850006) (lf 13577312605488242360368))) (node (node (node (lf 918828892453732484) (lf 3326217) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339370061833) (lf 17046683655) (lf 31339370061833) (lf 31339370061833)) (lf 1153025970560958624) (lf 1826911)) (node (node (lf 99516071190675) (lf 3424565) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 15772475619)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 101553901350691461298487312) (lf 129207851638955)) (node (node (lf 15100813465) (lf 1105925) (lf 15100813465) (lf 15100813465)) (lf 1548349) (lf 50033349713947) (lf 141303956054201))))) (node (node (node (node (node (lf 548869) (lf 136904768684216) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 1187973) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 12765570287405265141786)) (node (node (lf 385031) (lf 3293453) (lf 385031) (lf 385031)) (node (lf 89464347826477860678582280) (lf 11275477032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570601027) (lf 8523620447)) (node (node (lf 99516339658901) (lf 3309881) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 15638225093)) (node (node (lf 981886983818403986) (lf 3440993) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819161239) (lf 1728595) (lf 1071985919098699946))) (node (node (node (lf 1597603) (lf 210015244501054) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 15033475168) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 1810525)) (node (node (lf 1187857) (lf 3277079) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 140202833862815)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 119860995244116) (lf 11879702701) (lf 11879702701)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 1744981) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 17249067257) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 1187975) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 68725718556701)) (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912811079) (lf 1585320401457250336)) (node (node (lf 119307817394327) (lf 3260747) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466515) (lf 128657893703776) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 66528037642343)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (lf 16711622809) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 630789) (lf 3350935) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 15033491552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542881) (lf 123709890928797)) (node (node (lf 29139004465171) (lf 3162411) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 12101424440460528091144) (lf 1859683)) (node (node (lf 50029859659795) (lf 3473751) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363464596172608667668) (lf 17046683760) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 53328528793629) (lf 3473789) (lf 53328528793629) (lf 53328528793629)) (lf 103916399648923) (lf 136903762026649) (lf 1859795)))) (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 11275378728) (lf 6644097059) (lf 6644097059)) (lf 12685107381) (lf 121510733439179)) (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 12483436602) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 6376087631)) (node (node (lf 6641530511650192507012) (lf 3506491) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 15571108036)) (node (node (lf 4093878299) (lf 3162467) (lf 4093878299) (lf 4093878299)) (lf 101167016493206) (lf 5704933395) (lf 8389484621))) (node (node (node (lf 172037) (lf 141304358887615) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 15704563818) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 53332555816989)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 16644186232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953868503918561476612) (lf 1008928926708908190)) (node (node (lf 18143619768329) (lf 3211591) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 14227996756) (lf 1466419) (lf 1466419)) (lf 761933) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 2039993) (lf 1531274456545771588) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 17249050849) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 11275395112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12819325103) (lf 105181121517887267174711324)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286643) (lf 139653010145376) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 66527500754985)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 990909030104334484) (lf 1144045712696787118))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061863) (lf 15704580202) (lf 31339370061863) (lf 31339370061863)) (lf 12416589985) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077006856) (lf 7181459523)) (node (node (lf 10404368998033204142098) (lf 3391835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 62128917192783) (lf 7181459531)) (node (node (lf 10625756950164884652048) (lf 3383707) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911211163) (lf 1117015867454554264) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 140754468700348) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 12483338298) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 122610245066907)) (node (node (lf 1695889) (lf 3522835) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 14228267092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 1237015) (lf 3211583) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 14630469704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 15570862244)) (node (node (lf 6241394717) (lf 3309923) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 6107586627) (lf 1639371844128178220))) (node (node (node (lf 1220741) (lf 140754603065534) (lf 1220741) (lf 1220741)) (node (lf 12148056227) (lf 16644087928) (lf 12148056227) (lf 12148056227)) (lf 1432179320012783646) (lf 68725718605901)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 14295867589) (lf 1843297)) (node (node (lf 31338296188949) (lf 3408201) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840803) (lf 123159932829786) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 12416622761) (lf 1531274456545656852) (lf 69826438291503))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 12483354682) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 11274879016) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 62129453998121)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 188022797254726) (lf 7584210993))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 16644104312) (lf 26940786647049) (lf 26940786647049)) (lf 1153025970829459632) (lf 9298167940976811278492)) (node (node (lf 83418980732527781374738436) (lf 3309873) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 50033081278531) (lf 1925347)) (node (node (lf 120407060603027) (lf 3178845) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 62128917192777) (lf 61030076801067)) (node (node (lf 123705863954585) (lf 3506559) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 52233044189211) (lf 206716307046456)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 14228168788) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 999920078253867162)) (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 15033573472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 917576) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436448843) (lf 61029808365639)) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1405154423310975000) (lf 14295916691) (lf 69826572574827))) (node (node (node (lf 73735) (lf 141304359002361) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 17046741118) (lf 12148121765) (lf 12148121765)) (lf 12819325103) (lf 53332555767837)) (node (node (lf 3422724115) (lf 3391773) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 10201137176) (lf 129204361715875) (lf 129204361715875)) (lf 4899528771) (lf 1585320401457348688)) (node (node (lf 10330428900450345598984) (lf 3539273) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170915) (lf 136354072559706) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 1044962122311188646)) (node (node (lf 6375612447) (lf 3359091) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 121510330785941) (lf 131407411994799))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (node (lf 11745419427) (lf 14228185172) (lf 11745419427) (lf 11745419427)) (lf 12819341473) (lf 139103053766861)) (node (node (lf 7748434236364146507923) (lf 3424553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 44535120453641) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3539285) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 138554169589866) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 15638257833)) (node (node (lf 14966579351) (lf 3375485) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 188022797156374) (lf 811091))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153024871049330848) (lf 6510338139)) (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 15504007363)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 12819308723) (lf 123709085573325) (lf 130857656139978)) (node (node (lf 8264866511433774596240) (lf 1089543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 12765570287955625001034) (lf 136904835801273))))) (node (node (node (node (node (lf 155655) (lf 1153058409375531192) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 10200743941) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 122610379350227)) (node (node (lf 647175) (lf 3326221) (lf 647175) (lf 647175)) (node (lf 89464347826477860678565896) (lf 12080021521) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644342851) (lf 6510338079)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 15638225061)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (lf 855785096216887446) (lf 696403) (lf 8389533803))) (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 16980091037) (lf 53332555817045)) (node (node (lf 139273) (lf 3326231) (lf 139273) (lf 139273)) (node (lf 32438747488291) (lf 917521) (lf 32438747488291) (lf 32438747488291)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702697) (lf 123159530176596) (lf 11879702697) (lf 11879702697)) (lf 663629) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 51132995625029) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 17249067233) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 10200743943) (lf 56628003282983) (lf 56628003282983)) (lf 2089151) (lf 105181121531399715726983244)) (node (node (lf 3422773267) (lf 3293473) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 128653061865496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912794691) (lf 1585320401323032608)) (node (node (lf 119307280507017) (lf 3342667) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824099) (lf 15033303136) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 62129454243913)) (node (node (lf 6375596055) (lf 3539315) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 990910679573217476) (lf 1144045712696983758))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (lf 17248526521) (lf 139103322218701)) (node (node (lf 46731190509587) (lf 3195179) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 7181492323)) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740197) (lf 138555109113976) (lf 101716973740197) (lf 101716973740197)) (lf 1712209) (lf 7449960547)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 136904298930329) (lf 1859763)))) (node (node (node (node (lf 548883) (lf 141304224522429) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 12080021509) (lf 6644129827) (lf 6644129827)) (lf 12685107373) (lf 121510733439131)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 589841) (lf 128105521160359) (lf 128105521160359)) (lf 6644392003) (lf 8523604059)) (node (node (lf 7822122132367603810436) (lf 3522875) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 15571108004)) (node (node (lf 6241361947) (lf 3195235) (lf 6241361947) (lf 6241361947)) (lf 104465954029718) (lf 745555) (lf 8389484589))) (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 11342749859) (lf 917509) (lf 11342749859) (lf 11342749859)) (lf 1564735) (lf 51133398294605)) (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 10994736881380184383522) (lf 16912449553) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 117111747289283) (lf 1144037465621479582)) (node (node (lf 31338296188951) (lf 3227975) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 1531274456545771540) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 17249018081) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144907794593103878) (lf 12080021511) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819325087) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 113263053914246) (lf 141302345490649)) (node (node (lf 119309428072601) (lf 3211601) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339638579221) (lf 128658296356966) (lf 31339638579221) (lf 31339638579221)) (lf 7449862223) (lf 57731273269289)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 990910679573102740) (lf 1144045712428351662))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 917511) (lf 26940786663433) (lf 26940786663433)) (lf 17248493745) (lf 9298167940976811344076)) (node (node (lf 46732801155093) (lf 3457327) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 53331750395977) (lf 7181459499)) (node (node (lf 10625756950164884619280) (lf 3408255) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 102816351084699) (lf 136354006204568) (lf 25233924200)))) (node (node (node (node (lf 1335429) (lf 140754468700348) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 589829) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 122610245001371)) (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 8523604047)) (node (node (lf 1677910035) (lf 3277119) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 15033172040) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 6107586579) (lf 1639378441197944876))) (node (node (node (lf 1351813) (lf 140754602934462) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 1432213954964701214) (lf 68725718605853)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 53332690051153)) (node (node (lf 10330320810210796666888) (lf 3424585) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 131407143526567)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 12416622745) (lf 121510599237843) (lf 110620845065368920025317422))) (node (node (node (lf 684626317392527492) (lf 3195139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745435815) (lf 589831) (lf 11745435815) (lf 11745435815)) (lf 17114325167) (lf 121510733455565)) (node (node (lf 14161207443) (lf 3309863) (lf 14161207443) (lf 14161207443)) (node (lf 401453) (lf 116559507521576) (lf 401453) (lf 401453)) (lf 57729259987013) (lf 123709622460577)) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 139653412798566) (lf 33538930286613) (lf 33538930286613)) (lf 16040730831) (lf 66527500509225)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (lf 34638576050203) (lf 1540282755110715414) (lf 62129856913489))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 31338833158153) (lf 16912449543) (lf 31338833158153) (lf 31338833158153)) (lf 1153025970829459616) (lf 9298154428528259072156)) (node (node (lf 83418980840616371454885892) (lf 3375413) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 12080513076) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 1859779)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 101553310987325458780586000) (lf 13355938164155175485482)) (node (node (lf 15100813471) (lf 3539327) (lf 15100813471) (lf 15100813471)) (lf 846779546229620890) (lf 51133398278171) (lf 206716307046456)))) (node (node (node (node (lf 1597575) (lf 69826438225983) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 12685058221) (lf 999920078253801626)) (node (node (lf 1695903) (lf 3162391) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 15435874321) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 140202833862875)) (node (node (lf 10671562903) (lf 3359043) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 16643981384) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5167996997) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 1405189058262794264) (lf 14698569923) (lf 69826572574823))) (node (node (node (lf 188423) (lf 141304359002337) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 139271) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325087) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3522847) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 10330428900450345582600) (lf 3162443) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3391859) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 121510599237829) (lf 140203773485263))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (lf 17248542909) (lf 139103053766813)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 57729796874309) (lf 9445746397716005126304)) (node (node (lf 32437673631771) (lf 3359063) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 139653681234026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 1540282755110715414) (lf 811059))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582308) (lf 10200743953) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1597507) (lf 53332690034767)) (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 12482838586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328519691929477186) (lf 15504007331)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 12819308711) (lf 114912791199888) (lf 130857656139946)) (node (node (lf 1335331) (lf 139269) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 12765570287955625000986) (lf 140754200363224))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c46a885910ba22dc446816d1846023a126c24d141609040308003000227e421782f90496234c42c88b702d60f541e68c15141e0ce41d18386849b282c1208061000600044fc8c5918d60934469885918ae22dc507832f02d531ae62c87e10fea272c43889eb132e257c3ef8c2118d531b6327861c98d70cb403089ff000227e462b8391141e0cbc509816b08a222dc51d88591046222c634c7b5011d2406437890098b3316462b8a0e98bf317c4aa4c6790e227ac4114c65941e318e1b08c6191f2317e4338c5d939a1fca62dc42500f53166017802d0fea27344f088f906c1315e19c83a307193156436895a98a7212c4014c5186c2313e4ad898b11fd31364f089549897310c4994c4984760a5a623c823188b272c621c9ed13d5310660189ca987f18ac4064c3789861c92430c93904e326dc4e94005825e045413880050e8630ac519824110c2284c1a083ad0719218643088f710e2241c6078a0f065e0eb41c7842f10020f6c4258401146d30ce4f5887113961fca60fc9fb0052305e1a28343004d2dce4e488d49293212c27fc3ad100100161388241025e06fc08a806113fe00bc015800113f2001451984ff050e236446d887110ce27ac47c8861142605ac1a08065116e0e4429e8859085e11444458a3b011e0bec4114861981e30f450747ab865e0d8227fc241186e0bb46078a0f00c227fc00089f909fe023c4458859116e05ac1978c35183e1c8e1ed872190e2241a27fc53d09fd01961a08065072113fe50089fb075a0e3c222844301450016097802f005600146194065940227ec227844d01450016176812f037e045403089ff000600044fc8005011e2224445888d10aa216442e88c1116e23543fb816d049e272c438895f137a27ac2c7824100c227fc0f6867d0baa1c8c39088211476111c1c8832d0fc500160df8c3f182e0bb40df806500c601844ff8005000225244af8997184605b445a88b71176215442c8861118223c4469894503da0c7c3d587a109fe2dca61fc2ed00c2000c00089f9049e2344469885510b2230445b87f702da272c2c7868d10e2257c4b589eb0baa15342a288210bfa28ec312806113fe07b43158bef146d30f61978c3b805e00b41b04c39875a200a61bc42f075a0e3a61ac31703c60fec2008a37075a212c23e4c33850e30c660c88de925f13a41ecc2ab11c10f463ad87fe86b713a4155c86d127509c612082f304e20d6c155874f142d0aae0df82ab07a20f640978115125d30be2238a3a985b198c4084c21899217542a7872486b709c40df82f305560f441ec8241025e045403089ff005e00b4001800113f2289c12788d311aa216442e88b7111a05b4047868d0b1e24bc3a18c2b1466303c507835b11ee21c44af89bd184130ae3a98a2e982320a4603c96313a227c2497c02f005a00ac14388db11be219c43588f913a63042475c88d07af27244974271837e0bcc15583d107b20f5c120812f022a018c03089ff000600044fc827111d605b42c78c07183e21c44af89bd1846023c445885911ce0ab4614c6e70fc5309e50b8c25898a13a2611c58f0d1a13242ea4c1f805e00b447b89cb18230d6c6088a0e980f0bcc12089ff005e00b400189f9049e235442e888d011e14f43468c1f1466303c507835b11f2219c49a8c069843175425c873d0dca1f8a60fca0113f6305450787f70672272c1c8887113d6209460f4c07980e285a60fca3b08b2115c0514c1d8b1216c260dc939183321ac4e987f4982f21c44e587f4982b00bc016835b18271fd45f1cbe311f1301e018802b180d3026211847c91d709c41798241025e045403189ff000627e445b88bb10b2218444588d311d6023c1568c09141e1eac4cb88711396304660787f71465303e19c83a7071930364208c0b8846204a604c12f005e00b41ad88f710e2265c3d54c0789d214fc27647ab800627e412784c90dce1eac39242ab80c60184001800102d60aac45d89ab11d53016197840106b9300e4f68996980314e403d4bff9086179c4014bfd8f221e4c0364bfb896a170c1bc842117f3107c03d4bf78a6620425fac93f13b2248a5f8c56117e12fce3e2856101452fc618980a297df21044084bed8f362d0a5f5c7e907ca18725f4c2b107e92f9e2d684b9094612825f2c6f90fd52f8e4f089cc97c326dc4ce4bdf8dee1faa5eecbb50c452f6e06f85ae97b311441f94bd787e6077c30e4bd582fe18725e9c43f07e52f462ec85af179f2efc4af4bcd9082204a5e5c6f50ef92f26228883a978f0d041f94bc58df61faa5e1c85901d2215c0094bc181d216ba5dfc87112a52ef6389870d0ec208fa5ddc7430e192ee6438895f0ba92ede3f284970e252ed62d0859f004d2ece32e807a97630d1c1a48026975f0d041f84bad8dea1dfa5d5c9db11852ea64458ba780da2e9642c887e97471e6c3934ba190a6004a5cfc7010a261e0a5cec0f11737004c036885313b221f25ccc41b10312e5e28886a70c352e5619d840d07e52e4e3f38b80972314342504b8f8026023c42b89db11152e36445808e971721a44f14b89937a27b44e54b8789322e1624a877c97071d143f84b8184b61cf25bfc35d16fb088c3894b7b89661c4a5bcc235067e0da401384b30b952dde08485ca96eb1d143f74b7389921a0c2b6855096e32bcc3a28af696df2ca45b6c7451659) (q (ReplayFast.packedGroup 6 0x338e2ba84ec99871d541434bdd874e201220cc4191031238e0bf83f891bb108c40a486f90de238a002c9d111b900060028115000228cc5ee842f19c6330a66cc07b195712d43894bdd82ba330c1cd83991416283c50089fb18d6315c2218447088a094c12d8a3b0146289c67089fb00521fbc4e5887113d6208c41287a90cf61a3c5158a1f0a222f7260fc44718d50006002815d022a00042178c93141e0eb4652838b14260cb43f48c1f19560f344008cd9072a33d2655c02f005a213c4258a23146e1004655836297172e2c47d4001800a04546748393000228ec4228447192633ca67ac76114150d6e1ad899e99e32e2c4ab4001822a0014674839319e21f6443889eb000233ce5078395141624be3b0880080030454607824110021d0c3b08a0b142e06fc018802f0056209400085d3125e0a023ecc39312661f6450783951416309e61388008fb324cc46c8031005e00ac607824110021d0c6138a0b0502285c51787d909d9309e3a180310056321c6138a2699e3213c5118cef945e1a1441289eb10e226043628575142d33b66508a1a99d300ac016813f115e21ac46f8939115221c44f58ce91936283c66c88ab10ce23e401783ad194a284c1e78360994b10ec6524ceb84b61cea64dc031005e00ac60783a7048220043a182831936285a5ecc34117b133a64278845144628ec673c6851049000603089ff000227e441288230d2e1a3c1788c9c99cb1f0c4194ce387260e641c58339141d33863a58a16998700b40158cc299bf096c62b47ab8f56283a66ec82119b7310c4c04cd9805e00b4015813f06ca335e66488aa99ab0c3c0514cd390d226125dfcbbf13d533463448ccf8d8a33362a1882099970ee44014cc993c223e2663c575145d33163a587f499871fcc09f8cc193aa32fe4c588b0997b2e0c3cf8c468e5b1ea43964cbb90d2273a45ac9d91169153e412854f104532b619d83f2993b023c0b6888b0797276c45b4005837e0454097800503c6327451183cb085e111c221843b1476284c3428cb114660eb46568a37104a27ac43888d911ee24cc65a8cb9806200bc01588010e860a0c50b8a0b09d213146438a26996b0eb421d8a1308be28bc017802b180a283c19c83730476282c1418755142d32b6017802d196a283c1978361195a23da65ac3ad1096200450084230672303c1b9847d05160b8c1954cb18d0a32da651c6f70b3612cc28084a08797288c0ae802f005a0f2c51983ad19260e2c1c78a0f065a1fa41a08c1f1426328c51b840106c232ae47d886913c6203451786250c561e1c50f8a2b0a261882651ca01109611dc23d8801084a0c0c146832a879700bc016802b0fe627344e9886710d623e446f83cb18d6283c1b283fb08ee11e41d48317194d0f2e51183cb02ba32c45098c6386820e2c23383f2879705741e58ca9141e2164196832f1426104c1f94859805e00b463143cb80c227fc017802d000227e442087f3147628bc4e589cd0d0a21c443389eb11f2209441082fd0f4a023c4458c6b10b2283c45b836106ca0f2c0b54c9d83c601844ff80010d6a07b44608855116a05ac0b68cab088e28ec3478cb91466213c65a8a37005e328c64e8c05141d32d6427802f005a32d4507832f19460d8265cc447147610bc65bc7f3188a209265ac84d1402110c2118339074211f41b9838d05c60a241954cab805e00b46558a33075a213c6498477141e0fec6518364995732ac658ccb1146d32ce2ea854d104132c60178c6b141e31846024caf8f4a2082656c87113d62092655c02f005a21346548a0f065e318a654c423074211da653c27d141532961a0838a994700bc01588f911fe219c43688db12b6328450d85e110061ffc1d887430506282a650c031005a325264fc3fb10253276018802f005a00ac60783a7100620042f087431436285c2c385b112aa219c46d89350506326e2748a0b098a096c5134c9993a62f843934c97896a01ea64ac5870b61324e19c83a70715324643588de991f14443114bc788262f1a646c4131025322e25785c6991318ec2da4c878ebe32161e18800990721c44f58820990319ec4104c7f8cd6204263ec7f518f7203463cc9cd18ef27844ef4c7590ce277c4064c73909e1ffa60ec031005a3072638c3b9100131be2208b9498db1a044124c6b86720e841c54c6994161d34632c02f005630c6618828284e309c446f4c5993fe27e43f989cb10e227ac41288230a9e31a2126c23b06e5019611d870e800b04bc0df8115000a093403243878b3231b2126ca0b04820184001800113f210bc17c824b11a6216445b816b07aa0f341c783b1146600bc62b8a0f18c20d72032c115037e04bc002824d0e86282c120802f005a019451983b1181e0e3c1c68a0f065a1f9c1a08801142631641b2838711ee289c438873b13d61e6441688231475019608a81bf025e00145058c65065a090403089ff000227e462b8391141e0cbc509816b00ca114445b853d1476216444587f3011e272c17d8c6698cb04bc0028a0b04820454017802d18ae3192126ca0b048200bc016824d14660ec4607838d071e283c1968341085e284c62c836511f2219c49a8c6b070e289a635c03100561d7c5c984b909d2285a62cc3fb080228dc60ac84b10250e1e03089ff005e00b4001800113f20d9447b8871120e257c1ed82f30496) (ReplayFast.packedGroup 6 0x34de1d48d2b84b60a6a62dc42718b5342e29a870c9a0b0ea41c44c6598ca199c4084c659022204c3348c5a98572fdc28a4c278a7212da612ca2918331bcc3884bb39022204c21288de92730e5447cc04f027d237e32f8bb290d7111c41b4157878207ec0ac4003822a1f646328a0b00060e5c5078c1f147631ac21780310056285c3ab81571396274c438886b13d624e468241578fde1f62031c42306e9000e3ec8c651416000c47c8867139a30ac3fa40038006283c0008d0b140d000e3ec8c651416285c3ab8c190002281c3ec8c651416285c3ab8d151436045401489fb140201641db810902ae178c511806313fe00bc015800313f2237c49c8283050e309461382ed063e23c442a88d1049d342e1d58d0a91b7236c47c4d2186720e3268ec3390715319608a8c6507261f6450b8d2b1a421fbc68e8a27139612e42e9825b10e20e341c789eb0fce111c3a08a3b1a6b1e644104c658002281c1d787d918ca283c50b8115005e00b43f98d21139a289c433825b11f20e34196836098cb000450383bb142e1f646328d21144d342e08a8d0a9a6708bc698c6f90e1d34be4e687ee9a5b1f943874d2b8fb21d445174d2993e2349e65d87ee9a3b00c40158d1c9a4b26dc49c4d23988e1fba690cc250e96346a68fc33906ed34762748d1b927221ac68cc9d30fdd342e61e8d0a9a2f1bcc3864d159a023282689c67d0d813446259870c98cb1f6408a8339071a090412d8a0b0eae3192612c03100561d2c6124d0f989a2732680c95b19f71fc443689d4996b0b9c03d4c2f8f3e33ca5ffc3b310051f6651987d917fe00045038c2f196a33ea674c241071932d63a18031005632d2617c39310012ffe3ec8a3317fe0e4c08a8031005e00b40158c2f0e86213c4258a23146e28bc6528a13065e10041b188f910ce24d46744c2f87260004503884f109621145118a37147628bc3428c2f1009331e62189dc97ff283c3ec8393146600045038115140227ec0148bff0ff2324c3b0846500b205623ecca330fb2000450383b3006200ac4008743100632d62f38cb5142e288c4aa8867126a331c2764cb58bca33b23ecca33196a34043ec8a0f0002281c08a884b108a28dc51d8a2f0d0a30bc018802f005620143a18a170aea13b465289351426343643388f91809236e4f088da9a1732945094d0180020ecc5034cf98d0a339c65ccc070ba931664e889628fb331646658001140e04543ec4bcf979e1752653c9ed12bd31660008a07077e0454427884b108a288c51b8a3b145e1a146178d0098af2efc4104c2f8bca286c50b8ca10c7615d44ab895999a61af23ecc5e5143632844ac886b0fb12ffe0008a07077e00c40158c2f14762ffc41e8a23146e28bc40285e51436285c650863b0aea25544338935130613942e986bc985f000450383bf022a33e440285e50bce286c5118ca1177e339a030c1e302b1000608a8001146601841cd83991416283c6358c2f18ae31ac12d842f1972289a48bc08f086a223c4d58916975709043954061800228cc08c811500c228ec3f9844718d6283c017802d005627344e9886710d623e446f8361065a0e2c1c883a90482282c615828291632eac4bb4061805e00b401587f3139a2754433886d11f222c409f8061141e0d8461e832d1426329421d83a90722282c1208c2b18c901863f989d310d6237c4e5887113d601844ff802f005627e419c8c6b074210bc1c688251046339c120869703da230442a888918b2023c51382f104b6329a684c4291025341e373874519e713143924cef8b32338e37987ea99c31bd43f54ccd8cb2206265ccce10fde272c43889eb10461e7c5174c9b8dea1c3a644c89f13b22302634c5411999316619c8c59085e0e441c58241074631a24bec9d912f930d61938472984f00c4015875119c522ae018802d1911224e19d840d06e52196047886511251f6646f89391935000608a8001072604bc4558cf3022a00041c9812f11561f64438880313d6309c5118a170bc2286c6498447147620043a1842f006200ac650895510ce24d46824c279926111c51d893b885e339a483c40107b922ae1c9802f005a22ac507884f109621146528a23146e28ec5178a130d0a0cbc200836311f2219c50b898311b315d436248ab992610bc4278845144633bc51d47fb84760a723d5c99713da24ca000c02b005a045400087fb075a329450987ab027e22ac50783ad194a284c19788010e8600bc016802b06c223dc47c887110ce241c46d89351972309c1208a0b071e0a1c2178c3507b922ae08a80010ff60eb44008743005600bc6358c0f085e111c1208a3b125e282c14188d9142d1eae017802d115622bc433886b11f2237c49c8c9b0f5523862c7867d0bfd2366018802b11b22384438886d13d624ec682c8250ba613a23fdc7fb196b213c51147fb9a0e1fec4258845194a28dc51d8a2f14261a146828a0f18d6303c217824119ce27ac43888d911ee32d2683c84b108a0eb451b8a3b145e32943428a131a0a283c680cd0110093416017832f0802301447b8871120e27ac1ee83df104210bc14f87990f3a0e2c5158d038fce1dfa680c743108a28ec1d6802f005631ac6078339085e117c120882506e627ac1458871141633fe46c828299fb0cf45f24cfb8726200a67cc42f192533de669893699eb1ecc4104ce9942e))) (q (q (ReplayFast.packedGroup 6 0xefc2f28df69c1f12e4705c1150bb9381e3f3877c9bfb16143f549598aea25644b140d39bfa034c702c869155937fe3ad86f30e1d21a642280b30162111c433c3ad08f5034e5548dff156237f4312886701a62a046fd89cf10d2278c05980b1088e0e847054dfb816602bc3f987ef07361d0c3a28e051509034e4338aa901a619ec31280b1015e04241db815b0d9237ea433ca891c1e37f43128dff1562381c4e6886713be38345468441016602c43658daf08f1383e6fe86251bfe2a2470389cd10ce277c04a80910d5a182c5588a891c1a2a346d78bd89c1b10044064e0b9b5e11ca704c1150bb1381e55480b3015e1fcc1cb8a850fde1d0c3a28e059a6e2a82701c4511069380665389809bff034c04a80910cb2198c3564dfd81a6025404886b10c9e1aca6fdca9d1ba62a426fcc7cf0ef937de084815a9beb331c4064871816602c46f889dd10e227ac6f9c825085e11ea6f8c0b3016220341fd847c9bdf1e7c3a28ded9a5220826f5c70706e537a621d8a8c9bcf31dc4c14de58f36378e37387249bc31e6441a4ddf82060de26eecd2b1509376e1f98a8c9bb3024c03880250e021e143f583410585375e1a182c29bab1d6c3e748eb91d6023a6e9c7511b9a374666987ee9b9f03bc1b04dcd8aea1af26e5c0ef1ae537264f8899b93a2266a6e3c0ef18bf317c2d74dc5875605626e0c96b137a27ac2fe87e3104213bc37287730f321df45524be78f3e1e745508aa50ff71bec3be40d3812a024406987fb0d61034e039806f01a619e434f86768bdb064436040d3812202543fd86ad0c122a54069867b0bda37041a18aad0fce19ec3128a45140a0d140138be70fe6370e1c98d5a97cf161c4e589cd10e2219c4af895517ce17526e0ca95153a0eb41a1883d1002161c3a187e7012a29140388a050eb62a842698a91155213142ba85d512be21c449984e309461284013833f177936f625c8bb89b6b01c45028215047d17b606987eb012202543fd86ad0c1636f405980b1148a281442086f70df2009c6da85ed1a8205340a480dc9b6b0eb46adc8411ab536ce4b089e1137d1fee36487fa9b630ce46714bd182b22a023fdcdb5152a36cc5568bd10c4a36c45408dbf016602bc3f787f30e860e4c1cc839b15121fec5424dbf816602c44e6886712aa277c6c280ef15120e8423e83fb084620345584dbd9b6a2a546d98aad17a2189404a80910d6236c45408db90fe6273443389551b7736140778c1f151136e605980b1072635026d8c0b1015e05640a983c10726037c5428d8512aa219c4e68db10fe936d604a809100e601bc36586b1108219e2669ccd3139d36ce04a809100e601bc61c86cb0d6220f433c4daf87f62032436c86d12b636126d3c5870eb62a4455084c5179f2f3c6c24da192be21c44c086c09ae70ecc5404bd1952a19ec3128095012201cc0378bd10d6219e46b98aad107a30e26b9c1150b0e02c40578da70bb2037c4af8da110e22a244e580ef1502056c1e083931b652f4608a8a950b0e19ec31280b1015e1b2c6d78a8917a22ab42ec8da712be037c07788711502272c6b9815a97a32a54312867b0d9636bc54481150b0e36d454080ef17a136d605880af00de281408e83b30222056a6d7cdaf1b42332c5564da1822a161c2ec895f10e2272c6d0833f023a2a046da8a9106ee08ec5428db78736366a6dac393074636ce3fa8a851b631d5c5484da1816202bc0488a451b42048a6d7c11501be369e2c38bd081a70254048807300de181c33b86b30ce220fc06988129b4b329c4e54d9b8eae1fd21b6c0df01de0dd454440d38c0e369c039806f0ce21b2433b8091012a1acc41f8d9b0fd21f9454a867b0c4a111c0698a8106da0e2c6d2895f10e2254c6d78d4d151136be2c3836b12be21c44a98dad8b5a36ae25187129b4b20d41fd8093148a3694544836b07220e8c1328da98e661c3a6d2c58701de36146278da49b4f024403780db03053696049807107260d7c19785d5151a0fe416287b91542368e2628a9086db024452280d70245034e3f28a95016202bc5228071140a0db4069815302b6035c01383af092e08fc3894cfb99f6259a1b6c0b1015e0db46d0c3a502b50db62c380b1015e037c6c2836d12a636760ac8871022a3672069c06f140a034c0884d9f90e236764af85d89b37009401086070b45366608a8c929b2f161c2d64d958aea364e33e86bc9b2302cc05783b11a55363e3ce88209b1b16840c04d8b86ca36261fd88189b0f0ef44004d858b0e16ba6c1c0b3015e0e4c6954b898fc62e243fa4d8184c21d026bfc07300de17043384d7d8a2e188a6bdc7a90e4935e634288209aef1d0c3f74d758f521c9a6b9c3930fe535c631285cc9adf19ec30d4d6d8c4a20626b5c58b0b1a2e6a6b4c33d067e009a6b3ca411402029407180ed1735359641e88109ac71964408485793b6215a5d4cba9011d23563d584e290bb023c446885d11aa092a6b0c7770a4213ea6afc9971abb21c44e587ee9ab702cc0588d409ab303ac1af4d5781de32526aac87d00d9354e3a28aa89aa331e43f94d4f888211e26a6c5871a9703bc2d74ba187321fca42ac8551741352621783fb08f1351e26285d49a8b1fbc0778d4393aa31542d74d41888e11ea69fc0ef06bd34f604787b7112225fc4d64d3b93b224fa69cc5990c3931fe4098c7f18b5) (ReplayFast.packedGroup 6 0x1c40378a05148a01cc31288090cf216643f58a9113122ad43dc8e5f0e7126263428dcd1312262c4fa88210f322ec24abc0d312b60f5472d8ab50ca62ac43278a950b0e1d6c37d8a45012a18947418799109e0d9e05a80b301621b842f38a8110020d9c4a9895713da27444f589e31ccd0d9e5028a450b5e16b407784a306ce2a22742c9d112ad3a0e37d8739099e3a06289877c9cb7210c72d4e7f95522ad43428dcc9c9b174c2754bb584222ed24adc6f312b62a9455487871561256e1ea8659152a1d6c2c38653153a2a9404980951552256c41e8ab50f9a1a143ce8e4d0e71256e3ad8801074e256a1b3c71106ce08d46e5cbb50fd5256e3ad88011512204c1c983d50cb22a542c3862507f61c3438784a3044616b44ad898b11fe372c1b248ad93a222b272fce5f1cfe305a738ce7113e539fe24d86229cfb21144014e7b8fc216ba73cc9d1126d39de37a8bb09ceb064c3604e738dea1c325d8c7eb0efa1dfc2898bb09ce32f843924be5940a29140138c1717c939be01180d51af939b6223883a9cd71bd4734c23b0e25399e4068d4910453996048806f1cb9398e72f87ea9cc31fac60bca05148a305a72fc09100de0d0472ec3450301396e3dc88329cb30d043f54e5786862f9272ac4c51ca717543928e5197c22592727cc4510412f9e3cc8be69b83372441049cf82a62a0233ac04f0505116e217838887ab034c05a845b016201bc0398dc10cea1b841ea884715690f5654c80d3016a116c058806f00e6370433a86e10c4a273c1ea4e4d904212e465c4e4993a2258c2ea49cf87f61a3c2c78ab1101a278c4ee89d113da258c4e789eb10421e645488e491c97213c5564e498fde17543a1874b09722a84723c6f30e710f5606980b508b602c403780731b8219d43708a990c4a213c5548aad1c8e0f543f74e478ea22a42722c58f1a8d38fe62287f09c53128c71643d58d1e163c4e689cf139627844e889ed12da27c41ea4dc19b822a426f9c6f917ca376e10a87129b8337cc4208e3f1be6203c54c86251c52213454e43d59b8217fc412832d02ba10bc1ea8dda9c532ad455686811c5137ce71f8aad1be6116c54c80d3016a02c431286e1153a2aa45488833156a390e3408dd29c8313bc3be4e3f88b638f64258c389c7727cc71cc7db136b26dc4da4e378e8e33ca71ac4a315221d1c719c4c50aea138a712c33b0fd537ce554879908b62a6406980b5016201bc0398e25156a37cc338884d0dc138c63a88e2d8fde381668785ac9be718943318a9d0d0220844f589ed130237345484df18b1e19f46dfc4c51b4f37346bfce010ba934d619f87ea981302540398025042614543c14bfd9aa61fba45bc6f304761d743884867939a1fd233bc79f098a16de65c882088b7116c556807300de16dc2f086771522179c5408a951532163c3698625116e2ad43478bfd10ce2a225fec0ef1b0a369c4a989ed12be27ac2ea84b9098a2a84379893f9a6a1ce245bc45b1c09219e05980b1077230222d1c021004a168a22dca9901a601bc039845b0d1e2ad44338e1f0ced22363ae870c90fb223404748679532116c3478ab50b6e1b4c06986250b7e198c5588aa90f0e2a9437a870d0e26219c4194871898a176a433ca9115521e1c55287510fde27344f089df0fda1ee43b182931be1214e63c87ee88b716dc54c858f14820294500862508b62ad442987f3139a273c4e589e113a227b44aa89df12da26fc4f8895f0bfa17fc41088250baa176417e854d038a1224060808f1116276c45b887f1282219c54a866315622034554818d17f9219e6c285ad0316147c0b584fd07aa1dcc3f1485388b62ad42db86d3153218944298663152a2a441c9858f016602c443389d113e237ca433c95712c6273c2d685d509ae1fba429c3930b6e1b4c31288711561116e2db86d31b7216dc54c858f0da6034c05880af0c4a1fcc4e689cb13c227b44aa895f0bb204544298663152a361406f886702a220dc22d881290cf2a546df8a8090a72a642c789cb13da257c2ec85d5139a27844df896d13be29040528a010c4a2ac440685fd0bfe14841fd818d05b61514244815d018201b443e8bd913b22a34429893f079e004c27e86ef0fc516de54c80b1015e01bc0398625153a19c433a8d7f10ce16dc0a885e507262a44556867d1552388e3a88e231b99375e047888f1356229408d45b7953a16dc3128e2d155a2a444348dd69bb31ff423d4dd7956a19f42c7809300e228145228aa90aea1af44c28983131227444f0898b12c625b44fa85d50bfa20846c784c509de1e645528aa10df637643f5878517632ec46eb4e2f8eb62002716c7ed0be1219e08a8e25156a219c3408a41014a1894092858f0bb225844af896713c227b44c5896d130227d42ff86c10d7a339c4108189036e31a417e8e2b811e223c4d588c503d5219e7128ab50d020454540858f0bb2257c4b389ed1316272c4fa8e2b155a02cc0588ce7085e212c4334e2b816602c46738ba1085e2a2421183a108e538a605980b115521d446e68985131227444c589cf13ea1fdc4128393085e11ca713c3390fd538960698e1e9c47334c3fb4d838736360c5424e218ea22aa270fc84110d538764c589889c37008c0bf8d7c9c3314543be4e17939a2e0a1f7c7e90a26188c1f78b9e9c2b12cc709c70d0e621282708c0b1015e)) (q (ReplayFast.packedGroup 6 0x1f8a48fc9c10fc523be4de87e2917f270c3f146f1931e1bc245ec98d0de122564c986f091232644378488f932a1bc22a8c94b0aa112464908490910f247c24842ff91de0bfa0e5c8bf0395067645e819c81972254065408f9122023a441c88f011d01b6443806c910322040364863910601b2009c8630025217e42f801290b7216c0094bfb80722fea70ac6fd1c29384e37e8e129d2b1fcc5a44e6f8b4239ba70dc5a11c35302637a8eda842f085c6044d078f36341a631c45118c51cb6373872c990b1d846424e7786863a525f9c3ab1ced132e0258bf2863f02ac18f432181560c820f7c0a903dd07ae05481ea83db02a40f640f5805a03d207bc02d01ed0c76055831c845300bc114411b807e046a125c0410495093e020824e8957010c2654031806212aa256c031095915de056857680a700ac0294051805601422bdc0ad0af515e6056857880ab00ac02a40f3805a03ca77dc84b19193be61dc8892984f00e46134d918ebe36422c0c0b50b01133e02584ce89a3012c26844d38096134a02cc04500b1160e05a85828aff02d42bf410d806a0432087c035021d044601a8110865702cc1954057808a015a0fec0b103f92fc60258bf08247011c09144b7807212da089c035022509960248264847f00dc11f4dcb8162372a6b3c5311acd3bde1a08e969deb144430d4c298a221e0a4dfc9e1137e30a2779c5110ef93bc628886fb0f761df24afc43b12bd3bbe288856499b7336c3624eed9d5e2cb2775c67b0db53ba665d87f29dcf08e414e4ee5986635e2771c9cb1dc3310c6c748fb93a223ea76fc68f16493b7611c870e934b27844d2488b833e11da43fced10f5e023c44589db10fe1e3c3c6806c9db71df4298870c9db307641f94ed785720fc276ac19910192226444808e96db13145b64de3898a378a769c4eb09da12042564ed18c823b3e204880c9d9b1a2c4124ecb81d610241af4ec983320d7a763c21307e13b162ac877c910b01b44bf88849d871a3c760c58f0ba93afe3158b249d7b1c3425184e29d7731dc4b04eb98f0e2cc242bc85700252e9618e806d174a23ca681cd0307e1249e4e489269d6f0754311492593b624924b1c9d112c6176275ac4b90bb9086e10d821907e13ace3cc84b90e713ac63d488209d4b1a046f64e9985820fc26e5c1cd033e07f25b6cea50e49257e1d4895f165e24bc1d4834107122a5452e8ca504ae257c5978b6d1666094c50e884b1b962cb4598802701ae3ac26e5c3a9194a04541a08a5d143a213c74c8b2713e21a144e889630dee17646e5899c9d633384757c78716553ab63b088049d570a3423d4b6d908a2db2754c50f0ef93a9e28784a096db20d441b856303ba028a4cec58f1649257e1d483410712096c5948b6d07520d041c4825b1652090465281150fde274c4e589b713da26744af8b13098a1ca4752c7dd0bb509361d48341081a0932751c2411d4304541c74e9f881a11ca74ec6fb0efd3a6e184877e925727644954e99909e21145968b27166635e4673879f085e2ca474bc25b07113a5613083909d231d2c2628e910fdd3a4e3f98e919b4a177273ac9e3130a190473a880c9d1f1f7c73888229d1b0c341624e8b8cda19ac03d4e898cce19a403d4e878d061b1429f85d49d07119c22f83889cff0ddc1b981ad021d39de222811f0715399e4df87e29cbf135435e4cd58092335272dc451176138d601a80390b9536ce22c88369ad329d4051488993b222226b3c4950a2d35763f18db30ba92ed601a80390b992de66ae895e93d70cbc1ae49df822a176a4abc45107210d9e434895715420d9c1ea86250ca62a7455a868515521e7c41089eb13da26045da4997824e361249bc83d10650d9e55483d506ce255c55089370f321e6c5528599012601c45028a451ced24de4ab836713be2ac41ea864f153a16645508a05148a24dc4cb89ed12661e1c71a8aa50dea2de4386493792ae2a8454884c50c4a0d9c1ea864f153a277c6b38599140a291439286e5126e397c5bcc7610fd61c4c5bc8db49acf2a843a38a90926f38d4548893713a226146e6868512a9277e558836712ae2a8406980b3016218942df8a91098a1d1c6b387dd1cce396c392899913c2277c4068d6907f61ff423e4e678ff235a63c38e731549359e4ab8aa106ce2a443a384c507aa193c54e85750bca2a042df859901a618946b38d690ff2397c392879f108a2ad272fc6e50e1935a63a384c51cb635a43924d67932e26744f689b7130224cc4b28d669ad31b94389870d0ec21fac19c8db49acf13ac2ed812d0d8d0d9e558895715420f5406980b5016201bc0398625152a19e442786e10bce2a0454884c515521d1c6b48e5b0e561c9437286e90dd60d9c4aac869156921b6077886d13cd0d9e1208e5b0b0e02d405886e10bce2a0454884c506ce1ff44aa89e112c227bc2ed8823022a10bc1c7495592aa16b42d784a90f26359a72dc7990f3e20cc55a4d698b0e024c5228999133a27844db895512ca16bc2ed80df01de04545448c0f06720e9c40083770ec208d41324bb186820e424c4c2c10f05256e5028a451ad1255e4ad875b12ae2a7437d83d5012601c45028a450c4a26245588659152a1c343878587094616b44aa89e113062ec43dc8bb59cfe2a425d8c6fb0e762ed45d8498992b61d6c5548957153a1bec1ea80d30126) (ReplayFast.packedGroup 6 0x2c627aac3c5100d288678e8a211eaa3dca7c7c6e70f5225b47c5c9ef10413e1e2b084ce9eab3e1c2c787ed1f1627c44f989f518b226d470e85d50bb23d5c02184b90fb23e343aa8575098213146e686c51eaa18b431481b91f0a1e643ed831906362ea27c6ca19152231fa7c5c8210f3e3d547c4c75b09fd3e1e5548a3118fd3e16379875b0e711c6e2d28f1d0e362cfc5a58afb16ce2b945b5858f065e0e5c3f989cd139633244b5896d18863d6238dc71b1512284463f4f838ea61e747524f818e863a947afc79d15ed1c6e38d8f5e9ec7004c42a8931112e12ac6e6862d0c523d8c1138d549efb0c645d4471b8e363dce5068a8518fd1c6e78e871b1ee627c465d8f7c9eff166c25984a09ee73dfc4b58cc91ee628842d28f591eb7289454e8c7e9eb30e5c61e8825086210cc41087dd0fe6272c4ea8ca71c3a17542ec8f570086123438e854d1eb621f41128f5911211c6e1978f8115c62b642c78d5d12da12e44e689ef0fde20843a1871b0f32391c56e4f81865e3dfc4b6858f1443288454c8c7e9eff27347becf751ee53dee18c87da9eb3216c3b98f589ef310cc2188ba89eef1f9c1c54f71865e163c4b689ef104a24844b3894b11de23dc4c08f711ab93dd61cb87f29ee728d45568c7e9ee33d6c2ec4f6f824e1b0240dc3fb10353db608a838a9ed705a45cd4f6990ae228408d4f678bca2ffa7b2c89b11013d6e0e28f57008610c4410854d1106222444e88c51ec617fc36081631eb53d8e197862d0c5235541fe836313d602e41ca80f49ec30c5c0f1847a9ebf28f455a8c7e9ebb15d42754f5b879a07ac1ca89ea9eb3030430249ad808610c441088eb011e37344d687b691d7010c21888210a9a23ac2554f57815a02a43624f5594522a8463f4f5398b6204a7a8ca99003e006c00e897e9e9f0e5c19785870c4e1fcc4e689cb13aa31344b68ca71e9b38742ea8f4b9e761af27a4cc890bfd3d1e0188f45802624a27a1c89f02353cee246853f0b5e16b407484d50a463cea7a0c32f12d93cfe0dc80c1031205aa79ec3b310013cee01889231256215437584aa9e7317542ec854509aa1af44c08c43104a3cde2188dd69e6b0d0c1324f3397ee128429c8810991306e40b1816903d6322408d4f3183d63cbe43188c4928b07ac27e894511893cb631288109e5719f45774f29964e19f45924f27918207aa792c5890c4e1af43608c69110623140f5818903223c8e2ff85af1d0a25ba790c58f0bb13c7e3608cd10c722ea278ecf1d0d0a1a3c59a4f1d969a19f45a04f1b85661e0278ccb490c562cf278bca33169229cc5558b6115961b0435e81e903ce3c562b9856d17513c4e0858f1188420dd2787c39b009e0a1a786cb4d0c562d02785c30d06220882784c25f0e813c1e160877e9e0b156c3be4f038abe156c2504f018f0e2b222c0c5550b0135d63738d749dff2d143158b389dfb07640c04edb959e2d345738b231ccf15d402784ea9c33158c3e786af813a1ac2355c6af013e1aaa5f6c09b012e1ac25f2c59b0e021faa5e3c1dd024529f65f68b4494f302bc02c4a758fd6171c5da834509662f9403d4a71946a2ab403d4a6d8dea3a02534c7010e06009a524c6f50efa156c5244a65807212cc52c4a618b9606bc2e34a5d92fe18ac4e04a59808e01241c74a55809601243a04a51937a08641c44a4d8fd617242e3832d01a2037c259835f0686264a524c6f513921dfc38989d184262742522c7530fe1290e37a877f0e1e087c4e84a058c121df24fdc99b18b21d3c26285d50bba1f7408a872904820e3a4f6c1b9111127861a183451329276e37a85990966276628984a093a30b7c11f49c9970e1bd425a8e18938f213463240279462009a4e2ca1d138d270e51c89c4938328944e149bd946a27024dbca3d137926ae51689b6932b28644d54993942226524c8ca091325263e5148990931b28344c7498b942a26324bfca21131525de21d8bc6923728144bf4045940625da019c033008900ee4fe803a814700a448d40598066016202bc03300ad014e053805280a3029c0284055814e0152029c03d00a5014601e805080ab00f402a401f803e028a00ec01d0145006e00d80a2804f29c401349c794ba009a4e2ca79004d270e5328026938329d401349bd94fa009a4dbca6d004d26ae52c8026932b294401349939492009a4c8ca69004d263e5268026931b2954013498b94c2009a4bfca45004d25de5218026813302640134097812e009a025c04b004d01260248026808b0114013403b8076009a48dc9fb004d026e04d8026808f011c013406d923601b2009c91b0025232648d88c8914f246c453487b923621ea047c97f011d231e4bf88c690f325fc43c489593562252441c9ab1105218e4d5886290bf26ac42f494593562512448c9c91121216e4e4885a919b272446648a39392228a44dc9c9113521de4e488768de3276c378497193b625da4a0c9db1281239e4ed88e69197276c465489993b6226245ec9d91179244e4ec891291cb276447248d193b2234244fc9d9113d247e4e8891e92db2784733419d93c206724b5c9e112d924264f0890891df27b4477488793da221a48ec9ed12d5072e48e81ca81972474065490f923a243a459c91d116512464c5849092cf262c4b8494b9316259a2a8c9b70aa10bfe4db82fe8fc7271c3f14921938a)))) (q (q (q (ReplayFast.packedGroup 6 0x310c41286890d16208c4e68cc91ffe24246268225005e0cbc8108909189a089c112802f065e18e47e38d6b110a2e344b687b10f6a0bdc447848707b60d642d84a03940602945d95021a02e40842c585ad2047121c4b6502190be216c45d887d02da407280fca35155a2eca80ec2f707c1406e3f989cd19923ffc4e58c43189a2084411868b0d1210c480cc88910fa2e346aa8fc7094e216c80bc58d01d2317a253c58b094e16b280ac0c107b9404e46088c311123f1c808cc690d79403680382ac8053402c197802910262044212900c8053204c40884250c4a0d9c46f802913fa1a14807cda71041403646f84ff0eb628c43cf8a28a0170d9c4085009923e1b9438950078b161bb448f50058e060adc3bf50038b0e1762800c587123d3ffe19783ff01e20d7a7f2c8cd04513f7e5068a85176530be38d8c2f1fbe3f945b54ff9803e006c0244fe58d0a3f927fbc35f03160f727f7c04f05093f965728b671fca1d5c5904fe595ca0e5c3f989cb188620942188433104227346648fc513aa38744e98d25121217cc5578a77065e3fdc7f2835d06be08947fc8fef1ffa3fd45c64ffd8796239c15683df1ff702ec0b64ff9904a10c42198aaf14ee06640c581911fde0f7c36182ad18d2239c5c64fe5904a10c421983ff1fc93fde3cc8fef16ba1bd44e8877e9fcb20847f28ff58f4a2d8a7f2ca37155e29dc2f98b8d11122e9c4608fef16ba1bd438984a3164215bc7f284ed009e07aa7f9c6f50e253fc602784ec9fdf363c5b14fed96aa1bec3f58343068a3a044e14feb83d61b0a617c71b1fbe2dac3428c2f1fd3208427f875b1fcf2d8c3cf8b54985f27c44cd8f990fba13fc3a1875b16c62c846178b549fcb28dc55786c10d8a14947f1c06d12f619327efcd631fbd3f8617b8c9c9fbf287454a8bb29fbb156c6b34fdb9fa60f727eccaeb1b9a2bda7ebc6950d263ecc3778857171a10c43d888229fab1d6c3864fd3921e27da7e8c4ff10423f3e3ad8fcd96861e7c5a34fcb894616c27e4c4a316f93f1e31e8639174d3f161cb8f4b865e3d2a7e1c629174d3f062438030934304ec45989a09ad708941138d6a9f7f3494457495d8c4e1624197839501de352c4a9895d123a24042ff83cd06bd31461ca80ef18a2352a7dec6251b993eee3ad8c189f73162c2c688549f6f18e47b94c9f993e27aa2cbc59710b53ed654f8a6717513ece3768fb18b2a25b27d2c1eb0d8d3e6e1238245171d3e4e72787f09f0318a47b9c56f0d793d3e4e98ebd9a4a3af27a6c4a30e193d2e1fe822706b93ace14382850402093a6dec6bd0c523b4a495c92b124530ae6158e8b102132265ac8575163530ae37a881305ce0b84389877f0f0612cc2ae8c2a94431d6c7b9857516a11c6e78e871b19122cc459f8b4b15f629dc5578a3715ca2dac2c38627065e369c4128433086228845b383970fe627344ea8c4d1c3a16bc0778f249443288427f4da78b0e27c44fa8e8518b23d3448f4c899e3a369c6448b69169a28ec53d8ae716662d047a78afc9913369c78e8f811f4636f45768ad115e22be45778af50b0e189c75989f113de27d462c8cbb12d638742ec87f30bfe1b041cd8c889d67363c57b4dbd9e3a369c7c08fa3065e3d2c2c78dbd15b62d245a283971f1e3a547598b429e970cbc5928ad9167a2ce42c383971f1e1fcc59b8eb393961bcc6538c430baa3acc4104dbd865e163c7a588251b7a10cc21887171f1e3e9456f8a6b15462d6c7c986270e9a3e6a7a5c58f13e227d47428c591976247c70e85d500863ec43f9839715ae282c7a54fb180862cbc5198f4a9f272b7c7ba8b5a9b7b163c7c98d8f16a21bcc5b088210f322b841cb8dbc97732ee44e54faf9c3a1af27c9c8210f322b7c5ad8b4f072e1bcc6dec7f30e7236f44e54f818e863ebc5788af915de3e047528af50f323e4a7d7c7431f623ebc5a487ef1396310c41087991f262d146c78b469f631d0c59e87ef1396310c41087991f262ce46c78b3a9f5f0cbc3a18faf0b1e27c44fa8e8518b232ec48f8e1d0baa17643f780430fb22cbc7a5c6271e953ebe2c78743104a208421984310f323e4c7d686271f621e747d74fb18c4e2d845538a6f1f361fba7d7cb5b1636374c5ac4fad9656363c5964f9b93aa351470e8f249f271bd43be881110262fdc7cd4da79e3a369c5a68b330b0e3e4c7c887fe9f571db42fe4fa98f3e3e9e66e8dcc9b4f3c746d384fe9f4b2c945948b2b0b1e3e3a7d1c6f51022204c38685391f3706c43384f9190020ecc2f54da79f362bb45788aef1f222bdc57585870c4e369a7cdc75b1f362c9458a8b3b166e161c33b4fa1980e20827cdc75b0b1e28845a38b431e7319dc58b4a218b1e0cbc3f68a211e7217542ec87d91f353ce64b0894b189a27d4410879f1e722cb47cfc0ef1f3b189c2d74f9b8b1e010c2628b13163a189c3cf882113e227d4742891f1c3a3d2a79cc94b194e27d44c0882510423d5c21984310f3e2cb45378f249443163c3ad8b291ee62d4454f8a670c4e37344c289831d0a31644b585af0b5a17fc2fe80ef01d2059c79c471b9e3a1c6c5108b3f16d6163c7ccc4ff0eb62d8c5aa8f978cee2c82510cf1d14422d345a0858f1f2613fa7cac2230e1d3e4e3ad8b6516ae2c8c26285d5194e26047968dcc9f231d6c57984c515d53d6e3738e54944328847ad4f738eb6) (ReplayFast.packedGroup 6 0x5b482dc5930182176282cc7f3139a33247a58ba7171a1a2446350578966171a82acba7110a2e344d390538f4a1e52828c24f04fd413e1978f4b06be218c05d88bb02d9231e4f889851186231c5c6504d98c23f12822c9f1130a22ec45a888311821a24463cc6903d61b12150c5f3065e00a420082a1169a28ec53d8ab315ce18ec70689e313ba279c7428c590e42387482283950b0e365c6c28bc1123e121c078843907ba0f6c107885b117205b434381b70d8110e621c81c903761b0221ccd8501e22f042c3832f08720bd41ef816d117222d445188c1023607ac2ed8f3b0d8d10e621c8919118e023c823c1eb1d0d411631d8e0d13c623ec7428ab314f628ec197840113d63ffc7a5835f044a03a42c38d97123e121c817c8551aaa30be2548b2285430cbc0148401205e41145118a9b054202242c38699209a2092150cadb153a2a6c51185f3065e100461782eb208e0e5456185872096208c4f889ef123e31dc48486e51c1a0f741ed86430c8a1dbc14f82a110c62d145cf88bb0efe05b43c180b70aba27041a18bf30039411e54d8a23065e100482590471045412e3d38b46985f30bc54d8a23065e10042c3904b209b27c44f7891f18ee242470683db0c8619143b7820f05a6221447682aca097208c7e784fe8eeb0cbc4f189dd11f6247c39083dd07b6083c3ba82ad00ce089c0b680e906c5412619784011d2a153c823c9f113de23ec63b89091ffe3d2c70683dd0c8640f445a8d549d2b0cbc2008883111222ec74a8e0d0c8619146aa87239e960b4c39188f69d2b0cbc4f189dd11f61c8481e83dc985f2b6c197840116920e5c74a89cd1396242462183db10461dac14f8799185e1dfc5a250458c763834821c9dd2083310c673503f81e20d8a81ec32f1ffe0d7c81dc0e902d940de078903586c616bc1128f60978316345e0502f805210cc218902f206a40da45fcbe1117d40e62f58802a06f40dc56d4cb38d2e32ca81bca9b1446298c27f8b170e863f3c3ad8587168e2d0c26290370c86191465c88890f26355265cc697197233d281bc587065e38344f18e8518b2266c48f8d850b5a1754395848701d21a5c7cd50358c7638344f18e85115627744f38e1d13c63164742832f0d0a161c2ec86bd0baa23bc01f8f3aa05f10c4219842f10120f248178adb1506292c571863b1c1a278c4ee89e71976310c70e87f317420e4c816502f886210cc2f9902f14c6288c54d8b49072e1fcc819c397065e10044e689cb18ee33244848e0d1f8a27ac7ff835f0a5a089407485a91aaa220442d88ef116a2394376816d20630ab41ef502f886210cc2178809079218ec70689dd13ce310c70e901107260e5c1ca8a73155640b634285438d82208435e81e30a8611dc23d888905ca2304216818703d5404631d8e0d13ce38744ee8c4313c632ec47d8e85086210cc197840113d63ffc7a58c3b06be089407487f314e62aac508c4a70e371a2480844a79112129c5c640298e3600a4508502b9e2a1af27facaf70f3e2bca7afcf5f15e928465088afa9fd322245c68fc71fd23d8462f4fe981da038c253cd55094e215a508ca8914222eca457c685200500a638d8029115e2d2a71cc70f185f1bcc37a8b430f522d12457ca9d144a2eca13ecb470f3a2d12014c71b185e00a45728b6b04fa2b347fa8b6701de0e5451b8aaf14ee0cbc457835f11ee23fc3908c4318aa38e411282271fd21a2c3449029171a10c41ed82f7104540a67e38d4b1ec3162c2c688569c7303bc19783951fea2d9c457835f11fe32fc47b8c4311fa3244673842f075a0e5427f87431642013c49c8f61050d22be07783fb115e38e280dc4a30e2138e61d684ff0e861d6c5908b6316aa15d43cf882313e227cc45689b51272406c3ed48af885e0eb427f847508ee1d0c3ad831703c62c845b18b55127215d43cf8e39115d406e0f1831708f93fd60778395146e2abc53b832f0be62e844e68cc91ffe3d2c1b0822506b2406c21984311fea406280fc21905853cde2198f3684fb2b9413e8397203d09f62f98ae504fa407e80f8b669f33161c7cc501f8b0e1a147cc427d8fe627346648125146e2abc53b8fdf13d628dc55787f3139a33247a58a77024a3f7c17884310866272c62189d51c3a3ffc78f8689171a3f1c4448d5510e640641d5842f13a63244626832f07f6161c4b68475041a0c5c13e85ad0952014a7efc7f3139a33247a58fff13aa38744e58c43044a0d6480d84330862207c78f4029985e00a438d4e298c4a38a2014c0291fbd09ae4b68935133213ac13587289fbf2ad451e8bb293fb0d0c1a289b680533f7c4fe8029072e407a80ac32f174e215c1fe9014a0271adc27149fd80523f7c4fe901f0fe627346648c9e9e3f404c0f58f1e85e30cbc3f989cd19920d8407780e91e963ffc61d89d51c3a272c62189d31922242441188250d161a24178901911122e3443988c111e235541e58fc703d605b436383e10ade15cc1048053063e09f2178c2f105ee0bec13e83e104fe05b43ab88b910ee014a813c0a701560a1a812c2d307bd27f619785f3005e0894113901f0fe627344e589d5189a33246218e1d1ffe280c4fe901b06b2207c21984311e3e404c0f580ef203231a467a87af0d7a18e46b58885204325b42d88487111d40663f989cd189a40624fec9fd14822eca1acc7f31396)) (q (ReplayFast.packedGroup 6 0x292c5058a83086210cc20087f3139a272c63b8cc91886383476889eb0c7e0b643428ba7110a20845c689a720a521661a1834514b1001e1508029000e216444b83950726337683c8431086610bc197840110120f2461c85e514fe281c55e868519ba278c4ee89e711f631646218e1d0a8618fc3209073208a089c44c9067a0d60d8a66ec685140e29fc21884331c1a3b4431f9067174e41d466e9044a0eb22144d38ba720a62e32833c7931591225e003839507261a145498a1b20f210c4219842f065e100440483c920ce278c4ee89e711f631646218e1d1042150c31f864120e6089c1b1906901ea225c44f8889023615342ee5073974e1d645c650678d0a2a4c50d9079086210cc7068ed10c7e3a8c5d388a11186231c5c681eb18b2419c4fa8e1d1d0f1b14743853f0b26046c2ee5067a0f62082751c7931659216601483c90542001c1cb8b2f072a1a145558a73072610c4219842f065e1004404885911f6316475189dd13ce310c70e85430c7e19048334ea387260e5c1ca8b2f10b2316447d8685086210cc19784011c1a3b4431f9067130626044848c431d462082833c395072e2aac5398a33163e411444c8ba720d641761138362a08b230c5c681eb0ad21b12751c4011c1a18945978acb155629cc519843108660cbc3cc887f16b6333c37a877f0efa29e414f89d10a220f7c389815d0b8634e435881dd03e60542667cb2f0b322ab451a90710dea29b408380fd0b8e1dfc4de84b5056e01ea42ccacb0d0a16645558a73155a28cc2188433085e17cc19784011216278c4f88e75118e383441090450c4a18fc3cc887f174e2d6c16983df02ba05b437a8a6d1a72188405b877f0ab626f410c82bd071e047c00e400790b210bc00380a9014e02ac54983ad10023d9c3a18a7f0d0a3d5c4c288ad000a04f47518284800f10bc2f9905d115a001400389a3007e00f4020813d075a078c23d8801062e1d0c14249a388020cbc47d835f1d9627ac1128f4b187600143f684310866333c4ee89e70e42310c70e90731042268c8278d5507be239483b8888934720842188433065e100431f871b0d821af40478b8d02663c542b788d711ea268c8338ffca0e710c4219832f08021a248394ccf88020cbc47d835f01c23b2c7a589eb187610c42198e0d0c7e413c6aa888520c222244d38689199e0f7c48789f71042414e43f9052999f23ec61d8ecb0c7e3554472822500a7420c2c8891e800f23ec200832f06be1fb42f9800713ce387483c9075000e279c70e89dd18861c8447d8f4b065e30ec218843300a61d66344871b18d218fc79886c480a7100447d89eb044a0cbc1af8f4b18760014441808f10fa2e3444e88c511ae23d44d18877174e3ff407a81eb0c7e02fc363891f1e2a15bc373831f00a61d62003c40111f627ac112832f06be3d2c61d843108663834768863f209e35545d3886311ca230c44e81eb01ea001c05f8889123e1a2484183df121a243c70e89f7199d420e3b782aca0bb17cc485898513c627c4706906d11fa23dc47f8c91194e32fc82e9083008600fc01e813d0d721772841d0850d0a420a842c02d0056000409d50839042329c706863f1da210c421985f310fe1c7c634854d0f4a1b1483f822705ae1774096828721031d0c27f507f910a41f64d387948e3f10c42198883171a22ec38f507b8f4a2cb282ed05d20f3296c7b38a46a0bb17cc83688fd192223dc4f18e0d0c7e100476889f1121610c421990450d0a231c410905d0e3e3d9c503471f9c1a18fc2008ed1086210cc1978ba710fe089c16982d707be05b4064800d001e23bc37887190e3e09fa82ec5f314364172836c9e31c1a18fc2008ed113e2242c2188433065e30ec4f58f4b209e08946aa83df11ca0ab43b58d7890b321644f18cbb20da1fcc555506d90b2278c47d89e71c3a277462187211976316473c906ca0ef1ebc156506d88020cbc1af906d20eb19040c886850d8141b63f9840113d60894197835f1e9630ec2f990750c4a18fc836507594e610c4219832f08021c6c839cb8d174e1e347fe50678f520c7c3acc759049e0a1242cce0d1da2189431f906710b223ec73c8c59197641b2838cb2f20df16642e4506da0ce0cbc61d8f4b10c62274200835f01be2e9c21884330fe62cbc5398599171a1a242e684a3163e15a483580e1009e418425d84e4a0d703d4834c0bf01721762833c32f08022aac549859920ab029c05687f3139a274c6648d2506be037c2e684a3151e1d5c2764859865e216482a802d0056000461d906591fe32fc09d505590b227c44858e0d0c7e10047688431086617cc1979055007e002401e8a730fe627344ea8cc9197e3d2c827813d110a0f7c35c88ed10421dac15650558be6418c48089d713e2242c706863f0c4a3b44218843307921fcc5978a350b324194410879910fe2d6c82a82cd0dea29b43f5877f06860d1404c82c2a0ab27c4410843108664152832c43108660cbc200867b0d122e345d382d307be057469c506393e2242c706863f1da210c4219832f080227ac7a5904f044a2e9c44283df171a23b434482ad10fe208282cc4310866416242cc32f0d0a3a4c831885914653a4e021803f1d2629ca831ce0d0c7e100476885f320b941864f58f4b20bf08945cd505d8d0a242c2188433065e41144638ba71e960b4c47b83df194e) (ReplayFast.packedGroup 6 0x297c54b8a10854340445928b2f0c564272029c549091e2e3a003c2a1000e2b9c5998053072e0e5484f8b6880a70a840038b330b322b9c5598a3b169a17cc19780290802425c7a1909b16d2014c47b88ff12021c8465f89e907ba0f6c70682d30c7e218c45d80c11ece2b3c591804f027a04ec0f38ffa818306fc060816c80a72ccc84d8b691e862acc53d8a3b065e10044f58f4b06be089484589e313ba39e439083dd07b602ec8509081110a413c83088ed0112014a850cb33213f3d9c567508b88020cbc1af80df1e862acc53d8a3b1c1a189431f85c90b9a17942518acf1646038402790610b2212f48458f4b110a23b44f58225065e0f741ed904f0112070c8418d5ca137318484d909d9aa2383284dc401065e0d7c7a58f43156628ec31f8ee91102242c44d83dd0fe62c8c82780bb13aa06fc0db80f5197e013c09e50978542001c599859915ce2d342f9832f005210042458b69212e278c4ee88fb1cf21c844f58f67159e420444b832f11f60d7c56780e115ce27ac1128f4b156629ec51d904b110a41841ef88ed05ea014a840c2231646013c2b79099094642042765099a13213ac2628fbb16ad42663a1874f18322d5a84bcb3315ce16642458b690be610047068ed10c7e124447e88f711fe32446928ca7197e425c3c98b64a12f2ccc5598a7b14762e9c44089271ece2b3c591804f212a424417c82ef21020a12848d091171a130484985d5090a12b284ac1c5037604f2849c56909821392848c1c90d062e32248c625156629ec51d832f13d63d2c1af8225110a037c47685c90b9a17942518acf1646038402790610b2212f4248904b07be422e4858e7918b2139435b85d4a0970704827449185ea0ab4841877109222482245cd511c1a3b44312863f18c21004599832f1dd2242c5598a7b147627ac7a5835f044a220444280df113623b42e684a30fe62c8c4e689d30eae349444a80f520c2013c274848d091625b244ac0bb017e0f7c4b682f52105001e15085f30052001c56d8b27112a422c64eca9b1446298c1978401211e278c4ee88fb0e42310c1af83dd104620942a7818b0176412c0e18c9ca11f0cbc2008e0d0a5a04c446d818f03320f741af88fb121542360c783dc912b2c9c44a908b872e0e545a48f67158522562188433164e2a6c5118a63065e22545a484ff1ece1d0c5618b17009e42244f189dd11f639e46218f4b1d963f443ad869716862d1c5c684c5174e15c42755089865e38344bcc52d050e236c0ca81991d96335c09f48db8c92218c4bc4287844e3d2c16b88db050d22566a884011536288c1978e0d1dd2242c062819918c20d7a062c52d065e1004324897512f625e445a806d1e960b4c3c788f712020f7c4eb816d0fe2003400780c90e9a22544774007854217cc19780290802001c0628a8314161a1441289f113de27d462c8c77121238747068ed107ba0f6c31f82d310c622ec56a905b02da06dc362857515c1421e00e898ca0ef003405d822906c53dce04482ac818b0cbc20080c51ee60e5c1ca8685104a27c44f789f511f631644848e1d07ba0f6c63b85f3065e10047068ed10c7e0b4c83b907918723d962f28f57140e3d9283bc5f3146629cc5558f64a0cf0d8c05d80f49fef00744de4f738be6410c751cf43065e1004706863f02621a1441289f113de27d445688fb1212387461d89eb06be0f741ed822501763d5c5d38881110a3a8a7a1c32f08023d0a751d04f129e226c4768089011606fc0db80f5055a1e1c362813d009e15e2062c5f3065e100450d8a9314b603141ca868519ce27c44f788fb18b231dc4848e0d1da20f7431f8ea31ecb35544318881116a227482d80f502da0d8c0df82250bba1764245885a9e873b444f189dd11f61c847fb40c594b62a4c50d85f3065e100406288970e4620944f889ef115a23ec63b89091c1a0f7431f904f037e06dc09e804f1625225e7688b8b1d951c8e344868b065e100439189e313ba23ec3908c4306be0f741ed882301c23f82391c6890d160cbc2008e0d0c7e04c45d38885171a269c391882313e227bc47d8909209e0f72391c7b10f4e1e52098c32f0e4503165498a1b065e10043428ce713e227bc47d8c5918ee3d2c1af8e0d1da241a431f8f6501e9001e15085f3005210cc218800715ae031457184ff1ece2adc56a8685112e04c43208ed103d233464f38e1d0d8104c65258a8302622e343428a0b19a2279c70e907709b718fc7b941318d0a1d0c260856909b620844f88e7918b213ac09885dc912f1a145258a83065e100444b8883011e2e3445d88cf1e863b2c47d8e749e870cbc2008cd113c6277447d872113d60d7c070816d07be080c167822899a3282c5418e0d0c7e41da44bc6850e8613042b484db104227c447d8e7918b20d7c27581290bb9136e3d28ae0818b225c1c983990d0a292c5418431086610bc40483c920ce278c4ee89e718b232ec6218e1d0fde20842a1863f0c820314668854d03d617742ea88c10b263d0a062c4310866220c43288c512a207ac36287d70af2136c2ee85d5018a3cda833c6851496282c541832f08023834768863f210e20844f889f511f6316470e8e8711322e9c16c90669d0f22844618b8d03d63a1a843ced10d0a292c5058a8320ea41de5d3879315c141d645088c7171a31642a690538bba1754062811a912f))) (q (q (ReplayFast.packedGroup 6 0x1fcc5f18ffe80270e5c8264007800e00a457e801315e22b442a1812f13e227cc4fa89f7115a39e462c89b51c3a337431f86410d0a04da0e5c40305a60f6a09bcaed150e293c5078f6715720eb4400874315d6013c7d28e49174e220444d902d21022e3408c81e7039604dc82d80f6a1031d0c57b857520eb1e9c7bd502d886610c45c64fa58ad213042754c698d821af40f585271e5d04be0038afd025e150a4a2cc690a9a13aa097cfa5025d150e003854313e232ec4a24fd987361fca4a2caf921222b422a1c00715f200a457e8a87149e283c5788ad10a860e6c3f989cd13a6275465d8c771922387434288251cea10cc2188ebf0c7e25145c68ba705ae0b648408f0f15d525164a28afc9d7f20942188433101a1af438d84030a4e2ea22a1caf915a2150c84b89e28a872a1c5278a0f15e2150c31f86410d0a20944108433086241d45d38e498f262bda2a1caf9150e293c5078af115a2203420184050d0a20942198431210237442a1412f9c922082009caf1002627d470e8fa51fb1004e578801313ce387431d8cdc80272bc40978af90026427a097c12f07262bc431d8a87141e2b441cd902d213e27c44f789f51d0a316463b8e1d101a100c20286850b0e3afa84fcce715e140b631d8a87149e20241e4842f086610c484f89dd13ce310c70e902ca13f10c4219863b150e293c507880d0806101484b898513e2150a84bccbb21231fbc840c75715d5392627f875b1fe904be578812f15f239247d2882513ea38747ecc63b1fb13f46544801b003e00744c94a4394861faa7d2c68515e13afe6cb85d90d8214ac43188c5037207aa724c63b0026279c70e8cdd8d0a3f62009c3ad086210cc217863b150e293c507880d07f6100c202847703c6004c5d38b8d0d121b044c08c43128b20843d28af68ee7153479b412f95e218ec3f989cd1396275463b8c431c3a203438d8403080a04bc67345438e36222483988c10a4e3e92097ca87149e283c2198431171a2e9c009c79115ed001e0148007002604ba150c4f10bf904be7868e0d13ce38745a68f1d164637345b24013800e0f24014880900260a8456d8a8314962b6431586811e86383421784330862278c4ee89e71d0a31646218e1d0ee62b5c2a18ae31ece2adc360812f1e41150e56d8ad90d02292c54183930732150a3b9c681072616246a585428543004c0038029072e0e543b982a1166a2d245618f671e3a2c9c41286311289331e63b8e0c85433d0c59e8e491e3a014c1504945998e38323b9c013072a0e5c00380290ee62cd45a48ac31ece3c7459386311c1a27746218fd08ee7004c1ca8393000e00a43b989450b4a3372724cf67158125160098393072e0e5401480070d0a10c4219842f0792202478c8a73155638344ee89e7188638742a14773886210cc21783c91012014c70689e313ba279c48e8c431c3a392434088210ee62a4c52d85428ee71a047428433065e162448f85fd0bfe15243b9848f02c616b436086bd0a462512724ca5f152e3c742a140538c763afa009c007065e00a4200801315b62a0c5058a4b15b218ac3408f431c1a10cc21889e313ba279c47d8c59197624746218e1d13d60d7c41087f315c6014c56b8f67156e318636081271e41014e2c480e9123e17f410380528027001c19780290802004c59a8c611c9223dc4808721188627a41ee88250bea3832724cc611c9210044f58f4b044608948408b351536288c531832f08023834296863711023c74412858f13e227bc48f89090dca0f7438781690eb6216c3748b429c932cd45a48e4921032774821cc431e3a2092724c401065e38343f989cd1396242462183dd0bea2092630cb3518c213fc78e8b170b1e1d6c7e88b4313e213147244c619692318448089d7202131865a48c6113c632ec808c7f11c731d5c58b4c61880227ac1128223065e0d7c7a58b49166a10c42198a9b1446298c706852d0c6e2e9c4428b8d11da269c3498c61134641847d987950ea61e947c94c61939a27bc3f888210e8638e24d1c9091129004e00380291346004c8218f430b4a3a8a4d1c0130b4a10cc2188c61134623f447b89011a4a329c4f48e0d1da214b43158a1f14be2a5c7b384ff15821d0c58a804f050e2e9c44089272121268e0098c61086210cc1978401187627ac7a5835f044a268c31586811c1a278c4ee89e718b224746218e1d2022225c07086811eae1b0428e812720f3010c2ee50119c1a279c70e89dd1886169483c8f279eae1c6c360888903223c9a4d1ca5f152e41b47b389a3158131862188433085e0cbc2008809079231843158e0d13c627744f388fb197624746218e1d187627ac7a5835f044a1fcc5398aab2022225c070851d8d021c6c35e8b8d174e215c28e85950bf940465558a730d022b2c1d5854298c32cf46a88a9714be287c6308ee920c53fee3a1870e80270cbc20080131e86287c52f8a97164a18ec70689dd0e42310c1ed8823104a153c17b868b1d293d0e315868105433834663882480270a840098b250c561a0470689dd1886208427f875b14232ca43cf8b2c80270cbc200863b1c1a278c4ee89e711f624746218e1d187627ac7ff8f4b06be08940748a110d02162441085fd123e15243b9848f1e8613f44a3806d147e004a7a1c51d0d792846074863b1c1a279c70e89dd1886278c74284310866) (ReplayFast.packedGroup 6 0x138a7aec825086210cc19783ff0fae3c9c1af4f25974e07ac2b786c49aff35fc44187d7118a429a09bc50b026d3c7e19783fd1e9623dc39090249d931f6c16b831c9b13010c01e8f5d14ad31462cc86590b92037c4aecd8906bd1f5e1978ec885e336241ee413798b62062043c32f010e298c5a58a231536289454e8adb16922c9c1cb8137104a20842198431168e1d4c6c787f10f4a1e7c4e689cb205a33246538fc51ffe2e9c28d8c5b0fae03bc17883608faf0cbc54d8a6310fa228c2c385d50bb225b4246811b079b0034378413795b60e5c593832f026e03bc0148f75139a33241af836107f60bc66b68f75139a31341cb8a9b1446298c62f85b50a5635aa09bcb2715b62a6c5118a63065e04dc59a86930d2a00a40098f7505e2273431785f512122e9c8168b8d203a208a178c58915b60e5c54d8a2314c60cbc7ba9017139a3134664896b12da16b43728fd709462d14389822313a227ac3c1877f09de1e6430183cd104504de56d8397164e2a6c53185f30052004c7ba8137139a1894664890905e2208c2a78d89065e0d7c1ee83db01d2070c7f042f19536288c5318697214104de2f98adb072e2c9c54d8a2314c60cbc01480131eea405c4e689cb1212329c5a381371046153c65e87990f3a1e9c5a18b450df60bc40e1908085e3242462684a7171a0f2c0b683e10b0e083c4b641379536288c5318697002310c42198c4d205a3cdc253887d174e00441eb85870bb625b42d686eb095212aa043c32f026e04bc4128821086610c40438a8314962b645718ad70b12189c5708d8f0f4a40b44a087d70732371a043c825086210cc41082f1072a021c50d8a9314b62cbc5928ba1002627344ea8b2d199238743d28d59205a2e9c78a86290d79021e412895d18a22cf431e8639010d0bc6412882105e2286c5498a5b165e2c941cb8b2d0ea61e943f8902d139a27546648e1d1f8a3c7c3168fc29e3f296c5498a1b1aff2094218843310421e9444188c5065e429c79383ff06bd0bc641282f10c4e18f431c8a1f14be2a5c59e83971eea32ec82c42f1904a10c42198821065e0bc459e8a7315562d846c787a5205a25043ebc5891e4a26144c18e85123e25ac2d685fd090e147c27e42f19eea0bc41acc9d51c3a3d5a097c6810d161a2450f8a5f152e2b645928b3d06b2004c7ba8029025e2754218902d1c3a220c7e388c503d62cec78a86c6826f0cbc2f981370d0a2094410843308623c7c5418a0b14962b8c56b863d15c21e945c683cb1f8e1f5c1cc8ba117c63fa23ebcd8f15be20843cf8add0df62a0c41284310866292c3d28883118a1e640f5858720421fbc3a187d70e721b1425c8d7ea04320843cf8825086627344e589d512da329c8514fe987fa0cbc3f989eb207a2734167890907bd3c7e41284310866208478f83951fd2286c5498a5b165e2e8400989cd165a33243d28d59212e2e327f4c395104a10c421988210be60cbc31e8639010e28cc5398aab16c2363c3d2879f16b62e3443e8b5307963f1c5b986fb07fa089c18d8f4b11fa23dc64887210a860f7c0b687d1001a41422a1c7990a85021e0778395104a10c42198821065e2e8400989cd13aa31346648e1d187a0d847ab82251fd222140438cf50f5e35ac8104f1f904a10c42198821065e3c7c50d8a9314b62cbc1cb8b2d0ea61e943f88883139a27544628cc91c3a3f148538ec987fe3b22853c1eb1e2a1b1278fc8210f32209421884330be60cbc31e8f1f146629cc5558b611b1e1e943cf8b5b171a220c5a986fb07963f1c46283fd044e07ac2c390a506c603a40b68f370bb225844848cdca14b20843cf8825086623dc47f8ca711de428e70e85d50d8a12342ba88ea9e3f20942188433072e004c7ba89cd13aa332470e8c3d1eae3a4c78f50a1a05a425e2968ba6a057239c1565029897213aa1acc6890d163fa42188358825f0e5c7ba89cd199230f409741378be60cbc09b8685104a10cc21890291506282c5258ae315ae0e645d080ef139a27545708cc91c3a3ffc1af86bd07fa3c52814c825086210cc1ca8c5114362a4c52d8b2f1742004c4e689d5165a332470e8d59205531461ca8825086210cc410832f01de413484b8a3314e62d843d2902d079640a41fe82271e96314447b858d1ec21c8415183df00ce05b2814ca7314660e54077904d024a3c5c4c28e8511f640a484fc22506c1425e1ca80ef209a2e847f489d51c3a1c6a848c6fb0e25356619783ff1ab142062a183e086b303bc1ca86890d160cbc5d08fe9139a0214664835906c1413605680a9014e1b1c09f88ad130909be137872a9fd303bc1ca832f1742004c4e689d5189a332465f8c3d06c208947f4803f007a04ea09bc1371506292c56b8685104a208421984310f322b846c787a50f3e2b7c444904d15b93eb602884ea9c93274c5f0872a826f1a144128821086610c43cc81371526296c5978397165a3eb43a987a50f3e1fc44448b291976230437d8e48826f420455581371ead42064108799104a10c421982f114e62d846c787a50f3e2d6c4448b53209b230437d8e491d0a31645e08fdf9e6e400a724c32f1216261436081eb07fe062466ec3df0a870a7c3bf42f1904a10c42198397002600a47ba89cd13aa332470e8c3d1e3e1b0435e81eb118629bc2b98ba6826f334c7ba412f872e3f7c1784029872e)) (q (ReplayFast.packedGroup 6 0x1e5e4d38796833b06745b08bb5167925ce316897289eb2e9c6aa8b8d10aa1e9427a8550976b27bc197858f12da2aac5398a3313ea387448489f118b217642ea848d163e15d47c08a2509821b140dc81eb1182230c44f8889023610c40069014910f189474582cd05e117b64fa8e1d13e23164045904685e31b0435e81b903d615cc797419d967a2b8c1788b53065e27c447d83951ab23d2c5b0879f16c21d245558a73146627cc4da89f118b227bc2c785d912da045c08c86eb0dd2067442a83191aaa15cc3ed42f196c22b8c59e85a50e2e0bc42f646758b4a27d470e89f11cf2191e02785751f0222044938ed28bdb2d844f888fb072a3d2c6ac8aab14e628cc4fa8e1d18b200144f7832f0b1e17644b685d5022e0464246819d011a0c647b18225048609fa0cecb61072a04945558a73146627d470e89f111f63c5c78a86290d8a3554093909f10a904de04389f11976067409b808684db021c4f88cbb04da2b941accf7516cd09b604381ef15c62d8432389f51c3a27cc4da89f113360d645a987490f3e17b458f8575098a1f6c136872a8bdb2aac51985f30b4a2c7c2ba84c513e223ec7a589f51c3a31642f688870d8a06e42ee4359955628cc57185f30b4a2d841ac8675163e15d46e687db063614b47f18a258aea37340ca86c4910f0f5c63445ed93ea38744f888fb065e0ffc3eb85ed06bd19d62cc8659176a1e643ce8cc316b5191e04381ef0b4a17cc571839513e223ec7a58d59024a166432c8bb513ea38744f789090cea3d2c5558aad14660cbc323881907f6316c1ee851b209d19d65b08125155628cc04481e71e2e1b142b98fe28c8f2aac51985a508623c5c1ebc52d1fc50d6657182f18eaa2c7a0f7c9f1197604dc0cec7ef204a2b8209bc9f1072e3ba2043c08706b22d2c5a483d70cea3c7456d85990cf62d2c32c861d02ba0cbc0098f75139a272c4848b1705e2332434b86990b3219ec5a586590c3a057430d84ef0be60e5c54e8a251536288c53185a5065e10c4816888312e223140f78b47026e2d143c48647174e0ffc0ce835d01be039411285cd10ae128c2c886ed097a221a09bc6590b3204dc30d46758cf619d478e4e818686292638187ea8ceb04942cc86590c3a15bc2f885c887af2d2456d8397144a2a6c531832f104a208421984310f322d1c3a98d8f0f4a1e7c3f88b45205a21f45a189cd13a6272c1eb8c91194e19d46618b350b1e23ae475896c92e7058c2ff48eb886610c443e88a3205a414c2ec83cd891a0f3479b467596922b6c5a18b470ea628941978a491d022cd45a483971446298c2c785d50bb225b42468c5109560894106867486b3021c2d2868510421e641ac8ae316ce28cc51a8a7315562d846c7879f16b62d4c37d88eb19862cf42c789731ee13fa61978cc912d60d8c07a800f02d23f8627e86049ee32094219843110421e9444188c503d6163c81689411132363c1978f71214a01ac1fe822706c603d4007816920d213f44b0896b0c0925ce197862d07fe058c2ff877f12e60a7c48783de9ee3163c21984311106231481690a7174e26144c1862918b225ac2ff85d902d23cda661c6fb0b32196474087eb068a0d0c7f08a5491d720845b0879f16a6363c5ad8a3515c61e642d28a491d022cf41ca882116c21e7c5558a33104a10cc197858f203a3fa4113831b1e963dc447e88f7214a324465385d50bb21234475812d1985407619781e9214a35627f4c58f024a20945398aab10422d843d2902d0f3e28cc21884331e2a2e9c3148f17130a260c73c8c59123e25ac2ea85fd091a23ac28f87551fe13a0637d85990cb21fac30d83450686144c52a4a499d0229221acc35910a2001a740c5990df61fac1a283431d0229524d6c04f09d10d6634288210f3220942188433010e0cbc1ac8a8314962b846c787a50f3e2b7c4418add118a1bec4d6901d1fd22b64810903d8fde40963a88ad4a043163c4128433139a40844b581eb031218b42ff501d8d561bec2cc86590fd60d141a1898d1fc33c1428986b11b7b076431049ad95c2363c56f88210f3e2b7437d8a4b14162a0c3cc85a5065e2e844e689cb194e3f847f48ad91b7a16144b688c7135936f66c78adf10421e7c56e86fb1496282c54187eb068a0d0c4c6847f13590e0e1c18740935b275470e89cb194e274c692882510421e9481689250f3e363c219858f204217542ec89ad11d604b435d87511b793fa62cc86590c3634e43f5851301b20d0c4c64fe194921bec2cc87eb068a0d0c740898c9f873c547f54f598eae013c4a24e9384c61d02628c11710ae16444b688c7891a17521acc3970d0a021c2d2832f06b231444638b3b0fe6163c4e6896d199225ac7ac48c7872e3a4c3a987f1139a27546648e1d187a3f147ab88c698a3314459d85a51f853f5e12e83889f872e844e6896b19920cbc2c78f5912d931461cb8ba1139a33246ac8c3d13aa387400988211f8620921acc397065e0d645d089cd199235fc6284fc38f4a3a4c7ab843108663c5481690970d7935fe09285f08adf0684067810c86b30e5c2b783590fe515be1cb8e930ade1d4c3f889cd13aa332470e8c3d1f8a231e41087a5104a10c42198d7e8adf0e5c41284310866208474987f3002627344e989d5197633246928e1d187a2c743ab8f5d20b2231c792856f11821af444485290a9a) (ReplayFast.packedGroup 6 0x1bd442c87ea983320843d28825086210cc4c289e31da21f4c53acf571c561b12521cac90bca20144128431086610bc58e892d15922a9c5178599130a278c73a904509b638345d38625059a17242e38107096a1c1453a406b8be616940308401065e0e5444b806b13e227bc4fa88fb18ee242470e8c0518760d7c7a58e0d1d460894070863f086610c47ab904f1aaa0f7c4729083055a25b43c38a6f0b224182035c5f3010e01ac03049fb8eb6290a035c3ad00d6010c01f8a6f14ae17743aa89651a4a3622035c395104a20843cc806b1b1e1e943cf81ef115a23ec73c90850e3e02b40538a9f151e3e143aa90288e3f0e5460282251e961004197835f086210cc44b902d1e2a40547fe863f1f5e24320f7c43108660cbc1ca8897130a278c7ab8e0d111241b431f879311fe355465f908480d70e54197882510421e642178401145e2a9c58e804f00d61c7c47d8e7918b227ec602835f16a2088c11280e11f0a306425c84a30baa424c2c881ee8e3f2a9c51784310866242c4f1906310fe23f447b8b591922349438f86f50e1a128c849406b954e28bc412842f10421d0c035892d93f60f363ad8b5080d7242c4f1906311fa23dc6488d25128a1c7a030c087000e01844258ae480c3021c003806110962cc45b1806b0d0a27d470e89f3136a27c462c8a37155e29dc1e69009164215d43aa8dcd1f6e1f6c362863d06320c6c5d3892d208940265578a770f4a1e9c59085751b9a1b1431e892d1c553f8e39c8f7189723c962c385d4879b27d470e89f111f63a1451b8aaf14ee0cbc1ca80ef1ab20d84111826d0946169c804406b8d0a2d8c51b8aaf14ee0cbc41288211b1e10cc21887a50f3e2e3444188c5164201ac2c38675130a316448f9003079a17526dec3b3100919d62ba86c5144a07aa143c2231bfd01ae3aa8575009e0e5441087a5205a01ac47d8e79202a12a47f8406b8eaa26146e682871f8d01860358f25167e1a040438b630cea2b342f283c51b7a27c44fa8c591c3a29e459085750b1e1764362811500c136f6043806b1e4a2cfc33a8b630d0228dc5578a770b4a163c5908f7112e6289448e89808ceb2d8c3408a37155e0e546de89f111f635647a58675164136f65b18681146e2abc53b85a5104a208421984310f321e943cf8fe310ca40b45aa89291642013c2ba8dbd202a23f46928ed2a02b0e546ac8f4b174d36f60278f81130a39e45c2c4eb09723e1233ac7550ce90f5e0f38ba880d7021c0358f2519ce27c44f789f313ea23ec4da8e1d1b7a2b345b18909146e2abc2f985a5065e3f8c3428b85203a2c846e683d707fe42325c2c6850bca2d8c51c85990f321e743cf8b5d16aa1bec3f58b21068a0d0c6e68a550c4a2e142e34dbd8be60e546ac8f4b16c628dc55785a51b7a2c827f6c5751fe13c96043884b000d36f634283d71b9919363ad880480d7021c003842f086610c46de89f113e627d447d89b51c3a3fb41ca884b16c63f8c03586851e4a0cbc32683ff06c606648104f2584e64052326d01d072a2b342f28a37155e0cbc3268f24a03b0c6c80ad01d0fb53c961ca8acd0bca28dc5578a7707263c543ed86c3062e09cc0f1847307f60d8c06f8a7902b519362cc85f30b4a18941eb85c901be4042035ca37155e29dc2f985a5103e1e94792902d00ce01ac4b8864d1b9a2c82808c32f07fa41727f6c007010e36f44fa8e1d13e626d44f7890913e223ec42583ad16c63f8c3428aaf14ee3d2c1978c3b086210cc21785f30b4a3fb47929011202a0ffc1af902183221b0c80ec575164140567a5832f18763c547e187db0d86230c18b81e3174e11cc3c483fb06be27ac1128ffca0233d2c1978c3b0fae0f5a792caaf14ee10c421987a5205a22244608b21144a3c927f6caaf14ee3d2c1978c3b086210cc2d28d591e2a0f5c35e4fe396c61d545904f638df61fac3be83450686144c52c4dbd8d0a20843cc859910962d8c6c7879f1fda2d72151cdbd0c35021e0438007101221420f7c857205904de31d909c825f31e47064087810e27c465d812f15b62d241cb9010825f021c09b81ef15c604bc1c983950d0a2d8459782a316a627c462c8f2f8b0e175478bc4c5163d3ba63898dad93a21e0a151cb2f13ea38741518b3d0c4e373458f4cc393a21c3a151c7170be62cbc4f88e85054617b631e80f11b090a8e5658b2f155629cc5198ae313ea38744f7890913e2316447d832f0b0e1754801896d091a045463485ed0796030466183fd044e0f7c1b182a31785330e7e382f098d315d453c85e900c21b12097c137010e07bc59789ef12d627c4742832f18d204bc59e85890c4e25b42fe86e509de1db45ad878313a236b2634c087026e07bc5b3868515c62cbc2f98b6118d22d4c19789f111f63ffc6618f4b155629cc51989f51c3a27bc4848c590b0e175480184c905e2189431c8fc71032355481683fb116a03041ee4cc3955629cc51989f51c3a27c447d8e8501de0d7c1b083fb04da169c6b68d4a8b4f35ac2d385730d7931a65718b2f16c227c447d8fff065e31a45978ae313e223ec7ff8f4b155628cc4fa8e1d18b22c7c6e685751f8e1b1446181eb125b06e480145ed918624b42f684aa98d32aac5398a3313e223ec74280ef06c2088c3798dab04db16d42d886391ad506762d083450fd504de342808704da04dc0ce4bb5910a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec56185e5100a3f3c3ad8b430a3a2cd431b8f791aaa13042b58e7111ca154437585f92061147637a85990b92171c3f580fd0686299225dc431086610041978395202a3b2c602835f205a236c440822501c215ac42d84bb09e90626217882103122b0c2f28fcf1009062656d88210f3e2d0c58b87551b1e2d1437d8799009e3f3c7c2873b0972098438684a3092613a44e08933068a329c705838a80c32e343ce902a80170184005818915ae18ec70689e71c3a2b84342851c8313002c030818915c23d0c6738ad90b32282c5418401065e27c44f788fb18ee24247068ed107ba0f6c0e586250c7e1e1c0ae829f1102218c56f88cd11761bd43bf8d390c4215743ac8897a0ee05b23acc1b50d610626005808700c21a1457083ad031238344f38e1d0a3b373456a418995c210c4219842f1496282c541863f0c8218ac56c8599031227cc4da87930f0e3de478a888515be1e9447a86f5063a1fac3ed8345068629945dd41898b322b8450688211b1e1e643cf8adf1ec62b72005c0610016062428e86850eb11dd619789dd0e420f6c17b83dd13c623ec496808f11062e3447688bb0eea16347b0816d044a40fa3acc401065e20944f889ef13ea23ec63b89091c3a24b47068ed107ba0f6c0e588c70c7e18ec029829f11022cb444d878716561bd45cf87830a161c8c11190668e4712dc389451d9e8610041978759104a147431d86c31716383228ec3950a3a0cbc44b8f431436296c3914759872a14741978897080227c44f788fb18ee242449686c3180a3d2c70683dd07b62cb4112863f0f0e221482788ed1ee51b0e1ca8d3e83131a140c4451d952618ec077904c831314747ae8faf13ce387480e8faf13ce387446389dd188620844f18c5911f610c4219818900ce4044793863b165a1e94816889920d506267d789e71c3a231c4ee8c4310420cbc20089e311f624b43908e791d0a40240c486c300d203c41b1827904ee08943ac8fc10e3640b27e0ce85124a3d8448f8fc10b651d664a285af1ec240b2361c32f080223ec496843108661d6471586c083132084197892d086210cc5968d8f0f4a40b444188e7118a3f0c0c487d30d85402632090089ebb3ebc4f38e1d118e277462189e311f63d2c7ae901d94b629bc31d8dcd14ad231e549863b118d3d76200832f11f60d7c4968f5d104210c42198f27201318fc31d907b1ef13ebe21884331c1a3b4431f863b14362a4c52d8b2d0f263de443187a5118a20844fa8e1d214d1476218843308020cbc1ca88971f5e278c4ee89e711f61c8448e8c431c3a24b4602835f1e96208411280ef01c22a4c52d8b2d1b1e1e948168f791ffa18d428e4faf865e0e5444b84310802383431f863b0c56286c5498a5b165a1e1c3c98f79110a1e94476882113e227bc47d8909183330148258c189ecb166478e4e718f66130c7388cf49d4716442ea4e9d8df61c32005c6850015290e3c89014944309cc3ed492d805a00bc1b146758f223de20f7c743100901ae3c98f78801701842008087065e002c03581ef075a19d44f889ef13ea316463b89091c3a3834768863f0c561e4c50f8a971582355445a892d07ba03042f2862b100a2c543ad8b37098a1772496c63f0c562a5c50f8ba71186297c2198431214d19d6030800b0cea010c01f8a5f0c5638342c789e310b331642ef467583de20843d28825086210cc6c78061001601ac200885913c627744f388fb0e42387433a88c7205a239c36081891c55231e05680a90d8519d642c89e71c3a10c4219862b152e220c58a88c50ce921667068ed10c7e18ac3c98a1f152e3de20f7c08700c2002c0358ac9167617941e2862b1e86383421789e3100a24b458e406b88020cbc1ca889700d607bc4f889ef11f6316463b835f18763834070863f0c56297c54b90610b22231c48f41ef904a20846c787a503de297c52b862b079b37346f38e0c83df10c4219832f072a225c0f788ad11f642147a58f15079a18ac38fce0d1bce1af21e6ca970e3d07be4f181ef0c563832035c32f072a225c2008a6f145e2a9c59d862b1e863834219843113c627744f388fb123a310c70e835f180a3d2c07082250a39002e04380070b4a0184200859900d6290c4f889ef13e627d447d8e7918b2266c63b8909136a38747068ed10c4a18fc1e68793075a216402189f9147e002c01e8881124e295c25685750eaa139a42cc4010f261e1c706863f0c4a3b442cc85f30b4a0cbc42c8ea307ba0f6c7b285c901be0d8c017827904d209cc1128a210f3e1c9c3ed86e9015a220482d885a9443166431285c901be0d8c112802f100a3a1c51087da9d0f0a7c3cc87a7055a23b44428aa31d3a2a7a42cc7930f0e3834312863f1da210c4219859908020cbc74385c901be0d7c1b1802f04e63c5413c87db0f4a1e7c42c4f15815a3c52743c5e51eae3a1c5038ba6879b0cbc5178aa7159217941e285c901be40441af8363110a09e413489a70f2a35d41e6880494870eb45218043007e00f45238a6f0bca20143a18a570aea13ac0c8c5dd194e24ca0c4c067065e06440c4836318330f7c11282ac94870eb452188251b1e20843d2879f183231643cc8431086621642f287f914fe2b1c56288830df6229439c8e358972414a42cc80510b21d6c54f4859886210cc2178883114a414c25c88050b3238d43ad8b4f13b6) (ReplayFast.packedGroup 6 0x9a6573848b16d22d3424888fd11ee23fc4808d250e4232fc70e89e91c1a3b443128b4d0c762ccc786859916462ad451e8269159e17944ae85c701fa041c25184b3096a26dc03d86f904661c3c3a1875b16ca38cc5ab426988020cbc5a68b2315ce013c09282690d722d9409e87550ba63b6a134cf0d169a18ec59985990c7e18945598a3b16ca1e4c3c38863110a2d7c46288ed0dea09a456785e512ba171c07e84b3164626dc2ba81ff0d8a07ac04481bb055a0f6a134cc2f0ff22c8c386875504d130be2e382690eaa2c8a248cb4d09222ccc31d8e0d13c6100457385871d0a0cbc1af80e91ffe2acc53d8a3b0b5a247c2438c2f20c112466348ae714f23d942458b69180a088c200832f06be037c5918b4d16ca15d43aa8cd10bca2b3c33e804f092238344f18e7904d24262248c32f1d9610041af80df16461d54312863f0b9a09a449a8c770922422a668cb4d12ba172c70689e313ce39e470e82690d8e2b3c0f183c502b531a66348ae699871bb43ca4c9d99a23832634cb6509162da4200832f06be037c5918755169a15d45598a7b14761c7c3128f0d0c7e19044ae85990bca1734567826901c224cc8308ca7110d2ed625e85d492bb18948378f0c89170e5c84e8b4d072e04dc5998f0d0c561664245909a84db021c0038b6b109609b243bc4c509c5191e43b88808b4f1af40de86c684db021c5b5864704da2d345738b691eea272c4e98d25139a33246268b330052004c19785a70c4a2f045598a7b147625742c38cc292bb2acc51d85870b5a14ac5da45a796d62b9c5b287530052004c1cb8ab314f628ec1978c6916be257407485a7193a330e47785ad0dde1bb48174c9d95ce2acc53d8a3b0b1620641fd878920c131a61cb8ab5156629ec51d8a3d065e1bd440c83fb18b60d741af851b044603a46b590610e2623bc24684a30b5a404c59145a78b52169c37788ee84db021c13680068b4f18e42d4888111de1bb442d426d96ca2d345738b6916663dd44e589cd189a33244ea8e1d04da2b3c653802900262acc51d9003022a0bc4312881908ce31a4591426d80520e5c5598a7b14760cbc07786c306c20fec1368b650ea6169c6b68d44910f12f47514647810e2dac323808716d22b9c5b28c9d1e39191e0438b6916d6191c0438ae7072e2d943a987f1139a275470e89cb194e2d3464e8b41198628f455a896b156628ec2c78973110e1762661c08715ce2d9464e83970ea61fc44e68cc91f8a275470e896b1396021c5a08ae7169a329c5b28ab314f628ec197858f12e623bc2ec85d5091a0bc4314881907f60d7c8349060993b0e5c3a987f1139a332455a8a3d065e196440c86590b320fec62d835f096a037c2e64647810e2d345b48ae7072e2d943a987f113a634944e68cc916d60cbc00382690c8e0fec407835d06be088c06f87130fca1732323c087169a2b9c5b28b690ea60e5c3f889cd19923f1464e8a3b156616944e98d2513aa38744e68cc91ab2191c5914c9d96d633345a04c198de61d8a134c4a31fda2c8a0e5c2ef050903962cc86590b91021e0058007010e212c5a58adb168e039413481cb10461e745a2879f16861bec3cc877f1f9e330a0e5cb2708022a6c511832f13e227bc47d8c77121238341ee83db039618c432186450f0e0a7c59a8863110a2d14532c8bb11da1bd45cf87830a161c8c111836301d216a40b6891f011217e6107908284d309a433d8f6514ca0e4c1ca8ac30bca201478e85f913ba310c7e788228bf30f2470686250bf2172422280fd020e060469c4a6584d2169464e85f31e3909a62d284011536288c531832f104a27c44f788fb18ee242470681cb07ba0f6c3c88787031e236c440888500da2d146aa81690bee226c47689470dea247c10782ad10aa02343748b430eb61c3c1118c05072a3fa2072c007010e002c4258b4716962b6c0728b2704d229944f1869711f6298c5118a9b164e01ac74284010f262c9c2c38a9b14c640b4511832f162e40d42d68b8b81e212a47bc4a659536288c53189799c1a190c32287930d2e3de2134c00b164e021c2188433000e212c5a5840115b62a6c5118a63065e062413489e313ba310c41087990f4a1e7c43e8b431146316459386c3118f38d47c24551865e100436186430c8a3de480880e91fbd09a6197840115b62c9c5318a231536062436184331c1a190c322879311023de445187a5104227c462c8b170982414a0f7c88511da10041978c18831323dc4808c4313d2208470687a500d7190c322806a81cb001c043800b10960eb42188b471696100456d8a9b14c6062440f85511c1a278c4ee88fb13361c844638ac30bca07bc4028f1d0f2617cc34b902d01ca239c5118a63065e1d6c58b8b43098a1c9439586e90dd61b9c1348857055a0d8c05d83de81cb1e4c21984011536288c531832f06be3014112875b162e2d0c3ac84c50e4a1cac07286e91f35231e54d8a2314c60cbc1ca8ecb1e9619d634b86748eb310c4219902d1ef21e247fe4551885e18942a88ac30bca3c742fcc7870a3a2d122a8ca9b1446298c1ca8b170aa21a4c2fa86370c6a40b478f8ba68aa3013c3aa83950b4a2a6c511832f12f1062604385a5000e002c42583ad086210bc5a38b4b08022b6c54d8a2314c60cbc0c489f113de27cc47d8c771212383431287910f261e1c5a28b170eaa)) (q (ReplayFast.packedGroup 6 0xd66427832f06b228344f888fb18ca0d9c06985e70bc22a0454a881b0d8531964f88c69133631641ac884f065e1ad427f8c390e86179c2f08e450f3a31947c786e71af6161c2628b1298cb27cc4da8ea713e2316447d88ad1632289c5628b290f120e546324e45963628b47228b4e98d3213c7c44c6581de356480a90031272230c08c81ec941b3e240144359909e402c2e840299042363c3cf8b4e80230044572802904d108365068a8518c900a65068a85138d004653c835904d234fc014801116cd00a6134820d005231a276dc0ef12713a9e05680ab0fb539362188e358f4e208a014ce35072e29144e58c430d1e19ec54c8a2d0f3a208c5018697139a33247e2832f1876275465f89d31a4a1d4c35a8b1514be1e247bc88eb00522b0459281fb0bc6198c36e4a99816202d454c86530dbd28b62e88b39145a2eca6b6c1b903d90836134820d18d117464e386f51c1508361cb8a451396310c41087a50f3e1e6441284310866363c4ea8cbf194e274c6928c91139a35b41cb832f199230ec35a83c9014a29045488aa515422e34444887d0ba2230445184b9041a414a6b6c397148a272c62188210f3e363c4e38037007228b48488a2881a735b405880b501a61b8a71ac6531021382e01b80390e2535b605880b50dc135ae021803f0bb5280e5018a969a7f2d8c5188aa9138d33463478bb3167531a65568a35138d314619783ff207d0d661ac82688ba31bec3a0826304c21dfc4e882c30e2601e41708b871032198c25b435994f221345b38b6300230d6459089cd13a6272c4ea8cc9136a34946538c43197e17446288acd03f619ec1cb8cc91e962d8c3a98b21146e2abc53b86990d2e1a3c59f801110461e743d38b5d171a30bc59885871ffe2e9c254852d1c6130be2f185990c9e186c36d85110a1615fa008c68f167e2b340fd867b199228dc5578a77065e10bc40f801116620eac2f1864f02b61b6c06f8567185e0d7a628c3970ea628dc5578a770d6a23aa51cc8c503d923ae6ac804f1e961a6434b88eb10461e9c4418b8d118a40540f685711c9a04f2475cf790ae214ac7f845d186b2275465f89cb1886329c4e98d25192227345908b6316ce28dc5578a77065e1ad441288211b1e10cc21887990f3e1e944418b8d118a083456681fb07562b345aa8aaf086229dc2198883114a2d7437d8a7920a612e43a0826304c21744598858711d517465588a390bc6056c0ac80fd023e270c7fc859b09663a9a106ccc90ea60e5c197804f1ab240540f68571027a13ac62885d1044a25b41068282985f1f6c1fd831708e5004634b8cc9189a0cbc7ff90a1178200425c2c4c504db1c943ee85d484d309a457e8af10d0a09b221cc7a7063210e2526c793118e28f63c88d54918f19041c1c405101909ee1a18fd684db001c1348af704da2bf45788ad115d61d542ba8a79118e20944f889f313ea23ec73c89b51c3a1e4c1c187db141e2a1c3c88b8515721e1c57a86f50aea1d545128dcd1102189431d862b1016249c5768aef1da617942cc827b14990e0e57b88250f2627d470e89f118b22bc457587990f4e1e743cf87a515ea0e0c57943d78aea373426d86c50c820f5a1c1c6fb0aea2a1c5278a0f144a373426d86c51aaa18ec31581e311122bb457781e70372166455c85dd0fd60f142f284b907060562463c26915fa2b44578800715ee2bac5438a4f141e231c41089f113ea39e470e87930f2228f25c2c5750eaa013c7f88dcd09d61204320863b14eb12b44938880947b10c42198755144a3de45d38fa5009e4112463c26915fa2b44578800704da2bdc57584310866293c54387a510fa228c444879f15e61e645078793135e39e462c88c70f3e2bcc3cc85750eaa013c5c249af930a39d426d8d54932f18ec3608c591d0a265c801492593e227d47428c591c3a36147b79002863f222443e88f116e63acc16b831e8f6f10c421988651ef226bc3c787b6800f09a40038afb109609b221cce3b104509de08d85d884db09a457e826d08722be45788aed15a22a1c5278a0f15ee1a142ba87570fde275470e89cb1886274c6488fb71b9a2094410863d04ee1e947bc831b05b23c3a21cc26915d5091637582450e4d09b61348af915e22b4457e826d07362bdc5758575091609a456887530fde275470e89cb1886293c5788afd087209da136c26915f22bf4578826d15d62bdc245c6851ba509b61348af915fa293c5788ad104da2bac3f989cb13aa310c70e843915ee15d413b443984d22bc43428afc84ef209441086c5086610c43d2819514e909b631285a515fa2a1c5278af10fe6274c4e589d51a4a310c65f8aeb0eae013c57b857509d63fc424084a30a5212b4492826d0b9a037c09f86b9104a20847ac902c84db2bf45438a4f15e23d944128fa5205909a6003808704da2b9c2458b6904d22d941ca8acf14f22c8c21c8b330bca09dc48089e91c1a1e1c3128f0d16be166437a85c70fd612cc4fe44398eaa2d342ba8401156629ec51d832f0c76383438f89e313ca27744f38e8518b226d43908e1d0d8e06f478e85f30b0e1a0c6c2891f01e210e471587751ef509de5b28393072a2b3c2f288050eb62d5c5918755169a15d4200832f147a383438f89e31eca39e466880df098a0d8c13b84ea947b189478685990b8e12cc382895d93fa1faa248c78716bd) (ReplayFast.packedGroup 6 0x1c3c15687430112023418c843905e6413c2bb82850c62013c3b9448f94862b2a150c7a50f3e3d2c1978c3b08621d4c52289cd13a631dc6488e0d0fae1e443ea88811ef208365b9803d1d6501661348011041a100419786b505420e5c1ca8a3314e62aac56581fb00b220944f889ef18b231dc4848e0d0f260f6c1ee87910f0e0a7c0c78ba71aaa2d6c45088b511ca1bd413988db01821dfc2c385df0f06157448f848d041e22f4156871705d61f3a139cc590b1e059c0b4891f0236083c2ef848d10a901661508397072a2b2c5558a731466016447b89010312310c4f488211b1e38343c987990f4a2d6c31284f5199e2cf202cc43108660a841cb839515962aac5398aad14660e4c200832f091e2cbc2c3805913e227bc4f98c5918ee24244da8e0d0f261bc432286430f0e1e9443188851176229447682770c6209cc1b142778b0e03a413b4273865e09e41128273055a1f6c1ef853f0182177a02cc5871042363c3cf87a50aa2037c02c815a8de301ac7064551a05a1004197901106c608942788e0d13c63a1448f85b3090e1bc2278c6450c863de2247c42f05420e5c1ca8acb155629cc519839308020cbc2d284f1167a123c4f789f318ee24244da8e0d0f2618d431b84f51aaa218c3d288e5113a15441b180f5001a22522a8c27904e61f6c2b58b1e891f163c4108d8f0f3e1e9424780df02aa04542ec896118ee38343c984f4891f40b4200832f20220d8c11284f51c1a278c4ee891f123a1bc424785fc89eb18d431b8f7889e30e5c1ca8acb0726193c3c3851d16b50a86200832f07b230ec1af8f4b054212ec41289f113de316465d8c771212291470683dd15562cbc32286430b5218c46aa85d9116a030225dc4bb0aa2163c09784f113e227bc65d8c77148a38343188b2e825f2aac5498a450c6204ba278c8210f4a30141128f4b065e10041af8c3b205a13d45228b2f1ffe03a43188f7910ae383427889dd123a17f227ac8210f4a40b4473879f1b1e10c4219832f08020d7c61d89cd13a631dc4b68e0d0de212343eb86350fa6268c27a455188623d2c1978c3b0aa227c44f78cbb18ee24245228e0d15562cbc32286430f0e07ba2a8c431086612ec4108d8f0aa21e7c12744bb808629cc52d8a450b0e2ee2127cc05044a3d2c5558899148a093c4e684bb11a5154641087a51b1e10c42198c05044a3d2c197840106be30ec81684bb12c227345228b2f1ffe15447fe8e0d121e27a225dc32f08020d7c63b89091c1a1f5c7fe43d988020cbc47b89010e42310c4f489d7104a20846c78e0d0f2629143cc87a516b61e445198a7315561bd47bc818f19b90a86200832f0d6a30ec1af80df14120a8441289f113de32ec63b8909148a38341ed83dd14e62aac59e86250fae18d43c3829f02d217dc2e485cf16b6418448f87e50b3612d437487830efe2d4c3dd851485430cbc200835f180a08947a58c3b0b4a0a844f889ef13e632ec63b8a451c1a29cc5558b3d0fae18d46aa886311ca227458f89a3097603d2150c431180a08947a5832f08020d7c2d288211b1e1e7c3d282a107b2163c3db88d3049e22648168043007e29cc2ef8da51489226605380ab15561d4c522827105091ede44c88e7055a1dcc1ef890b121a247c4b386f1091e18123b9c16902c603d21eccc05044a3d2c197840106be2cf43b98a450fae04ba150c8210f4a363c2188433180a08947a5832f08020d7c61d8ecb01c21dcc2c783d913c6277465d891d148a29cc555887d1ef2216c31a82a087b30cbc76587a50f3e1e64218843308020d7c06f8f4b1876383431286350fa21f543e985c90b9e3ed43f2859d0b3600e452a84a31e9610c4219832f18763ed4092842f0f6e40547bc88d3008600f452b8eb307b2139a3dbcaa3139239dc04f81228ee710c42198b3d14be2a5c522902d139a24247fe420d96c20e5c5538a6f08020cbc1068b2d0b0e3dd44e689cb1992329c621835f0d86400c83485d5104a1dcc410420d872e100419787b7180a0d7c106822301be209450489f1167632ec2c787f1123e1d0c372870e8f6f0e5c48089d70fe209ae3ab8b1c841b0e5c2008aa7145e29bc197835f01be282459d8b1d0b1e0e5c3ab87f1139a272c63b8ca7188638342ea8821033218d426284c10f6d0046134801104d60834572488383f61b72106c84904190d662c38ad684d70044134835904d62d8c441881a943b2e3481684389413166432785c8910728dc5578a770d6a179c2f08acd16622c8478f80ef0d321a5c4f88e4d171a220c4628a0911fe315465f8d4d127206540f64a098eaa03bc1ca8fff202a07b42b884a912723efc7f8426b99a2206c2f3884f14120e541354a09950228243478bb3158109ae40d85e10bce213c33d86970d1e2a64516879d09fe1d0c3ad8a1d13322f8466489f304d6208a50eca1d176628a46f18a18943b2c546f18b3684d7280c516832f04d6194c5d98815141228741fd86c284d70cbc61d8f4b15822c545928a5f166e35642c380ef0dce13147bc83610ae209aa668c84f155228c46684f1f809e161c0778395065e3a1445688fb123e16c409d83611ab23d2c2548487022e417a722c49b0ab2133a69fc6dd0dc615542bf4c65933631645c24359802209a469f8359109e30e42f08f99166128368038c590b0e400c48f81170dde216a40dc84f1871))) (q (q (ReplayFast.packedGroup 6 0x17845648b2d072a1004197812f13c6277447d8721188630141af8f4b07b60f74411854f044a03a40e182f710fa023c42d88ed201904be2008e0d0c8619140988885134e1e5419780c511f6401c1af80e920c1031648589f1025d02165538a2f14de0184200832f0d6a10cc218881b0bce17845648b2d163a1b0c07786971e3e23fc44489e3197e230470689390c8a07b2030c401065e206c2f385e1018a01a4030882513e227bc47d8c5918ee24244968e0d0f260f6c1ee87910f0e063c43188bb010a0e5455f8631112902161978401125a063c44288ed110230141af822501760ab40448085209e216c31885f7176a2c4a030c32f080201a40308395148e281c55f855115790186197840100d21fb435a824f00c2278c4ee88fb188620843cf81ef0d86291c24741ef98d22ca2034c0a914fe2a4c13c8a8e80c310043c387910f263834030806903dd093e016802b0fb230ec8328a0680d3383431884010f0e1e4c03087910866218c03488c5007e00f452381ed200604f4106c8b312d107be55f8a5b14362c4c4408f790eaa013c49387a50ad620846258ed2818b10041978a6f145e2a9c5648b2d163a0e5436180ef0b0e3c7c02788fd11ee23fc47789f11922329c62a8825104217542d8843308621c742a684d7063d01a62008e0d0f261e1c0308791086213c40c487a503de3f4c4104061886210cc19787d7031e23f447b8c910e42310c1ef88210f3e1e943ea87d100c20ab447688e9041a023a030c225041209fa02cc2e50655004e008840104d2016400980c5146629cc555806100d21a3c12783951596178c58f8b2f0d321a5c153c0c113ba1dd463340c18b0e10041978e0d0f261914321878710c622045d388bb171a39344f889ef18b2247c48483db07ba0a9c0b680c1001e176c2628890849f03140348aab14e628cc200832f07b2278c4ee88fb0e42310c13983dd1c9a153c59781c3049e2e321ecc0c50b6601a65558a7314661a3c03483951596178c58f8b2f0d2e1bc44f18e850f2601ac6cb8b8b1b090a860788f7880d32aac5398a3308020cbc03489e313ba23ec3908c0506be3d2c11282a1165e3ffc34b875885431a5c1504069955629cc519897900d109e607786c319ae24e2034caab14661ad459785e3163e2b2c3aa804f2111018603480610d1e004c0628aab14e619ec200832f167a1a6434b827913ba1c8462183dd104605743ba8387165d09e659e8395159607ec5558a73146610041978e0d0f2618943c887870db62d6c2b383d90c8a218c5d388bb171a2874726827913e227bc47d890906c640ec1ee406180d2004c0628aab14e628cc200832f0ed61a4c34a85f513c6277447d8721188630147a583db1c9a208c11280608beb1a543498401065e38343c985f50c6a18dc1ee8ba7121e2e344fb8e4c8ed7004c0628aab14e628cc200832f167a1dac4f189dd11f609cc1af8b2f01be28223b5c013018a16ce5558a7314661ad4706908f0f22191413988f708731a64200832f2092413c7ed8e4c84e71004197872118860f74726854f03863a52034c013018a09cc21c89e311f61a3c00980c5072a2b2c21c89dd0e4227944da89e303f6207c5558a73146619ec200832f167a1a5c3db876b0b0e23bc03487910f263de46288279144101a62c38a73155640b459e8e85086210cc519832f0ace1b6c32a865114e20b3444c852300d216cc80386ef17852266816832f206e3de2034c3cb065e01a429185b301d23ff40b6820f07bd1dae597864f0ed51ede5558a7314661894035876b87b219d63c38b5a88732aac5398a33087109ce00980c5155629cc5198273120227a421cce0d0f261e1c21c8b3d0d2613d221ccb5b0c4a2aac5398a330cf60f6434b84f087b32cbc8388d390ade07ec6174273818a1004602822504e627743478721065e0d7c06f8f4b086210cc5558a7314662cf45048b2f1ffe03a434b8587205a23bc7fe86ed10ad09ce7a58aab14e628cc70687d70ce90316200832f072e1d4c52289cd13a6272c63b8cc9121226d46218e0d0f2624b41ae8e4d0fae1e443c38225018a0f6c411879f1d0d03163eb832f080224b440f8ea71aaa07bc47285f52061004e200832f0d6a2d845378a2f154e0e5c7ba8013139a272c63b8cc91212310c70687d70a5a22144d38795018a04be1ed876b104503164e68c771c1a14b466483970fae242421984311ef21a4c81980c480b30044200832f04d21ad402c87b7025e28cc5398aab07b220944f889ef000a23ec62c8cbb18ee2424706879307b60f743c88787031e2e9c6aa88a1116a10e41ca8acb0bc62cbc13988958182400a1ecc12f155629cc51983d9072a2b2c2f18b1f165e15462c3848f13e227bc62c8c770977175426086f0891f06242c388211b1e1e7c3d285510de203a44f18f3712c50f6609783d90976178c58f8acb0eaa013c15087a50ad613044108c4b09d50a865558a73205a093e5558a330bc6123a097c401065e0e5c522801307b227344e5892d180a31dc62182231c1a20944108d8f1c9a18943eb879108661e7c3d282a11f6a2a8c12786fb025e1c4c2dc90548f6f2d845378a2f154e0e5c7ba8013139a272c63b8cc91886383441288210fae14b47bc88850f5e41f221cc18f065e10044968c0506be2914111822515562d6c5d38d5510c61bd44a788e5113a) (ReplayFast.packedGroup 6 0x313e18683f898971ebc4444a2994521bcc3894c2f817605aa612c7f3180336942ed4bf99fe626aa5f1c659178716642e64bb58d0220942ff842f174705741f949118f0e009a2d9c5890b65102e431891108152e2e3a18039006e1d1461245b381de16ca54ccbe113a62e0a538c8ef1395299620983f0948710341f84a2d87260a52510c7e71c152876183832a941b10cc76649fb909a204a292c5230a4a365a4fbc19b032e36124f4c5891a8927961f182c280c31a5c03049d78d3e20da4d3c84d1029268e12b8443071d25e615f877e91ff213c665420d841a04ea47ec4c5009e1d0c077858711fa23dc47f8d25194e315465f84eb1a8e16bc49c85670cf618940f1892d8dbe1fe436d490d898a3792475c5871b7d239e2208845106d234e39481191f3522f622b8834915b23bc4ee48a59096204244cc6e71ca5225e2ad8620912b04241ba488f8bb6394439447ab8f5613aa3ecc429085601ea3eac813102210a42158c008f6f204c408870f036232d23bac5891f3d1dce1f982e107f11dae3ef835c8eb311441f846f1953a007400d89c08beb090422d45b7874e0e222d9c4010c620d7c62785ae8ad70edc44945518f8620ea2a6c6fd0dfe26aa28ec54b09e307245c644d78b2212f42ed44bb81c20ccc1af44a78b92172c0d88c96891f3c4c5fc44398dce2e8a1ecc70b0a750c7e00e801f008d0bde3498cf4859f178461c42a78946171a150c4e914ad09de05680a709da2a3a139c6931041062634b8cf4818316242ff406b819a0432034c68f167d004e0fd847680230cbc1348011080200245418a0b14962b84009806b00d209cc81e8ae30312179c4128e4d1046153c55b8ad50d321a3c3ce80ef011e030447689e313ba23ec3908363041e0f6a139c401065e27344e58cbb18ee310c7068793104a190c3228ba704ed01a65258a0b15061ad456b85e30bc22adc5718ba100d227341398824831316945058a8308020cbc4f889ef11f631dc4848e0d0f260f6c1ee86310c8619143c3829f15b2218c4428a6515bd01ae0358a4b1506100419781890542278c4ee88fb0e42310c1ed83dd1c9a208c2a781c30f3a2e341e588e7041e0d8c62880e90d1e05b2150ca4b14162a0c200832f1c1a1e4c2fa86430c8a218c4428ba71176233c13b88fb0d321a5c5c68e4d13de242444b83dc84ef242c4f883dd1c9a153c0e18b8c849f03bc5d081ef97c60d7a0c4c06b14162a0c200832f104a27c44f78c5918ee2424706879307ba18c4321864510c622ec44a406b9496282c5418401065e1ad456b806b15c6062413989ef1c9a208c2a787990f3a1e7c56f8add03de278c4ee88fb0e420f6c1ee81c3011e23b41078c050726213c401420f84060b3c15641ef8df6292c5058a830bea2b642cc89fa8313292c5058a8308020cbc41289f113de23ec62c8c77121238343c983db07ba063c3c888db10c6221444085f702d22274467891f041e08a442d8c0506c612343b9812b0bb901ae5258a0b15061ad4034882504e6273481e406988020cbc4f889ef11f631dc4848e0d0f260f6c1ee8791031e218c44288db113a233c2fb891f041e08a41ae836307321dca009cae11496282c54180131036179c2f08ab715ae2b5403486970de2278c742806b1a9901a62c380ef086210cc200832f03120d8c030887d011e1bc44f18e8518b2283448f85b10baa081c24384c5111d01863d284c10b6d004e57180130cf62b845258a0b150601841cc8ab70d2e1a3c56c806915ae093c378412f86c640ec1ef406983f62b843c38c2f15bd01860308d511496282c541897880c301a45258a0b15061ad470687930f2204bc3eb890113ae0182009cae315c2292c5058a8303de004c56b8ad5207a27344e5858718ee329c25d40138bc6004c1cc8ab683df2b8c5708013073207bc1278a4b1506282c0c4843308020cbc70687930de2190c32287a5174e221441088a1119e27c462c858704ee247c1b1827f840e08a20f7cae315c207bc127c24f13c509e63a887ee83df2b5c5718ae100260e6455b83931c1a1e4c3c38adf03de20844f8824f997640f20f7c625085e292c5058a830f4a13d428e8ad88263161c042c5d91b4a1fca009c01300d3278c65d8061a04a1fc2009ca4b14162a0c200832f1c1a1e4c3c38adf0dea004c41089f111f632ec1ae87f104463fea009c7910f4a1f447bc87f117c61f5a004c011065e09a435a80130fda018404281ef1036179c2f08009140e0e541274009865e10040348009072a291c55f8abd0d2e1a6434782a680130cbc200806902621a5c00489e313ba23ec3908c430d860f744118a4703861a3c3ba400988020cbc70680090c62190c32288f70d86291c21c427388020cbc63b89091c1a1e4c2fa83dd0f22063c46d40099c1a19143c98643110a23b420087870c620cbc3908c4304e60f6c7268009055907be042806108020cbc35a881b0bce178403481ef072a2afc5238a070d2e1bc481689e31d0a23ec0358793206a1e4415041ef865e100403487ed049e04c434b81ef11fe240465f89e90de200fc01e8a4701de04ea0f7c4310866100419786c31ffe30141af8f4b148e089407484f10de233c42534131865e10040348abf14b62c4c3478755009e42244f189dd115a23ec73c8c4311d504be46d86931ef102160308a6f145e2a9c042881b0bce)) (q (ReplayFast.packedGroup 6 0x272c1ea8ca70d0a174c54e864f152a3d346d140e597fa2a845f381151b061fcc4e58c4313a632444e68cc9189a024c04880950e1a1c3c25182231bba3f444e78a950966133c07280df0b8a362a072c093012202540728f510d1e24fa4e7c0b1015e161c2d880df01de273a6eec70f04461c3425181151b062a4405880af00e6019411a8a850eae377454a84b70b0e16c424980df02a62a04027828304821cf26eec4b31236167408185c901ca0f526c1c0b1015e360a5f3ca9117fa2a8405980af17ce37747e18e21152a161c5f38bfd154227347278c4d1f793f0e7108a9517ce2a445fe8aa10f3241447e187eea0a3161c55089cd1396313465385d91f7b412c31285ad1c8f1bcc7a64e21952238848268aa89c432f9c5fe8aa1209638842ee84b91f7a393c3cc8e469f871d5c54286f319d53ef65488bfd154202cc0578ddd8fde1fcc3ab83931bb93886548894b13aa367e71087ee97cf2a4404a80731552367c7de8a95209a171c82585850b32166c2ec851518b227c45f388209f7b2ff45508aa90eba2a143a18a91148202940498091140202542c387ef139a274c4e58c4d18ee26d465385d91e86176c7e188af0d32412c7a88a9d0c4a194c7168ab10952135440682db13ee2e9c83a8b8c9b3f1d0c2518fbd20a22a5471687ef0c4a272c8258d9ea0a33ef4554874315224134825904f96f21762826c62507aa193c2458a9c9f7b024c04880950b0e163c54a8f511f7a1a14825864f15393ef65fe8aa10e861fbc4ea8e1d197e272c6218587152a12cc0488093012a163c7a8858515521d743798a911c9e363c3cc8aa50efe413450485c91f7a2a72826ca8501be4134540839b009e04ea826c81d0126024404a810901fa3f44008891b05822a325e8c39307362f42825c0b5016219ec34286db1539368e2c38bfd154202d405880af0baa176c33d8685022a2a7436d86250b5a31344e687f31b070e4c0ac8d8315012ff66a98da317fa272c5489049898a09b43cf8aa89b47354c3f789cb1806310c3428a9d0122024c04a868f1ea202c433d80b50db6193c54a85870ca62ac431286970d3229040528a010fde38b44e68c4d18ee368c2d7880d032e14ac16d8ba7171a1ed4823c72b05f2208a822c1090b910a6612a829891af235c1254e9f816602c474f503f89621df42b084a0a07b10ec81d81a1172940ee1d08374a06f16bc1a787f297f30e345fc838aa06b06bc61390338046043a71ac33b06e6105620a841700f50bbe1778e34a06320343c884051aa9234e6018ca704da17542ee87b30fba16442c988d284db300c653826ca05f259c4fa502b8df21c4a2cbc5950b2d40a620d881292271004203843512263552812c84120431f1445e501d908a321a44bc599112e34e280ac0d7178d404e540801d003e006c4c850118ae618e47e7500d8fd20e241c681db02453a8e2408ea28fab1ee439c4015802a1f52247c015091d1f6600a87d8863f005418f4c7f802a31fa3dbc0150f6d129e00a84a69ff300547fc4cd9802a3362615c0151855026600a809897db00545f64097802a025a023c015008d296600a8a588137005404d4049802a0122025c0150095295600a8a549d1700547454e89802a3a2273fc0151cfd2ece00a8bb298b7005462d48df802a237a5dec015177901ee00a807aa01306c40d283f49ea71a3c410497f9ea626f40138fed2012198c4e087ef13aa387432c897f0c4a19f46e689949ea7402448d866b002a212c7a950099022402440c500b8a6214524f2c2e113c93fb600a87e70092012c3a187451fd9402600a845f08ce29627ffc1a303013ff616582e89ff70b7c1614fd7802a3f5a7f6c73d131d3fa63a28d269a43005402480470742348240ac423035620527efc1a708f13f6e0d581fc89e315042784fd78f321e7c52a898e9fa71bec3a049c7802a271a7e7c6850d793f0e2ed854b0bb13f0608c85d9037a04e27dfc3a908763bda4abc0150092011c196832f12ae262a7ddc4471f6f0ea41c74faf9a1e16c2167c84f059d25e637d87bd12f13e7e3dc88349d9b013c7f88ecd09d13e660ea81229ef71a3c6c74f73898a3dbe2c7867d0ba93d8e20480eb06c93a6e74d82649ec30c0c23d4e9b86223a6a7aec85108ed3d0e2c78f429eb31ea44114ce9822a33a27a1c68f0bb121ce43980509e6f1a3c4124f278b1e19f42ec4e0b8e8634a25c5c845100128d631d8d969443212c4004a198b0e176a50ac6e90dd6216a497c61b0073158c3be40378f7e1a9c41d4035837606f441240198722005e1d58122802b00e401b8715143228d41d68017143228d45c5892f0ec22fe400c8a21071a00540ed8e0b006a3bec22382691429382e42488030bce048a5fcc30f04c92e2e01c80371f7524be00c8a19146a288400b8015075a212c1c4838b125e200c400875b04ca0274181847b028a048a00cc017002a006470589c294530c441324035944200d401b83a706ed286601c8037143228a2518c3ab03f611ca50cca310032005c00a8039006e2e2c3f789d317c228646838bf89e3f0e8c1bb4ecd8a7e15ea74ac4a51735382e0138019002e00543c38e0b0dea26aa743c631101936962c486310b5d35462ba87da99e318ec7064cdd857e0fe266bc54b0e49334615f845307f1333e16283f6996b089c82f4c978f3a208a62ac75f1009) (ReplayFast.packedGroup 6 0x414205acaa920aa2ac405a80b107aa1b7c28c869f156a255454a80d30bc22ab433d85e3150237ec4e58c43104a10bc4ea8cbf0be62a4435a80b3014a28046a4847b07261e443c988db0332065409f804f07522a1228cc955152a034c2f08aad1522178c54080b501620f5436f867b148202940498091140202547a886b30b1e2aa46fd875113a6272c6488ca70bb2351c2ea8887022a046408b8aa109821464120825b150a0e6c0278283050a0c6460f8b8d1fa2089442b451992aa2a5406980b501620f5436f809501221acc2f18a8101263d442c7867b0bc22ab45548dfb1396329c2ea84b91522351c55085d9022a2ff4039874110621ee41c885190fd2385460b43d592aa2a5432783d492ab161c4aa908b0bce2ab45488d9f139a31347208d83156a255484585e7155a41545588a911b3e272c6598ca71886274c64889b52106169452080a5012602445008095211a1914554875107561e4c6aa889f211e2a3421d8e9f1fa222243d382ef10461f6c17c90970bb6131426e8aa11dee2a141cb8284a12f049405880af00de045408d8151016e0442720c9552116179c5568a911b062ad46cf89cb194e310c7209093904a42460e285d8a11f28040528ba714823de472688250d322e3274fc43b1d3d42366c18ab52116423434b86991552360c55a89550bce2ab4548908320aa2ac452080b3014a280413c89cd139631dc621880d05b60fec4fb8d5511123934546843b1461423682a8ab112aa422c5488d83156a179c5569083148202945008aa904f201844e689cb18ee310c653880d104220942ec82db13ee1e9c0e28ba89a9302cc05889cd139631dc621880d1a922092845cd83156a034c42780e5155942264a98c4d1886273441087d10fdd420e82a8ab10f222aa2840c5871c5941f6322880c9e6b190c25485ac9c971d6c6de4e419b061a6455a4d83908e360a6dcc38b1e6a0e3a6c1c95520aa2ac405880af01a6179c2c38aad1522360c55487510f0e38c43f78aa5094627344e58c4d12d6329c2d780df1b722a8426285db022a05445fe8dbb8e1a1c4c14987629b732ff40498091012a1ee4419867b0d3e3d446c8ce410bf9360e82a8ab1016a02c43128d830dbd25566c88ab51c9636ec4aa8aad1b721fca4aacd9112a936ee7258d91156a36ec33d886a9b77272c65389cd189a364455a8e4b0b0e2a0405a80b10bb2045483e86df0c4a36ea83ecc4d1b222ad454090551562360c6dd4d91955236442d28e4b0bde034a6c8ce4b0b0e02d405883670dbe2a4433d8677154236446f4c3b91c5d364604a809301223f4440e80b3016236441d680111bd211ea83dc21907f141a62cf87ea9c9741a4725507781de0d92834c7ed0b4a211c8348ab4a0df046434c85d8a0db0ea474b4cb3994e310c6594bd58b422f52835c23506f141a62f780e4a0cf27c47428f4d0b5941465fe88211b1e1e64552877f0a264142732cbfd0c3a1fac19d8e64a0cb043c1bc5055909a4152831c5130c35417e3d38b8c97031d745c0505d892e1faa7adc7471eb5415682a8810a0b3127c28a85a11235415632983d4a0a30b0448d504b86ee033473f4f9d8b123e720f3c1e70d813f8e3138f509f87035430e4fbd8846206276ac391051e0e2a72ac65907a9357e6af8d069aa705fc1fb4bfd97fa2ab43798aa11aa639543f74eb39a1e1fba72ac9d317c22ff455686f315421bd45528a911a0e2aa2710ccc918ee102476a83649bbb1f9c1d4838a9b8b03f42f84d838126024404a863b0c622a7434f8f509a9f16247164bfd95521bd4552836717cf1e1c4528ab097a32f844f98d78939f161c72a493f82fe1882448c0b30162353a1b6c7471ca9090e3128c5e81cb2ff45508a9117ce045407287430eba2a145548bd10fee27344ea8c4d1296090c443904b06da24fa121c0e50e862f9c08a8bfd15421d745428bd10fee32ec4f889cb13a634946488aa91522290405880af014a024c0488a01012a224406f80b902a62a0408c804f06da174c4e78b731b8a216c7e8824301d603bc4448eb3152a0c6c82685cf1aaa128c2b88ff0939f2ff455080e50e862f9c08a875d150a2f443fb89cb1122360c1b6cbe7022a02bc05880df02a62a04072874317fa2a843ae8a8517a21fdc4e68c77189a2aa4548809301220254347868520963d4454e8625209a194c54a8ab11a9a203454483fb06720e841b6489181ca1d0c5f3811517fa2a843ae8a8517a21fdc4e589cd189a2aa454889cf01ca1d0c5f3811517fa2a843ae8a8517a21fdc4e68cc9155229040498091140202546218d8f1b0637147e88d8b10b622442c980c311dd371608a8da398d610bc41242438632090c1424d8b8662427a6c1cbe7022a2ff455080e50eba2a146c18bd1816202bc5e84d8395222ff455080e51552174c621875d150a1d0c5f38a41014a1fdc4e98c911b060464027887d0f4e0c6441382f90509360e08a80b1015e371454049cfa09624fe312904d1b0a2a522e9cc43195d03965fe8aa10de62ff45508be7022a360c3f989cb1886329c072904b10421e6482580950ba61c3425984cf0e71174e7f18a9481cb03945588a9117fa2a845f381151b061fcc4e58c43139a31dc6268a41014a2804312880d05b6174c4128821038a0bf455487a5209a1e445c68a9513ee2e9a2e9cbfd15422f9c08a8d830fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x2945fe809300e2025403787cf00161dfc10f891b06920b0a005c00b014a02c403984b7012a024c03787cf17fa025444887ea80df002c03980b1096e001c5fe875b0e1e01bc2ce8e6080df1d6c037891a81630294003800b17fa02cc058809300e202540128495016a09bc4258aa915621e1c5528b870f061f3c16189e50eb60cec1f4870f047e0f0c239426f8016125c36740b5804a0294003800b17fa024c0388095016a2e1c3e7875b10021c3c1dc8c87047d02d605a8a9d000e2aa42ba800b092602942518093012a1f347c28aa104de1d1c43b426f814a2ad4554893318860da2052c869000f002c25180b5153a02545568007151202941378ab10faa12cc4ad8aa90aea1d443c38aa51b3e274c69284e3098a2a843dc8bc5112316644e447d5955209bc55880b5153a2a5431d8aad0016128c3a8908084df02941378aac814b2ad40528aa885331a0431586bc814b2ab405a8a9d000e2a242ba827913aa32ec70e80a51f7a2ac43c887930d0a417a052c0b5153a18947e74007955a0d2c0528aa904f2272c6218ab104de2ad405a800b17fa024c038807306d21f543cc879f0efe2e1c55084b71caa20642098a8d05860a6400347d5816a2a74558826f156a1a147274369816a2a748538aa484df002c2518dc317de189472a87f3152a2734088cc4d1b2d02965568111155202d454e800b09462ff404a80730aea1e1c3a88aa51b3e274c69284e3014a1e643be8b87096e14542cc826f098a2a82137cc17178902963a880b5153a15d400584a30f0e2a946cf89d31a4a138c2768be1136a27346648cbb0f261e440528a0106d2374c40586410c7626bc4428863174e1f6c46788f5113a21d4137831d072e3fc413a835d06ca0ccc07a43698f0e2a943a887930f2202d454e85751b3e27344e98c77199226d46928be10fb63b443a880b5153a15d400584a309c6152c2768a41014a28044428d55174e233c43a826f0d0e2222137c4b90ea22ff418c82ed150a01441cc826f15421d743ea426f9482280425f87270fbe1bac1148855042f03841b04111816a2a745568a41014a280455a8d9f139a274c4e58cbb18ee26d46218ed1155215d43c887930ea242b482f8d550d162224057c2ef1cc502463cc8d7880df2ff404a80250422133c39e400b80162ff4386400b97fa1d0c0058aad06ce1d843ad8aa9150a2a84262806f0e2608d405780910baa16142c38a950b9a03961b487ea81230d9c05784c5016a2a742ba8093012201c404a896518b2329c6928be1130a13ac48682171b9a013c55282c315020cec6708e111d3e3f8a057c0b5153a024c04880950cf619f47a88e9f1cc901be0058aad17fa1c4c3a18aa90ec22a143ad8aa1098a02d454e8bfd148202940388a011b6a274411f821101ca01bc6018ca7121a17542ed8aa50d061a1c08a877f0f321c9439586e91f36045c6b9838c80df02d454e875b154213143a18aa90ec22a1404a8093012236d40728071047e00844e8857517fa02c4057806f126613ac0278a81042e267c4a585d50bb619f408a8f510fd6166408881510ffa054a10bc0b5153a13142ba893309d626c45fe890d154a1dfc3cc826f0fb503965fe8dfc801702d454e874317fa024c0488071012a1fb46ad875d150a2aa48248891154a237455a868501ca17a42f8904d193e3f4411f8f75001600844e58a8d188626248288216993f08d408485cd0b3a166c48d48dd97fa024c038809500e61ee43bf877d13a2084c161833b20b23382448c223150a02d454e80930122025446e8fd1072e3dd44e689cb1992310c8538ab50f0e2ac44488841193e2a3246ec0b5153a024c0488095046a1e1c55887ef139627546218e1d214e2ad446e867d216a3d4246ec0b5153a373431288dca14f1a146c7504997fa1c4a6adcbfd0e2602d454e87ed0ec62a843a1823b05160a4c3f789cb1ab6429c55a86852091429e05980b100e201bc6e18447216e429a6adc7431542025404980910fda1d8c11d8fd10fde273466482930516088c8598ab5216e2a346028d5b156142de1a08451071142d65fe8e9f1c4d42ce05a8a9d0d0a1fdc82489caa1631a142ee8c0719cd42be19c8e7f209600845fc505f816a2a744f890ad130a29040528a011cea1b144108ba7006a417a856c689195d42ae0118180912321042098890a153045445750a7885a11ca852c68919e9428e08483bb06ed0a663ae80b3015e08bc14c50a1876a0dca84fc8451ecd427624d8e06a13704242e6509984a60e2246ec84111b93f8e7f18a94a12f111c682508f88262062846c0230219422e6648364a1070ce42db505593e231648014e9f8b42167c48d4e638f4e1f6a05ac0b5152139061d88eac9c2b31944f84dfb8bc637da6c1c5991cb125562c7868f1a8d1b3e5fe87ea87ab18dc31a8ba681a7013c84a40b58122024c04a80b5108e2ad4069868f1ea2213c55680e50d9e255454a859907aa2ff47318d389a930b0c48cc7cf0efd034e4aa8a95016a211c55a884f155a03942f18a810d9e2aa482a8ab104f2272c6538c43139a31dc52080a5012602445008095104220942e987a701a63d442c7906f1112023c48c84350f2613d481840d3816a211c55a8aa91396310c1ea8955152a166430e861b1b1e2a94410879917fa024c048807100de1dfc06982c30a3300840c040d382fe) (ReplayFast.packedGroup 6 0x1ec87b90fca2eb0adc3c14c4198821fd28b9c53921ed45c619b88eea2df1ee441d516d8fd60cf419f804aa2d71f9c1bb516984761d7438751678de61d027b5c6f30eba1cea0b1c1631ed545961a29163868625fa8b0c19d012d3b660ec834107f23b6417082c49c7338e456d515f961245763c38b0aa2b701241c851598686025a8abc8b502d545561d5838ea2a70c241c8515189661bdc386514f8f0e2d528a6c0570529452e22b8459003d452612b838ea28f17340a085c6a28b0ebc89f51438f0e2bea8a0c45902420e4289fc459227b047c1c75131a2622d3289dcab10e792e063798b80a273013c76951378f0e2daa89ac43b07e544ce55a906ca263271c5b5512f98b6204a896c4ef0bf944ae3648810a253006c00f89b6a24f1bfc13083390e82158c8938e7703ba0c7c11a8f0aa24f158c0ef83130039449619482c6a247111444883390742110c18f838ca2431ef43dd831ea23f2334440511d8f0e2b7a88dc5131f69446619c83a31d2d244648889aaa22f1d4c56e51158f824122889c7bf1075444603d84b50b8d33061cd804f0fee330409d510f8736013c61842e385c60caa886c5e31ff21722885c26308ae0e22884c7c30f8a0c7a883c23d0e25039e35080e6a20b0cfc19e89b6a207161c6ae510186060caa625c7b1189543fe1d58ca49803161c60087eea1fb04141ba50fb84b60e3287cc6310c0543de210841f00f543d62c4862718bd43c6878861ca1e7166469c90f18c3605dc877c50b00f543b62cf85a1131d3b5e20d8ed6a1d70ec440250e9a01a094c02450e784b6111c7dd8d05023e1f9c5c984cb19d5439617082c6a1c7115c73241f583ea116408f81e09b831ea46e08d749f0f212c63f44f58e763e1c39e43d5846a1c4a139c9cd139631dc6218e4d07aa13d43d2827289eb10cc3c984f5111240c21eac9cb188639344e68c770f2620942a7869511122e341ea9030a1c308d41bb42bd857a007286fc449003943764208c7ea1b7206422f8810a1671b9c85950d984320b1c0508f0b21af133c3a050d58f8a20d2865c26104a61d8a2dec5bd085210ac86545bd8fd20de42de8818a1a7113400e50d18822103c03d50cf8fca1c4c25a85bb1032433620e841b00f5432e3f28cd8a1930fe40ea8390a18f1f943e1883b0abe1d022a8c6a30aa1431621d8388a18713143478b14a183060c03d81d7083638d615a83f0800f001c71a4015800e0052247c007091d1f6600387d898ff001c63f45d1800e17423dbc0070f6d129e00384a699b3001c66c4c2b800e30aa00ec0070039006e003801a803f001c00f4e8b800e3a2a744c0071d112ece0038bb2938f001c4e34c5b800e316a46fc00711bd2fee0038bfa8997001c2654057800e015a5f8c00717e101ee003807aa17f0b6c20550bd8b0e29c43f950bb9082323285cc00710d2006c00f801d00961cfa85ac0070cb6195c03d50b394e22e0a82fc3a520bd421e37b86f913793fde003801f1fed35a600386a70d5235a2370c83515620e4229bc6dd0dc214dc2bf4c3398663cda20ac0070829417e003848f1129416637e86ff13194146003859f00f6237c283861aa09b001c00f9086956b001c1c6873d156a1cea824c787169d40fe0d28d7aa03f114c1f8830d10753b660ef8ed89ff7130c2b484ea9ff3001c330866500f53f8e32b86209f6b1e0c3be830d05853e6e003801d0036007c4c54f998efa1e043818f7f86160b0a7adc00710962eca79dc2db174d3c3e5f089f30f3e35e2784c6850ced394672885dc82c3009428782c481cf001c285807b0caa05c430e40cb974e215c073816101953c161178f0a9d3f008c0914e658f8a20ea6bdc1d51af5398e15c877e9c23077c7084c2f8f0e2bd20e1c6030bfa070c6174e61889611247e84e5584c61cea715c2e707e1384634e8fd09a7b310c48e8825104217f417e85491a7937f61d683889b8714cc28b4db58c46186c0d281809b3f01d433c4d7b81aa060218fc00700360c7a029c053164e18c459a4d73917e37926afc2570711356e1d883f904320992683c30b0efd33560ee8ab0982f115c60b4c9f8f7e20ca60bc7c110692ff618987ca97cf001c00e801f0036270a55ac1db17e12ac61888869800e21a2556c049008e0e423e4c7dd1e7500261338008849f0e641274011903a0042043c34b010d140638085008f8f001c0d0807a8ce71f1c05087c88cdf19bc03b867285e33d5c17849138812244a004c81d001100461a58010810f20740434aa980823e6a552c79b1eb51406280903e95431d2c6af45b3865e16ca54ec0a91c552a565138fb49523158c7824a8d8eae3c3a544c6e71af52a163a3890c89e302b4278451d80861472540c6ff1e112626381898894831ee47e949a38752268a3acc3410eb117e616985f894031bdc7bf49e58612407a10fc21f13c927261098ffa8a9b1bec2a6495b969e1e1c5a8491b800e007400d801f131d237606a8f9891ab001c00d801f003a2952448c00719a921a600e8ff88fab2cc44578b6a8d9f08fc3894007800e2a421b4c22306cf128c38a426f8dd2131c39240b586720e8422383888167037c1ba40b18c7602967a68d96812b008411a8e7e81270e9c1ba4073997609e2038c685098a138c136893280df0d1c3f5400b8ea2341c26288d4800f001c1b38aa900162f9c552400b8162)) (q (ReplayFast.packedGroup 6 0x12d41688a911f36006c4ca804b0076011405188910cf61664217874310621a7c520877f0fd61bc448d829f0586131419682cd004e15d42718935126634944848ca704da261c1f085dd0f421e8c26d8a25037e2ea2168c5991a0e10bc3a18d390c363bd40ae81810a22262c0c380750346067c7bf88190efe270c3cc82d1136e123c7e88907121227bc41142d18f323bd44ca8049009600ec02280a30c361444217882d1482246c2bf80270fd6131436f832d0de215d4271893512662424601826d07c20f7439586830d0e0bcc1688889147948b60a087051a0e0b1c91681df1522007c91550db80363fdc00f89c50d3e436c378522d82821c14163906324553bd62d08ef5003548ae90e84b700f23ed2913c9b70cf6489a6e4cdc91eb148a64888be6828310ec0a05227904a34a44de522197aa47dc30d51f98036156c49f51d7868241a249fc5a1127d436e2c391908283436c3858447028212d48eb875b091e0b3c8e751d782820b1c22384b50966475c3858705085e1d0c221848f23f219ec910920b243e4804412869d13e2006c48d899b004e26ac4868994a443110c21787430eba488c34e9214a43f2d7c5918b6515422d5a8fcc5990e0a47e290ad217132209a43f78b09161e2c2c3ce9214a41b43dc6efc33f1bbd123e19c83a1091e0dca062cf59160e0cbc20080c4a3e3203431d8eec9c2327c465d87ef23b526468fd8b6a8283110c22391d70e160b1c4c8875b0ec2099490e91f1028238448e74141875a303c19c8373215e347c22f814117fd47c63ad876104ca0eb438587050c3e474468f91cf109e30e42f391f1071a1fa48fc49918886111c8eb870b0e0a10bc2518743132219ec910921f1dc3482c3f7920d13962d745b58ee116c5384634e8e11225248960088f9aa43f1d0c3ae921724461a7413487ef243e2c3a911c7cd11a9487e4e689cb242a31346218799243e1a7446a52218cf610bc1d08d1f01be476c9068b310b0e3eba906d20d0fdd26468eb870b058e48843f4859f0b42486c4c589bd138a270c024804713261004197838d049e0eac4c852218e0a0b1c8fc4f5f9ebe2bf290fd19304d2339c582521d8a62125425b521ba37a0e842988d1f23a2187a90cc7ef242f2c345b4801115f148564e58c43104647ea909d0f706f148465878b6b00222bea907cb5f16462d945ab84c50b0e1b9c3cd8e52a41b272c621882523f5482e5b48b5b163e2d4c7ac84c51b922a22904d085140d481e48889c2a40b1c147135203938627144e091911379475e04f8d6723ad480669491d8a397472c8fe91ff985e00448af51fd84d22c428fdcb5f0f0e2d9261ecc3d142547e63f5861d0c3603648fbcd67092a026a8fad1d122ed47ce24984cea3e3035409151ef96ba1ea45aa51ed8036009a8f5c04717f147a619c8062a3cf1a9c30d91e58b3e168404d51e39ffe20628e8c0cf23a1476e33a8b66861f167c2d08098846308c417442c7858e0c3c8ea801d0616224437c870b23b547865908b5d16aa2a845b151d583be075c69c430f858e00948ea86f90e160c3c00e817d03be187c6b3850b096d0c3e1a3830f23bf0aec11051dd88a6115400e51d58e0a0b1c38591d51ace341c222801ca3b3209441191a10f3e468a683c3131a0d47568ea91d903be0074448830b23b70d0c11051d98c3e05c400e8891061608843f4861aa3ab47548ebc1df03ae187a8eac021003a22440c0830b0c421fa411050df88b2437a8e9c343237a042c118807aa3a306840c042c7a3a20b1a8e7c7430ec2473a8e8c5991cad473e1348aff16222c1c5848b05161613147878a88a39b2bcc5788afd15ee3c3c8e3512586861d8c86583a90442449414a51cb84d22c3a8e4c2691619241e1978906801715d400551c795e62bd45428aea858f00941638503096d3ae65958eb9165947163c38b669f5f3ebc3f751c38dce1c9a8dbc587165946c659586e7165132563c38b44954b2cb457b8d5715910b1e38586f90876028404f80250042128c2238343236246dc39183ad00ee01e40c0861f0cf61a742b1877d058e088412088a50ec21d0c8cb8c9506e609a457f8b07161246e45524c95a33a10bc8bf90e101be465c8cc882513e23a1464a91c19656370459451b78876028438586f9236e158c3be91aea37f316c40c51bda1ee46ee1d08372a373161c58051af8686009425b90cb235d46de04f8025004246d630f91b3830201dc25b51b186861c2c37c80a1004a3bc413084b7235f088403c82c6a35b1a9c30f51ab876e22528d4cb6916d62ccc8c88b4ca34f1fbc5a9519d964246745b151a596d61a145a551a38d0a2d0a8d0cb650d0a2d1a8cfc72b098a2c6a8cecb6b16ba2d2c5aa919b9e1e2a1244ccb6516a22d648ca87a9113146665a68b2316662d5c31d88eaa32f2d945a88dc116b13c067808ac6a32b2d442628b1c9b031be46c046758cea2d828c9cb4d146a2cca8c8c63b1c59463e4c486730ac946363428b48a31734a441251898dfe1faa8c3c2530441461657d8c2f985e2bda39ac7350441107620e807a9faf14d425b454d9fae1e7c3ce854d131d460e3c38be6a303076c0ea83f8a2ff01dc03c842ca0c7167c831517d84760ed41bd4cc5873233128bdc2470f5a1c9a894c01d225135ce3738d72a2f30c9c221847aa2ef166444b8d670c4144168828378a1fb) (ReplayFast.packedGroup 6 0x49de38280c5243a49dc3c15299898a1caa94bca3d0e0a4a468ac87eaa4c72bb451a8af0a1b31aa404e809f0e161c146b3861b0fd216642d0883b012e1f2c39984b7044201e486c5191803605d4935807a947b28f42cc9191172e1c1406287430fd6498c948882b23e649549338763252b0d14949c3a914b14a462cc8b97107645bc55887c10ec60c7c7db52639f3e20dc41a867b0f321f0400d8d69003a246c4ca91b58fde131413689caa32328f42cc919122ed222e0d1888aa3231c143f580d9232146ce4158478a3230d0c9034a3d8e161c140628a3d0d3e498c3f485a110764a248d9861f0aba2ac418f8390947b0314251874324c616142d08a3d006e46443e09255061d46467fb801d0de22f9c8c889c4947b16842c284a30e8646d433d86a723b628f43f7801d1396329c2ec8115251f1fa412e8390a51b2ca46a38b12a36b168441d925d23694a2e5a2843916854a263f48f0b061d3f7e0d68fdea4c71c149318b9725093ebe0778faea50f3d5c54d5285a43a48ac939801ca4c7031425187431dde498c3538d670c4203641a18a3d8d4e28f44e152839ace4974353883894e329c43f75281822a3b5293fc8d5150229520f7c1ef0fe149f60668046a4f71a8493252798c762d0a93bd2530c3d49d60c082bd0ac6187a939c77d061a1e0a6a4c01d1a913c6e3e08f1aa4e32cc457d8d571599401604e87cf200949be04e87cea4db2c2c7068af6a4d71f04159877ea4d305ec04b5159868a4562933d16f0df63bc47cf86a9105629043bf830911a9499630f86db039a0602931c83b24ba186a930c23706e5497e19e9188a4bb15746b3525b96222dac57e925988020f7a92bc393071d495638182bd0efd45d63819174a00b05c40bd900500f5494e0ea817b0722086404b52518c3649243105005a00a025a927cb551a8e2c82926c7e907220e241d29014a4970e2c1c4804704ba0c7a924c1d923a1491e6bd8ed4a48b006c0c05241a4821e7c3ce8b4ea4872d4458e8de316b149065a887a916b148ce34e8564999f11341a08ccea42b126472c520585721e0a814c49923ad3bd61a08eef8e0a1faa6eac6a70f7e3bba63dc33b1de9031621d80c49853341c15c82c78efe1e0c28887ce828340a446f40c5828214e4382870b018a341c22382c718f61c8c2e290b50b321d846838dd51c4e1fac61489fd10620d144c580111fa10b1e1638a9103be007a63dc14118f616646134c7b828248cc3278c7aa08348b484092169a0318243be85630f9d332e2df8c2698f7111c06287050e16050461385c5216a341c7138c7b1baa30a41d483290fd60d141c08033052931ee2178269160a2c345698b1115d22bfc1cb8d9b2082272a429cb0d1c1a2be21f6cc7b0fdd0fa62cc9204858f167c163437d9a022712163c0230a260b1a062c7050282189421784a307da181c1be84b307d2214c3ad8761242a1b2c32986c91996031290ac75b1c4e473a900cae715fa1b0c5674ee196262c9c6e68b2c90a70fa41be84b3004a0fb40ef81410e1614e42518ee110a6237c32986b101420b2c5d98c5b08c60ba2429c0230c4a10bc3a188530c4a0ce48e592009dc30fa41be84b302820fb431284a30e861d74770923d0ca648c2770c6071b61278632a807a87d30df41f483ec86fb050438592330c9e17141be89e10eb6473c1d38d1e93c30df40a092330cb20fb433d842f0e863b841be81412466196432783ed0c0e10bc3a1875d1b6248521bec141246616fc32783ed0c0e1c14312882f0d4e1fac4f0880306fa1faa86fd23f22bd27860ef867b08ae437c1a289e10de23fdc6e98026a41746f491850db8b0e2cc251ec09921b50fb60a083ed0046167c51e40c5a42248b48fd8d9712a63a146218c0313c648e491f80c51611214e9058853245e48ec91fce0d185d48f690b8991245e00448408aec85e73a1465d82f2a403482c900810f074a0dcc4298daf2477420459852019a3e0de41c987f1139a272c63b8c431b5e2d745aa8f5916d5472e0d781b106f10fb60a085392466193c32c83ed24021c2c247876123954576584915d161d480632c864f085e1d0c91d91db2402487a1d1c3a31a3d48ee3ae86590c9e10bc3a192150b3236c21f6c1412466166438283eca473471c57b523796ba2c845aa8a8516c548d687b917c87db115c1f65233984e0502918d21704d248be58091b91c5946f619c91bca45b2c04599801115d9489e4208bb29a0334046cb51d5874a347a8a5c78713550fb61f688310fd530a615b801d0e0630a26eace8103b6075c04b834501b928f624a82c690630d0c1a2809a87db0fb46b3801b058d0fb604f81d71ace188a1f4c6a722950bce3f78d97165d0b46598908116cd0b1e31181a503ae06020a0c42f0e860b1c0a082d10e0a341c17984b30b32475441883ed23f2026c416875b0f9e0fa2418c59907da20c41f4c77f07d21faa1f6c5991a720fac67042f385e6077c16881410e0a341c51e82c7085e1d0c90e83ed0ac6007c6ea882c85e70504168921d05e53bd620a8378947b114416843ed8efa1e043f283ed0c410bce30d861f0fca0fb43c142d1a45a12d48df922d09660b1c8ea81410e0a341c251870b096a0b44548801b1f3610bc3a189c305e626dc2478fd1105a1d841678086905b006c91342f3a45a47540a087051a0e0b1c251870b0966))) (q (q (ReplayFast.packedGroup 6 0x90490d867b132222648e0905500513ade3f581530eb619cc2d091cf09a248cc802926524f63ada802c7f90ffa40149254eb7a4964a3c1d99014947b01c43ad8a3c99970eb473e4a3d80e228f42cc80c50e0a1fac4228c39108a332c3fe8eb702a6222c310510586860d140134eb78ff21ff441b883525061aa435387c1051928f603880c50e0a1c2c3918c27243a01dc0a987eb108a20dc41a86a90d4e4a2494287ca93af0df4594448b96c618ec5a3437da4f22d520a9c7e90c420a8c72e41139086275a038c11300e219646134071822614e438580710eba309c2e2864f02a60df40a980710226309c32785c50eba14e4312870b147a09a48fe8aff160a122c5854a3da41a43dc9099105067a27044ca848b004d054e03881130e0a03148b691db018a044c66580710e0a309c8b687430b32193c2e2875d0a7218943858a3d0fde27344e989d518ee349470e90df14f2128c5728b6316962c846e685750cf63fc4363883b1cca2b340f187c324ba2f9c75b8152a2db45bc3dc8a04947b1664906916d24be499c903437d961a09a49069213067a26f2038c37d0226128c3a18a3d16a62da45b0879f184e2c7c3278b490aea2d240388b1e947b0df40898625018a128c3a18c270ec642d432788510fde27344e9832918ee34948b28daf075211d21bec113147a0df42cc86250e0a128c8d38b53163e13145a48b670e862d842ba84e3126a31dc7138852a34f044c51e837d0b8a14e425187430ec6189491a87ef139a274c63b8d2522ca49b4406929d08024a828b2cb5516c62d2c7198b2086fb14e4312870b09461d0c33c837d16ce2cbc6cb8e8513c6214c8e5833d067e26f21bec1b1035e189491787ef247627346268c771c1a498c8e5837b067a0cfc1c9837c947b031451e5045823e0c7a51ec69f139f211c41b41138e8628f40898819208a273c3ae9165084647248fe8269257a45fe9588ad3160a2ba43ce83970d0a3e4a4e7ca3d208a044c40889cf109a2d245b48b5b09462d4c3d48b1f0e862d842ba8070939f28f48228113103203144e7921d096e01dc90f92410ec61d0c3f789cb1886208433d861b0c3e1fa492351658226449e4268810a08b48ac8225125a2ca1faa822ca3d022620643829275139f12d462d48d7811e1bac46b48778bc64112247c48f234e1fbc5ad8b1f165e1ea437389ce891f27344e58c4d1886208415e87a916aa2ca451a8b42857b2d745a28a3516550a36434831f071d053e8ff9210822728f408982bd0e161c140628743029e1d7494a91270b3212d41d4848f051a47d42e4887710a217c40a2811d028e45e4892929290ef128c2f9917f1062341412091db0fde274c5f09237247246bc20092bf0f261e3c5ac428d818a1c143858a3d057a044c0a7875d224e12d42478599252a490425187430be6268c7db917704820a34865804923a20b2c0ba85c900f60b3417483fb23b61fbc4e989cb1a4a2f846218821257e468c8d08d7510ee4a2a95fc5a50d6a178c3f789cd13a6275463b8cc91a4a2f8465f8277246e48e4406852d235e4ad41cc8f00a56b482495a51af961235d45835127a52a490426886730e86487425b8077224e35ec30f867b1c2220828bfc3a9229a0c7c13d9292a24f0ea429a921d13463edc8d7828d10d24794919925110a20e8c8bf8474829f28f408982bd0e161c14062814f096a123c89352bd9616004457b52b19612004457a516781aa011a893d21123fe26424dcc2ab1371053e3b184a30e86053c8b38339074231ac90d8d1f0d62157c893927ca2cf48b4908923d04d218ec582414f896e14d403b921d0ec6459c03c92bd029e31ac911832b22fe4ac434e8a31071617bc23886daa2cf35ec30f869d23e6488c1319167251218820a7d2bd24461a7441886d90dbe0e2c0a785eea57b39dc1318099068a0e4295dcb0f160a18ec58051a9a4a646a2089c2bd013e359c06281130b320a8a8c6d18d16d14a5690f8b68a4a7161c59950058d42401430f4113a2b202743858705096e46bc03b809717e616840bd812101ba31ac0894e4996d22d5c59187ef098a3922802c1cd0dbd24be288892e9a930acc19282e8857b4a5451e870b0e0a0314915876324ea0ea42cc84b5057a21447ae8475064e0ca403d888b03e2225c6a442bd8ec64ab4802914d25260d0c86582bd044148ae51e8705018a1d7491585991b624aca915cef1243a48ac9428783068639dc92981dd0c3d00e62888038a5731a1458250a18672428295bc2e508594ad63eb88daa4eb487425b922b0efa1e0c9398077004249d404f87cea52b28f438280c5252a1d7495a90f706720e8429883890e661df295ad17f096e1664959d2b10fd54a5638280c50ec64acc8bf84b70b321fac1a19294a29b0ea400d825713460c9c08e914ca00b4ab435090050c394ace87b841f067214c43c18fb504323412958c9fd255f0d0c1a2898b0022264a956c5110d3a186a704c67b1c11005e3f4924b002e4a3a955cab1071d21de5a78b1b191221da954c61d0c421a9c6b352a7868a0262952c3df25470f6c0e0816ca5432bfc5828e33160d4a7e5a18cf3162d4a765758af11c662bca51ed22714794a3e3f4839110d24a3c02452979076497430f527785ae1f6a86ccb2715e2355c5614a3d818a28f435490d9252e1fa42cc9276a5370f7c1ee82f50559) (ReplayFast.packedGroup 6 0x67c30486070a720314382875b05e63864357877d064612dc90a91a68647067c30580c5096642d403884710ee60d245f642f3851e067c36486cb18710a3e0cf83230ca6237c37182f3051e1264249867b0c4a031425187430e163f5c35386a9003e431c3e290d50e82203c1849164a18f431c5a48b2f16a62d844758b1ea18f42045968b2b16262c9c0058b289faf0bcc0cf83230ca61abc25180c50a720a3c01286e31fae0b2c38588df0c0e18943a18c5b05d20ca43b18db124613f5e46f860b1df92fa620d8be886471b8c179819f0c4a128c3a183230d9b476c91d90c722c61fba191c7430946067c312869f0dc614e432a807b0d9a1b2c147918f05e619ec06291db1fae0c8c3ae923d064a43dc23c43238e8640143b192411f260c8c1c9847a9faf067c29c865500f6182c0628efd86821dca179c28f0932067c30485390c4a128c3a18b87173e00e49398799231e007c35486e305e6272463d84a30e861d7490542f38d5219ec31282b911be46a441082f313e11b8e259828e88e30d1c15a83f8851f067c03883410c0e3bba0cfc4710b3e125430d8471092a126474c828f018a3f5c371819e9dc7211423c8a1d10691b8e2cf92a9004621141d68ee2833f3f5c238849509323a6414780c5235a028404e86b1235a12542cf8023096202842bf8621109e3bf4771819f0ffa1b8a8d6d18f234f00943b0875b04ca420c8e7518f8d3a1a8400f516da3be2d127ffc3f1060211d2771c88b1df9123e1a08dfc851f11c424a859f0c3611c424a859f00463f5c14786210546478a164d1db1a523c2a147cfd708e2126424a80c51d32123c2cf849505461a9c00f80250046188477e80750592067c7ff828f0932124c8b68762851f0a3c19391b2891f11c424a8fd709323a640628025004612542cf86211dfa01d4164819f05463ffc33d84a30e8612cc247875d132236c490c92bd1dc64ac2247c7430ce61d8c247801f051f0c9c239828f062945b63e28e9296e72dcc12543e587ca1faa8b2c30305d1431e5968735210140a62c38d469faf40a42384e998b3e0a8c4979273003d38ee71d882092332d3c5af8b1b168a2d649208f0f19e50f8e1a38e98835b431c30b9065125e19ec1f183f905720afc03d81ad12323f5c8fc4919937a263c01389b71a2a1e7c7c943e386920f8c04c89188a9b19ec63d861707e60d244de8027136e34542a650c78c420f9c3c15065868e486a7ebc1dd01b9094612883149e174904410448f8cf61a7424791a89a2b011c0249256955b05f41fc4a5186921faa2a6c54d1f2528c62af85630e81273e37f806e88e301c42388ef48db30d1c2b244718b3216843f48071018a48742388989155911c623880711df61f9423885990e161c8c29a875b09a2487403880c50e86185436c86730b0a273c4c8919d12b62a94518817d14a2187a552cb1b16b23c245a24a318b0a46744ad89910fd21f945188a518cf61e1c44c4a31a31e46bc1208dc10f0e46824e7c7e90fca46b4919916c8db31c2c3f487e5108a20dc41a86a71e161f2a30ac5a10fd22ab22b2c0990136025c91144718b421fa40628aad0db21d74038859908e248742f491ad096e01e42f78fd70e16168406289890c2a469c050869d0656159451848a59a2a286a36cc5a10fd2031455680710e1611c42cc8fd7243a17a48d68599243a01c426880c50ec647d434e89cf231d11c62d087e9018a2ab44529165243e166425b8535243a1c2c2d087e900e2031425187431312185483291ad234e1a7436d86d90aca07ec23883f114a21fbc4e68c4d24e22a945958af51aae2b1a552c787154941962cc85850e86476c3f789cd189a0af44c890650f3a2cb439a8e2ca0cb1fbc4e58c4310424684342878716951cd62458b2c8acb41943f487e50c3e15941f38734a0cb1fa43f287330ac608841f3861e8c2b1fa43f291cb0c2a086c86391ae8c2b1fa43f2906507f2088430a87331075459638585a10fd203148b28aad0b32487403891ad096e14d4268876323ea1a7436c8847231d459690f85a10b32161425187432406166490f921d0b0a01c425187431312476c3f789cd13a6313469282bd22ca48ac5948b2d15422c4a915c7ef139a31347168a3509160df45508b16a3ff47fc01351f58fd21f948fa521fa11e01c271ac07b081e38d290dc2c107f1483e19d840d2355229645280710b320cec77748a5984e22928ffcaa1135547d600e8251235d477e31d8b2aa39705f43549296a39318541fc51ad82fa1a8430f506587ce0aec94b91ad20c9470618782c4a34f1c2c38291f3234d46be8ef801ca34f49fc9449222a0cb1aa400e48a58e1601c406288a5127e12dc03b9064a2db007415d825d0441419619d840d0ad641928b1c9cd189a1e1c15e50559312026c63dc77d24e61f3a452c33b0a62105438583f1195a31ec0bf87c705720ad48fb46af81421aba3fcc2630711054e93e8bf880e301c43828153114a166432c8d630fd61fe42e480d122c522960a98071184e2292802d20f166528f62cc925122ee359c1f4c09f23a1054e0388a3d0e0a1d840a9859925660fa40a94df9a4e624bc6fc415380e21d6c3858705147a03143918c2724ea054a75bc8fd08021b0a0a9c53500ee4874613870502a63adc90e81530eb61c2c3a183b906ee49442c285a1021e324c2db8bf3022a)) (q (ReplayFast.packedGroup 6 0x1bd416887430c2a10bc46b8c470fd2167c2d08ed5008e3f9e117871291af272c6218a77155e2d545908b630f3e062446b46159396310c4118615065e3fd2623c2d10356053c3b1885d1396329c62189cd199231dc37a8743085e311c4108ff507520cbc2008e0d121618941cc882d0e26088c117828b06c629641c780df023a04542e69003157d311e21789cd18ee099c37a867b103e475c7f38e0d121618941c987130c36187411782390a16311c52c4fe7950e293c5798fe715d5242e664890a90bb099c3a18aff0fde2c2c583879f1516294c4e989cb17c2310c41188210392131467986970e561bac17c885c9fcf1a5c46b4c4782ea01ea30ac9cb1886208c7fa8fe7197610042a1414f835619cc0a7874322ba45941c987ef24820b444e689d31396311c63b890917c2310c2179239246e3c2c19784011c1a19ec31291af0fca167c389822f0c2946be168861b0c3a05741ef829f235e1c4c8d680d51bb946be117828b05223edc18a81d501aa0a342868a58a2cb49043a187f11396310c411842f13a62f844e68cc918ee3e4c33d82d1247248dc7068c050c4a088c38987e5235a3f0e7e18ddca26b1bd47134b7d87420a322bdc86512a215ea485cb7d1809150e48589f107b6150c41148d7898a274c5f08c4719e61cac218843311ad449e10c8e9aa1db100419783daa1a70eac55c50098a5a4ad27aec39707362ae20e5c247039515ee27484eb0a4615ea708c699105121de2cc864f10ed35de8688cac9aa749044114cad868244d261cd0b51a7130a659086cd962618ec58b441b9872479a20cc4c5164105060a08810835710640d5908f11be106c21d87e70d9a46ba309c653224d153622790d2883306ac03887130ec608e446f908e85930d246a941ad883208f446f41ab80e21d0c16486f50c2615340d5882d136e16846148039035a341c0ef9128905b167c8eb454d8a9a00e40d68d0703be3fda309c6f5068e26241608e110a1614443bf823300f61f3c0bb8d0720c915362a6859f0b4226f22a6d1d7185226f20d5c2c90dea01c43a181ab06761c4c11a8ce10b3e16848769055004e1fbc28586190f3e272c20a8c43195a10bc41141ab85921bd43a181ab007231ec28981ad085e341c0ef801d105906b601c8c7b0a26185c30986090a1641940d6854c835735dc16486f500e2272c6218ff30356167c2d090550a2218647ae82c120ca1dfc68387ce9ebb167c2d090550a221fa404c8047131e009c3e7879f0efe208c4e8842f1da906ae03882c91fe6272c62186f523ae30a482a81ab0a16144416082330efe43c403d87cf1a0e4022614c34902fe46cc5ea86231852341c285851100f6459400d41ab80e2475c04d809920aa263c01387cf0a161e7c3bf88230572274421790f100f6278414981b103563d728ebc51309421df42b08c7a9c23262416082210a221dfc18887ce85930b244c84d238b3e16844db42c98e86384416491db0fce1f9492091ad236610bc69151ad8df21bdc4c789ab132a2a840134e11a4821d0c16491ad085e384441142c98cf60b228d6c3412359472e2cf861d0c3605dc283807aa35b476c3b18743239646b411791df07f20fc40bf817707f601ec949859f23ae47828efc2c5061e1faa8ebc5070c3618941f651cb8ec601c411c8712a36705fc5ea877307e6188c85a89e1036214cc33c51af8df21bdc3f3915b833e456a5d7c43b175d46b60388712a3531c4c147c9d1051e08fa8d3c3b721f945960ed91649fef006c7fb519f8b3e168404b5165835e03728b1c58710e14556804867893c319444f04e2b9c5608fa843c43b22a9410632785c69ffb101c4064eef8b8e173408485f09b3f1dcc85a4c398a1a026a371c50d003d1b360bf83f28d9701e46cf42e1a10e1fac389859f046a26f2147c2e707e9067e37b86f9008d03165a98a8916b501c6168875b05c20a3c062883710820314168828f05c245bc41d925d0f8620dc732819f0c4a128c3a186cb00e212cc42386cc8d9714e470d8537184e16643118eef02fa0d1c91445378b3e007c0be862286472c8c5a68d5116c90b86147819f018a1c141708599216a12cc03883230c221b8c15c86ca8647067c17082d1096601c42cc8705216a0a3c311920502fe1b6477742e185a21d74382819f0a7218942518743096e167c8eb8db120810b461708f5b05a10b860cf8539051e0c8c61c80710b3e12541688023018a188c0d2818100f619e404f81cd109e14dc3fe847705ca11ea168c2d1244e30e40388023033e0b4432f84950b3e0a3c3118181013a027c46f80250e161c1429c8c5b0ec631ec1948ffc85a330e403884950b3e008c191828f033e14e40628623034a060403d8679013e02740e682d122c62e7c17082dd108e11e28b1c7cb10750b4661c8071092a167c14786230046067c0d28181013a027c29c807b0646009438587050c4a128c3a1876318f60b2c8ed82d10652431e17483fb07d93f5e3f4860f0ee53bf6593857516253946423886a98731c2c3828323033e14e48eb872297db470c8cf46e38c4611c43b9834923ed0c8e2cc83228d9742d43c186111df91b26170878285e743441fa428f851e3d6c17946079bc61314728449995fe2c1458088eb160d0bce0cf8539018a0a3c17981130dc619e40d881ab00ea1d84771432389663bd403842f3851e) (ReplayFast.packedGroup 6 0x27344e98c7717c248dc61492830fce425a516d28503e20b2c3e5830706220c3404e82d10e8648c431290b504723c7c5b18b5516962c8491b8575098a267c5f082ab13a613ac3fb804d14593c7e11c8743218d0b2e0f8928505a21d0c2ae82cb0fde27344e98c7717c248dc61492830fca1f9c38391ad0c46033c78f90de8597028404f81f105a21d0c91887ef13a62f8416592369cd3418c36590f29b7743cc7f9899385be2e7a0f8c0c505a21d8c3a187ef1396329c4e98be1250a1f043df879909a6235c0f88b5517ce2c845b6845922b24a020f8c2d1018a1efc3e087632236134c46b87430fde273463b86f513261c4c11780970b4205ec30e8625018a112c168876325121bd440683fb1b761c4c11782911f6a11cc28581f100f5264e7348992a237166488d928984723fca942ce6d018937ae3f38dea98531cd461489d7150a48ea941c7130476437a922c6f52489464692a91910131264e00e801b209a264a93dd0b51fe60b7c3bf42cb85a2189485a87430ec608e419487ef139a31dc40683fb1fe61c4c16582e8a47320dc1899238a4f31efc7795275875245641c45267889248e2932c32908e5498e5988d4d15f529865308bc3020e17c292fc455012e39262d08e48a4b708f485a8eeea4af14cc31152479fa210047cd505f8672417a69ccd391786075c8e842cb8df20b2a922c77f13921c4a6cfc3491b3d48f654f9165151d367e3058d9ea47745b45ae4d7da48a007c6be523988b22f9a91acf07013148c62cc861d23a2173274cc7010a263a62917c44b0d5220e246bc59f11ad48ae17890028b4f1e8c3e985a71719486615c9219173e26da90fc5871f1521ee43d8928a4372ba41cc8abaa4330ae41644f8b9e823e2a90ac17f0135421e1209086a417041c50452038aba1f3a4bdc06d12f6192a874c59f0b4243a20d4c2c10441069e0d381a906e947e61d4843b071d47de5bc9028a2e32ccc1278ace9f733ee48b88854a3eb113c1fc51e7868e0fda185c30b07e5478e19788ee9b1b186c6c6861ea3bf037c6c2508ba1162732378c01f0de1475e582832f15e146ce3428b16a35f02b405486c6a1330d0c84c5165815a029c26284eaa24f43444ec511ba16a30e430d850b0f8e2f0a879c0250e02446a877cb051c1a2bc2115c22b056e0ba283ec3c103f611f24c9c98b1c1a264a828c50b131141364e2863b13813c1e3818f069f8726241f18f118a164342724c3492365382e85a90f284630adc1184de584ca0e3a623d0d108760d044ec4bb38036413220ec9d91dae10724a6c7d910311c7638e85d48af32224362894d0af127661f983f102ee234246bc70113b1234615c807a8987102483e43238c8a27dc40641e5822a31aa0d5c95b16a9057e891838a829f0e6c56340c5818a053c1688bb3109a057c37a81ab0e26124462391fc82bf053c4fe80c5029e2d945ab8b5f0f362ecc4268b4d16d229ec51d8ab30e862bf40d58b1123fa0cbc1338b230aea1fbc4e689d313aa24244da8be11c3a1e2419192771bca10e426182ed063a23c44798889174e0ffc0af81e507ba072436244fb82062f0a248c49111ad03160a782d10356031437a871311a2311c58689c709f609a2468c2d1029e031437a871303562344623c22f04723ed446f8b778a1646fa468c2d1029e031437a871303561d0c4e384fb13a21e0c28591bf0c4a237c32c82cd0fde4af491689cd139627541348c4d194e38745098ae9160a46e42d78d450d0a22bc07882f089f7108c46b449185ce1bd411a87d90497142c7da40c58356053c3a185f3248212445a98b61161a2d6c3738bb3109a2d245bb8267163e15d462389f113de27cc4cd89a5136a03146ba87890fb649dc25f84c305da0c7447888d11a76092c27d82a90eed311e5d9884d231a3c2a5bbc491029e27f40d592168923053c24889fd86720e84211837311af08f446f8818892312440a781ab1c16354c785842f0cf62ecc16888d71032109c212905113fa0a2c865871325261f947e149fd9f6e35ec30e87e91d05235e5d9865d11be203c11c83290e260ba437c8ddd235a0b2c0508e6e892306ac0a787431a522ecc42692b1257a09a48538b04829f0b440a78b6b16ca1d8c46b8e6b0921235e0a78b6b03562c445b28b6916ae29ec51d8ab305a21d0c57e8991065e1bd45ba89cd13a6272c63b890917c21e4c70687911b7620b44fe88d70f321e8c3d0877f053e496c87681c1031e2ea246bcca716462d5c7248ce916d90ab632286431aa9053e16888d716ee39ac0a78b77163e2d4c5b0879f03561d0c1d484c5188e27c44f78c59133631dc4848cf30e561bac12082ad085e0e3c08a8b6c988f053c5bb8b5305a22d9c0d58b0d16c21e7c46b8aab14e628cc4118189205a1bd43c987910e262e9c1178239030e43bc7da4b778356053c586801115f20e840a781ab161a004457c833911ae1bd4168882d02a608f411a8fb5137a142c03d80ff1e21235e0a791da855b2c345b38b61155628cc8ed8af910a61e4c3b286f5120e43b4296818f053e1dfc3c188850a2223b43e782eb0559053e0a782d10e861d8c73587ef1396310c11d83a305a2354c21787130dee1be493e8ddc90bb0474023415386721c4c1bb86f70df2054a30ac59916ed01ce03989f0858f3a6c893825d058d053e3a187ef0356053c3b1885d04ce)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1448f8c771a4736bc6cc41a1968e1cd48d081a115910b1e065838107722e2c62b8d23058d275e1dc8b8b13ae2cca807cbf91e13117c734c23b2141275e5948b2d0f3e2c9c342882113e2275c5894c57846a34c2552c7930c761a1445588c72455275e3cf874725890e0606584ff108a213c1c083cd96aa2cc45b18b6b234a161c7cb4381819613fc422884f07022bcc5768af115fa2bdc57585871e110e0606584ff109e21141c092cf024a39a41e68b0525764b3458543cd954a275c5a18b5123460f3458c4aa598ae032c55286f5033a3adc3cf8f8f0c4a418c387822f20993e3e19785871c1a419c4f191d91af20624742891f1446298c54d902d17821ba437588569d6f10041978a2f14de1cd458e8e0d1d6e278a552c32f0b0e49045528787201d39a694e8b1098af2c045948b2716662cb49538b130d0a161433b4381819613fc422884f07022bb45788afd15723fd431d868503410e0606584ff108a213c1c08b0716022c1495d91b916222c2c55d86851a961e7c62b4381819613fc422884f075a09a487492a7253a3e3c37a8e690fd606741a18a59070200cc231829a9f1f45b419792411f1e403a8b6c9d710da2b127c7c587065e3e3c436878722d921b64368e0ca01f2d1c5178a6f0e6a46848074f8f95863e3c563529da53a47ea953c40116522c9c5998b2d0d0a1e7c41089ef18ee47c470686f51cd21fac0ce834320994a7637a8b4d16662bf431d8e0d13c63a147a691929f1f1a147c7521f9ace1c326d6d21f0dea1c34387921d1b593ade7428f691d6e365a90fc6f50e1a1c3c90e8239045e3ed28f5c3391c4e01942d0859f23d61c3a7b4c4c50b0e23ec62c891f06c640a42ed86e90dd603a40e38f68937721bc4dd501b8dea1c3c386900da43a3d5693989c90f053ade111901a9d1f1fac10a870e9cff213c27f4dbb909e179c7aa492596d6469490f41a1924a35e2087c3390b42167c80692b51cfd033e06781a1021d366619687e117b60dd20f8c0230b424a7431140cb81963d6c0f849b984d22c1a065c1f1257e032c4dc8af301962d5c58381f11a6b1d8400849b981962d545a88d35209125762178d98819707c495f80ca91fb26cc3ed42c793221bd4734895c819707c43b082d101960b1c2cc9245239e47f437a8dbb255e1faa163c1f10ec2032c90880cb03e21d8496781f113721d844278bff1d6e0eb41688743245a161c74788fd15fe13146b982c7161123f6200801124022c8c57388fd159d3a3e1978b1115fe1e7c2628e8e9d6f2c2c5968ae1163a3adc56449b983e20eb43b082d10e862bf457b8ff515da2bac26285871d1e35cc16392b0905b26e427542c78dea1c4c41682c713a21e0c3bf85110f9e110c13d92a7071122fe45f8cf29d1f0cb43ef8e8f085e3db48d652cfa3fa09a49658b0525764b363428498a5974af45b252c996c61e7c5b5526f813e49ba931d26315994b1e11e916b0e254b061dc8e7c89f749043cd8b5e8197032c0f883a705a21d840a98599220e42d42e385e509f60f5419c83a717f216dc09141538e0e054a2dbc339013a111413285b6a48b166432785e10b8d40ae11a902aa45f1d841d3922e9bd737ac88351ed803a47b2065c0cb257e07c2917c33905a21bd471381530b42167c8f5c23523d51eae3d58724819734d40f8874301962d8c5988b2116d62d7491b8587098a267c4a585db022a3722065cd3503e21d84168874323f648bc06589698f0e2c6a065d22f074e490419c87930f0e1e440a98b09145629ac5518adf165608d42c384c500c22fe408a85db12ca25a462c8be113e2091467988230fbe1ba4065902ca45f49041d38b59236e2c748ca8de30dce4b044cc842f245d24664c892450f0e24626e4cc0f192609042178dc90871246648c87dd154949168db91a1113134d696181f0812b0cf404a430f8dea1c4c416823d046a3ed42889245061e34d404c52458f9e4912962c99b18b22c9c3428b84a5871bd43b082d11c4e16842cf8713058e08d40238c0ea583324c08a91aca57f21144354eb7865e3ada5ffc5e717fd4ad6108804899f3131467c52918672448c92552858b32193c2f080710b8d48be747896ca38b04546498afaa35b223c2ed824112c20e24196896c9b1b027c03b86510a06363288dcf1f245d0b862628d7283e307c45b082e116b6446c8e2503f8c3640fc3114fe784720ba25cec32f1ae50b8616881f105c21d8c37a8713251208bc46f90f3137a3ed42d0850b23590b8616881f116c203143a18b6725221fa42cc85a1165e3f9c57192850f321efc3e08ff718522d2431d82e117393f9e0f892910b3e16844de86f505a23f9a5cecb0d16a62aac5398a3315f2214c19789e31d0a266c8008d971782361412286e90f2614ac5ce5291818a07c416892850f7e1f049488ff6a5671ba442d52918dea36ec948460d91be18348ba52a184661c4a516cb51236e2d645168af6a53b157428b5297960e2c2c57f890d16110e8e11d83a2a5072c048dc85aea503115c41d4181813e008c28681810c4546b640c861d05ce068c03d41f183e2446e91380c4a18f0e940914f1f813e02743e54e6f960e2c2c57f8aa1161130a64238db283e3031472881f081cf2784073861a945b1b9c8f142cb81aa39bc31185330c3907c63b181f1250a0b44062874305961f2c1888a2d0fde) (ReplayFast.packedGroup 6 0x258c57e879f104227c44f789f518ee38747ad8c591d0a2bb457d89971549258e1638af70d4e1aa44228e611fa220d43e08af51eb6450a492cc7112331d0c96189192339248e4f8890f98b222ba480cc4d18ee348c4b6487f868a048a429c23b20951abe1888834825f1bd41d3922f23d500e6097867b06fa2cbc5a98b0d0b0e00e4350869d0d3e3fdc5b48b610f3e004441089a313e204544b1463d92c23cba01cc37d161a2d4c597812f10fe1b943738b5b10a61abc062863d007231ec6808b7690a72d242c38b0d146619ec1a5922716ce18ec429871f121e278a43fc37d22811f8e1d7914886fb04bc33d837d0d3e1f8c43f8b0716022c44585879f104227c462c902915fd21fe372869f0d3a1a8433d8f5b10fe2d5c5aa8b5100221e1c5a78c7b243a1d84386487f90fe213c642801090ff0d2c7ad84990dce2dac8948b5f08022c8c81489611992213c3ef86e5069649cc90e870d0ec22ffc90047e3825e0df434f867b10fe1f8c5948587160e10045ab832f11de27747a089ef153e289c5338b511f1620342618793104a14b43d28f7890ff04bc1be869d0d4219ec43f8b011f3646e457f84c522060cb41d6844307160e2408a8257235a1d3c569487f825e0df41a5869f093219ec19785871aba13148ca887f164512664278c8524590df609784991eb624045948b43160e1f7433d837d16aa1c7c70689e316323a1462c8a3509aa1752480c7df0cf6248c7ad890114a6284c5808b0516224aec6d388210f3e2c2a480c7dd12461b9c1a582691202386437586e90fbe1b9433d8925024a1d84703929d1b5a394e79c8b469c0f1f745b58f9716c536b61a5929d0c763e3c3cf8eb6924b0d2c13483c3124a2d140ce90e90fd60d0c7038513138124961a582690ec2249451b8a7716d62d8c9648acd0cee20844f88da71d0a316431c9271115e00c408b8f44924b0d2c94e863b10da3e3c3cf8ac8920319ec5938b33165a1e7c41089ef18ee2402491c67b0d4e1aa47ad884512461b9c4928449106a1f045ac923b168a23ac58d49258036007c378801d17ce413401388eb100d248e8d88c170a85243e7428c590f92175224cc49916522c1c5a1890f0fc73d6c5aa4499825e19ec3f18f5b16164aec24c47e392461f8c33d8f5b0b0e24944878b4710fe2d32492d2c91249248e3f1867b16022cb45938b330f3e20844f78c771eb6240649189010d61248e598840123e21bd401c4901966619ec596879f104227bc63b81df03ba3d6c5938b0106962cc49168401101a0ec48f8838b0c4a3a648ac47e38d521a9c3f18b0b1f36211422488350f823d6c5848787161d1f8e35386a9124619ec3f18f5b108a24045a38b4b0de2112441a87c1192924062c383c5108a243c9338b8b106a1d0c3cc84191ca51f8e35486a70cf63d6c19788450b0e1f8c9338835156225b44b09003075a3a823f1c587065e10044b687e312c224048018115121e2b0c37886c313462b6a491c8450a86112441a87c11eb63ae248fcd4d159d243e2c388ac91ef111c14645438036007c2a148078036007c00e89948c27305c5634543803a27121e5c761100d0b4e2c884c71ab904be16380cb16a604bc3738b5b069636b2097c9230c260b1c4918b0d065e2cbc2c38b5316ce23bc3f1891f13ba23dc48791db0dea39445b489f1161a10041978a73155628cc1a585f310a6130c0c485430c863de4816843305b20b4c1e5812e92470b1c5a980cb239e1b9c80d8b5a8c7b2d245398a3316ce18ec20086eb0dd20cbc2c3880d10da278c4f38e851c3a28d431e8bc10946215438a88c11246088c96785231ed200c28e7c2c722832cbc8a08b0c8c7b03c431e85aea2832d242c38b53115a2d9c5b0922716d2463443fc79f1f151ec63d8887ea21f1d6c8e750318f2640c2616c81d23b1061601081848e0b212461641538e0a054a36cc3490db143e63ab910e9db3077c76c50c18b1243e240ac3452281105e20b88149857358c6154d099a123a244084f578f72210c41986fb0d4620d40ef8d0711a93afe7ab8ebe9973166492d47c980861f220c2d0c10309174e34b85d28993132465c41538de6054a93dc3a125211b663f386d89fff10f47ff4cc18eae330276cc09d1db100261a5800884931bac12452758dea49ea92cc44524e928f62e28a3ca2f71b9c8bd4d938c4e364a7d1cc2b1f45482e2f1920aa46b1f0491a4c298d4a30a227dc71709f545e6197925883eb1a940fa503d875245e2782c6f91e093f8e2cc8fe29b170e5c6c54815867240f2232c46510294a8637c92a0a3d30e848f450e1867a43820b0c0a102c140d62e29034a017125480552d1974e35545c6824910a922b6197863b115a3832967c5871a961af4363868703d54b36295803084931e8c1248726a58b1e845c652af8d0a3ac2953c0bb253548ae37a84910e1d0b1e915884b058d48ae06584fea2db45b43a7874715c145b658e874915a90e0664a8b46858f032c1c082c7201f213c63842c781960e041dc8c5717160b1c5aa8b4b16d64694964882113e231643ea811509fe0ce48078c92858f032c1c089d707722e2c62b82c7034243f46d78b43168e2c5c3a389190dea44d40ce859f138143f619c879924821bd489a8c090b3e43f425b910683430ee44eb8b8b021e44d492081a1192a36be2c3863b1af2419c4f889ef0dca)) (q (ReplayFast.packedGroup 6 0x19e60bf8e1b17a915961308d2285931b2c33c82c503620b22163c565058e050c7a28f690eb6050c69182111a593da67a283472312050a7b0c2b507ed3d1652982c78aca0b1a70dd2571c350b1e1638143087e22443ad81429d43167c2d08a5491233adc4488bf10e752956024804b0e790b1e0a18efb1c9215941638a551d412e462668b9094ab0284365875b1a462954387870d042214e4162915494ab1eec7838f85099a2952750cea102863bec72482c71d8f1d6c387870d1e72124c29c86d9009643447634ea182863bec3ad8f16990f212c64342c78aca3a841634f41962e2c748538b1a9d43050c3ad8d230ab23a822b2c6f302850b1e0a185650b3e2f543ad82c68acb2f540a1861b1e823d1436c91890ac93d1624d875b1e713d065ea814320c643c420783e30092012c3ad873c9e2f392472d8979003e00740258f169e731cf439c83110f993cbe78387bd00393c5e89d927e955b1e74595427d84fa2d3212fc73b04be086455690b89e131d0493f821915593b8e1d88ef69d6f1cf45588738858f1bcc26782c70e1d15662ae85590e713a865ea861b0b3e4ad46964d238e76158439e42c7a56a1cf20a1c3cd02861a7c69182c69cc3188c0bf83eb11c61faa691c45102252eb61d88d509223006c488492d8dee1be404c48e38dee1be404d46738692238a1bec2bf17590c3e46e83f883432f5415d82b1239602620a1c3cd0fda050c1be82c70d3a1a8418781a084971bd487b841f0495050e1e681430d3a1a84339477383f206ca339c84f103610ec1d686d108f62574181828c8c331bd4902414388760f3430c843b1a4619cc5ea8341075a399c0a1895d194a167c04b821923011c7690289e08c3327840a08e491fae399a0a1c59f09a22f541e6814302ee18642a9871d246615f403d84b725411c763f4924b251e0ecc46e45538b3e479473041438fd22f541e6861f0ee60fe48e082bb0426086400e871d1a5a25742a98123028624b2733c06f0682396437b915a9cc3011c9474e5b8a6e05f47249065012d14de04e809f0a6d394e11e83789bf30f1c7564141909205026e1c441106d37065158a6b15462ea2037c6f900dd0c2e18583f69b5f0fec63a4a49868e29226d6c5010095357e8b68b5115ba1d5458c4d5b8c46370c30e4d51868211346af4bbf903214ec86649d98a0e43323e3cedd11bd1406249870c891f011c024838c879b123c1dc87ed002e0cec20683751df208f412683cd108a4b042208ee3029640e21e6c48f07721fb400b833b081a0dd477c823d046a3d6c2808eb91eb61fb400b848f1df208d411e83b9067610341ba8501079a037c1c0863b1b0a254c62191fb0d0a3c2a280c0df081a0cec28089d900f61f1c217843f087a06bc6a88be722521bc42a1863b0d0a20945df8d849aa314448f28620891f1fb400b848f1aa2211488d8441106a20dc3538ab1075a42da247cd511eb61fb400b81ab1ab6257c5938b2d16562b5c59987490d0a3704120843b091d356e7ad8d511ab62d1c7ad8c951695356e4c8858724821a1441089f113de3a1462c8c77194235ac6a38b210c7647c46178d8506a6369a6a8c7ed1a46005a280d0510dea142c28091e518f5348e37a843b06820eb431e819d194a3f0c0234d0188a242625e7c587179d246648c8b4699a31be437b920683531bd419d82350351303e11e870e936f24fc4db4b77920227ba280c6f50a1649cc63d8df91a021404311817f20a9001e19d8415000e0dd411e810500f506b637a81ad154b1c4c038870e95231d1c6a84a53a3ca39624fec3311e8d246648c8b4a93af21a418f8e5a92c71dcc162495d86820e2243dc05510f600c24adc4c51ccd24663c38b450dea243c93c89190de124960f486c09233115448c490f921e0d240bf8cd0923305f4832809d0d52497c29bc5130a6d243e3e082bf246a1c0428987848fab243c4c2471d86820e2c6ad83908d5f20843cc8f068c7b1c04834430f8772213c40d833922460e243688f6105190686163869f0cf62bcc5768afd1fea20844f88c5920522baa01cc76100c9005e01c81a1165e2d4c57c8b490b0e005c5b480c5231a18f437286e716b60c3c5b3863b0162419c4b0871d104118f60d0801700722be48c68b4913fa2cbc2c38b5316ce18ec1d089010c79005e0d0803915f22d4c35786e50dce2d6c22383390742389c0ce80370b3e005c5f9810e8163313405846af965e2d249138b670c76161c5a98c1f0742045448089611e2e176a187c49124560b4438941a180720b1c33d8f5b124a06845a18b2916aa1abc5ab87d5189a28d4251830f12b51f564b089ef115e257441246af9eb6258c5aa41a1807224940d08f5b0dca0b1c33d86e70d5e24645a58b6b16ba4b2441089f118b22a443ea86b1022a077c6494919807224943578918932f08f48d349259eb60b1c33d8af315da2bc457d8af70c7623ac57541a1858e24945a18b2915e63d6c5aa896316ae2d440d092c32091258e35386a9108a246c2248b51222a20d2492c9631eb61abc163867b12322d2c5b58b63259220844f88c5913361f5408a8c93181e09043938749124a3c24572491993ae3d6c163867b0b0e265c729891903433d6c1dc81a121fa36ba4ebcf5b1232275a4cbd19916c91abe16386a70d5221141dc844721061abc1464963858e19ec5748af115ee) (ReplayFast.packedGroup 6 0x1f8a12fc7511631002e086800b04be0b447ee84b3096a45dc49f817700f6481c119c2331a61097e5e181130d3e16642e385f101fa0434037825f07d635a212fc59900de044c34f810d0d4e134c229825e87d71aa43538a5107d6246a12fcbc30b32171c2f880fd013224b412f400b8d3e160408681130b32358c417806f0c2e128c7ee84b3127e26ac01389c1137a2654005898e8c2f16645e185c70be203f44ec8bbf1bb2026430b896291ab21046b143eba3fe201a12fc5990942185c28382f30562298403d410d821a0fac0868599178a1ee437d86a70d52281412f8a6d099e49fc03880d117850fae3dc916f0df63bcc87181f188962352086c6f30b321fac08681f107d6244430d86230cb6397438684b322b124463798559243d04360f883eb022616643a186f30eba1fac1968071021a189432d90b50cae196432782cd21c639b43cc87c31afa06d419c87130446476c3f789cd13a6275463b8cc9136a387486f8a37155e29dc5b18b4b16422d745728afb1b9a15d43c4839706c20d7434187db032e3df2086c0710b321bcc3f581f107d6044c30d861d01b234e49188bc30b8e20ec0b887331bb6025c283807b1222178c883810c922317c40a6913e8e7f34e441d4501907e358a0f8c1f104bf1bcc68b84b30e7d07c6089869f0d4e1aa412f867b07d61d0c0f886250cb21bcc4888501022619ec34f874303e2189432c83eb0de61a9c3e28911099e3a4a488c4b323b622443f789cd18ee437c65c871291232d8c5a58dd3164107c635386a904be07c4528801b004e26ac44886f31221224635386a9105622420f8c6f30f8a1a9c35483eb0b321fac69684cf03e249fa696c59909662f0c749849b24a107c606880d903e10fae1f586fb0f72243c4888ef322de115446a49118d4e1aa446a45178dfa2e4400f441b88a6367c04c43eb9a5a16646ad89110de601bc3ae87eb06920fac32c8bc90f86481c2cc87eb067601bc259801f08aa05f48d443eb8b321fac19d83491222488430d861d1786171c20d8beb02fa05dc1f5810d003e145c46a814d029601e450e84729bb30d1c4bf4d5b8b321a9c354825f0de61fac1a48d5b14a225fc9144d5b8de616643f5833b0692044c696875d0d3e1aa4353825f08a602646ad84b31786171c2f8814d02961b3c6e2c40f064a11ca4ecc81913b22efa6d9cdc50b8d356e85a86570c160ac41794d2d8b32345c37984b300de34b43f546d18dfa1b42696c34914a9323e86883f0978f2d6c5a28dd316351cfe35386a90e7d2ab63798fd4950323741c84a518d4e1aa400f48e78b321a9c3df85111de6188c3809214912f03f42e546158bca0efc30a8071100922466b191828fff42d45e141f18b324aa45e14113908a044c353886a822707c408987e71122211400d8449106a2ac46fe41f1912221142cc8a510d4e239c3ff4113912221142cc87eb03e200841a38113003a1a9c3ffc8330aba36d2089c845112207c42cc87eb042a0cf4010909f0892044c41a83070ffe2f1c38747ff9fbe04320f8c5990fd622444228a8101b22ab43ff86a7112e20cc32b81f08fff1664422889115021fac06c8aad01a2008c84f801b1ab6112434f8835060e2f1c3ff870d0b7e45da5e3c59900e217342e58fdb1bb12ab660b801b0d4e323a540c8910b322944353809b0a1a239c6da4a51a13e29424adc74912b529464488845257e111c1d68835178e4aaa4e7c447075a36e249bc84509fd224642286a91b651cfe2678eb68ce7096c1d891328acb2bfc585875515a5012602580490132295439f86fb0f990b1e311861b034a06020a0c2c702821aa44734501803648a20a0c1430eb6050212fc025003a133c3e28a8082830b1c0a086a70286097c280801b08a619cc379856484bf1bfc1a3801d23ba1f1412f4501858e050435381430de629542808eb68593114c86a414182820b1c0a1891105921d6c44842c982860b1c48880210b4205fc5ea801b0c461f0c2888503126e0b22488c4531cc922460a188910dfe0b1c00e87c31a46156441d82111a5a3982448c2c702861bcc52a86d11122399400f46d18f86133439c4141858e050c7ab88430d3e044c672814108a647745f3801f12210b1e0a186f3058d0f9604e80970692258a163c2c707ca05f40ef86d120ca467c72c47859bea2082368c2c707ca077c0be809d02861e144b187e90da11e1604f8025099e386a368c1430eb61b4236cc2dd05891b4616383e5028602740ef817d12c61b641a4809f1e72126c76382a287cb050c16383e50da21d6c2af86b08da3050c3ad869d11223adc797869d0f0a2ab21f2c1430eb60b1c0a1855f244622442b283e50fd247221f2c143139e050c163855f1122488c2b2867314a23adc02586b10936213c1f284790da21ffa1f2d0d10ca20f94310455f8abe158c39c4dada36e17524b1c96307f11e163de82bf0f0a19cc289804a955b1a848c7801b14a9294618383030e751596184830d0e750b1e0a186f302861d6c52881430aca0b1a529caad1659294652982c6923f247c59942c782860b1c52880250eb636b270dc347004a008404e843f0f9a3c226d6c4cf1e7129460a1875b058e050c7508f390cf236b229bcb1d0f3a2c6a163c143058e14dc0a0854d1cb63cba29bc1430eb60b1c0a081431c36050c750853714a2025a70dc8911e2d))) (q (q (ReplayFast.packedGroup 6 0x1f144e58ca71e4a12e43798e92891f002c8128eb8824f06e40938a9c88e32d0c3a58b1688d71bcc72a441b84da272c5ba4387887209045d84325963a397c6d6429d9dfa2cb212ed1f30e1909460c08b190ea22d42125c8df0c162fa20ebcb2d1626243459441b796862c9c8148b1682f736145934171858a1d620a5c45704ba0d0c1c841139e3e075a086c5290a461af2073cb0f23c62bea005c11301ce0c9408681b70196002c2cc814b013a1bd40b890b504661c3438784b3047226f4132881482e3418c30d861d0a1605c40bd807b046626f20a5c00b0dea49e400586f50226039c0868ff709a6276c125810d036e0c94065800b0226039c7fb87c118121bd42cc91910c39039e128800b036e0a743279063070e04342cc814b0196106c073817b0466025a20dc10d036e052c065800b0dea166414e864f172e14041c391d11412178c20d87c117ce3e6c7e890130e1e2e841cc82231a1a273220dc29d0b3206dc327861b02960e1c8e88a090bc60434280800b172e142c83186b50b4a17cc20d846b03021fbc4e689d313aa31dc6648d25197e48f4238801b003a3e6c7e89013004e1e4c7068399201111c637a919088d74a0448d441b8dea46445f3414b836e0a74005864f0b322e5c1c3890f0295075e0eb883a86b708f47f942c78c4a3bba14ec10d001606dc14e8325058e0d6c20d84d30b321bd472b89db22c1106e06585991236201c00d801d0de2007c0c08db5004e13143f787790aea3d3a163c1b7001604342cc8b970a220b1c32b84d10b0637521adc1b71cd90c9614e81b70016382c1928441081e396c1f188e713ad0c9632c8b9885a72224526429d836e002c12fc7c12501092e93590b4836f044c0db8b61022606dc58f869f169215d40868b530e8e002c6b4890f161a131417590dd16ce2aac5398a330cf616642d2825f09c6092c2518af9053a3bba12fc9351266349463b8ca704da261c52685dd0f4227b4362424b865e092c2ba871f0c8218fc3a384c509c61e4c53a424b8dd20b4a0dbc6a90d4e097c0db831f183d06de12f800b036e092c14ed0b50c123c6a125c00b121e1f04089869f0d521a9c2cc8eef170e49544ca833f020617242f8824b235506de33d81b704be3a4408a8c1e84bf1a7c0db81810fde275470e89cb194e274c5f089cd18ee1aa4353867b00160a7446a825f14a21bc47cd801b100e00745f384db118e0114051803b004e3a446a3888706b62e1212fc00b0f820bac34f81b7053a235435486a70cf604342f987ef139a274c63b89091a4a48f4192825f142e2c7458b8aeb15fe29344638401065e383445a86251d3249544ca86f5016e1dfc1f5c29f2549097e33d81b7001611243e083eb24ea097a1f5c4a3170e1fbc4e98d251396329c5f084c51d2209b46a384e3022a1f74394824107221f4c882425f8016043435384d311ae1a7c08987c10d52495412f435b8aea1e843ee85930d8a1e4c0dc92d0864b1fbc4ea8e1d1396329c4e98be11a4a29dc5a58b2116c62e142628e91144a15d43d084eb0d8a06e40968a9c836f044c34f810d0d521a9c33d800b0b32169458c8b4316a2246c6e987510aea0bac48787c10c4a1fbc46a8b07139a274c4e589d519762d544848d25194e387473a863f0f26221c36283251dde128c27184c1152a06ec0dc81b70bb2202c3f083dc864b289c54f8881124e2bcc30b832f095a1bd4271877f09820a7c54a81bb07b50c563a5874d0dea019456a429d8d521a9c48789d684bf02642cc8db3178509460058599226900ce1d2838a8017002c72880328343178c44141818e8a1d2c58e4033822600cc46a91da829b0ca47734033830200cc32b8659029a043400580cb216a08f49068cd10e1d06060198659021a002c0a680cb216a196c31285991cde478491f89e3197639b43f787f31e3e357c1c98239088e0ca414b8ab1030220c42ae903f07150536086800b006642d432b8659088239242078e6d06821d646bb901f0f960ad430885611402026a0a5c17d13ad00ce2cc800b0c36052c086800b0b32186c30e803311aa05349188f1f0e7d05362208bd502ee05f43719207068e00742818e348297497473640d58e8a097a019c00b0b32186c0508d67013a48c42cc800b0c3602846b381131dde2354224861d021a19e40d0892d1786171c386856f0ec605340a583271b8a11cc8e58beb240e3c14128400b82261a7c08686a709a61aa433d800b0c4a42d432b86590c1228048ed80d50066224206cd0f71ca500ce8ed859901b20b440198cfd21ee08f46ef92068067437c4f18cbb0fde1fcc6af8393065208e414e8e57229a00ca06cd1db0b32036465c8cfd241a481a06cd0df13c632ec3f787f30e86357c1c9870d04721f9c37c914d091d0356005860b216a1a9c06a91dd08e1035608686a709a6002c3048a010cb21aa4903841b0035002e089869f0b32002c1f58a3d0b9217c48bb84b50966043416884a3244e1aa4353858101b205d406a801b0fd601ec372870908920c948a982e90dc211248ed882b062a11ac233824102a201343f18b51163a46543a5835b0e511f8e3f18b4f16362d14644874516ea218427647e3a29e1d145ba879b1931185e579840116a9160690386f91d1d0fae2cc8df31786044c34f85990b8e17c407e9147244e04348ed920707d61bdc386876308ae) (ReplayFast.packedGroup 6 0xde00f91ec8017002c34f8e5080671e343c7888080331f14419400b8016092c95f40178936133a005c00b003202cc01980171de20064059824b001600cc00b80e703e100ce0598019059600cc01b810f0fca49e2087c5110f7e002c5cb86cb1f3100ce00582cb01660064073824b03e2111c41d8799069e032c37a841d03560da431d810f026e00cc31d8587016227343f78b7516e249b443689e315923a145ed8154826f2df41468fd1072604da087cf9b08362734626928301be055455d8d4d15d244d41d0810e82ab0eac08f81f30bd205521b4c6f108e21fbc4e68c77006643bc8eb8af10c4a202c831824f22b22fcc56141ab8b0e2d2c5878be716c61d145ba89cd13a631346648be1035600cc1b441ab8dd60914393872515ca090425c81ab24b10da657d832f0dea122c312906322b22fcc566927107320da46e7448b95f61d145f0826f14ee28dc8408bc10a563d1c2ba84c51d79107637a8b4316aa2d4405889cd04f22c621a7ca1b15262c9c5988b010a862ca45b78b2d0fde27344e98c77199224245f088c7149a09bc1a78aed006744d41d08033021d0d3e45a81b514b6286c2f9832f08023834312906322b22fcc55f83990976301442a816d04060f7a156c793055a40c20f8d16f0f721bec0f841aba0c638a446b40b38032039c12580b308a200dc72d89d681670064073824b08a20d0401b8ed7083a275c46f850b02fa187a00cc019244e476a00cd227069e00640d585730016457475c8587139a272c6268c7723c2122c5a2923b23e2437c6c283fb07420ce4059448b8dce1e1c2458a2d0742240200cc34f0496111c41d8f1f244e392400c800b1d7206ac294857383021fba294c24b1c92039c41d87cb11c6161c1208799139a274c626891917c20ff431d8a351b0a128c2948b590e8a2fb2294cc77238626fc406874306a6182c61743fd96ba2d8c3a291c280330d042238019216d0d3e005922701ce092c29483fd088e21ac73687c30c120d3c2458b47161615cc57b83a10cf22df22b9c13710da0e5c564856115c10d3e073824b10d639b43e1860907fa14a464a84d1069e111c0058686869f161c0da863b0be6437c4f189dd13ce3a1462c8cbb0e4238744558d850a021fcc3f787530d4e2b4c568834f115a17b456f8e85178246bc80386ef054a21542b988c1259d1a9e223906d04b62e043f491591f76126c81f46098c12275a268c01f09a10ff6294824b0016489c07385f31696111c4358e6d0f321f0c5f381b50c122c3c1fe8afb0d0f0e8433cc033021e36c21fecb6316ba29dc51b8aaf07fa0e641cb8acd0ac22b921fec32f0b0e1fcc85e89cd13a61bb43778c4d199224244da8d250cf217b431c82a501d216c41af836107fa01b44428929119e00c411485750ea21f6c18c82751f4a4062304c447068205f4304896304c23a0a152c85510b6355445c82a507fa1a0e0b683de8cf31fcc4e68c4d0bda275470e90171b2e215446092cf0a4a15d47a34529a44e14a2305c7110c16389230bc0df0745182e11a91e48c1305f422a83f28b070b7c162458184760eec1b94033867200ca2b0cb8104b6148c8a284ca8a47096c7b54033823e00ca280c043007e2862247c6f322d1114e3a8875315a90e1e2548ba881cf039c125800b21c6050a165c24b1c3d039e00592270a02039c00b890f23b5039e125825f01cd0af60328ae081cf002c12592270a020e1c0658453091e161c175809d01424a043cc8bfd15620c1c07382bd168e2c2c5ac82cb0dce1fbc3f988ad0e9a0e4c57b8c4915c10af65ba89cd189a31dc3c38b45057a2c2446381270a561e4c2c040e796ba2d8c5578a3714ee2d2c550874516ea274c07389b517c21a0c1378522891f097c0d544539662097c77643878ac2489c4878501070e06ac3a2874d16c6122c5ac8ae1091e27343f983931aa10e1e00592270a02243c229856105d61fbc4e68c4d18ee24641c3923b16ba2d6440681270f221e4c4fb85818d0e1a0c6e043878fde273463b81ab189a32842c383c9070e2a9c5b1848b137e20346c289f706a61e3485f43878b0e1fbc4e58ca713a62f843738c210f362a8413785870fde272c6538d6b139a313465089d317c226d47538523070e17622b0d227121e14a60058eb885970274050800b139628b4940845706722ac429483910b420b2a294c3390712431c1c845238d0e21945c68929259a420435b92771f8d140612590e289a71bcc86b424b8d521a9c125801d14a2006c02584d30016050c26dc75b0de63ada269c6a90d4e092c00e8a5100361bc400585431ad2489c5f389d71f3649ec2238fd11a2a04da268c01b003a452a235c03f1bad106e5858b75160d049e31d8587139a272c4ea8cbb189a329c70e8e751b0a3c948018d6b0d7a1b0429f81268497092c37a824b121e1f0435486a724aa49ac879819d0131092e005824b02862114810424b801611ac20d80170496476a247c587189a31dc4df8d85101a037c1fd835322fa2dc2073c7ef13a6272c5f08ca720060e1c07386e7229d039e08a8587183e1e1c0734387822a1e1c1c38b548497210422484130496205a20dc46b001619ec20d922709a6123c58e8b510e9647da247c78723c1106e5958b2d16522dbc589879b098a106a235d02523b6123c3e2867b09a21fbc3a1846a89a72d6491d8bc689a3)) (q (ReplayFast.packedGroup 6 0x67c01d809697ab1e647c24bd18ec2361a19fc33d067e025a082c105074a0dd25e3c6811b1d03fe07f80968d4b1a8c3524bbf8bce19325dac1150ff92ece41b883517633c7c5d4c56308352e664258c84972f19e41b9472388ee11f4182832a8d931bd44098811036201ec17386c90e452e164088bf70a72028a352c6a500350d261a4809696fb0ebc89e4b6f804a1bfc27a4a498dea2924670870d069212cc04b40f7827a04fc05c80f684bb348c12e873c94eb009401092b51b510f461e889c716990f465918c1508262c442118afd065e3d6c5a0867d0c4e1ad42c485a5109632141e88b571ee62584626896b137e16b42fe8b5f094613bc05143d18eb63e441e84a6d8fca1dfc2ae878294c30ea46524a5d889a337252ac5e51b7905560a181550c4e2d024acc9591ee529465c990fa945b40142ec92411821289e4a985ae9433333c1f94a058f3e3d4a500c5e1136e172482b81018202025a169c68b05a527b68318bd5012d08361069002836f316474286b7036e0b2c94649db96662c9c592829d053127660d381fc93af32ac8de40e38b1236942d68f3501da038c74a49c58582479a4e1c7b50862208a4e0c6e91f6126f67378b0c936f3fe488849ab8e1e1c3411e84b500f526a6567879d158d267621189fa932b44843be89790a0a006a4c9c55f1d6d263e3dd87bd0035263621f801a93170a4423e497f80f619c4194907c8b431cec69187cc8b3f16842cf809692eb212c63846a98f3a2d8204cd1232231025e04b809881370ed478990f70d51026604d80990035173e2f885ce92af14bc3be493fa1a210fc23c492d965e18c459e4925a05a38445c6478596ce1e145b4488b88ee11ec44592b692370b741954919854624bc20d490f9e6e301c7a1490d90420bf441248f78ebe0042471c761171521a600d86a3193d1ede37a84d190221c3418fc5390f6d089622c801a807741743864037988624745da401f92d6310c5da401d89ea127439e401b803a007c00d804b13860894894803b12361bcc01b8d21108220444098c5b084a14e4367404b8076246c00f82252252006c00e804b09a2009a086c10d0b59089600f801b044a49ec4714225863e21a411248e39fa200dc91246f18fbe0cc4199885b155221f43da87268077007c00d801d006e2ecc01d9129063e21a493d8fd1044a00244c5422588762ec2051c6f51dd100ee00e801f003600ec4e180491fee00dc5d9874d014627143f789cd189a002c7a8831f003e0074434801b1a42271c4738fd10de20eac3ba9012814724345f3803b93ae002c7a8858f007501160b1929a8077002c7a8890f0c6e18d400f801b003a262c0248ff711c62734664803717661d3402280a300760c7c43488f7183e239c7e892470756255c7a58c0503de404c4b68881044a0384959490f803e006c00e898b00923fdc47189cd18ee0c7c7068c1f1fa1243600f801b003a25fc18f8841088e1b8247bc39311cd21b63a58cfb10e1206e4ba852d1aaa192416c9076900f1c6c54e86c0806f0c7c43480371f7644a2268c8691482134201bc01d003e006c0258b81123601247fb801f003a006c47189cb188600dc3cf8823085e4a4a024c86d0de2012440d47fd9e861a3c7d044db8b1e243a024c01d003e006c02580492252136c403404980921ff447b4049863e21a4486801f003a006c8948049100f007400f801b10da1bc42f089c50b0e201c013891b02863d44487c68f0ced21b6403801d0036007c013890f12361d1c48c91290d0a1e7c787886d19e5246600e801b003e009c487891b0aea1ad40058f510cfa3dcc62c89850d7a189452e8d651385243e00f801d0036012c26d490d875a239e223838e91c71fcc3f788e312362dd401b48e38726007c00e801b063e238c4c680271fda43ea471c01f00363dd493d8fd08ddb1a3c3cf8e3a8b231644376896c91af178c82b48d5966618ec5b5489787f63a1a448c7e107320d7a3cac339234d1b260d887010e2614e424a86c900f5182674c89b681e7002c59d40bd952e002c559400f98ee31342c48e870b5a0b6c0cb852b1aaa218c036889d125226a405e800f01e60d4c3048cc312d9003e0078030817b31342c485ad0a5625ac25287950c1203cc05e80bb12da1db48604609989a16b42958bc10c1221522a3c00f01764304060854709f9220e34f895a90cb1e7c3a388650d0a21b63ee867690cb2f4467948318bc22822417c3fb0f09205e5b58681167d20563b485fc822304444b047e39e1a2daa3bcc7e50b3e3a8413084f48e7f156c2a142558fca167c2d08a5504aa13d2390c587164d1c463478f248dc7494c00586b78b0e267212bc257212d1ac63408dcc8d5b0d1c7b046a9a4c201ea353c5e50b3a225a34fc9330d0f329c7b94679847a01ea339c62d1249182e0298b3f1696189c598460986621e54377896c8bdb1d7c40045e98df615ce3af86728a87077420d452990ca24c42c390030baa375c00784aa89372ccc92985b089171bcc6758b81088a2fc220ec841089611da20dc6ad00161ac2062c00b01890b2e2c382cb0b5d0a6e932807a84b30964193829a86d32cec7938b46869f18ec40642cb80a6189c59f421787320ccc10b424b87720ce478941f19c0217620d5c3b91e25055635a8f1d11d504de2118c14821f212468440e780162c0a059c99321e5) (ReplayFast.packedGroup 6 0x1f84506871b047a08ec46f807b15c22cec28d839b0eae1a044b9890d0a2d073606f8c0b109a21045a38b65087618943f0832d14ca2e5416f815d11be3a2c59d8b2d0d023c8a0b3cb610fc20cb45538a6f065e0ccc5858413087625dc532815d191a21344208b4716ca1074312859305ba0ac423981e3039a372c00d81250a7a468436089851302316462185d9121a059c41245938c4a1f8446f8e8b16762cb434080c112de3a1465d9036883b0cbc20e430387120c0c5fe45798d6a19f407991a08a2f2a9c5378a9d0af110768478b0a843b1f9c1c6821d17f10c96312908e860b0c1417141279396049c621890c851b164c08ecb1d004e2d8457087570d6a04945538a6f023a2d448ca8324823b0eac58e802716c22b843ab86b5024a1fbc08e89cb16ca329c005844716760da47b781150972239c6528c1f1cee0e2c1318b0b15ee1f9c3f4834514b218f45b188411c3e0a34799899318b607cc20e411d8d0a0eac58e802716c22b843ab87ef1396310c28b81150239145e6528da325790476379802716c21fbc4e58ca718861a141d586b51bda17642ee83690f32161425c87391d2620946c08071085e04746528c6b2579047608f811d0a2d164e0138b610782137c2a68b6504b615a48368fb716fa1f9c0a3875d0a46348c12c91210f9915a62178ce713e232ec3f787430915066e0c9819b0d81153626f854d16c6002c59d81251f7e111c58591190c7a2bda2a6d02510820f0414690e689bf2c748ca802716c22d443a586b5024a2a9c53783258fde272c6538f731676002c5b291a10e961ad46a385dd0fba164c73887ef1396310c616890d02cf07146eb4027824a0c945a88b1d004e2cb40a18b3b0b1215342f38b47098a3dbc313867d12c2316462689851b2e0f1466886bd1096137c0b3876111c63e8c44c416795c22d448b68b2d163a050c59d8627098a3dbc4b08c4d1b2e12a42528c59130a25945f0896b0cfa2f3c2c48aa714de28bc06085fd0416062c05d885510b623044a185690d4e13f40e081bf02ce1d943038b0b145a1e646044569811615a47f546c998161b22353c96b0b1203042fe820b0176216c554894310fa1cac3d684fc8a9b15341d98c528a9b29a45b18325004e050c59d8b2d163a2d440928b650c622a9c5378a2f098a1a3c3888bcf001e258213dc59b0cd63a2c8ba82b714da1452013c5e50a9a1a9c13d8af7021233742e5859b046a009a13dc34b0a9a1a9c2f283b3100a1d0c7b38325213e2d9442791a10ec24af41a0843b0712090413d91968a9b17941d98e7d0bca0ecc402870b19ba2bdc19282d11676163c3b0874316ca1a3c0088b0b0682153413d889899bb04248ea485990b227c25cdd205216929a61e28e7c84f70d041d9832504f522be2ff85fd0316120c5cd427b97ca09ea2a6c021023a2fe213dc34114d2025c3f582c114da1dfc3e7854d04f50c9667e8cdd1a1246845a38325189a260c4a98e8519a62d940928a6f165a46dc457884b16c522be65388af188639d431d8ce7121a32cc36081c5153934264278cd2864b0f1419285e50c990c96669884b16c6213c5a38b2d146a334c425884f0e6a2cb466e91a1168e2d8c3ad86f3016225844c1832499fb1794725428d888e20d439987c3227e0a3266ec84519a70ecc7174cd1965a2cec5b18b470c562a9c5378a2f189a003c1654ccf884211ca066c1430b32201403885cb00164a14667910f0b3210ec65280cd1ccd333e0a18599100a01c42e390b5083e37aa661c5e5078e315228bc517012d11561d88c54803320dc672801908aa006a65cc787167132ae4258f88870f0c641c38ff0993f25ac6c84c9d8f4e49da2b9c7e90fca15ca64ccde71d0d30863df87c1003530562c78b4081bb037404b412196220cbc57e40478242011a18fc31f102130264228e02980f089441b495d86720e2c65481cf13b118f62c7867d0c56327470689e313ba316448e8f491e4d154e31e8adb15a20e6455b839315c2301c4ae800b15ce09a456986850aa62b942098c1103c62b545c8c27919a623622a9c63d15b60e4c5688399156e25740058ae7180e09a456983410d0a2b846f78add0ff22fcc87f83890036047413090591a2a154c5c88c150c7612cc56b495d95b22b445708adb0cfa30241a08ad304d22574572862b182b374c56a495d980e210470f88350ac6106c0f9895c98132b6c56c867d15a2301c6048985182a2b9464a826915a6104c6104c959082387c5f98c49975220d2610cad90cfa2b8460881e311b22b5260ac9e3130a18ac360880d1c1a078c1fd8c1115a5302662c8f6d1e4d27b63478dee8c7b2b441c98399181221345728ae1108e2b9c0088ad3180e2adc1a081fb1822103c868841117e643fc1c4811d182a060c88e8341071227b41a0863d249527b64f087ed0d3a4ab44f687e50422432c3874c1587f20864184826512c6265637d899498230d042398c1105ba0fc2608c34122020e22604cab703f62b44603895d88f611dc60382e5143a44044ae883515cd2576603801112ba2b4a603c44708762b9c0088ad297fb1a944354bf1888e387c61488350d460c1c00d420b8dd625b4105872897d71c3c38a86f7184e20625c2cf2b0d0a002c57e49239246429a364cb850d912fa625c8bd491d719f44754be793e239e47a68ff0833f40bc2ff403b823a)))) (q (q (q (ReplayFast.packedGroup 6 0x179c421800b01ce043c60588391c162e741708af31c0e2b12170c2e11ae6293c57a91c7141e2a1c5768ab91c022baa6b9c32f12d238a42628d73190a37a2170caef162a0cbc71482e0973b38447148e1b098a2e7471a8aef065e0b825cecb2b173a2bb271ace35149e2bd48e38a0f150e2ae4700ce01133138d65ce85b3158d38a66428d5e9c372bcc59b8b290b662b12170cb3705c22ce2708cb1515d62c4c2d98abc9bd32ce45958ac715ea2b7c1ca85b2907320e4605810f0f9a210c3c38de9169d038e31880e290731c5c6058809021e1f3440e85e10dc6179c421800b210631c41d38339192609043a1811520960a2c10885b704ca3a7c188927d10720dd433d83fb0bb23ae44b0896518ee2f8421c8e871671302e07387cd103a17843718e0b1c22302c91b8b5d164226644cf89bf098a252c19791c50bb5302e4218c0a9c23382c4218c0b16a9382e42182c8821f039c421810f05922d42087c7cd16b21b9c58e8aa7145e29bc2f38ac900162cec2f08b2d103a1b8c4218e0b137e38041978b63021e2bda705cb1d0e2e25844cc8d470cf620e464287991abe33ca700c6311c01381e1ca8c8515b9381656080ef1649380662689bf066a1e3c0714c0ba25620da164d0d518150066421801905921a926fec56f0b951c962c7869102321762360c64118f90f3e31286da85f71ca417d8724833719f431589cd1396275463b8ca71c3a203416d896b0b1e17640cd86c1235e25b42ff81b9018635541e791569beb18dc7674df39ff206826f6c58f171137ae21781e51e85379e0ca813e9bbf1fcc622cc451ea5003e318800e9bb709a40734d2b80ae34aa6ecc6992125375e22184450035057e19c815e9bab1a9441c4d419a8207540104d41a2ce07540114cf5908e350266bccf50f66335a6e2c03503d931e63ae80c4986f1fbc63c84c291d71ecc61b45658162260a073cdc516222bfc585856511d6039c6ea8b050d0a37344c08c43214e368c5844dd5909e3e240734dc581ce24de3ad89368ef31de46deccfd01661c3a6dac9830de602c26d9c0b113063f3a67ec6fb0339159647580e70eb62c2c6398b050aca40745888aff0aea3f3c29189810f32310c6bc45659616039c3ad8c73160a1bcc67e8abb11d62b4c57f8565009e15d449b8b111f9e26143868e79094613b2639c5e118e5246625a90f683b7076c09148eb91d62c0416789189b5b1d6c6d4c6f3135524665858919161e212c796491991d62c04582862b1606166431280e70f0e2c2437d819d20c6144c48c42a3833a418c289855f0546106a69cc211047d33f667e80e691d7169447586b50c4e34e495d4da38eb6406a2f4c1030bd1356e831833f0fd532be3ad8e4691d7039c3ad8e7f1609164e34b8cae88b3189c47540e79616039c5838459160a356c2c98d9f8bd6332a22ccb0715fe13140738b0102862c0c22c871120522c4433d8e5088b3213c5838aff0e8e039c0a18b0312ca31645f089f1252e11645028b1081cf2c1c6cf8ad3059e2c145858d5b1576039c57f4da182061faa22cc4590f99039e2c9888301cd367e3b08e41076235a46cf87e71a22040a6cfc5e1160a2c443428b0715fe13143968b090dea1c342dc87ea8e5b3ac44f88c5913361774674872c9b2301941d18c571b0f1bdc04b4d7d8c5635926b4c3b111c5359633e8da11ee5358e79381151b71356e5838b0b1ab62c040a18b030c4e23ac57f4d5b96162c1c84f85938d6a164a69ccf5b160534c67b98afe9a5b166474c810319c134860fd83ab08f5345e928850b0a8f19648df416b8b1217fc2fe854702d6022c27e45bd8b7a08d40c14d158c8a03b60768c5e9a1b190c29582dc99a31a2c01a86c083cf1a2c0f34c8d8eba122c836400f989a003c6d24c53866603a41b04c0b8d4a20da119c9b7046603f25dcc5e30b92166c07e44d589aa16b2534c83d10691cbe397826114bb060c3f54a59969615d45b148af805a22ba303c60716d50b2e2d282ca8c13002c3044a2d80164862089c1d9022523060058c7a9133060c46043e582f20f923fdc59f24410d1619e889884f70d1413d4105867204121f7c3ef039918361a08a5c8b3b1ee43fd459b8b36415a1a2c60d0b3d060e2cd834482070d0c0c140978206025a0b9c173012d05e60bc809681f303e404b40fd81fa025a07dc0fb012d05fe0bf809681a3034404b40db81b6025a1a2c59d012d060e1a2809681af035c04b40b7816e025a011c023030500860108182824700840914a0197061fc43a68ae084bf028404e841b04bd264e4238973982e2ff246acb3b16822cdc4328b1490d3009c564444b81be3692024c845182e20cc41b87bf0896012222ccc1708b221a2460c6651401226611a82208f9b210c41b88350f821a92182c47d060a11da3d6c8d5169906760ce8e81012d1a9e31d8d4a85a72dd46f789cd13961a2463b8c431c9a0b4a31ecba11589181e3cf8b4b234a2c847038f0f1c6d164e5888aff10ca2c1228bca1b1d6632820bac175012d10762c38bb90fe50d262c38cb285bb161c70287f2839b0d1c1a4416782ce2bdc2118819065a059c57b842306e626740e6823d1d150736596832d02ce2bdc031862501be108c5b087e1168e39ec62f8953189a310c48e8983139a1fbc0e68bcd16c907360b38af7065a018c2118373039a2c2c0d7862516c2) (ReplayFast.packedGroup 6 0x360e51d85a51da61c34389804f15ce262e149898a8b7b16f41bc909a9a230cd44774b7f8fce0cb45bf4cef8fc620345b54cab8ff241141c541978326065c09f4c3995b22bbc0048b0297af2f5c5884c15804a1c0c28a4b9b8dea2a940598da093fb08bc11c807b02ea30e24c6cb3b0d022d1a4adc9f51c3a27c462c8e851b2e32848088ea3178227f46d3486f8c1a26323bcc26103050a0e0e687ea82ab16cc573815505062bf41dc8acf16462d343bc86f30eb6193412585ea8ef32d5c5b2836d110604bc5a0424b849626aa141c5b301620db437a8ae702aa2b3c1ca834b1646013c2d98b4d0ef224cc49e8ca710de2d943aa828316ae3dcc8fe8d8316810a0e3ad828304b91de60aa8acf0b662d345918ae716ca1d542ba895b1fe232bc5ab43d197361822058cb33164602c45a64155964616cc5a68c15166602c65b2815516662c8c5a68b6506da1bec1e88b6b0f5a1d6c05889831b9a3c740a0877882ab05545ab4c1594aa1d6c5b285e51c7a16cc5a68b2316ae30542c285991eca1f8c6df4c1586da1bd42f283b30b6639648fe8bf58212129a5eec0df17392f5e7068afc8b67213c2d949df8b3e186a2d9c2cf0dc62c8c5998bff159e2b9c1b68bd716d613fc1d6875b16ae050c2628b410c6216cc57e8339012a16dc5fc8e9f022a49f42ed8b9d1b5e25822d9c631075a0e542d98d4d01ce254c6528ca713bd2f5e4248c2b0d91294642782688a2b1dfc3c1855d0a2926a61f8844d889e113400d47b1814202743594705909e32121b6c7b116660db43828990877b0ef4756436d96be2d9489b8cab16ae1dac5b28f5b16be1b9c5918c151e3a0db223ec119022e2e3a232c84b0772108c23a847d03a211940fe4945894612e408847b1a3f60f445b5411182223c923b5c3ad0ed61ec45108b8b13211f461dc8b8a8f631f443d8894516c51ec63e889a924821e6452883ad0f62294c3e88869103a26a47af80ef0282329443b81151b4a2f564a98a7d994e3d0a4d4c76b17ba1ec43e88027201e17aa3d8d2410ed61ec419c81ab1b511ec63e88869103a1dac9208c7304fa2d645538a2f14de3d7c4d4898513c627c43d881e7141a18ac5858b3b068233ba4d4c7d10ed6490440e8c7323420eb43cc8c59135212e42ee8115194a294629192bc93532f5492047d18ed61f444d48a5514a526a692089a90c9a0ecc3e849a98b4a1f443ce894516ba490440e876b0bce14dc13e923b0aea36d47e747d18f3a1f445a2884f0ed613fa3e8c9a9130a39e43e847d3994a237465647d1a4821e643e987d1155a3e1425184b909c614da4d4c81d13521e744a28b5d154628ac53587a50f4e14dc342879307ad25763e98fce928b1dac4a4487796761e7459c476b8ed61d6c920476b90ee1dac3cc844714d121de5b2875b10ed23fe19c895d1b0e11144ec476b8eb61daa3cdc5e111fd1dae920876b10ee002c3cd487789f62d5a3cdc76b0ae641243b088770f3613ec59c801914fa251422c8b2a928b13ec00c8a7d0f362b7c43b909f11062b1a43bcb190f362c6a3b5d24116ca1e642238845106915ce5aa8b630f362d722b4c5e1250a20122a6d2c916a9060606f818086172fd427e418187f62e720abc3b10ae6096c12c86f30546168208ec11d06161874310855b003504760be8bd6820f101c16c876a809b009c5b081071676002c5b2811d009a2d1c26f825b0ad234143f381030eba3442026c11d020e2cec0058b650b322c740138b61154e29bc1d586b50bc6193c257811502ae01340c087ef13a6272c6928c43104224344128945085e07141c7857b04b646520c0c02716c206045a888d7020643ea257cb1d16c23a445a88b810972177462c89f102b712bc410411d820e2cec0058b1d004e2d841d58ae114f204743ab8b470fde07ec2f18877139605640ad92cb15ee329c08a80df087630441cb85d907f61f840f74107963a009c5b083ab0b1e041c5708a79023a1d5c5a387ef03f6178c6ce89ca820f009c5b08b1d0b1e38045a883ab1c0e29444f189f10a9a2d1c2f181068a9b009c5b08b1d0b1e38045a883ab14a227c42a68b651bd33d4c257c7990a45041e19c8fbf020e1894331926d16c5041e0fd81030fd21f9c12d83ab1bd217242578493020e01ec3a083290f3233d44108b649c0f2c742c78a5113e238045a8825b20da425c2178f3716c938060c08b791a8d37a63f485c694a3316465d85d90baa1fbc08a84b9232a1d0c52842e5888e0eac0fd8d2108ee0b941958a1d1179361e211830506e5172e42382c8894f302c11e84a70b960dd4259833e9817302c1bb44bd81ea00349534129897a121c26b812909d135ce3d286931f2531863a391b4850709047ca8282973b0ce40494b7b8e820e443e1822488531bdc5bd40e581ca0de6745842906f103962de8c61173a342c072871299d3330467490f89a171be46c34c618b7a17345cec4b512990de6745823d173a0de4605c7e716f60cfa5cece8b047a171438992a11b0d29b633e8c60908718ac7fe46cf80f21b3a41ccb3b10d21dd457b483399722cea3e6ca6d0f9d1e8e31b88808033006466546a38f464b12187c02303990b8641988bd0d49075e685857e8033111c00c410f96522cac589874703ad00662f388430f9a043c00c8835106e3c7c35286a3061a0d0418786e0821f1f3440e85e10dc6)) (q (ReplayFast.packedGroup 6 0x100440e83c918ee30fc406862504660d2c3ad8a5500ae171459d815725791716119840119921bcc63b881d0eb61c3c11189eb072619341978363005a203432083c9187e189429685a5034224243c38793149a218c472889d097a0e542e28eff02ae2b7a2e2c75b155a12cc37984f50b721bcc12d8dbd15b10a1e6648401168e1d6c379870f155a1e1c52a822309662d1456189eb072a17a456d423398ee0f241198143050e171467886f3168e1e1c5a286c3955a403455245c5850e08cc5938c770802050c1e48aad0eb61bcc387900d23e10a1e4278233028633247178393050e3012119ccc918ee10041978233164a171442787ab15821b0c6428ad88f57213c5ff45c59012182c706423398ee10041a583c904662074404880d245a1c14305423398ee100474341a183422aac2e28a9318ee2a9c20082cf153630fc4068787152e18946968aa283431fb42e28a93199231dc200832f0792068454b80bd101a18941198a9b010e31e430b85990b9a12cc040807f00fa017c054805b015a01745478103191a1a1454a86c50e9633dc8b2461781be0d8c1118aa50e2a1bd451e423398ee10040d0880d0c4a17145498a970b321fb430b839707322a0c53f8c790bc6235c90582331411185e0d08a8f017a029c040807f00fa017c02d80ad00ba185c37286f30dea2a546e0874b098a1ea43d541a18b1e068233fc86124790686197896d0dca17145498cc70c4a18ac54d81a10c2f3324602890b0446128c38787430fe2274c692827683432a9c055808100fe01f402f805b015a01741cb8399150629fc2f18a8f0b361d440818c8d152a068442386ed1565068654781a10cf63802301cd250b81171663b8e0d199218ec3188a9b152e02f42e28aab0c0603bc53f85e71bf20042301c5a502861004197835f0726180c5df8a7e8c070e543828a828b8b161c2e28a83065e100431887ed152e18946648c4d0c0603a41b1822318f23f2c38a4603865e25b454b807f00fa016c4848603117223a40b685f922f1180e197896d150628fc4ff860310b61bbc3758aa3153e3a640818c8c8c0711fc3748103191a2a7a2e2c631001202f22e0c75709d11216242902287ef213463f4367806224ac25540718c4a002c1fb8b6b0b8201c40aa8c851c821b4c1b686f500ca1c342df85c480e3002c1fb8b6b0cfe01c43f191fa80e3002c33f864f1666180c4f0823907ee2da42e08b6b00e218941b3800b0fe627346268c770b6a185c5eb467f87ee19fa301c00b07ee04cc0058ae716d20fdc5b587fb1622200457e840100160fdc5b580710c4a180a400c65113c208f48de47fb80160fdc4c887e38682278430c82b90c22194e288886f07f1180e5b2875318f9170600583f716d601c431286c70eb61d745b48b6502662b9c52289e10fc6273463b878717ae2d7c1a0861905723bc44bc861123ea006a1fbc00b0ca6237c30192a10b3e0fdc36386f31b621d7472c91fc87ef180c46f92a10ca6002c2e087fb047a08e416f82e70fce1bdc8fe817f07ed1b1e00580c50d8e05523fdc6030e191f8e37989e1047a2a923e3c97900351b1e3b080c48b83180c38a43bd86da4a52038c00b077a2bf425386250b822a9411c88df13c242d45b585c516d231e4038870c8b8b002c5528239045e2ef40a084a317ae278c74291928b83002c37a85c106da2da22e0c6f300160ef457e87ed018a170438a860300e1170600583bd15fa129c11c86c6894f0554573839716d10ef61c9800b077a129c11e823b11be27840aa8132877b0e4c00585c516d205543b08801077a1b4c2e0848f0799171600587ed0b8a08f4363c8df13c204ca2e2c3930b8a0dcc3f38aa48b8b1fb455286f3018a45cc38a44a7a2d62a9214bc5c50b7e129a038c7ed0726002c1cb8ae700e22ccc327813280e301c425187ed0c4a002c33f89e104720ca414b8b232102096c3a58b568cff002c09946038946189400586530cb22ccc30186f316ae0f345b490810e8a2d92301c07111be002c32c8b33094618943e38c0f02aa2b9c57e8b69072e0b722b6c59f0ff63f74310454b86a639ea21ec17d17a507ae2b6867f0d7906f619c91ba832710f4939850b224d04ce5b48b4d16462d9413c89d31a4a15d43a8885116d647ec3f184a309da138c4ea8e1d17c227344b58cc9189a1bd43c987870f222acc51d8a7b1316202c6e986c70cf6152c0de81931aaa22044318d3b1112233446281eb009e04cc57385b5166612cc25a8f65188e2d0467e870f0eba2d5c12484bf0452165c42a84fd042e180c0b4840a99fb31dc37a823b1cb22f5a623c6f513fa2a924c5cb6516d647ec5b48b2304f2273463b86f519de2a944c587ad1019262e5b591fb169a2d945b48b2304f2273463b8cef10a21f8c03889d31a4a15d43a884a309da332437a87930f222acc51d84b3096a33f45678c47131621d457e8ed1174d33f6111804f15ce019411c822f15fa01ec1cc8c0502ea35dc5884c47959e0144133898b188e47f24c5c6f5076e0cfc4d5842111291f8e37a8b6b0f261e444c586250fc61eb474c85990e1a33f4062498b969a2da4591827913aa38744e98d251922273463b85750ea21bd45b58ab31476374c36381e3037a20341fd81931102218c49388c503d6360c5998751156628ec53d870d0e26088c4c58ae7009e2a34275854b070d) (ReplayFast.packedGroup 6 0xbc0648233034224246648c7708020cbc5b08a6f1592002440680510732093c76584bb05b214b4431888111b622ec4668ba10452272c1018c4307be28340b64051825631dc16c8401101a14b401781a100a21e8a0a8ca7902a105a6023801a825703242008cc913d608cc5b0839915920cbc1b18c770066203431283c906964b2c06f8393121204ac59685a9080231dc119803301920bd41e4834b25960cbc4b686e5154a08bc2cf8c790e1a2d845b28b1d243a05a42578e01022a2d444d1825b1b7a16820b4cc77080220343128d6e825704ac2e485e323420132095c7e50fd2060c11783db230d03260198233034224246648c7708020cbc40687870f2614b406485a5050e18dc0b489eb06c600b45d38863110a227447684bd073204ac5398b69163e163c030902d121d05a6143890918ee100411980330f0e1e4c406852d034218dc017888511da083c0b485f7119e218c44e80c90b4a3324197834b079225b413f82670012485c53d84a70ea641841af8a45091a121425e89d31a4a26b459142878192169463b8401006620342968793034233241a58287089200bc1ee8267072e09a43eb86b511b50f76143844918ee100440687930f0e24242b042e18dea2a92143c3c90696202463b82330066100440686250192169429687930f0e06844848cc9065e28cc59e91db242e1bd463c870f0c2e088c83883630332218c44288db113a23b435a8d7f0979032663b81a1046617045198033165e0ab447288b509862da41708401101a2424664832f001203241b185a901d20a1c4b683eb07b917061708c7700661e4c2008787101a242422485c1166600242b0c0c9031e45e410782031fca23a2064c02f18ee1004406852d0f261e1c0d08909065e218c442845b1176233c476896d0452083c06485608b8311240178c770802203429687930f0e06844848cc9065e130c1568885116a2394467820f050e0d7c1cb8229001a158610192a2850f31dc2618401101a242419785a901d225b40b681c1050d112663b84010066202440686250a5a1e4c3c381a112123324197834b13d60d8c1c98397073200b40cc855310c6221444088bb113a23b425e85a901d225b4143842f07d629ec4c88b411d32040c74b8a1516ad0fae21884330bf21a0a143d0ed120e0a1c2fc42e198ee10041198033101a14b43c9878703422424664832f0be63a1c31b892d1666286c52d8863110a220444e88ed001201444f58363073212f2028cc770802203431b852d03422424197805105c10bd659d8e871659083e200832f07ba45e417a820e85c3116c4b64033846600cc5b0878700660114423823312e62d6a0fac8470f720b82019c045108e2ff46648401065e31dc022803300960d7c6028c3b0016068448482eb03ea2d6459c8a6b101a1e4c743852d0fae218c4428881113a23b40288b1b041e12f44b683df040e116c3f98163009e274c24684850c0507d60228847182d012e423834b07260e5c1cc85531ca21a94224832708f607ec3094033808a211c404834b07921e1c0198393072e0e645708ac9088e07ec690888b08ee40f419481f5085a1a940258dd5053f06c42ab86de80671e1c5178a6f00162cec6648c05034231dc200880d0c6e00cc29681a112121004197829f00a225b214fc6ef0f1e0a7a07aca7314662e3a05fc0df0b4a161405f85c91afe03d214fc9091f661dbc2f440518bee165c1019178808b31dc2008051187e2d1c2008c7700a230fc511880d0a5a18dc0d08cc9008a301416c8881113622144768223065e0d7c53188090016182c2d282331e3224243c38eff097a1bd425d890b0e1e128c25a84b30e86145458b87f1053e274c1ef8d250bee2e2422d9061009e12342e04045880231dc0288c3f1446298c4068637001608cc78c852d03422424197834b072e0e642a98ac30ac22d0c5a389c10f0e1e4c2c7888512da23b4375804480a320240058c770802203430585a504663c6429681a10696287c59a8ed107d60e5c1cc85531582158459b8b3b0e8a1e4c5d388810fde21d449389d300a2349458a87ad8aea3b4a1f5cc7700162cd47688a1f10121004406860b0b4a14b40d0890919920cbc602835f05b222144408d5511da226c45a8b3b0f0e2ce425e86f50976242c25a84b307d614522f4c16307bd116e16c911f04fd08ce0ce88090466116c00585e91322002c0a181550ec21bd4396870c8bd3116c005819d0466331c0aa8761101217a42f085e500ae002c0aa807102ad17a60aa87050f59116e119819d18ee1004404845b168233bc74385e11665116e20085e908b51cb625985b91b4117a663b83ad108a238c7178447108a006440687871dfe012460b85c5906a273c3df854288b7006463b8401168e30fc59d43db853e086422d83da846706747208ccb02a90676119819d0bc239040084287811205b20cecc770802203429682330b4a0684664832f050e06745a18a23168e1e1c3c98087162e2d143b086f50e1e088c1b1819909b6236a0cec2870466207420083c918ee30fc406862519920cbc1a583ad0b8a2cec5a892bd0b321d8430b91a10b9a46542598103033a1cb45ac45c5880231dc61f880d0c4a08cc66487870b8a2cdc6968b4e8b8b2074200832f0792021c3b088d50b32185c2e684b3033a219458d419d8dea0672143c233050e))) (q (q (ReplayFast.packedGroup 6 0x9de1a090c484e30ce421191ba835b275470e91ae80e32a9c03e807f00ba020402d805f000a2a540388ab30f3e09da038c1ad155e212c1388a93000a050c54b807d00fe0174040805b00be2a545538749015202b400c8a9b0c4e21ac038867b130a1afa13bc07d00fe0174040805b00be001454a8aa70e9202ac056807111f909c613882cf153509c60d68aaf04e23d6c54b4271951e01f403f805d0102016c02f8005152a2a9c3a4869f247906b6553807d00fe0174040805b00be001454a8749015602b454781ad130a26cc3ed879f156602f400c8a9b0c5636520d6c07d00fe0174040805b00be001454a8aa70e9239e491e40719cf248f4002caa700e22aac0d680050fce1d4c522827113a6088c13b4071800a1f9c02e808100be01fc02d807d00e2370455382830f0e2abc3ad84d08507212c3c38aae835b00141418aab00ba020402f807f00b601f40388dc1050e212c0d68aae850f00141418aab072638ba141c39706722a1a140c7ef0c4e16246a140058506088c03880ab014e02b43798a8f000a2aac3ad8aa70ed61d54143828104821cf425c882d1d4d001654787570506088c18e800515660174040805f00fe016c03e80711b820e4c1cd8a7f2216111c5f9801b035a154464a8aae800b2a3c3ab828304460174040805f00fe016c03e80711b8202ac0538aa70f3a3a9c4d989b1000a310c8138281192e0e4c2fa428793763a9a141c283150e37fc5558397050e1d0c37987f113a609de6928dab04ed0a1e55383970de60d8a141c2831bfe2aaa141c28705062aba143c2870726108c1b942878de61fcc4e98d250e261c3c251874304ed0a0e038805d0102017c03f805b00fa37040d6c787154d01c60d68aaf050e01c4141837715561bec1bd81f515661fbc4e989cb136a329c1da84b906723b0c54b87eb0b3e0a24130873a876b1bec39c828985122a9a1bdca9b0fde275470e9287235e19ec312862b0c762a5c54985991ab50dde3e8900f06da261473c8aad094609da1b6ca9b15661a1494343639f2a09c2141caa70eaa2a3a038c071050e1bec3874071950e099c4e88071050e3a72038c1ad155e1bec133836d001601c45cf87830506166490e428385060d8a1b6c6fb0efe1e0c3dd900a86c7004454542718ea609c452241ad850e1bec64d87b704461c34251884b15562a9c3a981ad150e0e5c18ec7f104e309c481341ad884606b440c8a970c4a0de46a78a92835b06b424842898f323a9a143ca8f0eb62aac3a18287150e0e5c14442878eb62a3c3a182890eb62aac1cd828714fd0a2655586fb014e02b43fa89d3192234948138fc909d90a1e143839306722fcc18e873304c2098c144801b06ee0dd411e840d21ee0b0e16185050f010c7637d874122420e32144c6fb0e66098413180fb1d52006a143c731151e1d6c3a186fb05122a1c19c8286851312e455586fb072e0a22159c0a7015a306c27542899556029c0568d9b13a6324469290271f92139a143c7eb093a3b142674121904620840e48697023a2e347a98a96823b3d4c52f410185de0c7206ecec3167501c637a828700e208bc552407185c204747aa850b05120a1c11c859f023a2c4457e8033139a100409080711d3201ec0ba810105662b3c081885d01b90bd63a587ee856702c45d08b68820302c45b4810101f245c2144c287047601c4144859f125e0a1c1da8e99101202c409982f5225249cc28590f706f6352407f807a85130a1c1168aa4850f01c474c811d162220240588b6915ce2d940998753041e2bf414386f50efa1dfc28585110512084c8de4289a1ee167c15942878dea02c45b4811d16222b9c5b28753041e2bf41448071101204cc93783631182142c87b87cf061a2ac40628e99068a09fc14343639d320cfc28892ad0d3a187c3f28d8d23a23d54909428980e23a640588b69023a2c445738b650ea6083c57e833f0df60a241b187eb01622da43a9820f15fa167c53a834486c70a243de86fb023a2724552428981622da408e8b1115ce2d943a9820f15fa01c414442b385ea44a4159828685eb49a4350861c85131bec3bf8e99067e1fac2cf821315490a1e03d80ff02ea1dca13fc6f5181d083e019839710cd064e19c903a825700cc697411d823a0d1c3818fc31312064c21f85112251047640480b1026609fc2cf820f13c207340bf812b1e22047213fc40f1459083e38085130e3a3a62101c13b037204fa0aac1550e021c0c0bf820302563f8c85a90d11459080e380870302fe1f9c3bd865282ab05540c982030a161444868843d0035080e4c483d082ab07341a3851307a102c6058884f190a05520d0c70d0e1e12d41178239113201ea095c9890c1102c609580b121d60552095c76102a902c60d0812b01620db437d81550ebe2ab438784b3051213d20d0c12b016205541e1875f0bca34aa095c0b102aa04ac57e816d8ec23642095c0b106da3e1c5b58b5716462d943a38b4d0aea13140aa87610dea1c3425185b909c6396449a8033162101462498e12806700cc0648b6518ee1004406852d02da04ac01780c903420cbc537800900a2080c10785a50986116c8db896c841f03245a38b3b04660f24019834b25961004664832f165a178c63c86171411080e064800914de014411983c900660d2c965812b02da2cec1118c790e1e1bcc26f416d8256) (ReplayFast.packedGroup 6 0xf47bc43cb800a236a1e3c03d000a41ca1e1c03d15390ed601e8f1486f700f475f4377807a217a1b6c03d10ad0c7601e885a860300f442a42e5807a00145c642d1807a001443e42ab800a00f4444408f807a001404742a1800a218a116c005110901b6002806c83b7001444041a1800a2e9a0cec0051aa9064601e8da682f30014554416f8f3220ba05ec4c5179d02b62b186b2810726242998c1480ff0e340ed838880fb0cfc07d837480870c0448d4041807a243473a8806807f001465089f7217d00f652b807f14e602f40208a67007a00fc0218a6f00fa1d4453187ef139a274c4e589d5199234946538cbf09d213ac2ed84a30ae216143f0858f14be193c0bc85e3148e020c5278bc301be330445b8a4a810700140b78a7700fe29cc01e8083007e27e43c983991d9602b409e417980fa298c82080bc82df29bc4e38a6300fa295a08eccbb174102f605e8a5b1396329c28040bd80fe29cc537827914ad02b64318a3880fb01fc539875100f902ae22385ca8153211c172407f94ae02a453d8a6f00fe0104533803f008602ac5238cc314961d540568a630d0a06446c440ad8082299c0558d09148d02ae0548a7b00fe00f401f804301561a3c3428a5f14c6491441884a301be02b4274893d116604ec1c98568815b01fc537804114ce1d0c3aa8a4b0de60682055c07f01560b3c53140ab808600fc2ee89651a4a29bc0208a67007a15d405640a994de0104533803f0086002c00c8a5f14c6163c05485d712ca34946c48755203a292a03fc07f148e0104533875b078a36ec5378a630aea02aa056ccaf09c902ae0208a670eb61bcc52d8a21171629dc53d863b1b6501fe0208a67024a01fc1c9864d1c5e213c2f5407f824a296c0208a670eb601fc52783b9201e02062f5864c80ff161c01e803f01de04ec4548ca71ad501f613c88611b1101c611d8cdc808301c453d8081108a02040208c8514961d3c52b4071808601fc52f858f007e1a3c2ef8c5913e202b408e404180fe297c2c78041007e010c0388a7300fa29dc05485df12c225944b58be10e521cac37286e70f3229ac0558a7b015b1e7c53740ab8032298c3be862b225902a6347867d01620064531407d80e229cc03f8a5f0b1e010401f8043015201f453586e7111d02a6537807f14be163c01f8043109220f453d8f1d014f2164502407d80fa1eda038c07f14be163c038407f80fe02065398a57008200fc021874b0fde274c4e58be1194e1ca43ee887080ff002c53d8717008200f4021814300fe49142518a6f0f3e0204395899f05560a82040c74714ad01fe0058a7b14c61a1403f8c5913e229bc3cf882080ff002c53d8a630d0a00fc83c407d8e8601040218a6f00fa298c6c489331806329c39487dd1ad501f603e8a7314de1d843a18041007e010c00c85b30f3e1cac4cf894b0a02296c9428a5f0b1e1a3c2ef407d8e2e1fb40628a5f0b1e1d0c038cb791ad5017e5c28af080bb0b0415c817902de142403d405b928e13f202ac0051d8625846268c771d0e1e444fb8f3a80570014015864700a9001654780ab152e01c4555819d028602f492284a31062037c2f0800500fa01fc02e808100b6017c54a80a7015202b426284e5127a22cc09f839305a2201205ec19d015602f403e807f00ba020402d805f045a2a52055c37b155e01f403f805d0102016c02f819d152a02a41b6807d00fe0174040805b00be067454a8071155600645598a8f09b62a9a002c071155600145418a7f078e02ac54d85e71d5902ae0388aab033a29fc0558143152e2a4c1bd8aaf0c6201f403f805d0102016c02f8a950152359454740ab86f62abc03e807f00ba020402d805f033a2a540388aab01520c740558ab300320db654d8d7d151d02ae18e8aa700fa01fc02e808100b6017c0ce8a9501561d1c547431d80e22aac2f2800515060f1c1e580bd00e22aac03e807f00ba020402d805f033a2a54427822d954e2a6c4328a8e815701f403f805d0102016c02f819d152a02ac05686ec833b0014541819d091e2a1a0cec005150601c455583b10bda213c0388aab000a2a0c18e8377155e207454d836d045a260c217819d1dc62a2a116c0a9015a08b466d8ce686ef01c45558377000a2a0c3af8a2086f70014541807117322aaa1bbc005150601c41d88aaa863b2acc0388aab000a4074541401d8fca0072159cd0b0b990a0e0198c5c846f0fcc0b9c17300f5004e1e0801280e300145418071151e08dc54f8b8109722a9c14182b2846f01c43a584c5056508b633e8685017906b6116823680e32a9c0d68aaf00e221045598283063a34621b1c23b04e106b6553836315360a0c0d687ef017a274c18ec9b51a4a0c72038c36315362a9c1bb8283015202b4038431d863a3a9a1bbc67b1c3e2acc3408a02835b18ac0d687ee86c70d8c53f8399150e0ddc5538283154e02ac05687db1a4e26ca1bbcaa7000a2a0c19c879906ee2acc1418d1b06390dde423844704ae37521b1c005150607ec55382830fde274c4da8d251d4e1e6418e8ab3108e111c81e8dd4863b1e640028a83014e02b43ce879f15462a7c12d86fb0e8212e42758a8e85131bec12d82878e8241b484e810285071d44547422da14608b40c142378212428c11b910c80e33744362400580e22aac03e807f00ba020402d805f000a2a543a6867f0fdd)) (q (ReplayFast.packedGroup 6 0x16641f78ce080c7031421188191d16018c16f827080c7031419c80c508462064745866d21ba0adc1fb91ab00c647a404b87010efe1e0c937855d03fa006c6a4830706de11ca031c42310320adc86e8c7f08c2018c04b87010efe1e0c6839202818b3e1c1fb84e502aa104c66680c516922d8458f8b53167a1a041928fa8818b05542098ccd09ca43743bd83f70fde272c621828b0cda3a2c33582b9018a3f34411842f1a063b5c179926f061d03167c383f721ba1dec06284e502aa104c66687ef1396310c4ea8e1d0516189474582cd0c5a0ae44e989b50ce62c5459b85750f3e1f6c18b82e90a8e08e43b146739c861e8a316ca2f163a2d1c5648b51131a2cec3cb8f8103ce0bdc33987b50b2d05563b28f8707ee1dec06284e502aa18b43f789cb13aa310c70e87c5145e2c745a38ac916a226345858b3b18da42943398f8107a20b3474580fc8f8b1d947c383f70ef6031427281550c5a1f143d180fd0c4a390c3eb8b428c5b20245198b4916c22c7c5a98b3d0d0215d43cf8fa9104218b431489f3136a1ace93b86b28f8b2cd458a8b37167a2bbc5608b030aea1e7c662839900123e4c4e989cb197a1a2c34489b5188610c415592770fb623c408047bd95822c0c1cc8d588f472c5c58c879f1d49139686e8b6502aa1e8a26fc1a109c905567c387c4818b1dec86e83f71f0e137c0628b69169a2c8c5ab87ef13a6272c6928ca71c663dcc2518b4117c6166432c81551a2d137e26f8b46818b1dec1fb8f870f7a1e7c3eb8b1f162e3a942a380c516291f5e3eb8f870f7e136c2a380c516791f5e86e83f71f0e3c743e2c0c50a8d1efe3cf8c608f7b0fdc7c38b4316a62c648d18dd30c4a0a2e84780fd98fe3e1c37a854710321d8c213845f08ce316c25a8ff31eaa08bc14585090306173407e806b071d1e8e86e8f8707ee2da45a68b2316821a1e5ab82790d0e272a3cbcb61168e2cec7528b648ef71d0c2a3c6f519361c3425a84b318b6151c28a881905be3a2a3b9cff51ea51ab684587f0830b19ac7458659219a061435642b78cd63a2c32c82b718290ebe1d7885d07191dbe3808f0285a3228c168456582a61fbc59e424b8f4a0b920c0c1811019056e626898312b9054e0a98845109e3c74425815b0c162c9459a8b3b167e2c5446a8dcd0de61d6c2b2415b82a6213c59a884502b61d6c46a415b82a621144278b3511aa1bcc125815a8b7312e4858415b82a6213c59a884511aa3c7457785b902b63efc073415b82a62114058884b167e08cc4f7815a8b73054c425884f166a211459f876f11aa1bcc0588b3b18721e1c3868b390b7229223b7c1531096211459f80b11c8220141dc846108ce30e441986f514920f8c3f48a5c8e833c1c0c1469f8df21bcc34f45e78c0a36822dbc9d11c55054e64281530b6e179c3a085c5982e006422385c48e8316dc36b81528bcf054c0248b391c3e2cec3c38b3e82a7179c3f682cf02a5179e2db88d5166916de3f6874082a7054c3a08b3682a72c5459e8c850bce1dbc63883b9012a1c5c19c85b702a62fe474f80d71b41179e05883c510061adc2f38f1d0cee2cea3b7caef162a2cf46428ad90e9e02c45608e05072a013c26283ad16761e7c3b78277194a090408a89a10e551dbe61c80b08e833e2459e46d78032111c5d945a9985616a2215c33b1485106e050809d083506be0d7842b06e91b565b982d089a702843e284d2860b1b5436b83048e7b39ac25a809a8e7727943c0873314511cc60cc8de68a3f25ac4b044ad98b6269a185c4830a3e0c2c2564465874e09c44258465052223fa38ec06d125101fe1a1807e8de30fe418489628ddb025c2db8e9e8d7f26242f443bf8bca0efc32646098c1213f2359c22d0f2d1aa60e085fe8d47060c2e6469f8dee217410e46838dea26aa33fd0151ced19e62288a8117b1194e04b85c88c9b04245fa90e103050ba640c82e91d15191e0b185fe8c2f24642e6461389660732304c94105c918160c182610039180e33c91bc88af045c0bc422588ae08922fcc71318321c522fac10b1a16441c03d43d58fca0f540c145e98dea3d5438945e1867e2fea256c51f095915b60bf856c8b831dac2e045df8dee1be407d45dd8f32148c92045d781420ea46eb8c34889f0d0400d844f12c517063548b5a8ad71e3c3c6819c8a8b2d248c6867d00162cf224ec6050c02127431681da891308d42b54041930a010202dc96b18ee182c3c3880d0bfe17f43c98791031a12242a2806d00b516ce284877c8b533e8c3b086c88b4f0c040ce45978556067207ad0d108e9001600280f488b7001422d457b800a41fa2b8c0051e6100f601e895a801f00f4002800e88fb00f4002847c8ad300f400286a285a700f400282d2870f001401e83868ac300f400289168aa300f400288ae8a5b001401e89248a53001401e8cb481c700f400280e28a3b001401e86f08a0300f4002852889e3001440d42a5800a00f415242ad800a0ab2235c00508d513ae0028ba489cf00f47dc44e5807a00142d344e3800a25ea205c0050815133e002803d0af5058e01e800502c512f601e8005189509ce002803d04e512be00290be894f00f40028d3c893b00f42cb4491800a244a224c005007a234a21fc03d09e110f6002851c87d700144d743d7807a00141eb43dd800a00f483043db807a001481643d1800a) (ReplayFast.packedGroup 6 0x16c42da880b11210dfe1cd8fee85b707ec1d2840d08763042146c9cd019209cc577425d8bbe45aa106c08f11e907064ea8e1d1396310c66841b7828617941d980cc831724342b040bb8032255405840178ab2005a029c18b00a6006405885a50772213c717814302a602ec4f189dd18b2310c7a18f37022a10bc68e40bb8b4a062c1dc8053109e38bc0a181531d0e0fec2d2818b00a60ee44278e2f0286054c00c80b10d1e02ec7428bdd1b4902ee318858900a60064058896f13e202ea0c5c18b02a6014c00c80b1036e1d6c0e08aeb15ee136c57941c180a600640db875b0316054c058820d01ce070443487ab157a136c56241c182a618c42c48053003202c407783ad194a04545ea85ae836f39fc029418b8b4a014c634814280b7247406040558e3a00c2029c055108a014c669805a82df0ecc4158ba91e7a1ccc89f405380a6016e2d285eb02dd014e0b78053051a015402d88450f0e2c6c6b48048830318ec64c8dcc80b702cc02a800b02a61624029863b0b4a20240138dcd130a260c7428c591156016c792416f9996015209acf2519421f246c940bd988624744128821121a17f42ff81c10a92158202ac0530b4a18ec05980bd0286054c35b816f00aa27bc09a8c7712d60d0440685ff07f62e8a02ac0530166015405e816f016218ec78588210dea1e647fa8181101a33c41fd80e71a060d0467083e3075a329415c80d7092e2ef20c0c5a50286278c4f38e851c3a20e46e6879f163105be05880bd085e30b421d8134828b27d470e8dcd007a2baa09ac9ef18ee169405e81430d6e0154029863b01ce437c13486f50ec2419a05ec0550b4a02f409a875b0de609741bf8385194a376a09ac75b0de6169402980b100aa18ec05980bd075a04d413088050bd609a4073834121fe32ac42e8145099a30440b78738826b0e243f3825c817b0ec462a825b0ebe02f4682838f0fce348c0c5811f028e096400d40bd8ebe122a02ac0530c7601544f889ef1d0a31dc40683fb23be2e7202ac5a500aa0e9c19c80b3016202044128821085e1e6464990831956098442e84cd1f0901561d380b300a602c42d2863b0286054c02a8d5f030230b416d842f163a28bc5a8802710d22b848ca90831aca02f4857804f0892090409a822319fd06062d281430166014c404863b13e227bc0db8c7703010b6e6168821085e1e7c6498b19022a1f546e640558b4a050c35b80b1074e0d2c05980530ec20154032418d82861bcc1e240bb85b617fc0c685fd0a4213bc4128821121a07043cc87690a922f2c6e040558c761b9437a8f0b16ee30ba029c38101762c5c2d280530dea02c40598721168e015433b815316860f160a086c28177169405d815302860f1457880818772020205dc0bb168d0f1627283c488ab302442283ad1b8609dc652856319a90f165a385a50162015424a81530282039c008818b8bd6115205dc4ff00ab01543ad811080ab18c42c48b17144602cc05d806116861bcc8338f531e6e24343cc8f8509721c4402a896105ca25ac3544111968602ee26d8b1680a72c5c1e281251446169400588451716054c0298e2f0d6e02cc3a18b431a8e131405e886912c22594088896b17c2128c25284a90bfe17f4542820b0176062c2778b4506ee0c742a886bf0dea22ec4a182cd1f6a0f240b54495962e16940a1849502a513fe5a684e58b4a367a24ac4db1685106620283d0867b271c034420d9a6a02c20d5c90d05c9055e2bb806d12a101a619e81ab16aa118403482cf166101a60d5833d0a9a2c845aa870515ca1d3c427841902ae2dac034902912ca31645f089f110521cac2178241075a2ffc841838f159a2bec02780ef072a04541064459930a260462c8c431d862fa47a941ab8de61d6c19e815702a62dac1d684ff109e06ac2458ceb04b60f363cc8bb5071d06ae5a5833d16c61d6c4028b2102a6163c5b5806114b22b943aa81ab024a1794598860b079a26144c389811d0a31644da8c430b5e3c9c6ec9075017211aa0d5c75b100a1bcc2f5872d1559055e590833d16d606ac2cc841f1696116452a8057159a12545aa86f314b2053457281571cb236f20abcb630eaa2d745f390a6829b0eb420f814d216a055a24ac1ab083e0cf4230c60716c5116619e875b16c6181c5aa441fa50a31ca0d5c1430eb639fc0a1875b083e2bec62b859f07722d8c5a586f302822cc419e8b6b1b7a2d744888923022a1c340af855f0355107e0a1833d0282039c379875b16d6004472082550bd6122c675825b1b7a2df47db8911175240fa1e6cb4b0c16205c6e6413d87462fe2015c02b027901262e2804884230844132433d879a0cf202cc05908ed0f3642283c5079a38bc5aa43cd8016054c84f8b31164200645a5845916c50cf600c8b4b16422b346b48ae516c6002c0a9893711062d52170c6f7092a1c32145c33d20d506ae1e6875b077220142f581ab0d9614e43ca41ab98ae277a0aacc8504d1032e04980cb035626aa049c3b90fce342c049916b083e1c243ff40cb8eb6032c77c87071c4902ce145867b00923c74230859905c21bd40aa80b31eaa1fac073850b067e27f413444618cf6012478e81411b460f321fbc79103410fbe3c981a085170a2c192c579168d0c3e0d18d4085171e1c14542e981d203c42d3428b968a07f6342867d0162002c0a941558282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf40328a1f085e10cc88c8ad9058e291459289cd139631dc621859306ad0a2616a83a71682054c59e8065143e2e0c65e879f0e8a27344e5842f1f2631dc62181c906720b2c581869706ae2c941448118874f0b541bbc99319710d460a98b3d05af1d4458a42d5933a2cfa165cc6b082e35045ca42c787420ce40328153167a3c4c08c82cb158233748d5823506a2180c1fd8183096a0b1c63e42cb82322cd456c8b1506ee088c16590f70326037c16b42cb82a62cf40328119166a2b6458a8757009e0ddc1118c31048202d41d38b410fe6274c6488a8d05da272c62181250742287c28d82cb18fa189425a81250672173c06f8ce885970c5c1a583fb05aa0b2c20581a10a7a283417243a78fe6275465f81970d810dde0278153167a1d5c03287f313aa32fc4e58c4313a634944e68c7707420ce41b98d1f07f6037c4068cc1027e045435d86b9183e3fc45a084a3104a10bc7bb871285970e8419c8dd708e627640e7815e82330e8419c8f1315b20b2c44a819306e6037c08c860285af054c59e83a1067233a208cc22315821ad40328153167a287c28d8119162a013c6db89d313aa324465f8a8d0276065c09f82d5037207b415088c485970e8456c82cb21ee0fec56082d701be146c08cc6b50b4a01940a98b3d162a36dc3ab804f13aa32fc09f813b023231f40ca8649116207b216bcac10a361ad42d283a100ca054c59e8a1f1a3e088c58a8db70eae013c4e989d5192232fc5468c7d05ae1cc41e542cb83f6178c53c8df680cb054c59e839300960b2c0328b2506ee2b641cd8ac10bc619321bbc04b06722cec025806505122c921a6c18319161522032c5a50096054c59e833900ca0e6c56c8c8d166e2cec5ba89cd189a1e1c1d38b39094639aa032cac100960ce41a5839302a62cf450f834d04ce01941ce86430c8a240c1f78b3a869b169435b82cb069a2c0c50f80a906ee2d044e689cb18ee310c65383491bb22cec1abce4d05560ab21a6c2cb009609340a98b3d15b20e6c16d8ac08597054c59e834d15b20e6c5608b3500960e4c16583fb21ee0d441ab8b250766042425a89cd21c231dc0c18d7110190d5e31d83ec86a32b640a9835116790b2e0258153167a0d3456c833907362b0459a839310120dd48d580df164a0b2c687837680cb08ec12e837300ca0fec3a183ec869b012c1a688090c1608ec85083fb0672054c59e8c8d101a2cdc59d8fe913c50d36025833916760a2639e8cb880970e4c0a98b3d15de0e5c1cc8ad91582012c1a68aef02a62cf458a8357166e3efc5818033139a0a221abcb3502a62cf458a874b0fde27340198b0316760d0421d8153167a2c543a587ef13a6349438b8e33154223542518b3904ae34046528bf30036060c42e876f22250d360a98b3d072e2b641c9834d00662c0c21d8ef7166e2cec3a28b15098a1fbc55089d313962ce45f08c4313262d042c9879f1bde208c679872b0d321bac17c86d4869b27340a98b3d162a0a2613c8b3a824319ec3528b41012320844128799085e2cec43b879f05122cda025cb2502a62cf41cc8ac1072e2b6435b804b166a0d3459b8fbf160600cc45689cd13de1b943f7874321ce33ac0488b408097054c59e8b3b0096273413c8b1480970e4c0a98b3d072e2b6459d8a1f189a31dc01983230f261e4458181a108763bdc59b8b750e8a274c4e58be118861e1c0258b411bde1e7c09090c3208d0d3635b8b251012182c4198153166a2cf41a68e85197628d43f784a30e8639ca1a6c153167a278c4f8880d06ae0d346c28953189a23bc4e687ef16ea1c640798d7916810dde0a98b3d06ee2b621d9c153167a0dde3f783518eae2c5216cc3771189080e16c8ac10b7a27341018b1485b3054c59e81250fe62c94322864302a62cf450f89cd13963134653860705b216c41d9835501d222841a890bd0a5212342f28f248c0f191432189cb194e273466485a50b560d7c198833305b20ecc0ce88a10602120475185e5984a071c08d45c58dd60c722dec1530fe62cf22c6d13100162cd42bcc9c7167d15de5ab800b166d15663f989cb196634342cb45518f061dfc937855d156115260c186528a43275470e81c10e36158227fccbb03820102277c74b1bc5066e4e6896b0c563eac0cd44e58c56374a257c61316fd0dee4c289e313e239d435e880d06f6149c25744d986722f1224ac4b50b790f16624886a87670ecc31a8631143606821d9ca1f164a190c0d043a78746037c35b85b086a32c943228643143e116c4b6420582a62cf459280ef189a0e6466485af040a202c1b2420582a62cf459280ef189a287c2d88205094a2c52102c0ef189a16bc3228643073233243c981db124e23340d088c3033a0d441af84bb040a0c021a8cba113aa32fc0778c4d0b5e191432186a70b620d444b6820700620e9c1144203964a03bc0a98b3d0732332462682010b5e16c425286450d4e3cd450f82030fbe081c1af84070342076c5d088c3119a27541148cbf074f24e41c2cd6d1981080e5928645189a1a9c6648153167a0e6450f896d040a0d44199830109e1080659d8cc9164a03bc0a98b3d07321f841b082231122101c765858d0b161f746268a1f0ea209e43c889d313aa0e1429481a103b62f8465f84a315b20c7410087150eba2cdc394872709b2080c2b443859992054c59e8b2501de) (ReplayFast.packedGroup 6 0x54c59e804b224a16147b28084840b0e4c0a98b3d0fe6273401983a115dd01160258237008a2c0c1a082d70c16081456083ab216e09841494205809608dc16b860b008a2c0c1a08451040a0494671867f03050b5e0a98b3d1676012c1028237167e01943f989d51c3a19ec59a8dcd162901160a98b3d009608dc59f80650fe6273402282d715dd0b86518854285af0ce40a98237167e0194102867b167a111c635906d022a0b1c0988b24846f081411b8447108220d47cf8b3916760b5c399873709a10b5e0a98b3d0096210422383c503a632a457787f303b225dc581832f139a164466481dd143e0a347dd83ab15b22b043de878910260fec25d83dc8527060c6714291830636c211bc20500960e4c11b8ad9051f096c146c4471082239c127c1dd078908de0258153167a0e5c1cd8aef1582111c42083c506722fca102ce1f167e111c8b7883284074604890411d9396310c4e98be10239078620a84b50e2608d41b886a283bf060c670411d8f3e164c2628cf301a31cac37586d4815b0aac43984ce8133178c1d2864c80e70d044d4806b861e0fe2025c0730096077c0a98b3d00d62d04039804b0ac619ec3cc809915de1ec405687cf104227c465d87f302a62cf41cb839915b20a3c560406b80962cec03986b5103a1a943e08b390f0e1632025c09900d62d04068804b1c3e2cfa068c153167a02645778b3b01a22cdc5c189cd00d62d0442389c7167e00cc6e18b0281a301ac0558b4080d72cec0398099138e2cfc03287870f222ce414681e100d6034408e820300ca2cec0a98b3d00e61e643a28cbd1f2631f459d8153167a026457780651706274c5f081c90e8a01cc3cc8a1f09220be4861872a84072cdc3dd820187560d04655411d938e2cfc03580d103f6026459d878716721bd414687910f261ad450f8625023a16942f183cb0db6166c0c3812100f214bc4db8989030504864688514823b271c59f807316761e643c98b250c8a0a4c4e689cb1886329c41188210392080a068c153167a02645778073167601943c38b390dea0a340f087910f261ad450f8ac1023a03441fd90d1024208045928ba1049e27343f082048403169425a83cb0e261c34111874318263d8a090c06502a62cf41008c7d096a2eea08ecac10dea01cc04c8aef0c4a1b4c08e820107c63fe40c182b9240a0fd42ae900b1bf901ae04c8aef00e62cec4e38b3f00ca1e1c59c86f5051a07843c8879300d618940908ac1023a08047fc86650cc20ae490283f50a2a1574805802325123fcc04e81f705c624fa100cac100ca054c59e8a1f164a38145d08c5f139a162c1008c4d18ee16d42618054823b18940a98b3d01322bbc1fd880d023a278a090c06b0c4a054c59e809900e62cec4e38b3f00ca1e1c59c828d03c207ec09083fb05ae31f2090c6f508f211dc18383c1143a0b8c902855d20163fca035c09900e62cec4e38b3f00ca1e1c59c828d03c201ac06881fb0dbe11e423b8557078215fc03c8a1c81a3054c59e809915de01cc59d80650f0e2ce414681e10f221e4c50f8ac101a22c947028ba1139a313463b8cc9040a0484261858b112201b44058929006216d2068cb3b02a62cf404c8aef01a233244e6829083c3054c59e842f089a32f43dd8b3681a31bd41f1818301a207842598515039a0ae411b41e18e26173411180df0ade0d8419683f281a3060c03b84b50b9a42342b780d107e501ae04c80730f32271c59f8b3b0f0e2ce437a828d15de43442088293139a274c4e589b51886208c21782d5162a0b842b385570a5e14d43ed89890f0649cc18b83e7003607dc36e847b03c205240358ac10d460482170c9c7167e026459d878716721bd414690d10526273458a8aef07f631dc40687910f26019435a8a1f0dbe07ec56081210b4a12d41e587130446388216ac35116750a4e4e38119167d0a360328b3b02a62cf450f8b03051a0a4616b87f0851f096c5be41df8626077c2b1801a80e701cc59d42898e9a45ec3738cd71eb23ac40e4856082e7459c1c8416180ca054c3f88b3c80e715e404c8aef143e32e41bb8b41023227341468c7719922c0c78381610f2601ca0b0c0650812130c5928183095e3382039ccb900e6026450f8119139a272c1468c77194e2c0c78386f50efa1dfc15f8289040620341fd805d07e60734170850f170e006c38981f7051e0a4c148847280bb0afc15c805d003614140b081728407287c3c8819d113e3324032809915de1ad440583cb0b4a161c102820306ba314c19883010236135c58a4289857e0ae40da801b0a0a05840b98d7682430804102411980ca16f2039c153167a0264577811900960e5c1cc8b3f15b22b0442684431bae2cec09080730afa12b2090c84d0cc619a47448667084a25fa039c153167a07ec36f812100e62c5208cc44705122d0459d85bd167e026450f828d02310a2614484471682054c59e89fb109a10bc62d845d0cce1b7c33d8cb68513375c426857d225d06b63c88596823310ec581409996760264581843b059502660a98b3d05aa0e9c5a0806505122cdc1a887f11396310c1d988250d320e9c5a082d502a62cf41448b37076601941a887f11396310c41188770f320fb41e48339139a31dc50f8357164a046488c809919be026c0d684450a0a048c03c8f7f0f010fb6032854f13e232ec2de43b382a6)) (q (ReplayFast.packedGroup 6 0x297437b91670de1008610c821b07f246042088020828302f41a086f514ba0b042a8413d808a0d0405e875b0c0a338405883ad194a1dac5da40bd828207840d5813d075a09dc65280bd10ba1c0474d814103c206ac1d68ca5017a21741a087010fd6127c5f98152817b3bec0348053075a329413b843b028207840d5845501623b7c35b8045027a0d041e488dd195a18341fc83fb04ca2f1406b80431d3e073c23d884f0c1602f44ee880c83c33bec03480531dd906ae2d18e8082a744843be413d9df601a4029895e824300b40178364818b039c586409181622da2041c4f909e6169a032c3a506721f640828b9680ab1be437985df10ba0e9409e404b86660c72022c091167e20cc0418b37008a01545778091167e054c59e80650fe627340198b0302322cec0258f1d01222cfc0a9804b167a01943f98b351682275470e89cb1886031401a88d9162903160a9804b01222cfc59e80650fe6272c6218b41121a015457789cd18ee1e4c59a8ed113aa387450f80c5076a068431f86bc823311048b740c581222cfc0a9804b167a01943f989cb18862cd45a090ad035501160258083008a2cda048c04b01062cdc0488045808a1aaa048c0c501062cdc0a98b3d00aa2bbc0258b35017e2d0408c839715b202444f88cbb0fde1d0c09081618916096c8368fb7172604542dc412182a62cf404889f119761fbc3a18c5901062cdc12d842f024241b408a8eb5172504660a98b3d01062cdc3f989cb188602fc5a080c51676363c59c86fb0232104c21d834112ee0fc41f1805d0efa1e64727411998862cec6c78b39194e020c59b805500962cd461c882119ce096c3cc842f1fa6383c7db40f3808611ca062c083166e012c33d8f1d017f21048128ce5180d020e59d8083167e02fc85d8b410096054c59e8f1d1bdd02fe05f8083167e03144208bef162a03cc59c881318b62fdc29c85e881e7054c59e874b00aa2bbc581832f0dce1adc53840c5962a01540a98b3d00962c0c134826716822cd43a587ef13a6272c4da8c43138628348528b3b011e1e7c2ba88f51d9102fe5818083167e1c5c02a90dd162a031459c8153167a012c59a874b0fde272c62189d317c227344d286e7168209a447587a91aea2a247ac89c3141a099c1ed86d5041212fc4a08d60810701545778083160600cc4e68118816f0be42b040839676054c59e804b00aa2bbc0328b83139a313463b8083164a202430580b7143e1e443c986b7189a25b42d786eb0dd20ba205bc54b1019020e0a98b3d00ca2e0c4e58ca701e6020c3cc879f168202dc3f08bc91c12298205bc05515de054c59e874500ca012c5c189cd18ee03cc1338083016e332459a8a1f0f2605840f78c7d06ba189431f845b03b62e2444d80be82c301545778153167a01940258b83139a31dc3c989d51c3a02dc3d08b35143e1e4440584de816f012c7688b34810703cc1338cb902a62cf402a8aef00ca012c5c189d317c226d44e68c77166a05843c887931da2020c0a98b3d0e8a287c0ed84eb05da092439386e9063a02dc1a08be482c3012c59a8a91162903ce65c80f304821c5c04181e1068210ec032804b166a054c59e8ee5168205841c8824f10d503ce1a08153167a01945c189d317c21d1421c8b3901e633820f0c43b0e2e012c3cc879f168220d40b0c34104be099485b8e83075619e2079c0830305021602e877c80ab08bc59f8055008a2d0407982c7223210bc04240f3845e01540228b411676012c59a8153167a2cfc03283510fe232ec1a58a1f0c163c741bd405582a62cf40258b3700aa2d0478e8def167501561178b3f03c205844e68c77166e0ce41088b3900962cd40798447183e0b2c08a8b03118e1e4c02a873d058d015659f81611396329c4e68c4d00962cd40a98b3d143e2c9451a87911802458c2408054845f0b546068b4104222ce459d804b166a3c742b289cb1886329c1178b3709b216142ec8115127631aa117c79f1c9d084616a8211168208bc6068b3e845f08445a080b50482011459b816113a62f8421c8b3a8423012c59a85651396310c8538b3a840b08d41a28373112643920f0cb3702a60b5c59e418587420ce41c44121885e0e447db8c6b068230e207ec1151ced03263368184810b01940258b3502a632c459e4083810a10ec041408581fa2c0a041c085166e1c0c0418121160603245778205046a0adc59d804b166a054c59e8b3f00ca1fcc38989d3094634947198b148193054c59e90dd167e2cec03280c91c2d048604180850e0600941a38f0705820f8c83287c11842068c8c08121096a1c4c11782110721020e381802500962cd40a98b3d168203f45818f0705820f8c832879903460484041807903c23364577822f15b20e5c77240fd846e2cfc07e82b7856e08d44a684b51fe503f611b8b3f010a0adc1e480fc846f021459b8153167a019411b89cd0fe20b5e3a58b14846f1c0c0198aef046a275a102c085166e054c59e87430629080e0d18020810b01140258153167a2d04042842f04062cfc03287f32086272a101c085085e054c59e804b16821c0c10187f31396310c6538025224a16147b285d5104e12e43cc8d808407054c59e804b004a0e4c1a18261224a0e3455a85851eca04543a1904e810b1c0c01283431cee098408a83890726021459f820516063c1c1608202810b) (ReplayFast.packedGroup 6 0x2ec5628d5f15ba01a4027862b1b2a26144c18e7912d63fc47d285fd0f0e0c2a024c02716a203347ad80690f0e44d45a74039819a00643cd80bb0071009e049802704ce1c5c05880bb00d21d3c06680190f361fb4059805301221b1c02288450b1e351c4b280b5088e01245f082411bc22fb2029c0cd00321e6c049802704ce1c5c05d806901661314029804f01021d3c1dc80bd10ca28bc224893309d2128c06e8d0b025e27c4616842f06720e2c38982350dd904be04980270e2e02ec03480bd10ca033400c879b016613143a7813681bb024c0298027009e13143a780cd00321e6c05d8069016602f44328a2f089224cc27484a307720d2c96390e10306173431290b5039e037205ec717019a00643cd8fcd0126009c3a780b301cd02c604980270e9e1c5c06680190f361f444ba80b100d202cc05e8fcd01cf385441040bd8126131406680190f3625d403480b30fa21c5c058802700a6013c3a780bd01ce2194517844913ba24cc7fd814313e23c2c506890d055604bc1f58045080630fa0a1c093098a033400c879b12ea01a405987d10162009c3a78717026f316463280dd025e1daa029c09300a602c443480cd00321e6c09b808180320efc0664027804e014c0588869019a00643cd80930102011430a813790ca2b0a040c02700a602c443484db0125014e0498869019a00643cd800b008a427c05d8ac300d202cc3158958804f009c029800b0b1e0112029c093019a00643cd813715b62b842ba8a0b22da009c3ee81250162014c3cf88211ce227c44f989f5133626d470e872701021f6c93b806905da0f5a09bc0cd02da0062029c0cd00321e6c0298f5b1e39014e06680190f3600e60598068804f049406680190f360ee404984c5007202c4013842f06720e2c08a85db18b227c404080690166033400c879b0162024c33b8053168d020606680190f360202029c0b10e2e033400c809310ca3c2c39e8ae08073033400c879b0126002c0228845017601a405980390c562f444ac8ae08073033400c879b1ad22b6a013c093019a00643cd8027168e136c33b804501663d6c034402799f2024a00cc039004e02ec0348053003204dc42280b101260a745938865165205bc022818d1d5d04de00c806900a62c9c06683b9012638bc0598143165201143058958807300e40298069017704dc0664039803203343f68039012217ac96040398032033401c8069010311944ba403980322074049829d165a2afc5938a1b019a02f4073808113b626144c187870f261e4473c8c771656231c37a81db0072249c56b8755227102060a180190102033200cc0cd109e0ee4717833d00a60064058809302862ca402280bb18b227c45028b2c819b02f4066833d029a014c00c8498819b033405e80e702aa08140aa80b1029a033405e80e700d2014c5768b2d053a2c9c019898313de02cc4ed922d11ee363c38f82551656189437d82a282ab21140aa405980b211ea0a6c155108a033405e80e7029a29420b7c459053105567c480cd819a05540a18599017a2e6a0aac0cd02aa107c0a14155819a002c0aa8f5b00d202c405e80e715e202cc11989ef1e1505560668f5b00d2002c05880bd01ce1ad40aa8f0b239a08cc4f74155819a3d6c03486b5016503360aa816f0d6a033457680bd01ce0cbc59480930d6e3ca46a38961137e00cc5958069109616a2066c7ed045e024486e804502de01a431586b50166024c1098959019908be7c3806902de0114049821310ca033604980bd01ce2bdc01980cc842701140b7862b012602f40738af316a200cc0fec9831b2905be0aa816f03fa0b3c57641fd82aa07f41678b2883fb011400c80b1017a039c19e803312c22554049416f82aa011404980bd01ce2c9c5788b431f0e163c03480b3006625846a3415580a601a40aa884b0b4a35a436486d682ab014c034884b067a02f40aa80e6812702f407380931626014c034833d02de07f45cc8268840b321c13441fd81262c4c029821282df024c589805300d2212c19e83ad088e252470f8a690ac607f40b783c50a86106c14681f31d5636e20fec0931626014c0348e3d067a17aa049c093059e2c5a049c09310963e32049c093126e02c40fe814d81620eb4661875f0bda096c02b8d37029a118c29183cd008907f604980bd01ce004457580cb86720eb47898dac812702f4073822f0126427c0588011077e2baa049c22f00d22c740498845009225a2049c069163a08bc6af8ad51632285c1d686b5017a039c058879f002235e457589f113de0ce44cd896b1e2609bc12287910f26180c03c84b503fa01142cc8093216a04bc5e180cb16362fb420d8dc90482081437641fd83fa02f4073858f0c56191a117cb1900d202f40738b1d1ad205b40588aeb0f3e087601989ef1af1084e09b8068842313142c78d5c8413058c0db41e1801601120e7cc5906f506de24e86290c0106ae31386b0827b084c2c140cd92c23dca05ec341017a04f42cc8ce1075a02f409e83410b321fac0d586f90de61bdc10e80cd24fa06dc2df856c836f04f41a080bd0b321fac37c86f702fe173432b8d76835710ec5d683b1027a0d0477190990716258c0db88dc82e3258c6a08075034605c209ec4550279054e5a28b430dce4a7a0a0c6af1e1504f61d6813d04ee05041d68ca504ee10ec05e83410042))) (q (q (ReplayFast.packedGroup 6 0x2f7a02dc6250fc23a2c03d80b30626352c340805b12a5086e21d83f104ee3ffc23a821b0db10ec6189807a875f204c408831318b50e561ca809c836f25ac4d281b70bf617dc10441b792d624241ef8771055206da1d6c1d5249201121c3cfdd1ace0fa41bb42c98682048c06e92af010a396437f86fd02fe258c20d837684d71f842fd83e084131ddc2fe82a90b2a08220b1c96b02c613e42fe416392d625b4060833502c5035e229826b15c10056223832101ae210400a42639e4e2b0a00ac6f31b62005441b88350e1a1ccc92640d78642035c22382c9106e20d43e18543183d035e22386f3064206141308263067207846d88183075e1a9441583ad070e307c06b8543202a1b445db855507b2265a1d7c18504c236c441d87c30e662ac43868497008e307a1d6ce6d0e7e307a1d3c53f0b1e12ac49888a70236416c2ff43a58c62162464f438d8b1e3802190c38d06422bda1c6c993138e4612190caeb01622bc40f0832115f62e1427243218162271c5f78af10c4a387c33d8dd315d5066e2c7878d033508ce1a58399046600cc566431b8a4e1f6a09ac67d02690b4618d82d08203040419042cf87420b3a093c685024d0b2e21d82ca80933c1c02440558dee01521c4c5f30ce1008e2f98022870f17cc337437f8be6168a022c62100890dde30e804482ff05fc022417582ea01121b5c50d00890da632b804486a3196c02243478cbe01121a2c611008905de0bb804482fb05f402243438c1e011219ec65900890c56283804486271974022430f8d420112186c69d00890c2e32a80448613194402243078c9e0112181c51100890bd6281804485db144c02242e98a16011216bc59f00890b562cc8044826b189c09a42d18eaa0e1a0b5c63102d50a9619782a48243048427842cf86720c0a0a9c23702a50b2e1d58c10858f100c20c42bb888e0f12087c10f16590ade2238c9485630ff406342ab8eae0dfa151c39b11f100b601682e88533040c1d74001800211f214bc63d010900be017852880ab0cfc02a42019bae0802146c5bb052d057e1d0815e84f720fc5f842558eba122a02ec2c100b903261a380c8849f09ec0c142498a2e044a11bc471024508ce90d80c4845f229408942199c72048a109cb71016108162a9812e840719ec08a8f2083b309e46e98b9113962754320863f188638743c9890d006a0f1a0eac61b0089073e30f80448347188c022418d8e960bd426289cb194e09b482987b30f6a0b420b8c7450e4d05be5b180c71bde2d5200cc0190a8905b600c85f8826700640994005803200120b3c01902cd055600c8784829b00644de414980323bba0a1c01923b504f600c9216826f0064865412f80322b8a091c0191691044e00c8a3281bb00645ad40cd80322d82065c01910a1031e00c8b668187006458f40bd803217c205dc0190bdd02ce00c8b2e8163006457c409d80322b2a049c0190ec5021600c8b528103243423540739e42163c061905b1242259c2ff4017802e1ce2035c033139900867938b4a801711441a080210722002c10d875917b20c2409e806b04ca1bcc3f58713092e036a035c02114c1002e1a0845100420e44005821906120f9c4b1400b804201ac005834108a20e2c1c8873308ce380a005c021068211440358ed507f20e2c1c8800b0226024c13280a100e501ae0108a61068211441fc802107160e44040806b022601ca035c34108a200841c58e770de601ac387408188a20d04005809f0142024c13287c30de6157c5e4407388ce1b82035c36b0b6d008622883410016008403583f08043002c1a08451004201cc1868bc908360084005834108a201cc18688471c0501ce4b182c500ea3502010c4510682002c03982bb004101ce8c0809280430084034c6a51ca100e600c8674804300e41a0800b08a2008485b839303fe045403487f31396329c08a800b008a3c9c5a2811500161e1c1b440698032002c0228a3316b63c642a28b490b1e3c844b08c5912d617fc2fe878f0eda25b473a80c7010500e62288341001601a401c809304320e4404090b6807311441a0807307221bc41a0845100e60e441c580851c0600e4184809c80730d042288073071602147018039013b119c1f8403980d20d04228807300160b1403a80390046036c671407388a20d040058171003204540428bc90cf601a45b384510682002c050807306120ac485b8393013a28648b38d41034a3a7c09881490b362cc204ec341010a380c0058451014201cc1848e82810b01a42288341010a02740588c4f12c502c60058d4100ea068c7468758813b00643cc8b6708a20d041c8838b04822ac41c987c316c62d5454c83fc810b01a422883410016024c10c80850721024e1f8820307f102161a0800b08a2008485b806901030eac091406988a20d04005809f013a01a40ee81d5179248e422783f300423a0a034c45106820e440348bc91db2076483d406980320d04228838b07260e441208b6716ba1e6403483e504a639dc5728b550e9a31048e14069868211441c886f71e3e1ccc5b1870d0032002c022858f16ce114425184b316422cc471885cb0c15014e00c87ef16cd0126042877e80730e445308264804f2f2470189930e7e318a00cc0cd0032032c00c8027008a16640244027804e163c06680190f362d0c0498b510aea00e42d283bf02da) (ReplayFast.packedGroup 6 0x29044e8842902061cba1f2c34121910ed637a8f071cc6060c74586f510320fec86684b50b9a037c1da404b8662012a0a5c02502061bfc0f08f6f1e4e12e408a814b04c22dea1f0c7010b650f763798e58879b1dcc57e43cb8fee272c6538d73164613043468ec0870f0b542e482d5075a0e1c2e343c78e86364406b42c986d60b2200bc59d0f72005a1e2c2e900890efe3f482531a090ee60e4909080ff098403f437b8d023e4a0b1c37b02c612d474591be876b1c34389874304461ab21d9c12302c309e458b40d58d0a20748c582690e86058406a43b18a6246fa1cbc30303a90e461748782868b0ba463d42f385724814226834505e50dfe31c852b0b690dee379888c86db14e42f480088287031c05880c5080207840a18c3f03ea048a1a8c329081e0ae47f343378dea07ec196844d01f2103c93240f983f6021c19a82e921a203e403d4335a4e6262400d82d7061e0752196c3030c322624173424b8f4e092a14bc6fb0f760a5a18fc77d05d201ea0f8c123003207c436240f982ee27140d982d701f20bb402240a78d1e163c26280a685cf021c16b82cd86060b2618681d4856f103c20889b6841b1a2c344881f0fb649dc177820d02010ad64e58c430d0218ac27f42b385d2075214dc7450b0e29c214bc3030ef90926808868504f21d442ba8a251722274c4e58249136a329c2e99003037215c464e83c2851b1d243a2812e84d70cf4847423f86960e5c102422587322b3c5628ac915861a146f742218fde084c14b821587322dd4564421180162c3a004c0090072271c06341fd82fe0dda0d8d1510bcd04de68884e6810f0c24185807a8107096c7db407382fa0c3c1f987e906ed016e1ea82b28013037403980850dce002404881e100b6021400c8211018501ce03986f30012024401c80c70106021c3898137042a08fc1738bcc826f1bcc389808303c21fac86e837f0d9e08fc03a82e707122062043c0cd0de60784043870b0362040c3f581fd026e08841bf84d30b76433c872881883fb1bcc3f585850186128c0f08123030602cc31385ad189a07f20d8c1e1085212c44208811102606c41c440878de6210418f40838de61d74699852304b62e0438687c30926132c1128103008e0e42039c00901220d2c00a400980b6037400480b300e602c404180cd0032048c2c3808713020692041c1230c4a18ec7de80c680e7002405980dd103a020c0628039019a01cc0634087988623bc3b388208107021c0df80828413096c2d041bf8de61d740db825b1a4506de3ae86f30e1a47cc5c0408381ba016c00480b3010a1b9c80089f1056900260a1800908262064312833d019a170404141a59b9a030a041c1230d02020a004c009034a021437988191022108c2128c5b096a1c34389875d047e34e410a8e82834b048c06e80cd2336030a004c0c501ba016c00440839f4e030a004ce8b06f202c4041808502c6002409741638de61d7476e408382460cf43408e8b059a0de4058862502261b9c3d480cd0f12363c4f7890912d62694104896d0ee213dc0db826b07fe0f42040c347076101f624a806480e70d2c00c81230122423c6c786250289016e3f087df02460374089805b024a020c0598073018a0cdc19780b100fa031c3c7878d0c76020400c816312c2260c4f78f27022a307c0d280908103031c05981e10122048c31d832f01620eac19b81250fc21f7c480829b12c2260c506871b0fc2006404085d880fb031419780b107560cd419b80b3024a048c089842323d209c403280df046a01f423f836d114200640df82d7062a0c4c1d641bf8fc2189c6c28953194e247480185ff037e046a039c0830166016c09180dd003201cc146814285371f843ef89f113de3a1463b89010b5e20341a980b0851b078404884131032189418980cd00ca05146c7407380b6020c059832d0246189c0398977056e057404885c1033d01ce09180830166189c02d8019024a1f843ef80dd0226031c00587870122003c4b0898313de01cc80181a5921a1c6c6ec846a8107016c3f0812301ba044c0d2828d0536483c0588331066600641648819018e002c3c7862b01050b2602d81a50536104c0a1429b865a031419783ab0162225408490f721c212d4351428d834a016c19682d5051a031419783ab016222540848616851b078404882d5034a016c091920f01620cc4199868508760b244f889ef18b231dc146908f018d0a3609180dd02263b442b580c3110e0c020d2c05b065a06941b4829b018a417c19780b0834b016c0d280c5065e0eac058828d00aa0f5471341a58c4a016c3f080dd0226483c0588331066600641a88977018e002c3c78083834a030c2b58083060217f428f888686a3006431287e101ba05742ff896b13de050c86e80911ef6033216fc68106f5016e02d8142856b0064758406f85aa15bc2e684b300de05fa14dc43b06d20d448688d7700f60fc416f82b5085205fa0d2c0c70fc237d420489dd02aa247440a405b80b6031419780b1181a02441d08423065a048c40c85c10c4a0de40d780b30c06366418989530d02320a02dc09d065a048c209843b12ee206440983f102ba06946e58625108202442e0819f00b60c4c14d80f280b7104c4098841012220644bb81a502ba0cb421d83f1074202c402d82b50765067e3f08681033e20821d9c17f0686)) (q (ReplayFast.packedGroup 6 0x28e00f89c7008a09ac05180d704d245fa067caf100222c12051c01f008a0cf401489c704ce09ac1c380cf0bba028c3f789d3139626d45f08c4302a6339c41084451e81028e12a8209028e020a022c33d08a6206462d84b505d2028a00fc029138e03b40228b4715ee2cb434085890c4e04441d5816702c62b8495e8f7508260d0400f4163945e17740c888208223271c0228b4701da2cb43138af70eca07043f78f7515c206dc1284045805204944e3811102c607a406b80451d4a08fc7af416381da04440b1817f938e09a4578821902fe2c120b1c6f501ae0ff43cc8ea4822303b44e3811102c61774340882113e232ec13c8b130c4e05120b1c5dd162e311413c411181da06dc12887ef13aa387408886811d4a37bc50883f9163104460db89c7022103b601480ed138e2d1c340804c81db271c07681af03d2058c11f82051f062bd20f4c27d15e208647a9823f1c7d06be01483ab01da1a7c2a380630e8627443bf87991a523d4a0b1c029024a011634080d7008a0dea076c9c708a617747a989f119760ecc75280cf82c60942022c7a70f4a14dc3a88b911c46462c0dd8195078500a6022842304e208f42018029159201141b18ae1073609c411a91e901be271c5a390f5165a0de404b80bd0b3501160148045019e03b4086c16d257903b601480cf008a271c5648af71742272c62182390bba034e1928820819f01144e38029168e2b2457b8ba11396310c1cc8303076a4b2c12785dd190101164e38029168e2b2457b8ba113aa32fc4e58c43139a31341cc86810eea31b4410890d165a0c0c5ac85dd0f5e2b841348b1d01a61582014c9c7044200a41b191e904e20e840678235047a03b416b80811b6201141bb855b0a86106c6eb8de481db088401491e9019e25dc138823d046a037c1d083630672271c02b80ed0d02043475288210ea627c456b8e851f3904363ce8a5315be1d4c14040ed94462d14561827d164e2b6c10c8b050b120e6c7ec8c5f1f26272c3178c430f1603b464b405788461bd440c8fb5035e14cc1c4402980ae271c110802908321fcc4ea8cbf2412272c62189d31a4a26d4134810d01ae05b4958922d15d22c1455d8ad315fe1e746c790ad1db615d434581e905a21f6a0b6c41312ee0d0422789d1211e2fac0b683431de9015e4e38221005210643f989cb04d2043410684130682015c10c8753006e2b5a106d2b1160a3e0c5694057844200a420c87f313960434209834100ae3a9401b8a5280af271c1108029083209a41214029821a099c4e3822100ae082412887ef04b2274c4e589b518860acc6a98029041a15d4644829d15d62bfc58c832f0dce0a6a086c9c70442043402e8239083209a491687f3160a2aec4e689d313aa31344da8cbf15a61d4c57480ef14261bd43b2880907fa2bfc3cc8edb0aea0dfc0f486b2847301741d481b7075e1bd402b8295103202041a38313251208e490e84b7176e0e463be8c7b24de158c85581a2852b316c212846907220ba44f28f550529043637a89c70442043420c82690fe6090c4e58681188620843cc83fc821b06dc4e3822104a21fbc4e689cb13aa31346218ca71c3a163c7a9879f1f9a043450843b195862bc44f48b26836f148c3dd81b684430394110424f867a0b541bb856f07621732110c221049e0ed619e806f12ed093e11089c7049e0cf405e838684b32d1458b8aa1168508861108419076a1a0412789c70fe6272c6218ce71b1e42b41fa890d163600442b08035172108861da8681049e177402b882113e232ec3f9822104130ea4379875d04b208221dac24f138e2b0c13e8af10732377a127c6f508a6039403189d1049e0e4419e91be849f1bd422980e500c627443bf87990a8e1d0c20c837b0769018e7f98429096a040c62d8063178a093c40c43b581ca114c20c89c715e200446ef8b050f320ed2181c4530a8e03943a18af7257a09ac1da879906f50bce37a82f306061862121c9c715862bc45938b0501de1624121908e88a7058c03143b187620752228cdd71955113e21d8a64858b0454843417f938e0d0402e87ef0d1e163c4e58def1886329c659836716850176209843b12ee0d041f18ed714ca0afc02e817e85670ea4209843b12ee0d046e58a650bae499484c82c482ff05f40bb817f05ae006c03d87010efa158c15942878df6096c41088250f3210bc14344498d161582222c575041900de2c48627006d110e3928560883f0bb40d1441d872e0ddc0be801a88333d74102441584f22dd458c441193da2bca1d3c2f905550d9e3478dd91e6e2434217856120da004216cc58715d904ee02782a3027607b408b82d883d727042e2896c821b189c0f585ad0cfa3dbc6ca8ea3021a0d9a17bc6270b5a16bc33e8f6f1e4e364c5368ea309aa0e9a0e0c6810b1227344e589d5038231344b58c43094e387408685ad0bfa243417b84830c11007e4e6801f1395043631c810c88170c4c40c440381022062159c31305650ff63bf877d13a248747f943f98c4e37321facaf5178e2bc209bc4a9094a04dc0ce43f382fa0c3c1bb43f1960e0044579417982f205c20abc52502ad0fbe0e480b687d714fc2a0841c86370c6c1f543ed82ee01ea1f5c1570fb503b62c4869307a218cc07643e996563dec59641fd85ae07f21f3cd31160d005e37a87b90efe167400b8e450eba) (ReplayFast.packedGroup 6 0x20848d181c9064a46cc046811c8567377c1158fcc85631bd43bf82b905520da425a82e912ae14ea154c3ed1aed0a960e28f92853f3d741ca80b081eb10ec07a429d989a328411c423384662c120c6c1c502c606340a9429ba5722bfc0c6c069031903c60f0817f02c6163c37380f0852b18ac593428f939a33240198c3d160a2c240cdc67d03350a064e689cb0066329c13ec3e7160909ee3188dc683631bcc0d84227844e0d92138ce4f0fe509ae2c486311a1a1fcc61984c9139a0b1c63a425784ae055a12ccfc50241095e0b181530e9633ec4aa420b85aa0f72031c20b00c5093e1798086836f058c0a981b709de05fa121cdd90ac108e662686311a9a003a119cb01024e045a115c9cb188631b4340862b121a1482110cb070e962bfa10fcf591d620fbc6ba41438d2a209200fc01f0285086600f823282df007c0b7400b803e002a010c01f0041084600f84608267007c099420d803e1532104c01f0ae507be00f8a5882ab007c0aa41e9803e436a0e9c01f0561073600f9262838b007c8d241c1803e1cd20dbc01f23dd014e00f8052835f007c927419f803e4aea0c8c01f24e1063e00f92108317007c51b417f803e2d72065c01f0195031e00f80c682f7007c57d4173803e2b320b6c01f1661059e00f8b6282c7007c5aa4161803e2d2a0abc01f16d5054e00f8b20828f007c2164121803e2b9208bc01f161d03f61838117083a0bb417482bf01f9045e16a830703a9044600d87011d51043640581ee820f272c62185210c4a0f146bb40fd839a323a07bc4431e6d03c600f89cb23c60842069c30705aa034a072c58f0d1e3cdc1dc818a81a70fcc067c2970f8d032602789d5197e272c62181a103b6230c44d8dc501ed02fe14f87ca8147208c046c2f92531020604682ef063501f63f989d3136a273462689cb0b0e0d240ab907500b901a634c918b038a3a42033c40918fa06640f7406587321fbc4e68cc9189a30dc79a8d451f5e29c425283310666012c18081db080e0482031c7ef139a31342c38f351396329c8b184c513a62f846648c3707323ebc08b84a5060200040ce810705f5015e02b87ee80bb1fcc4e58ca7188637642ac4057801e273201ec1d505da07f201bcd8b094a04ea00fc9c7003e002400f803d181a0244138823d046a47a406f83a10672108c091881901ca189404080b300ae162401b8a26807b01745f78bcd18b614e470f8841088e20d42b1803d00ca150c3798e770d9d017600f8009003e02c401e805d027a007c04880190dea048c0898413087625dc1a08ed7103201240ae86251d161e640cf80b303223d4a02ec01f007a017409e404593de0d9a01ec01f007a02445f78bcd18b6104c299836c807b007c004801f007a06dc042403d903a1744022801f0032048c05980cd06c602c40318627140a136c01e40638ba2033a022c01f08a6002200fc01f181a007c022806300cb271c4208447057620d478f80930f6d011600f8bef0c4a271c86e83211082078440e9025017e1b8c2238045057606d40e980590756019411f87170fe627344e589d5189a25ac6538e1d05ee19ec770406584320ec2031c01f1082111c022806904f630a412b89a31a4221fa022ce1f1082111c41a8045176221041d484471c3e20d42b18c17184220442a181d30716377423b821f0f0614cc62d404587520a3c70f401f938e007c5b28b4d008a108c0318b3300ca2b9c3a991e904e2037c11e8281080501961b1804480c70394022c01f138e01148fe806304d605b2031c045003e271c8fe8341089e27445b28afd047e2b9c52289cd189a1d4c5a680631666162431387751c5a2b3c25183ab0d3e1c4a031c045003e271c8fe8341089e27445b28afd047e2b9c52289cb194e274c5f089770876104c3a98b4d00c62d7c0328b570872090440c8429019205ca032c6f31cb2060c07e8f26808b007c4e381bf00ca011406783bc808b01141de4065803e2c8c00f8b65138e2d340df8686805312cc0ba401f938e00a400f842300fa01548f4827100ca037c11a823d01f612c438687430fde272c621806708161fbc4e58c4307d23d4c140827c80cf20641f080810f323d4a00fc9c7003e028c03380f1021a2d1c59685dd01a627c462c8cbb0fde094412a90a9010503c602e80cf2579019e05189c700ce27c462c8cbb04f22c4c3f780d704a22e048d98f7080cf019c051801f0052271c078826902da035c5808aff15a61fbc2ba89d313aa26d470e907502222c246c78c97215a1122078c0a3138e019c00f80cf0bba35e2067c6f500ba06dc1d780cf01020d1c4079289065208ac90e8c2705ae0e42067c3af036e017437a881918b61094213845f05d20c7c7da8c7b24de2ea41df839680cf271c03389f119760582033c0670146007c4e3816d019d019e4e38b17028e2d1413e875101462c9c13c89d3136a1e245f08d25139a24246648c4d1b1e325c0e48af11446007c014812504ce019c5e08153160a475c390817b14e2164407886ef0549054e7df815280cf1e2464b8d8f15e2288c4048625211e2c148eb8e4d02c6019c1ff8c51031e0f7c1548229119e232c43c843d087e3eb20b1c4e30c9649dc4b8843e828f271c00f805d02fe2c1413381b71c9a08dc5a18fcd162e1fbc41184330239044602e812504922bfa051c029138e028c076c3250099)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c13389cd18ee1e4c4e98be1136a31343a283c90d6a07fc4af8ca102e223cc48a8101086a1a5c0518323063507fe4e58c430f3e20840e4867b085e274c5f082d501fa2c6c5f682f9023906be2c4827a82e31e4c3c884c3034102b600780ad0642084c5798afd15d21fc47fa8cbd13a6272c7c9842f08622f84653869704de2bac2628cf316da1cac375811500020904869838e815b02b4007802b0d6a2e0c0b889cd132600cc0a641718e8a2e0c4e689d31396332401989b517c2310c3c98c3d1622164c3cf8cbd1f261a642b082ef05f205c439587df098a019c18d40f9948a2e0c56e40ad85062c1a007c02b16a22bdc007823f14022b8417989cd13a6272c1e48c4d17c2310c65380f91592077c5b2828903122d6405680f70f6a3d4a056cb510056077c5b2818907922bdc0568b2d236e35348378625027e050416b8f0705821f320a0c3f3059a006a09fc3c905d60df42b08799104503e65a88af7001e08fc50089cb1886274c5f082f3079227345708a2f005607ec09f8b2d047207845b2828916b21bd4165840f065a03e209fcb5115ee08fc50089cb188600ac03185e303f60b2c0ef82b716ca060c347814080c7178c0fd82d5056e0b2a007caf716a200ac00783991592094458e87ef139a274c4e5803317c2310c6538b0b03be2d940c48955043e04445ac400f84ce28bc57b8b5100561ad43f989cd13a6272c4ea8c4d18ee00cc5f08c43194e32fc585800f159206bc4af80ef0472130c0f08b65236e35340c48d0d1aae18940ff813f0e961314031413f806221ec494813f119237120ffc47f098e3a8c612867b022a07f412991f8835f2bdc3f989cd00662c2c01581af16ca077e4c9800a835f003c56487f31396329c62189d317c22bdc4e6803316a2062405680f70f6a377a056cb0b16a200ac16a830707e6094458e919500d22a245ac82cd089a006c07e82eb0cf615848c5400f95ee1fcc4e68033161628bc015812503f60f040568b6503c2211c220800f08ee11ec596840f064e1a946f9411187820cda056c111024a2bdc3f989cd00662c2c4e58c4313a62f84692826716a200ac35a91b704a22c740c4919500d2309405681150f6a2eac8fc411195ee1fcc4e680331396329c62189d317c22d440158251163a2c2c21d804d0cf61a5c4aa821f05aa03f45ac41078d3210cc412406f845a076c467806e805700ac0b1816716ea272c6538161020e078433e858f035d041e015816702c604cc0e28dee80df08a410b831c8057044403781e10642111c0158419020e288c5a18b47046e2b6c5618b830f22083c4e689d313962c1463b8cc917c2329c00583411bea1e4c0d0819d03be33840c1872503fe0f8c2b483fb04de12ec18041df964e18c41d841078832078431587f3139a272c4ea8c7712d600cc6538cbf1c3a210c768880d24120fec08381cb8f22067445a88e11e4e3cfc689410783c218ac1798bd902ba2382015c06f06420784088802b07322b245628ac3140e18ac10a867d1396275465d8e75194e38743c982f104c500ae133806f0642078408881070396288c5a18ac317061e444e689cb13aa31dc0198ca7197e1e4c6fa8b050342298446181150b1e1c9443681ed0055072e037832103c2044431587f3139a31dc40683fb0502298446e8bd8820f01bc22383a921320c840f08b47145e18ac3f989cd18ee08e4936895f00160d040ef406f82660b44099811100de106413481cb0fe6274c4e589d5136a32445f08c43197e1e4c6169209020e3f345a1823715b62b0c7c9869704de1a6428e856100ce0892083c11108321fcc4e58c430566097c1f891a3020d097e20c829a844b0bbc17c82ab0101072e088841904d204cc5a88b47257a280411582fb024e2cb2037c111044a099c099806f0fe6072c7e682370575072e3f989cb18860a0c159829b23462c1c083cee5024e3c2c3cc82b1142101be0888b4715922e84141822b13962c2c6218325185a3c2c0a0890d1042049c29082d7020e2844312806e822304440e5817b047e058c50089cb194e05841d5825f03c2111c17b80f084bf04440e5816702c60a340bd823f0266083415241cb8222072c190825f051e2c1411b820f15b5097e1d5800b068242dc12f8bf304ca3084783428f8222072c190823f088e07841d587f313960a3c65382f784be358a179cb5116162b843a6820e8397044409981cb047e0b420e5c133022209a41798af114463f345a18b47046e2b6c7c98a01197a1a644e989cb0d2e15844da8c9117c2310c83a824703961e4c137872b09ba1474033808085e704cc17987f3024a0bdc0e0829b024e2ca20e0c9cb1886070419284fe85ef1fcc4e58c43024a0ad408882fb0536468c77282f71e150bee3f989cb18862d4457083250e9a3c2c7c982f78f320ac2179c13302224af44dc829b8f3e3b92088c3c105360784190844721320bcc00583411aa243fc5f9885d18420442179c28102c2058c33e838d02a50a0612882810fdd04d645689611306278c7428134853704cc14d82d195e62bdc02f8dee853704cc133829b1f9a2d0c5a3823705762dd214dc2c705360f240998267024a09443f789cb056a0aec6218799248230b415882fd12be18ec29042c7826607140b7429b8266049412887ef139a00cc14d8b06857f08ac58242bb9396310c61689d317c2) (ReplayFast.packedGroup 6 0x41b404191450fce44241708e6c800700340158125064207843f989cd139600cc653803500062c1400590ff04060462001c1e10fe6273463b8df513aa38744e58ca70c56210c33e8f2700060bc201ac325009a00d201bc8ab143500d614e8b2c80570034099802b006a2bc457b805f006e10647df8ae915d602f406a82791ba610bc093862520da2bb42cd8102806f00d402f8af715e2283c099812503b22baa01ac02b001a08fc7df8051006a2d1c5828b17006600da028c39904322b2455e8037939a09e201ac02b001a08fc12d80350fde1d0c5b7801d0a462e0414c8e4500a100d6006802b047e3efc1cc8133139a028c0198080805704cc3f989cb13aa32ec6218e1d0056283c5788af700be39d44868aeb11b200d43c9801280571fcc4ea8cbf015248244e680331396329c6218cc918ee3134006813300c600ac5a38b0515862b6c1a08593162e00b41058b270e42436426180ef1bb200da016cca7188600342c78366805702a400681330fe62734019806313aa32fc9048e1d1396310c4e98d25136a31dc11580d7015a1e4c856802d017e082c044802b121a02bc2ba91b28113022434581e707ae1b3205fcabd0d0a0762056cac9163a2b84192804f104a24347d290950ac102a63f989cd0066272c653800d0de6032c09983ab01522c141a08ca504ee080408a82611e860b5c42e84cd06d6128425890d1052e086a054c1330fe604944e68033014602a4040ca13010102a609987f3024a0ad41d5800d04ee098416b83dc8147049407681c081034ae40ec8afe80c73efc2918b050f323b92016d0ad0f262aec5698aff0aea41d4015868b07ad00ae3c98ed1002742b40d6400d805600340ef802d001b0034009816702c605ec031817307322e0c015818f132603c2031c02b00c6077c031802d879200340b3817b002608fc07c89cb1886274c5f081630e8a00ac10681571f26208c0e4868f0b26087c0164063801a004c01580a9031d004e015801303be00340ab801302ce058c3a2802b02a609e455080691396136c2e9802d805a05fa009c00d02ce05ec015801302ae264c0a980f104f1004e006811702ce058c133800f8116054a006c02b001a0e4c0318af3047e0e6456281fb001e2d5c4238993088e33d40ef8013207a0ca43528dd5017e051a007c06300560034579823f07322b140078415139a272c0198c43194e174c58380e502224122031c0810056003c1908afd0f0e2bd40518b751bde104434c8062814700ac0408321001e2bf43c38af5001a2ba4056841903f6028c20885e306421bd457e82d5060e0b34575809303ae3bac3df40a3941e1d140518aec815b099c0458aea81470b643f784c91bde27344e5869918ee310c1ab408b8e8a09e44e580691886270c08e4081801e1d14006802b047e022c04080a303be163c3f789cb1646329c438811514c1028e04589ed001d023684c8a5c8103003c3a280811a5e00ac0198b1113260532045c00d073208fc01581e101160234567811107790236006808b047e003c3a2802b0fde1e7c4e580a318cd022e0f0800f0e8a02040958b108103003c3a2879f1bde1a6434b87ef139a274c4e5803317c2310c4118aff011a1582006c00d0642084c3f889cb18860f340068af3001e00ac1908afd197a084c7fa8f9303921fc43c38af5015a018e34b802d8dea272c621813f01010036056802b001a00b40ef8b56805b00b43478271001e00b405683c90f4a1e9c2c784151396310c65382431e6d00b60068577015a07841e4800f005600b403180f915ba272c3a98c431f26164c41186990ac20bac3c38b4f0dea02061968c7b00360ba40be8d7680c700ac056800d001e07843c38b4f0dea0cb41a88c7b05d20aa2016c79924823c1c1be86f505ae1dfc0a082b9010d0036056800f005600b435a83c900c62e0c4e68c771bea1d143c887931396329c4e98be1136a25ac0ef8a3b0b1e06840ce81db122a239469d800d15ce0204137824500960c7485982af011610dc080868d05ca0c6412382fe820328ec3a2838d18460b9418c831a8117163c045869102ca3f82006cb83139a31dc6fa87930e8a1e440ef8a3b045a233c0ed81a10b1e272c65389d317c23324133808104de012c0f5800d04520d8405c8871164502062b48691071a2c8a031cb831396310c502402d83c2018c51d810115ce003c5c189cd18ee1e4c4e589d317c21d14056802b042a2ccc261879102e2076c040824504de012c18e802d021a405a040c1e10f3213ec2b48f0706fa1bd40da877f00360ae417340638202003c5c180ad005632f43cf878713a62f844e68cc918ee1d141e486b500c607fc11789cb18861e7c41081c913a62f843a2808100ce1f7c199818904de05e2040c9cb18861e4c4e98be1136a0fdc3cf88210392245421a82f9253202020ffc7930e8a2b5c50584c30f2209bc11240639396310c3cf8821039219ec2178ca713a62f8403182d503fe03f45158b1b158e2fb40c4826f08ae2db2080c1e10056003c05681011476099c5c189cd18ee1e4c4e98be1199231344e58745042a2ccc3c8821704de0c8c112c22d03b6233c02590bd0dd600b41148360842f07843cc84fb1e0e0df408882d70282189448f42158876078401582d5077a2c8c07e82b1098a19ec3cc826c82032e0c65e80a39396310c3cf88210392)) (q (ReplayFast.packedGroup 6 0x1e1c06e403588760d041e086f5011900be04880cd010a1e7c05880c7027a03141338033018626644f78747098a33cc0838e4d0b260342015c00b0196000c0918091005e02cc015813d0032002401f80351af100fe063863b0122051406640358006031c31d86f3019a02c43cc877f008600d404e815b1a9900d61a083ab21fe2fcc4ca80f4805f000c0918091019a02c408980c70b4a030c2ba802b025e1d5400c802f1af227c44f789f313ea1e443c988fb1cf2316463b89b51c3a221c76887db1b9a076c405892700960d7413a87ac805f000c01580c7019a002c3c380dd027a1e64016c74107b900ae001812300160244058800d818e3efc29180c50f320872005c00301220334042812310ca030a001c00d001602ac001400b801a002c0bd802b0016059c0ab8035024229144e58c430b26275465f8ca7139a3324626817b031e00340c580030d6a0d04017816d03d200b46ec805102e606440e680ef1b16054c49c84a5032a04ea017c00b006a063c1a0816702ae048452289cb1886164c006817b005a082a005c00d001600bc57e8b65047e2c8c7df827900d62c42017c00b005e283c57b8035083208143a9804d15da1fbc4e689cb189a31dc621879101123a1c139803e809b106457b8a0f000600340518aeb15d209e41398062805f002c006802b837e08fa008c4330285002e00186b5001a00d403e801115fa2d945678a3b15ce1fcc3a9820f139a272c4ea8b11189a31dc6538cbf0f2600ac3718b33123e06bc0b88d5701de30dc3c8862511863f04036800b03da24a409c8031022a11fc751843b1cee19ec0fe402b80222d9457e807d159e1fcc4e68c770f26275465f89cb194e274c6928c91006a2b9c3a9820f162228ec00680030d6a2c8c3c8804d079637d439281a111860b940f6831912722a340708355005e04a46f6401180fa00d40088a0f15ee2ae45688aeb0fe6275465f89cd18ee1d4c3c9804f0056065c406819503320a8a008c07d006a004402e858f0fe6272c65983410059017601a807d002202b43f989cd18ee02e43c989d5197e48246648c4d001a000c35a80d70176019402f805d08120c8c0338e21101a2afc1aa80a880bb275465f92091396310c4e98c91136a2734626802b157e161c02e87a7121a0bbc05788230cf61e1c2b382f9158e0a1406784e103ee0f3c6cb402b9396310c2c9804f0f2200ac0d0808080bf017c5894065956e2b5456b835900ca355c6868c370fbe121c6e7820700dd02e63f989d5197e48244e58c43139a3324626800d00061ad45648ae1236e2cb46e38d5701de343468a8625087602e402e81a100da243446189290cf6371409c81151cee002c018847f03f902e62038226815b01f401a800d041600463f989d5197e48244e58c43139a31dc06b8011257a2b4c55d8aff0f26164c027802b0f2202040d0840901d62034054c195054502064e58c4313a6324412582e510460bbc1d3402b8fe6275465f8699005501f601a800d0de601f40408af715fa2b443478a450ea63e4c4e687991ebe0e940548aec810301f401a808116ca28ec573858f148a1d4c10789cd0f22313463b896b0f2637d403682a1128e22ec0568b330c623694743878705ba070c1a9848509fa1a340b540ad81022d9401a8ae70ea6083c588800d0006028e2f181fb07560b2c13b8779056d0206051803500fa000c0fd800d075602a43f989cd139631dc621879301020d0465282cb17e60fec8688e87132a0fa2040c7f3139a31dc6fa89cb18860044509868f121a0202054c3ab000607ec2f180d714f205643f8811514fa272a051c07d000607ec01a800d25961a3c1d58ca504020b2c13b811521a20984098885d165a1334651407d806a01f457b8afd15a229144e689cb18ee310c044caf70b26283c001800d00a22ba4083835700c62bb203ec003006a003403e8b6515ce1d4c10780511621020691691b900b901f601a8011024a00340018051257a2b4c5098a450ea627344e989cb189a31dc4da8c911886329c3c98aff00c648b48dc8171186e3764450824b00ba208c17780af05f20a1427084dd0b62309405c811a80c70b541838e571771017e61b807c80a30eac0fd8ca504020b2c13b90d104c20c2442e82d70591013606991fa803b1d74379825b04aa2e0427a8fb7003a391446e8e9f061e068a01ac1bf001900ae84a918a801703bc1c28eda8007000c0b3816102f600340058173174227344e989cb13aa31346928ca71c3a00ac0f0877502da054c0f78751017a052c33e8f271b2a060c46c812d0c4a0a9c276402b800605840bd800b02e62e844e58ca7188600340b38133215a07148538ce7121a05fc143818f04d2158407b8dd9041607a2005c00d0006059c0b0817b031604940a98279139a272c4ea8cc9194e387400581e1088e19f479388d91f02289408a81b90ae243fc08b808304b1002e001816102ce054c13c89d51c3a272c62189d3136a1d440f78125026642b405781c5144a339c46c81bb0785000e001802b06420034005823f1f7e0142005c1e10fe627344ea8033197e482401a804d160a2b0c0058341035e1ee45938f07052501363f989cd18ee1e4c0f08df513aa38744e58ca7006625ac31581ca806b273463b8df513aa38745a38b1d064a210c7c0819b0af5000e006802b0642111c001823f04b6) (ReplayFast.packedGroup 6 0x33d202dc05d005e000442380350c0612d4330805b009d0176017805d02c6059c3a280650fed017602e802f03c209443f889cd139627546268cbf2412019c0348b43168e2c145618b17164e1e4c31885891a2a38c409b86eb01c501a612887f1005e272c653806880cf09443f889d317c200bc0358b4700020ce41d080671e2612d4301406b84a21fc44e68c77005e078461f83fb000239a40de8193012608d48a8809680d3017c000406780020ce405a824125160f5467040659396329c000816100bf078460f81151e4d017602e802f0077024c01d4057945e015c596403b8002315c19c803b183d017600083bb005e08ec12e8713088e307c8de909909622172018c0010e861d343a282bc805f00bc12b8001005e055c08b8163041a059c3a280310fe23e4c65e89d3139610bc2188c9117c2310c1d081c503d232cc296826f128201740bf805121ee180c8de815303f204146678223011605cc18b8a8c80bb1d143f889cd134a1b9c85983d31ac100c6017816302ce1d140ab87f713a62f8402481b6805f00bc5ab803116ca2e0c4e68c4d18ee0174599802d9d0e0fec016405da3f60126000833907423c4c02e8602806300040178b6516222d5c5c189cd18ee272c65389d30e8a04cc35a8a3b00922ccc156897d006213148149163077a071c37a80510d3643dc1f58e6901263af2018c02f00922ccc0998b5716ca2c445c189cd18ee006451d87930f22076c4938c4d006201448fd4031800243dc30191bd032608d406f80ff093611fc0184049800204cc01483bd00a2180a017c049005e017c3f989cd189a33b41398b5104d62cb202fc00107420ce4789860300ba49041e3868f1f25017625a86f5009d0146184807700b9012600080490742014402f81f908420c2c08281931cd2025407f87f305ae272c621806380c60bb41d64063800201d41d08d53085e333c880818480bf0004017804900a2180c28d830904a21fc44e689d31396313463b8be119da016402ec6f500660ba463d809f061a14640e74059988609449209243021e354c3c9801906920f42028c00105aa0c1c0148603096a1734685804f800226ac389823b012501263f989cb13aa32ec6218cbf00923d4c7e682b5210a002a024c0010fe6272c62189cd189a032c01783a1006a180c0248ced009a1bd401982e90efa40ac870926f1c3214e48e881ce809b3c2c8d183250f0e0b4c5a2404980020b54024401d800212d4259870b003900a6000830705aa07e4210810b036617341458028809700040198602809312d4022c369029100fe1768174806b00041d0833900ea10840d38e690e4500ce03c86f505d23ed2005c003001500be11087f1160e272c621818913a62f841108b0715fe13140348b0b0f3e32f405b872a805b00042258192804f389c000401d867e025c90940198c8a0e0a00bc2a30b563b32006c40518f9002e31582de800b0afc588400386960006005800101560004005800500060244006829f025e148c12a801d0f322ed4041400d8006000400581bf027a028c02280508003002c00180c70002264c01c4001800602140058005019a02c40638091001a027414f812f006a02cc2c380c309b60004062805d007100063a384c90f3e0cbc01988bf12c226644f786e90dd62db47268000801b000c04880850016033406381fb01861d1c006813d007e0b2c868804f007100360018085018613140668747024a02443cf800b000a02c408980c704ce00d41cf80b3120624142c38171099219dc4f189dd0d32266c6219047011d002e00180b100161bcc00680190246031c0f0862b019a030c2ba80390e3e16743dc80c50092009a006c0050016000c0918393019a02c4063809101960034097813d053e10ec1a08ca504021fe408a805903c6030c2ba878703e203742c782968017000c00580850246031c0f0862b00560332002c003018e0014016801703ea00e200fc44720d9005e00180c70072001401687b90de6078400180c7024618ac06680170166007c08c867b074a260c0d2401f800a078400180170166162401680c7024602c4062801f006604d200bc005002e00b600180c7007200144c98003019a00140f080c7024618ac042802b9be2030a002c003000a00ac017802d008b02cc0018091018e03343c380dd0d1e163c37980b10682012c3cc87a5074a2584022402d800600bc00280c7007210ec01681b107ba263c399818305820f92017c02b000a000c04880b1018e04f4062803313de37a2015c00300120014015802f009e434419680cf089a093c039402f80060014015813d0a46095412d801d16fa263a002c0030122033405880850f3e00bc0598005018a0134347804a809b000c05880cd012200bc0598005018a00ac0638039009a013e184804e80bb0d4404382a9009f1bd4174832d0669013686882a905722eba002c0850226031c1978033080227bc0838e4d0b260d5c4f188fb20020d7c37486eb01d20012025c0c70c620244410815513de0fec4b58cad02ba0302017c003019a021401580c7006a0a3401c8003005e024406680850f3e030c26d80e705aa19ec21d80fc807f28144f8899b0f3e131405382c50e5500d6001802f01220334042879f018e030c3a3803509b60b5418380e70cf60ddc0bb856f0f0e173406e84b506a201ea01ac0c7006a))) (q (q (ReplayFast.packedGroup 6 0x16c0198095005a00dc00986f300321fbc3a180170d1e18c484480a48033016c4e68c4d19da09cc16b806d0f0e0102009c005001e009c01980130e8a445a009c001004e002c002800f006e00b40098393012a00cc02d802f0fde27344e58c4d18ee310c676879300321e44139803100a2354c2c983d0806f2b5c1cd8abe8063000416b860321ee07e4185819300c603fa016c00515760e6c5694013800a003c013803300b600bc0058025009a27344e58233189a31dc6218037118e1e4c5068e4d0025009e000800b001e00141c98339008a01dc016811702ae04840b681670ea600c42288bf300aa07ec02c805300d2272c3478ca72316009c801405580020ce41c984510a7a1c5c0b381210ea605b40ab812502c2014c4e589d5038a310c6538e1d049224340838500806300b40b3800f02421d4c0ab8045058e014c0b789d30d1e2f8402881b6805b000402280770672002c0078005072600c42288bf300aa07ec02c806901ae00b43f7406986120c3417a81ce80b347446bd815080ab000419c8005072600c4228853d024a002c007813300aa035c099800b0fde27344e5807d0466313463b8c4319da017402c810706ad01665938a531af101565968b47024e013606b87ee80630114018800b00b1011600083390c0601d48d3403180020154005800f0266032c01a860300f2146c02280310fde27344e58c4d188633b40348233009a09cc1a24069801e028429e832b00d100c6018911680d3032c099800b000a0e4c3f789cd1396313463b8c4319da30b4217847507f620343c9819f08660f441ab88c7164d01165a88b2d168e00c409387ee80672b241cd8ae0801700040078005072600cc19c8f130c06002c022807f052101160008661096a024c62b81830b9a342c386400b800200141c9800f00660ce47898603096a016c017802501ae1fbc00582d5008900ce000800f000a0e4c0848a79005243840c18033042236c40b1406781421eec1614033800200141c9800f14f200a40848c0b047a438406b81250fde01f40008339010212d48d34029800207ec6fd400f8002123c133802902c6045c0ab800f02cd00a600080331cd243dc01480598a3609443f789cd13a6272c0168c4d18ee2f840288ced077a01640a64033800239a487b8421009d00a6000848f0002019c065813304ce00141c982511cd200d487b804f0fde025415d820d248200a4019404f80020e8c68584b5009d019e0008251024a04cc1338e6900e20fec3f7818d139a0aec63b8fcd069e284202dc121073605ca020c14f15bd00be573839b159d002e65d82b500160e6c505402595b60e6c5614005800a01ac0174005800a059c0a98751004a00040208156804b00140b381530ea2055c01787f71396310c2e98025085e325c02e817e804b000408b8157020e0e8419c8167031631ac0c287f904c20b5c036817f214e1e2c3c48d8f02c2009433d81870c0635ec18481cf062a0bd40b440418fea272c6538deb1865009e21781e4804b06741e88072802f0b5c006c6f3004d0016017806b000200bc24780d70fe20014016805d0002001400680d70fe2275465f89cb1886274c69289cd18ee1ad401791fb004a457c02d8a2f163a2d645968ae1002e1e3c00c880d054215ac0d083fb118a01040c98dc51e02037c151405b81ae1fc44e58c43139a31dc3c387931c9a28ac59580190b0e041c2ac4017804a035c35a8a2f163a2d645968ae10f1e00640ce81a11186253c6e28041002e3c02020c00107420ce4228853d020e0f6c039402d939a31dc626802d00b50036001802f002a00bc00287f30052272c62189cd18ee32ec00080cb006a180c03c805d07420ce4247800d070202548f883fb03261c8c81989d903a249f46354029939a313402d8c1d00d10036092813300ba0e048af91f1141a202c3428040800b000c01780150002000c0028067005e123c06b87f513aa32fc90480290d6a1694379807b004a47ec8af8273163a2d645708ac90f1e032431b800c80f700040338083096612d419f807b1ff240d406c407b800212d487b8193000212d487b84b3067e042c2e1809700f608d4118837308de11b469f4083800240ac386871307aa0d6c7fc85cd0b8e025c2fa836f06e21424041402980020b540028307005e00a437989ab011200042e685c90e1612cc2f04089800200bc3798005005226ac2478089205612d48e9408980020c1c04b801d0852166c2fa836f06e20c54041c30507b100160018005002a00ba012c7910f1a2d62002c001004a00bc24780d70fe20014092807d826601a415a8a22800b275465f8004804b00bc000807d0106009411a902b067e12d48e9921281070074040c00103c2032c16a80350c060da41a685cd021202f203ec00103c2032c3798035135501ce25e882280b7286c02d406f8c620a5202ec00107420ce402e829708a101b626c800080d7000c00a405b9666016c5804069997604cc0058b0504e62d1a02ec00107420ce414b8dd702be06143fc88dd04c2006c16b804703ba107a002ccbb02660014904827300162d1a02dc273165900be02d802f00ba00040b381630e8a02d44c98241041231040e940678132000202dc05b00ba00bc12887f5139a274c63b8be10002211c0f083a1088e264c167810f112e11d2032c00103f60edc4238447059e) (ReplayFast.packedGroup 4 0x30c0488085003e0b5c4328123010e012405985870cee19ec01e837703aa00fc025400780a6000c003801701860244042802d00a22194091405380060332004c003001100c60018112801b000c0634005801a0b5c13080308007000c0078005002a1f4a000d02b0001013e1ea8000809b061400040458c060002021c1930001010613f80008077057c00040378d060002019c0ff000100c60d48000805f0524000402da37a0002013d0f70001009682580008043105c000401f98ae000200ccf130001005e1268000802b0e84000401386720002007c40d0001002e11e8000800f08ec00040058002000c19d840d076e001c244858106ea01dc07d800503c231bc2208023085607cc07940058002000c19d840d0b020b6c0008003067610342c080cb00020edc206843b08ea010c5d740038002002c00780b50006211c055809318ae099418888bc8007003c06b87ef1396329c0008005001e000c012805f0015000e001800f0016005401d400f8002002c00283930672307c00788530002002c00283930672007c789804f0135003e00080030016001460f81150672007c13381e1024a0e74481806504a2003c3f789cd1396313463b8ca719da09f4010805700de1e4c4068791080a0682007c0710001002e00080050726003c0058027005e)) (q (ReplayFast.packedGroup 3 0x6c00582e303ee011c39d84730a12009a00fc0a1003e011401680271392010c3c0850f006500460038053001a00c431885870df6419c39c801109720d5c75d8ec2803b01740034017800e005400c86fb0052005c03f801d010500ae00180910196000c003800d00a6030c091803500ba18ac340802b016616240d58181130a0fec7428bdb008500ae0228079003200dc25a8001009e007c6eb802f009a14cc39d401f800e01e40334019837e001e0068003007200340298003000e07840428993024618ac01540078006014c00380c30122136c0424017802a004c00c8036800f000c00680390006014c00380930082) (ReplayFast.packedGroup 2 0x240038001001e00141ee8015004210ec6568ca507c6036c011811f11b90006003806b0006014c0038019005629e40618091002e02cc2c38061003a00043cc87bb0ffa045401d4001801a000c003801d0d1e02cc31880c50022002c00089451b01002e00380150026006400f8dd708a200ec02687f9004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h54 h58 h59 h61 h64 h91 h96 h100 h107 h114 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3100 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3900,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R Z2300 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z974,Z3980,Z974,Z974⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨Z454,Z3570,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,(R u121 Z2531 121)⟩,⟨⟨(R Z627 u69 69),Z3758,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1359 91),(R (R Z2062 u100 100) u120 120),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3922,Z840,Z840⟩,(R u96 Z1519 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3424,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1006,Z4004,Z1006,Z1006⟩,Z1687,Z2412⟩,⟨⟨(R u91 Z512 91),Z3629,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1189 u32 32),(R Z4111 u100 100),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u54 (R u6 Z1915 6) 54),Z2610⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u121 Z2109 121),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3294 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3940,Z898,Z898⟩,(R u96 Z1564 96),Z2345⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4023,Z1048,Z1048⟩,(R u43 Z1751 43),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4139,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3837,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1418 96),Z2156,Z2847⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3324,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z939 91),Z3962,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1620 96),Z2366⟩,⟨⟨Z424,Z3514,Z424,Z424⟩,⟨(R u70 Z1091 70),(R Z4044 u120 120),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1812,Z2486⟩,⟨⟨Z586,Z3718,Z586,Z586⟩,⟨(R Z1293 u58 58),(R Z4162 u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),(R u114 Z2688 114)⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,(R Z1454 u61 61),Z2261,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3158,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2304⟩,⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3984,Z978,Z978⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z463,Z3591,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,(R u114 Z2577 114)⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2070 57),(R u54 Z2756 54)⟩⟩,⟨⟨⟨Z35,(R (R Z3237 u59 59) u61 61),Z35,Z35⟩,⟨(R Z868 u50 50),Z3928,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1525,Z2331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,(R Z4008 u120 120),Z1022,Z1022⟩,Z1704,Z2424⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨(R u96 Z1200 96),Z4117,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 (R u91 Z1406 91) 96),Z2124,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3944,Z911,Z911⟩,(R u96 Z1569 96),Z2351⟩,⟨⟨(R u1 Z386 1),Z3475,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),(R Z4028 u120 120),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1763 43),Z2462⟩,⟨⟨Z563,Z3680,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4144,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),Z2654⟩,⟨⟨(R u7 Z706 7),Z3854,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R Z2166 u122 122),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3968,Z953,Z953⟩,(R u96 Z1628 96),Z2371⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R Z1105 u118 118),Z4049,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1823 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z599,Z3724,Z599,Z599⟩,⟨Z1303,Z4166,Z1303,Z1303⟩,Z2016,(R u54 Z2703 54)⟩,⟨⟨Z752,Z3879,Z752,Z752⟩,Z1465,(R (R Z2270 u100 100) u107 107),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),Z2311⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,(R Z3992 u100 100),Z990,Z990⟩,Z1661,(R u43 Z2395 43)⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3769,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 (R u43 Z2078 43) 57),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3257,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,(R Z3932 u120 120),Z876,Z876⟩,Z1549,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R u114 Z1725 114),(R Z2433 u107 107)⟩,⟨⟨Z535,Z3651,Z535,Z535⟩,⟨(R u57 Z1225 57),Z4121,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1410 91),(R (R Z2141 u44 44) u58 58),Z2821⟩⟩,⟨⟨⟨Z162,(R Z3311 u120 120),Z162,Z162⟩,⟨Z925,Z3948,Z925,Z925⟩,(R u91 Z1573 91),Z2357⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1796 u100 100) u107 107),Z2468⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,⟨Z1274,(R Z4154 u120 120),Z1274,Z1274⟩,Z1979,Z2664⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1436,(R u43 Z2185 43),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,(R Z3972 u120 120),Z958,Z958⟩,(R u96 Z1632 96),Z2377⟩,⟨⟨Z440,Z3545,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,(R Z2511 u50 50)⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,Z1312,Z2023,(R u54 Z2710 54)⟩,⟨⟨(R u96 Z768 96),Z3883,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),(R (R Z2274 u100 100) u107 107),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),(R Z3916 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2320⟩,⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,(R u65 Z1676 65),(R u43 Z2401 43)⟩,⟨⟨(R u43 Z481 43),Z3611,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1170,(R Z4107 u100 100),Z1170,Z1170⟩,(R Z1902 u69 69),Z2595⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u121 Z2096 121),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u114 Z884 114),Z3936,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R Z1559 u27 27) u32 32),Z2340⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,Z1746,Z2439⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4135,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1949 70),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3831,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1414 96),Z2145,Z2843⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3320,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z931,(R Z3956 u100 100),Z931,Z931⟩,(R u91 Z1579 91),Z2361⟩,⟨⟨(R u65 Z411 65),Z3508,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4039,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1803,Z2482⟩,⟨⟨Z578,Z3712,Z578,Z578⟩,⟨Z1286,(R Z4158 u120 120),Z1286,Z1286⟩,(R u71 Z1997 71),(R Z2668 u50 50)⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3357,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z966,Z3976,Z966,Z966⟩,(R u96 Z1637 96),Z2381⟩,⟨⟨Z448,Z3564,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,(R Z1320 u122 122),Z2034,Z2738⟩,⟨⟨(R u96 Z781 96),Z3895,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1480 u125 125),Z2285,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3101 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3901,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R Z2301 u61 61)⟩,⟨⟨(R u7 Z292 7),Z3376,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z975,Z3981,Z975,Z975⟩,(R u1 Z1647 1),(R u43 Z2387 43)⟩,⟨⟨Z457,Z3582,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u121 Z2532 121)⟩,⟨⟨(R Z628 u69 69),Z3759,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1362 91),(R (R Z2063 u100 100) u120 120),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3923,Z845,Z845⟩,(R u96 Z1520 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3425,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1009,Z4005,Z1009,Z1009⟩,Z1693,Z2416⟩,⟨⟨(R Z522 u107 107),Z3632,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1190,(R Z4112 u100 100),Z1190,Z1190⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨(R u70 Z667 70),Z3799,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),(R Z2112 u107 107),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3296,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z3941,Z899,Z899⟩,(R u96 (R u91 Z1565 91) 96),Z2346⟩,⟨⟨(R u1 Z382 1),Z3470,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4024,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,(R Z2459 u64 64)⟩,⟨⟨Z559,Z3665,Z559,Z559⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4141,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨(R u7 Z701 7),Z3839,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1419 96),Z2158,Z2849⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3327,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z942 91),Z3963,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1622 96),Z2367⟩,⟨⟨Z425,Z3515,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1820 u44 44),Z2487⟩,⟨⟨Z590,Z3719,Z590,Z590⟩,⟨(R Z1294 u58 58),(R Z4163 u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,Z1459,Z2262,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u54 Z3178 54),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3905,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1502 u32 32),Z2306⟩,⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3987,Z981,Z981⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z466,Z3593,Z466,Z466⟩,⟨(R u71 Z1150 71),(R Z4086 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,(R u114 Z2583 114)⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2072 57),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3245,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3929,Z872,Z872⟩,Z1526,Z2332⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4009,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1716 u50 50),(R Z2429 u107 107)⟩,⟨⟨Z530,Z3642,Z530,Z530⟩,⟨(R Z1212 u120 120),Z4118,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u91 Z1407 91) 96),Z2135,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3303 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3945,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1570 96),Z2353⟩,⟨⟨Z391,Z3489,Z391,Z391⟩,⟨(R Z1056 u69 69),Z4029,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,Z2464⟩,⟨⟨Z566,Z3684,Z566,Z566⟩,⟨Z1269,Z4145,Z1269,Z1269⟩,(R u7 Z1976 7),Z2655⟩,⟨⟨Z709,Z3858,Z709,Z709⟩,Z1429,(R Z2167 u122 122),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z3969,Z954,Z954⟩,(R u96 Z1629 96),Z2372⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨Z1110,(R Z4051 u100 100),Z1110,Z1110⟩,(R Z1824 u44 44),(R u57 Z2503 57)⟩,⟨⟨(R Z601 u5 5),Z3733,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4167,Z1306,Z1306⟩,Z2017,(R u54 Z2704 54)⟩,⟨⟨(R Z760 u32 32),Z3880,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1466,(R (R Z2271 u100 100) u107 107),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3206 u118 118) u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3911,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),Z2313⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3993,Z992,Z992⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z473,Z3606,Z473,Z473⟩,⟨(R u71 Z1156 71),(R Z4102 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3771,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u57 (R u43 Z2080 43) 57),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u114 Z878 114),Z3933,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1550,Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,(R u114 Z1727 114),(R Z2434 u107 107)⟩,⟨⟨Z538,Z3652,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4122,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z682,Z3828,Z682,Z682⟩,(R u91 Z1411 91),(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R u91 Z926 91),Z3951,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1575,Z2358⟩,⟨⟨(R u65 Z403 65),Z3500,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4034,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R Z1797 u100 100) u107 107),Z2473⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,(R u71 Z1988 71),Z2665⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R u43 Z2188 43),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3973,Z962,Z962⟩,(R u96 Z1634 96),Z2378⟩,⟨⟨Z442,Z3546,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z612,Z3741,Z612,Z612⟩,(R Z1317 u122 122),Z2025,Z2712⟩,⟨⟨(R u96 Z771 96),Z3884,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1477 u125 125),Z2276,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3210 u118 118) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3917,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3999,Z1002,Z1002⟩,(R u65 Z1679 65),Z2406⟩,⟨⟨(R Z495 u27 27),Z3613,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1176,(R Z4108 u100 100),Z1176,Z1176⟩,Z1905,Z2600⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u121 Z2098 121),Z2807⟩⟩,⟨⟨⟨Z88,(R (R Z3263 u123 123) u125 125),Z88,Z88⟩,⟨(R u114 Z886 114),Z3937,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 (R u91 Z1561 91) 96),Z2341⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,Z1747,Z2450⟩,⟨⟨(R Z551 u44 44),Z3658,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1249 121),(R Z4136 u120 120),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1952 u118 118),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3832,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2148,Z2844⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z933 91),Z3957,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1614 96),Z2362⟩,⟨⟨(R u65 Z412 65),Z3509,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4040,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1805,Z2483⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,⟨Z1290,Z4159,Z1290,Z1290⟩,(R u71 Z1999 71),(R u114 Z2675 114)⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3359,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z968,Z3977,Z968,Z968⟩,(R u96 Z1638 96),Z2382⟩,⟨⟨Z450,Z3566,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R u121 Z2525 121)⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,(R Z1321 u122 122),Z2035,Z2745⟩,⟨⟨(R u96 Z784 96),Z3896,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1481,Z2294,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3102 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3902,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,(R Z2302 u61 61)⟩,⟨⟨(R u7 Z293 7),Z3378,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z976,Z3982,Z976,Z976⟩,(R u1 Z1649 1),(R u43 Z2388 43)⟩,⟨⟨Z459,Z3586,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,(R u114 Z2570 114)⟩,⟨⟨(R Z631 u69 69),Z3760,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1365 91),Z2064,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3924,Z847,Z847⟩,(R u96 Z1522 96),Z2329⟩,⟨⟨Z315,Z3427,Z315,Z315⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,Z1695,Z2418⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,⟨(R u96 Z1191 96),Z4114,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),Z2117,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3942,Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),Z2348⟩,⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1754 43),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z560,Z3666,Z560,Z560⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4142,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),Z2652⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1420 96),Z2161,Z2850⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3328,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3964,Z947,Z947⟩,(R u96 Z1623 96),Z2368⟩,⟨⟨Z427,Z3517,Z427,Z427⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1821 u44 44),Z2488⟩,⟨⟨Z593,Z3721,Z593,Z593⟩,⟨(R Z1295 u58 58),(R Z4164 u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,Z2700⟩,⟨⟨Z743,Z3877,Z743,Z743⟩,Z1460,Z2265,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3906,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1508 96),Z2307⟩,⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3988,Z984,Z984⟩,(R u1 Z1656 1),(R u43 Z2393 43)⟩,⟨⟨Z468,Z3595,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3765,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3246,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3930,Z873,Z873⟩,Z1532,Z2333⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4010,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1718 u50 50),(R Z2430 u107 107)⟩,⟨⟨Z532,Z3644,Z532,Z532⟩,⟨Z1216,(R Z4119 u120 120),Z1216,Z1216⟩,(R u54 (R u6 Z1925 6) 54),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2138 u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨Z141,(R u96 Z3306 96),Z141,Z141⟩,⟨(R Z922 u27 27),Z3946,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u91 Z1571 91),Z2354⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1784,Z2465⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,⟨Z1270,Z4146,Z1270,Z1270⟩,(R u7 Z1977 7),Z2656⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R Z2168 u122 122),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z956,Z3970,Z956,Z956⟩,(R u96 Z1630 96),Z2374⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4052,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u44 44),(R u57 Z2505 57)⟩,⟨⟨(R Z602 u5 5),Z3735,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,Z2019,(R u54 Z2706 54)⟩,⟨⟨(R Z763 u32 32),Z3881,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1468,(R Z2272 u107 107),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3207 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3912,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2315⟩,⟨⟨(R u71 Z303 71),Z3410,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3994,Z998,Z998⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z474,Z3608,Z474,Z474⟩,⟨Z1158,(R Z4104 u100 100),Z1158,Z1158⟩,(R Z1900 u69 69),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3773,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u57 Z2081 57),(R u54 (R Z2776 u50 50) 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u114 Z880 114),Z3934,(R u114 Z880 114),(R u114 Z880 114)⟩,(R (R Z1555 u27 27) u32 32),Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,(R u114 Z1736 114),Z2435⟩,⟨⟨Z539,Z3653,Z539,Z539⟩,⟨(R u57 Z1234 57),Z4132,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,(R u96 Z1412 96),(R (R Z2143 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z928,Z3952,Z928,Z928⟩,Z1576,Z2359⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),(R Z4036 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2478⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,(R u71 Z1993 71),Z2666⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3974,Z963,Z963⟩,(R u96 Z1635 96),Z2379⟩,⟨⟨Z443,Z3550,Z443,Z443⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1863,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z613,Z3742,Z613,Z613⟩,(R Z1318 u122 122),Z2028,Z2713⟩,⟨⟨Z772,Z3885,Z772,Z772⟩,(R Z1478 u125 125),Z2280,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3918,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4000,Z1003,Z1003⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨(R u91 Z503 91),Z3620,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1184 u32 32),(R (R Z4109 u100 100) u120 120),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1909 6),Z2606⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,(R (R Z1396 u27 27) u32 32),(R u121 Z2100 121),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3291,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z889 114),Z3938,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1562 96),Z2342⟩,⟨⟨(R u1 Z376 1),Z3452,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,(R Z4020 u100 100),Z1043,Z1043⟩,(R u43 Z1748 43),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3660,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1251 121),Z4137,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3833,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2150,Z2845⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3322,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z935 91),Z3958,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1616 96),Z2363⟩,⟨⟨Z417,Z3510,Z417,Z417⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1806,Z2484⟩,⟨⟨Z580,Z3715,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4160,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),(R u114 Z2677 114)⟩,⟨⟨(R u71 Z730 71),Z3873,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3978,Z972,Z972⟩,(R u96 Z1639 96),(R u43 Z2383 43)⟩,⟨⟨Z451,Z3568,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,(R u91 Z1349 91),Z2039,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z787,Z3897,Z787,Z787⟩,Z1486,(R Z2297 u61 61),Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3903,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2303⟩,⟨⟨(R u7 Z294 7),Z3380,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z977,Z3983,Z977,Z977⟩,(R u1 Z1650 1),(R u43 Z2389 43)⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,(R u114 Z2571 114)⟩,⟨⟨Z633,Z3761,Z633,Z633⟩,(R u91 Z1369 91),(R u57 (R u43 Z2067 43) 57),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3927,Z856,Z856⟩,(R u96 Z1523 96),Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3430,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1015,(R Z4007 u120 120),Z1015,Z1015⟩,Z1698,Z2422⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,⟨(R u96 Z1194 96),Z4115,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1405 91),Z2122,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3300 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3943,Z905,Z905⟩,(R u96 (R u91 Z1567 91) 96),Z2350⟩,⟨⟨(R u1 Z385 1),Z3473,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z4027,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1760 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z562,Z3670,Z562,Z562⟩,⟨(R u121 Z1260 121),(R Z4143 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),Z2653⟩,⟨⟨(R u7 Z704 7),Z3841,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R Z2164 u122 122),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3967,Z951,Z951⟩,(R u96 Z1626 96),Z2369⟩,⟨⟨Z428,Z3519,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,(R u57 Z2499 57)⟩,⟨⟨Z596,Z3722,Z596,Z596⟩,⟨Z1297,Z4165,Z1297,Z1297⟩,Z2011,(R u54 Z2701 54)⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,Z1462,Z2268,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3907,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1509 96),Z2309⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,(R Z3991 u100 100),Z986,Z986⟩,(R u1 Z1659 1),(R u43 Z2394 43)⟩,⟨⟨Z469,Z3596,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3767,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 (R u43 Z2076 43) 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z875 114),(R Z3931 u120 120),(R u114 Z875 114),(R u114 Z875 114)⟩,Z1534,Z2334⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1029 u5 5),Z4011,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1724,(R Z2431 u107 107)⟩,⟨⟨Z533,Z3645,Z533,Z533⟩,⟨(R u57 Z1223 57),Z4120,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1409 91),(R (R Z2140 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨Z161,(R u96 Z3309 96),Z161,Z161⟩,⟨(R Z924 u27 27),Z3947,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1572 91),Z2356⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1794 u100 100) u107 107),Z2467⟩,⟨⟨Z572,Z3690,Z572,Z572⟩,⟨Z1272,Z4153,Z1272,Z1272⟩,(R u7 Z1978 7),Z2657⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,(R Z2169 u122 122),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,(R Z3971 u120 120),Z957,Z957⟩,(R u96 Z1631 96),Z2376⟩,⟨⟨Z437,Z3540,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,Z1309,Z2022,(R u54 Z2707 54)⟩,⟨⟨(R Z764 u32 32),Z3882,(R Z764 u32 32),(R Z764 u32 32)⟩,Z1471,(R (R Z2273 u100 100) u107 107),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3208 u118 118) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),(R Z3915 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2317⟩,⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3997,Z999,Z999⟩,(R u65 Z1675 65),(R u43 Z2399 43)⟩,⟨⟨(R u43 Z478 43),Z3610,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1163,(R Z4105 u100 100),Z1163,Z1163⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u57 Z2083 57),(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3935,Z882,Z882⟩,(R (R Z1557 u27 27) u32 32),Z2339⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,(R Z1741 u100 100),Z2437⟩,⟨⟨(R Z549 u44 44),Z3654,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2633⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1413 96),Z2144,Z2829⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3319,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z929 91),(R Z3955 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1578 91),Z2360⟩,⟨⟨(R u65 Z409 65),Z3505,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4037,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1802,Z2479⟩,⟨⟨Z577,Z3710,Z577,Z577⟩,⟨Z1281,Z4157,Z1281,Z1281⟩,(R u71 Z1994 71),Z2667⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1442,(R (R u43 Z2192 43) u44 44),Z2865⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z965,Z3975,Z965,Z965⟩,(R u96 Z1636 96),Z2380⟩,⟨⟨Z446,Z3563,Z446,Z446⟩,⟨(R u7 Z1126 7),(R Z4059 u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,(R Z1319 u122 122),Z2033,(R Z2726 u61 61)⟩,⟨⟨(R u96 Z775 96),Z3886,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1479 u125 125),Z2283,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1518 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3422,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4003,Z1004,Z1004⟩,(R u65 Z1684 65),Z2411⟩,⟨⟨(R u91 Z506 91),Z3621,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1187 u32 32),(R Z4110 u100 100),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1912 6),Z2607⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1400 u27 27) u32 32),(R u121 Z2107 121),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3293,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3939,Z892,Z892⟩,(R u96 Z1563 96),Z2343⟩,⟨⟨(R u1 Z377 1),Z3467,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,Z1749,(R Z2457 u44 44)⟩,⟨⟨(R Z553 u44 44),Z3661,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1252 121),Z4138,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3835,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2154,Z2846⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3961,Z937,Z937⟩,(R u96 Z1617 96),Z2365⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1811,Z2485⟩,⟨⟨Z583,Z3716,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4161,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨(R u71 Z732 71),Z3874,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R (R u43 Z2196 43) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z973,Z3979,Z973,Z973⟩,Z1640,Z2384⟩,⟨⟨Z453,Z3569,Z453,Z453⟩,⟨Z1132,(R Z4078 u100 100),Z1132,Z1132⟩,(R Z1877 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,(R u91 Z1353 91),(R (R Z2060 u100 100) u120 120),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z792,Z3899,Z792,Z792⟩,Z1487,(R Z2299 u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
