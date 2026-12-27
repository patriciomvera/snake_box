import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2466538 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884831944766) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 8389107771) (lf 1826911)) (node (node (lf 385041) (lf 3408153) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 14630920282) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3424579) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 16107044936) (lf 11879702699) (lf 11879702699)) (lf 14698520779) (lf 68727060930661)) (node (node (lf 981886983952629915) (lf 3342701) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416606359) (lf 5704818709) (lf 132507192107241))) (node (node (node (lf 1597603) (lf 141304224751857) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 17046683653) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 69825364418591)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 10201137176) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 1612349146650951718)) (node (node (lf 118208171548823) (lf 3162443) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 136353804124246) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 15906676909)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 1540278906820018198) (lf 9445818463007429755056))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 663585)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 132506789404901)) (node (node (lf 101715094462613) (lf 3473751) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 69826572574767)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 136354006220952) (lf 141303956185305))) (node (node (node (lf 630789) (lf 3162383) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 17046757502) (lf 15503515811) (lf 15503515811)) (lf 4094107681) (lf 1859779)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 16040960227)) (node (node (lf 50031738740763) (lf 3309923) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 1080978823360118928) (lf 16040911055)) (node (node (lf 270361) (lf 1089543) (lf 270361) (lf 270361)) (lf 103916399648939) (lf 745557) (lf 8389615725)))) (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 14630469637) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 6376087583)) (node (node (lf 647175) (lf 3522841) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 15436226662) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 1062977070778040516)) (node (node (lf 7822230220957885309060) (lf 3227973) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 14698504387) (lf 68727060930605)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 12819259543) (lf 118761551593620) (lf 132507192074417))) (node (node (node (lf 172037) (lf 141304157634800) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 851282596235411612) (lf 140202699612367)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 1342104577880981547) (lf 125354526933016) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840311491) (lf 128108608643239)) (node (node (lf 14429642899) (lf 3342673) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 126458467762266) (lf 97318524526761) (lf 97318524526761)) (lf 1695823) (lf 132507057823949)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 8120639529) (lf 122610110881943) (lf 811091))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 14630838362) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3244337) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 119309428007063) (lf 3195229) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466531) (lf 139654083887216) (lf 1466531) (lf 1466531)) (lf 16040714439) (lf 13503584177088541343790)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 8255168603) (lf 140754200363224))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969646010400) (lf 55531981545509)) (node (node (lf 83417800140907063963435012) (lf 3277119) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 15906660523)) (node (node (lf 87421711769747) (lf 3457381) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995733) (lf 5704933443) (lf 140203773452495)) (node (node (lf 88521156264080) (lf 1089553) (lf 88521156264080) (lf 88521156264080)) (lf 105015911276699) (lf 6107603021) (lf 17181941996)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 8389107757) (lf 8523604047)) (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 16644186232) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 1892455)) (node (node (lf 47830836371475) (lf 3227975) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (lf 663629) (lf 13429788193594314162220)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 104465954128022) (lf 118761551593620) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022027194524) (lf 1144036915530088654)) (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 12550774955) (lf 138548666662936) (lf 12550774955) (lf 12550774955)) (lf 1026932878448541828) (lf 131407143526567)) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080961229026328720) (lf 139652607492186) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449731147) (lf 139104127590605)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 118761685827734) (lf 1859763))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 15436144742) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 13060754226330580041762)) (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 136904835899561)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 5436465225) (lf 16175194319)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 94902964506261946789871642) (lf 104576584825607806998102042) (lf 8523849851))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 12483436602) (lf 31338833174537) (lf 31338833174537)) (lf 1597507) (lf 1603336999258325028)) (node (node (lf 99516071190675) (lf 3375425) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 16040681643)) (node (node (lf 120407060603027) (lf 3408231) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 5839151123) (lf 62129856946257)) (node (node (lf 3422855203) (lf 11274616837) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 696397) (lf 140754468831420)))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 52232909938719)) (node (node (lf 1302663) (lf 3522851) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 1612349146651181126)) (node (node (lf 87421443301523) (lf 3424585) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719401) (lf 119861129461846) (lf 3288719401) (lf 3288719401)) (lf 893005) (lf 16175177933)) (node (node (lf 499741) (lf 3539313) (lf 499741) (lf 499741)) (lf 1515577) (lf 52232641372183) (lf 9445818464107210014896))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341883) (lf 1144036915261587614)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 12550758563) (lf 11274879016) (lf 12550758563) (lf 12550758563)) (lf 1630279) (lf 1071984270166999206)) (node (node (lf 10330428900450345598996) (lf 3490133) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187603) (lf 138553766936676) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 69826572574823)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 136903762043033) (lf 25233924152))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 16644104312) (lf 127005338443943) (lf 127005338443943)) (lf 4228325425) (lf 15369789603)) (node (node (lf 1220629) (lf 3178809) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 963883583311200390) (lf 1080992019110461608)) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 7583965261) (lf 132507192058031)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 94905178115550791936065562) (lf 14899962010) (lf 8523833403))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 14228267092) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 3506497) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 14362001480) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 130857723052202)) (node (node (lf 120409073901723) (lf 3539303) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 1024029) (lf 69827243532351))))) (node (node (node (node (node (lf 286725) (lf 14093884496544365527102) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 14228168788) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 6376087639)) (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 15301640209) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 3490115) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 16643981384) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 981886983818403986) (lf 3162479) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819308695) (lf 1531270608053633044) (lf 141303419363565))) (node (node (node (lf 873787397950718084) (lf 141304291885304) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 17046741118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 122610245099727)) (node (node (lf 1695919) (lf 3326245) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 116558433779736) (lf 25841543503907) (lf 25841543503907)) (lf 97926090784102505085681668) (lf 13208364209366475784230)) (node (node (lf 14429659287) (lf 3195211) (lf 14429659287) (lf 14429659287)) (node (lf 7583703085) (lf 138552827412566) (lf 7583703085) (lf 7583703085)) (lf 15906513101) (lf 16980484301)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 1540282755446259734) (lf 1007715))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 14362001415) (lf 25841275035683) (lf 25841275035683)) (lf 11732696719070832476190) (lf 193520355377184)) (node (node (lf 3422740499) (lf 3457327) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 126455112319016) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 3490135) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 69826438291535)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 136354006204568) (lf 141303956185273))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 10200743953) (lf 15503581351) (lf 15503581351)) (lf 4094042145) (lf 1859747)) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 12482838586) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 16040960203)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 131955422773392) (lf 16040911023)) (node (node (lf 88521357631641) (lf 1106053) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648923) (lf 745549) (lf 8389500989)))) (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 14630821978) (lf 12013887651) (lf 12013887651)) (lf 4094074925) (lf 6376054863)) (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 16107044881) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 1062977070778040484)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 68726792429645)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 12013854871) (lf 14497259668) (lf 141303419347177))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913260) (lf 140202699612319)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 1342104577746755618) (lf 126454038577176) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 125908377182403) (lf 131407277777095)) (node (node (lf 14429708439) (lf 3195219) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 131956025983066) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 132507057823917)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 8120639513) (lf 122609976533143) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846892702916925472774) (lf 15301640199) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866543) (lf 6778806307)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 136904835915945)) (node (node (lf 119307280490633) (lf 3277149) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466515) (lf 138555109113976) (lf 1466515) (lf 1466515)) (lf 16040845519) (lf 13503584176538181550126)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 6376087579) (lf 140754200363192))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 12080021521) (lf 31338833174565) (lf 31338833174565)) (lf 1441185969645944864) (lf 59930162274341)) (node (node (lf 83418980732527781374738436) (lf 3309887) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 1477220814650114056) (lf 15906463915)) (node (node (lf 102815008792731) (lf 3506533) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 5704933395) (lf 140203773452463)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 8389353557) (lf 140754468831420)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 15436128358) (lf 29139809902627) (lf 29139809902627)) (lf 8389107741) (lf 8523603999)) (node (node (lf 1302673) (lf 3408159) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 16912449553) (lf 128104447385737) (lf 128104447385737)) (lf 46734143692867) (lf 61029808365639)) (node (node (lf 10256524826167014998022) (lf 3342663) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 13429788191944442740780)) (node (node (lf 270365) (lf 3457393) (lf 270365) (lf 270365)) (lf 101167016493206) (lf 1761367) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276495052932) (lf 127008828350631)) (node (node (lf 31337759301653) (lf 3391829) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 122060220711062) (lf 1851570))) (node (node (node (lf 684626317392527492) (lf 3326217) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766243) (lf 16107044871) (lf 11342766243) (lf 11342766243)) (lf 1144019321196232862) (lf 15504023779)) (node (node (lf 12013723795) (lf 3473717) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 7583965263) (lf 16175194287)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665770) (lf 122610245001371) (lf 8389615707))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 589841) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3408193) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 1486230763086635074) (lf 15235375275)) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 6107586627) (lf 62129856946225)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 1024085) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 69825364451407)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 1612349146651181094)) (node (node (lf 10268893331) (lf 3457353) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 125358687682646) (lf 62125695688745) (lf 62125695688745)) (lf 14027432139) (lf 16175177901)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 1540282755446358086) (lf 8892402629997261095088))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 589831) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341871) (lf 778321)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 1044962122311188646)) (node (node (lf 10330428896601853558792) (lf 3359063) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 62129856897103)) (node (node (lf 6375858207) (lf 3195259) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 136903762026649) (lf 25233924152))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 16912449543) (lf 15503532199) (lf 15503532199)) (lf 4228325409) (lf 1892579)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 1035941177349128326) (lf 1117020816129425576)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 7583965257) (lf 140203907735759)) (node (node (lf 270367) (lf 3539327) (lf 270367) (lf 270367)) (lf 94905178124557991190806554) (lf 122060489179290) (lf 8255135803))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 14362001425) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 128108474425509)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 14630469704) (lf 7449468967) (lf 7449468967)) (lf 13893214411) (lf 129757540335786)) (node (node (lf 120409073868947) (lf 3178861) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 5704933445) (lf 1657386792662171696)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094124085) (lf 8389304397) (lf 69826438225983))))) (node (node (node (node (node (lf 155655) (lf 1720444884026638398) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 6376087631)) (node (node (lf 253959) (lf 3473689) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 16912449608) (lf 12819243183) (lf 12819243183)) (lf 13893198019) (lf 62129722662957)) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (lf 12416508055) (lf 119311307415701) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 141304291885296) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 1187847) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 117657945423896) (lf 32438747504683) (lf 32438747504683)) (lf 97926681115943859833552900) (lf 131407277777123)) (node (node (lf 10671546515) (lf 3178833) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 139652339056726) (lf 7583703081) (lf 7583703081)) (lf 15906480325) (lf 16980484269)) (node (node (lf 846764701413228692) (lf 3539315) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524279119897) (lf 12617996332616565440534) (lf 1007699))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 1859683)) (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 131952670539816) (lf 7315234859) (lf 7315234859)) (lf 56630151012419) (lf 128108608659625)) (node (node (lf 119307817394327) (lf 3539287) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 136355548954736) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 69826438291503)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 1794139) (lf 141303956054201))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 10201735192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806195463340117327904) (lf 1876069)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 44535120437257) (lf 16040960171)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 5839167571) (lf 17114718415)) (node (node (lf 88521290514576) (lf 139269) (lf 88521290514576) (lf 88521290514576)) (lf 103916399583387) (lf 1024091) (lf 1711436586065690684)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 4094074909) (lf 8523604055)) (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 16107315312) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 1044961022799544484)) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 68726792429613)) (node (node (lf 237595) (lf 3375473) (lf 237595) (lf 237595)) (lf 12819161239) (lf 118761551593620) (lf 132507057856721))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913244) (lf 140202699579599)) (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 11745468587) (lf 131951596797976) (lf 11745468587) (lf 11745468587)) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 7895918115861830975622) (lf 3277139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (lf 6376005711) (lf 139104396091597)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 122060287959238) (lf 679987))) (node (node (node (lf 79790579942186610048679940) (lf 3178761) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144907794660253702) (lf 15301927012) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140200551866527) (lf 6913024067)) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 136905372803301)) (node (node (lf 119309428007061) (lf 3342685) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 139654620758136) (lf 12550824099) (lf 12550824099)) (lf 8781650092566125297862) (lf 16175194343)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 67624059232283) (lf 6107586635) (lf 140754200232120))) (node (node (node (lf 1417361) (lf 3490067) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 12080783412) (lf 22542605918217) (lf 22542605918217)) (lf 1441185969377509408) (lf 1603340847750594628)) (node (node (lf 83418980840616371454885892) (lf 3326271) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (lf 1477224663142154248) (lf 16040878283)) (node (node (lf 120407194837147) (lf 3539301) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 6107619411) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 8389353549) (lf 17181941948)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 52232909938767)) (node (node (lf 1433745) (lf 3522847) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 16912621692) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 61029808365607)) (node (node (lf 10256777027746147745798) (lf 3375433) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 630853) (lf 16175177957)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 104465954029718) (lf 52232641470535) (lf 141303419117745))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 1144036915530088606)) (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 11745452195) (lf 98967321215016) (lf 11745452195) (lf 11745452195)) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 84626873552489231146975240) (lf 3424597) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 131956697071716) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 9298240007367613317292)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 756683911430455428) (lf 3178765) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127004935774371) (lf 16107233392) (lf 127004935774371) (lf 127004935774371)) (lf 4228358193) (lf 1876195)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 1117024664621465828)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 5436448841) (lf 140203907735783)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665754) (lf 14899962058) (lf 8389615675))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 1187912) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3440961) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 1486237360290627659) (lf 130857723248842)) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 6107586579) (lf 62129856716849)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 696349) (lf 69827243663455)))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 69825364451359)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 13208364209366475784230)) (node (node (lf 118207768879251) (lf 3490121) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703087) (lf 126458199326806) (lf 7583703087) (lf 7583703087)) (lf 13758980293) (lf 16980484325)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 12617996332616565440534) (lf 9445818464107209818288))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 1105992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 778273)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 1071984270166769830)) (node (node (lf 10330428900450345598984) (lf 3408215) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 62129856897071)) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101716973658265) (lf 136354006221012) (lf 25233924152))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 16912539772) (lf 11745419427) (lf 11745419427)) (lf 4228259873) (lf 15504007363)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 1035945575395639430) (lf 1117024664621465768)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 101553901283135817486237712) (lf 140203907735727)) (node (node (lf 2214830105) (lf 57349) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 14698496154) (lf 13946306041455445753914))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 14362484822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 130307497681093)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 15301640264) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 130857051963562)) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819308723) (lf 5704933397) (lf 1657386792661942320)) (node (node (lf 11208532131) (lf 589829) (lf 11208532131) (lf 11208532131)) (lf 4094124077) (lf 8389304349) (lf 1720444884832075870))))) (node (node (node (node (node (lf 286727) (lf 14093884496544365527102) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 8523604059)) (node (node (lf 385031) (lf 3490073) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 130307497435301)) (node (node (lf 7822230220957683957892) (lf 3195205) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 17046683720) (lf 16040468655) (lf 16040468655)) (lf 14698537163) (lf 68727060930637)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 12819259559) (lf 14497259716) (lf 132507192074449))) (node (node (node (lf 73733) (lf 141304291852528) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 122610245099679)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 119856968712216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111747289283) (lf 128108608643271)) (node (node (lf 118208171532435) (lf 3211601) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 125358956118106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1062963875027697860) (lf 139104396091621)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 122610110881991) (lf 1007667))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 6913040483)) (node (node (lf 5570256915) (lf 3211569) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 136905372803303)) (node (node (lf 119307280507017) (lf 3391835) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532083) (lf 138554572243056) (lf 1532083) (lf 1532083)) (lf 14966972615) (lf 13503521126143398363182)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 6376087635) (lf 136904835801273))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 1441185969646010416) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3244351) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154308) (lf 15906660555)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995749) (lf 6107603027) (lf 17114718383)) (node (node (lf 88521290481808) (lf 1187845) (lf 88521290481808) (lf 88521290481808)) (lf 105015911276715) (lf 745501) (lf 141304224653501)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107765) (lf 6376054815)) (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 1017924579749298371) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 13429734148748914294828)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 104465954128038) (lf 14295793812) (lf 141303419347121))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429847708) (lf 140202699579551)) (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 11611234467) (lf 136349643374616) (lf 11611234467) (lf 11611234467)) (lf 954875284410613892) (lf 131407143526599)) (node (node (lf 1253401) (lf 3342675) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 138553095848026) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449747535) (lf 139104396091565)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 11511308765289616048152) (lf 122060287959190) (lf 1666398938913718322))) (node (node (node (lf 79791760533807327459983364) (lf 3211529) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 15435874311) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325167) (lf 6913024035)) (node (node (lf 12013707411) (lf 3391797) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 12080185396) (lf 7315234853) (lf 7315234853)) (lf 98531217821735768159698950) (lf 132506789388457)) (node (node (lf 119309428072601) (lf 3318163) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (lf 1712209) (lf 17114734831)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 6107586587) (lf 136904768684216))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 1441184869865881632) (lf 1603340847750594596)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 1477224663142137864) (lf 16040878251)) (node (node (lf 102814874558611) (lf 3359079) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 5839151171) (lf 1974385)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 8389353501) (lf 16980476092)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 69825364451415)) (node (node (lf 1695889) (lf 3359011) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 61029808136231)) (node (node (lf 10256777031044682629126) (lf 3408201) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 16980517101)) (node (node (lf 237589) (lf 3506545) (lf 237589) (lf 237589)) (lf 104465551376534) (lf 47834326425623) (lf 9445818464107210014928))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 1144036915530023070)) (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 12550791339) (lf 102265856147496) (lf 12550791339) (lf 12550791339)) (lf 1026937276964839556) (lf 1071984270166999238)) (node (node (lf 10330320810210796666888) (lf 3473749) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 1957999)) (node (node (lf 4228112407) (lf 3162491) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 119311441764505) (lf 3080313))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 16643981319) (lf 11745435815) (lf 11745435815)) (lf 4228358177) (lf 15369789635)) (node (node (lf 801725406134829203) (lf 3522869) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 9150666052579048063144)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 94905178124558541550600218) (lf 122060489179290) (lf 8523833435))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 14227767313) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570601027) (lf 130307766132963)) (node (node (lf 117108525670547) (lf 3473729) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 14227767368) (lf 7449468971) (lf 7449468971)) (lf 113813212455107) (lf 130857723248810)) (node (node (lf 120407194820755) (lf 3506535) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 102157552558725185994768402) (lf 62129722499121)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 1024077) (lf 69827243663423)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 69825364418639)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042054213) (lf 1612345298024710182)) (node (node (lf 10671562903) (lf 3539273) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 131955757547606) (lf 3288703017) (lf 3288703017)) (lf 15906480331) (lf 15906676941)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 8120639541) (lf 1540282755446358038) (lf 9445818464106941382832))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 6376005665)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 1071983720075411622)) (node (node (lf 10330428900450345582600) (lf 3424599) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482931) (lf 136354877866086) (lf 1482931) (lf 1482931)) (lf 16040730831) (lf 69826572574799)) (node (node (lf 10805829787) (lf 3309947) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 119311374647448) (lf 25233924152))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 17046683655) (lf 127005338427555) (lf 127005338427555)) (lf 4094107697) (lf 15504007331)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 1035945575865442438) (lf 1117024664621449384)) (node (node (lf 50031738724379) (lf 3228003) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 114912791199888) (lf 17114718439)) (node (node (lf 270365) (lf 1105925) (lf 270365) (lf 270365)) (lf 105016045559963) (lf 122060489179290) (lf 2072701))) (node (node (node (lf 253969) (lf 3375385) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 14630469649) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6644359235) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3391811) (lf 117110136316053) (lf 117110136316053)) (node (lf 91277957943850287122169894) (lf 15435874376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13758980291) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606375) (lf 46734814781461) (lf 1657386792527724592)) (node (node (lf 11476967587) (lf 1089608) (lf 11476967587) (lf 11476967587)) (lf 4094124061) (lf 12839492371139302883356) (lf 1720444884832075838))))))
set_option maxRecDepth 524288 in
private def p2466538 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e40b28c07111622344488529105a20c441c892510c622fc0488745055611ac18e860d0c86157426182ff8b361ea435142ab93ae2114461805f0006117c15582fe998700a4013813f10fe220c442884b108621144e788f51166246c6618ca313ea33cc6848d111441344e12d86b8994700b4015802717be090413d8ca313f934460ae83f9174a27e42008d0f8fda28725d2c347174934260138029027e21fc42589cf1106210c47a8d0908d934365108d0b8c1a2002661c15d08d211b46848a21103628746618401089227e2684c05d13ca00044ee88010ffe187c30b82f1197d2f960f08be519fb0eac67e4d078ffe34164e78d03909634064d487b699ff18b43b4881099fb00a40138cd899f7096c6284be580ba06c400089dd022e21e4418888d02ca07840858a1917ca10cc1e58c9713ea0e746794cf9985e2542679c02b0052009c09f836518cb338c4404c639026318c40a4be5943201740d8800113ba045c43c8831111a059c0b28a0503c2042c5f28c6519e533de18780a499e70e744fa8cef0b6a33ca67ac84312a931966328a211036179450e4c6598ca33ca5c8cb91139d2f960168029004e04fc44088831082210c467893311ea30044fa8bdf192e0c3c67a8cef0b6a2f945004cf5878e11a42008a1d1036114c0e88bd319e717845004cf18d8e1f22677c3b50f9933b667188f299d7221c674c84713661eea673c6110c86339629787fc99c727144674ce198ae1ff266fc55b1429337648b8cdb938a2592397c72f00f933663dd813f1366335e4ad888698cb00b401385b517a616c430084b9100227f45fb89d898671ee439c8c328d4727944ee8c650d4533565ec895099a7332c3dc4cd18f72333e42189ac999b26e44454ccb935a26bc47a4cc9900214dc3ff4cc788d233161fc87ec99870fe4207840113ea27e4660c34107e132fe048816710c632f64de888c981b01740008c0c99771c045ea4cb99962233265bc7bb1862200265ac59b0a6a1ff2659c73f0ff932c642589cf100132be3ea87d113f211245104cad877209d44f84cab883e0fc2654c3470721329e1b8868e994b00b40148c9a994713ac4f88ca18986327e12d8a10993b25d434d4c9b8aca160a64cc5831401325e19f83b50721325642288b29927188c648c5070bbd323e2538586991b1ccc03e4c8b8eaa204a644c4d50b65321e4d58c85938a270a641c5b50f9d31fe1dc8c7e990316d43e64c7f84b61b2c1c98c1309aa2d9a632c74318c931f6016802917c931ee300880098f316d42d84c778c0e200263ac6010b5d31ce4f8802b004e31c65f9827a983330644594c6f8c4e16ca636c7370d7131ae5f1835c98d30fec1e94c678a12177a632c7450121235e42488d698c718bc3ae80a498c3316c4994c5f9096273c3ff4c5d98a627d262dc84118b326ac3dd4c5798621eea62ac8011441314e3de89ab138a233c1b04c51867e0ec41c94c4f908e24e2626c55b09de245c4208c4b92ca19c2624c583188f25a44ca8936988b24e44ad88d4988727144994c418e7213bc61fc7ff185e245261ec3bf0f9d30ee1b08c398ce230de5cf88d2986b1f5c5044c338ffe30c64d48c2f93a2273a616c701141930ae34c8c2997b226a2613cbb30f7930964d689af1321308e31285b298432f840b34c1f89821a6260ec6470ce1306e48d8c19932a26c260bc82d11720a9a60ac9f90faa2872609c9df004a30461a583490045303e4f2800313ba024412788651153269c4544c0d82ca1f6c0b34c0b87a6302642588da980f279c4ef8447088a0292602c84b180726a43de4c01866a2ffe015802906c12ff613f8bf397e622ca5fdcbf511692fe636187c897ef13ac5fac84712392fce42289b10f792fc638e87ea97df13242cd85370d312fb649f89af13a924464d3891097d727f45f4c4c309d518562b686150992166a5f3c8bb054d2f962b3858297c71ef45d8cbb1119d2f864488839117e0a9a5efc33f076a0e4a5eec987117d2f6e19a840706b92f664e8896e97af127c3384bd58c8e19ba5e9c5b50b5d2f46346868b0a4a1cac03e4bcf8d1a1a2c29284ae978b15245e24bcd8ed615240524bcb85721bf212ac2550d961aea5e4c74d0df92f1e1088378978b0c4c0524bc3903e20425e0c65f00452efe4b789d111592ef628f87e897770f8c2ec4bb9889a112c0524bb78cb21eca5dac75b103a20425d9c965176327144d54975932a25d25d7c35d175b08443474bab889a18bc40c4ba987e207442ec4ba782f617625d2c44907e12e8e24c866c974326c43368b9f908a25a240bc449102d2e76224881897370d1c1f84b9987ce1eca5cbc65b0f652e5640e8b938e9e204a5c8c84b12612e3e34786890da208e25c6c8cd109624ec2cd4b8b84820e5a5b9c00f043e2dca5c4c42316d92e1e37b86fd05ca147c03e4b8588920fba5c1c34707dd2e06280807c96ff218c42bc0691062215a5bec82d01be2dee415800e96f3198428486fa96ef1984331802296eb003c5b9c069105626e442a4b7190c226e44924b6f92de1a625b6c7250e4601f25b5c50716d318a42ea4b678f622d525b2c70116c7103c3f24b61801e024441789bd10c52d7e431809096bb210c4e34b5b8f5e1ee44cd89d113512d6624384850de92d5e09185b096ab096c35d4b5381fe0dda5a8c031019a066c0be809300f9) (ReplayFast.packedGroup 6 0x1edc4d489ab109621044e789650ffe2f9439c8a0d142a221e11a86cf0caa1c54345405d80ba28641d58029004e1eec4d98847110e22c25fbc52d19c921ae396807c907f00b40138d1485ff024441f886a80bb042c17f805d17ee27d41ce8bf713ea1e9c0158029004e32b25fbcc7f17ee00a40138ca9194722cc48d8ca298ff1e9c0158029004e31fc4fa839d195b0d8469588ce98ff277c0128c97067e32bc50e881b14421f643eb89f91412301c28387b316ee236e0bd85dc88ab11b43ba864280bb0bfc02e810b08aa236c5fb4c4b9082191c6254c0f880e0f5246dc8db181d2fae2ad864291b7325c5ef8241074e27c412d8a110866236c50e8821103628545108c4113f9236e2198beb13f210044fe84c318fe212c46d896f07aa1eac34f4c7f805a009c48a84ea97d710cc01680270892288468589cf109624545f54c0f873a27d25f3c02d004e1b2c5f3491d92de274448a445582160bfc087845503c200a4013813f110a2114459891b194627d46798c0f1a1d16660168027115a22d44258847139e2474400859909d5303e2078cf288ab11543e281e1004e00a409f8883108623d443f884b139e303c64b839113ea0d1c67983fb13f1303e21984691a16288440d8449143a10044fc445583c2115245bc7b10ded11560138029027e221442288b31106210c4aa88f510fe212c4e7802b116e27d4679840f07f628744fc882110360d1c50a8a210c1a200432187fd086610ec22a85530e720e446078cac916f00ac0138c9717be0cfc1da843304821f3c23483f904f60dcc14289f085ff042c50282ff1a5231fc69489df004a22dc2da839d140227d46918c97067e28843ec87d713f228243d98c0716ee188c2838d2d82f6177a695c841110222c2694c7a70f4a277c016802b0052009c01281e1027e220442088cf126625941b0858313ea28042da85b10b0e162c24180f900460d0c3d9865f0cb234865088cdd97ca283217fca0502160bfc6908c7f93fa0e640168027074e27c463f87cb14221b4c3688a15141a156c5f28cdd09dd349e1cc87cc9a430e7469089f51a4b10cc64b4d21916e16d450089fd1a4628841d389f118fe34845084d239036346a690cc41142a208468dc5f31439310601680270ab6310245bc9e713be0e741d389f513e2325c5ef82570b6216bc2a381d101490bfe502810b05fe22dc2da8a011a3610cc016802b0052009c0f0813f1102325c42089f51a3f233c49983611a3b1eb42c14d1b8b6a346a45bc10b116e281268dca010052009c0f0813f1106210c47a84690be6343e1fc8d0e916f00a401388b71953211444288b0916f16c425c802d004e246c27589fc8d67120c26d42ff940a042c45b82ff0b6a1f1450084330be6287440d8a21087232a44fc42ff940a042c17f8a21103628743598bd31a3317cc50046b38c4a179450442ff916e06dc2198a050216279400089dd087210ec4fc8117068e325c1c8887b072e27d41dc8835048227c443282ff0122212c63a89cf079a28442d886b30f6522de502810b005a00a401388b70b6a28044fe81e1027e220c4428843108a255448d85f3143a208450a855b0c8613a430084b90b6522de0168029004e22dc510881f142a078409f8885108a246c68bc9fd1a2b156c27748b7940a042c45b4c158c02190a606c3b50f9d22de014802703c204fc43f884b139e31ec2d748b183c204fa446c41f0fdd222e394807c9063212445b46ad8e2a1e6a1e6c7430ff90f2e4d788b085ff00ac0148027115a233413a845506c9018650886ad0b6101760858029004e06c40f082ff106201741e58a1880bb3034445882d11c601741ce83a717ee27d44f88bdf192e096c1208a1100c22884224881b1829018621987d90fa2018450e8821142a1ce4306880480bb05743d3805f00ba00ac0148027027e220444188411086233c47a836113ea325c219846907f20f344fc8419174a1f44510483183620bfc606888d106221e400089dd022d33f66248bd69987184440242ff83c20bfc67e8a1897cb00b40158c1c8e5f1cb439743cb8756336217fc1e102160bfc2198c97079627d2431cb5d11a10f2e219815d073a33cc1fc83cb173627e217fcbe503c206c40858cc305fe28844318bf7873200b4013839d074e27d44f88bdf04b61f2c5f3ca1113fa2f9c2618bf712ed218e66189e713be206c40f8a1d142a0e741d389f513e20cfc5ef8c970482096c12b84510892284405289f90a521004431884b12de27f42618d118d3e19143d9486380ba279400089dd11e211ac18e809110c620c444686a38bca059a17fc10b036207845f28cc305fe1a8a684c739187f191c34c4be78482096c3688a1113fa2834461c4c3117f191c34f46a3873200b4013839d074e27d44f88bdf04b61f2c50886d313fa28542618739187e13aa17fccc3073a0e9c4fa89f117be325c685825b142209044fa833f0732017c4f2800313ba273c4e989d51096210442188f112a223744b980610d4611ac17f8a1d10422854306831d0e72190c2a980910d36218c3d5883117ce0f4a17fc25b1422090417f4839994a280217fc9d5108625cc49f805d000218342f28167111a27f441884c310c60bfa351c3f908020dcc50e82351042283450a82ab8c8e1ce434d406193aa210c4b9893f139e212c4a888f100c201744f2800113ba)) (q (ReplayFast.packedGroup 6 0x1eec4d589b110822114499891b0b0628042db8a0513fa317441f81151442285440e8a11143a1f544fc884386822e5a000c8470b32018400087bb1362211448d89fd022a284441ac06102160cfc1c9824104b631ca08ac02d004e2fa2000c05d13da042c00089dd140a16dc4fe8a01022a0cfc1c8887b086620d4432806113ca27743dd89a9135a26c44258843108a273c47a891b0be620fc50e8a15103a28843ff88010a6e06e431e809117cf0bc42364b91988626aa423c59900c201744f6810b067e0e442198847140a1eec4d589ad1082210c49988f5194a280407f815506ea07541fc8468908f042c19f839307220c3c0308847140231844f389df18fa28242d885af0c4e151c052484780ba27b408580ff108e055c1418376908f01744f6810b13ce277c01280ff1a75166602e83b313d911660158027064a2ff2030c05d13da286422c839900c21f2c5c887cc80c3286403084590f4600b40158027108e27d41cd89f10b321b443698a0d13fa313450a45998216286403084590732211c4fa839b13e21e9402e89ed1a8e28143e785991a3627f451089310fb2183442589f912760d1c2cd8ca10725211e50c8459073201744f6810b13ce277c0128d250f82211c5028c9717be2f9c69c48479432018422c83991a4a27f43d2802d0052009c6938a0119be160a22cc061143201744f68459108e2e444b4c3bb0f9924e61e087cc908f1e9c3d2802d005600a449b89f506c2235442387c91272326249bc3c10f95116650c80610f4e1e8c016802b0052116449b89f506c2233c4b488d2926f286403087a308b224dc3e187c10f4a01744f6810b13ce277c0168029004a160c50080ff02ae01541468bde926f00b40158933126e25a64208845115e25a46998671142a28343688d3713e1349e50c805d1a6227b222cc0610f4e1e9450c805d13da00b4015802908b234944fa836111aa211c49c87cf193316ec64c4d25943201843d2805d13da042c01680290f9e16ec2dc8a0113fa28142c18931109624ec4e7859914423494306859b100a12e426187371422346632d86b68b3301744f68a191036346450e44599a862862030ca1900c2116402e89ed0b322e446934d4d8d3e34ae1208392972300b401385bb0b7228044fe8a0519be32922ccc3990f9511660308a190b322e441cd89f10da21b2c3698a0d142227f450a8be512ca259c4208843131e271c5b28a1d1036288439c855b0efa11646954b91873201744f68d47140a1f3c2dd8d1b140227f4499884112a617cc50e882110362854510855b1722183422d86429a9330bc4e04d4780ba27b441cc5b90f9d16664fa8061143235241cc85990f8201744f6810b13ce277c0158027004a325c5ef82411a8e28545f389f1064a09e44578841126601540ab80ff1071351e3698d469a9734d434f4d49943201841cc89f50b320174085800113ba045464b8877105a23641d782671a8f1f0402e89ed0216279c4ef80251a7301540ac8157033e070c0f2459980ba27b43e785b91a722812030ca1900c201744f68599140a0eec01680270f961f3468d89fd19bf24cc49b8841108a245c4b48cdf09dd346e2dd88389a2f1d3c5e1459980ba27b42dc8d430f99018650c8d1700c227d402e89ed005600a42cc85bb140227f46528d1f0be624e44208a1d108e254c410881b11aa285451083650ab62e4430684570c8516666a1806113ea00ac0148d1b140232942f98939143a211c410881b11aa1f3c50a8a2106c20ccc2cc4d1b9a8601844fa802b00521f3c68d882110362854510859906660d1c1b089f9119a10e46a2c84b139e342a2ccc10b0056009c1c883930866090469589f113fa166413d4d1b805600a450e8d45081e207c1b28a1511a2210c4e38b650b0e2834255867918261eca68bca1900c227d402e89ed021628142dc8d431a8e280468d8d471402347c4208917005a009c4108d171429347e016802b0052347a6a3c02d004e2f4c2d884b90a8e27f427589171082233c6034cdf9a66337a603c02b00520d84600833313f2301c1c84d45805600a450e8825081e34cc61b83649a8701741dd89ec9a8318346858d3f97da166a69ec9af127d328e4e8893a80c3018402e89ed0782042c69e87cd0b7628046528937108a328a69ec06100ba27b41e0810b13ce277c0128d390f8234f45108c9717be11445f3805502b2055c0cf81e49a7b018469c810b1a4a1f0402e89ed0782042c4f389df004a342c4e7884b1262258c6528d331402285407f8d2b1a7701540ab4d3980ba27b41e08d391442206c50e87cf1a3316ec68c4d3980ba27b41e0810b1a4a1f3c5c8c5bb140232945c88d0a9a6f00ac0138d2280c3281402e89ed078216e43e680611442206c6988d191439348e192827e80c3281402e89ed078216e43e687cf0216325c5ef8433048227f46918821142a31040304d3597b2258a691c7f30056009c69189f104f622bc4208965104a34ce36386cd1a4134c62dc8d2f81fe162a695c6d10d9628345088be50e7225a43ff884513ad34a60ea81589a471fcc68ac6d3104931763d387a3005600a43ec87d113f2287462e802d0056107c3dd89ab108225943f786ff0e3a343e3398a0c91d3219c4c388e899cb0904350486b93ce00943f687e9084e10944354caf89861a62656c6550ded32a632a87b298ff) (ReplayFast.packedGroup 6 0x271415088dd07a5391e39c84c31c8b34fc3fe4e438d8a1a22432c8650121390626185a0985730ac3db4e3f990e1eda71ec6c10d1138ee0488867130e21f40894da78e6e369a71cc6cf14d113ce23d84f29c6f0cfc3d94e35874a1eea6c7c3ad1b1e29a2719c7b7152125664ad89589c631d3c40c4e2f8a122de41f685de9c5b1a24355848e9c571c043364e29816602c41e085bb1c11389e25c8e258216168a711c7a50b3d388637f868a9c3f0d046544e1d86821eca70dc2111af1386622488129c2f328c4a84e158dfe1d3c3ce4e139ba61a82708c55b0e721ff4707c779139f273c706c9d11319382e3b686f49c1303fc0ad4e0790461e72702ccd1138d380e2008a709c03371c3d94dff8e7237f668287fc96ef04a45bb4dfb904a1f226fcc0b30162048c6fbc3bb02b12f2e3318bca9beb10cc4094da1897236826f5c0d91bd5211642286ff132635d26f9c4330ef637c639b88129bdf20746d44ded824601826f5c4910b1937a610e8bd49bcf1bbc1fb4de58b7224e26f1c0b7016a20846f0c6c70f3d377e134877a9bbb1b0c3b64ddb8dfe19b26ecccf50f6d375e07283609bab0ee45344dd393aa25ce4d789729ba308741ae8c3717ad373e32d86f49b9b0eac3dd4dcb80d627ac09181290209372603689eb040208e26e3c33f14d936c61af83471b61371649e89c51339370e1da8a6c978328a44f5865d1781370619f8dbf8ca61eca6dec0b301620e641d58dbb82b2299267accf5135936e610e83649b6f087460e4db5864a09f26d9cca3135136c61fd8a709b5f167c674cce9128536b622484289b5712342854da9816e02d43a78da78e2e1e726d2c3250ef5368e0858c969b431cdc34c4d9f816a02c46cec3b91165366e3008737102136661dc83929b2f0fe43f74d95877e1f2a6c9c1d90c853646686866e9b1f02d40588399116536365d9866e9b17098435f4d8984c21aea6c3c1e117d5361640e87ea9b0710e46c0c1e108d123ee40e87e89093212447d4d7f8c1a1ff26bec5b914ea29940f0804b074e04fa6bdc1e102712d765ae89669af30ed419f83729aef156c3bc4d758ab61dfa69cc0b5016234e26b9c4c30d3d35c605a80b104b60a5a6b7c7370d3535b624e866c9ad7125425d84ea9ad315bc4164d678922163a6b2c6ff0fdd358e2c18d618bea357e2b4856b16e935761a183450045356e139813e9ab31b1c41087ca9aaf28944f380a701ba038c5ba4d5590361fa26a9c5b514ea127c53c4d5183ba038409c4d4f801e229c417c9bd105d351e0f0846e9a87077c5bfcb7f012134ee16682c708dd2dbe261855b0ef226344e88b6e9a730ee414f4d37877e0a7a699c56514f934c6070835e9937039464d4d2783c2190a692c39f1a3f0cd41fd835c9a1f167c53e4ca190aa01a263ec21d17ad318614c8a6898bb127c3364b7b989219b2416c82d16f530d6261859a97d303941af49e581221d1c434894f1311248661b866e923710e440144b593722482216c4850a3a12d2215c42d00ee10aa467c6470e9a2cfa459c25b053921ae29185210d11212e5de850a9083135c4f248358086011c2d98a448b33194c34644598742012c09f4115964a16d458b40618b6e16c2000c11513e20184000859913ea0ea4016802b00521eec22c89ab142a2104467896506ca0d841fc840f0f5628743f586ff0e4e343a2ccc59900c204544f883a9022a27c4030810b0056009c3dc89b1067e21141c988b3048209ea08ac11500c231844fe8061109631f4502411580ba27b41db8061106a27d44fe884b140a042c01580290f7604544d58a111082096c467839306660d8241ac05d13da0ef44fe80611096281441a81151421212e030886b18c2018462e884b0216279c4ef833f18a20e4412d82570b6610cc0e88a11014a18b461a486b80ba27b465085b7140201844358be913e921ae02e89ed194216dc50089fd0002347c4d88845123617cc41f8a1d10d6285268fc7bb00c1346e1cf87ba9a1b2ecc3db4c0788660e42425c05d076e27b2000c0610002212c0308001180e318263fc2530725301e0308c7f140a301c499ca01194a24cc4208cdf93561eda63fc06100020e6408589e713be317419f8c510722096c12b8433142216cc0e8880d014a30d65108623186a31fa650c061021616c462ec9fd09723172603c00100c2212c0008061180e318264fcd051001326666787b6980f27f46038a0500c231f60858c51022a327a62ec02d004e3172639c995123531861cf89f4822b316c08a4c4d867e0dda603cc4d180e27d262ec4eb18b7246c4228c5593621eda626c001073e0182603c05d13da2ff62db8d2e90970ea44f8400180c200ac014800113ea212c3d38c529097018400089f5109628045f4cc5b1a3d27963ab86b690972794030800113ea042c015802917d228143dd89a91356212c42089cf119e0d84600833313f20e4421984491a192fa6030800113ea01744f6810b0b6e16c42d7854717c6042c60349e580c200044fa805d13da00ac01483b713e22fa450287bb08b226ac50a8841119e0d942078a1d103a288430689e497d301744f6810b0b6e16bc30089e580c2042c0158029004e1ee44d489ab1362212c4208845139e233c4598361180209ec19989f904820e5c219844918a9211e24185868003018402e89ed005a00a400087a5108e))) (q (q (ReplayFast.packedGroup 6 0x219c048406990be01a242cc85900d120f642d8068801f20f4007483b9076003a41bc837001d20ce419800e9a6b191c69a4e2d8cba38b2415c02b10553b263238ec89e8319547a04d51873a354248dc7d912353b6e0238eda9dd70d247754cab868232aa5e6c04717992f2632d8bc8864f02b419340eb805203aa076c02901d908860158220844700ac11141178076045a089c03b0225092e01e824a849b00f4126424f807a093a265c03f0995133e01f84ce899b00fc26644a3805a128a12ac65f04a9013e013804e809b009c026455d815e1572028c02700a103a601480e89ec31f445b14f5f8fa21ffa7adc0b51eb5148e05b85229bf316e46fc46ad8d821ab2359c0470d65367e3658d9e8ac702dc2b144d9808e136226ec04709b9137e02384de89b7011c26d44b3806a12ca02ac04100a9157e05b855e8ac302dc2b041038062040a082c0310209041e0188106865f02d419741e78166079a0f4c0b303d1014e0208052978b011c5e2412d808604b2257c035095d04260188108866302d4198423f806608fa0f2c0b303c909960228264896300d425844b7806a12da11ec033047908ee019823a847300cc11c442d806a10b27aec6d10f9d20ae323864d0c9e003c111882b1372226a7adc2d306613d661a38eec9eaf07841ce84689eab01ec2184f538a0e17527a8c4d70d7d3d3e28386f48a7f1e6429f87a089c313843bc4f4d8a0e196c3b086f49e97141c2a64cf999f2190a79fcf3f0f753d2612084b90d753d1e62b8d7e9e8b1bac2ee48d1935e23427a1c7fd0ada34fa7a0c71f0dea14743444f3f938626aa79ec1cb07e13cee2b68b089e731c6438d807c9e6f2db43f54f3585620fba430c861012126b626189ac9e670b3c1ae44a589da13bc23984a49e63184c4004f2f81c2105c1af4f2d832e0d7a42ec069129e2172795c6171e5315b42cd4f2799322642707c55b1c1e35fa792cc7309d93c8e642893c923326bc48c84ec9def3bdc3bc4f218fa21f9278fc647161923a647480909e3b213c417c82f001d22de45b83ee9213269c4844f1b87f23c6606c835e920f26f44834f17840e08141f74f158c821dfa4e1c9c513861f92789c75f10312dc65b880909e230ae41f74f0f86820fba786c4910ce13c2e30085ac9e13189440c4f07862e3c1612082969e0707543214f0198521eda4d6c9ad0d313bfe36887ca9dfb1c0477c4e0d8ef225be706896e9df714142474e238ada2c2a4d6c7a90b4124ee4d489d1127626b44d789d51c461ff277cc77b1def1f9477acc85131d3bce1fb83ef033a2e1a445c6ff0efd1cae395888a921b26e44864ef18ebe2c3a777c66f0cea19242514eed84b60e3a775c261072d3ba63f68ee78bb21754172819d177a01f2772c1cd03a22f4a771c4c31dc31edc6d985a29dbf18844004d898cbe362276ec3250872119a76dc44717893b663d38c6a9daf182c321852b0b353b5603c807b08513b4e0e884529d931ee4614869e9b530ddc1b981a302092f3e5e7884b806a1a32291c5230abd20d641a884b008601145ef8a3499ef0ccc3d94c638da63652425cec91b52207c631844f109526764ce87ae98f3127c57d484b9b523b2463c48359d92207c6d485931096189440a8811106a1d7463cc45101492ee60228cf690973b246d4881f0e2e1d3c6c2881318f20f745dc86f90036212a768c4491d313b3e3ae844b10253b363698ecb87721f2a764c62d17693b1e3ae8ec5889e204a761c031006a163275fc2dd085131e61fc8da9103e2044409862d0c5e31e43e587c90b6a16e41dc8399089e3afc0528335147a28c45208a2d00960784072813f18cb31941af4c79903e36a440988110c5a18bc1fc86c70d9a1b4c2278ebf014a0cd4021804714a228f45268a310c8e0e6c6e88c7914813b062da858a9b53207c6d44ebf9472029475ec4510c5e205261bc21d186e37a275dca5901493ae60e685b29d6f06742ee48619372218261bcc3706b934d634c8d350cd93ad601881a30e5d37163d78dc50b353ace01880350b1d260e414881090ab01a43a388551372260a681cd0312753ac621988189d5f0cd41ae4ead88920e5a755ce9d0b353aa61088bd49d4f1c143374ea590362042751c81f0f9135fe3e88d7e9d43090434f4e9f864a1dfa4b2c965138a263c6d24e9d898629d2715c6471c553a6e38a87a092cf26bc24889670cd93a661a383969abb27ac5148d5c8d5b02dc05a874d0d5924d64d7893487db0fb43d94e97935e259a74ac9d5110726bc4414e8d9d1a275a749c6f30bbd3a46192846c9d1f26bc48c4e8d92ea1a62745c6f307ed3a2639c8e878cb62a22742c09300d639ea741cc110f652dde4f58a291d062ddc2d94e839452025c24584da9d031dd42364e7f9836139a608c9eb1452304273ec09300d60d1c73dc34b02f939e63af88109cef191c3808c5c9ceb0d1c3d94e738e6e1bda738c7370ef139be4f58a291aba1eca736c21d06c139ae2618e698b361a64733c97512813016602896e9b4f02dc05a8da69ccb34246e987fc9cc7054c5324e6187620a7a72fc433071d397636186b8927f26bc49f859a9cb719645db82010d1d39660918a649caf0ea43df499593ae1df44c9c995132539562618e538ab6139a728c3450f6537f630387d71bf9393e32982350d8a1a32726c4390ffd392e2618c3e9c93) (ReplayFast.packedGroup 6 0x192c21c8d0b13aa274c4eb8d3d11ba264c802859aa00f058c5ba500594d628cc4fa87ed0fd20fe437f871707aa0f4c56d816102c63694419853505ee21924ddc56d1fda0cd44dd8acb2006250c7f45003945e27c419a85790c92192c21c83fb1a1627544e989db11a2237442483d51eae057c0b18a9b105a16ec43787cd01d60e641af4fff905e3fd643c81129fd721cc42c49bb9fda26ec7efccb9169d26ee7ee89ba9fb7156c27649bb9fda26ea7e1c0af0156190a4ddccb90fd21fb437f871707f20e6c5a4832513753bc67fa8fdb1f9e3bc43ed8b27157e2b54597821d1f862cb41d183fb1db13f0e75283130eca1144540ca810036005c00c895e9de33f7c7f58fc315762c2c5848ad1162615b419a83a30f7626ac4a18ef110213f0e7e18b21157a281453d8a4316322b4c1d1821d0ace3ffa7e1cfc30aca1784800ca09148e29fc55f8b2d043a0e8c7ffc7bb1fae26aa7fec8fd1352346a7efcfdf1fd73fac5864fdf9ffa2aec5858b0915a22c542b683351d4a3f7c778c6471de13ff67fc85650bc22afc56a8b2f066a3a947ef86470ebe2ca27fdc33512853fe62f08b189fef2afc65c8ad49feb20547edcfdb1f9d3fce7e381649fe320cc4474fef87761f2a7edcfed1fb63f127f6c7d90fb62cc27edcfb11fb62c5c5868cb915753f6e7ed8feb8bc22c9a7edc5e11fb53fa64e98fb69fcf0d241324fe59286274a7f1cfd90ce93f8619a8fdf8f5e235c5054fdd99c6282a7edcfb1166232e455f4fd98dfe1fa27ebc33519c6250c1b08eaf0c92192c07380df080620b42f88ca09fab191c4a14fd395aa180c5694fd19616180c5844fcf95ca3f362f08ae89f972c5c7e4c5e1166132e621c8cb914153f1e65e8b5e9f8b2b447e1c5e115a93f062b6859e9f7f339c2f88b7e9f7b0ea41cf8ab49f771eec7dcc9a9185e3ede21c880094170fec5054fb58fb21f5c5744fb19f623ece303860d16313ec6592860316613ebe15686f89f5b163424185b09f5717945964fa98c5a18bc00d4fa785723bca7d2c5590aa62dfa7d1c3ad009609fa7d0c5e516613e7e04b80930c6d3e76395807d1f3712b43474f99861a0c441074f9784be1afa7cac2b91e721bda7c9cf390de93e4605185431f1f1bf416c82ba9f1b151c2a1848e9f17011c02185b09f1314f42b14f87955a3a7c54d4f85839605f2425c03310953e0e2ad804b09d91aae318854b0c6e027c0e7876d0d5616c27c0c54b0eda3dfe04f86389efb00cc01883768c6b198c1a187b28c6318d405086309ef7027404c86389ef31e143c586f49eef1f543e88af49eeb19843d94f73839e04b27b8c65d0d6d3dbe1ba837b068608ea7b6c0b100a93dae32a84ab0a12163c37a82d90bba1c7c5a84f698bca2c9a7b3c5e516313d96010820b0a161bf27adc6610cc6008a4dfca5d1eb626fa7b1c12907213d6e3f2840714c3179456a4a5d8fa61f545744a598bca257a52ac485094e2912516c01d068a28b2528c4070faa1c0451a88630fc9293602180450729292602380450d7d291637a82d90e69290637b8a3d8d1e27160ff89c494730eec54e4a35843a2f6a518c3bb155128b607c8a2986ee0dd4170823a944f14242808a1f8962161a505c335073608741ae49eb86920d2c4d049e38caa12ac4efc509091d0b6637a82d90df927460f083a708dd271616a8238937f179457449bd84362f524ddc8f3131e3c542374023942e008a4dbca07136d26be50189ae934f287c4d349a5943626924d1ca23134526864ff89a0933f27dc4cf499d93de26724cdca131335261e507898692fb27cc4be496193f625824afca0b12bd02964f580a492b727ac4ad494f93d2253a020c02f008100de4f0803691df009447749b986023d6a02ac02f00a9014e0178052809f02a4027404d81520132028c0a900a1013e01c804e809b00e4026405180720142052c9e30149006e00d80a4803300640524017802e0292011ca55004526de5228022935f290401149a794ba008a4d2ca590045268e5308022934328f4011499f946a008a4ceca2d0045266e5288022930f2934011497d9462008a4b0ca390045257e524802292b728a4011494f944e008a04dc09b0045026604c8022808f011c0114045808a008a020c041004500de01b802291df277c011409d813a008a021c043004501a64778068801f23bc00748ed91de23b2451c8ef1145214e47788528123253c048483b929e20ea42dc98710b520f64c3883c906f261c41b4651934e1942419c9a71065227e4d3889e90f7269c43d4873934e21ca428c9a710a11f764de87dc912b26f444a4949937a25f24a3c9bd1291248e4de8922917726f445d489d937a2272438c9bd10e124b64dc892c917326e445c48a59372229243bc9b910ed24064d7890090db26bc4364943938a2672240c9c5090123fe4e2894691bb271446e48fd93a223fa433c9d110cd07ee47e81fa837b23f40de48e191fa2382444c8fd111121a64ad88688193256c064492f92b6250a3eec9bb0fb924b64db87dc925726fc3ee47af934a1eba481c9a30f5d24064cf87ae91ff266c3d7489993421eba328c95f0ca1225e4b086508aef24b42bb4895925615da449c92f0aed120647f848090db24042404869920612020fdc89903f5219e44b81fa837b22540de485f912606f2064c86d01910246434809090b7)) (q (ReplayFast.packedGroup 6 0x2b241cd902b1f6d423e5a38739168140ae4ed884913a623744ea88d1066a10e41fd902aa11b01a4840c94d0bfd3ade1e38eb7153241b65188b169d6f3adc53c8a0315763f14816c6011dcd32fe17b8cbe830f0d7c1ea84671eae11a405e8187063240a6075887310c93b9e3f68ee70fd13f1619a85c508720fec1cd902d10013ee605e90289d6f0f1c75b8a318fd21c745184eb78fda1fa417283c700d610a2518c7ed0fd20b947598ee91462068c03e8bbd0bba03347c24a3185ca3acc2c78525096201f42428eb6879f28c41e78fc498771d3435b49bb91c2276a1e7ca311f9628c41e78fed20da30ec4dd860716162cbc7dc9080a0f717d42f88856a0970e8c800c33520953ee61d187bb1356338c66d87b5066a0874800857f86c21ea42bf8670937726ec8364c3ba07e3fb483d8fb90c0e2c2c5968c3b2101422e1fd835e9abf084c10c8d5ea11331cc4424fd796be03044174c3b9876181c31e9089043a29fc5238a09074203947eb888108b22bea61dc607066a30ea844ccc7154d30ee3d4821d0afa15ec8448aa70b721f341cc8c3aa11308741d08c3aa10b16c42d784d509a218dc04f8264a0f741ec58990838bc22cb283dc9d71326275483d86071616420c59390850d861b345948b2b15f61ce4843c55b1a89421644187c90b722a9c57d80e50c7a1162841c9d511a2282a83dd07b197242068198b26a0ff1b0c2cc507d8ad215ac416507b93b621244e988dd13aa234419a843907f60e6c1ea8eaf08d20f4c2338bff02be084c10c80ab06320a9c46085e310b941b655d90138bc22afa663c5b912d128c61e78fed202628c455a8adf15aa181c21c880113b621246638fbb15b9331e2da87cd198e078451c4cc78b6a1f341cc8cc6a08315d44194fbb88720ea465b4a31a02641041e78fed20da28c41d19011164e181c7dd4fdd8f723f744d550798ce22d7c28b8856a0ef219483ac87b022d41ce3888069130128c67f69073164e2cdc30385b51f6e1f344ed884908720fec7ab8a30a0e741cc3038b2d0b6a1f3421c8a0b07f6338c4798f5707762a9a839cfed197141c623984cea0db404c1e78fed157e181c21c83fb100227544ed8ccf10923d5c54d85b720da2b1c837cfbd0f7141b64b48a9aa0d716d43e45069950e293c5bf5013a082404c1e7506583c204f2809cae1066a2d3c5658b3b20262d342da87cd14160fec67188f320ce0c945a48cf120ca2d0a833c9d107762aca832c5b50f9a0e64831cfd9186d404e8098b3aa0c316dc82dc1230b5d4106820905b0c0e40cc597505f8ae6250a82ec247048a2d82820d04120b740cc5a750598b6e161a82bc2111a4941068208fed20662b7c56489bb16954156346868920a70b8c11c486b90d6157a828cac7205e2d12827c32508cd41360918390a097100c824c21906b9411e13f827d03da093a820c3cf1fda16d43e487cd0d9a1b0c8208b2f15be2b245a78b471682181c39c87fd0776276c558884907f6411619289d0a087156c4eb89931a8941062da87c90b0e1a043f44d45864a1df21e7c3cf1a8a40cc81fcb150bc22cba7fccff9161140f624882110b3140de5f687fc9a8b0f3c7d88fed1a8a40cc5978adf16462d3c2b690370f9216ec21c83fb156240ee6858f57207321244ed50378d9a1b0c5a38b41206b391c58250338e3a1fa2818c6cd0d1540be192839b08cd40b64ea89d313b6234446e884920570d7c1ea8f5708d2061c05e81a92053059c0758873111d409e43e8112a04b274c3fe50238a9213627f4c6530d861ada6a2c3cf1fda3fa45708add1a8a2b4a7f4c6651f623fb419a8fe9169a288452f8acb164a2cc41d1856d0f7626ac4d48ce31286328c2cd859f08fe0fec692835f042602ec41d88972043130c583501f8d161bfc3938b49203b2c1c1928d749fd33ec47f68fe9158e406e6828fb69fd33ec47f68fb913aa333c7f4901516593fa64ed88491fd2237467183350af210e41cd83fb1eae0d7c1ea83d31d5e119c0af816303de0864806c319200b03ac60b886e9fef12ac2474fb99fda3eda66fc94319bd3bc63298688879f3ec43188fed078e3bc41e78ad716763ee459b8fb713b6212421c83fb1eae2aa42dd8a310f993f7e18d877c9f732b044ddcfb920290f3e31883c71de23ec47f689bb1fbe3ec47f68ff71f623fb48068ae1156a27d45198a6b15ba2b542b690050f6e37f44d589a911fe250c6518c2f06760cf42cd859f100214d40db843f079e21942e8847b10654066220843f16fd405e3d88390a02b0e8c3dd500d9f623fb48068b4d20272b2c808ca0b201f2ec468d500d99722b1c6a2cfbd0f7610e46a289a893773ec47f689bb1fef2c9455e8cb915a526ee7f689bb1fee2cc2801c6c70f9526ee7f689bb20063f7e56f8fdf1591400e219900315c22ad46858f1593ae276c42489930fda1fa41fc86ff0e2e2b6c1928f1508d5400e219856d066a400c47e8943119a274c4008a0b1595400e8069003159540363258649066a10cc65c8a2114be282c1cd83fb119a338c60488f307aa0f4c233816306320c7c41988bd054d402e2dd8968937715b47f689bb15c22ad44fa8a3314d62b7c80284391a1627544ec89db1a7a24044ac88490b3e0ccc0858391073228e408781e10c863b5c234846d07fa0c64430851103323282804c10b072140162b687ab0c92) (q (ReplayFast.packedGroup 6 0x78454e50e782462b3c2d9849f219312e4273498994d628cc4fa90c316be02444c490c9159d439624f84ea9d6f192c324882e9abf183485b4357866a0f3c75b835715922d3c6af8ab1074210e486850e38ad215ac41750e191aa335c4698c7301ca012c24f90df88b2437632084eea1b7195434550d98ca63fa426a8bcea1af081415d4d5f95920e6c6af50bb906606c444781669abf1f6456485c51abe2d2c21c8cc71646342c4ea89d313b623744248403217543562dc905a98eb042c63a4d5f8fb22a4c52d87bb1356338c21c847988f234921abceb7079e0d5c3ec8acb0f460e6c1fd83351abd434e07380df194221644168851048a013c13d4d5f960e37447f14695895e1a3a1abc35715960e6c19a8d5f0d2a2acc868c3fb21653f1e2b28b249abf2b2c6af8b4d152e297c51083351f8e2c942b28695156603941fd8435086e07841af88cd11aa338c651895911e63b5c4e885f50be2218418f8ca08d2b2b2c6af8b4d1f8e2c942b283bb0f962c1c34a821d1fc740cc59d469587f60cd475788d3119a2e7c4c98c9511fa1a5459d849f1fc51a5636686c316922d0c192855b04ee1a543be4fc7866a0fec6638ab301ca07841af88d519ae11645834d5f952e288419a85c507461eec4d589b519c6237442490ad20020fec1af80df1f8e357c201816707a9357e1d187bb1356338c19a8a9714be28841fd835f01be34941099001215a26c46398435086e3f1458385f10aa2357c6508943105a160423f84e697bb0d241a589a286af0d5c5ee90d11f7a2b1a868c39b17b9433e86682610b66188c85550cd84c2135c85550c9893e336c5eb86750c8e41ec3828746a18b02a4056827ea1870bc417d8276a17b0bdc5bf44798f7626a461788010c22184c3ff89ab19c642b446e8c430432084c10e802b066a17c483d8d5f10ba2d7c4a1874505ee225c23c83d306b6160a828c47912853f1683d8b5e97bb0d5c5ee8fc50c0210e41fd87e9217a426c5058ce311e61c5c82850bd878e430c85e4ff589221a3a7e2c5c51f6e27544689001215a0cd44ed884913a6237421c83fb0806119c1ea83d31d5e0d7c18c8fc497bb0cd42e28a67145e2b1c21c83fb1fea1eec3ff88011356184c3088ce311ba42b41af83d507a6037c65f435786ae0e6c5ee4d1f94ca37e453e4bdd86ae2f748628335219218043fd8d1f11be1fb41fc90cb87aa05742ec50c986ae431468f89d51f6d431e24f8674a18b42c410e83c71f6e180486190bd0fd1430e035806d217f10a43f650bda1823b9a858d0bd088242c285ec5c521792f765ee8e4d13aa347e4688d1e97bb2f747264ee98b7227ba5eec357217e1844309843913aa2344856821d0b8a2f744ed884907f611a423380ab064a3ba4525872714a52f764ea88d1215a274c46e821904260cd42e287eb07f20d7c1ea83d301be059c4488bdd13b621242338319054d42fe3fe89db109242fc2208402982f17c460b8ca0a1831c7450750bf8b8a0d5c3fe90bd93aa274c46e89db109242ee46890ad066a10e41fd84671d5e0d7c1ea83d306320c7c10980df184142e61ce8a9a86af29a44f9902d06ad42ce0728f5719da0d7a7ebc663055e1bda1abca2f13e2299c19a835708720fec40089d513a6276c69e88dd10920f541e98f5705ee2a6c7fa839921721f342dc8abd0aca24042cd859f03f214d423f8fd69feb276c42489d311ba275446883fb087227c453385c51d5e100c8598ff4a16b10e47fa880086af1ff44ea8d3d13a623741ab8441216a42e61cc833507f60e741ea8a9b03621f342dc8abd216f15942cf50b586ae11043fe90b193b62124201c3fb03b611a21abc7fd13ae264c4e988dd066a0d5c20187e921621bfc15f877b0e2e2b12859c403066a0b04858c43907a53fd64ea88d1215a274c46e833508720fec1ea8ff506bd0d5e2fa8356a15f159448043578ffa17141ab89d311ba275446889f114ce0cd421c83fb07aa0d8c7fac0bd02ce3f1e44885f110790d5e7e383990ffa274c46e89d51a7a27c4533833506ae10e41ce83d515361f342dc8abd0aca167c83d80c11fe93f1e3fe89d511a242b47e38cc51d5d42b619a840520db039c1af4fc793a623744ea88d1145e299c19a85c508720fec774835f07aa0f4c0478fc581be07bc6104ee993b621244e988dd13aa234419a843907f60f541e9835f08ce02f40b382eb1f8d3ade1e783c71d6e1f6454c906d169d3ade1e78eb71dd23f145a750ab8036005c0224fc595922d2c2e28fc4a0a71a3434481fd20a542a665e88bb054e0f64853c0bd02cd425e3298715212d429632a87210d1d428e2aa90a1809613ba84fc653212f1b043454fc587462a4c52d843920561ffc40085370c26425a774cee915962d341d187ed0fd20fe484d871d16753ba67748fc51625427638185590ef141e610e86471bd21d1483c4fc595760e8c51f8a771f8a184c30890978f7642464d589b519c623744248187866a10e41fd81869dd342441cd90910fda1fa41fc8eb3212e3edc3008ee91522426c38e8a84a13708745f18eaea133087433a50978b8a40aa848cac72122275484acfbd19a142467598a691dce18047db4eb7879e171475b8b1515922d3c1cd90910c1a2c8c2da906b2056425459c86cd0d862d1c5a087391c9942563e6843914160fec67188f31eae424e1dd8ab0a123) (ReplayFast.packedGroup 6 0x44f61a48390a25b1804306906115a5449628d855ea1e310046c049bf94da005c00d8019133d15561ab85551f4215541ab90f1073626fa842c123072a0e441a4834b210a29324dfc55506ae26fc878c5e5157d24fe4ea84c3127d26fe2aa83c706ae3ddc21c85f90bca28245238a7f224a1eec59689bf119a235c61789cd225a20024dfc5e514fe291c50485f9214e0cd420383c71d5e400410990f1154e44bc40089d3190a23744df83d507a6146467950f18bca43c44e08c2f1a16331c58c50f18bca302a86fc8572291429e2f2907f8be62c2a632cb0f0e722c422aad0f118ca2b2c58b855507460e8486f8b4c8aab43c46328b1715962a5c51085c5066a0d5c20383c71eee15542fc8cd1169a41fc46688d511ae302466b89cd07aa0f4c3f282c50bee20f4448912b20162acc583804b027a04ec0ec90a6a25706c40608166a0ff2c5c668907f1699437e8058ab2a0ff101c19a835f01b20f1c7bb85f9152e297c51085f71d82162c2c78b250b7612445598b0701b6012c87f856f097644fc800885d11823abc109833507aa0f4c89590f699a32f8c203833506be40041e38f770bf22a5c51085f719a2216446f887307aa1eec58390f7017a26cc0d881a901d6335c025813c8aab43c46328b171596171419a8357080e0f1c7bb913b169a437c4e389c111a23a3c6048eaf06be28d459d900b156615542fc833511a22b2c757821320022a5c510913d10ba0f6446091388aab03641088b1722820454583804b0aaa41fc8a2c49109dd41fe27684c320fe2d0a8a0c58d0922428e8518b06a1bf2c5c565913b169a171420383c71eee17e43f285f70dfe450446988d5192a31cc66b90df057a1c243868b4916761954366868b047208043d950df962e2a5c52f8a2110ae402c55990df022a2c1c025914522920be48a5c2ef04f945265af91478aa212fc2765145836e06b409e51438376182c5af50df8b16161c06c8491160e012c86f5141952e297c51083351d5e40041af821310ba03644608ec10b16163c59285bb09222acc58380db009643fc2b784bb227244f41ec913f91be3a3c69e84e90c76166a89ec1b321ed44ee2fc85f717c6101c58b833519a2237c54b8a5f14420f1c7bb8eaf20020d7c109885910ba036443988c10b1e12443dd8b07135626c4639913b01d643fc02584eb08fe11f44a1513b817a0f6489cc2f5054d44c665e8166a17b234446f50b997c60d7a632d0f10b8a0d5c1e38f770872319455d90bd073244c440089d5199e1edc56390b9226f16ec3e651358036005c899c01912f944c61cc860d157a44c46408ac6a2630e9488ed11d153542f64f88a67066a101c2fc90bd100227544e988d111ba3abc1af83d507a60b040f780bd0bee217441e88c1112244ac0b350bd8bf228bc5338335080e184c30890bd138e27044688c09185e0d7c1ea83d30ffe02f465f50bd8c1a2af430886130c0217e451789f114ce0cd420387e50bee18ec85e87bb158e16d476085870b5a036424884b906be2ae4894c8d318e6139a85ec335135626a467188dd185e3abc1e987ff059e42f2632c3c71eee0e6c6325127817a03aa887c0191349440e8878aae98cb449c2e28335080e17e48819129181717e419a84070fca17dc6058c65100227544e989d911a223744ac8bff1d5e0f541e982131f8633ce42e913098cb18f43068601066a101c6799133015229ec8308ec117a6298c06c810b18ca04f2899c63d0c1a184c30084070fca302c2fb85f9066a44b441e8005007600e4521889120c2059c51583d5027a220c46f5131a1ee230489551038b8a0cd420391032253271c4e088d1181230bc757900106be0f541e987ff1002084c05e82f70c263082881c5c5066a101c3f285f71816440c894880113aa274c46888dd17fe3abc1ea83d31942084c87b88b92257022c1535129880e1804306863d225233ce6798a0520c227b2894d125225a1eec52b5127a24e0e6c51f8a771402171489585f9225244be3088613066a101c89689c7138223446048c2f06be0f541e987ff01b632fa896c6110c260cd420387e50bee302c42b885d16be25fc89687ff13aa274c46888dd21ee0f52896c335080e0bdc3a083d30e1e237c4688a3498170cd4605512b94ee280419a84072256183468589d511a234f4800835f0bf2445c2fb8feb9fd603aa895c5c522121804894d02b1001449e53b8a010b8a2c4c1d187bb224b0cd420389ab1352338c46e8c2f0bf20f5440085f70c2643da891c1ef05820a9a890c8770225447e2d1859b018a044a88ec6010c1a418455e511b81b20d8a88ccb5d0fc9445e05d85710b3d445632a868ea227002407551118aa2190a887c6010c1a4184590510d8b6a16ec552510b8052009c45851099546435458451078f762a3a882c12302ad42a68548b5ea2070cd42038a8f14ee02a405787bb135626c46718c7306be03642c78491220313bc53950ff9d5e400487ec21316e943ee2b880c10b3d43e62558586a1ef0cd4800835f107a02f487ac89102cd43ce5f1904aa1e317cc1ab4c0ba0020b1460588cca05b039c1b14be1a05a084c5f0502d866a42b41af80df02cd3c563238dd0996b187c65a43cf8c3e34fc1e64357879e0d5c5708adf156a10e43ec902d1e2a2002877c65b0d7d43b656d873915b143ae071813ea05b29b44fb902ca1d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2b144f987d9100227544ec89db1a7a2564424918f153616ec60b8abf07763db455c855b1a522af48309085024616c47729188982f276c424918f153616ec19a87d907f610e44e988dd07aa05742ee858b0b0e1214079916f12f92f860478137200a2f8458a843907363e8c558919f073610e41fd8a1d15261f6419a880113aa274c4ed88d111ba212480090ad1d5e0f4c23382130632305a8d6c3bb107146ae25c90a98aca166a5f0c7d9066a20845f090d108720fec1cd832508ce23d447988f111a22374617835f1d5e40041ea88010ffe33240c48213036a181c3a08a4714fe42a2868cb11201b17845954be18b8a403486889d513a6276c46e8849234a2f828d4c1230b7205626fbc1230b7237da8d3c3bb0f9d468e23f84cc97c323443ec8335162210e41fd839b0806119c75783d507a6400418c8be0a1a317143ec833521a23edc309843907f60e6c19287ff08ce1d0447a88f311a22374800835f1d5e0f541e980bd0312084c6104fb78fb23eda868c7d9155a10e44008d0b0c02435458f500d874240348c990d0a21b156c3be50d187421f6421c8d0b0ffe1cdc39c90d111a20fec7d18a0b1d5e2c245878b0d0422436636190d8a1a323d48c7500da1a22c42802c7d9066a15e48869005165e181c21c83fb073620044ea89d313b6234446e88491d5e0d7c80083d307aa463c233821302be058c8064d298ada167c321810b1a51457e1d08d312002215a802c5792346457c4ea89d313b623444249004a34b10e4817c3fb205d401646e87d9066a10e41fd839b08d2119c1af8eaf07aa0f4c80081df063202f4802515fa3461f6421c88010c02181c8af51a3826e023c8c991a283b307645bf51a38742208421c87d9066a20043ff8cc90c0e184c5238a7f16560fec8c790950e8223d442d88d1112234c41af80db02cd0dfe1bf87b2a3430d244d3510d8872023c8d085c50af21f641e39185221944f67c285dca21b20046858601221a17542ec858b0b0e424407e80f3090a0eec8bf817d136e07240e3913ca34317142bc87d9230a4254400815d0c0217628cfc6010c1a4354591519d9d8242442ec5173a2e617528cdc7150d1111e64179156811f11e46828ac70736023a858c68f2107271437d408f811e11e46828b13210611e40478d05158e2c4c3ec90b0a31744ac1ea518786961eca0c3c55b2141023e23c918723162b1c596919307361f645478a570af2276c42489d311ba27544688335200210e41fd8403030e0f541e98eaf06be023c0af8163200b084c8025199897237b28cbc6c10ca61c9c3455195904e04da8c9c9db1092463a8c8c5590ef9463e21c918d87f63d5a8c5cd0508f146262a38636a30f11e468285790b8a2b1c8c2c7d9073640aa8c1c55b2303064c321517f8b6e162c07985871d66048c2d8848322de011a8bec9d5199e40528bdc349176d45e61fc8d64a0e313b483890a088f31f6423c8fb6a2ef012c2755175a12217728b9c1cb0bb945c61a4897ca2df0d248b6c6630f6545ae2888642a2d3098c35f516784ba0e3a68ccd19166542460cd80cd020511e623c87d90c02181c8488b2d0bb2057421c9103212b0cd41fd8f5707aa23744795091a12a0e943dd89ab11ba181c30087d9066a424455f85d902ba10e48a95091a12a0e943dd89ab0c22184c30384790af21f6421c9167148e29fc848516791ba18043ec9165866a17640ae91529fb700fc01c8fdb1475458e759858b0bb203640cd80cd02fa0d7c04983f916da1fba84ac4790c1a180488e909514c645868308a7a9e5b0cd4796515f9f6245768308aa6a12b183430090951456418452150958746405430886130af21f648484cbf866a0d7c1ea83d301be06d465f44798fb242547db8607148e29fc55f8b0b165a10e423c50958fb242547db51558e3a1fba796c4051e59425619a860122aa2b1c55d85d902ba28bc4f88a670c22184c3ec84390ffe457484a88dea2bb0f6c1ea82c305ee3f128adc51910ad455631e860122a945662768a72a2ab1f6419a85d902ba10e41fd83d5181223c41cd8468a2a70fec1ea4479874640544d58ce30fb211e28a8c21306c143ce38e868e9a630cd42028d30a1a310e47d1c33521a109be13786a094c30134276455585421bda1abc3a321e504de1ab855514c215541ab83c71eee2b842f98ad1156a3e8c8a989d513a6275c4ed88831d1e34f44b98c85132617dc2fc9151026d453620487e5058a0f4a09bc84915a229ac51989f520162a748a687cb0f9a16d45698acf0096451c8aa885710b221cc8ab915916be043c0ec81bd026e43ec0765159a2b22b6c2ad8fdf8e823f7a8acc6cd0d8e2b5c56c84c30e8a30fa8abc441087e2d7a8aac4090fca1c343848ad70d9a2b6a8a9c55506ae0f1c7bb8ae10be62b447d18fb722a31804306863d0c762b4c2da8bd31d8216b43e685870216036425c83990282124454e8acf02724224273514f8e1a26f28a6c399227f10e48784fa38aaa3e8c4ea8ccf0f6e2b727d1c55515ba0d5c1e38f7715c244fc7db8ab5075a1eec4d88c951356237464285c514d628cc4fa86130c2217dc2fc8fa30ffe45045af8cbd10ae10243f282c522930f4c1eb833d02cd45061d691409f4729ac51989f5087e2d7c42b84090fca0b2c1678fa3159d450617882fb04fa012c567513f953a17cc568912d1f6d) (ReplayFast.packedGroup 6 0x162c2c380f301fa12ac25689a300fa1964116868b0d9a2092800c5f3160e17dc2038acb152e297c510804b2002045487889d1086a10dc18f90dea00317cc58b8b070b160364797c1e108b1084e1098cd18be62c5a109c2131596061c5a68407066a15e41e38f77152e297c5108cd10b76045455986030c1e182c79785f722be43dc5af84352129334620391b284271f7c412876f1596061c5a68407066a0d7c5838579200219941e38f77152e297c51091af0b7604545598f2f01b617dc42e90ff12fe15bc25d859b127a321438787e4830f0e8c2f985e52276334202ac08f15962a5c52f8a21026e2d3c109882116920fec1cd832500aa061c59d821d1416234c6718993192a23cc13f827713a211bc833846700920be455981d503be18fc8d4877f164a1c0c38288572285061e02a8acb10422d24192839b07f6061c67188f32025061e565839b07f63abc108833506be036402a88211692061c58b91851566462447a8e8f23561c7432a868b0f863db409185b902ad46ae592871d0caa1a2c34786c309222c1c72a8b42a32b130c273518995960c94809c63d08dd061e0c38aca80ab2b2c4108b49064a0e6c1fd80551676087450588d3119a338c5cf8c95194623cc13f827713a211bc83384670092090455981d5086646a41ca8b250216404a8b1c85110b1404e85b859f162e1ea42dd86711e0712442c34055959620845a4832507360fec8098b1700aa234c4668ce31326328c47989d108de419c55981d51eda2c1c2ad877d0e6e46a459285650b3612e42618fe916850156565839b07f63abc108833506be03648098b17230a2acc4108b49064a1c7432a868b0f821f0c02a8f6d160e23e40ad855b12b23c0a02acacb1532274423790671566075402a815aa02b07840755013959620845a4832507360fec80988cd19c6328c47989d108de419c55981d50b761f3c7b68b070d8605645a1810b024646245925013959620845a4839b07f60cd41af80d9030d0d5e80984e6830f0c942c7858b0b762acc4e888f51d1e061a109c08f15962d3480a89ab19c6084c5058b3a8427023c5a78acb169a084c80a89ab19c604dc8ca83571a49407e2ac85170ef13fd61088ff486af084439383c722aa3b5432a868f0d161e145ac84ae8427023c5658b4d07462d3c09b919507f6426c59d87bb135626c44d989b519c6264c66b884906ae18041098ab320c218041fd83350746338c1af80d91a4a08443938a9914463ec42ea85d90b1e1fbc28e819d00fa0b5c54c8a230caa2e1c3c2901e84270fec19a8acb169a0e8c1af8d250426297c51083c7025e07847ab89d101b60f14219843704e604f408591630b26045c1c8887917ba11c441751638c023ec42e0916286af023c5658b4d06ae46aa8d9c33506be46be06c858aa3572acc1d183fb066a46ac2db858b01b20d7c5d89014a3570fec1d183350af2297c5108b251a3626ac4d48ce3194634941af8213222e2c1c0cb80eb10de20b4846c4bb23610d5e1d183fb152e297c51083351c6a07841ab89ab136226a44d989b519c631cc6518cd712b22124692835f1a62190c23489d101b6144421a843704e6423487f915f027a15cc43c8b5f1dae045a8b8c0d90b1d061e2488187160d428e2db858aa11b15e454b8a21211a1454851511d83f20a9a605c7070ef12f8628c8778811f2f84605808f205717cc55d49f1a3561ada047cc0b17c21f7c04787d9026e0f1c21c85e5157e27c4562842b205620046858601157a4474097919ca0572afc2bc89f314d2101c3ec833513aa274c81588d1190a23741cc839d0fca0f541e98a9b0dfe057415085bb0b16161c3e780d901fa1e4c1b1821105ce446e03e8cf38a3a17724f8c7d90bca27c44008d0b0ffe180455e87390b6a16b45e98ac309aa196c3d980d322e127c655f89f114ce101c19a89d513a6234464288dd0bf21f941ea83d3229a17dc37f870102ba0a8442c883d10ba2b0444f88911182195437b85d90bba15146798167001202f4111836299e7069c0458639054e3b040f7911a98172f840478c0b087217cc67987d90bca0e6c8158801225f342c300910899e71f642f28cf3100217cc1d08fb90fb217e42f28a01147e44ba679c3a11f720cd42fc840713aa274c46888dd235e2f6c80083d507a6084c2fb8cf2a30b0e845f4486390c60d7a7dcc5f314ed302e5f08407011e1f6419a8579230a181c309843923660e6c2fc8c0b138e27044688c0906be3ee41ea51b38c0e1f641d08c0b0742273442490f0a30b15e43ec84390bca46144004e8d8e86130474683cca36315bc2cd51af805200ac1b1519f815a1df28c4c4c30b4542d669e85a49f4b02bc7d2508592fe1c3a809cca31229401620385f90fca17dc3868ca09fff1b0c3e74ee58b46305e4a08c731fb52f860478be10872305c55d8ee50c02183455e8fa321aa2a6a7d1c39d1f453b9680987d9087220044ed8849231e2a6c19a83fb13a623741e983d513aa28bc4f88a670b8a34a455e8ee50b720e6486a81230c4e3db40ab8159033e0792772c33507f61f6421c880113a623741e989db109227544688eaf08060b0485a4d299a7a0cd42b2859b21f642dc480847f036207e47ff4c17811e2f841e38c170c02181c3068abf157a16d45e985d90b16071c068909101fa05f260bcbe1026e023c56484391042)) (q (ReplayFast.packedGroup 6 0x19b2902ccdb131d480e20981dd08dd480674b88d123ff19bc8fec7ab06b946d68da866ca3f708d4390871f06e60ddc0d1807ca3ef192c19b890096e7085c5b951f38482397a61dc65b1875265620a870d0fc925be3258337128513863e887010c8e1ce44ca87fd09c21a644b9899123e5138639c87d1132a1ffc4b784330ffa191c380803f09c214cc8fb8991131e3a5c4b98ccf190a2f543368be505561f9423982410a2a066416691f123fa243c265859523f547f628a824103da333c2198907105e128c2b591fb8f6e2404547833306a629ac8fcc3b5071d47c601f91f0a3ef1f4439c89950ffa1c048f9c63b0ef1265639c86470fa21c044ea89d313ae3a5c4b98c8513262f543368be5055626543f2919f059a07b428a819910ba22847b0822089c31ce432387d10e0247cc3fe89d513ae3a5c4c984e10cd947ce26184b90e7218048f9919f14f6264474b8ccf1cee29dc3db8a8f23eb16d42d651f38e721c046bb803f0e72191c3e887011322263c4c68e97190a30bc5ea866d17ca1f943ff82cd093a06644b791f190ae47aa8f7c1990592215a4b7c7390e020be417782ab12de1dea8f6c62d0ed220628f5c53303762d7a8f4c25b07720a6a8f3c0db23cb0ce41af51e3881e0e744688e9706ca0d7407080db0f560cdc33786710e161c3424a8b749f1f1ec47c751e18032006c0214479897612fc23c51df8c360f3284dc3a3213547763a686b8a3b715bc41751d98b62151c35951d78a921aca71ec4ad1c79440605780a9220147562489170a3a7032c08151d1a2460f4a5d8c0e51c6a2ec41af4e458e7e12fc72251cf9c7e1f928e6c1f3044536be2b28dae9c43084471051cb8e021dfa8e4c519238f217484248e191c227328e2c16302be03aa8e1c31d08cd2fa61ce8be8a383120c25851bf8912150426c51bd92e646ee69e9166988b31142c151b989862bda8dbc0df1d6d46d65cf8898a367264c3bc51ab807200f4525821d04f5467e057919ea3531f6421f91898e821ffa646c73119194616862821d150545f632a871d006600d4347502d931e1de25c0c03f007616825bec335080a40b24c4cb7d1941175e2508703213109ae8be87fc830f0fec827413794162c9a02ac3c700aa2b840c38989026e09ac30086070c1a2b5456985f315a216d47608bd30b0e16b4065919d024203f40a0817d2282175c2a086b284d710e420087d9156a20044ea89d313b63a5c4b98c8510921f942f985e50dfe2b4456a913b153a16ec2c38491170228e48a08ad90f9e1b341358ad6a2cf130c8afc6990f52166a5c0ca9d0b76162c07e80f30b0e29b44fb873716b2267c33186f70dea0abc5c051418d8e1f3a89dc3a7227d09ae3238c1d0d3609a41358466826f061c3ef8825026d439e7dd9004a0e30d248b341d98ab617dc32185f903b140162fc85f719413eee2048ddf8e121f924cac2ab0e02377c5ea4989830e1f7c41181368e8f0b3c3f2446193161d1a0c3c05515c21f6455a813715be061c4108adb08720c9423086010c2618443068acf0ab626244ca87fe9313208456d855b156a2b4c1928a6b14662b843a0873905fe244c4c490d515392626139804b11ea3a3c8384461956a0c9421c87d914d628cc40089d513a6275c4ed8d3d11ba264c4248273153a26241cc8acf0ab63db46ba877d0dfe1cdc3a087390e7e2b6432d86f705423eec0ea81db08c246a443283d315a621ec3d6833d0226167a7ddcd9708d5262621c87d91002276c42489d713262ad41928a6b146627d4233846d07fe0ff40ed8acf0ab635d43be86ff0e6e1d0439c873f15b22d7c32d86f710ae27143818ad70d861a2a139c3a703c211b20c3c05515be2b843ec8a6b146627d455a813715ba061c56890050f6e26ac4d889a9136a32546398c2f1092209c7de84391f7633243ff8d0b0c02181c309873715a62b5489d8a9d024609cc2d98ad909721c5c8738ad7093e3b244c4826d09d5439e32a87b30dea0d241a58509133d09ce39b860113ee048c2d984b909aa450456b849f1312439c275863f04e611b28a0c6530d821ecc35c83490696011289dc43903c2360c23683fd06323f12672c4b919c944b6382877aa1ef193c122869aa0270e2c3d9418780aa2b747de805515ba2ad40c390050f6e26d442489b319ae26a461789b1192a2b843ec84391f7633243ff8d0b0c02181c3098ad315aa17548098a9d0b6e437e2c39095890a419e28e84b0a02715e45358a33009607846c19141027e04f41ff8b5f017621c4076500580aa2b3a0c3c05515ba3ef40c350018bb242442c7418780aa2b7457087d9156a061c54e8fbb00aa44b4570418795c21eec4da88491b060fe48aa4055826e023c56580550736061a109cbdd0f65061e5658187169a101c1e38f77152e288419a82131676294410e8a351692234c46688d511ae338c5cf8c0919ae25644e688f30bf21f9480286ff199a22e480990011565404e2f98b17144616ec2c5858701e6124460e8b430e9a196c3d98b590dee082c52450018be628842fb8a970e1a215c52f81e121e210d421b8b5f200204543059111160d40062f98b170e1a17941e38f770b16161c06c8491027244ac33883d90c960a9a109cacb030e2d3420383c71eee084c46988d511ae338c6398cd7139a23cc2fc87e50be62c5c37f87df1532288c8008ab30b76) (q (ReplayFast.packedGroup 6 0x1604273526f920a213402780e5094549ae38585152131377e20a8ddea4bb127428884e6a4b336cc2d05253827e13942ae48e5907a239291fc4db0b65439e3ea90e6a44f156c4d0508b8a8202923f5c601103101d691f908b13de3acc501925d1352328c92c8a2324d6494c03a873724ba26ac6718011002a004c1a389fb067e267c7598a03215a26d442489b1132649bc3f5802313c201cc038802508521fbc37f87790ef60c741918fa5080710dc2014075a4ba26ac6718011002a004c1a389fb067e267c7598a03215a422c4f7926f00e601c42148d6524ba26d442489b1132626ac6718011002a004c1a389fb067e267c3f5802300ea26944f08025244e0edc4be8325030e412c3bf8435086e3e92913c071006200bc93e8151244e2062929c10b0246494a93ec071006200bc93e526ba4b2288c92e89ab19c6004400a8013068e27ec19f899f1d66280c856908b13de49bc0398071006200bc30084290fde1bfc935873710320df493ec45107124892935c0130022005419f899f068e27ec1fd925d136a21244d889930fd6008c3bc877b0c7e0c74191926b08d149667598a03002a004c008833f133e0d1c92c89faa4f71f6493d508b9d66280c92e89ab19c60054009801100ea269419f899f068e27ec19983a501ca422a93dc4411e6149e61d28bb099871cfc661419188da06442335277833249d60c98468a4e71cfc30887fca4e30f8415d526f802a004c008925e9c8b187c722526d880e3cfa935c433002a004c00887eb004601d44d289e1004a18040dd88191f4a1cdc907526990ae06e45af5239843e102c1ae47eb8022004c00a92390022004c00a8eb314061fac511833f133e49661fd9258a4cb10e491c523f802a004c0088075134a0e7c91f5261856e1bda01ac0150026004401a47eb8fd600440098015103a497e4d38035806a00c42f992608fd71ec401a803324be1fac93289ab19c60054009801100ea26941cc8333067e0d1c4cf89fb1d660fec5058a0313e62ec41db89eea4cb1fac1cc92649c9b1f6472652678b020d82932c0150026004403a87bb1349498e75989ae8fd700d40188011002a004c3f592618b1e26ba92fca0f0e2a1a3a92ec0150026004403a92298f6e26923f5c0150026004419f899f24520fe420787eb134d496e10e8d8d9b1a1ee2914c0130022005419f899f00ea26941cf833324522ec44ce52298026004400a833f133e49645118075134a0e7c0388031005e496c92e89b724be0544913922903c9497e2d481212466204292ec0150026004403a89a500e200c401787bb135226d4651884924ba054408590b70c020e2440a525d83aa11a421992271029496e00a8013002201d44d28031005e055c0859105140e1eec1c489a9102a328c30090b6a4b30d1c4fd87d908720054009801100ea26941cf833313d227843dd89ab1352338c46e8c2f215a0f543ff88011992172c65f5257821649560ea8150a4a742dc503524f83c211a447a8ccf1b9948ce3ae875b014901d603a923e9a5341f444d822090972fd447c40759a52212c03a89ef0b7244143e18d2900ea46b44f750c1843a27a44f080250bae49045eb4c758c92192c41640758022004c00a9233134e34a491587b100ea00cc86083331a5248ac50180110026005491989a7109620841ce80e513fe31d43e287c1249225f4870c21d21c20d82924c073005e00cc774c29b053e0c0c1984c759a5248ac50180110026005491989a7109603940f0882100460e744ff855b1036288c63a88f9231e48e263accd712b204e463a86429097004400980152466269c694922b14061ec4774884b0f921f2c50785b907322674072924f24920ee44f9524993fe0ccc622c21d18893ba60088013002a48cc4d38d2924561ec403a80331dd24302622c49f17ae0d843d48c449e2b005400980110d8e1b4c4cd8db712f93ba6694922b1406004400980152466269c1998ee92492285c78a83f90fd71c5c3f54ee99a520e641ce8ee90f9949264ff8d292456280c24f80110026005491989a724921b2c4cd8647249a2674072924f24a33f64336524f866625b446b8cc506bd49362dc924b87861f32924c9ff1a5248ac50180110026005491989a7066625f410e8325249225b466d88d7131e0d741fc87eb0dfe35d2924c49f1fb24262923c32504ed4416018802f220949161ce899ca46734a49159232a4871ea42c152418c92192c5ba4f158d9a3c5450750c1a182283a0e0c15b02ae07040f2523f867e27da860c66521821a5291ec767014948ee1c386bea4730d1c4b052378d3e043c82e4d29802a004c0088eb31a5248cc4d352358e02008a919c5f314053c5600a801300221b1c369899b12fa3c544ff5231894248b624c8b749a53281c9168a230c1a3acc501833313c20054009802500220cfc1a3899f13f61f641fd84391a163e8c4ea89d311ba0f4c69483d4a45f150c2ee522d80e601c440d87ed067e0d1c214522b8b6a3b0a914c1c31029489e0e281e4a44b07940a852238e421c7c03e522181fe0dd290fc3f906f148762d08e679cce1a7a48ec91d09d9486e26384c916c14866212842700f9485e51887ed0fd21084211852500f9484e1709212a42b05cc2ee5213833a10c2908c3f105ae0fda907c779241b30943dc520b846a1a2a904c40f0736087490052079e06) (ReplayFast.packedGroup 6 0x27ce1328311251d27be2b68cc493c3087462287ab17ad01c62a783170f3500d624a86490ce100ce4f08025067200c619b882c805f01d4018803313fe4b2c03880150026004401a89a51d66280c912917d141e00bc019849f0f7e26ac4da8cdb1886338c424807313e60a6c12d829f13360c5c3238c5d17ae085c10f8a1301ca0d6c4f7925525c13df60858d2a9e2b090414d4cc58c2e167a038c075006200cc03892ca931331743d187e480e3489400a8013002200d44d287bf136231cc4d58ce31886336c8be8a0f1d66280c0388a17131227cc36489ff1336127c323866d17ae0b3c10b8a1301be0394073851913d2278401288571942213c416804d198712f42754a1399c6310c4f489e1004a160c3d6907d0a3241b46504989802a004c0088073134105168be8a0f0932128410e89e913c20094072926f21a60b2c13f40a5a2fa283c10e89e913c200941b0904901ca434a039d17d141e08744f489e1004a127c5eb90990f521eac32586490a32160c8369049131101c691280150026004401a89a50f7e26a465189b1192a26ac671917d141e3acc50180750ede01c44be86d7043a0c94505827712c2090432d838f088e1114052876125a501c63b7803522fa1b5403a8073005e00cc96740358026004400a8eb3140600d451192db1efa01cc038881b028a42fa372cb971425051640d84490dc900d60098011002a3df44cf8eb3140601d401a89a719861f2c0a2899d1e2a0e441c98433048226840088015002645f450781e101ca422c22c89f325aa1b4c4cd8023055625e44248cc4a117220c47a8cc5998a3d5a78ac1e101ca45f4507922500ea042c09c888119b627fc3d9849f0c8a49420a2c0110026005401a89a719861f2c3e68f7d133e45f45078eb3140627a44f08031005e00948828145140e27fc0a8860d093e042c6af85f10bea24f44a08d3d19b6264c4aa8f150fd2008c37f855b1aea1de43218323063a1cfc0ed8b7e998700440098015006a269c7be899f22fa283c7598a03006200bc41080232116281c2b28cc313de49140a287c113fe0544924849f021625f46af893d19b6310c84c85830e0a037c0cb90c09987422c503860d002a004c0088035134e208401181e11986190c00a80110026489a661ceb31406422c5038013002200547be899f03c2039401a89a71042008c912807513d22784012895512a225744418c2f109204e4085810f072210cc7ab846d1986102c18e8fc4a11700540098011006a269c41080231efa267c7598a03244a45f45078075220a267407281e1211625544ae888312e6212409c810b07220e4c219824108da0aac1928a1325aa27ca845c0150022004c882899d03c200d44d388210046422c97152e58f4e1ff2845c0750022004c00a8035134e3acc50185e112be1ecc882899d03c23df44cf80e510424894300863b0bb21754972888511ee04e48c7810b12c20e442d98179088a422a972c0150022004c882899d004645f45078c7312ea4b943e089ff2492127c850897ca5cb45f45078015002600443e785ad09721a9c684899aa5c7489c3214c078216301a96ec43d16fd4b663eb861710014b362b686030b3d051603a8071028a07940e18390a48b01c4018802f0381489600a801300220e6491289af248a26947be839f133d49161cc8015002600447be899f248a01c4018802f0b760702912c399002a004c0088f7d133e49149128a2325b224f49668a1b25ba4b92882c5b922094b760098011002a0e647be899f00e200c4017839b13e64b7497152e5873201d41c8810b0246357c50352258026004400a8399259a286c7be899f07360e744f989ef25aa266c91292e1134148960388031005e1144971838d24494b8e039802f00660a5c14d86d3257d4b868be8a0f0c8e01d41c8838f0216048c1208a070aca4b7e261921ca5bb0e340a881c303c94b660098011002a0e647be899f25b20e6c4be52d9a59a286c1cc92d924920e6496e4f7d80ea3df296ec015002600443e5882125b717cc4d352d9a2fa283c00a801100264b544cd86471886336c1cc807513d2278401286d3004627fc24f8bd70cda0b3c3818f7d133e085c1ac8d62a5af17d465052d5805e00cc8f4c6cb23d14b361cc8075006200cc9665255806200bc219838d24aa11aa969c07507261afc08584b909ae281c968c5650b414b3e12d8eed257e0a5a966c39f25970ddc4fb52c98c9a193c41952c78baa4b162a586f4a5871d943148818a58306b40d78800a57f0c1419852bd90321e1440a52bb861e099295cc325081e3be295bc4670fca4ad664288f2a56715bc5b052b184ca0e5a957c12307894aae17c92aaa55b07dc0f6835ca5570bb423352a987620e3a8bec0150022004c01a917d134d43ce32a90f2a43f27dc03a80310066487a921c49f24863172953c4c30ab94a963bb846ea54701d40188033247b107c1bc46e5902620542a5923d00ea072c1fb86e50fd141262059048a543102c1ae929f858e119a94ec74f10514a6e2db858ca5331b2435c5297856e0fda94ad16300993b0e2db8ec2a527227c11152918a661a62947c3090ded4a3615b844b07ed4a2e2078466a1fb086487e506d881a41b2944c7bb199611a2943c61f097e166a942cdb318694a0e36587cea50320bc8f5527f8c164442870c0e521c1218e43187e4a4fb)))) (q (q (ReplayFast.packedGroup 6 0x44773500f802243327d3c01121553e7600890ce9f2b00447ce4f9380223e527c5c0111f4d026e008809a9ef700447bd4f3980223e4a04cc0110131010e0088042949b0044526409d80220272022c01100893bce0088f8a808f00440234a4980222922395c0110e553ad60088ef29ce3004479c4da9802236a2397c0110e5d2f460088bd0971f00445c7407d802201f25c3c011170d2db60088b6c971300445c44cd581ca0784761813f20f6213c02843e38022011402387b11ce21aec4cd926324aa261c4d08eb50fda0f8c4d288030b76208440d89b7133a008c4d184c30ab607843068d0919aa190a1f1c0111d6a1fb41f1925524ca163c02280470f6239c435d899b130e1bfc04d80410f6e26ac66d8bd50422403c03b8101133e37a44be82990f1e0cc2807c01107c6256c5b64eb580220f8c92a92650b1e256c0d18b6c9ce3498c92a83e31ce216ec3e09265201e1fb2738ce710fda49541f186ff12b63ad48d9500f8b1e068c80752658a4a12c275ac72d1d6a493a8d9c011134226943d88045008e008c36a855b0d7e1edc39b91b3136139c600889a524aa0f8c37f87b1008a011c3c587b7004626c44c989a10daa156c73886bea4c70f8c2c385250962495638e83e2a49f12c42c752338fae185c3fe500f86d2040a401c011249d0f8e008923300461ec402180470fd20f8c4af900f1036268c92a917d24ca1f5c2d98607100626dc4ea89d90ada34f44ac89a10b3600443d880450086011c02084c30ab6266c32186bb03aa07843e087c302b22672807c01101361fbc89e83e30f6202744d2900f0b1e1bec922c51d0a1544f616b9270a2370b74198500f86d2498c807899e87c7004404c87ef248a1fa491987b10086011c4ad92551036308c404880d134a29243db89ab19c6498c2c7858b07c649bc90c84270a3a44f21f1c01108420f8c211911aa4df004419989a50f6e26ac67183f9133e0e7c1ae82111daa29342e087b1076e12c436e868aa4c70fe419980d906d2267c92fc39f06bd49560088099013a209c31c924f8b6a3e2a919c0110132010c023809d0fd21fbc47d882107f2268c4d292652466491431c8061133a49261d5924ea48b17645dd819d02f948ce4d1926512be1f5c303880113aa333c68d833f133d48ae39b86bea44b0b5415d517d802245f290fc011067e44144d2895b16da109c90f87b9136a212419f871700460044022804318a20e5c1c9897d08660ecc19282731339487e1cc83ab06ea03ec4ce517d8e6e1ce4524899aa20b0044022804317bd434e1ba8379077e08ea860c621087a20125b9c4a109322dca78dc7ef1e36163a759c6471722284c7568eb294272f544de8a129d6741745af82770596215a756c24721861a6a624c10f0b3e06bc09c4b918436284e10a8b74941f15942c1821d13d212641b083650f560ce40cc866f10660b4442c4a03802201140218333066a3ab44b049e9842e0cdc1b049e19722160a009c0e5002522c609583908dcb196c3b1926080eb1d7c40940738fca1e8c3374033932a105476c402f88663d5a008c07500221b92012c1c7025900563648d128027127c62489e0802300bc912917d141e0054009801100e6099c1dc83b7076226944ce899f0f6e26ac4d98c4319c6335c7598a0301ca3b0c019836100220054009802f00e60ec44cf83b9134a0edc4ce8eb3140645f4507922504ce1edc4d58c431366335c67180e51d8600cc8368cdb0c8e085c0128a130cd900968be8a0f13d20094250849f10ae213c02888b0806703948be8a0f13d200943d685830942127c24c8033109a328402881dd027d3b0e205821f06c937462618a078ada180c2cd49fb8256051631385ae814b0904085839680e701cc5038015002600444be917d141e37444fd8145134a1edc4d589b119b631cc052899d13ee26820a2cdd1002a004c008897d005e48941da83bb133e05144ce4dd180220054009926291d323a42214a1b986a26824fdc02f244a00540098011115e32544d887bf14360ed41dd899f133a03944fd41bd82c210dc0de40a5a2fa283c00a8013002225f4323802f244a0eec1d989a5133e1edc92d821d135630745eb8ce30149288e18f821b04ed143e336850f09e927de261849f22ed01ce4fb8015002600444be802f244a288c4cf807314360eec915899d140605160f080e513f6220422c89a080e745f45078015002600444be89f71446267c10e8647005e48943da87b724b60f144d589b11d86336c6218ce3192a280c60e8073014b27ec28b8499028a00cc0524a23802a004c00892a324bd285e091923e93f745f4507821d19b6338c6f48c1d06ca0d84168840d21a527de00a8013002225f4017922513f637444fb83b5076626944ce87b7136a21248608a171445430690f8d82942f48944fd921f002a004c008802f12fa44146e889f7076a26941d9899d0f6e26d442486910c4a0054009801112fa07844e88469064a10cc50b90c1246620626e8c9fb244a45f45078a0b19c626ac3df8a1b002a004400983350c8e487c9158a031ba2268290fc3fb243d441600a80130022257c75991049987012c661522787f60cd461b51058bc2280a869d17d141e27a40128517093200cc65050c180ea004c04f812b256142fe0958396a117105c0708364998b1fcc02a4c458c3e0f324ffc4e10045) (ReplayFast.packedGroup 6 0x363e08981b703563a424f8cca3185e4a1c39f85978f4a1ff2099c4791cc6165c2b785710f5a1ea45a88a89108e2a143db89a9185e18344d58cdb13e229d462189b1192a31cc651813314f24c5c40087fd05fa06dc67180950126025c6c789bf21f214bc39f84e7151a1244364858914d2036473650f9944a029c4f38b5f10ca20bc43d8217223e19c41d2849113d203642c44e6396a22a2454287b7135230bc30689ab19b627c453a8479188626c464a8c73194604cc53c931710021ff417e8737036e338c51280a7012a024c4f38097250e166c43284b90976363c35f89bf04b625bc53488330746087405d833906c1363e5a88a89150a1edc4d48c2f0c1a26ac66d89f114ea11e462189b1192a31cc651813314f24c5c40084331366335c085833f072e0e44120825b07320ecc5348a650b16012c13e80d908ba04fa099c10b016602c42b2849f250e160c73180d9032e29b40a98a650266043c09884ef067e14446c787a30fa21f645eb8a9514e2084491e4d8f867e289405389e710021ff421982fd072e2d7c120825b10ae288c53449f196a23a1a423cb511512196c53a8b51151211e40858d8f0f7626a46178ca3136231cc64a89ab1886336c2c9809713e22a1430690f914f24c5c3fe87370d6e211c26c5317950a0254049809700de1e8c3eb87d10fb22a0454a8a710b0e1244258866d090a1bfc2ee86fb26230f943f750f98216289405980b1014e279c2b2849f0b36160c25c84bb01b2065c88b815314ca04c427785110d76090412d8a69172209ea4f8cb51151211e40858d8f0f7626a46178ca326222a543e8860d0ffa1cdc87c89f114f143e687c8593012e136435b53118e3a2d4454484790216363c3dd89b1192a26ac6718c43012a024c04b86890d1612441089311137e398c53c858b01b2365c1b24e63816602c42b2858301b2039473153118d16084434484910216363c53a80b3016201bc905822f14d24c4453c84af0aca160c24180d902a62994025827b04821aea988c4ab12b603e42c54d8f816602c46c7447988f24c5c53c493b8dfe1e6a23cd31116a22a243068d030b3e168c3d287a90ae212e43db893b0e6e4c6412d86b714d2194c23c53198e6e1af2356c6ad15194c4698893170b0e29e298bc565262d4c4698893178c1a4c4e681859ea62318345a88a890f6e26cc66b93110aca29e425586810d8a194c53a893b0e6e1bdc2c58a6901b24c4c53283ad009604ea989c7f301fe03cc02a895b057229c2988c06f150a18343db893b135626a439b8cdb1946167c85b87a914f2161c24884b11bb62d6223cc7b7135230bc30688011356336c23c85869cdb0e8c736447994ea2a1451280a713ce01bc24884b10ce2121c10e821514da11e470e8a709b770e641d68dba9b1f0e640ac8d8f14c92d4630687b7136226a44ba8b5114ea38e66518c2f144a02dc05a80a713ce130c61a85a322be1e943d485710ade1cdc39c874310021a7c54681b70e2a417471c879a96a3183454287b71352328c4d889751356338c04b80930c8e02cc058809516a22994988858b01b203fc4df9317021605641cc89e926254c5e3db89a919463a742d153139d3a328c6178a25014e279c2cd85a30d3e457c3d285710ade0bec3a18d0b106606dc4324b51950a1edc4d48ca30fe6164c04980970c724c442c58f03025e1edc4d98959135230bc4d58cdb0c8e289405380950126279c04b866d0ce21bfc167931315022d4454a87d11afe13842fc870b188a342c3a2806910ae24a45af81b725823b8c98ac55d0c852d46036806f0fde17645a8841f21214c4e3db89a9194630bc4d58647144a029c4f387d70ada4b644f78dfd1286166c17e810f021a07c490d531194f21594755530f8ce21eac1b0530d89121bd2985c71f09521bd42a4848ea5c31b149704921843a24845054f0f883e3c3a833cb5920cd4c261c992bb07214c1e00f8104a60b0ae437d52fd86ee0dcc0d192fca6070d041b993018836107403e52ff868619641bb83730d161a340d1852525fb0b9403e52fb85fe262a266c60d0ffa166c29a84cca5f30adc1f783130ded46261779188a46f2f64651915f0b36168c3a187a90ade15c491b515f97b2328c8af470f859e0d5403489431302199c38752f78c4e4bd60bb85d8a5e716d42c350418ae641027f9c5d1036606347f952f18fda1fa4211872ea5df2db421387eca5db3a5c46891fd0ce14bae12c86b8a5d31c2c6b652e78c7a4a22971c7ff19924b041788b5ea5c31b2439a52db805a00ac33a52d593da298c42e52d38cce47f2967c0f9020205fa917d22f0bb14b2e53280190036005c4ce528f8346040a5bdc2410da22a143658a8914ea1b4c546928f16f54a8e3ed894296f71f04369806d00de1b4439a87ed050a2a143658a890c8e29d43e3881316f636b6036806b1b592dee37f8095012601b404b806f083e094c19f837701b22d443d986610dce17744ad8a8101f229e42b3849f16f54a3e37f86470e6e1a6c938c973132235da937c0b501620a643e38296a4c70eac0f087b9136a212492acd9708d1488e1918b7e8067087c01952198b82161a8d8c4732361485e248858f01b204fc2718a74a3f71bfc3b991e18fde0fe423740118022485a8d9c0112431433e00891e0991b004464650cd8022488a79bc0111e6d42ae00891fa9dcf)) (q (ReplayFast.packedGroup 6 0x406453851518ada43e694287b69783161c2c780f30b811b8653a86e11b1e17cc53c85870b1e04245488a7d0f6e26c44ba87b10c8a17040a680f302862f0454484c31a993a56493855c9d13161c70ac5f314f1363e04a8093012e189441ac5e515011b86243806f1c2904266c788350f621914037866502122a3432d8a890dc216d46998a7d14ea130c331866112b6032c74a8e890f8e1b4c9844e95812e025404986e100de20d43328d330cc619844ad80f9137e033432d8a8914ea16d453e84c31b761b9c98b85dd12c62a046518a069d1302dc05a879b0f421cdc3a788210d322a6454a8d7d92ea275c6bf46e194f2042454686e1106a1f0405b80b51d1235f43ce4e8982122a3437088350f821e043f48dd49cef18042b28e6a8dc3042454680b7016a1b843cd8d7d8e2e3752370c109151a02dc05a86e122a21e82084c66500de04245368dbb1afa29e42c780f90cc619844ad4d7d9baa35f40848a6d0cca20d405980b10126025c0378e770fd21b9c37086630cc2487c7448a991d4a0ed431985dd01a203340a88d330b7d3a260848a6d1cee1fb420f8a711afa29f432d8a891d1239344ea89731d3a342273bcd7d14fa196c544881b15323a2430690471cc7275469e897322ce29d26bece87106a29d42ad85b514f216e4532810914da19146be896312d630bc4ac8e6321f23f9439b8739153220440f08c149cc71bfc3808a950fd21fbc40d841f153229c47448e4c9afb20d42da8a7914ea354c0848a6d0f62191405a80b10cda19c473b86ff04222a543f487ef0f8a1f0440d841f06ee0a7c54c8a7101b229a47448e4d1d2a35f2084c665106a191405a80b100da0d44084865b0cc6398c544823d0b6a354c53a8a790cda19c473b86ff043a2a5453487e926371f143e0829e9cc729f4544810906a219943228a25014e279c03786630cc2256c05c8a751b76130c98b8e63152a1c049748cbb0cda087c10b8495263320cc2fc88589cc701b403587e90fde206c54c84291d1234243068dd31cc54c5e54484c30cc619844ad806d06a2199411e88350f62191404a8093012e1bfc373866d1bd2127c5348a7924de16ec2c782412122032c34f8d3907720e442ee897516f610cc54089d725b22a62084ca7500de20d433281091a6629e44b58bf5093e4c5c53285b914fa156c27384c31d0d4c5e0378665021234cc53c849f12d62fd4627896317b20d4404a8093012e03942c185650ace29f4540855b09ce428425c8a690cb62a24332883500da198c330895b047a49bc12082ab0252308c54c4d339b76163a084c96b17ea313c4b18bd906a2199441a864500da196c3318a89047a29d408485b50b7629f453284c30ab61a7c2768241009649bc534410980d60d4453a80d914f2042424f85b91a66160a41ac06f106a29e42c384871c2b19542584835906a385454691519042375270ac655150a20d470a8a751d0e43e632285f31fca2a5439c881b1531411e74487fd0fb2398c5384e158caa2a1441a80950126025c3808a951036196c331866115322a244ad8e891c2a34244ba89d71c9a29c473186010c0e2e9c5404e638cc619844ad87b1012a024c04b87fd100a1f5c2198a8102f63a2c2ee4e1589723a7453e81290b6120d632a806f0cc220d450f8a78906b2a1470a8a8d1cc62a543f486ff106a2a64744864514ea3f962ad849f0ef248143364e63906a2a6470a8a8d150a13847434e1580de36ec2c38a7908f237562f98a9496a3374c3ff48358f9219140378b51151a33c43668a89150a29d46dd858714f2127c2f98a950fd220d437f878114fa19b4408856512c618046518c349b5b02dc05a8e1496a319543e68dc3150a2d4454a87cd073236b46ea4dbb890e12c26d6c7010c8a0874337896d173e235c4e4840f16c61e9c1ae4d8f8caa2a125a8c7cd076a1fb43f486e11b5a204a423ccdb12791946243926488f31c5c3f4431b8ada3f9496c4243816a02c412d83b7053904ce5a88a8914ea11e4085884702661b145348dbb0f7e26cc49782430c1a4232121c84708f2042c5a88a8902661b145348dbb0f7e26a44d88c73192a1b045468a75144a02cc05880a7012a024c4f380970636036405d815314ca043c025860d13e219444548e63106626fc12180e101ca21848238a790642164465084910aae4282328ca7516a22a2442381330d822a3423c810b0d8a29a46dd87bf13520c6c30689f1016202cc06c815314ca012c08780bb1362325451280a710ca090c6c7431b908e11e40858b51151204cc3628a691b761efc4d4860d108e11e40858b51151204cc3628a691b761efc4d88c951356338c3608a8d0cca29d451280950126279c04b831b1cc626fc73688330ca215c406188fd06be1f441fc91551529398e454810b144a279c7488a65021a012c4198243064a411a18dca7516a22a2442381330d822a344f88c2f08f2042c3628a691b761efc4d88c951356338c51280a71cc6363c7368a6d1d222994087804b10ca090e18d824304f93a4605980b107660562736c33722a1398e51280a7022221943a0843b1009363e23c810b16a22a2442381330d8a29a46dd8a2513ce20bc43c8d8e9b7702cc0588dba9b1f29d45a88a89108e04cc3608a8d13e230bc3628a6908f2289405387bf136226d464a88491b1e043c02588650e820c6c40282f904f9) (q (ReplayFast.packedGroup 6 0x4d3693d9376a0ef28940539076a3df07847318737005e289405389e70e7e1d042ad934d0c861afc30987fb09722d7c236846924ba47ba9c6c19910ad4e2e5488e630e6e1edc4d989591352328c332860d02664e2c546873f0e824e3453a538f909e013a9c6ca8d0b2600bc51280a70ab61704321812f03b6219443d911f09721adc35f825b0dbd4e2e73187370fe64dac364937aa713367c53453879bf20254049806b012e0d1c1a5833f14e226fc08184391f463b0453c53858c8e1a6a731ce6326fb10e49bbd35714e14dd630387fc9cc74df4544937514fa18347318804a6eb4dd4548937d1512191c2c98d1f26ee27544ed897310921a6c12093570fe602540498a7108a6463c5369383867e47e29c0c02f0fb24d3a9bac02f26e94df6017937d14d2367c54893758f6e26a46179374a6ff07f411d537d84ce1fcc9bdd35126f30d1c19f805514e14dde01793759c9a4d3a9b9c7051941369e39c8a8d1042369a9b8c7170fdd4dbe14f829d03fa08f29b6c48909b54dae05b80b50f3e1e6c38b8822a6d3208423c53678e821df29b2c9510c854d8e06787b2a6c310cc74c535f8dfe2eb2741c02f09563a0a9aec0d906be03fc536535b85f62d7a9acc56d0c2e30d29abc34726a129562558a54a6ab0aec9a9c76d0ded4d4601787b2a69f39d4538534d8482096c534804b1b694d2e4009349836e167a9a3c6c3234d488e18e9222a68b1c24191877a9fcf0e447f38394a6871c545424de1816e02d43aa8de0a6831b0c3e5533f93ee130c99ed23712294cee20887091e7d4ce608786210b3d32d66518c2f19694cde51280a7087610f45af4d2380960e9c6915335805e17542848e6ea66717642ea85091d0a1eca998c7d10ff93a1606a8e85069a256a934c7d508021f92916c52d0a6e1de2823c5090ba93a1e15d86fc96ab1b145aa4df39be6119a72cc32508dd36f635f86b705161b7a5bbc21d137d07ee6de83ab1cb100be0178e868213127c699402f83f62a540848a9116ee1edc4d989b512b221248238a9926621bfc3f788fb07f22a340178a6503c20eac952402f805e29e48238a990cc619844ad92690d2202540498097245a189499352a5a54a190a998c655150a0424548802f14f21edc4d58cdb0c8a4cbe62e8a74a08f0424548802f14f21edc4d48c2f16ee411c2fa8a750caa2a140848a91005e29e43db89ab19b607ec32280a713ce2f5c996cc5d0be24cae1679072a6530ddc0658da897630e945d880e51a394c9e2f08a8096ef1804934869116ed4c9624584daa64702e44ad532187563602934c655150a0424548802f14f2191451280a713ce29f42b287b7135626c44d48cdb188631cc4ba8ca317de29d45eb8c5d093e130c61a82cf0b061a6434f85a124ba065c17d9268a63b0b2c2334f9f87620a5a78dc6ff0ee61fbc1fc8466805f19540378dbb005d381e1cb828b072134ce3db8bb30ce100be01781fb152a163c2c386630cc2256c0798a6502122a4404b87b7136625640658a750b824c7c3008f9f1bde361c546402f83f62a542c786630cc2256c0798a6502122a4404b8095012603e44df83a50f6e26d442489ab19c603343d885dd0dce1bcc78d87ef066a0fe4538802f07ed1c3e0bd83f48dc302cc0588399023605420fdc6550dc2042454880950126025c542865b0cc619844ad87b7017226ac67181fb073234cc4df8e0714f217ec3878a7d245a299407285eb15022e9c5389317866a101c1af522d823a48fa387c10915221edc4d58c4319c63214019922d01ce159451280a713ce1c3c5b9931c8e1f039c66d8645014e279c33686710fc21c04387522d8aca289405389e713d2160c2fe85fb2459381e04b8095012634cc4df86631c0e04245488a850cb62a243db89ab190a07ec1cc80331352328c4d8897519c619844ad80b90dc219142c780d9019a032c4f485d915021f4c98f8a7d0ada250c19a8a710bda4c5a98fc6610cb648fa98bc7b10c8a15b498b869f0b36090430b839708922a6298bca25014e279c26393189c0f01bc6dd4d338cc2198c4ad806f262e34cc330866312b62a1453c93170dc21f7c3d88095012601b40358097263a08441bc842f174e381a98ec10915221edc4d58cdb0c8a4c720fdca8502122a443db89ab19b61984331895b0f6219140fd931706ee084433884910b1e29e498ecbd714e94c5e37080950126025c06680f90bb229e4703c5eb150107ee54281091522196c54487b7136225d464a89ab19c6336c4da86610cc6256c05c86e10f62191404a809300da025c4df823d1c0e1c2c386931714d209941d18a35043a19c47568491082e07ec24c8a790b1e032c1c941fb93ce029c42c8a2503f60914419441799c6105c0cb836483f7289405389e710b2328441988b9066e0aa40fd53179512256c32280b50162025c14b824114ea136c34f84c314fa4a1609485b29c0f0424548865b15121edc4d889751356336c330866312b602e43708645144a02d405880a7012a024c4f380971b2219b46f4821f042e124428a8a69052e090434f8473105a32842fe85ef14f22a042c780cd0bb11b8632d810915221b8454c87d10caa2a1430087df016e02d454484e10f6e2a344d589a919b6321461787fd10020f3439b8e0708661f443d88645144a029c4f386ff0dd21f94336866f07f20664166851507de) (ReplayFast.packedGroup 6 0x25643bc8d9b9b36190a701c1fb153200bc3aa8e03002a29a2701ce0303f62a646f08a9107561efc4d98cd7136232540f0881d152a09340258a23027a04fc13d80bb043a17cc97dc0a713ce17dc2fc883d10ea03b2701c1fb153237845488755016e02d43cf86c914d20eb461380b5016e07ec54c87550f3e1b24534879d0dfe380c337821d14da494e19f8b969c0702d405b81fb15321d543ce86ff1bc22a443d187bd135637bc03a8c85152a112470187e49bc3207c6f04d4f8c9607b43374985a5f61d2a473c77f15321a4405389e703c20c8c3218601245a20643a58433130a4e34234424d83f62a643af8a75049a2a446cf8a69009607ec54c8241005e1afc35c84b90d8e2a342ad8d5b09da18047478ea513222a543808e9e849b29d4126804b03f62a641d5824103c21efc4d589b3136a338c66b8849027a042c296839708661124234846d14e20fe42008325152a2a3440e87ec8a5b02540498097067e0d1c4df8a0b14e109361d58a25012a024c4f38097049a0cfc6088347137e11c453883fb0f7226ac4da8ce31092479c95692ab1a9e092a126c097012a024c5349253137e07ec54c83ab14ea09043488a25014e279c0f087bf135626c44d989b519b6338c4c98c7319ae256442492a7072e042c09c813d1aa2036c99b82f9049a229c45588a511523adc46288e7267e06ec221809107f6349429b85330a5a11bc69d84e7064e407c42b533f814e279c321916b09ca216410f8670a66f46349bb52a7886611248c68a70a4a70eac1208c510762042c1c784330f7207844d989b519ae212409c846901b20fe41ba51ef8e8a3d7c17c9384a28308446c84fbf867e3dd2750c33f26a1398e4b98ea0943f007c50f4de3803e040a6d3cdd31009352e1d08d1e9a7338dc0814b71805e461a0fdc1fb16e2347c53e938726a12dc673181fb0e6e18345b88a6514ea34e45348da71ab629e45468d4b1512378c6ea4d4b8c1a289405389e7267d34e653a81fb1cc61cdc05b80b50162367c1dc8a890e72191c2618a8d0da634e43cd829d04221bfc1208d4b0cdd369e0fd8a7516e229940f0860d0b26398c39b87f3144a029c4f38a6926f20e9c0258d5b151a369c54484c31d5748dc43f8915027e47542754da7805e02dc05a80950126025c363879f0d6e1364241801f1cea04b42c384530f8a0e426adc04b074e0784192855b0c8625544ab83cb1d1e264c13f90a10cd635d25b8c7f303f62dc45448d9f26f52dde2dd914096e307ec1dd860d1cc61ce46d38a8d152a385405980b1012a024c04b85bb1c521f3c0ad8159137e29d436980d90216103c2618a690b460e6c10e893d19c60d920fdca9103f629f40998b71025e17025b8c1fb14fa18345488b7715121edc4d989591cc61d0c3a287391352328c6ad8b710c8630bc7df843d1a161e947554fbf944a029c43282ff10f624a4953911e96e328940538b709ab71edc4d989591352328c51280a722d62dc60f081db10ca21ec74e911e83f72a445bb8a890f6e26ac66d864723de19b428a8a9116ee2a243db89b5109207ec53283ab03c226ac66d91ef17aa34ec4d98cd71cc61d143a18739144a029c4f38b710c261fec048886108da11a44658ca1064e06546ad4b7195222ddc54487b7136a21240fd8a65075607844d58cdb23de2f5469d89a9185e398c3a28743144a029c4f38b711f7e32825b8cb771512191c54887b71356336c8f7866d03f629941d589b312b2335c73187450e861ce451280a7266e2dc40f08643032e494a99bca910f6e26a4617934ca3df2a445bb8a890f6e07ec53281e1075626d442489a9185e398c39c8a8d0e8a1d0c39b87f3144a02dc05a80a70dfe14643ce88230fbe3a44388897b1f7f4d344304e9185960b4423741fb9cc62ddc54487391522048c7df81fb1d213efe0918a9116ee2a243db89ab19b6398c3a287430c8e029c4f385b714ea29e40848c5d27260b3c83d93369d231edc4d58ce319b6191c05980b1014e025404989e7012e054c0ac8e9101b20edc4df8ec314d2087492d8c1d06ca145c206840f20e52dde5488e630e6e1fcc04a8093012e1edc4d889b5192a21249c58a7d1f7e07ec8f7843b0e820bc4546846d26d607843648a6514d2048c8618e9116ed47be9c58a7d15223efc0fd87b7136a21244d9895919ae26a461789b118e6325451280a726fa4e044008cc90c02184c04888cb20b616bc532810b03c204f453a846d08d2012c8f7907785920c9a7dfd38b14fa2a4473187b7136625644d48c2f1362325451280a7012a024c4f3809714ea41dc53281230b6e29e49c8939308661fdc21c843d0bea29c41a38391072e0e641d983b7048226fc5348a23043a3efc22e8276a727127c3db89a9185e26ac6218cdb144a029c4f393932486160c3d287a9100233245eb8613272b0b3c7e25393893e1edc4d48c2f1356336c51280b30162029c04a809313ce025c06c815107660edc4df8a69043a037c69980350f46192c4008cc91066184c4325391a0ee29945488e630e6e1edc4da8849136232543f9843b0e820bc4546936b0d9229a49bc83a92186119c108821d07f229b41d98372a0ef2a449c58a751cc61cdc3db89b5109226cc4ac8cd7135230bc4d88c73192a1fcc0f083ab23de2a349b586c914d2012c09f813d01764d34888907708762f9a888c6112221)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc6c7c87501d5343e2c48a910f6e26ac642926914e2338c50f87850f16093401780a7012a024c4f380971a1e26fc1cf840f00662d8c3d387d30be617dc2fc835f150220f47bc86f710ea142415c932301d5343e2c48a910f6e26ac642926914e226a46518a1f0f0a343a6b8c2b90ded343e1a081fb153209345328449076620646f783910c021e9408581231a1d287e50f81fb153202dc05a86ff0e9e1e6a50fca910f6e26ac642926926ed16265488d8f152a16246b88a6907521efc1268a650766287c4d58c8524d229c41a089b112ea07ec54c8449071e204c03a82410e6e4e145444d71943e093453283bd067e1edc4d589b1190a25d49348def14e21e8c8a08d709bdf093453287e507f217cc9108a789ae302c405a8297048207ec54c8d7108922a2440987372709162654a8a1f049a299405380950126279c04b89bf073e103c6d68a690f6e26ac4d48cdb190a338c651807316c6084410f87a30f4a1e9c2f985f70bf201a441e866d06be29e44858875092203640758589001602ec2db84a314fa16842618a89076e35c26d6c40f043a48244e38c2700e5363e750802f00da01ac3f68d639cea10a26a9c253071d11c666d8ce323fd09b602680df1e3909362388a95012a024c04b824d1d42103c4df424d849a11c454a8a1f04da2e7c4e4802f0fca2dee3ea934e943f07ec54c87011b5a2a32238cea108e1239e1da87ca88e309341368b9f13621edc548896d0fd21fb447383f911ae02540498097137e287c10e847114d1287e0178cf706b911c612681fb16f62a62126c26d173e26c40fd8a99049a206c719424d84da2e7c4e489b112da235c1268a8903f62a6404a8093012e2a543db8a91103e2a343808ea1137e2d941ce840f0f4e30dc2f9835d06be29a453c821101b2354c2c5426d849a2a2432381fb153200bc04a806d04da2a3450f84711ac6207c54887b71b2226ac4da86ff19c621243a786f70dea363c5368e0303f62a6450f8471049a2a24323826d151a358c40f8a910f6e26ac67189b5109236443a786ff005e1bd46c78e1d14d9363e1d58a95012a024c036806b012e0d44218840f17b60d7495385e514e20ccc40c8a810ba60fc26b1c1fb153236b4337447183f62a641368a1f152a078401780a7012a024c4f380970f660cfc4df821d043e085c1ce840f1bde17dc2fc8857118e371c47a88d11ac611c474285d91b1e180469e8a7d211a29d26f7c0950126025c41a4dc788d211bc177832698c311a4237885705de231c1934a1f84da2a340fd8def153109b61268a890c8e09b454a87010cda124465d82110ede00bc50f88290f6631845348e891aa702d4058931a98c308746e34a1f943e2a441368a9503c20eac53a87b71366256438081fb1532156c6cd920e943f0934544864704da2a54380866d1976084409780950126025c63089bf1bd2087c10b8a69143e09041dc87cd1aa629d453e92e9092a130c34f897119c6358e51280a713ce0e7420791e7263131861268a890c8e09b454a87010cda32ec10881e118c20ed43b7824d0cca1b643e54c6183f62a6432380b501620efc14b87cd0482354c53a8a7d0ab6130c34f897724e225646cd426d83f62a641368a9110361fa475086ff049a2a240fd8a99012a024c04b89bf1bd22f545348b7b84220ee45bd4a1f8cca01ac037926f14ea127c53c858b143e040a5bdc0b501621f2c3e68b7b052d239e017839d1c0109b61d5824d15121edc4da88491366335c4d889750c8e239c6b181e104da4e1434c824118c21bfc3f783f908de11a4192843314d20cfc9544c61849a2a2432392170cd909b6473824d15121edc4da88491366335c4d889750f6a19943b78647016a02c40f091fb17aa19b41088491242e1a7c120858f01b204fc13686d518c1358e3db89b5109202540498097137e358c83a81e123f541d6473824d1512191c83a866ca42f078490b5075892204bc017806b0b1e4d8c0814d6391ce15e41268a890f6e26c44ba89930c8e4e1434c909d1ac637a433687790ef6353c239855b05da128c48288a50495358e1268a890f6e26c44c9909d12ea191c34c9385136a21244d9895919ae26ac6718a25014e279c37f87050fde0fe48f392ad03c24a949558f570a6606ec8f88865243641d46a848e7849a2a243db89b11326239c39b909d12ea191c34c938514f226d442489b312b2029c4f38d630dfe1c143f783f903c24a9495592630bea47c26b1c24d1512191c9978a7891cf29e44738d6314d94956017809500da1fbc37b841f1c0718d415d4d63849a2a243db89b118e61ed4332876f0c8e00bc05a80b1012a01b453a86d518ba2f5c2ad849f0dfe084485086f70fde29a420f90d70531239e53c824d15121edc4d58ce31886191c51280a713ce03944f48a7518ba127c38187051ac5093653a88e7152209347018a8d271207842ad80a713ce0e9c02583251ab609f445a8c950796335c5fa88f7132204fc85084ed13a209cc3bf877d032a127416882fd23e1239e0fd8a99266e380c546855b03c20eac3df89b3136a256442486430c02239c37f875f103210cc92a48e79c062a342ad83ab0f7e26cc4ac81fb1362264c3bc87370efe0c7474f8a69136a2124639802f04b61afc25c925d11cd4cde7018a8d0f6a156c0fd8a99152a1c0441481e107561efc4d889b31326) (ReplayFast.packedGroup 6 0x1a3c249cdc926a109160a0934280d70504542806b15221b4436192f3151229e412288f51322124c2c98a69012e025404989bf1a96156c68f89e70096221464a8c7309da0c943be869704f9124e9798a6902822a1404a8493067e0ed46fc8a95045e0994984838f1b9610cc1ba83f9209d126e39e8fc4848b01ac5488141150a1b44122849394d2164c1d38d1e848b01ac5488141150a1b44361859325e6299474783cb110629e45448a690ab6347c19f83b51bf2012c850849b09262a54108822f04fe09ec9848321048a042c6ab813a952b0cfc6d49329003a4c22532c88314f2164c4f3ca69012e025404989bf1a3e0394797406b993201aa053c0a7152901ae4f386ff02822a140178a650fde1a3c017806d00d61ecc1b38d6294cb156c4aa8a9516e2190c2f981e114f241645324b71805e025404980970c0217949998a8093cf26442ad80a70ef22a540a08a850e6e00bc036806b0e3a1bdc8aa92550852256e1f087b290c71f5493640b3812e0254049839f137d02c63ea840710c5029e70a8141150a029c741858e814f02cc54880a70162050454280b58da214b2058c0a701662a44058806b16e2040a058c141150a1b4405a80b113cd02ce0178b7b0166299404b8095012634e44df8e350dc326ac6428b62848718441e640b398da029c0a08a85016608a44ad80f30dc2090a059cc6d014e02d405880b301e6256c1db8253052d02ce05383b70165090e7028097012a024c69c89bf04862a245b1858f0b161e9424885b714ea1eec53e89b11352130c6398ca309ce18ec61a40b384862a240538141150a02d405980b102b60a7c2db86cf14fa29d43db8a8d098626c42ad8c731ace139a6cfc0ff1b130ef41bb4d3998da34e26aec3b106e534e60178e6e98db0504542802f00d6007c2558c6d0b0e163c2db8d389a6f03fc2e04c6d82822a1412180950126025c26f89e31069090e053824304b6050454286c5005e1d7c35c424395321f440538141150a1b1404a8093012e4d4463689bf26ae29c43568d9f0486271c5488a65199e38d2636c141150a35742558e4e93cf08d469b46ad880e1f92296c5bb082f0f0c3e7424d869e1eca053ca69014e2a44017824d0f6602540498097068e0cfc53889bf074649b2126c141150a1f5453880b7868e32a2053ca6902822a1420b85b514fa029c54480b709721ab42558141150a1b0c01786b70e6e1aec1208a75049a299402585791b12256c05c852d153235fc4ea89d313b6220c1e58c85109207841d38f61027e09ec69d92fa8a5b378454683a70a591ab60a08a8514d2105c0538a890d8600bc05b84b90d6e1cdc2da8a7d14ea279c5468e0f0ebe2a6205bca69082e029c5448141150a02dc3564a25848231b24f3c02f02822a1436186891bc22a6453e824d14ca0254049809713ce1cdc3c18d7f0f96274c1da8c851ec226fa4f3c3a703c200bc0a08a850d861a341088a7500961ae4120827b0b1e22d406c8cd7027d02de5348417014e2a240a08a850d8616d453a824d14ca012c01780970ab613b474789910ef21cdc7f484d9004212ac71b9054814f16d453e8a75049a299402584c3014e2a342ad89191b61029e2da8a7d02822a143668a75049a299405b80b5014e2a6440f8e9a814f0e9c0f084c30096289405389e70c1a3aaa20bc141150a29a420b8fff1512370c5468def8d9a1f3a6e1ca75049a2994025855b1b623a3c85084ed09223a749798a7c9b63156c4c88e9e882f29a41268a6502822a1453a8399082e1b34546852d8ab6012c05389e70a59105e1cc8a7514d20934532804b014e279c20b8a8d0ab614b60f083251d3e26444cb899907963a3c4ac884904fa09fc85084ed0c8611bc236920305f20b3428a91f0882f3a8c54c8dc314ca07841cc8a7514d2012c7b089c7110646bc09f424d82822a142dd824d151a1b348d3424d812e02540498e29137e16ec53a855b081e0e6c74f8991131e23446428b630f4e4d742c5414182824d420fdc4891f1d05060a0824d14ca199405a80b1012a024c036806b012e0eec19f834706920d2c4df8a71085208f420b838b052e29a429688d1138e07ec80587ed1baa29e20fdc14103f62a6440d881f152a2a34608c7d516c9105e0a0824d14ca02cc058806b02b205442dd81068283050454887b71352328c1268a65005e02cc05880950126025c20b81510216048c53e92cd15021ecc6088e7d0b1314242ee44179522025c04a80931d4226fc1cf87b71356338c01780d90f660ccc6d8414983fe08ea0a0ca910f6e26ac671814114e2093453280950126025c1d983b7137e282c534414187322a440fd8a990b12105c3db89a9194626c44ba8c951356338c6218cdb103a2a341268a65144a029c04a809313ce025c1d983b7068e11244df8a69043a0c9413b8241072e042c0a08123029229f42c58a790bae159485b8a0f0b42180430780df10321d7c54486471d5a091490d48e591ca106250fc4c50d31105e2c484170ede20a220bc24d14ca105c0178589152a2a3450f8f790f0a1e2c33290670be629e4687c0ff0b1d105e54a80950126025c4df8a8d1a1e2a441cf840f082e087453a866b0f7e26d442489b118e61c2c386824d014e279c2fc885d10ae232c4278dc7009a437220bca910f7e26ac671870b0e1a093405389e7082e0d741b2883d0672)) (q (ReplayFast.packedGroup 6 0x119c676835ca767108479a53b187721f3a9d7c3b1067e00ba9d6cd751dea49a29d5c32504e54ea61138372a74f1fb43f4872d23654e9635c90230d754e8e2278018a7430ad400c539f8c6620629cec9d5199e346a9cdc1fd072d4e662228018a72f1fbc9c9c4232723108403e538d8fda1fa42118c8c9f3732347cd538b903a4bc29c4c44913ce20641cb83b71ee54e1e1d48abc93cb1ffc66489e4a63b0b4498e529f859a4a7a97ec7510ea6005a017c02f25f94c0e0179302a5e300bc97852ff805e4bfa008c02f002146ce01791b2a19f00bc8674c8d805e3232866c02f21993cde0178f36a15700bc8554ee7805e3b9a518c02f1461403e017900e9f3b00bc7ce4f95805e3e527c9c02f1f253e2e0178f8a9e7300bc79c4019805e006200bc02f002d006e017801a9f5300bc7d4472b805e1caa76dc02f1db53ad60178eb49ce300bc738472f805e1cba5e6c02f17992f460178bd080a700bc0294bc5805e2f1203ec02f00f92e1e0178b8696db00bc5b64b89805e2e225adc56516b54e0610f8bd505a20d729bec02f04de005c00d8019008e1af29bdc7170df13ff619a8ffca6f30b8411e5377876e41329b6c39d23cd4dae32b865913494d9e1718378a21f00bc00d910e9d7700bc314862b1d754d76017935d0c5e18b400b5363905e215c19b8d38a6bb00bc317862d00323ea44d253579026380c1cb53518a4a163a9a7c02f046a482c346852525f94c060179300a69b44fc95a9268a26b00bc409881119fe07442279134a68700bc5b686f6a67f00bc03e84fd0ba94cde017842308420f7c03e85010bb544ce017801b2265385601783930d76385435c4f3d83a23cf299ac4c10aa213b2999c3570b414cbe4028dd32709369e39c8da705554c8e98d8b4f0fa62cc298dc7d10fae2cba98ccb470fa22d22985c7a31b19487e01780170036487a982c6fb0dea0c3415d512d864644b297dc02f0032005c00d8960a54f1bd495386f8a5df21c443c52a9805e1d3c79c86f910264a9e331927186160aea937caef0fb62caa936c02f25de1fa22cbc97513ae25dc49787390c1a165c61a52638a821224285525b82520e5a92ac2291f31489e26c9225803e04b290dc76b10313cbe0e38f2ea42f191c62e52038c262d7a8fdc1d1234d47ae36086b8a3bf127c27351af82e60fd28d3c1c90bb145362f08ad0a283154c3bc513d88a2113c4df511d8aae127427350e181ee035a86ec75b1021435e1209384824f049c04c45398a72449208cc119013141d602a8acca0d3138456d505d83a20e42824c2d3065d3fde0ed8fa49f7739346a492689f4f098c35c4f97a4d235247db4f918a1213627b2caeb043a2ada7b1caef0e022baa797c0d102f93c7657f8e53893e394a756c02f002e433a755c30b0df93a86323866c8ac3271c74784e68a3714e428d85609d3b10b42ea4e9b84ae0e3a744c0e5073a35ea742c1a308613a0e1dc83f7040a099273ec44f1c7939be3168765102138f63b388129c731594261849f0ab60d5c61a4e33805e006400d8017134d38a67d18ab09c2b07345e24e03862209be017826e9c0300bc3178fa90032005c0228043072d33161338cc49bf30e84870408f86a2023a27bc66109ed37861a58f629bab00bc0cd807c9b97099c02a4cb98fb232e25c8c02b17212dce0158b729b9300fc90d4dc38faa4532047c7f3011d36c601e905c89ef13dc9854d638746496a52ac48714a9355e3d88f649a9728448344d438736489a69cc39b20911ca63948e3c9a3f1f547dd4c6d8a963e42356c7d50d592ee63eb91de970b00fc8f54b7b8cbe3e5a54cc66326092a463af90ee951b0d1c5c24a89858a4472542c6571fed29f618490d68cfb15049b646518cfa194253cc20b227929d60ff922494e300bc00c80170036266a012c0d1004929a60178017003600645244493958e096c59f436b81e6035a148c02f177109be00c8fa6848b2c545a78d5f164500be0178a7482832eec65440a799c63aba04ac883079604f47be827a80df183426184e722be2452035c34d0f6500be0a080a7048a01ac017809500de12bc01084850df644f43d94245814e050453c87ef1ba9050603581411d062a12099c1db1a8502ce1ae8365067203aa04bc0db06c1024e8c4936680db012c1d3827e80d701ac0a08a85005e029c344406b82822a14017806b14fa02cc54886cd0da21b0c5468a691512130c12280a70d1e08bc049806d0b36159453c858f06d61eca036c141150a02540368941194625d453881328127025404980970c02180c99a8a80848b02cc5488141150a00bc1228141150a1b4424941338986156c48a84ed131a00bc37b873704de1df2059c06b14fa050454287b501661b14148868316f62a6409985bd0b82343c2494b7b82822a14017809500da1d7c37b89c503fe29c670f82ba85230504542802f048902ce0a08a85005e02cc122c68f014f050454286ff0e3a029a059c2450f6a1b740a08a85046a02cc0358a7d1512091404b80950126050454287b50dba08d44df87b71356338c148828504222dec54c89e71a4a29c24f3c34708920e3a122c24502822a14367802f1d42279a5bdc141150a18343df89b1135225d471c4b718b4629b65f68d0a80d701ac7508a6c94cb0cfc09183b3072501ae0358a8d048a050454286cf06a20504542802f13cf) (ReplayFast.packedGroup 6 0x1cec39e85f7230606c45bf42c3a91a1764a6d815d02fa25840c28077033a49c43f786f7134e0b0c2294ddd8d9a3772161c7d50e6e536c4d08043008a011c01b894f11de1754283843318462a443a789b714e2008c3d984c30666156c2738917122a3a3c46e8bd922be26441ed83d50d42182c307877905e60b0c4308707194153768338679291a13e4a6e81d118da006ca6b54d9a9b21fa2a6ed0670cf213e482394d6a9b73d4c00b54d7a99e535c25754d9901a114a833d4db23f652c4a6c801f002e152c83354d989f247ec84a85dd02fa01e403b8dbb2609419e83394d90961536e18990671f5d528e59b8b4d1696528c59f54d980f64a9aa6bc07b26093ebe1898faf254d53564d18601100234144d254d3802e150c46d54d18cf239d2885d10b15e5533e28e8485095d53365a78b4116962d1c56f8ab1074a30caa65caed0e722bbaa64cead0d6616caa63caf1169a023c56e54c595e22b7419a83d4a217023c56f49eda21627b2a61c6791c6d454e19a9152a983015457a4c01980227e2a5fc8230f3a1b527b2cf65159952f631194bb8036005c77954b98b6a0ee43e65499a9323edaa5bc48309b146564b58b9f17ea26c43de8b031642465459f54b5a9661e743e08822a96714842af54b1a12a1752a57c5dd02f652b67798f7aa957005c01154a9833a3cbaa53c0cd290d52964e49268a94713845a254a19a0a523aa4fcaf315be282c564549d8c02327aa4dc07900f610baa4bc40f15ad08ae11582e689f313e48fd94970031169e2d384d8a93340e489d54978cc65232a4ac2b3041d524e225844d003152467bb87d915e5523e40087ff28de1ce4a38548d86260c2c37b548b91ba303aa44c1d10392176a9d1c4512745521e0cd817c89f345ec27c548580aa2bca27cc0a109f2008400e84b100f205f49174d73964a2d0c6b98b06a9070cd460749e193c21eda083c15702b2067c083548195da2b648c68aaaa8ff2bbc56d8fa3155951f65888565163d51ee573856515c92ede2f98b0c89f30d345db84f8a8f30efc9d45477877e0dcaa3acb4f0c1a2c8aa39c60d163551c63068b1ca8df2d243068b1ea8db2cf42618b00a8d7196473a44f99532008427c84b0a8d318345905467904e1fa2a32c253041d518e32f87b2a8c3108c03e517da2fa1ce432d899aa8bf0d04848545d935e49e496549ff93fe261aa2dc07d0a023ce2a2cc3410dee1c6473891afa60246baa2bc1cd038e0fdaa2ac4c30aca139c5fa8902a8a71b1c61d5451843a0e6c13d544f980a4e12a26c6530b6216bc2a39324a7f300649fc544b8e02364291ec341247951262c7944781b242e2a22c79d0f2e0c0416986cf065d510e0bc85d8a8830e7c702ce0516c950fe367934ea87b0cf447e543b8f620ddaa1cc6530d8a08a45e7543787520c94a16543584620deaa19c5ad0b5e135c0908eaca863077c0f09294a85f213c02648eb91d6110a94dc0ff25353fde7fb846ca85b48346ba542b8ca61b1435c500782be401a827c3a9209d50a60ce8180a7cf18bc9f35409903a4e9a9f3c62d04dd44d608d83c4a19f01a44c087129fbb0d2c1a483e29ea3461c04c4cd395f2156c3df8c251a891a9e5588f83168d061e0c3862f0c5a1a9c40688090d6a38043d88a688d6b18bc31686b504c6334c3d8834928161afa669c263072e50242d58b7a8d6b0d2c00b826324b51a9e0c3862d0c5e1a9c094834b002e113c9ab46a7830e18b4317875f102644d4224844f227a506c1d192fb1ea229a43298fdd130d061e35a86a710221d540c346b5803a4a1435a844f08a24f9a35ad2850696206435a925a8d4f1a9c40c93cd1dd6502c2d946a7889e11444058f5127ce1a9c04e865d28260e3435f46a7a19e1a9a0c3ccff102a506c7de84330892113c228913d25f63d4400b897d0046334c0c348e1880e1ab447083d4a84f0d2404c542582f229c2a11c8cb1b8d50860f0840f16ca371aa0fc257072d507610b882ca837113c228801aa833048c83083b7282f3ea4a0ac257072950461db9410a827006c26893c8a8231144a07c11f07294a663aa9298a81b142437a540b89aa011a9e6c12b2799502685f839724b64f349ea93ff008542fe22890bea80f103c2345405876e3db40a9540389ae3b6c22284470d4d4fee9fb93faa803380c35d4b558ca62d529ffc4d50d7d4ff609493d4a7f707442a5831327f3005c00d89a2a7ef152c0e88313003143ae0ee90eaa7eb03745c853f38ec61d8475653f18eae1d6475653ef8f3e1e5c16f832e913f227c42c53ed8c5e04ac35a85b2a7d7142498253e9867e0ec477653e789aa135c00b80469ea3098432f80190ed23d429f2c01b002e00644db46a7a6fa29a435385b2a7c7098c80785b2a7c30ffc7d253df905220529eeccd327554f6e14e829b05b60cc29ecc76510314f5e19f83b11d354f5632f865d00854f4e29d84d8a7a308bc1bb53cf84c6113c1c753cd8ed21dac75653cb846e00bc34753c99f5216ca9e3c75306561e6a9e2c20704020a629e1c3450686268a9e0c5651b89083637c86f5041a0aea92cc56524b21eda9dfcecf10261d6c75653bd883e22341ba80fb0e5d4eee12d8392a7731e4c3c582e6a76f3b0497981a30a4a01f2945c5d90baa05cc280807ca2b7103c3e888f5138e275494584691ec20b2c971819322b524de36c8936a76b))) (q (q (ReplayFast.packedGroup 6 0x532639b875325fa4bec9fc9133221e39341d48c56a9431aa433c9564a7f7511437b53a1834a01f29aac0fd0b154b1e28392c6a4534e849fd41c5865207121c0d3a1041d0ca660986a90cf21b146e09570838b54fc60986a90d0a19e416184910dba535c6ae84ad070216149aa81c5258a0ca44ea87b3199e0d241a59228a58b141c96243298c0218e4aa285b703ce0ca20e2c0a1013e509c0e281cf03961db406b81a52a294d562ec85d50a0e19f4a9b94a10b820edca64935500ee53eaa64c257072a034402183491f32544aa50d4c9250a55543d953178c1a2b9a1c0c58b01b2546c283867d2aea176430093170b6254141c0951ca62f4c5c5818b3f169a2d14590855b0e7201ba98bc7b7135230bc98b8af31f6e2d3a98bcf77262e550ca508439073e2b32aa1c39f15c14c5e7bb87b71356338c4d49543262e528421c94caa62f2bd498b8ae0aaeb54dca534329aa62174c0d2807d055a0ca41735545a5f63edc9fc4d5d867e3572aa1d54316862c9458384c322bd535ea6784af29ae1bd437d953100f20074aa280a10ed955ce05095370c4e1762ab8c7b317ba55ae1a4834b12c2023c4cf53fb8dee380c9fd876caa7f1aa42158dc108560cfca4d8c130d521a1433c84af0dba5224a8d81a301f2141c21782d72a7e4d4a609c6a918261fbc3f4867916d655ac31588090f66544c37b8a790696026aab7c3d92adb0f4c0d98166aad72dac3548c130fde19e42ec85d5033a147403e95332aca53ea165c77d05961de2ab1caa3208a2aea609c2c3182618acab193deaad33964561513987b244e41ea55678f4632baa92c7d52a495596a1387b2aac718ac16192bcaabf005c0b8953300f939fe2ad84c31cfd304e6098b6b058620a4aaf556197fe27d2aafc075102a204c30086250e6e1d9c00b8ebb00324f9453889a10f6e130c8af89a898271aa433c874f16d6544c36786c105864af478486010f660ccc71b834b182627ac4cf89a712c226dc4a78037134a25f44cd8d1b073e100477189ab135242e42fc8ce3194602ec2fb908d21fd55765878b09186a2bdaaadc07702e2026c15d555981ca2782aabc5f3161155561a4809aaaa7227c1105551832e2782aa7c10b1c0d55365348b7b1491552e3d98e072a93198caa3c0cb008555160be93a10a96176aa5acb0d296a2c52a98c6f5061a1bea354c6a92a621b524ffc01713fd550ea488ce093ff38cc538801913fe4fe2a9fc2ad2a7e026a9aac01926a955066868e2aaa7f09441074e2b802e38aaa9ed513013554ee7eb809a9c5738cc5388019130e38ac0115539844a083aa9bc09f0eda547aa9ac09f0ed954ce3b382ad0ded509e1a59426aa633d3432d9095096252c437a85dd00f21d8c0e594faaa5b54b4789552f9fae01f2a96c65b1e9a01d4315880915221bdc1848a68aa571dac12c86beaa5308c41b954b5962213845874f859052204a354c2c3296a5464a7780790a3a52c42ee951b22e61fbc7c280d11cf61aa476a552793760f4aa92c40707b1548e1cc8394aa4316c40658ef2aa27198c9d086f6a96b544ca8c94ef00f201ec28e84b329621774a8d91731f0a007497e86f90576162c051832b2969547e0b681772a2b545403e5135872e0e3c89a8042aa3b16c43d981290cc6010aa8dc5d52a121772a8cd0950db61d346e7551794fa0e5aa8acfd70131544e161874f212a12c437a86f90bba01e403d87b114fa3cbc1cb5511986a2bb2a87cb23168230d4582550d905a4012a85c391071e010c12e8eacaa13072ca5346a98d521b6c1d89489050a0e52354c7b30d520e5a403cdd3100d541e1318396aa0b188c31385b11bc23ab48388ef2aa0717e480c550188722baaa7fc43915e553f610e8adea9f7005c0be54f98656095c18a54f78d521ecaa7acaf315be463455854f38d9a12c2a78c44b0c52006aa77c6cf096153b63d9834f069a3bcaa5ec01929793d2e31487651e9553ae3a786f6a9d318942d650678682419aa73d48d05621bdc37d85070ed953961f585dea9c7073475654df8f6618d41a28098a9bb2c542b28b22a9130ec462653fb841e026a9eec3ab27b937761d98c4c99e707340e480990696035a5ccc25b0d7d13e61a4834b01390fa60518452858710cc27c82c319e619e4a4693fb1bba12ac8fd8b9907d2534c04e89a713461f44a7086cd0d861db437b83e719512e661f4880f17321bda1f4c5d907d232a29fdd1550842108c1ee807d0a3a1bea6eed4dd03a20b0c6798679291a522427c8433299e53642a593fb003638cc3e88ddd29c15376a6785d4a0cf4c041bc4cf38586419c3f7842108460f7c679807ca0cf522483382c32962537427c91fb29a61804219909529b2177439b854b27f60fac00d8e330fa21bec4d094e10c8a196c538880713aa25cc657880327c9537622282c2a91311241615067858613e4216948911b6175483394d90a96006c25954d98df20fac2ee506786262d6404d42c389f212448338679291a537425591fb0586536483394dd095613e48fd8679291a12441618c6d002e269ca6f8452a9c3005ca6a54dfa9ba47ec8338679291a13e424884ab058631b497d87d5002e26840238037129e23bc148860108662034407862515221bdc4db87b3296629c415082bb09860ccc15e82d30f3a008c2ad84e7122e245463988dd1946457c4ab83db0b46) (ReplayFast.packedGroup 6 0x1fbc3f8928b05622e0aa7ec5f3135d53be3b686c321291fc616181c51e221fc4ad58045008656c42ee95b307d93dee651952c8fe31fc416181c51e223dec84a88db0bba565c32d83ed87da1bea3f8c2c3038a3c443f7828982821b340e2909511b6261c369897d0d8e266c2488289133e087460e8963185e269c04e809b00860114a58860122e653cc03d8079058656d20a0d4fd038a0b0c24881411ef656e4a7787f12a823a2c46d85dd22e6269404d809d07ca548c3dc86f913561db466d88090fd238aaaa0c4912b5e14749c995b92b4256acaa047f1a9fa3deca7782c3038a0504adc84910fe23a2c3f788db2a811fc6a7e8f7b29de0b0c0e281412b72124496395ad11b61a5437a88090fe25502ad6d4fd1ef653bc16181c5028256e424885d30fde0fc41a79540a9df0b0c0e281412b721804adb95ad29de147446d85dd134a0f94a9186f90e6e1d3c3c289a30fd233843e889a6ab732a642e982949d171ec42e98e8aab6f050430081c505863c44ad694ef00f201ec28e88db22e61fbc4d280450086026c4d3809d2a461ee44d48c2f2b6b4cc4ad9c7b1072d4cc6acf945b27f21cdc9984f11869a3c42ad6d4fd1ef61b6aad0d5af0ba60a54963860126a60fdc15882b700fa068cad095ad29a556864d2899b0046268c4d395230e7256829a9c34f07c2026c9a953898c021a542e983f1069e269401189a3134e548c9c455b18ba62e92ad7c5dd07ca1bea14ac34d052956b60e780d6ab5718ac1a7817b251a534a0a0d4b1038a4a2c15882c3170605040e255a7949e0e7c21e88611a9623140ef8dc684a3094418a55a584a654e2a96cc350f521a7aa91c043008a548aa8cc1c52516542e21087ee9e9b3d34161952d0ebe3c2426c54fd838a52b632d8e74a71345f4ad051db96be15c48ed50678a8e362e32f8d8a9f2b197ca4a825f00313deea6881c49e6b0a1418a4d35a9fa2b22159d58516210a5615c83f68513569c0e283410586124444682892b4a0a542c285b50f821f1c84a84b129620ddc3d988db22e601ec101823b1342026c4c389a7013a26dc7bd86cb0da629c4409802309861cdc3808d34852b569c2c580f9038a0a24ad2834105864254a5882951e6a0acc7bd4f358c46542a159c1c52b4a425454c42958b1603e41a086292a150a260e2888d2b4e0d0424882890b0a0a5484a94b10bba236c5cb82b296d3089c6c442b38c021b6c1a08a99134a011c0218987134e266c32387b71a6626ac1088cdb06f20ddc6c48ea107ca0e642e086f918461cdc3f08ce113450a5634284ad20cd0a261448dc1052a1b24a8c429585860a246e093e90dbd0a26ad3858b01f204040e28341058656b479a8f950a3a175436d8289295a0114a93874f27110a260e295a705862234697858b020203e479a8f950a3a175402986db22e61484ad68341044e0acc5b486230a9656741448373052a52fa144c6db06de52fc14483949f2b0d04ad54f35ab5a0d0433c8685095a3e549808f34ab5b56b436a42b38682089c00c82b304a20cac1f7836f052d56b61a084ad2b574c0479a807cab4f569c2595541934a026c04e80992a8156a68f78b7eab4f0714ad2c6791c39568e2ad84c32665542e64b83b52942542aa4ad495003156863e88ce0ab3f1d3ca2d46a59532027434ac6f52a621db20e2c6a5038a1a5484a84b12b321f1c84a80791cf60b0c1c88f2f0bb95676a50812c9eff028c7bf559b85761be2accd51b0b15565e04d809d013227faac9c4e115d555c6aa39308a9f718d44d154c3a8da2c7a894c7390d411a960e286a50cf21b44a6195709c1754c49638e0a8d4b071416194fb22521b0c84a84b1096601e473d951b0f66162c3529592a9f735540e251298586071434a912929f5565637687b2a9f7425425894b100f2177431586292a3653ec2c587672b271f04409559196662b0c5058ad8ab1f0cfc1da8c4d2b1b1ecc8d0c203145144a60e286950cf21b3436887b3058638dc248958f0666549c2c580d923422b8c55b8af315da2bbc5668ae70986156c2079128a343033c8d080cf2b1a0d24011558d819e56341a4899aab1f1f043e38815102618ac31487672af5563620080cf01b20ccc1a489eb12fa267c4db84c30ab644a61cd912906bd1a5634a84b2ab172aec56887011a8530e6323821d1872282a34ac679299e1a1434a80791cf61ecaac4d583161d561eaab8b22ab0b17cc5a355838be62d02ac0c37906e60f040824e7b8bba45cc73d493f96062d3459094b3127e342aabfc7391c99549ea748f090a92136a7eecb4116462d1c72a8b04982710042078acc865340e472641c586520712354cfdd0f6507163548c13038a1fa4a9386cf104d549e3f487ef07f21a1433c82c309221b743c28f790dee147428394cf05420b5c8d98f9514fa06740d185d90b161804abf8af1169a2b743ec8439066a549c7db557fa0de26c44d48c7312ea328c880805515c62adc576957f0b6e16a41e28394aaff2bd44fc86010c722b9c0d38c3522ce423426187a90ae21d0c6d8869eaafb10e4571557b84de3ab41ca55798b5e55de2a384daaaeb2bbc0478adaaaab0344021553f97ea265aa9bcaf32a2b17cc57254d788722bb2a50c1cf2941532663990a0a96751a45a654a1838e176a7e3cfc7162d07163548679258e304c0e286cf294252cca64882327f5)) (q (ReplayFast.packedGroup 6 0x8bc8d9850126093b767268ae48d073934566426b84265714393826b0d0619543478237045e4c148aa85012365290633e85d48d07084cae287270caa1a3c96287e884275714ab98edd2b6229043418b4d15c22d3c71f865515ea571435686ff2662084aab9c6832b62573ca604c6b8bfa17ec6504683ab8a1a0c6358edd867e0ec48554c6b98d62c0c32a8b3f14822d1439c95b115e22d2ca4895c515ba55cc76e8b210986575c4ea89d31a7a25cc64288dd195e1a8432782412ba610cc1ca810b135955ce1cc8e4d211e274a76ecc6b15ba1954ad88af116962904ae295d713a6321435686ff2662382c96385012ae6443ca4690711bc22932341d5b118d62bc45a58a41168a2b1caeb89db10921a0c1cc84011db91a0eaeb89db109231ac52095b115e2023c56e833f158e19545a295c50d064cc49af8237045e4c144d2850100fa03d40b8837501ae0fe408d8aaf064a10e41d38466abaf31ac52095b115e22cfcabf8b44abab04346e455d395e22d2c5a28a8f14322b7468f86550d5a520cae685190dfe063415086f70df6217428388c10eda0ba415350ab846a1954855868e98d7573c63555d18236010a9afc33f0d1e0ddc32b86592ae11a0e341871f005d39ce32686989127003c4494c6b8f6e56c45208e730caa524421c89a9185e1ffc635833521d9423e6718c850d5a4d7c5ed4e738caa52443db8aef15da1ce44d48c2f0ffa18043d983490696411c4b04a6190a22982635c9a9185e1ffc876908f1356321466784070d5a1bfc7394a41ab6219545208e37169e2bd436787150caa57145708335080e1a3c5a68acb15c20e8c1088c6a94832904ae7c6551c6d4726080858e948356c43678a41298d452e0cb91c89ce7237c4ea83d30ffe0a847394a41ab621c5436795c5148106be0dc81ae948352448a5805514815736203833507a5290632a89f914de2bcc5718aed156e2b345738a4107461ee44d48c2f188a328c4d88975098632bc4d68ce10d421eac32681b91b6202ecae5c40f2171452ea42914b2b930154576514b80aa19543328a41159a2adc1d187b9135230bc5718a6f146e27e4a488ce10ffe18048a58a9f20c254da8a5c61103760e8c3dc89b118e632544d58c850096452c5af89071ec217cc28c863b0949452e123914a94831cdc52041af835e04f2ae3c33f1c6e195c32c867b2ae250eaae2c6810281570e0ae94c4ab830e8409d55bf9e8a0fd2ad8c26b0cee39d2ad0cb050be62bdaa91d4d3174d535622483f6a73318a486e46a5960a130c591426b828209ac32a868f111a1fa4962933127124554211807d0a02236c352538985c24552962c6550d9e1e144e286f6a22b111c9cc470f869e1c3a696c34707e909ae0a0826b0caa34b488a933113462e9c9629389291a07449fc4d2d8caa0d3454c82b91a5a140428386f7045a01f43b68173291a0a5288ac65504d6445496286950a124e24219948d03a2006471987d129c14e2696286950a12174c28082952b424e2288ac14104d6445432a8ba729aa08b494554d582824cc404e809b0eda1bdc158928aa663142424786f50a921a52696ca990572083c28386f706221db21b6c1410d1d09ae0a086cf04d6387c32a95b724c24fe40bc8447052a4cc2135c65524c256dc36781411a5a09ac887817903a2073c14a826529aa33041b6868ea9ab0744998c68f138a56c411c426b9a5a195493086cf028209ac1a0868f046e08bc132933103a2073c79e836d86da0e52998c6010caa4984adb8e330036005c3e894d508661edc4d48c2f266205cc20e8cc084d7195493095b7147a2de437b86fb0e6e174c13581d1068e0fda135c601003238cc00b89bf0fa209ac4be4d2d8d9e05046968e1f0caa56dc930910f0d1e05e44e28b792a4608e42238294aa470b8411683f5069e2692887c017221d34b670f865524c256dc36781411a5a19543db868f138a1bdc39b9523086656faa91c9a9185e26c44ba87ff1ebe1e8ca9155bfa886271400c823905c22e0a930c75324c156f62d981210b8556ee33e85b2a47f006c756923eab6f141c3a886f49a6f161c69b858eab6b1d144304d2d9cea195c32c8d2d250a56b42d955b3996a352a696c67d1a5a011aad8c2e107e556b632b86590085550600d81790bbd36de59f8ac7166e36dc56e552d881e2b72a95c55b15ed548e5918b05195e2d02a8cc74f16b153ce36184b6a9df356c55854d1a412271a9c8d39115bd34be2dd8d2ea95f188c313801aa7232c1458a8ac9167237e455853538c52071400d41418282121c24282c2a4532b4410e8aba9f2b1fbc25393909e9b54ac36f4bbb8aca30d23f8c53d0a961e72161d173258e54c400d42898b2e32ba0e2c81f1d9d05060a081c505861fc41448ba70baa17649459519177605e41f282e11e9a565440c4f4d8a3a53cc28381c51e9a198c7ca92289e9b1474a798507013653bc37b86792a590a263f88141038a0b0cadc8289084610843f4807d10361f0428e94ae85130b0c0e295b9051218043f883f909224d4c7a686252b56266c4db8023134e53444c386470e0219b44b18b9f194627243f28a1b8f4a286a9a9c2c3038a56e49a9952311b656bca96c65b2b2d548e84a935385860714adc81410cf21b0c963935319510a263f88141038a1b3484a84b30bba0f9437c878500220a223f8c1c50586) (q (ReplayFast.packedGroup 6 0xbf43238be52bc60f34b25964f932a5936802843d10c1592e4cf963f8a1248546d0561b84a2583410983412c7e56fc38c85012bb234dc54c88db0b0e3dd42d4961aac9302bc0548a7b098613b2aecc141212a485473855bfab6a56faa81c18b160a576457187d115fe29cc51d89fd1932271c4ea8409079a20042fb9502abb3583458287d115fe09440c5876f2c922b3c3db89ab13523214af28c2f132a17e44fe8a73160a1f4451d83cd0ffa1d143db8cf52bb159261a095b52b7e1c642808a9911b63dd44d055bfabf246bc03e83eb239256fc0a0425184a25862b23c25704dd59162f98b12a0330cd420389ab1352321467188dd2bca30bc204880122ae406445d8197031a0d8c10b9138ac87585c4c396418cc2142416c86fd056e52bc94554238326508ab10c3550b055396575948b8f6e26a46178fb69f3f1024a8142e78a3241ca128c21304a22c1458a8b3905ce2d043238109059e2a4c50e876f0be20ad6388897f0bea2172128c213176e56243e8818b0c8e568474687b7135626c44d489b319b63214af28c2f12b220044ba87fd05fa3f0c5f295e30bf257cc96e418b83162d2c3e886012c1a3e7c56e94e515e20cd4a4585d9208e17540ae85010a0e01f40b68171221e26943a9832b056a0944b1584330dfe2382a45cb3f057a184456e8af1066a1f445478a57143218042fb85d92a06485c0ae948b13a55396300928b0e3653927cfd6210c02084c7cf85d529621404b054f9f8316583430096212c7e2bc45a58213166e2cfc15e871b065a08c40a094b32536014c2fb85f90c2618445478a571432485c65089d510c225cc3a28f9f270958feada928aac734e1417c87feac43062cb0ccb130be62d2aadac71b2c31485e3e886110c2617e4a818ca12b6a1ffa8a7d14f0bbd47be20d823106820dca204c70d08123c827cfc2411f3d34361188d5c85cf343490b418b8c02084c1738e71031647bcb17418b85ce39c437f962129221804109960d04ce062c8f7c5d90baa066c87ad0950b1d062e0c287b71356336c642818b242e34a6356953683171edc4d58cdb25b626a461789b112ea32140c596391e42102430886130be617dc5878a3f14ee56a2173d6210c02084c17393eb1a5217642ea850100fa05b40b8962b130d34a617381412c425244300960d04ce1dbcb1e91ef143a296c5a08b05162a2bcc32381090f6e26ac4d48cdb242e0b3c0c58335042e23f44bdd07d0a3225ec388418b962a2c145a0864702121edc4d58cdb242e0b3c4d8897511ba127c5798a9314b628743b785c50c22184c0c585f12aa241ca0c5c7ad0ad634a40f681ef270a1fec3a283db07a6216c0c590f4ac7b17642ea85011baa163a8f7d1ef0f6d58ee4ca8ca0a3df17cc5878a3f14ee28048f7562b8cc656dcb158018a7d7008433093eaac7327e451b8a6f23de2bb2b15c7532a2556961fc8d809b431984284848f1b423ce2a9cc9f9146e29bcb158aec85cf588430082132c1a411c196807700f65694a9c82e6ab4b198c1578fd72b6e1d4c00c94272b4954e62ec85d502ee141c97e953885cf02640be85d8844b089415782e6ac6f013427756358ea60062b19c6610a120b62afdc3452bf5588630096210e364a2ab16cb39242f2d0458292171629588630082132c4a58845d385d90baa58b44c356318a022a62b17cbb71671588630096252c1a58845d385d90baa266cb16c1790a0e587ab10c60125160ac4b10860125160af4b128ba7006e23bc4a789a70c22184c3db89ab136226a4af28975185e58ae2fc95a8ac5346bcb13c5010df5589633085092b6e4984aa055398abe52fa8d7c341235e01f286bcfd72a721cdc86b5623a9fa269ab10c663044a51961a69464ac3f198c9308018ac3b0b9c3878211044a04244d0561988360cb4b0c561b808a3142b0cc2b104620b9aadfc341260256faa72d4e5174e50343a887532886443aa06cf8b134a1984a0654e5888e111488785070ea2539437c561782f60d3c5d38c9307ee585631382b7002d3e2e331834d1f15364e03488571252364ab09c74309921a626c9cb5f0aba364ab08d0391f6d583e2238445221d453e54c817b13492d768a78b5d2be5583610986da8dc31b843dc4dad874636b2b05d1c900f958264e880eaa3df26ac4d889a9190a57944ba8c2f2be647bcaf75607815602b423654878bb2411c962858f2a3e521ab02d39326e1580e02a8aeaa267005c899452b8a561a62a30d5e927665182b00d1b30fdd57fe6ec8fc2abfb24942ae55fb819a0de2afcd301068257a61f883ef02e657a2a12c71725160ac42108b790e1e266c331834d2b6e4be4a1283f4abef10cc21c8ae5068e4ecc94551e1815a4782afad0c31ebe0bbc17c8276abe71c342088f20abe3042c09c49df8cc2277aaf7c6110c262d7c2fc8856abdb091c3a29384abd7146433655e9856201f2af3c9b51092104c93a55e599b61c2c28a8ea0abc700fc01e869eabc31c5c94582b108422de438789870cc60d3478895b724c20fd40e48018abbf1d14aeec43b0ffd576e2808526abb301a442b892916be15749608642abaf12446ed814082930b540a455d389421c2c33645958a66165423e84caa0f31d0c83c53cb80f64f2aad8d3af29363572ab9c3a907562a6a962c0f90b1d09ae96291548427084c135871d28cd4b16170871d0caa) (ReplayFast.packedGroup 6 0x189cb15915707c21d4c97e94af135d455e03c85011b42236c4d743e187c25184a6c8509135e534c15b93930e1d3e7e5f286470e2e1f7c3b785f121c23e7c40284332b72455c3c28478a2af1c5c1f09461276601e4280915728b53e7e39b8f9f00f201ec280945b1796455e46d866113413e7e38b83e128c253640e885092c563e7a870cc5d17ae17d49954f9f83a2569c4d045778e2e05043fe88010e6e10cc1f094610a67140429387910fd10f863d886f707c21fba112c2510316583410982250f6e26a461795e11f6e2baa112c2250f6e26a461794251f6e2bb2112c5330fbe1dbc32387b7135626cc66d895917ca3f0c7cf87a50fb20894571857715c908962998224a1af0d544f04f9f8f6e26a46178801044a57dc799c7b7135230bc40087fd0e8a0f344d989590c8e26c44ba95e31356336c5f28fb715c6317408482cf1e65089632382249e673f0c57285f10bea4b72128c25128d209440c586010e2e411c2ec85d50a0219f423c87852a3e58ac4d280d10b650946109818b2c1a09443db89ab11ba1804af08aeb0fb21c5c2ea85012c022b5ca8091648f030fec1cf846684a3180412885338e2e05042ec85d50fde411c3f4858f0a021e146ea951f0842529a128c717028214cca3887b7136225d463989ab19b61f7c3b7864717ca0abcb2482510f4a1fd4725857716111656573833515a50abe3068af884a31edc4d58cdb17ca191c4d48c2f136225d463986010e2e175415782510a021ffc34c93852c92392cb0095f705f22b4c0848b85043e41ea299c6010e2e14cc2ec85d50b0e163c28085b72c024242299c6010f6e26c463985930e2e14cc5278a1115fe2c3c24f86110b2a1ea432489e10c7617548ef8501099e580448791b715b1165630986110c02509457687d91422293c54387b7135230bc4d58cdb0e2e1dbc0848c5d059e16543ff907b22ad16563ec8a4f150e180439b87fb13ca0ba482385d90baa1404283951f14e114ce30087b71356336c3ef876f0c8e2f9411285330f4a1f645718ae514de15de24f810918ba554428c932a8a67180432387b7136225d4af189ab19b62f944d48c2f18e6094415787ff0d324e140dd82f92bee14cc2bb42af8c02175428087172c021edc1288647044a26c44ba95e31356336c5f28c7311ba1fec29b87450c260abc2bbc49f021231748809394855f17640ae8ae522a62b42128c6010c8e08944d889752bc626ac46e89a90e2e29cc57186110c2617542809601159e0cd447e91650ff610fc34c82ff12261652112c7172c4a4a2c210832d05620894b0e870f135d062e0c5821304a23ccc50c8a57151e2cfc59b8b031696191c3e88e8d0f022bc41578b2109863edc4ea89d31d2e34f44b98c8511ba3e7caeb92e922ce168c20485f91a6e1d1442b8add16be06c4a4142af9e661e04578960d1606062c5a587d1167e084c59b86471d1a2a3c52b8a1904a215e42e285931f6e27544e98e9712e6321446e8f9f2bae4ba420485f910ba20f4460857715ba163c96281012a363684280807d1ce2269415786630686435a2bbc891066a520cae68901018e059c2bb808b001a0a9a6a9c3491aa53e7e66d8c8525d23e7a3c0cf331606062c5a587d1167e084c59b86471d1a2a3c52b8a1904a243844ea89d31d2e34f44b98c852bae4ba4b1f8781164234dc8b38c35211a2b743a285710bf2265442c8ca1106621840f581a7134a548c7bf8ba68f033ccc59f8213166e191c87089d512e63a5caeb963f242a585c4d287812031485679992150ea21d4c88781d128854856219960d042609447998b4b0fa243844e98c85167e2cdc32389d512e63a5caeb963f292a26940bd8ba725ee236c64994e10a02157c19595bf297e2b7437f8f60a1c33ccc5a587d104a2062c10987fd10021cdc219901902f60d3c5d396171efe548caec81cf06d6486280ccf8b281a2694738850924293cce0c5821320322ce43e887b7135230bc40095010426406459c87d103162bf43db89a9185e20042198b330ffa1d1439b89ab190a292c5418a0d079a328c671961b15ae438458d8c352c9a1eb4207839f1e663d82870cf8b2c85406668290e12922062c128960d0f6e26cc4ac8fc3136225d44d58c8519b6200421994d729fe191c5f295e3079a5794aeb96412a0640644ca843d2a71590619f858f1eea552aa81cfb715994386682961b04a2062ca818b410c8e1edc4d589b11352336c4ba8ca32bae58fc87087a52a1e5904b0b89a71f161e0614a87812c9705e4b155641aa06062c3db89a919460944b0d8b410c8e26ac66d95d7136225d4b1f90e10f4a543c21988050e6e52544d38ba725ee569e22294d2a92b198c15c8bcb069a3e4c37b850700ee1bfc9458bd50c4e08441489494a1c31ff4400873708663e2c4d3817b069e2e9cb0b921107e23dfca9181cf21c210c2a81d61b2a0609440c582132c1a099c3b787d10ffa200417e87b7135626c44d489b3136a32144ba8ca312b221247e195d92c82592c5088ad9163a26542fb85f9200a103c1cf843d10ae21dcad388c70a6a508488f564b8fa21ff439b8801086632147e18cdb1f160bf43238be52bc60f34b2784332c962b4c0bd834f11b63b8c90885010216438403e56418fa21ff439b880108663e2cb0b96512c82266ab28c7d1100210ccb0b87fd0e6e32147e18cdb1f16))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c95e438183161d3c1c0878d0f1639c438d871923923684328909509621bf4010945a8f1b0e040a086db239205040c5878d00f61404a4a940c8f1b1d3c03e95b51a6e1894a4346f3802e006ca724381831650243a786f30f164aa43db89a9194626ac6428cdb0e321c6c738878d0dfe1b6c2de91af2b4258b4a5f83f929f600841a182270cc613747a58813102218ac1488380a9f754e495495871026204493886010c56552c08594fb03ce06942e981710dfa1984b1154fb877a53ec0ab554b9dc642dc587553981ea546c2849622a9f70a4c1bd51af8e9e0d040b995f9235e4a3415c94f1889a4aa440893990c0253c400b94e5a7ca29c44d78bbb134153864099399274552fe3f287d52a6d516e9388812a55318944084b69a8b601f2379c18b28121d3ca5f92a900ee4fac37986f70db61edc4d48ca316d2534c00e8343044e0ec46d454d3ac4603d4a694b6980ee4faca0480fb29a60d0c5b454d3aab6588c1a285d901ae1804312810b2b0e42dc2d191b9161d1bcea5f92a900ee4fac0c594090e9e198c5b586db2c4605c42ec85dd0c561bcc00b832b224a20349eb52a9a97e05040c594d300fa1404aed87912551534e0c594090e9e3f5ca6986610db62dacb1194e1257a18ac9eb8016a9a71d3c7eb940929a55386a709623089e005aa70c62b234d534eadb86f70dea54cc16b82d50a12588cafd80170c561762a5fc18b297e10740b98ba4a97f062ca4a82b108362a32a4ac1410e9e01f428095db29b21e444095469889a524c00d9465802e26ba08ec11d0085516e28092a885db25d44c9873d270a0bb43bd54478e0632844f4836120fa19ac2c1543d81be2dcaa12c7ed0fd2107c8d985250a3e5036a8d858ea767191c9d953c397121fb29d9cbd516e619b29cac56520494cfe56683a5153d4cb6158870ea04b1f647fd9024a65705ec04e4ffb8fb23fea97ec2e105ba0a5a96ec6471b2148565b687ee9e8b0e7c56c4da182e63d148d749a385b24a2a109c66305725192107c2b9041d062e0c582130da925ee5a3957f15e51e1e0cf81a106e90ad658884e1162908ae58f84e11645062e0c5822b169a0ad44bd83f908f21e2c3c881410f0e2b84aa19449066a2bd4aed93928f0f1e1c11542b58426062c59d8b430c8e2c1c5a68b1704561edc4d58cdb18ba1dbc3ef85f102120b3c5108a97056908ae0c5960d160e084c59d8b4f1686191c5a687b71356336c97495d7136a21244d88975190a099c1158a21152e43842bc8da11eee2bd42fc840124d21bfc386885910ae21cc46389a315c2550c19a9421128642e48dbc0bf01d5268e69b858f258a189c08089a29b43062c1098b3b04561804b068b07169a1edc4d58b4f1686191c66d90e11046575c4d48ca3136225d46718c8514be288454b8da115c2550c2078033236e2c946b98c35211a4ab42b8950ca36f103c311862727f20cac3a982b7224a1bfc5b187a7289144963ce91250df1368659d8b4d0f6e191c87089b112ea4b14b1f94fa93473684b1589a2a2cb14bc2955157a0fa50f44164f33897222fa64cc7192c6107fe11d820303fe58a2115c18b04262cec5a18647045632648ab8af507f22d348b28ae12a860cd43dc90b91356036466d95d70b1e550c3dc89ab160e336c3ef8a21152e1dbc7998b16a2cb1e1c1155157993208ac0c593930e5a108c210933f174e58c44d14c99845625ee3f6878b0fdd08ae0c5821316762d345a18b4f12f6271c11583f919323ddca4d915708561f9437f90470baa05049e194870b1e4b1439b86f10dda03fc1b889a31566083c1d591138482513a64cd28b0e3658945d385d92c96268a3c4c179088e0fda115c97b138e23d446f818b169e084c59d8b4d14422a5c64c8f7715ea100493486ff0e161c348ab85790bb205742fc8ca110b2215c45c8873118e08ac570954321360cd485c9421222644e2115c5d50a0217648238141290e1e24378858f258a375411589a2a2af062c870ccd1169d3e7e004833b03de55ba6b0c3d9086e059a64cc18b174e411c4d182b9069a3c441fa81c902e639c4b15497b831615fe64c8b4c8aef0d341fa4533844a19c21f0c3010f390dae18583f084a3336c671857f1285089619a82171ac2250a0c5c18b0fbe1dbc1098717028209441128b3f166e2c0c323853315e21f641f089d513a6276c4b988dd10921e1c56e857716261fbc76a87e90b1e10e48a987850346057403e8da1231e3f5c4d28aaf2a8e0d2c1b545779d2e127c5eb85770cd91e1e38b81412c0249b43c895da8aef0b3c52b8a19066a085c4bd890087c30f84299c717028214ccb0243e19f6e2bc2112c25103165834109822507c2539438b81412c0a01e403d85012bb6236c54c8787130e1984a2d43e187c22bfc2bb948b15d915de5088a870e2e05043ef876f111a2b643db89ab1352336c61785770f4e3e7c58787ef0b1e0fe41cf94469f3f1e8c799c5f121c10f8638b81410c8e0f843f787e90b1e0fe43c8878503461edc4d889a912ea30bc6d095db2c0201f421082d72a061bdc3d88f330f4e0e7ca244f33900210ccaa543e18c8e1f7c3b783e11e661e943ec89f914de2b8c57287b7093e04244d5955119b64cb2799c3e10f6e26a46178f331f6e2b921f0c6470e2e05043db89ab136226a44d98cdb12ea30bc65189591f8615dc3d28f9f2aba) (ReplayFast.packedGroup 6 0x2b62adbc0010da9553e1fd8ada9e9f1d947a753df88a24f7aa93c6550f6626b6823942685ab0b545bc42ad83160ab4ae280010dba56dc3db89a9194626c44ba959f0ece1d9439b952709be277cade8b23168238cc58289ad08a2509caa755bdab8a062c3b2876700021b74adb952709be277c32a83812b7a1a3c11492f5a5ea0262aded0cd0dc605b42ed5527831648fcaa5904709b656f4a9355b7ac7a429611990a4aabf195421554e5aa26557c04d42d98caa028c28382d90dfa539415d42d98a0e0b6295ed0cd1e950ab695e82ad0316567caadc765102a0c4caad559f8002260c0c552bd855a062c40a881106264af4a69c76528b7506c2288380a57b062c156881508a226da91acb8705ae10ba8d7c1c3039a0562767d2fb0f1a49a21c0c01707011e3600b8019246a261a379c9b11a350ab6414800183160ab40008ecf031646bc000c0010316543400082ad03164af4ae28b4b2c8a1b3ca6942ad8002062c156945b0c0218a431586252b3e1edc4d48ca30e2a1e34b0f86f2ab3f062c36795c529a5516ea2d82aca83b2e9c04c53fb8caa56da156c001031654340c58001055a2da632a874f0e2a2da4a0e93faa9a7189432a874f0e2a583437b42ad83164af400086cf2b8a1e2c3c286250c5618a432a86f70dea544c284960d0f6e588c4d4801719460ab4acf94d31479583669b8a3caa1b1c9c47d52bd8316543495e56058be62c3aa86c18b2a1a0002ae6c19d085d5436ae2950cab8726fc20392faaa1b1d3c38a8f4aa9f70ea482584031f89521e3ea95cca29f17642c781c9294d3d2e32a948d08571bdc53a868e800310ac000818b1e963b3e75d878d8f1a1e2c767478d856e1d7422592610f1a1be280ccebb0eba112cad590189e97062c95e8001031610ac225844d221e3d2c9cc49a38a0e268a7a5c18b000210ac225844d221e1e2c2839625229d10ae0c5842b1e6b207423c4793903a3d2a215c001169659140c5874f08563d2c3c988128aab10043ea8c8511ba49a41e986ff0aa91e4e000818b089e3aea215c18b00021d3c59f8b370f163cd44b894870c5618944068ebb2c561b6c59087930f162c0c26188bf04820c5415693eb0855521e3c5818b02821e44a7d4f358f1605043c8874f15e22d2c20087d519c6237416195db290e5434315880d1d7658ac4d2842b158e282c9628adc88571e443c581412bb634dc2158f34aa1b0b0c0a0874f2a19521e3128f090bb2521c21995c2a6af0d1c9ab55fb874628d2afbca87277f5924539535788924efc9ab55e18032006c4c355d98e6e2e72adfcafd16662c345dd8b1aab732bb45738ae328f630d2ad3cb0f1612392c57b555b88a238ca8edcce3066a0e7c1fd840312864ab48ed554b8c4a53c60e681c92b76177aa6dcaf315be2dd61fd839f066a512250dce3f0d590e0600c94fc800300047388b7502e6062c3a7878b25521c6c38b86ff07024a2c5b585dd0c0218acad58509292a38cc3db89ab135232146518a1aa92b112c7c5809a943726fc53893e50032286c5b14b75800239c40c2818b0e9e1e2c95487170dfe0e0440886010f6e26ac4d489b319b6338c65189591f864ee450e8a5b16822ce45798b0515be543c59186471b223a841cf8335270215bc2b88217093a2dd29dcc9ab190a49a457189a9194626ac6428aed159a2b9ca6d8b62936f52c44cdd4f10bb100061c0818b0e9e0004954847927720b0c40886010c5656acb1587b71342253c4cf899b006e261c47789b7134e26ac4d4839f081e280c3238cdb19c6328c1ae90b927024ba48468217032e445c5ba53b983160e0400093b9058618acb1586290c022da43a792a90db6157c3db879d135626a44d9832b190a338c65189591c663f0caad53b983163d2c000c00102820e040c5874f103a1e44a4a842b0db6552c30086290c561894406962b0f6e26ac4d489b3190a338c65189591f860b0caed8f352ab638ca79ac09b1e6a01f407b858e9e6b1e4c9dc82ad1e69556e00b92fb137e29c49f289a1006e261c477839f17b6423461a8033200a085c2b8882caa9752543c880010282062ca7dc74f208e1764aed94faa7730ab49dc550d8bb253eea8f94f1a94e163aa4ac18b103a0e0471886010c561894b1587b7135626c44d489b3190a338c4ba8ca312b23f0cad582c31342267c4cd8037130e23bc4db89a7098630d41cf840f140600cc323908d0d3e15c41ae81ed2a1938c62248e30a83b3d2c314855e96d301e403d8b688003062c47d818b0e9e0004a4a86db1e9618a4315962b0586588c00b832b0f3a44942af82ad00f22da27a5c74f10210006a4a8381031620743db89ab135226cc6428ce319462564ad08f4b257a180431586251f8658acac3908d2a9600ec00082c32c4602e4a789537176e1004a5f870d0be62b441cf8bdb283a4012a78cb4117762c52a6dc7a518690b0e330850905853d2e0c58f4b08a258aa7a5c18b101a20742278f4aa92b062c47d818b0e9e52543db89a91946204c3a7844b089a58aca7854958e9e556cad38f8b292a05cca6d82b7257a18a431595ab003653eaad3c44b089a2034b1596252a46588a749c17b1d261c3aaadc74f1fae0ac45bc86f70df2141c3c6844b089a54e600b94fba9fa38caa72c20b0f65536e37b87b107ed516e0c591af88924af27a5d047257a588c8d394da8f1b)) (q (ReplayFast.packedGroup 6 0x3f9c56c86ad1392264c57f855b1c1a1de27f3cf0502fa5974156417d855a0b645768b4302fa1b447f3808f15b13f9eae7817dab6e0b645a08b431e0a2cf457682ad16661c040be8ad90d5a2704617965528e23eda0bec17d1e093d3e06f92409e0b0b64ac44c918b76161a16ccc912b8a0b6433dc655208e1ecca13899a85b356dc1568c911e0a599416c8b050da22b2459184c30cf62b7c57983fb0d4e3f9c7a746a7968e0c9455886a71097212c4e84f4faab6204216cc2ad19223c147a787c305b21d9c40587652a4e55ea16cc81905b2113ca2d4fe7855a1f0436883bb23761d9c40587651fce047cabd51bb855a0eec3688f6d10320b6422784511d5a005c0834f4f902a204473e94d29e0b0ab464886d10cf6530432a90472ad61eca77ed53f09d93246156935f2caa324458295b7168e4d7c2ad8b2315e619ec56f83351672191c1fd8efd1c9625c44bb897319b6338c5fa89912bae3f743bc866b22e20d8a77ed35f1c1a3bf2648d35f1dfa56dc8dd8c9115fa2c6c26186d904ce38347828caf0c8a1ecc1a4834b208e261a782c55b15d62a0c5258a0d12e225dc4b98c8517ea25644c885f91a3e139c276877d203e215ca18831d136e49fc0d38b5e9c1b1cdc70688189127085c4494e0da3f626da648d1bb0e02191c156935f1dfa56dc36c867b1c1a2b9c57c92690ab6271c4e48e971326575c3bc8737102220643e0844f08a216349f294a7192138361dc8701054e2b8c2ad8f051c1a392a782c737102220643e0844f08a24beca5885071e9d0a9e380864704ce1f5493489c71392270474b897305da302496d8cbb2bc63c1419a8217043e24042b78571106620bc45e88a704961a7c34d84c30a6a0a9c5398865086e521a782c9c71d2e32ec10889c9132625cc74787010c8e2b3c2ad8d75098613b418b869f00923c128ddcefd2b6e46ec58f52b3842e0baa8ddd5b7166a191c33d8b01055a4d7c8dd8e4b12e2336caeb85d90b0e163c2dd9090a3771cdc40887c12962161a77ed5b71dfa2d1c59c8b05169e2c8c89fc4c30b2e342277ed5b71dfa2cd457e8b3b163651ccae38d7f0b2e46ec4ea4efd855a4d7cadb95931eee19ec3238401104a402c89f870109c249a45108a5f152e2b845928b071566271c4e589cd066a3bf40f0839d23c623444808959109249fc201821726da4aca89fcadb169210e4412948f2016276c5568849073a44fa9afd35f055a56dcb329668ab172c44ac58ae4acd31b641dc965b2c972edcaab85f31e0f3c1c572535fa08e56dc9af964b250b411c2ea87b30cfa198c2d992850085592eb2d964b19a1599eaba8b48acbf2d1c39c8b4eab8f2cd439c8b3aaa6b0284a9a559d95e62c545a78ab115be4f2ea7f8fa2a6bf0d241a5959682fb52c415696552b6e47240be92c526bd05f64ef817d09bd4d7e31a95968cf7571c15683b5067e597cae286d1239219dc9e5807d25e64b142c385bb085e0dcc1179309008613f4ace46778cf619dc9af565f855a571cadb965f2cbb0cfc31a8f75296259743e0858d01f2551c0228bdeacbb597440a565f867e18d47ba94b1258a565ab2bc0192955571e15696570da20ed4ae3491d923a1a628b3c9731a7a2c243069166acaf595cb28965f2ccb0ab452087c12a972054408954b1cde0c4c91f5663aa8e28a2b30c49f160d597e15686352b6e0cfc3d986612b2e4a14094867d09b62f7c2ef80a1050a529ca44565d90221d9c3b284511c063ab45ef53df992e042c9ef5593ab262bd2b2bd5b72cae596e59c8b1509372c8c3238b471526296c50e8b05093e38e47ee860b0c1e245c48a8cdb17b22f5c3368e4b059e126ab2cc5f31621595eadb82ad2ca254dcb2b8bb6abc3005caf05657877e555c2f98f0796222bdc2ad8701098649a44e389c91d2e3a3c4b98993197613b445f8d75042201247835651ac5a0ab2b27c21101b23132ac9d59315dd592e5db82b509c25612adbd5b7055a345cb278aed055a1b4c02a55b7855a345c36986cd2b6e58b4a6055b7ab6e0ab43668af31a2e1b4cb2855b7855a345c36986cd2c965954b2b86d30d9a191cb2889f914de2b9c55b8a3715c656dc261860d16ba58b45668f650736596454f923723c6258c8ad85f9087a41e2b2cc5bb20161e2c0a08586acaf594457556558b6a290267ec49f06ea0dcc06c821119f9594e0fe8044aca358b402a564f855a1b34369962c9a83130c6a0564b855a1b3468b86d32c5a590e02a9536ac5b0ed431a833f2b1e1ecc98486612a8d56de5738d7d9afa32baacfc9c71e414f7e90e85a1048224f41c783331285290652085aca14b1cc43f44f4fac5a1632156d5b72b8a0ab40c5865527be1c747a7868f04d642944e28b790dee1d9cab2910ea7bf0004156818b2b3e1d943b393df221d4bd682392f4ac832f6447850afa15e2c8277ec31d0e7a3bf2b1fcaef2c7b369455b562da94e177a653cca70fdd58a611a94888a07113c40c417d8142007c281817d0bbd587e8aa85d90daf0b840ce807c855b0ab4000961f0dae062c32a871d1e9e5714347821104d6271437b876720de26ac671962516f25592b12c9bf1a4a4beab0fc2ad2b6e5714852c71d0caa4294347823522aa10a40ce85d8984314042ea42eb88ce11a417581a91841587625c89deac3704ac756560dac02140437a55eb8a2a57aaadecad70c8e) (q (ReplayFast.packedGroup 6 0xa94ae78919162a2c8c2b28b4114b6287457985c515be0cd493e8b4f28ea5244a7f8fb713aa274c69e890111ba17d4122864d0c9e454c06090baa4fb24645798adf07f60cd458a8b2316820a940be8d17168e396458284c30ab619548238bcf042249f447a9187134e594c1a48229071e2b24219902ea4fb2344747927d06c5462e1fd83350aca07841ce8fa317d210dc21a88cd11aa338c651895911e63b5c2378b5f064641ea48cd58902fa462c48c95db104a239aaedd18b054a05f4ae6c6550e2a1a2434594cf046e08bc982518b923254dc2e285f308023ddc5848b1715a210e430685f90bee462c6858f97058a274c46e9486ab17195438a956b8d121a2ca67823304524c1248cc5f31231556e74f83232861246615295cf123153c61178bce92332c24152817d12323fbc40f8b110caa2bdca958ad109862b943ea9047179e53c44e38b630dfe1a24a9fd4cf2a4f54c453a86faa9e3084419a840111a23a3c5ed836309ce0e6c06c849115761a2411490cd135e046c1a5817101ad24665848af709862b94200817d1a2e2a8c2df8b110f9e54ac1dc8abb2ac6012c48c88f4a8b70f0c3e553c58dae17628d3c8251d95424e8c790391a153c561528655208e1ecc1a48f07869626ba773d1a710313a760d281c303cd004e1d08012981f19ac1b1489392e6478c45f82111e290a96a2d8893162a0a946078e59968e2bcc84983fb066a0e640f080e506be338c1dc88f31cb22b22152c89316722c54152945b02fa1f3c24d8ab11dce3a7224dcb410b72126a74ecaf315be0fec19a8b3916822d1c3238b1502fa3e8c07281e1073a10cc1af881911a62354671873712ea335c4798e89027e11bc0858049062e0c941c8839515924f141a582411d3a2934b0e869c9127224c1da8bb729e217cc449817d0f9e16e4a2d8b0f16123c1cb1654f19dce224ea2d88932c0a23862f98b0d0772562a449d6050be653c42c9945b0b8a2b945008a3f161a2b4458884010faa1c043238b65066a23844e38aa31d2e2344480839d23ce32ec3368477112553c6ac4945b0be6534e586964b2b15516e68b82a4a42f53c491f48e182fa20e215ac2b516190a96ac482a511c22bcc58a8b4f29fe0ed456f94851f460f0c55848e1854a0ed42f988e1162d303e1da8ade854b5624a2d82a502fa303c5798b15169e53fc56f8fa310722ac2607ccd1054a17cc470cf7715ca280453b8a3f161a2b4419a84390bb2057460788e111ba1c2c38689d3242e3edaa2dd589054a516c5798b1516722d3c591947515be191ca3fc56527833edc7fd89d287af3ddc5728b0d1612100430685f90bee4f02152d58907ae0a9236bc10506ea0ddca4d86d687af05f43e785b91dcd0a962e2945b15e6287452d8a93162a2ce45a78b2328ea53fc32394910aca3edc4ea89d31a7a240446e85f1048a166c19d833d0bea042c26384c9192e2f7c41b8833061e224442c845322560ff40d383d7054a2192a2dc5c51eee54dcac38bb70be617e42fb8b170c1a10049e0cf970e1a462e5008a771942333458b95870c1a3edc4e988dd13aa34f421c95872b42557426187ad2316168a773c33f0bb21ecc082943b06ea563c11895cc820b03340cd8104882f16e420b4e299b92166a156cb4f29fe38a20bec2ad02fa0abc51887c10b1617642c3819b16da0502157c17d055a0abc40d8ee6a75f2b9c5848fa315494e566d28ab49e0b51fc58842af82fa0ab41578f051fcd495e09493089fcf1b343688fe72cce4906ae494c10e7201545738ab715c6130c306855b064a44268af898d0ef942963f690a523653f9eae282d89d532b845838acb1bf22aca706caef16922cf45888b350fb2191c92042af855a05f478282ae9a572bac56b8b3b161a2aa421c8fa299fb2c3c56c8aab29ae3e8a2b1cacf2afa3e8c550453395ca2b4488491931c990abe1578cfd16650abe1568fe70772495c2b182af15da2c3c5a18ad9163a51c457f8565093e156ca6b8fb71f4627544ec8aab126a3a3c69e89590b06383427742af8c8e01bc5928b071f8e2c5c261849f0ab6394c999891502162f648238d7317ba34aa037c6470e724d7c7549395055e1c14381849f0ab601bc5738a0514f6290c3ec8e4d13aa274c74b85329d532b4c7548acea72b4d7c3238fe5055f2b8c57c82af27294d7e57b8b090b2e569a92bc563055a3f9c3698b11166a2b6c59e864715de2d243ec8335055a05f47829241963e51bca3693c0a3f320847734fe18c8e3f827f3c2ad02fa4da436c4e0d9abe190c06c804924ad158e156817d0cee0ed42b18aed167a2c3c5a18b330fb210e47f38aff163a51c4a47849f0ab615944ea89d9126a3a3c69e89590b0613bc6af864301b20124085813103aa054455545639c1a59447f390470966158c67ecaeb15fa2ceca808b0d16361f642b28d408ac705f415683bf19fa158c5738ae515c63aa63068e3899fb191c19f8b071f8e33f458b45638c8e0cfc33b87391c9a275474b89730d3609045ef91f9039a114c051856323761bfc3918ea9275d46eeaed96009c1b59447f382ad077e05f433b8e0d16693f9e156817d1e0b29043e08ee69c1b191c156817d0cee2c44580833f28fa33f667e8c21984246ca33bc821274d05f6782817d2b8a19ea16cc6d1076a19dc71b417d82fa3c1416c8b412b6e2cf45768b330e02) (ReplayFast.packedGroup 6 0x16fc3e6547f87f62aecab18ced14150ab61ac85610c020ab45798ae5104213e457595b915c624f424f946599b649426edc65511c31c54a4642ad86b223842b0860106a2376c02a86d3055a516c4108feea8b72c8ca3f8b4e855b0d44156912580aa37d64108ecc9bb70d6447085610c5218ac40f8ddb0d9a13e43e583bb1be9376e1ac86010ac22384314862b103e516c5918e3316722c143ae849f1776204c49e83050616336c6ed9124a8b7207c23c50b387f60cd45f48a0b1535418e40f8ecc9beb0cd45588e3307f642cc3ae8df485bb0b743ce48e18ac2238458a49219d9a0152470c4f910422c34470906315763f64490506390421b4ca2d48e190420fec19a8aa3073a3b348318aba8ac35454a9287df0c021584ac387d5066a1f7c2b28943127a2eecad045618c5251941a88b111612238432a952b09be2bdc26187b3230e0d244d782c313be1bfc248856124d1238647094d2a8cb1f7ca329536aa7f18a4315881f1d8e4beaa32d4652a4b17cc3ea83350c02171458b8a77161228047db8f97087214642fc89d513a6240464288dd0ae24fec6e1815d19421774666854302ce069c31c54658c5218ac2f9881f0e9e204c3a78e7d29c2506ca3255058ade131c6e254bf93a63932a54c8912255525621b915286b3030459f83590c8e2c4c15785f32929524683d84b58e0a087c5ea435981822c4c2f980c1167e2c8457883511606130c2e28b130aca295c5478a19055e2d2ca488b45292a127c729891719b6310c5eb858301be065c1ac84b4a92b2d2c9d78b36a92317140608af10f26158aa47c7f3291d50c6a8285ac86371f5c18d5257803a495a954c0ab28611ad622786b4a4b70d2c92d4cff8ebe4aa432d807519fe204431782910d7e29a418586fd291a147c93151db807a476aa23c705288d33561ce8cd4941f32945074cbf8a6e32fa6c9cfc31b2531060558c40a917009caad5421873a5082509d2db142538ae00d8e2a9b43368403e4cd38752334a971c0ad25c542ce1ce90b29ddf4b6c77742d99b820b62a1cc7df297d27c630f89f0879f13241e749bb8fb226ea92bc34b24ad27fe00d89fea863009ca1846b58ed61ad29dec341277938063168e00998b0d44662486d8c9e21b23c6c01b0f195016010943898ef1f5c63b4155a80a055290fc019243d02c619a80b09f3b098c7ce54838ece5252a3cd5ab174d50f619a9524a7f71f54a4153d1868651e29dbc2e5276d495632c92549cdb0e8c736500f84c6403a7c9c6631f25169e2a385a6a6670d0c9e847298ca61ca2942c7f3292149162429244a483215c6508b5f10da20b290bc77d240718fc23651f9858e0b3c69d863f0efd436e21b81db251140963db89ab19c63494108839f136a212420189b112ea336c19a83fb2172039c06f8a4314f6281427a8a1f1c1a2c6a50fd3812766085c3818fc519421cec50f882c9c5302ac056846e9c1b1c7486d4cfd9aa6094c22793da9883076c31f8e2890db1cf4124869a896b0fec2b284b511a623346718b9f12ea328c47993b317de17c420187051942218427ac73d25561a6a25ac3fb066a15941af8eaf043e085ca1e85f107f6328442b84b5105a131c43688f5080613d44bb869f0d324aac434c73b16bd13d649788690b36182c27a486d898e34f44b9886d17de13d25eec43b0e8a2012520c60d2915158e50c8a57167e2c4c5908add169a52cc2b2833507f61f6421c8fb713aa274c69e890111ba357c326864f298a17d489590fb1fe114ce38a93fa84db02f489c4225866a17cc1fd92791695030613680c1067e4a12060c17d018247e4136921714824ebc2dc8d2b17ba3c141128aed15ca2b8c39c86471fca1bfc2ea85d90fde52a4add422597ba09b452085b919fa47e4060817d242e09b452085b917ba3c149d78d2b0b261ce4299856308721ce43238fe50e0a156c3ec87ff188208944eb89d9146629ac54e899312b207843be864322220c7483d9202844b1ce43238fe50e061c1424f87d90ffe31044ea89d31d2e3a3c5eb91011fb608926a6cacf231e2a825eed21704da411c5ee928484db47e406092171a9a05f49d79333248204bc706954b00de2bb45088a4f161e2b64a6b947115fe2ccc3ec8565198a523c2ad849f13aa24d47478d3d23ee160c277908d04d901beaa5873900de2c34a398afd15ae15947238aeb0f464092706ce0d15b54ebe32a871d0d1254fc34552419e0a16fc3e783b924814cce0be80c12ad64cca782cf0515dd35360be80c11a9a4ebcab5c6550e3a09ac34553af81823534999d1f9067e1ecc2ea851b085a1b9c8dd4d4da42e03040be94c11a9a195438e956a9a9b485c8fc8b4929824ebc583855b164a2d0c26183c31f8e2c5c59d8647093e394c9998915208e042c5ec8bdd1a9926ee21c8e4d1376454a9d7cb17275e2bd2aa5cb1d00de2c6a706caef066a3832782c4391e094ebe5928a2114be2a5c5598ae123162d22754cea9167547e68fc80c089f3208427c52178182206c0be8fef0f92552c2df4f15a75e2b4a27cc7270fd10a966668166818303041da80c1054a13e472ccb151cb22b7a152c17d21760a9227cc5f31e29030615280c10caa411c8c387b30692293427c809b242d4bfe11a8d5c9ad315c46b4527d845e4bfa8b3c73922cd42eeac586550e2a1a2434594cf2105246637f87788183)))) (q (q (ReplayFast.packedGroup 6 0x1e261c08cd10fa21ed40378b09068e3dd447089d3190a2d8c37f8ba729fa58ac15c878891c31f446858d7f08661cdc5d38f8b135d0e063da806f038a207c9cc8d170c564d4c1c08e3287af38cc2f98d42856b142415c8098845708ac58d42af856a2c5a156c7d50fb22d3a037c3d715e201bc5908b4d167e2c4c2b287d9087224fa037c3d700de2b7489282ac84d71c74135836d2ad50ab61eb806f15ba23845a582ad214a0abc40486550e3a5832157c3d700de2b744708b4b055a0abcab542ad87ae01bc56e8b1311c22d2ca048b37168a2cfc59082ad0c0230841cc83b307622abc563863b1606130c24f89f70096465448f891d0cda212439b8eb11e3530861eb806f15ba18046108fe7193a368a7f3d26d067e313451483750292198c8d987e72c4d0ab61eb806f15ba2c4c4708b4b28122cdc5a28b3f055a2c8278ad3d7067e0e448388f752cc5327631a92f498430cfc6108c9d1b47529c2ec4c9da5ea11446a94c2198420dd2470c3d72c89158e32a919a87af0304300806f193a158c322806f07ae38dc56643d78ac6191c060806f11c23c541eb8da31fce55aa6d1cf7f1da618045868b1b1b462cea1ebc64707ae573c85d4f1595a240d478a95bc91c30304314862b11c244963228e3691c3191456895bd137e17cc56f881b11c142ee2f98b388ac70304300806f0ac632765878b1d15da2b6464e8f7f16863b4c6d1cfb713aa34f46d18d5e993b2c3c56c85f3168229b640d926c8ac70304037856315ce2b345728a6d15de42ec7bf8af51da61ce49c18c970482042c6af8c9d128142ee06086290c564bec22793830622204c40d953694db19dca9b456381821804037856314da42ec7bf8ed3224a2b4c5928b1f27063edc39c824113aa25cc34d5125a17603047bf8ed3224a4e0c64b824102161594300859f128234f44ba89d51f6e35ca892c56515c21f6421c8d41159d42ee06090bb103649b4314862b103639f44df50bb818218ac31485f315be38cc22793d71cb3573cb164a6d818239645368677224929b67bf8ed3206a325c08590bb16462d3ca7f82450fb229b285dc3b50faa555c2b295a109864f7a81ac5f315bd3966060862b0c523964a2d8ead04de2f7a72cc9bf227a15822b1c0c10c0201bc5688563162e3edc4ea83d70cee39621ebcb17018218047db89d507ae39668b38b1087af0f5c58686cd2b990f5e58a8b170b8a19941eb45638ac6573c5864563818218ac3148d430cca113c1acd3d72c5901be0378b1315e20d641a885c50ac617cc314862b1d762d2c72c87670caa1c74a89953327d6461c4d24ff1876e505272cc06f16262c845788359167e17141a885630be62d2c79a8b450c022cdc156ce39160507e65f48aa880df0d6430085c5055a1e8c3d487ab00de293c5878a11163a2bb472c83fb206a2d0ca6b8fb70bea27544e98d3d11ba357c2cd83d507a611fc87d912b03f23fc281ac6290c5651fa72cc06f2b111e7e3d487a3169e40d45a3406f8f3e191c3d487a30c020d440378ae715ea2bac72c8aef1c8e2b8a72cc6cd217513e638e8e0d14ea1bda037c79f06a213e402a86471cb201bc36893ae80df2cec0378b349cb30d4402a87a30f523964323882528ca556cb1754658be6549227cc79f0c8e0d44a3284f910423b34b01546586a2015436990bb2c5d39665728b09162e10e46a08af68f3f18ac314879f1036191c72c881b1cf9396600b801b003240cc4c348e18e3a1d9ca4688128f3f1e7c470862b0c52180432387a906a217cc72c946516711e7e31586290c8e516ca4545238f3e148c3cc548b903e005c00d801916d2261a470c62b0c52191c3d486450f46180458688e11c7a2c52470cd4311c22c443b38b0906a254ac57b955d098624f44a08c8518e62d8c27386ff0922544ca998b8e91c323842b042ad86b20ab458e8b0f0aca2bb4300948b27822d0aa69c9d31f6d522e3158629161e17cc5a0947f903639f4538545b889e15826a1c017003654522b0c81f0eba204a156c35906a215841568d4315e6516c78a8af500de2bbaa2dcaf30c5218ac40d8e7d25f5350e1ac82ad28fe158430083511a86516ca458b1f164a3c54aa5548b8aca4f045a48b071c722cec78acfe7275d350e1ac82ad28fe158430086290c56350c78a8b23103639f49f24f158aca3c541dd946510363fbcaad95c52916534c2618bbb1cd2251439b8849102610cc227902f2265522ea36955f1cd1519626f8e332a1e113c4a0907118e619547ee91870922277cb114f159e2a206ca3294d3177634f44aa894118e6264c2618e390ab62a0c2f887e909da190c37f948b1ae9534e73e89a1802e006c00c89a0a8cb2cd4580849f1776519449e4f1587762ce4b34849b0f9d350e1ac85610c5618a4156947f0c0254946a18e3d903640ca6a1c81b06a2350c78a93e5086638f26a1c81b29a6350cac58a4b141a2a0c8c58aa8ab1742cc46988d5173e25d44ac8be52bc63f0c8c58fd99cfa4b2a6a1cb35158a3f646a15525943a2a4c5918b4714b6462c558547f8c022c44a3f8b171f6e27548b3d16715ed51fe2b08b151612180440d947f2a4a54ac57b84c32ab62aec1928fef2b8a4424aafc7371026113c38e955eaab70f0c77f5525903618ac31484df0fd21c8c25b89df1cfa005ca8ac019135d51fe40d94d328fe40cc58654d38772) (ReplayFast.packedGroup 6 0xd662248d5285cf0dc41fa41ff8f6a01bc17381ff06b20f5e1a086630572459ca2c8751003205e41fa8c9926010d669af82e703fe24fc33086770f6a01bc1a083d70f1211141ac4789aa46111c0928c9687af1e2404d809907ad459e3a982b728b144160f08ab283ff1ed403781ff1b5342ec5b58da18936459c741449ba1760064a49919483ff24fc3da806f05ce07fc330866312722094b1682af077e1f3424d85be9273107c49c932d220924e644687231b4107fe49f87b500de0b9c9af801d03fe20949c7962d055e1ed40378341077e36a424d8938855f0abc587449b8be6126c59c538f85ce24fc9af82272c5907fe15c801d0682107c78793d107ea05cc5b6958129ce07fa9afc7b500de4d7c1734e0b8a12382a9afc341230e3dd48824bd180ee08dc5e8535b86824c049818375046e03ec03e52958d1e3e0e0a0868a9d0709bc7568ed09ce718045ce4a6198e629844324da3881e411266ac5bf19370ee47ae4c498ab6312263ec347071d3126911877c8433131c739404f909a3284027821904fd31062618f8294731b342b14a0f8c56113440a42e785ce24fe3da80b700dd0e062fc85f724450b9e3da806f070251941738a6b146627d456c8ad315a22b5cade8adb15c21594876860d1cd224fc2fa8e82927f15944fa8a6b1a7a25cc6af82ab021609041a3884707262ad451c95ed21ee4ce4aea42e7870251946d187df0f6a01bc9af82e716762ccc5068a4b15062c6ca3995c7166a24fc5608325141e26444ea877b100a1bfc219834728c23dd4280963111b6261a507c325073617d42b288d11a7a25cc2cd90f7141e275c4ed899310921df43bd85f1219e4c747488d3908760ce46204a0f899243045ee87fd16be1e9c69c907a927f24fc4ea880508660d1c1dc94611aa63dd41c8838f0a02261ca5094688baf044441942e7a6be0e04a328da305ce281453d8a43163a2c9458f86470e72175c2ad8fe50dfe1c0c3828c471d2e31f45074c4793221df418e8c370c2618447e24c3793aa26444aa8c9b0c85283e24f855b0c8e3a5c4688e8f17ae394c2778217097a17d483d87ef1942213c1fc882d26da01322ebcaf905cf4d7ca328da30f6a01bc1738c371422293c5a1860d0bea311c561839b064a175c62489551322283c2f88d750e821cfc94a4c49893e087474b92ed22f2431a2ebcac3064a08741cd8b430c1a17d45438a4f142215942eb88f512aa17c450787410e7e335494a866f12c625ac4b68ca319ae20c446b827f26b6013c0728c491d863f129adcac307362a1c5278a11109a213c430885703b6102cab452958e0a1dc46a58eb183b6190a66ac6451ce9283e4ea8991064a183486088050efa369421d87051f49175e192821d0736159474b89350796234469e85d7141e09fc2cd80df01ca013c426884f18ea4d8c2398670988f2d0c30685f5149e28441338aff0ab6311c4aa899113aa17c432181db19361d0439f8d4b06461c146ba4c9b900a11743be4c47893e159474b89351d1e34f464d858309de423406f804d109a31d4416821717ad30de173864726be1594a3287b500de3ac461b8c47252a183439c85f51c7233544aa8fc31d05311e6528c4717c9335674b83cb17ca3354533839b230933564b982ab048234f46af810b26b6335454d834707760e4a9adc39b064a087432385651d623a5c49a83cb11a2175c507949104fe03949c74c378c8e4d7c2b282e71d6251943da806f186e255494a860d0e7217d471c8fc313fa3a0a94ac6470aca3ac45108a97160e38e46eb860b0c1e245c48a8cdb17b252446b9935b1c9530de7478d3d12e6375c5838d5f0556042c61b4dd78986394a61bc241108f0d1c6cc42e7a6be51946d183810f6a01bc59e946f0c8e4a54562821d05ce2eec4238bd685cf0e6ca3785f5151628545a48b3d0fbe51e447a89d528fe523c40287a7186e4c741734c37843a0e6c2b28de9186e258c4b6840b194620c446b859b0be2375c34b8857271e5142a3fc433068e51847ba87230a0258c446d8022a8f308741cd86471516294c50a8e97126a0f2c4688d3d0ce217c45078d5f0932037c072810b26c62ab442783bb068e013c1c9824128a14a561c0946526be51bc2fa8b3d0c8e2a2c50a856504ce51b4580859b093e17c449e894119b6310c639866d17ae326c27582cf252951a612b9522a6bf0e04a328b0f161a2c5c588873926bd25964b28de8a8cb368c3da806f283b206c9e1d3c30fd1335644188d119a94f7e18e877a9d6300fc01d803d2439368e1c08eb11b46596c5a04eb18f6a01bc758935396d642ec719919b889a465285dd0bb069e05ec946519582f20a548b34eb18be63ac28b3c09f0c565074896c5092a813f9e24f8b009d631ed40378b6b1d6251e485d8d430c5605e48238fe6a1771d9c15b94830cc2429628486fc9fcf0a544d74eb1889651a2741c6470aca39a4264899113aa17c45ee90c110c244b46504da399a217cca5a43818f6a01bc1c08c9d90424bc23c4c5070ea23dd45e5809c87030e043da806f0a0e1d441a38bcb1eea236c04e438187021ed403787890c723dfc0e581cf03a230861a383911d060e5a3c4c789123b40d456847898f6a01bc3c483471eea2e9c4d391151f16247414a49f7a54232823c4c5f30f1124fe69e95be923b05e4b1a48e190021ff421987371f15)) (q (ReplayFast.packedGroup 6 0xe6c54d557b8b760eec3e795c50b0d53863d8848ea65718a4315880d2af6095c1ca838f06963dca705c6290c56006a4d1c6290eca141c4d185df0cc24caa695c1e5033e162a1c0c55b12a6263c93f86431aea183c1c04b699942085c6b442eb83de02f41754a319a56380c7054a0f96d253845078a31273239f45c183b90f9605f4314862b1c6629c400b826f00363ab49f292fb003257840118bdf054d283e85d8a0eab57385c32155958c8e2dbaa70ce7d29c2283e507953f88924b0c74154e19cfa402c5b48a312732538440a881325861804315873725f638cc53880172266006c96593e500321004011832513a223d48de89a0a9c3396473e94e1102205f43e5837d2b2a1752a70c451086618a440792fb1c66005c899801b137e4e8c965918d00460e9c19a88f314a2155432a95e0a213130c2ad9108a7331894b2a4fd9a12a56ac37c4b699d9a345c315939926ae1d3c40984331a2e18ac9cc847916d2113cb16900b29c254fca0d8fd91c66268400b91332bc244f41ce90f111de00dc4a7821d23c623d2ad5d0950ca21bf2925c5bb24955646ac88aecab4319440a040118022161aa12c4ab20aa1f1c2c3528fa84a1fb4008928f0b1d40b666d855b20594bae3b192eaab2f1364a324bcf979e415411c807b095d562e12d83b91c2a3bb2a79c0c129e60502ac0c7630df9557e31490bb1d05556e131865d0d71552e56494efa9de2c125bdc021003213643b58b7aaa832aec57b8b0d1ab62a8aa99c26f008e2a423c3c78703c95496225921a8d4f2b243538b04977b197c32e962291b72ef446d54a79f8e529aa8ac5470a961adaa7ecb1f28fa166aa79c52529e50c0e18383030d71004e56d8b1128fa2cd45568ac500262c027aac0791ea953a628387611795539ea328291178a1ae2a5ec045008e1aeaa5ac01b00323a4aa57c65d0cbe3a4aa53cb17160e2b845658ab300262ceaa00d4012a9952862f98e32a92339d432d80c0a9170ee47ac5483961a2c6c59d94732151519635d8e030d6d095636584d904aa5192a3fc5450a821adaa3cc6b90a921aeaa34c6531ce9519626c80450d755166226844b1d054e261dc824c9e434e245584d498fa220046a48f20a8630b8c11e53d180424152930c7150caa49829c8c6550562433437d538fa5661a2428f807c845708ac58e538995562ab42708aa8a6bf4b0423452b38d1a0b8c34441ff87863d72060c1ff00d618940608e7528862dac3128449102a2e74701932513ce1f14a74516d9036459e2248814a1ab2d243808b3aa0d32b645708adf20d22b5a754ca0d14962a0c5bf4e93808e010c2d94c9da2a64acc1e94c9982460eec64c904c87db114cabd42e78656095c14e406b87da07fc03582e70182188c3138e590da630f42d48ea887db07fc17380c100d64da41f682e72c850fb631386230da60ee474987ce86d70dac1fa42e783fe459c1f683410f6643541da9257152a080c49f86572b1e052408282e687db01ac64e90e122ce01ac1f68c9d22da4d7c0ff8a39068e3dd42f98a0114ee28fc5868aa315762bdc5689229135e0e9c8f196170866456a9afcb1515624e4456f8b3915922c14996c7ad002545b60ff916721a928e61a6916c87db195451c8715299e0fb42ee52b5a13a191c2ad910d093e2f5c16584ef0c8609a495450a5878220e244dc89b044534767ab8aa29927191c5ea86710dfe12448dd49ff87f623d420184670be217d4911406b93fe324c0358e592c8527fe649882503fe01ac06086270c460ee45c189ff04ae34742d487cc9e0b10f47d24e9b9d362f7a77fcae3210e2ada754cc511d370a4464b4d2b84de4f6a649c06b018218040ff8b8f192658b436c91ad1a562bd458b8ae1066a3aa2695cd2b1e0a01545718ab71ab62a7a649c1ff00d6030431386230772324c749c5a92c8e34761c983950f620d241a5845306160c4c852809a99270ee40ff806b171e0304311860112721f3c12b8c931a3a18d419f8c511eea04a449f4d1d9a56347457a8b1716922acc5838ae1066a0fec0f0855b17d2190c4ac88d49a3b3c1468e8b0f15ca1f647494d1d9d3634747494e9ba9ae2aac56c8fa315d93a4e39c86470ffa275474b89732bae1a6425c89df0b6254741c494309a3b1e8c3ec89f9146e29bc5768ae3159a2a7c39c839d01ca3472649c1231fe216c418583130cfa4c9437e4b8fab9e195438e93af0f6657141a4868f27122e3a5c1c3b91dfd24e63118627297909361a384451d3501ae0ff806b068218d46548f7512720932035c1ff016e01ac74982ae80d702dc0ff92b50fbe01ac3308663049b565cb0b817b1926111422389fe80d74ad405b87df03fe2e0c035824c9c170c1c14e424d849a565a5c1c7df0a12382c82385dd295e05cc15b86fd06262e0c97cc2e5086131fe0918c7e896f149425b52b5816e07fc8b38e9316722d0456f8a1d169e2a4c52d8b471592191cb2f839b21aa2ac40728d1d1609465617092f8a1ab0d1c86a812307764134311911526113a4e73a93c30f624ad40bd919519260fd4b0a8e92a56b198c33087b11de6011402187c50725347624f855b1fca1c142fa8c47126a234468e9446a2cf459c0ff5195a726140446d5167868e39d41dc8f750cc624fc6f0817b0252111c6498c9985220e4a49fc043008a0e4a3c4cb3b2b8e35fa33bd2b513a1) (q (ReplayFast.packedGroup 6 0x103c4d589b11352338c4ba8ca306ba30d43d287a91e7e1a7c16781ed273103561be86250b4e18a426f860101aa295c5478b031d762cfc5908b4505d242ec3b384c30ab606ac273849102660f6e4148e7c8357156c261891518e6328c8af8957186a168c39d86430ae206ac0f08e3a8267163c2c389df2a36170428080f301fa026c5b6952e81ab18941be81331a6e03543db89ab19b612442d386290c560df44148e7d2b9e38aa099c3db06fa035431285a70c5218ac41481330f6e26c463989ab19c6321430084911fba39f49dc8e0b2c4a3b3c37f82110caa3e0a1edc37d0c4a48642d386250c5218ac1be80d5105204cc300940d0a020f6c40987b71356321426f89df0b1e536c07980fd27724af403e86ff2a763b3a1edc76725f62dd44df41338c5618a431286012176126c7058017134229c49f289bf1c66253c47780370046130c771839f1a36280cae5855b136226a44d980bb032e17dc4ba8ca322be25642cd908d0e76190c3d287a903b64cea06ac0d520661fa43f68b6d033a068c87a85dc81ab1f7c7c4837d0c4a169c31586290c0215e43f985c5101a4c4406a8d37092219cc84a83db2a3656642e087b71356336c0998afd28c6324a099c7b7136231ccafb89b312b226ac66d899f140a290c9f28b1f16360ba42ad86471d42324caf584e70c860b3c2608132933f3b8c085833f129b0ecc1c843db949e2a1c57f8b1d167a29c417483da8ce75714ab543db8ab61edc4d889b3132631cc4ac84e72306190c25f81db05fe25344c585ff0e962f8206ad3111012203431586290c4a18042d3837d01aa14041ed85c10b0e162c513865522aa57140d194ae87b70df42d386010c4a18a4315880d10124c4406a85010a120f6c84a86550e3a1ecca89834b07c50f6e2c780f301fa2db403e8fd7133d0356acc85c10af2546c2c78491025e40a406a8b01147629cc57c8acf15c626843db839f07f60cd417489a921b642e46518197222e03ac43788610e7613248af40d58af2546c2c78491025e40a43ef84df0b8a1edc4d589b1136a338c63988492bee035452193e5163e2b9c56982e90ab60e7c27384ef1e5a100c26082ff10ca253442885ff009a1464a1b40d5a2de1edc4d48ca3136225d463989ab11ba336c097951b0b1e12442ee815d09863b8c61a84e722be042c01d87a50f521eb42b8852f0d3e090417d8397072a38ec3d880d507c60edc0db86f50dfa278c37f82a107b619ca814ca4f150e2bfc58e8b3d15b22bb47a28a710ab60fec68d833505d2436c85c89b11352065c6398ca309ce445c25f9028a6232024406862b2176548c51c8e0b07c61ecca308e8b0e461be498885dca6774cec920432d865a08c414f55079eda0542710d2691c422f6a116c659045a1a2aa57cc8d00fa1fbc170868aa93f076c911538f9a6e163c2c3951b0b8203f4079938f0cae19644cfc96116ea267aa31c2111bb92ece3db8bb31d414dae2c785870b8203f4079872b26d61a229a9c32d053e0b8c3cd532b877a4d3a97bcc1b09dd453e56c840716812dee2278ff094932bcc8c68ade8b4f169c524862516f63c4c32d8b6b0bb2453c0e495c529cd3dae59c8adf1ac62b225bdcb7b0b4e18942ea85d9212a266c97b81c7295e31bc2d784d5008e16dc3d9834320012dee2d38a498c4a4d4a2d3c5a714922dec78990470ebe196c5b5914f09b2571435b4b7b972e1d7c32d8a490c5218ac5bd8f6b09b25534ae280cf0b1d169e52485a729624caa9dac45105214cae8a78f128b4f1d7c32d86290c564ed42d38f4d2ab64caa7a6c75f0cb63d3428484d915220a4418480750f161bda7a6c65b2b023de418580748b4f18a4315865b0ebe4ed4524837d0b4e3d34a3245a789b2120c2d38586a8873ef462c54258cba197c04c52b3a93e2ce25bdc6290c562dec32992b309564caa2d3c5a709061224a0653b58c5218ac53453999ad240129a9d525173a1da4a218e82a56718ac314837d0ca64acc346932b28ca34dc11c8e0b179a0964a1546738ce62baa896ca0b157919ce7b2867294932e5c3af865b147242ec1a789a31492382c896532b8c5218acacb52c5990a0e02961c1e11551400e40f900286fb0df4507865b0ebe2e5c8c38e75149214247c78e7d28b6206c52a940c949b113ca834a0f8692518a4cec25b27b50df69cc837c909708741fd8335276919ee012839686fb283c40f881b06fa2d045918b0509864d4c8b78af30cf6573c32a957b15be461c1fd89a70d4e411c1dc932a8cf70df4507881b26a62bcc5918b051682130c40f95d50cf60ee499592c48cf758b435383fb15bd0df6507881f1b5245bcae695cf0caa55ec3d991870cf60ee43e1837d284a4154961809b284e27ac011897d133a1244ae1855b064a212c850467bab9a55ec0298655230e573c8b78a0f1b52576c33d880d10123dac526467b941e207c32a87b30666461c8b78da90cf612442558a4d13d6008c4be899d12c210cc405855b2142155448b55db941e207c368932b200212ac04d804527b557365078da92bb61f14ae655dbabaa45bc507881b1b52207c962862910124cac26f962d2c06425452a85dd2bb600941a59308ac07277caed834b2612032c2c755db804625f44c3899d133e25841d38a50a58b52c48b795db067e4b147ba893eabb74004aeacda90b7657365139598ab77) (ReplayFast.packedGroup 6 0x1d9c8b449a38c0226a465180010c4a2c242d1810b136625643b390bb0c52098c87789f716ea29347f889a296eb1c7416184d896d326a465190a92b0d26de578947b15ce2b344db859a949b2c4c5728b0d15a2404455d4a458aca1672513c55b097e35d4a4f864293ef0cfc526492b8aca338c4a1892d125602440db85f113ed26de6d98d1a934b54ac5884487890e12ca4d1caa32a56349a0a9cd2b02a50c063c783010ded0a6614c829f04820e64602869a933f04f4531425d889e09741a483969337065c41e8d931b1d260e535918514cd140e3b3850291871dcc3c6cd47153d1cd603c8077148a1cd4284953c8ce7113ca0f45a7819e0f8a1bece51297908b6a128e3682ef453c57640d5ac0246cc9b3400180021d3c2d380d50f1a05f40bb86550e2a14cc43586f70d161e6c1808a7482ef0354000874f130603543c689b680030df4000878d0b4e03540be86731186411c2ea85d90a0205b40bb807d219a08b44d248c38b4e0df40008b3f166e191c33980a116062d142ad878d15e203542ea886329622c8469b84c315ba0cd446187370dc62dbc725870112e225dc5a58ce317ea163c3f784e701b20fe460748c381aa3b9a339cb6b0b4e0df4000878d01aa05f488787670ce51e36000837d2176268c8cd910e8aab2c1459188c31671106e5718aeb1c962b9a000c0d50b4e0df420d874f000215544c1878d0caa1c5429985631e821a2c37b95190bb2539453a4983a08e17542ec850102da39c4a8f432b8caa1c54299886b0d161bdc3cd8a75065627123c6c41b0aaa03544db455581aa38c220dc0d50b4e267c3c6841b02fa266c31a8555130603542d3817d0c6a15541be923f105239ba2aad2f50aa9266e2d380d5083605f43c6899f06fa2dac513899b130703541be8983067e45bc7ba94df01321bb40bb85de93374f944d08017003229c400d84c30046156c3db89b118e6139c248899a944f55aca588d3688371e344cf80d52516106c03d83412bd21134a9f49a38eca141c5e589a290c7411c2ec84db038e308a40bcd6912851e361be80d5102e289c414878d0bb2072440a478d8b4e03544cf8817144e2da43b2817d25f638cc4df85d51a360e7c43186ed13561e346428ce31c412da640b8a2706fa03544c14a278b4e03540be855522de4bd240bc99f102e1d946d0481786fa03549458a271052205a513c7252a15278e43090e6933f0df42d380d5217605f43b3809f0ce7260c2aac99b296212b4b0f8e0c88b71934a824133854255ba06ac37d0c5203543a785a7000204cc75d8b3f20322bc479a8b4b0c4a18ac300845b1a6e12444f182c32c56269424d86551ca1126e84a84b10df21484339445b80022cfc5818b2109862bc426f8add133e12445788add066a100459f8b030002278c1618a2711a623dc4ab89c90936139c321891719b62da432a8e2108b615525b4c491096236dc29093c6944f2e7c63984e70a9e1e6c9e38301195a36da4f1c6ff0e2a529459b8b9f1d41267e19a87d516062c842618a8f14ae28644ef936b166e191c6e2899f0dfe278ca528b9f25d1278e37f8e71294a06145cf866f043e2da224dc54f0c821e6c9e38317158e0e6c23741338b4e0df431280d51e6a18a43a78001093612444f181330c5618045e08be10f6e26ac4d88a27190a31cc97d89a104de3ab49f2926909861bfc273854f067e0e5c4068796944f0df431286011356321466d86290c56035479a849b092204cc5e08be1144e278c5ba92691d42573c5754be1960a2c8c71984c31dc61edc08589b12b9e0cfc227897516720e5c12088be97831edc06a8f350b4e2d041be86250c52278c576862b14e2289c09989ab190a49a45bac6ff2c56026c1a280f90b161704227811b1299289e7df813293c718acaaf41338936124431480d50b4e0df40008f350ede189426f862b0c0204cc4f18a2716ea2f0497d8017134200649f289bf2b861f544a788ef006e130c7718d1b073e0cd479f90b9017626ac4d889a9136a338c6398ca3109217e469284e7211a17dc167864121fe31825e0c5c505d22f044fe8a7315f22b3c5718d1b073e0fec19a89ab13524ee486d85f919c623746518d2506be17dc167911710ba20f446088912246059ca1e4bc18e9e1edc4d88c732bee26d442489ab19c64ee417485f7178228145218ae715a617e4692839f059e100c42b8b5f0aa213042734bc18dfe1edc4da8849136231cc26184e70a9e1e6c9e387e30c820c5c7de846e96eb2a4c52d8b05164638cc5798adf09863b8c1748d1b073e0fec19a90b91362436c05d8c7309ce13ac2a881311c75289e2e28a11149e2a1c57f8b1d15b22d04576914f14e2289c68d87d50dfe26ac4d485f92c56338c46e8ca30136349484685f701720b3c6508ccd1f3e20b24f1c2c313c61bfc51387b713564ee466d8ea11671289e56c8b412772346a099c62b0c52189430090bb1c1604ca24dc62901aa169c1be8f350c4a137c315860113be34dc09984df13be1edc24d8b0513424ee437f899fac56267a24dc001271e126c3db89b118e657dc4d48ca31356338c64284df13be536c9dc86ff2c56267c00b93e5137e5784b1285f90bee23bc01b8c35073e00cc5b4499f9782026a339c3010f35126e56c8b7515d904ce85d849b002e268453893e5137e38cc501894f11de00dc2618d1b073e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8c2288a710f6e26c463984f9002e350c4c38dd7134126de789875f0cb6114453444f98caa13e24d1c16707b1266e32f8a28929b06447fb492b846a0ef41b9460b8992182a3bbc4512746506ca55462b867e18aa3bacb5504b61cd4a088bcc8e6b096ca15462b823e2532314c03f00764b44521460b8c1642a2312c03f007649645214561893e278228dcb03093e2cda243c401219510b632991ea87b7308c2d681230b850db60188502844b0ff442b4031800218a431580311c1609bc00b8019008e089454880c0844b18ac31480310002350ca5080310c5218ac1128a711d7600647058017129e23bc01b862527ca00046a186011d064bec1b68023281226fc19a8d1b073e0fec4d589a9136a436c93c8ce3194621241af90b72152037c2648e3b022610d443c92a120f50db60188ebb044a18a43158a710f6e26ac6718e8307b6578432a871d04d65894108836c87b70004314862b1a863a0c97d80191c16005c4a780371d5a09bc31293e50c02191c1ed89bf24da0cfc406839687b71edc4d48ca3215213244da8849136225d419a839f07f613d4522425d937e314489942258062089212cc26f15210896705862b0c52029600b80192a6500c601880010182029403a881b0ac2196c3b390bb0c5618a4312826322d21ae436187c309b2461c9e785090e6a39ea0f3c03b1c75055632d86cb25d5029600080c10cb61d9c3148625061e0c2c5488f910df900c600086250062561c000862502aa42ec03787b70002180431290bb02aa01bc01883db014a5624a9b876f135626c44d489b3136a2da466d8c43192a328c4ac8849007e12e426484c7216e042c12e8fc3194a113c5ba85f50be6042c0f393d7067e573c564839716720ea412085f1144641cc50941e782160ba456f8777044a100c71d40a58002180431290bb00de113c3b782e90c56280453b8a3f16122c3c58a8ae508021edc05289ab136226cc26484c70986336c6428ce3192a25d44ac85f924d217dc37f82c32c5626bc05c81e715a24f5cae78abb161a0ea486d8eb283cf100419a839f21722f6c167899a814b000485d86251612113c31586010f6e26c44d4825912ea328c37f859b2c561ea41618f07014900c679a80010c4a05544d180310caa198c330809b089e180485d806f0f6e26cc4ac8fc3136a212466b89a9194626c44ba89ab19c6336c05c82e9085a00fc0f38b1d140a2b9c58f8b1b0bea121c56993d71e2a2af41d98aa51ab62be2243c335073e3494201892a83cf00043128155134600c432a86630cc2026c85d806f0f6e26c44ba89a9194626cc66b87b1089e39f4216860112b23f0c64a80b90c5642dc08583910ce60e5c1cc82410bea146c3ba83b303ce3e2424391bb16da1f9c0b880f50349146e01f8aef15da2bac55b84c70be20c945c88276885b19543d886450c4a180400090a9163a1a7c12083970216046c0688aa50bba3a24216851b0dce46ec5694031934605540188e370002180485d862500de1edc4d989591f8626d442489b112ea26ac6718cdb05d2287c01f8775163a28144db8b1e8eeb12e401f844f0f6e26cc4ac8fc3136a21244d48ca31362264c4d58c4305d2329485b810b04ba29342648b750eee1dd456d954f066a100c93c8e3a8eef0e64a0a8fbc8eeb17d4174877708061dd23bbcb5f1c7607842f8907b24460ff423747758216076c21b810f0c8611b454e87770eea3fc49ca4b758aca1edc4d48ca30172445c04d89e10922277a522c7b71352328c85b89ab188632944da884907f6462c2018a45217129363db89a9194642dc08589ab1886329401f89b5109226c44c982e9167a3d1456c83fb066a462c20190b91556445c7f88e3b1586154c29a8d44943f1edc4d989591f8626d442489a9194626c44ba89ab19c6336ca7e90a9163a281452189b795a617d41cf83fb066a349420190b90422037c4958b1b0e3a0db61b68e0c9257191c50f4031800218940aa89a31c6e180485d806f0f6e26cc4ac8fc3136a21244d48ca31356336c3ef82e90fe61714a3d89f9146e2bbc5768ae7136e2b342cf85f50992131c1cf810b04ba29345758647096a17c44958ca1018600c2526c71d0586461c4b04a45a22e38ea4d1d0bb0c4a00040aa806f0c022c245888b0f089e268c32287b10f6e26c44d48975194646e4052c5a3014a1a7a4d1c00105d2189458490bb15ca1edc8dc89b5109226a465189b112ea26ac5848a77140218048af859b0e761e943d4869f23b638dc56841558c4a1d9c31586290cb605541318f4d0d71055632d80010c4a42ec3008155105201d4187948d15221bfc25c82590f6e2c845898af1169615942cd84011e4650e212cc9ab16d2321458a926915c9055600089a3162618945908565168a42ec578865b0ece18a4300826321de2dd425c8b3702aa2b1c71b8add171a282a0aac2630ece43bc25c844f21762bc40008b130c4a2c84314860127d2096456e8917122a31cc2de8b0309b20fec19a8ce31946255c2ad850917d22914321951b155e042c0ea815484b30964a158b371ca62c0a4d1c7b71346196c00086250ece18044d48ca317822934a7e4bc1936231cc31287670c522f0413190ef16ea12e458d8e5315f12f064d48ca30cb61d9c30090a9149b12e48b449f7956e3d9492349a380022c443db89f70972113c4d149f78cb6) (ReplayFast.packedGroup 6 0x12ac2c74e9b94fe000454b4d599c6231026a3c7d10e7235f43068bcf8f52391a516d2012b3d16a67f484d50ca61b0c86c81fd05022f3a2afc55f00f60cba112c3ff044908b65a78607165d0346b27813e808b0ed40f180d10b5228b4116804496ef3e845a746d79ece2c8a022c3b503c603442d48a2d0d8e30342da8b77067e04b474d83930eae098402284d31ee116a6363833f0cb6562a068c3b51ab2400c19f86c7181a078c6eb85a90dae562c9dd8d4701a24f5236bcdd729220cfc1da8c0d2b1e050c1c98c970dae098c711c1c908a51b5e6eb9491067e0ed41c98c9704c63b4c2ec45a9876a35646eb949120060cfc3638c0d03c61b5c6a38f151c4616a43138f9d07253c561da833f1ab2375ca4893c49c470cfc1da8f7f1da64e0c64b82612cc6007c7b94d47a77617642ee85a90a8630a25e8c889027929363068d0b17da42a2395cfc700021ca65e88d4716110df6582849f1671078e0f186c7076a49f20f1c6530d8e0df43948c0d076a0cfcac5874d1fd210b426a848309a6098c2df8f6d0d1229340f1872a97a3351c711472986fa194c3638bd10e5212acb05437d8d8e194c1be41e3823e078c07d81509e1316146794c3d8da630f2783d323169e597c3fe4ee7920a242c43080690a6a0b2a742d2111d0a0fc20dfc1a1037e0792081c5b502064ec275dcaef15d6342457641038b6a1b2c0818935824639ec2c347c3a19247d2081d2f3020616d4a5c881b0da21f0c3658e7b025204ac49a85ad067e3b040808ebb23663b3ea94807c9d770cfc29284a70282223449f86371aa6028c7694935a382120c35980470a4a028c6a9888d08a5040e3658e7b0da204a449a91f5238201e40818ec0926b16d436890951d761b2c73d812b29721f0c40d89350c6e028c2c5812900a6040c03c8077096236ec1988021047a404c14b4ebba2ea162a73dc5b523b22f4a49ac6d3104241aa2bfc9350afd393e3819372926b2c5c49a85f326d22d3a49acb7516762d2474b8b171d1e24d454b8a5f1442156c72784ef168639ec8638bd70e061c143d485f51e9e160a73dc049042208748f48aca9c9f2c5c3488e3b81823f22718c9151946374211bc23700f938ae10e87012401388625e84c116c1382e23984ca84d32f543bd8d4f058e09a4aa94dd7a14e40fa406c80d282d36ce36587ca852717945a34285867e0eec07f85bb1b3e1f3c1428293071e36cc0ad4db78cb61b2cac54db3a35e1e1a6d4c5bb1b4317845884d93893e336c62190c71b1f593c2c14c29839e18ca49dd38517aa1cdc49d46398f6e30a445f46338c66000431c4d578002062a6a3c5670aca2c626a1c7b7169508ae1158b249a57089c129829a86330c6421a8272812f0e9419c809690d70844a9386450ce11e8629f80a3060e21ac3cb453f8a7e21ac3d04cd387864a0a656c3b925060302649d16f2a4131be441813885c70d041ba930302020b8c03e4b998f622e62635c20b0f62355c37b851f0df9308e0008ae8981f2ba43568ad4840f081c3d894790d721d8c3719173003102c657880b115b93016404880b03a52f8600086fd04163e3c93880a3013e4e7a5e6c5ad0b6218b431780d300863ab43b38d5697831d943af84da85ab0b549f54b8d8002062cae292f301812dd658b966116752dae11b868a96d3006cb2b425d9d5a09bc12e4a6982ce44e24dbc6c524150db67278aea80df3e7c1114031889e2052000c06f00620004060836d1ea626da526c01b2b2d218e3658d9487b7122426c406f96d60f6c037836d0062443c4db8862948b23748a94a1fa7da42fa3bbc6530d821ada387caff210e2b0a1edc0010e1e01bc01885d50a820f6a387c06f06da00c44f5870f08a213e2387c03100de0db44f5845100620db4037870f0eee05f400093af00620db4037870f0eee3c2439b879313d604ac61184b90b5e00043db89b112ea287c5268c731356237452293250cfa170c2ef86fb0c56057415087b3066629a461587a32b7a0fec1ec4a69967a3c745994a4d95d62bb43238c2a948b1b8c2ea4a1f961e30fc586477780621dda4f5c01729691c3e9458725056210843878b7913d63c4474949eb889a524c00d8e9284d704ac637406f96d636a4018800104d601bc3bbc36d136d09ae0188f5304d5182e68f8c6a84d700c41b6800104d613e482393a308a254e227cc819253a2052135cb6b006236a41b684f915ce26dc0be87b71356338c305865504d6383482b8ad28c17000427c8b0900621e4c58f836d136e2c743db89b319ae26c44ba93e508a2206439b8da902fa2b9c58d93850482182ca138397071e042c08f8aa51d122b4c66983b11579182e58d864700022c243c98b1f0cc238dc8128ad289f300c46d4836d09f200044db817d275d13e66d484f90e6e00c41b689b70f261edc4d589b1135226d462189931946212450f8625194a27ac2198777101611448cf926d25f629c489e860b0be20e7c20185f524461e024f5c0310f261edc4d58c43143e329431289b118e6338c6d48a45208e27ac526956493d70db4756801704de0064af083970046375c4f54a4580620db44db8a71208e2914526c66325e929163c98b3d1ea238dc5768a872b222b646a9918b076e2aaa50fc00100620db44db87b7136225d46d484f90e6e569c58644f980620db44db817d0f26000440c90470eee)) (q (ReplayFast.packedGroup 6 0xea401b93f90f7e26a461786911d5a09bc05287d10fae1f644d3895f12c20d1c12e93e5072e4c244f58ef30c02201439b873916d21c5ca6c888d0a02174c1e2939307ea053c0a682b12741097600c801b002e164c020913304aa443c01b93f9014a0ea43df87d912c20d1c3eb895f0fa2269c4d48c2f1d5a09bc319860d100a1ce45b483970e2e4cdc3f740a584aa443c0209133075200dc9fc87bf135230bc7a840379d5a00045408255221e0104899801b0032005c052898707c61ef44d5825d0ada4f942b389af008e1a4491f860100c24b2c4d085730aea336c4a780371ab6178c2f38b6914b2284c4d386ff11f50f8e020913304aa0ea4887425d84ba006c00c8017014a261c323800115020f8c4df8a0312861f6c5de43e3a43e01048998255221e395c4da88490d220cfc00c80411d5a4c241d992cb04de0e5c2198255221e44cc1d483e316d256946c243e3808244cc12a910f1d5a0064137833f072e4c2421983b327ba4b2a198c71d0caa42c2052c0190036005c05289af00024c9a052c0a504bb20d471940a58036005c00c83e31951010600c801b002e011c13780412bc20cc4538893f148a09740c593f90036006400b8a0304aa443c3dd89b5109226ac67192a111ba0d440008a8104ce00dc34880a50ada3a0c4b096250fb60fec8a9894306be02f441540a584ba0954887893f0f7626d442489b312b2006400d8017014a26bc522818b27f2011c75693e5247e01844d08601259607848c6940717d625845e789a68b2f33a472043318d8a165a12ec26704aa3e0c8874041948a062c9fc80011502099c12a910f0036006400b80411c661edc12e89b5109226ac6718c850fa6253c4778037073e280c950840f16c6579c2f6835d25a6216410b90411285010612a910f0cca006400d8017008209bc4be87b7136a21243c383511d321fbca188331052e3a4c522818b27f2006c00c8017231a2ef2198c2df06613a6600d8019002e1e1c12a910f06a225f43db89b510921994522804104de0fe49bc911b1d320a5a3c3c255221e006400b801b0f6e26d442480a5135e0f8c0208ead137e3e441fc8f9d25960ef407f878702a13e7612a910f148a4c827c8c9bf243e1fba74ccf571d270edc965497d83163cd49fc40a583164fe40008a810ace09548878a4504ce006c00c8017006e3ab41378e8312c2097462887db073e280c1fd87bb135626d46718943109258941af92a1014a037c4be4a45948a38cc0c593f9106b000441a4a4583164fe47418a44979f4e2c5b44a4584aa10cc0c593f904ce443c756801b003209bc00b8961072a09741cb83b714060fec5224bbd9d062582522c3e328b925f64158a7089e715b430b8ff309e6166a49fc26704b924661cf915a88b310cc21c8e9912c1062e12a910f0f6e246400b801900361f5c4af84590fee26a461782550fe62914aa2897d136a21244d989590e6e011c137834721de29c40c5873916d21c5c49f8399076e4b2c0f0846d00e2190a48cc9a9185e1fcc48c8a4588b226a461787f5148925f64d48c2f1c661f444be8a458ff63d424bec7d1135230bc3f989199d5a09bcaa2936110011166410885f13aa333c22c485f8fe63ab4137954526c22012410c01b0032005c300860d1d25165e32986ba88b309543db910e83af1f6c0b081d7086e18640878a4510bd032619a856d02c6043406d91e7019223521f6c9ef0c2e40da12ac9a108b24f9400c801700360fb4011825514e220849fc860d0e72165c65787a3179d208600c801700360fb4011825514e2156c22c863327ca00045408dd11282264c52c89a710363a943f487371231095600c801700361164410897d0cb60952410c0a510424fe2052c01b0149208600c801b002e20844d7845927ca0fb4011917d177a35fc32d89a707c61eca5dec019002e006c1f690430045208600c801700360fb4011845927ca15e42f0895f000252449fc89610c1a45f43ec90430ff91166756826f17be26fc41085b92596006400d8017100626bc22c893f072a0d1c2198fa312c1116641085b92596006400d8017100626bc756826f17be26fc07283ed004626842ad894f11de0ee489981e1064a012c22c88851106264c63988f512aa35d484384ed13a24eac321851905a20bf420691f090430064a5d43ed802e006400d8bbd100618cc68b8f912596078400b801900362ef440193e51d5a09bc5ef89bf073a4fe41f683b910423e744d383e31f8d3e763e88f9c90430fb41dc93f91f224b2c0f08ead04de2f7c4df839d0036006400b88210f8a38cc77987d127ca3e760478961068e0e5c2198d0b2072501a5dec01b0032005c4d78bbd104252825dec0190036005c4d78fbf1d5a09bc0238f9d0d8e50043d88bbd1f8f0e5c97884529f3b030454080190036005c7ce89ae9f7f006c00c80170002207c5408f9d8bd611e44d34f918036006400b83bb07da000440f8a81201617844d743ed8036006400b893f068e0fb27c1c39f04b93d4e03b82b126853d4600d8019002e200468586011d273a4c9f24d158f9a34543e7455f867e4d3a291c5230abe4fba7a7c5ab039e51927a6c3c1067e37dc82681c30f0d3cb62ad8d5b2142247c747884913224eac3fd90869e471b2c19f8cfb27fa562a78ecb5509aa096c362865328f21cd492d94bd06923bac92a961a9e2b) (ReplayFast.packedGroup 6 0x236c947514f878636ca89ec44d002d43763668ea29c570e6c5b2840f1c56271a790cf2115653fd67fa95bb15393fd61ce83a715691aae90983f68b4f18b486e43318eca1d9c00b40418ab60c94843899107963a3c0204201a0e24da432a871d04021b0c2d380c12b9e40cc40d87c10d561c7432a867d0662475c37a46ab8b5a16c40e786ab0c6e150c37a45a7840232a497986c3095639ec0698349100508068388e0d1fea420c2da8ca90402169c2c550838caa1c743448e0d275e533c12e9082a0e31b448388ff58cae1c747068689095212147fa5071a0e2094c04c834b195141c6368841726d20ee4029829d27b60c14838925b01310c2e32d830b22d20f6cac050678cb601d43af8e7903a218cc8338c6ca26712fc27350eb80aa2ada481c3351205399e2618e6718693dce1c8838f1ee600741324c4f874e012c24f8c4f19ae2fd42c190eb19864fd2887c60716154366592856d1661432e57e8acf15c62ae47f08afea177282c676918ea16710e457440d781ae0262858c81303a220423aec0170c661d745e1412595ea0cd45704043824a010a29fc3bf06e90cbe29f832f0d1533d63db8cf517d5402680492cca14b193c4a181f70d3d417e5778aeb15c63cb455b505796922bbc5958b1f2087185c7db5013886a10dc1fe93e09fa70d0c8094ebd9cde39f475e80169dd32b4c7e9860d136f000457042df8ca60efc11a89b7053e0b7c11a8ee8a07f008432c94f0a06f549ca3f92449b2b074431947a18da23652197c7a105b60cba818c32f0f350d161a18345013140a63b789a5241d2dae07d83b306e903d607a80988e671ccc5b550258a9618ca11bc23706e54066306810b16e1404e1a08345260a121404c4ff78caa1c548184ff58caa549c9c991549beb421c4e78e4c9ae71b2c20b434f869e0262630c25b0d923bb49dd81cd1c2a4fc49ea865f0d7a04a408d93d300a64d4c11e829a8cff0edca07432b8042197c9d242b5825e014c6fa8b4f0bf217dc7d081e1081e15e436983b90f9e04542da8b07073a1dbc1a88c611fea19fc46988cd19c625d465188f308de0c5c14e88b304822d0c6b984c30f52166c35086010e6e0ad4195467f84222f6c1b28af501b239d433f858e9feb3b341dc86d323d20a7c14d83170f1e0904237868b11ea19144b98d7298c3078420783b9152e297c5108b3b18c247a414f829b16860c5c12084c308de590445f4c6183c2103c13383510422478c47a8f570866354c11e82bd18c13fc65598b071692156c029839d199e2acc71a8b4d1d1e234457a8407066a2f6c1af821101b2163c24884e7098647a45a14feba48a151437b4fe98caa28e46549055069e3f76255809881db04f409f80bb01d93f5ea3c86bb274a52dc9e847518ea21d4c00b4bb19d860d844f48365067210349184a719c6a26ac6718c4301ca0e943828fd713c22ec43d68a709faf03941d289e90cd6025c1b28199246114ae39d852b0ef13f26417849710ad3f1e1a083f49f7f0d045cb962c9f3b150437e4f91888a4a5a7c1c4d72a2a47d21f4c0a107d13d461928e9f0dfe01020ffc1ff1e9f38ec58b41ff964a2c1c5a4855b078616ec3e781ff1676161c5a18647098612442738917122a336c65195d7140e2cc27a4cb67277509a625a870504d13ce65808b0515fa138457f4f1d8866522a783c4bd25013bce2198f589d731ce49194c4d8c5e005a5d3cacf17762b4a07bc0f70131278e30989e28f8f411c5d380988aef1384a3688be82873dd404c40cb9e0e2d02017d27d067e313401793090286032caa393292b5a12ac346402f8ca616643458525005d0b662dc87c70b6a1b0c54a868505b114ce15c8576856b1954299871524c21bd437b8017174e0ad2756c745087e1ffa74cc64d20bd3a4e9ed809f14613a1e2d88f4f0b5939065598aa707da2a925dec65b01461d84743451f8cb6147c9318bbc9c674b6c5064d3f8ec233a63b180169963502c35f809d05212f3e2e185ae92c33ed43fe409d83a23ae204dc56d12c1026604c809d0136005a5dec6e30d6d05b60b685dc96d317ac58b4a718332511a52cc25b0d92280a3accb130bd62cb23abc7590eae005a522c617165d284e28386230ba9280e32d91dc93d7000458c49bf8cb63ce24d7c2931655269e95388189343546ca2f85dc930f0ecc826497da5b22fb44f749618c2e34fc96c495f842e00244f4835d032a3faa4a7ca7d0df924fe39a8f1d04b62d545e281cd07261354a1348ef800223bc37b86f524e201ec93148ef80021c7c390926324e21bf242fc7fd05fa200241ac6cb011d208664a8c731b6a3d2427547878ee611ba2e9c451002d07e61a883fb06ba07e48599228826f04dc55f41f983f22c3222ccb0f0bc22ca206ac07b01a90f8e658895085c7178458b425d80da0d0420f888d04ba0ed41ba810507ea1ba473a426f876a0dd212ec88d083e0ed412cc72305c5053e5558b3d1b0e2bfa052c5870b1614946ea406d8682107c1e0837501f6011e5b6888c808301b47fa90a0806f42947a68a65051a3db200cc6071f6d005e02093f90032006c00b8047006e0964538404184aa443c0209133075202944d48c2f029e208442f414f8032006c00b803714e209bc023873721dd029612a87bb221d00de00d8019002e3ab4137803727f2116400d80170032095488780412266))) (q (q (ReplayFast.packedGroup 6 0x409caba4d29887a488a5f0c01115592a1626f871d00d62dda50dca1b1645200e035871d1bad137e38e806b09be375a390c1e11561137e32a84df0f6616d41a4834b0b0e12ac40144df9a0e573c39086551cea1ecc8b7834b013212ac82a87c117c21d9437184df15092f865f088130a0a506a683c6550f6645bc2c3834b1fb9324e61a8afa94372d1c5a08b2f15922c146ac8ab0828739440a146818b6a41ac3408586935b37fc5a0406bab9e01aa48ed2692a6d09565a7965f1a0d01ae375865500d63dbc0c5d18722de0262035c71d0316586438e86eb2a6e000402a871d0dd6000438a806b123a195439086c3129e055412a8a1b0b7e1ecc31389ac943720945fc491d923a1c743758a1a929f141c3b0894f28f1286e0009642923b062c03580010e3a1bac1568721123a2d3c5a58b15280a05544f18a1b04a9278e2838bbc923b1c7400087150be62c4c412914e83171c7448e80010e3a01ac37582ad0e421c7c32a89e3169e2c54a4292e116aa344c97585490316567450dcb550972096c1db893f16462934219867e93c71c7437f86eb1c7e34a20b8d4791d2501ae000871d0e2a1bac86686ff004601acac48171055a1bfc60991ce82e32d3c3db89a9185e25ea035c001055a01ac0b88b4f1682278c9aa85b70511278e3da8001169e0ab4a7f94cc82e300040b88af515da1ce44f1933f241e18ec67049e380024d542db902682e3000450d8ae115b228cc4fa8a6b0f6e37fc4d589a90c22321461791a913c501ae5a38f7715dd008e00087150dd619540b88b4500d63dbc8bd9187004505c638e90cd02e2324c00093550b7616dc5818b4b169a2cfc6a38b2082e305c438e8c93818258620bbcde11aa602620b8c0010e3a1c5437590cd0dfe3dbc0b88f7d02ee16d449c919c82ef00046498b41168605dca3894d71a91324e0008c9329822bd45a78b2515c21ab47f889c6992700041568289201a409a144c73928ea0a220b8c6eb1ede000438e80a31f76136c6498f7f02e11e7e5a794751682597c144cb23160a1e7c14441718dd63dbc0b890cca04f2bd45718d4715cd324e2da8c931d81403639c900d13a6275c64289930d5a35dc567500d8ffa18040b8c5d902e245ec04c4fbb8dfe3df65a58b4d15e22cfc39c8fba9eef286c56d42ad855a3ddc5794f6f8a1212aca064f5b852a4fdc5e546eb8dd64332701c34f19511bae0b9922f02e60d1c7c88017088e0fdc375816c9b53141c88a4c918aca32d21a7c34d069d15de2c986030aee51ba342d16b262901b63d8839304124c22008c01100da0304868410782460eec7b692571e9a041a33ccb470fa64c642bbc001165501b60368c90823739d4577406d8aee2d1c64c85bb07761f3c08d86850b4a2b6c3688b49011e01b457745a581fe3772036c0110b760eec3e7811b0da201b22bbc0110b760eec3e7811b2b8a2cac33c8b3d0aee2c7c8058b011036374469e89d51cea415a08dc0110aee2c7c2dd83bb0f9e402c5808b3d166a1b6408d864710360a14a378b4915b616945958fe70fce05022d2cb3d0ada1f5c6a08e67278210cc1208c7d15dd046e5a38c99002216ec1dd87cf16922d1c84a8b350aee2c7c2d28e75023515de0918e7a823715dc3008617023516967ad80f30b1515de5808b3d09862bbc21c85772b322caa2bbc56d0c8e4b6418d89d5066634f44b985a51efa15da4b4d0b513a924c62dd87ce85274254149458382822954932429394aa499437a411b82fa2caa074c12307760d1c7b6815680db0d1c036801d02364c22036c3471eb61eca008c06d028a16ec2d5829328de00444988c2f16923edc8138aee80db16ac149946f002224c46178b4916223edc5779491201900464b4801105263dbc3e080e9166a20948ec8adb00da4eba074c0111ede1f042d5896923b251f4588829328de2c045a48b1f025e127c6d48583165617d4a488aef0cb61f6421c8fb7149a275425c8d3d0d6e1aec6af91170ec203a4701886f034e44827b7c5ab12d24764a3e8b1115b62c041e08fff25062cd47b6849f0b060acc06c81c100ee109c7b751d99a5e2b6a4b4c969166a46bc86886c300220a4ca4893af104946be2dd934692d30d441498b4912d22c442dd81452aea409e1dd83471eda055c08d93d51ce9055e1c8815902ae46bc07e81e49fcf16ec2c580fd242925a67f385ab163e15942bc835105262d240978a53142a160c06f946f0bc22caca488aef0fb20cd4aa784391f6e29344ea89d3160212ec69e91f711ba357c41b83d50362409a008c01120160aca008d26d229e402c5888293169255d4008900c85270a4c0008b2b1b5225a2658c6c31fdd32660008bc58bca2caa149c0011656206c14945ab877616e482d8b5709ae16ac0e88bc50f6232622d5cde10b552f162dc8b5709ae416c0e88c99178a0d241a58cb08b57502c2d58eeaa3af0744a734121818204845098155002d46e608191b8a38359346854c3d8b6a30f28dcc82520d5446688c8674a3170514195d18500a616d4365832a99a71b2c1dc918a828b16ec66941218b7204840a2519b8d960ee45078053231747a48c588b286570ee412d91e911660cac8c5c2db0479407680e8aca9e5b127c796518587724a0a8bec25b0d793e267c485d49ee313547b8517583460b841b8842891b746f461b4011a92200443f685bb2726) (ReplayFast.packedGroup 6 0x127c2bc876f0cda3a8486387a915da084407d802105863dd428490470e4a12dc5de91730c661354a7040fb868a15e4259926d00022bd45718aeb093e0dec5b687e706f2036407d89e1153e2bc4a3b905e840f15e4060865b15c62bac24f89f9146e2b343c686ff0e4a42643368ab718ea1b2c0aa894f25f61ecc8b982070a1202e23c6c2c30af2030422bc65b03150d9e5718a6f13f2156c574800115ea215c4278ca115e62bac24f85790ede28dc1a187b720fa26c44d489e118e630bc651836709de2f5c33686ff058612cc1bd8acd043a5564026437bac0246ec2808f8886db0d141bc43678c8e19243d18ca1121a31d472992730176357c267421b8e0a086c863434395d62b8c3258bd7042a2adc10b8acd0af21dbc24f866d1ec62bcc3db89b112ea07b41bd8af505562bb41a189b510921bfc1b3836c86f700047e643678ede15e457187b7135230bc4d8897515d6127c4fc8a6f146e0dec3d287a90ace15ac1b38bd715d22bb40008af51d7637fc39c82ab0ffe07b417c8f0686f72b8c54f87b7136226cc3da8aeb093e27e45378a372aa2278406c837b17ae19b4af582110dfe1c14b00885d11420eac3c68aed189e115a3c6c07b06a2196c3c6822103d64c143d984ff06891e363b7826700961b7c410437b953e2b8c575849f13c2037406c95510ede15e43da89f914de28dc32286490c8e31d45768e4f218e08441bd91b30a1a2e4422bd489156d0dee3f7837b06f212dc1a284d529c21b8c6de436d953e15e4a3d89e101ba0364aa896010fde14341fc836d17ae0844a44436d953e0eac4fc8a6f146e31d465083230f190d0e5728ae30f6e26ac66d826706a21dbc1b68c43190a115c579865b15d62b94571836d06ce0d0c93643678cb62bac57287a90ace1ecc3368ae9068a1bfc161434393c203641a18211218e1bfc3d983670fdd0d0e1de8d8906f60d0c1a287e72366109427f930488af2bac4fc8a6f0bf63d8c33690c72486262432582cd032a554a1b6c491093e0db2123c00115d62bbc13383251e0a2594566824715e63d8c52e963d1df226441fc8e97199e32ec72b82111af22bc2123cacd067e2bbc19282670fe627e45378a370fbe206c5788e570752513c4d889b3136a0904123899319ae2124b1f877d213a1c142a9894d11d210cc22b88e5071e0e5c0ca83b3021604e454f496595de099c57589651ec62bcc40d8af11cae26c489ac9931dfd3c163f98aef15d6191c5378a370e761cf47828af11cae26d442488e907f244d42078d631aca2bca89acaef0e761cf47828aeb0c8e2b3451b8a6f15de1fcc5788e57136a212447483f907521cdc41491351aca363289ac33f146e29bc3f98e57136a212447483f91366256466b83a900022ba44fc821104360dcc1bc83b301b22a7c9ee81e1086604e440c81b70c0221842f3916b194123a61d48325209e11bc0d688e89e0b099c000869115d6206c5798a5d1c5658b4566496195de1ce455b832513f228dc2e2896113aa275c4ed897313262124af6963f0efa179c9d587051e094486af295a8a1a31c14205821f23fd3b7e21e8edea19b1d04aee50b583c2339a736c6010c1a418457342d1874639b41b0836524621eac1688d62a0af0e8c84c867120e60b4496950278672037c1b042518f4a1ea43d682509f933adc337866d042e3f22806c0990b1d3fc60e793f29fbb010c0b480d69f7716d43194f919036204a7bec6471ccd3dde2ad8b469d5b578c9204cbfa15a32fa134c06704d1121e3ea848683ff4da40ff41078b56041a14cc647053124763ef891c85130a245a74bcd80022f32717c0f9226914ae323852a96e318345b8449b8ea6126a6e7c0012661366e07c951c860f1f647564301860e0c0263fc34918fd2dae19f8b6a937f1d344df49879c5e0d3a1a5c3471f21060e19f898682ff1d7c6e740f9869205fa04cc0f9013105be0b7809882d305a404c417582ea0262094c129013103be077809881e703cc04c40f181e202620bdc17b0131033e067809881a7034c04c40cd819a02620bfc34b013102e605c8098803f007c0bf401d803a060a54dc01d02fd04b600e812c91df2b0c5558aff1a462cf238fcaad153640bc54f45e98e3a1c7c0358b2f162a17a438e8715045a2d2c5a087b7135230bc4d8899300d643340c286ff11de08b47bb87150e3a20a475e4d29973a2bca477cb47165e2a4c52d8a1d26462d3cb2f8255177234a43bd471f8e3a1c541168b4b1eee2d1c03586ff0e3e16dc558872110522c141d5855b0f7e26c44d489b3132630bc4ac8d771b36032a38fcf7700d61c7c38e87150dfe19542c384ab1efa1ecc5e68e0309b62f044774f7d960a2d1c5a0965f0196273c6bb48ef91de18b49ec4f279e4e35da477c06b0e3e195493188ef04161bf27bbc22d0e3a01ac4018b2f164615b45a587b71edf26a4651950e9d27028c04f86330a05200e5978603164508b66078802819708b40654c0f89be303c728c5b51935303e26f80b50caa39d4ae7806b0e3a1c5437f89af0dae303c2b686031ca237842f28b049ca3255469e8e3f8bca543a607ca0914fe2cbc5238afb154e303c0f092c49bc3180c2ad86430bca1c82542cb2b16622ca457d8d471631286e56a808f15d11a063fe8fb72995137e38a871d09be200c542806b2b9e19544128e7520161a0450d80552b92)) (q (ReplayFast.packedGroup 6 0x11436380fb15ca056c2da85ab233a24e41318a0282b703140908aef0d8e056c9b48af30bca0564574415b8cb60312090c0fb15ca03140ad8af5094a04842fb85e315e62ba432d82390e4a45bc35489e3208e1424acc91731f7508e6062815b15ea129409085e315d2196c11c44a5818a06142fc85e715e62ba432d8b6d04731ecc16180f882b7031407d8ae500022ba42f28af310361fa43f693b720cd05660c590470a1254548b9863282432b8c07d8ae5018a156c090815902b605142dd84a51966031477f865b0ab62adc74f86ff0e821cdc4fc8a6f146e253c5af8aeb10ae1b0c7ff8e5d0d160af41e081fd047112963b780c501f62b940ad814502b2156c55b8e9f0dfe0c942dd81210fe627e45378a3712ba21241dd900b1ffe2094575894f0fde10f40ed83f908d5056e0ac80fb15ca04843b780c5153e014c0ad86cb07720d6e0aa899c82b7156c4fc8a6f146e2adc77f8e9f00961d040ad895d123e32cc276894f1dce12920adc3a700960c940f088891062212409f8d2313a23a441ad87e311c9056607d8ae50242156c4fc8a6f146e26444cb8e97079623447478d3d12b232cc9118159153e078432186010c1a2b9c97991f5092243220acc0fb15ca03140a285bb156e3db41dd85ab1cda3ffc573864315d60754704815b02b22b347b280d902160e6c13f930f09c6168a090c73f02423bfc4c6899712b203144f8911115ce07842d58a9e824318442ad87f30ede0314365814523722a7c57381e113e24d9207dc0c513f229bc51b85790bc217c42fa85f32a6e2ba49b4800115de2bd4571855b11262bac07d896312d6336c74b8959131e25845738cb3129e444439f81e11dfe048454f4cb38c263ac24a7c55b244631243bf8741129d2586651855b0c1a27c48548c370c86289c3a081db129f218472748938d864eba410c3450f65187e1d3804b0ca63254410903d1a450d9e30f8cb2818b03146de41078b72041a123c4ab03150316062833f11250316062824706ce175e2da917b0b0e12ac6f5436795de2b8c4b08ab7018a2bb45738367129e2bd21b3c00115d2356454f85d72015091e5668ae312c22adc9b48af318263aec2dd85b5153e2b9c2f2824706cd3aee9b48af318262b3406286cd12c22adc1cd8aed15c627e45378a371d461f3c57a83bb153e012c0f086551d7607ac1238ae70b0e39ec248810b027a2204442888319c631cc8ad936d266a330c21e843b16c1091e0f08aed073627e45378a370986183491b89c112a223c42fc85f724fe11a421e82469d772b8c4b08ab700962bb406289f914de28dc82a8491095637ac57384c30c1a4cf42754deb825239ea4b0c0c50da2224c3d880f9095608b43444893995203122afc55f2c5249f420dc6570131091e1ce8f61280e3a4421d8b7e818b2bb45758dbd018a000457482470836175e40d8c2288372b8c1dc800115d2191c92587cd153e16d4573856d0c06374473589450e6e21242f2881315e610cc3f6926d07f23d5c5664247818a0004574824726d2308a123cab7018a00045748dbd15da2bbc57186d9048e1f2483585bb15ce356454f40c58bae2b9c20d93690aae2bcc5768af51b7a2bac32389f914de28dc4b085bb153e2b8c029860d098635f47468745189e34f44b9859b0b46423445f80c50216043c1208db117be2adc56686d30772224a627c9c72be627548e0496188364da44b0841b26d237ac6274df79a8247cc7be4deb84ce106c5768dbd15ea175c57393690aae2bcc6f58d2f076a0cfc60695b71efe3b4c7b94deb95d62d7413389f914de28dc5668f6518261e341cd870b188a23449768deb06c9311630689d50bf2311476f885f16fd175e20d93690bae313a4b0cab711d30ee468a45d79b7a16d42eb85092b31175e6de916f0b6a366c0948bd30c46136a20dcaf51b7a2bb4575864715de564c579841b15d2175c57381030b6a4bccb16959909223d9428486711b36258c25c8bd91d75175e5768aeb227e2b8a20dcaf50fae181c5768aef0e721ff44ea89732b262bcc6de8aeb0bae2a7c4b081030835175e5758aef15da564c5798af50c0e1f5c39c87fd13aa25cc4eb89930bce3aec25c909d1a7a36f44fc8a6f146e23a455b963f064a57b487b8ded0e0a1df45738fa510b24b3410c85d69b7b03047e74cbb83aa37da627cae9184717945794bbd8da21a2a474caf5177a2ba4576936911d2275469e8c2320e22b9c6e88ae298472bb457a8bbd15d24da447489d512e62bbc39c8c23020617845724c2388362bb25dec3c3000203042dd8d15131316ec9aa8fe70b0e162cacc8b6d22ea0504706909492cb34bc060494f80462ba45768aef0e7223a489a89d680471ed4011894d8586243607c8ca891d33ed430386808f1b53445b14251842e09444b7455795e60ab40008a5c896f1e8caf5436798462bd2103c537040d0d0e2ad8d770efe48b4103c2f110c103ee5748af315c62bac4fc8a6f01f62b341a18af106ce431c10f85f1040e4b5a1b3caeb13f229bc2fa82071c9d0d0e5718aeb093e27e45378a3706860d9c3d4907d0cda17d4727436795c61edc4d88c7301f62b34575849f13f228dcaa889e12ab2037c25b90990cda431c63a821f109a0d9c026855709dd12de57587030e0a0d9a07dcae915e615e43b780fb0dfe0b0c259837a81f72bcc5748ae315d6) (q (ReplayFast.packedGroup 6 0x336c5a48a971442297c8688b730be2328463a92509c77209c9e14baf8f620ccc5d74df98bea16048f28b7298831c046d64b8f8a021c8cad7416d834605b428480d68b1b03cc2c64b518042198c2a242d58caa4a5416a818a94a357b43a2843b16a1277e3038b2a91ab1954706871d138a1a241bdcfeb0df5086e2238016835f235457095cf035e2d3c46a8ae104362acc59d90e106f601145a487011f290dee46a962d15c106be46a8ae104362acc58381af15964da45a489df1676356c7d8837b24a63d3a1bdcb0715962d2459d8d5b0c023e542ea86ff212a0dea4efc8d52b9e2b8246ac21b035e0d4446a94a71f964384a488b8e91ab235432a83511bf12356565821b15660e84583804b035e2c9454b8a2114be2cec10e8e3b169e277c528896b116a235401a827b211609046208de916861b1c5014c418e161c3442c840f23ce4ab44194a51925e2c1c0d78b251596086c5598b3b043a38ec4ef8a5118823ec486c859a98830d4465394c094a312e426194531685277e5a783a100962a5c5108a5f1692156c5288b77018a43f45fa8c4109de13b45a184910972196c4ef91fea1fb1c0410e83a112d6265c46a80350cde426438485f90f56192c24e885906c2036c4194f95960e2b2c916901c9c774da45a48d239a46364e90988b48aff162c2c380fd09672db47ca421ba1fa2c5c71d8b0721fa086c5a4855b035e1cac1dd8acb19a22d3c8418fcb292215fc37f82c3096649622bfcb3b162e3a7c4c8898f0afe364c570525986f65302841c6c3210543f61dd8f6d0b7634bca6083471eea055c51c95d09bf339d4a6041af835e16e46fc8b17126b16ac49a4df9835e15e40834cc3a65a37e20d7ccc3159606bc10dd36921c106be55983a7162e2c1c0258a971442297c5a4855b21c2080459d8b751ab6428448b891f1d1e336c44488311092264410d81af1b6a4eac84382f90a6e3f12661cacb160e2acc0258a971442297c2da92590b6247d4085860103c20e9c92d8881110a220c6718c7312aa49e49b48b4f28a617dc5a18b770bf24bcc760849101b2330c94086cd181a2b84207836526da43f2940d095194e566293ccbeb169149665658b071566012c25c92f30922496473d810b24cf13ac930c91f1112496e0f083a702794966979848308ad0dfe1bf8fd6a4af03cc2c5525585ae1be22a2c6f70df61514285476d9f321db2920c3ef088e111400b523f9aee2d2291dc10f021a2d82916d213132d487e051809f0c66549290ccaf91b0e2a928f4cafb1b0e2a9a6ccd18521ee096c8f485bf0f62051c6cc5213874e012c0f0855b19ae2fd409f91d5214147a68f490f704b60ee445987b1071e0b6c95f520b81320dd28ffc34f0f6547ee0008dd6a3e7206c6eb4bfb97f636d27b8cf7129d9464e8c9801897db3b7c5f693388e130c843848d74a0bb0eec4984d8f99b6310c6c78670837b043c0de49a196022cf459589a1163d3dfe4e489cb132625646ba832103b131b60c78d4a934315b473346e7994e45bc00886e71eea1984823850918da45cc4d08ec10c651b9e07c87b31efe1b9ca8d858f26a212c27bfce8b01f245bc0008b4900224bcc2c7951b0132551c2839575200218cc1dc905c9d17115c8b78001212a12c4a588deb00f63e047bf959a994f0d1c7ba8e8a98f7597c5a043d7994e0f5c2198c7b0f8d3a2e73a916f0f8e05ec1a585dd245e005c8fd8e8a9de31b0c77851eb8b6a375a8edc5b50b72476c8539491018a03048f1d25300a94776a79845709aa277a8edd0a7239e03028ecc74d0ded473e27186a8a3830ee44128db2a3771264338474794b22d221b5c74706d62ea62ec85dd0a86005a3a3c1791751105620a874723f946768488e84901320241bb426d81d600241364dd39d72374c1554ce9852a3e2ca74817919d13c563eb873f0c363382653d5f907ae140438c85dd058605ea646d0550d1a1a240fe87831cb92f8e1a78dbe84df0cfc13748099e2a0d12317c62f191a0404213858f0d0e12ac1b6462f901218bc653841b8cb2106a404c58f0c5f12b4b0045a989561a3a0a9cbe306c9033e2dc8bf91ffe194c2d7862f189a202472e8dbf0b52097c0678152a3372044409844b1899461e02a9491018945f612b93d7060a0a5c118822700fa129c094517b8bde2162434c73d10d144f695c8abca26b0c4ca7150b18e0249a2762d0b11d8a005a73bcf91102a1cdc73b50f78d96344a864c75b227a2052833c60123e918662b68619021e167a798c43d1e61417e34f82fb0d3140f621e935e9fcf0ecc9104fcf91a234f41ae87ad186930860e58c20989b18b46264fcd8b7633c27ddce7501893e266c58129071a197435f4f738d9245f27b1c7b124753c1e3ab82910d793c163138623002d3bfe2da93b09df3207c02a4ee780aa031275dc3b702463d249dd8eb189aa03e2736c621269530c66188c769c1338240e38a9a9c1355540e3801e9b7b02fc80a4d95879a1d0c9484d579c2a0e3a4f8c49f0f5234cc62e821f042e41f428c8ca093c71b146ab493f83e2088249cc743183d187630e843d1001224e33492668d533c8c8cd44e3877224fa252ccff20cd098e035845705aa1a2a11cc5431b2905c69b4825b0e6a0ee4029817082b70ed419f838f17be07349124121839a04b207dc635013103160908aef26d22bcc2f28ae9018a) (ReplayFast.packedGroup 6 0x2f6c1af82cf10ba216465088c110e63334136865523ce423c25684ab026615123e7c0010b962ef446e8ce3190a1f5420383350bca2cb450495fb0bf21ab44ca85190be6215c42e8859118e2304439839f06be09b43dc8ccb2841172e5ff85cb190a1ab43e788dd102e1bfc3ae8bc50e023da244fc2cf113e30923aec81f1a2e1d3c409843303a2521c15086f91fb2150c979875c97ff1f3c09b8fa0902f429c3e7c5cb026e321400087cf102e2ffc59d4817800229640d747cf8b9604dc0008b3b19c6336c20383351686030432388170b0e575c3e748178b9604dc59d8c85102e2ffe6088b48902f16ec55982b5035d172e09b88170b96000406081af0da208b45f2c655048e1a222e5c817000204dc2e587df21c216ec5598001035e0ad48e04931aa2a475a40bc5cb190a1f7c1a886ad0dfe375c2dd8655048e423c34486d11fe9172e09b8c9b035e1f7c0008d071bad0dee150837a890f022c0b3413791ba32143ea83351ec210e437f948727f60a842e588170be6246c09b8b0f0182191c7f18b0a826f205c6718a0b0fe60d441e390eb087223746428f61102e04dc19a84870c024fec0ae922f0b8a1bfca4382a10b96246c0c685191b862ef46718cdb0faa101c1a883c70da62ffc7db89db10921f3c2dd86332902069c3238be51286328406382a48f9f1f3c2c583991e3104de6428f610dfe237421c94870542172c40b891b27f624c43328ce30faa0cd41a883c7026e56442e78fd49263172c4988bff8da63bfa498c5cb0da60cd46428f610dfe237421c94870542205c48d93fb031a14646e187f3177a336c3ea87df06a20f1c7d886d71f6e27544ed8d3d12e6212482e94811a9a130c9ac864720be168c7468be5148e2a9c0878b7e9237196c8ec48178b961dbc64288dd08724fec0c68f610a320cd46e18bbd19c6205c5ff91c6902f172c1a88399073617cc40b8abb1fea2b042dd8dee902f32147b086ff0b9617cc1ce83990ede237421c93fb031a146419a8dc30fbe1b4c48d883912622c346eb88170181246e96a9084902f2d5439a8ef10906408a2e5cc8511ba10e49fd818d1ec21464a4383351b862ef467187d5080e316c01480bd10ba216465088a1118221cc666881712362d942e58eaf073a03ac2f5857d02ce022c54489428b9707bc2e5822292372c445f48be08b97063421c8351078e099caba902f224623c40458741185e059c2e5891a902f32147b0851911ba10e49fd818d066a370c5de84070faa338ca438c5b00522164439885d1142328405e80d90af23b04075839d17b607bc6628223184a1c045298817163d316e1af836307360e7401581ef17c221745b28f94977b338c64287d5080e0cd405580ad0be629dc62d8a8f20a23d8421c8feb0dfe11ac54588f116ca30bc541901d0caa03641af8363073608445de8a66a0a3179474d4feb8be629dc62d8a8f015a02ac67187d5080e1f7c19a87f3087211ac4788c2f1fd6299c80e80d906be0e7453185bb11d140767608d0b14f53fae505839b15062f6c1088ff698b7338c203833518b6036492f4fe38b9e250a62dcc851fc6316c2f28a7e98b717cc53b82c30b1e1244730858b0106020403f805b00ae01641d28a6308ae16dc6a58a7318b659227f1c6ff0d59306e60d95f69cc31ee44d88c732201309633391cc88ef11dc8284b73867e299495d904c93c708c419f837711473dd404c474b8772078c2af80c08d7b05ec1fa445f8dca005a202c1af15960e8c5a64343880a44e2110c7b7184a1dfa0dccb0716e62d345a481b91676088437f865508be2b841a186550dfe1edc4d88c73192a264c2ad8211046a2b2c1d48325210e3d4413b8737156609045bb90e101fe195437a85070b1e2ff4a5b84912b8a2c9427386bd09862d0a22fcb4d0f6e26ac6718b4f073e0d0c1088bdb1cea2bd21a1d29516ed08860dc8b3b169a2dcc3db89ab190a2d3c2f28b3104422b84aa1840f16c63b64108865500d64a52110c1b916762d345b98b490f6e26c44c9901d135632145a785e51662278c9348af5068208d411083bd1b124cac93e865701e108860dc8b3b169a2dcc5a487b71362264c80e8235169e179459889e31aea0c5c0298e6083732d345b98b490f6e26cc4ac89a9194626c463989931356338c642855b169e19942f2870121622cc46ba923f203a50dc57a831d064608842488b75092a12740dc87a30f4a1e9ca25834306461c04a1b855b152e288452f839f081e572c10b85f901b2328442c8591105a21448f380bb156601342db84ed164a14d42cf860f24450d0e1088a9714422b841a08d9f1566078493c85f90c02554c0f587c683732d345b98b490f6e26ac6428b4f0cca156c4d889930e0248fca1b8d75063a0c8c1108b75093a12444d9895919ae2a5c5108a5f16c61f94570845f0332118c65092791a6e163c1a1929b01b206e409c8ab284431c043db89b118e626ac6428cdb09ce19b475086750a6a1e8c325874b16c60884451898a96e7209c9368b729c77192c19d88fc96e72c1c4138e3b15c22d34aa1812516e62c5c57a8b490f7626ac671903316760fec1af80d9136a212420189b118e6264c66d8a9714be163c2ad849109ce1fa437f8ea1285a35dc18e853513093e56450822296e72bd41fd8b4d0f7626ac671835f01be3f8c57a8b4d0f7626ac67190ad1a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x135435f85ad1fe216c2119c23301b202a405587bd135626cc66d8c4319ae04fc53180ff14ee490c53942338cd63982111d22b233d06ce3618a730d8206cc5458a8f0cb602b405480af0f7a26c44c98c9518e6431427782110922222c34741b38d860ea454741af8cb61afc9f98392831b2cac0accf2b163d0556ae880d6810b06e4011c1af004646140aa8023035e021459d86d1181e19543458689045208cc25584ad00fa03dc2c5408582b22d0c0aa8085004606bc13386650c8e063458381b30b0e42542ea85dd2b323e040b98bcb096605ea0d9cb2509862d242ad8a5f152e2cc486c8fb10366374473481db03c2250439e873b14c106360428b49169e1c045a1864702b22c940aa80230b0e1244336896b17ea39545834159968605540428b49004606bc8dc81030da22d3c59d8b070e02191c0ac85870b06575c39b902c82b306bc0aa810316ed055601181af195a3f2a042d36921c24da40d78023010a0f0c68a4085835e2acc04282b515c102160d786d3181a008e0d780850b762acc0ac8ae1056a06bc1dc8023035e055404285bb0d96014c4ce4159835e008c36580850b76014c1df804506b50456368855e804706bc04285bb1566056457082b50b6a15e408a8b07168607840d98ca715ea008c59d818d03ff1804a589000831b191c1fd8b49073a07842618a21152e49e44aa895d1d2e23447478d3d12e646f442484b51a62479c88e908d0e76100c7564159810a16ec55981e116862c1c2bc81150b6a05649b4818d03672cc47d88dd11c2e49e20c6c08502b24da493687c104ba55ac31a833f1eea0264137858f0fce3a2a0acc085169e17945988159104a0cfc473916f1eea1ecc04c95a10b1d056604285bb169e179459881af077e014c369833f0e9634ac6538f750f66026429f858f293636ea042c0850b72438458b81af03fe1b2c32d85e102b22cc2042c5bf035e473c7a7400789121e0c2418e2c800b172c0998005169a001c6718407066a10141af82231596412cafd802b031a2ef4642914b0d59001e2fc8267044600ac5de88dd190a1f5420383350bca1ab41678519107a227c4488943010a001c00481ef1ac1031e71088be810b088c46e948727f607bc2e78006800b17e464286ad0faa101c28c8223059e00ac5de88dd066a20f442e88911182023c133889f128600141628007001207bc1e983d90882059a003c223190a1ab416787d5080e14645de802b10ba230441e889111ba0cd489c80c702ce022c0d98c5a800b1f540028085000e1794534443f985e49ea17ac02b107a216444f88911066250c2b98166858b088c64286ad059e14640158bbd0a8a45ea111cce3066a101c1b18029031a2ef464286ad0a32065c1118665238e17cc6718335080e0d8c3ea88dd190a1ab416283d9017a370c0d981971d5e0bd41d280eb10de333435142f5990a172c19a88dd1b8604cc21c8b4c8447338c19a840706c6065c0148eaf044615f405f82f5073a03aa17acc850faa101c356851902662ef446e833510de21d4666883d132a0b146e18b3b07b211042e781668447338c19a840706c632143ea81970d5a14640148eaf0b962ef44a18223074a036c52b8b3718ea58ea111c7d5066a250c64286ad19c6101c1b181970a32088c0148eaf031a04cc2e58bbd11ba0d4417a8b3714962cec8e382c51b863ef452c83d9166602f4327864d106e20ec4488875118210fc2f580ea85eb32143ea8407032e1ab428c8029177a237419a899512de20f442e889110ea230413691390bd6121a111c18d19c6172c6928b44831b172c5de88dd19c632143ea8407066a1ab46ef8519044615e40c685c50bde0bd47578363005220f442e8875118209b41d28faa85eb063446e8c8502661f546ef86ad0a322ef42f7802b10ba230417a85cf11420cd41a889431b9630920c6c13306a2372c3ac89a3190a1ab438087d51bbe23740c64759990a172c35686ff0e022cb44a68b36844732145de85cb151228640998b130c1622e466687d50bfa2d343ac84070d5a23746718335198a088c1b1857d01be121c4a1843f07a92a263ac8c8502661ab438087d51bbe23744d18c11162e33140c6c223031a50f417a81ef252622f2111c02b190a1ab438087d5080e14646ef8bbd11ba0cd441e885d113e224445088c11286088c17a80c7151130464d1802b190a1ab438087d5080e14646ef8bbd11ba338c19a85fd0c16217466688b911420bd4243835f0746088c0048a8983de55b2243cc850faa17f435688dd066a15f406f894302ce06cc24349a3990a1f5420381330d5a146437f8ddf177a2374671833506a23abc1b18399074a00a40cb8fbd107a217442c889110ea2304136857d01be250c2438433087e297c59882c301f23bb49648b42887f10fc2208a891345121ea4393fb090e2a223accc850faa101c2e581330d5a14646ef8bbd11ba338c19a85c50bd617bc3ac8b17140228fc41e885d10b221d44608cc50a8a3abc1b183a504d9151664287d50bde1ab428c8bbd11ba0cd42a28c1098b7448ca4342f58faa101c19a83d5287a0bd48914c11913e250a5ffcb110e022c325b0c6471635205e52b8a1916c11f3e32a94ea8a8b173c82081ef287904ce2f280010b963eac1cf8c850faa00042fc8a090fbe101c6eb87cf1ed215e435685190dfe2ef446e8ce3066a) (ReplayFast.packedGroup 6 0x9d454987b9135230bc7af8433015a02a44d88c9504fa09044da884914f60f0c53b844304f2298a221ca6506ee29aa13cc0ad015204d454787b91362325413e82411366335c0558279027a03940858a6b067e0e5a1e1c0ad015204d45478233036609d454987b91362325413e8a7b0fa2338430089a9185e3d7c21982411366335c3f9826701564184531813d02160e5c1a3833f00aa29ba0d9c23300fe020402c808300ae016c0d98d4b026a2a3c5458739241a467a13ac135151e2fcc09a8a8f04ea29ac1e180a9026a2a3c19f90c5042202ac1b983790766036466c8a6284eb099c055835104ea26c44da8c951092260c39391e0858b458453b4275826a441a119c135151e0ea43dc8443026a2a3c1d48a9704662a2c1628a9304ce26c44da8c951092260c39382751b09110e54b823315160b14a048a92858b04d454787b7026a2a3c1d482c514d626d442489b319ae26c464a80ad015202ac13e8241067e11b4219838f072e0ecc085899e858b26d44248135151e0e8c1bb42338466414454942338fbe110c1198135151e0ea45f9423394d604d454783a9218a084419f8135151e0ea405480ab0f720b144d983f919ae0de41b980d9076608ca221c135151e0ea403f808100b2016c05680ab015e346c4d889b508ca264c424821d1d3e38a423683fb0e26110c4768980826b06cc09a844194ee03042f08a7e875b04ac73d413594e604d45499369151601fc04080590106015c02d81b31a960eb453f8e9b0e7211046fa8a8314de455432a8b8f27250eb6539807f01020164041805700b606cc6a5813515264da454583ad1a5e298c6ac83a714f6484c47c8ec104ea040490a43ad94d6151453183a10759160e2dd89348a8b29cc03f808100b2020c02b805b0366352c2a28a7b1c6257da2a2ca73015202bc2a2919909d9151605580af18e6255c321853f8c0241821d6ca7300fe020402c808300ae016c0d98d4b026a2a4c9b48a8b015202ac5318d5914f616d42c383ad1cf6247c0858bd0888301fc04080590106015c02d81b31a9604d4549936915161ce48cf898d185e26444b983cb04ce19941558241088229ac1cd8982888309749c18a6f08661f643ff4135888229ec09a8a8b00fe020402c808300ae016c0d98d4b14e6351c828444188823a3c09a8a8b00fe020402c808300ae016c0d98d4b015202bc2438a970fa21ce48cf898d185e29cc3fe85e509da180453f84b923ea0302243c7f320a1110609a8a8b00fe020402c808300ae016c0d98d4b015a02bc4c8877d0e7241421d6cf0322010dde2078e28826b06cc1d68a6b026a0e9c5318d2f14ee03042f58a7e826b0eb453581b304ce04d4714960707f210042198a6f068235e49c181fd04ca028c1849240826b0eb409a88f4805f0ed40178c0c826b3a3c1e5888314d601fc04080590106015c02d81b31a9602b405480ab218a09f41088241067e0ed45ef83770216036409a8a6314ca4efa1d6c26706a20e6c2078e2911ea0f2c4c1840f073638a447a83cb1fee08448624279875a33ac05480ab075a04fa13ac3f91c5108ce09f8a6284472a5c7e1860d23b629ea0d9c1b30cb609d454783a904462a0c1198a8b0e2a427c1088464846702b405784650f7208444d8868b1326222a111c275151e088c54980ad015e395c4d889930466472c5454233846609d611182751526196c0568083010201fc02d8057015e01640228a8b04f23aa4380877f131e32148588e1d14dd09e6ae7827584ea2a2c5358223152602b4055840f07361104237427584ea09e484b8a8284f329ac1118a930366280c1208279081e325447b839b1c5109e610e80ad015209e213ac267138a08441118a9314d606cc32d80ad015202ac207839b090e11bc54788f511e60f2c46885cb04ea0d74537824106661ae4a3c86bb24823b6c35544b38e2a246a243c3a308cb1ee460c90c48447088c541865b03661c7434484650e663f4c6df446584ce06cc1118a83080a40cc32d871d1c1a23544e280010dee1d344134405880a196c38e86891c1a0974ab59036880b1c7470688d5138a2de448642238cb610141cd8222880b119454784051516121c2208e2907f212ca220c1b30cb602b405488f511ee0f2c4c98440896702b405787ef0dfe1dfc4c883cb1c364312243c4051516199413380ad015e260c64a83cb11ee264471491790efd11962028a8b0366196c05680a907521ee44d88993192a11068cf8a2504f910169b48233951e0ea40d980ad01521ee44d88c9504fa090450141b38cb606cc111ce3714d506ce1cd8233151e1b1c545805900b601fc040808300ae06cc7548267015a02ac1118a6b130622bc45a8c950796338c4ac88f7132211045498a0b14de10149e1422384662a3c3638a8b00b2016c03f80810106015c0d98ea9015a02a40578223048209f445a8c950796256447b899108ca472c5494465815a02ac9368405903611b48cf8fc30ff6008a111c233151e29cc3638a8b0cb602a40578405116a0f2c5fa899109da12e4111440584662a3c53990c504221012220c0ad015e472a202c0ad015202ac057833f1af24e0c1da8bdf07f210cc0e681af097213b448f884908c908ce02c805b00fe0204041805703663aa413387b9136232544c190c504220cfc1e1823306f10f0e1fc82c58f72332c71442b58cb6)) (q (ReplayFast.packedGroup 6 0x28ea16cc9791062110c521827d07ae1a4401e80390d5a28cc3d08a2f05b209ec10886b99bca0ed46408a9485b30f5c2218a4304fa1e841cc87cb05b21f32356c97912ee335c3568a3f04fa0f5c2218a43007200ec6638b83145628bc07295c08d5b20c413e83d70886290c01e803920d6320436686d10732294c6da8a2e8c733b1c6264233807200ec0f0823284fb295c13e8a5f0886290c1eb8ebc84fb09f451d83d7007a00e401f87b7136231cc4ba84ed1fb622fc350854f14a6292c39b87150d9e1e5a13ec27d145d12161db8c7e84fb0ea41eb803d007200fc3de89b1192a31cc4ba827d0d5a22fc350831714a6292c39b87150f3a28ec2a784ec87af0f5c52584852b9e28ca1ebc3d714ae00f401f8638890b121452f83d714ae1a4401e803f073e3b243dc8a4b135626c44ba95e30d42191439b87b319c60d1c07c8a3702660fec2f48b59175d1ab601e803f2251121e3db8a56890b1fcc1eb8827007e00f452b839f1d92292c411872706a21eec4d58ce30caa121402a8e75146d1216367868b042239d46928a3687af110c521803d007200fc2428a4b090e297c1eb86ad14a613841558a5b12ee25e45fa883128a228bc0818a3f1ca628ea356c3d7090e1214525936914b6110c521803d007200fc45f8979106251448ed88e9145d0f5e2438485149600f401f8a330d5a294c45f936914b6297c2218a430d2225d44eb83d7146e3edc00c8601148e476cadb8c0c87af0d049b48a5b0fa2110c5218a390f6619841eb8a470c0e20042198129192d1ab62438a5f090a292c01e84e10e720aac52d897504ba275c7268a368d5725cc45f46a3970e0ae491a45638a8e203426d4485890a297c243c0011036121c52344858d561a8c51987f3145e1a441cd86ad14a61b3402a80c5045a158c7fb89c50caa1bec2428e028d5b00f401c803f0e721a845df8db48d5700f401f86ab14b64da440d825d14a6297c51b87391c263932355c44314861a442f285f3148e28fc5c68443148616d460646a38886290c7288a3f20e215162f98a5a88cb00042f28a468887110c5238465090f179452d446586ee295c232936914a6110c523856d0b2600ec01f881b14be3ec44b48eb888cb110c523856d007a00ec01f90331496191c90e437786ee110e01d803f0002297c2218a570c1a3b82221c00114be18342218d3d13aa3edc65380c48887000452f860d007600fc2d144418b2618a21e1d451145d0dde523856d1a062e021adc5e116110c2e1f4845306260c2a13cca5d0fb62cba111c7a30fa61a64594416b889a0fc47888f7502e904d615c82b102ea05ac27f807c815f028492040ad872e0e441db89f281572cac9b48b2c8153291459140838cb61d7c87b4081989a50ca03fc3471b6d016e02b802722c6014202cc057004e00e45bf405780ae016453d85451f86255474795f680b302b4547813514ce0ee40568a8f026a299c02c81030b6a2a4c2438d1480b3015c0568441151d015e1bb813514ce015c54987d100b629ec03f8a6b00b210cc9f4407f815a2a3c09a8a67230a016c53d837700ae2a4c3e887f3044601644a98433026e522c537405b80ae04d453380ad151e461454980ad151e16d47dc405786ee04d453380ad151e015c535825d14de10e43ec80591e4629ea02cc0ab015e151467c8d0a80af02b45479369078604d4533805914ee4a0c5458377015602bc02b839d14c616e413c8a7a80b304d453380ad151e1b2c0a2805306b5015e09a8a67015a2a3c1e186cb06ee02ac057805714f615142b2864312aa34f46af859b021612e47a44057826a299c0568a8f0152020c040807f00b602ac02b805920e235cc7548a7314c6127c0729101211204fa1e1c13514ce02b41dc8a8e86ef04d453380ad151e1b2c54b90511526206c765436d8b1e12b425591b306d909d620d858e836705bc03e40ad84ea29ac0d9813514ce02b405480ab0f7657fc4d989b50a8a335c4248a7b1c5211b41bb83f907f610cc5498a6f068e0fc49bb909114c604fc0728a770b1e1fbc32887b2858b001462c427584ea06cc221833f015a02ac05789b3136a256442486431c5211b41fc84331fce060c53b8a7b0bc2119213ac13514ce06cc05480ab14c60b145318351036602a403f80ab00ae29cc13a83c30b261ef44d98cd7027e04f407680bb25de045a2a2c60308cb183474d444383661eea1e1c1b3015202bc24f92f70f790b16541962901b2336213aca63036604d453380a9015609d467d810b046733ac09e41b384662a5c00082c515160e7c53583ab14c606cc53d818314ca113c9da93e7176a41846eb41b384663a6c05580af0c0606ca119c0ab015e0f0c1198a7a878704d453383ab14c60e7c5358a65073231fc12b818308661fcc05580af0f6e26a44d98c2f12b231dc3218a7f0c021f1c71185d884f31834321827912ad0b163db83ab14c602ac05789b312b2190c30083c31d36178430182c4878726c413cc99318e6467c39b813514ce02a40578739150e096c32d86bf097245620fdc1fb01f109d660d87b6846718340d9cdd90c8504d609a8a8f075204d454780ad015202ac0d9827515261ee44d889b5192a212413e824104661cdc714846d06ee0fe4200843314d629bc19f8cc11f160e5caaa86611c3908ce09a8a8f046606cc13a8a931e8e08cc09a8a8f0366) (q (ReplayFast.packedGroup 6 0x27c24cfc03900ae48ea4c2c03900ae3dfa434c03900ae21a24a7c03900ae253a4b0c057007225824c1c05720ad0b4602b803905a125e602b80391f91081e02b8039040d25a602b8039189d257e02b80392241253602b8039188909a602b8268844b015c11249358072404a48fc03900ae29c248dc0571c9d246602b895e921b00e402b8e2091db015c01c8bb091cb015c01c8984916b015c01c891889e7015c01c84f2914300e402b92309117015caa9486580ae00e4513460b80ae182a0d5c03900ae06aa430c03900ae27fa1c0c05700720e020f3c05703cd217601c8d6890b700e402b8c4890b3015c01c8c4690af015c839485580ae433a027c057009d20f601c8057244520ee01c91569073015c01c93b2906f00e402b94fa9067015c01c95ee9063015c01c89e4905f00e402b9006905b015c01c915a9057015c472480d80ae00e49b147998072015c7f94797807241023c1c057007248da3acc03925c51d2e01c805717211cce02b80391d651c9e02b8b848d77015c80246b980ae439a346c0571b9118a602b91f083b300e402b81d88c4b00e4871461f807241f22cec05720f5155e01c8eb68a8b015c01c90fe89d3015c01c8cbe890f015c01c907888cb00e402b8fc4888700e47d244418072015c8a1442d807220ea007c039001d0f0e01c883686ef00e441742ff807220ca16fc03910590b6601c805716bd0a3e01c805710c909f602b803910c109e601c805705fd08ce01c805710b5024601c80570121070e02b883c8277015c42e406980ae01a209bc05710b104b602b88568243015c65040e580ae36c2043c039105500fe1c98121071d00f65ef938308a204b201dc2790aad00e60438a5701ca28bc1d48039046628aa01cc08714ae039451783a904fa293c01e8039007e00ec3298a3b0f7a04dc4d88211192a31cc6da84eb14a61244360868c826f021c52b803d007231c201dc03b010e295c01e80390f7226c464a91ab04f628cc10885a481cb021c52b803b026e04ec5218ded01c904ee043837714ad04de0438a57007609f4527813719f628cc1cf813b14560edc9dd8333068e03e451b848307f6512209dc08714ae0e7c1194137810e295c072808714ae048c1bb8a428077021c52b803b01cb28ac1d582328077039401d8a2f147e09f452789b1135231cc6518629147604dc52586c51d7504de01c803f21c900ee51f808714ae18940438a57075200ea044cd0518ed00ee0438a570f7228fc13e8a4f007a00e44d88c9504f6084401d8a33235636d452991970a8900ee09b8a5f027628dc3ec89b319ae26a461784391002180413e8a4f04ce00ec532812303060ecc13085b327c6070c7b684d501e2054201dc0390076022209dc039136232544d98cd7135230bc09b8a5f007604ec0c18088827709f4527803d007210cc2228447002e36d426b8a530eae3e242d986010c4620043eb8a46826f28fc00085e1148d03962438087810e28ea044d25b1455021e09b8a430112297c043803b007e18347724089810e04dc521803b007e0004523856d0c06305c2ce408781ca04dc521827d149e00e401d803f14a6021c52f8001103e400c5238fcd073215b43018a2b0b3a25144449064810f015c09b8a4304fa293c529936914b60224043803b13ba00fc30687d10b4624f469e8c8513aa17dc6bf813b149601142fc8a33132a215209dd36914b609f4527865303c628cc2e58fba81cb04dc5218039007e28fc07283c31495039651f82d90ede09f452780e5145604dc6588a43147e00e401f855b051e13a42488ef102761c74412413b84fa293c0728a2b196200048f940e5826e09f4527812f01ca0e6409d842d149504ee2df8ffe81cb04bc0298137148628fc2b2827d149e10b452586c301ca28cc0f182df14a628bc30f8941170103962b280390076039409d887f19462e02216c137148628fc01c803f0787127c275828f922a328c2204137807200ec01f828f149628ec1e18a2b085a28bc09b8a3f093e499a09bc3c3145610b451783a704fa293c09b8a3b007a00e42da8cf114a6364c6da442d878609f48e78a4e826f09f452785ab026e4da4529827d149e00e401d8a2b1fb6247c444925b239e28ba1e1c27d0b56293a09bca5b026e16d42f98a3e826f296c13e8a4f0786294c09b9185145d04de40f8a5f051e292c13e8a4f008a28cc363803d0072514445781370e9a196c7b880c48787296c3b7846510490a3e14783c30f8a09f452785ab1456138c51786c30ca628ec01c803b24b6221430f8a5310820f5e74384d503150f0e14783b5146609f452785ab1456138c51786c3147600ec8358a3f1d12221430f82d98be6294c9b48a5a851f09f45278a3b26821b0c3298039007e138c14784eb1fb612445298ef1008a1e0c829842c851f09f452784e3145e1b0c41c8a2b007200ec930427d8886290c13e83d70d2200f401f83c30c8a191c525822d05b21a8439b86ad14be1ce452986cd1fee1e643e5828f065d1ab64098811291a31321e1c03d0072578c4bc883105b2292c35683c32bc60b64525897717ea09f41dc8a3b0886290c13e83d7007200fc35c46adabc60b64525897717ea110c521827d07ae00e401f8a330d5a0efc51d86b99902439451f46ad84fa28ccaf182d9149625c466d83d70886290c34883b50d7232041088a3f17ae) (ReplayFast.packedGroup 6 0x1ed4055881b0b96008a153c12f00820d44153832b16510a9e26f8b1906a201045938a090c8e166459585cb0046206c597870103c20ee457d82a707022dbc0628c850e6e279c2248b65103209043d286011ccd172e0208b27227e2bea2ccc4df16320104593864714124da440f8b2f00463ec4991840f20760ee4219843b21662bec63e84c31d1a160e12086ab12d1137e08185b525e63b04597849101b2461459484df1656207c47444df80822c9c3808ea112da2e7c46b89c916ca0e7420787a706bd10ae7ef89cf235108b625c8b70805f00bc1088d2280830104ae78ad482e319543688083181e1a2425591fe8083010411681710046206c05b803a86ff1cdc3f5404182e2008c116881b00822c646eb8171004604cc553822d103e2cac40d8b2f0b6a326c55f8da3065f23e49098afa826716e464d8583020d01061978b0b008212ac4cc804115f6124411681710046207c595881b165e2ca472a8917026602dc0624041865e2c2c11681710046207c595881b165e01043618ef10b32417437f8211154e2d8c1ce81e1138e2734468884917b6368ca0380c51e3a2afa020c32f1616164c0b8802306fe2a9c215804115f510ae39b86551d26303c73a842a808308b40b88023103e2cac2ad881b165e103c77b86ff0caa1a2402086d1157d0dfe11681710046207c595881b165e02d455f8afb0caa3a4c26f80b70d1e031453a85cb0dee263c39b9086865f08b40b8802310360dfa0b8c171165e0cbc4068b2b0d9a417483f480d82e21fcc116876f10490cbe19781710fe608b441286cd101a235432981e3048e2a0a4ccc6530315235640687f3154e0cbc4e5822d02e21fcc41286cd03c20cbc55f83a716522afc3f98a09076a0cfc641927d26122bec58c8fb10216012c261813d0f0621fa197c32f101b2c2c0b8837f8be62cba197c6d102e22cbc3f99323016a2a9c1dc855f19062b5458c840f207602dc859417182e20cbc36882351c190cbe0b8825d21663ed41008b191a16276c42480c50f6a02ac55f93ab154e34bc57d8df50f6a02ac39c9083165105c611687b501562b540b89071157e0cbc57d9087133221248d280c528d60dfc73a8657170204a43e2944c86ff194c0b89071065e2afc56a87b501562bec8438999109246947dd432f8f6a02ac39c8b290d8623520b8c32f16520dfc0b88145080b1b0c329958b068e4eba0b8c6c30ca605c21bfc32f16521b0c202432f8fe63ec458c87b501561ce41978bbf157d0cbe3da80ab0e722c643f98fb1065e0dfc4aa91e886ff46f457d432f8f6a02ac39c8b190fe63ec405a8afb1616156c5dd8d3d186d08b65e88b83045a2ca432986c32682239c1bf422d845a008c5c18abf0f6a0cbc59780ab15f61ce44068df501892f461978201165d2036197938d165d0cbe5c1822d00460cbc8ed8cef10190cbe197822d17a20ed49a08a8497a32e0c11689cb8046203605b8a1a865f2e0c3668fef11ce2a9c56a86cd0f960e6455f822d004628242f98b0b15f641ac58c8fb1101a3d8437f8655065d20363e8840f03c217e42fb89c71382272c4688d3d185e25648f3908d10be3cc493f880d05b1071606281c5219220425dec4491026152ca2d9357039e3082116c655177a2ca41168b831d7a2afc58c83490c0208e439b874f16562efe192910915f50d268b38d1706912ef632a86c317632ec473c4239902608e437a4bb1926201d25c8d3c3165a02ac9b487a51f6a008c75e84a516322ca45c88b0b20162a9c0f083490c022bec2ad8bae869339f4408834910292ebead58c34972302ac5969033164e3ed401184a516523af458c8e7d26d21e8c57d8e391cee18041a48810971f110c74f4b8d8146027c3194b85851e22a412545778aee26822edc6010bb63ec25b0c63511450d265b087650ba500fe1a4803e970303e4094930896ff3b0497980d92be239ea291c81f1786148c29e93ee96f74da408194c296f31cdc39c8f9100452dde92a92a696c354d4229475b81461d6c8184b5f8ebe3e3a54bc22729112a5619f8fe695270ef4a1a467b889219ec5d24a8f8132162a545d35516d92a262bb8b1e8607194c6ce8303133900c63198031002d1c7e0628439231e1c7a543c6010c0e1754596480981fe0ef411a88088e6b1cdc39a438581f20e1406b4a838ca6323253fc6cf0abf0ec42af45d3889e174a53dc25325f929de8ba868e94e72b2c00c8ab68eaf21043ab8fa7002d29c64c8895517d629ac6ba4a6faa062b82535c1db1079044613e811105bd29a633186fa8d6338dc80b8819072e0ec4358826494cf2b547878ae894c7194c94a4a618cae1964078416d82da14248b9416d82f217641a781d1039e45cc0bc83f12422140414a816d00f9015e1c983910482015a52fc12316f64d7252dc73d27bd295e0bd85dc94a72c84a59860300022cb2527c5d10f2e179c09b4a4b823a16ba523c1df03b60a961528120948b16ec5554a4399262ca251fc37106de0a7a51dc3c3112128de206927494672b4c2b68ad4945f4da43ef8b3d0c8e27fa515cf1f161d289e5b08b1c80af10cc02b4a2585be04824ffcb3526d22ce24f8c49f17ae19b4167888a900f09f409040c78c8e0c6a02bc807270900e601c8057018d0bd601c805705e9205e02b8816913f015c44f49e580ae471a4eec03900ae37e24d1c03900ae)))) (q (q (ReplayFast.packedGroup 6 0x17944f5432f90f60a3a16dc21d18a50a7614d82db053908b630386011f66457458541c588223a4479f4095807a1edc596404190d2351201ec0ab038a2cbc40d87ed012a2cac01e8abf064a02ac0e28b2f1036010459383f9045a1bfc39191b315aa08741cd8273a40223d44c88df2845b02ac0e28d55165d071604a87df165600f455f8041064a071401d822d154e0cbc6d189d104e62b541fc843306820fc41f78f1102920de44518104865f0254595803d157e0c940208b270e0223dc4c9832e845b00f455f8095165601045938701045a2644192832f9aea2bea116d0a70fbe071401d87a3012a2cac0208b270e0200f455f8e97241219bc56a821106820f045a9421582922a320e2c1c5214d076633186a2838b00f455f8041164e02545958e2b15aa34bc01e8abf00822c9c04a8b2b1c562b541928701154e07142008fbf0189071633b87e4812b00f455f809515aa01045939369165e02ac40f874f1026071422480c4838b0e6c3ea8a350f1a233485386ff18121d7204ac045165201045939369165e02ac40f803d157e282457d81c5018a33bc19f83b503b22a9c04a91eb163102560f083a7080217dc2fc809511ea2554234846f063249fc21b831f100d0256261804b03c20e9c32388831d1e25cc04a925b228e35ac82f8215133d07669b48d2f1bad071602280ab020f207c1e38bbd038903a60ce834a815f1c0419292b6803f0d041ba837302923f1c057810503362a6c00f80f08157008c01e8abf00822c9c3da8107161603a49918fb50156097456a821d03b208b49b486d920b90766a568fb481d300f407480c503b20152074c7b501d202ac0ec8023020e2c2c1a38f75007a2afc56a839b00822c9c10e8b2f14122bec3c6870d0e1652b473a8b290cc60cbc58c85b51bd6161a197c40f0c1a3f3c4a641d981d20104595803d008a58b2074c023007a2afc0208b2701d22cbc2708b291c562b544218afb0ab600f40118041164e03a45978701020e2c2c55f8a09018a0cbc58c8fb11c1e10ac39f84091a5e2a9c4c281d90d72254421f827c88131c2477a8408865f156c0208b270e0200f455f8a090b6a34bc553804b065e321468f85f90bee04b42158587092213bc48a8e8f185e264493d8d7707031cfc16c432f8096156c48b8953131e13b46bb87091fbe12e429a906703b103a6020803d020e2c2c55f8b2707020cbc12e8ad5043a03a4116caa71a462bea074c34700461dbc0838b0b007a01042dd905d077603a458c8f6d0db2055ca7b810b023e31f40d7843304590e0601e8abf074e0e6c5538d2f15a90cbe01190b3018a00f455f832500822c9c197884b15a90cbe0838b0b007a2afc6978aa7065e4eaa0adc27d12363a7a083c5791bae056c0118107006e1ed40558aa7007a2afc0208b271e5a2bea083c15b15aa2bec2bc803d157e01045938cc3020e2a9a0adc041164e008c01e87b516322bec0ad80ab227e2ca432d83811cea286a25ece9f240a42621c0c041164e2c643da80ab227e494c594415b8af2375a026ce3715a900f60268083009a1b2c020803d082e1aa203fca0f19a500f60118b19009a196c365803d1616562c03f8b6721663ed425c8a4c809b1ed40ad80ab00822c9c5948647007a2c2c1338a0915f6127c2ad85f50be20e0440d80230e723f9437f870512361fbc42c813707f23a5c4688e8f12e621445eb8e5309de0aac0f684bd009a27c49b682de8703056c3da8b9100822c9c01e8b0b093e02ac323855b24da4f0c56a87e90fda031419a86ff07f251547508b1912da493446b8be9154d056e6eb803d807a2a9c29686d3165605145948afb00822c9c0ad8023227e138458c8103165d056e01e8aa70a5a1b4c5958041164e0514594864715f6492c40d8b2f0e02056c5b78d77163226444b392f282b700f4553852d0da62cac0208b272496206c59787010bf217dc57d855b028a2ca42dd826714121cdc39e873b02b60a9c58c84c30356183c13e883d109a35d40268efc854f4bcc7608e7b05262954aa441ab8ab6130c32181ab09da076c0268851051d056e0208b270e02191c4aa8e97240d00f60208b27141204bc01e8afb02b62ca415383bf18c632045958b190ab6130c2e580230702137c39b873d0e7649b459788110c02160c45f91e903c225545d78e971a7a15bc6a7899f0b45160e4b8897712e6336c4ac899117aa07641638d7489bf2cac0209595164d0a9e0208b2702b62ca4323803d15f62b541dc8ecd19022cac58c85cb00460a9c6f88b6f0703010459386ff0e021fa459742a78986156c0208b270c8e04bc21985d3089214a4062839d231a23d447c8e9711a23a3c4b98959096a57ac69884ed20be47a4307805882b700f4097804110c60caa01ec12f054e2b541df8053007a011436593e911660c144ce403d854e2b5457d812f00a601045938b290c8e137c58c84c3007a5224108858f092219c44b1896b17b2328c5fa88bf09ce090431d8e2517bd00f659482a715aa04bc02983bf15f6137c58c8381165e130c0208b270c8e282401e86d3103e34ac0118fb1264602646be8e8d02b61d142c1403d96520a9c56a812f00a6137c58c8381165e0cfc5428f750132094c01e44df80822c9c1df8afb1652040c61e92f31d8239ec5978b2b092204042ad870109c23a848be802312d631345fa87c28703) (ReplayFast.packedGroup 6 0x2ac40358b230b6a00bc4748ac9074e1c840228b4f047a078c400423d93aa220c5bf41e38b6a01140178b4f29fe0d1c51c85871eea37aa035c045168201ac59c8b05005e2d3c30686471d1a164c35280a900a6078c5588a1d04f62b24369823d04820a2211ec3b90b2600fc14e829b047a2f7c9c1843320310a260228b4100d62ce4582802f169e18342c986470aaa399c4ba856d13ae2cbc6858ca729fd09ee0f0860d074e012c3c18951115a21fc48a916b019e04fc6b5810d021e065c072874b04f501160228289159101160f180a900d6011419542a797ee09f4afe428981522ac40f1802f169e01ac0228b3915be42eca568af283c7078c14485b5230a0a245a3806b159216d40548ab1167200bc58288251a4633bc69a428983c60a2456486cb005e469a144c02f28ea2d1c054806b29de2ce20f1cb4100d600bc0f185b505121b646fd42898b6a23a2065d05b16ae180425c8e64815302a429686d3249600bc41240a99a5e032c1a380a91cea41742dd95a11eea45bc2c640cb805e5212054c0cb077616ec054905b16ae048c8268547072602ae0e88290815300bc99180ab168201ac59c8b4f164602a42b68df71609032e805905d005e1b1c412406b816e01ac16e8b410d4a0a9c017828915622c8c0659475169e031415694ff1f6e2dc44ed810b109229242af83b5067e49f498442dd85121c84017806b15622c14a3a8b4f0ca639d406294ff1f6e27644ed89591092190c52480451eed0a9e03582891562032c2df8c0d15be0a9c6eb4289805e032c7f7905d104a0504022800700aa2bcc131d4911bad001e329958b1a262d5400380f883c70a245a340cb80d600bc36686c30f3e2d1a035c06b0196078c1318ab115be194c36682dd054e16d44fd8756854f00bc5a782a716290b766eb806b01961b3432988410b6a0f5a131c5ab019701ac36691ad1562032c2eb80c0819701ac36680cb005e2d3c0558dd70b6a303456f91931fd22bca065c06b0d9a138c1dc8c83028101ae03580cb028303046eb40cb80d6375ca4886530d86098a035c5b5168e2c140178b4f104a1f245fc86d118f62b246fa908715e6263461780cb0caa380c03581411b9d0a9ea4893cb01890a4eb14930884bf07f4132408388923e2a017c02f20c6020c017945b0e9e148a041cb0501062c8c000803d0ada200c017881f0da61b343638ac916722d04a8786470d4a3df44a28e690482222439b8bc3177a031401d8fe115be0ed45ef810b019e2ac489b8dd6819f012c92d4083805e1d3c017881f0b4e3b12040c81f191500be0418b05005e3ddc000803d0e420204591856d019d0206000802f0102375c0418691054e1d943b38017075a4bca067c803175e2c8a041cb4123f600bc0408b39168e000432d80830ebe552c14992f3100500be0008dd7005e033c12f82dd1d82198433180f285bb4bcc14983ad0661097e09980cf8b762c145a3802f1682000401e8b231ba225046398f031ca900be8fd802f0b76196c3af82930b0d020616e8ac900022ac43908081005e375a040c3a7160a2d1c7bb8001007a2d046ac8dd716462dfc979888509225322017c2dd15922c145a38f77005e2b7c361865301023f5c1209053092246bc558804b07422fec8504081805e2b7c361865305ba3db42da8f831d0e12e426a94ed018a0fec35380cf0102047412f876b1cb900be36182dd15922c140f18b4723f634bc0178ab085bb00046eb8083000200f47288b230ada200c58286d10a5a543c69e89551706000401e881f1bc22d1a0bec63f08dd05b60ce8e08806300c401e860300623d9a0aec83d08dd039e06f80e7144900c6000802302da031401887df104a05740be8045011e3ba20bec0011cb201520aec00100621f7c412815d14b203020aec3b900621f7c00088250da605b4300852d00a60b9c8b7815d0f62195433094b102fa3ba419691c9013210bc869417d8da614b41a8900082bb45bc0628001004618043d9818b067e319c2848ee902ba3e3c39b89ba82db000401887df104a05b4300928b0ea228e438d82b12c661be40bd85070696005a018c6010062345c7d8817d05ba03120bec03102fa180468b88e7124102be2cc8b1c8063180433b80311cf23ec2018c6770b322a2401880c50b0605f400080230b9651cc21c84010faa1f2c1cc934d015e2a948a78abc8cef166401887df0c1e3ec416a822a8c1f18041a445cb80d63bc42e58a6285ab01ac16a40318c0200c451c87c68063180401845cb8caa0b5430085ca8b071bfc0be860115121c042cc8b1b0b061954345868905aa172e7d888112a4e1d9492245998c1a180c01180010079160e3008b1b0c1e00c67d88815102211343b2803082fb18042c18fb10046166454485cb0dfe1c04a3986c302fa183e4c38ca88b972a24011860d1f6218042e580c502fa1b2c55e8af9064a4eb22e5ca89004618347d887df292252b458e822b0e722a2401187d10c1a1b4457c856f157a44f44cb8ee9242634bc55245998b063ec430086c705ba05f22c1c0010bca00f216ec16d251628e43a8871b056258cc4c386f90d7a14e416e41118f6e26c45d982ed0a2a128c08889048adf36946bb8ab889c32a9c57483a51a61137e1fc821706b913467f68fb515e90e8e2688efa85b70e8c16d443f876e57441c9442b8276232a204cb230456)) (q (ReplayFast.packedGroup 6 0x250c89c80bf05e906a650482f682cf0f1c05e90b316621ad44d58005165e10d421b8433007a2cb46718d2504220e7c19a83fb06be26d442489b312b226c44ba8c73132608f450487a302ce11bc69d832503522c9c10b82eb0c020bda175cf1305d62ca217bc1970b010bae55f803d165a282440c850327b21cdc00b869b04822e14125867f0a562294270891a83531dbc21990f309222bec5f5855b0c02139c40c8727032e1cdc3534167817a117401e8b2d073e0cd41fd86b51356338c1af818f000a10d421b8d25136231cc4c9823d15f628246ba855b059e1df428c8121038604ec13e894b12fe14d42ff91df0e2502f601e8b2d0d6a26ac6718d2504220014597839f066a0fec1af89b5109226c44ba88dd19b608f4950846908ce40bc55f82eb063a1e8c17b8b270caa383438e90f30d8a2ca457d80bd06f60f4205ec18f035202f40b38891197a08cc4348c1e85ef063c1fd83351412085c17b912307a206a405e8167111e224466682ff0386246c24b866c85ef282446088b90276246c336849d15f50bae1fd803d165a0e7c35a89b5109211a419a89ab19c60d7c0c792a11a4a23741e982eb22a508f61fd8335078e00f4596839f0cee2cc426890b3273a39347db8cc9036a11a423392c1040e21bc35a89ab19c623741af84e922a6077c0f09126836b0fec19a88f511e6234446e835f07a6454c17b81b5017a062411e467796560f1c35586010ced1aae3558b2a8d6b00f468d8b2c8d5700f4596839f0f7626ac0028793165d144e3be877b059e144c09646a98ab62bea353cb2b007a2cb45048443025a146490746a3817a44c233bc03d165a0e7c3dd8ae9135626a40028c2f165e3edc59882d1903a2e4c40e82d1274e2b52168c5d3086600f4596881d15d20e7c1fd8d1b136a212423383170e2e0b4231fc1e1154d18ee01e87bb1659172e5a1800116510d3659380011675083e1a6820e871b0e3470a45a7812223aa1f3c7b310321bdc1f386f70dea3d2c105867d0956034c2d945918c8e22fc82f8b848b03110c321452d8cb62ec2288ccb3129d12f6369852c892b12b468742d18fe22ed213fc7b9136a21244d889751356338c1ae91fd066e13d4125869a84e71dcc43481ad88ce06b4237424fa68a1a6c09b81ed2525009e013802b04fd064e530943a8153064c0548b3e8327099c1a8819319c6510a0c9c24f0a321bfc0c9876f166608741cd8a110f7209cc4d58b4119b612545879027043a17d44c1858105a112563f783f923fa0d948ea867084e714641cd87b91356338c66d821d1422103c386835d23fa0d9419b83390ce2065c09b82ff092a2bfa054c19307362ccc5089369168217942fb85f9007a00045a180a904e6233467188d1181223cc4e38b63132a1bfc0e182c3194e45bc4488aed29ae02e48a9840302cd09ce0c993691682179401e826706a2329cac8424f83262ccc10e839b04ce0d441279201138e12f44698ce3173e26ac039906f04e512f610e839b06ba47f43d38d630f1a09ce59f93691681093e1fc840f26e22d020c9cb33043a0e6c1338a11167a0c940c9851104e62cfc3dc89ab136226d466d8ce3192a2124868924704fe093c0cc8069121612f46b190990f5619242728893094512f6133839b043a14443dc89ab19c626d44248cdb21a226c464a9247049e310437f8d97168109ce59e8267043a0e6c31d864104e62d0c25e86ff0e021dc45a087ef07f255a447a88f111a230bc972835c897b156c3208511064a08741cd8267142212f40cc840b00d2242c2c888f5132211b46d282fd087a110a2c8c21d07363a5c4688eef2132160447644bdaad2480447a4273967a0c9410e839b00022ca42f28b4110361fa43f686ff07f209ca0c9cb3d064a2ccc133821d0736169c25e88d319c6264c64a89ab0efa3a7c3dc90c30dfe1c0428c8705167e2d043f487ef1e36206c1fc8b432ad21cfc21e81931a9512f62d38b3d064a2ccc10e839b1422172c3bf84bd1322124428a8e97199e480433787b90332102c3d5864b0c92224c59f813706c20bfc58780d901b629142c845cb843a0e6c13386ff0e0214643828b410b9626441e592470fde0fe4127d2ab049d172e192821d0736099c3be8e9f0dfe146438285cb167e1ee44d88c95248e430c6cb824f942255a41b292ad031e093c45481368b971bfc3f487ef1e36206c1fc82fd168655a41b2873f087a31b22d3cb3d064a2ccc10e839b11ea23dc47883cb11a2333c4c98c2f248e09fc3dc877d1d3e0bec59f86ff0e0214643828b410fd21fbc40d83f916860d741b2873f0f4e065c79880588b1b1d9c62645839c7a0004594855f8bca2d022aad31d253e4b72035c06b0df1148e15c8f111eaa2d42271c61d177209f21edd47f07b50f5e32f865d01e2266a1d6c6f720921e721d0c6b518990b9e19582e710310cae3b4876b279a005c9f690bf1d6216ca173c5d305bb135c7c485b2853b16ac8e742898e86011211ec167197a0b620cfc19f03d1078e0858056808b187442f82d8805f00bc0228dd6805f0114017823d03c6461a11ec0c1077236cc52c882483c70cfc0228b97018101160178b4f008a02a69428ca7263501ae2838016808b01ac59185b5005e23a456480a915622c1402580450c0247d45e9810b24b6221463984b9160a2b242da80a915623c0c8bb40458152) (q (ReplayFast.packedGroup 6 0x163c69b80d901fe13bc04c87b3154e042c24581e1027e16cc2728c14879328242fc85f7025a231c1018ae906820bac4da88491356336c323826700e63a8433887e30422371c6cf863e84070bac4da8849136231cc4d58c8504ce01cc50490b10bf249a420085f70e1a04b44638dc703c24aa43208aa701fe163c8a28afa82d7093c4218ad482cf093c56a9125007a2cb41278ad502d60eac55381670b5105ae01e8b2d0cca2cc41278ad528122cac3dc89ab136226cc4da8cdb1326335c424833f1c6e05ac57483c9076216a455381e104060dcca4483f909de301c23442038422080c33884911eea40322d4c5a501fe08446b3867087930cfc01e8b2d14122afc1e48aa70b4a03fc1d991a087930c949ee904507f224d46b2877e84b34f741e4904482d70cfc20f8a8d174a09640a4923d02d64b3a12cc259111913be06c80ff1af62a9a270c5150945093e127858088ef12b41f9c7ef07f251221d1c6570b51093e0378ae916621124598803d165a01bc574824f165e13841cf87b91356336c50486671e221934277840b081a365c38e87230e4a2c9c323866d0cde12441a9894308ee19dc2b8856b01722c64585866107462eac540858f056e37541f946778c8e19bc10b866d05be145409044ef8c9a00f4596806f15d24e2c595839f0f7226c44c98a5b136a21244d48ca3141213bc3d6833706722e742bf86011632166c2cf868d03b606dc23444ef8c9a00f4596839f0f7226ac66d90b90cee19fc58580df10722c9c38e84ee8cff00f4596839f22aa512459384911d4119de0c292148ccf2cc401e8b2d00de2ba41278b2f27162cac270839f0f7226c44c98a5b136a212450493930a1a199c39b83310ef21dec0d38553107a169c51b4667807a2cb40378ae91f16108c1fc8b3127162cac1cf87b91362264c52d89b5109226cc66b89751356336c33386450caa198459380b90cda19bc29584910cee2c2ca24858f06aa03cc55381e11eae04e40db85a68cef17d441c466780de2ba44ad8b8689c3093c2708afa89df00f4596806f15d222dc15b839f09dd19360378ae906620d1c0b544ef89de1bd43228b5b1032313458c44ef80de2ba478881351749138627083f90dfe1fbc59744e1965e2cc4270851909dd138601e8b2d073e1eec4da8849136625644d88975141228dc0ef843308de0bbc5ca8b2b17d61e1c0dd819721721eac19b833909c113be01e8b2d165e01bc5748b3114121934277860ba7162caa277c39f0f7626d442489b11326156c277860b10a9193601e8b2d073e1eec4da88491362264c597806f15d22cc450493c3103a2cac2ad82730c174c7419182cb035a1cf439d85a684e701a4840424f807a2cb41cf8b311412103c57d87bb1e7e26ac4d889b50bf217dc642899312ea21242c0860b1bbe38142ad8137025a22a41398d4504fe227c127460b807a2cb41cf8afb0f7626a465189b112ea26ac671840f1e7e1bfc2fb85f90fbe01bc574835116561d3c326860b0897028c15b844b116e1be437b8f551b551936595874f00de2e74574460b807a2cb4348839f141218046268b191486423426187a90f5a15c434f835d255a0b3c51242ff86720bfa2c0c5451651132e34d86a10c9a132a277c49f0c8e1edc2ad8109176626c410e821f18e613bc48f859d285d15662ac8c0a8aff2a345ce82b718991186331802123fe2ba431a84608afb1d7c3318b971b16082c7ce8c6a8a8b494c56a806f0a0752b457444e1921a1a6224bc1b7037642da1e8c739135230bc4d889752ace0f42230c06f15a90fbe98084ad0d1e0dc42c743d18e720d9c2618caf0d42193c5c24259883e0ec412c43cd81e602641e2437b84f21182072cafb007a2cb48468a091652290c77184c3079a1ea42b8810b0d3e0904072839507622afa189c3b31956041491e4311843a491a186c57f01e50bd62b8894283670c4c0e8854b002d04d615b82b1026a005c27d850503650bae039863a84db1c2c096423d991e2a3a0b6d1a904fa182a0b3cb9f02cd01ce01e8b2d00e60ea455f4073a14e05b401e8b2d067e09b459587b71356336c642823d02da0e6440492211b3e2c9c1fc82110e0201ca136c16d067e00f45968a7f164e2964594864707562a9c07f8d9f0422359c699423d87562a9a0c7c6471b2a257a0b6c03d165a0e7c56a4167807a315459640bf87de0fdc2118e08817b0d1c186831106960fbc0b6839680df0cd41fd823d078e02f48598b3102ce10d421b8433007a2cb41cf86b51356338c1af8d2513662564002806f064a0c8c05f860110321cdc354803d165a483c5048519032e227c0e18943129615f42ff406f87f61ad44da8849007a2cb41cf846f0c7a01ba05fc45d064606a2037c6b5135602fc0b380bd078e42cc5988435086e00f45968ce31a4a0e7c19a83fb06be26d442489a9194626c44c988dd047a0d44504846f031e07840378abf1a72110c3be8e9f04da2ca40c38b19222e146457d908d0a8909b619a8d39073e0fec1af82730e7621c445d883704d901be23781e1154e063c3328a0904ce1dd4594806f059e0b043bd83d90d4621a2037c4430efa1dfc1398cbd113a01ba05fc167017a10d421b803d165a0e7c19a83fb0d6a26ac671835f1a4a26cc4ac89b11326237411e8a09164e426c10b821f0352063c22e84430efe246c38186671172) (ReplayFast.packedGroup 6 0x11f447e833900722bea23eca0908fa0ddc7ba80b885eb1a3419c82f4801b00f459683851652118c026801f15aa1ad44d48c2f1e62577c121828f10f6328c4d58ce319b61f7c504800d10021ff46ff8697090e12845c28b190f06447a243c647073e0cdc4f482171a9e4e040cb8d330a2e215a006c03d165a0e145948463009a007c56a86b5135230bc79895df04860b644d5839f0c1a121c004800d12de094444a4487809a1fcc7d8803d165a0e145948463003e2b5435a89a9185e3cc4aef8243051e22a416c89b5109226c44ba89ab19c6336c1cf8a0908e6128451b87ff090e092a250c241003e2b5435a89a9185e00f402683851652577c1218f31049e2ba42198347170a0e5c1c78267255d11ce323839f2702155410f83390ff634cc1bb8473187d118e5938419849e02dc5744385849e140a164c123068e416c2d984d5280641341cb8eeb029a0e140ba900e81cb04bc744810b179d007e01e8b2d003e2a9c1d58c03003e2a9c0f0803d165a0eac0268a09185e3cc4072843b05922cbc3dd89b3136a25644248ce7038a0ff613e822d05a317e48b58120859330bc0728433003e093c5748cab05a20094219824f15d232ac1a88a67083e007c1a082c9072e0ec478b8309295a0992168c0e50866093c5748cab06a2299c20f801f06820b241d883fd05a248f21fec41f0682041496780a11e7a04ac98f8e7486ff196c99242d199520522164c375072204140e392ce81cb0134798801f154e093c40087ff0592039459742c983c200f459683ab009a28243dd92e7136a1044424846d05e208b62fb883281cb078401e8b2d07560d443ef87bb136a21242368469040e0b2447181990831007e1278ae90766007c9ad849505a241fc597401f81ca0ecc1278ae9068208b420f8fe7003d08b60728abf007a2cb472b89a9185e0ecc097824f15d20d040268dd70af203fc11688e1145103961d9812f049e2ba41a0804d007a2cb41688b2f00e61eec4d889a912ea30bc6518f311bae15e411688010866060c77680e516310b461d9824f15d201343f9803d083e1fb49de8826849f013401e8b2d00de2b5412783a907562afc553833f012a32a4593806f15aa1fcc4d889a912ea30bc7db86011f62048c53285b319f6090425c88bf16510afe19f91b316d63b3a149c4390eb2118c65e812d057e452211bc3b3067e46cc5b58236849f093c597803d165a013421c8cb7007a2cb413a83ff07fa0fe421c8a090c1a184c308863d0f7626ac4d889a9136a336c6398c2f1092393423682f1040e0a3c09089110a3214548aa8b271d422becaf5925d0c92133a13ac43918ae4b9c7db424f809a10e401e8b2d00e610049738cb6835304740304167895a09d202dc6590ca62984ae883b30525013602d8b270caa093c026413f807a2cb41d587bf136a21244d989591362264c0f0803d165a28249ee9045086624d4321837f1a89016e09f805b1bad04fe1278ad5067e016c585803d165a04fc5538dcd136a21244d9895919ae26c44ba81e10756093c56a8b311412059c1fc841f236611bc2348ae90a1a0bbc21984370a8a2ca432382d1165641141918abf07620e441c7810b048204e434f81a901c618a20b3cd6500b62c2c01e8b2d027e2a9c6e689b5109226cc66b89ab19b607841d5824f15aa28240b382111a760de406c8139092e19b425084990af6250c0f880c30bea1d2c44544978f5219a44f04167807a059c596416b86820ecc2248b6b174a38241c841678a8a4b74594413f80b62c2c01e8b2d027e1edc4d58cdb0a8a2ca43238c5d15f504fe598824f15aa05ac09f816682d71bfc286870b0e062cbc59591b31b09059e598805b1616059c01e8b2d0f6e26ac4da884902d6125c394856b0f5a23741278ad514121394234931d148e0f545748449030513962198182892f05ac02d803d165a2c2c3db89b5109226a465189b112ea26ac0b3824f15aa2cc44a18333079300f459685f1141215141d98b2907922c645328183048210cc2e9944f08d2119c98e852903b6077c178880687931514594803d165a17c45048bef0792125c2198391071e042c12090b706fe513a24bc467263a49dc090827d25560bc4a2743c983b6125c234416b82ce2cc401e8b2d0a8a2ca4323824f15aa01cc597839900b62c2c3db89ab11ba336c4d486ff141217d444688fb15d22cac48d8ccd02d615ec30f8f9f0ce105ae6c78e3b02d5059e01e8b2d00b62c2c1278ad507f2059c1d48abf0a8a357459482110c8e080e0848afa82cf093c02d90a7165e0fe401e8b2d16162cc450487bb1356336c2fa85f10fde1fb437f881d1656059c57d416b893220ea0b3cc5d218e50dc32582cd111504fe323858080b700f4596824f15aa059c59780730f7226ac66d813f01fe016c1fc840115d20d040b58379165208446b38c1c80b7093c56a813f01fe00f45968167165e01cc02d87b9135632143328b310fca1bfc380858f165642543a786f90292169209fc03d165a059c597807300b62afc3dc89b5109226cc66b824f0af2282455381e1038a17e42fb813710e603b40258afa80b7093c56a8167165e00f459685451652080c574834105d626d442489b312b2335c133846100e617e42fb83c9092213942c780d901fe2a9c0f0813f038a016a1e4c2eb1356336c75087010e1a0f22272c03d0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a0f1c7d70ffa275c4c987790ab615bc57e8aff07da0ee40f143858fae3d0c186c7390e7e28445998aff0bce178c2ad8f2b128234f44c989550a2109ee3da80950fae4da42e28b3513be285456d8b0117c228bc59e8e8d061a2c7c0c689a10ada39ac13d893d05f625bc5f68b8486d30d1c7ba92f3147237aa186c4b928da47d458f4289818a2bc2127c41b049d02560118b4c80df18f42e8403d8f7626a4617802b0ede087c10b821d14e629644d48c2f007a23f43238b4329ae31da01ec9b5109226a461789ab19c6159c3cb85730aea23241bb83c310ea00f457a83fb1b8e0d7c0f081df01d500f63038c770ffa0a24a6b401f861a162a006c13f003e2cbc01e8369164e1c74a33800d007a2cb404a8ad500de2ba41b48b27003e2cbc38e86550d6a26ac671839f0f4e0e141fc939306ba11dc1088e0d21e6533c7bc938c870b0da4593801f22aa2cba1b4c36915f50db61cf923885331e9c14c4369801a04fc00f8b2f012a2b5435a89b118e626ac66d803d165a01bc574839f0f4e28240848b0b2786209c38b836909220fca1b4c13f007a003400f8b2f14122cb404a8ad50d6a26ac66d8b3100de2ba49e188270ede26d442489b312b20e7c3d186710cda087caf5821590ae1c4451b81df12fe10f421d9111012104263d287a30bea17c462e849f02120b3caac821d0b3a215c427855b2c6d04fe00f8b2f012a2b540378ae90c1604fc593803d165a1fcc00f809515aa1ad44d58ce3073e01bc00687a7141224b410a8299123508562a28b29141200f4596800d0f4e025456a839f003e1ad44d58ce3027e2c9c3f9806f125a1f7466d90d1136625644d8899305da013416c81a703b60cc410a82eba2d6048414cc197081a0d7a10ac09515aa01bc7398ae8840708746b182db06ba065448d41ada30257ac090413f8fe6025456a806f15d2007c597800d271624b4595801f165e1c7404a8ad50d6a26ac671803d165a01bc574839f001a1e9c50487ef07f24e4c1ae835f0a1a065c09082cf064650b457d4041864a13d423781ad03be110c0204095827e2cac04a95cf164d04fe175801f28122cba04ac095154e199401e8b2d04062afc1d487bb136a21241758299003e2cbc09f904515d20fe410a923c812b00f45968203157e0bac2a28b29067e025458583a90f7626d442489a9194626c44ba8299001a1e943d183b31bba0dd410883f907924b72101c03d165a025458582992c522c9c00687a32912084410142eb801a00f400f82eb165d0a6601e801f165e003414c82eb89a249b4413871711190a6619f87b301b200f45968299154e0eac0f08dcd1366335c09c810b136a212419f801f165e0bac1d88c510722094c219846907f2485433080f485d7036401e8b2d05322a9c1d581e1012a37344d98cd70272042c0828545003e2cbc55f806d06de1fb45d2881d15d204fc5954299867e1ecc01e8b2d001a025458580d90f4a27845308c79164d025600f8b2f001a1e8c01e8b2d012a2c645fe8aa7075607843dd89ab136a336c42483690b1e093c2488b2705d64254029888d0fde13441fc866d10d650240bf846f16562ca436a83170ee60c9414c8abe86d3040400f8b2f242a03ec1b48f74812b025419f8b60812b007c597800d0b1e124412782eb111a5804268851d28122bec0bf8b2b012a39fc59442eb964e00343d186ff17420252127c58f06da12b43439600803f1514594800d14ba007c56a83410fbe375c3f082eb13563dd470f8cdb01f62c9c6b38ea0844704b474a4073973a4c8a00fc545003e1f7c6eb800d081e01cc3d3803d165a1eec4d58ce306be03644d989591352328c4d889750f4a1e8c5948bef04462c6429785370c8607848518aa684472ca400f800d00e600f459687bb136225d411184c115f5013639d9140803f00343f085f70bf200f459680730f7626c44c987df2646282400f87370e9e0cc459581a7107a1dea00fc00d0fbe118401e8b2d00e61eec4da88491352328c2078351264629743d2804d049e0e14237940708660bbc13e81b70b3e0d1c5ce8b191c0215fc00f834b05ca10c47ba816e870b28242fb85f9009a0e1409b8873049e17cc006840f00e61e9c01e8b2d0f7626ac671835f1352328c3ef932314ba076c0f0827d01d60ba488b8b19083331345ce43858fbe375c006840f00e61e9c01e8b2d0f7626ac671835f01b226d442489a91946321476c8a5d0f4a00cc69d8b2703c22a9c851858f163212ac5f18a42849f17dc2fc85f30fbe375c006840f00e61e9c01e8b2d0f7626ac671835f01b226d442489a919463b64504886f024234ec0f08aa701d6428c88b8b18809b00343ef93231ce6297200fc00d0fbe4c8c2258a5c801b00f4596801f15aa0e7c0068b2f08322c9c7028b2b049e2ba402687f3104628242fc85f70c7626ac4d48ccf190a30bc4168b632be63cc421d86ff024220cc13e8ce10e861cdc59482a98cb6296437286f50a720eb201cc7150caa1bdc37a85392889003601e8b2d003e2b541cf824f15d2013435a89ab136226a466d8ce312ea30bc79883851652090caef82d91176118c323800d289e0aac39b8b2b0e2e11f401c8337042e219c9c082a888fb198c6b84039809a00f4596801f15aa1ad44d4800d141230bc79883851652577c2318647073e3b241278ae9068e090c16c89b112ea) (ReplayFast.packedGroup 6 0xe14017832d006209bc00480c50faa00dc929802307821e84631822b0d023ce414689d9001a25643738d47029d0cb6210826fa4a60e1441283b504de0fb4067426f801203140178385004600c4412803700a60f0453f83b50da60cb46958f970bca1bfc00693eb0132163c137949b09610f069298e58870b0ca40174349980a0cc201bcd2f006e47ec40d83c11bca40cc9299369126e00241a483851f2218ac198434990360d221c2cb8d03a2203c00b8543057e01ec39192a6850b077c5354037ab9e112c9298965001a00dc1428729070a11669b48dd6870b008c3038009018a1f641c286808897494cb1644318bc6293a210c5b519dd0f5e3d883d6882f190c2f0952a87e700440118009018a00bc41285f319622c343808f9687db040c2da8d1487bf0024773425d84ba46921b4c001027e0da40578ac315fe2aac1f683df16790fb66ad858316650da60008009018a0da455e8ad315f22a941fd83ed163e1b5c1929045103623dc42287e887db00049b486d686d30da4000813f0ada002406287db0bca00bc9b4881b158a2b6c7f0903313fd0f7e9b483c886d3000409f83c9000204fc2b68009018a1f6c40d83692066432a1b4c76f0c0615b46e8855b12822ebc4c981e10fd21bfc7c34319800204fc1b4831910360f262f2802e86d300046eb881b1d790c66067906b0bae1b62068c0cf1eda00240628ac3167a2bfc2ad832506d20f2456c8f4d01a22aac4aa8991074e4eac0f089d106323a7c21b84391d2214640a781990b9618146a543c99586002406283fb07364114ab48cbb15550da600480c511ea23cc46880d115b256440028201005d03461e5888315fe2b0c0678f6d1e9a0ed455588ef074e078402580d0819f4da40178369019e1b3400480c50b6a437464183b500a9033e9b4802f019e0da606090a6819f396406743598c223a32067d369005e00240679075065300042f2813e819f002406280cf1df23202067c009018a4da4017800511020eec97984911cf6042c1ac832915862aac0678afe86b32b0455480cf15f90ca600480c5187243ac40f8ebc861b130c04d428d88724b644e98c8513aa34f43ef8f3901364d64a3690b11665097639c832882e30d3c6f391fe817f2d642c340bd9fb2163a040d2450b1d004e567908715690026653800d017e00bc3e98009010211241a380bd07720e4400983591eea05c4aaa95d10086551c1fb8ba500a60cc44dc83f91026163c2c584910f820a7c1088c991ed21c0488c40bfa83a002205ec00908920d1ca0e80bd01063c4414a82b906620674a2b8c9725f2148a05ec01300120d1c7ba941d08921ecc05e8b97195258b48ce8ec10b1e3a4c6dd82651eaa19ea004d4ad001102f62dd9256804b33340904009802602fc017834722de3dd43d98009242a1fbc07b86510b1d002600980090b6a02fc017916f016e0d1c7ba84dd27861f043e285bb00a618c47d8936900464e4c12e9309021600940219547017a0d2c00b858f0e6e13ec290854c84bb09749b493890619002605f802f016e004c006828d0c620022107c663041d09ee1a38f75147204a2131c54d002d041e1ef80d6817f179400640bd801a1f5c72083ed16362af457c8d5b163d004e009826281031124040810680270da405b94ad22de02f49b49491001a004c21984490792008c1ad809b07e651b2009d36904f60974a48800d068e3e440118fb106b602fc20b8c7d07760fcc009441784f652441a3824104ca0adc75a86450aee0fce39c8458817f00341ad87d707da1ff408589d507220e5c69e83bb048256fc0098dd308b102f6a48836922de52b413d83470e6e02f413283c9017e0e5a1e4d4910e520034219844900463ec4402838593aa34f42f0955c817b111405e40bf817e1bbc3d9436986d20d1c9e18b970f8a0a321b4ce7504f652b451c83638cc22e02186c42122364dba13dc263283a09eca4881e2851b39d451c8661025255e46cd427b851a2c3c131825d15a24da458883b9292200341a380230fae443c39c93c30ffa27544eb89db12e6264c424827b1eba2c3457b938500ae35dc72582410dfe2c2463e87ef024610cc1fc8d1c84f7443c9b48b11161e1ce400687d70ffa27644ac87c104f6105c4d28d27154509ee887936916222c3c39c800d0fae1ff44ea8d3d04f50a361dc9491001a0d1c14e825b29164eec4f384330216008c4be8ff884f71ca4aae4219977201120f1c5e10019055e0ed843d08d102a6014802b06c900260f186ff0fde0fe428c87b522da02543eb93690b8a0974a5683691f6209ec00487390e7e1d048768b3315fe2c7405485e70e0a15b41868ac31a9612ec30e815713a9002628c87d70ffa27544b985e700122bf44fe8acf15f22bfc48d86470ada086448091f706720b7a004c7d70ffa27544eb89931a7a15e42ad877d00122ccc56c8b1d0e1e0c742b68e45211a055a004c7fd13ae264c2ad877d0596276c42489d512e623448de8ad3140a2c6c5139087063a04840e193851d1a229413e8875049610f40048337042e3d5c075c0eb06c5078e8b687b5012a1f5c9b485c504ba52b41b4827b1f62078c57c8e111639078e1a387d70ada0e140f187390e7e1d048768a1116662bfc05485e70bc612ec561815712aa26444324157877228441a38d3d23ee167c085899f108e2aac82e85bb051a)) (q (ReplayFast.packedGroup 6 0x160c1fd802f155607841ce80b52ad233b4ac8402f8022001c82e808f0db1008e0188011000e002401180af29ae00bc82e813307760fb436c402f806e2b6400480c5290223cc002802f02060342057c0110b6a196c5cb818b09aa0ad41c585b0809300c4003803700122cf4588810f009255d401140498022001c00083a106563a945e2802e8063012401880af016b004400080bd027d02be024800123e6004434880310092023c1dc818c811f0ee409185b916ae416c2b187cc809300c41dc8011006e1a440038009018a008c1f687d916222b440608739001a464c55181330b72032c5864031806e002406280550d220c64008c0070012031405780cf066a00c40608729009200440478b091fa22bdc5878009018a030400687db0f6a130c6e28dd71c8e28ac71e8094809302bc018804919aa02bc01880c1001a0d6c00480c5019e0fec0578031018200343ed8729066a001c2cc808f162228045878aa314562c340f0839d03ae1ebc44c890111ae21245cf897512aa0d7c27a84b505ed023e057803100ff03040f14049818200342f080c1001a001c6d08b09161e2a8c55d8d5915ed00c606780af000e002406287b5016a2c445848599009216fc0639185012a55040188bf88093002402480310949012605780b51612166457b8a01000e2c444d280cf006e00240628023011e0fcc41a8fb71b3227544eb89d90e6e1014747899312b201fc58691831966012484e9147129d02d60578007006e17cc017814f0776045401181410d96096c8c28d99080a01fc0a380b5072a12e4357854909b210cc4989047001a026c1ad414f815e16fc8c281150281031e5848aa307f6031a0a2cd390885033e01b80af15a2033c08ac0010bc204fa067c0371dd22b4c0578ad10012031401187d908723edc02a8a4d13aa12e469e8d5f021602d45d38ad8816b0ee43658f48815f001c01b80cf021e02bc05a8ad315b63ba4567855b022a008c87688da822b00dc0038adb0ab62b4c7748001027e28cc2f28baf005e078440d924b15390326261856d1b8902d605780cf021e099c0038037001203143da80b517c2553c5808b1f151251b40f080c7012a000409f89af24de075c2b68dd110362ebc49e8941170615444ba8b35214a1642063c7d9087240ea05ac009018a0cd405780cf021e001c064924b016a04540118825131200347d98fb713aa275c74b8d3d12e6264c66e81451ba255f40638afc828b1ce457c8a27163626ec49c909d02c2057c4a74115819e0324018924a819300240628335015e033c08783b9000e014c08a8001027e00c45c1814501922a94502921915f2289c58d839d07f607844aa895d11a225cc424936d06ba10248c6840308de084410b8433086a0c5c14b8b79121a090434e40c98fb60cd42b6815d154227f457e814f073a075c2f383fb08b6191c3818705123603244a18dc5025a0b7c4b884c910da0b620aec56d0fb6156c6e88baf125e4b0c3238902829f15b43ed8335154227f457e839d03c2075c2f383fb0c8e46d44808dc50a2a23d4264815c828b033c087860e822b02bc067810f000e00dc00480c500461f6408a800d05aa05140ff826e828b002406287d915422be4abe9092822b002406280230fb2001c303826f23262a82057c0cf021e001c01b8b3d015e2b62087c14500a60802057c009018a0cd40678007006e1ed40878053040228440578b1d15fe2aac0a7811507f6156c1ce81e112aa255c4ae80950b9606f44688e8f132621242c180310bce520459984331be20d746bb909d0cd644cc42d42018772001c01b86cb0606462a08ac009018a1f6458e8aab29ae424a087c007001203149258145016a28440578b1d15fe2ccc2ad80310046209421c8fb71312275c4ec800d1326256404d85e30bce32cc25f894e819f033c80580310281033e01b8009021e41d401b80cf06d1043e0878599006e033c1b48007001203140118fb720721c7a087c0cf000e00dc00480c50f6a2c745698abd163e09741b48094819f050406786c3000200247498b970afa12945af87c121bd033e296803190360e12003c00726d20e12003c009018a00dc02a802326d200bc2f98009018a1f5401b800715a2001421c88f313a6463c8978fb6800f00c436380372316001c7664031a6d204540678201097a008c01b8009005e304c06287d511d216d4018832d13ea2b6454e8acf15a629bc21c8d410986274c2f287ad0ae22dc464288dd021e17e46e183d50bee0a92196c009018a08ae00294d28403033c0a0c03707bd033e08a881f019e16d47668140819f207c08a8ea30da6033c0a0c03720160da208ad369028102f608183c880af000409f4037a4a6015c060845924a6015c0608037022a02f20c6c7cd1d7a16fa08aca6d1bad02f6060800d0012031401186070fb617845518b11087207841f1841680af494c115805702060804b16405780120314115926d1036008c3ec9369006e494c1e083bf067e04547ba832d0d0227644ac814f24a608ac1e0803726d249b440d8009018a008c3ec83bf022a0cfc7ba832d0d02275469e818d00a61ce4137957d15fa369c02b8241007e4e0c54789e30132010c1f492710f8228c405e418d877e0454936881b00464da45bd86e703190cb63008fb329620a3607d858e84df1ce434089d513b246f44ac92188457) (ReplayFast.packedGroup 6 0x1bd406580bd0a72031c0399445103a033c3db89a91946000409f86d70ada38fa067c001027e179440140b5975611f415b8017189a02d2065c74f01962064224874f019620646ed87150caa1bd40398a750d1e425c1f394ce81971c543a786550d5a207437a8073000204fc626862d0602491429c879b0d9e032c1a88a3c8197179471b8ade818f19543a787150dea14e406080730e2a1d3c40e94448183001c01d40bd8eee1b041ed40b58a0a1504056c11d0b6501ce38a87ce8093001c0008ebd103a010e7d58b4a80772d2c0008faa805f000409f8601189a3f04591401baa2a2e7200ac0070f46006c006932300761f4c5a580150e6e0cc43af844d168201241a38e3715be00bc1cb82410d3625d4379402f800e006c00687d3264600ec00a83310ebe1134024802f167217a40218e3715be2d2c010834700e62ac41d28b410f4a042c0958b230b2e2c12039c11f0159010e00d800d0fa64c8c00a875f00760cc42268049005e2ce42f4876700e60a54021834f072e0e44132828b05021a2a021c01b00764c8c00a8331089a01cc14a804280e7006c01d834f2646005419881c702ea006c99180150eca00ec00687d30ebe0cc42268049005e2ce42f48a99248a4e6c34740498cc619840ba8170805f00bc03980b5003600343e99323002a1d7c5a0803b06621134024800700364c8c00687d307f200543af8b4116961d3c33c8331034e1cdc50e87db26361e943d1811f02562ac459180bd289e26ac4d889a9136a336c4ba8ca310922fbc27a827d0122169c4559289209e092c0ee891b1a9d02d6003801b001a1f4c99180150ebe2d045a5803b0e6e0e644f382411e024e12039c01b001a1f4c99180150ebe2d0401d8331089a0fc40e38049800e1cdc5a58391072e0e64889402f80360d1c01d4015800e006c00687d316961edc00389ab19c601cc00d93230076005406086610dee0adc62686f50a8618cc27f8489001a1f4c05a8b3916961e9c11c802f16821adc1a38f3d07f24c044148adf073e1b2469a835c805f01cc00a801b264600ec06086610dee0adc6268239001a1f4c37a85430c66113461480490d22001c1a38397015a20a401782648183001c06080730c02006c00687d300922d2c01d93230f4a0d3c9468c4d16461edc4d48ca30b3e042c06b8449174a0e441b78e84818301cc00d8015009200ec99180c50cc20334060862d189a0adc37c80818102375a060c007003600343e98b4b0076012400a80c50cc201cc59180c10c021e9498940c58dee04d437a40c180e6072c3198049003600ec1a7810b00e6005499180a30a8614f40bf86f907d6204c0038391072e099470382870f3620a2039c01b00e600ea05ec007001a1f4c3dd8b4a816b006c01d9323173a006c01d80150caa1bdc15b86f52646150c6268633248a113405a83410d1e1a2403a86cf138902d600d93230076005432a86f7056e313437a85430c661134922800d0fa6012409a83f107f202d456f83ef1bad02d6003800d0fa62d2c1cf8bad1db1005600d9323002a1c5405a803a802b006c01d9323002a02d62248075800e3e12035c007105201d200ac0070e3239c400d800d0fa61bfc0248b4b00764c8c3d1834708922e74409878b002a02d401b8e01005e1edc1db89a90722328c085806a816b001c1a38b4b1ed64c045d28a8d0afe066c15b837504ca0ecc33d4015800e006c991803b173a0d1c00687d316961e8c32d8fa7002a54547b58e8326023cf203fc74904f2262a035d2cd1645012600d803b01064c8a00dc001055a01ac00d834f02f60ae433180490dfa36a475a4049800e0004156806b02f21d4402487d1037101260358001055a006c0bd834f02f205cc02486eb016901260358001055a05e43a88049003605ec331834f02e6171403f80b50dfe1b8c2ea93f70a9633a43b68b4104224b7205ac6632c624b1c03e8017232a3e62024c007012a1f445a5401b800e000400d82ad00d605cc1618e710371006e2e28001055a01ac024807f0a121984010817902e61e8c3e887c705861bfc7388679015e26ac4d88cdb12ea19b4248848f1f1a12e400d8d09056e56045a040af800e350a03fcb390fa20d32035c58900020ab41a7836b000201fc156806b2602107428081d914ad01ae03f8001055a0d3c1a580af016a035c0d18e8525f20f74223806a816b0004156807f015e0d2c0218ba8815f2f2c6d4829480ff0004156834f00fe141c37686f10dc60fdca46821a80ff177c00082ad1eb6295a024c17902e6142433086eb272254c403e84f7002d00de15b844529f100c63908684805f001c5a582670ede2ac41d58b23143a000409f856d0e42200c3dd89a9136626d42f385e30bc2328c66b8959109218642cf8ed7140e190c08684b9005e2d0461a84c70446157469d8925124e24a413e82df10e2214c32782490546219c028833701d900be3aa8f7280472acc008c5b720c237b40918e750a8e122c92b8347041244541cb40098f760252003c0070af201fc00880070af200248ee81e280130044004800d0cb6115c50984d504d65192004c5e1000f0044003803700120314018804900462b44587833507f616ac14e8aa31fea558c55d8af7134a23d447b83cb11a23a3c4c981f90ca63d42011c011004600bc047c3a105cd00be0118049006200dc00480c515b2))) (q (q (ReplayFast.packedGroup 6 0xdae015851286d31e8c20a4363a5b625e21add02901ed08663eb8218869b17146eb432f8fae138a196c39f21a10cae7b5812682d7499424d4001800205aa18cc3890719039e01480e6862b03e421f430381f23f72180c3b316e5017602e899e85d31f5c30e42e7805a228216ac02b11150afe1d982be80b70d1402d42d38cba4ffa12ec3b704b90b0e4998140856b550c04a42ada4da0052152c39f0365097609182ac81574ddc055825c8547175400641b3959e06cc56982a3054906ce1d58a9d1f7a0e6409182ad1e8a0ad4120825705a61cdc0d9937718aa0d1c07c8975159a1a8425c82c3279210e4aa142d39f7a0ad412b83ab153a0b4c9bb80f905aa2b847d4881885ab3ef41d58a9d0732048c24282ad056a0b4c9bb8347159a095c21c82c30cfa3e3a169cfbd04820e641d58a9d02460ab47a28433070e0b0c25c87b7136225d468842c39f7a095c09185b327ce3c143db95431862003215ac3991f7a0eac54e812304ba0e541a380f903660ad42d9809d0c021edc4d48c2f14de113ca0942b5868e1ec41cc8fbd07562a740918485055a19f47558f8e836710cc1cc8fbd07562a7409182ad1e8a1cdc0d985b3097215243db8c2b0ba626a43d18c5f2a850ab612d93bb072a1ec407c84d527fe06cc2d942a58732164c77482a515b234042c98fbd073230bc65182ad0b36167c25c810b072a4eec1a380f91ec629bc3b4941a855b3ef41cc87a514660004aa18a6f1de62002152c5930f6e3b8c4d4810b185e328c1ca8c3508661e945198d0b136d0a8e2c98ee91f7a090412d8f45159e130c3db89b1135225d47bd429d8bbe0032140c7b7098626a4651915f223e1d0c3a2832e84df1b2412d8f732856344c24587b118c109ae56f839f024d097609183b70725092632b8659025108e63ec8800843700545a389ad024d01c60f083ab0c8601c423740e582520e5a003c00701c9082600383cc8403001c52941ff800e2a1a0fcc00714bd078e0038bce83bb001c40b40b1800e02c20ecc0070a35075e00384f8839f001cb0741c7800e42ba0dec0072a5906e60038d368363001ca51418d800e53120bac0071c5d05be00394c682d3001c249415f800e440a0aec007119d053e00385bc828f001c1e24143800e2b1a0a0c007143104fe0038826826b001c5a24133800e208a093c0071695047e0038828823b001c581410f800e1702081c007164103f600385c281ef001c58940e9800e2b72068c007155d033e00386dc819b001c59f40c7800e1b52040c007166d01ce00386de8093001c36d4043800e5862012cf3110be09f200dc00700023cd40218001027e3cd4012801b0abe0ca401dc6a5019d006e01d80490036009479a80730ede0004040802f1bad02061338015000204fc1948a1d15e62ce45a08adf066a0fec323839f21721ee44d589b519b6338c46e89431d3221249c08d250ace15d410b879705be22f4464886f2272371c0f091c48077006c3a78b9d006e3132017c63500020ec419f8f75025203ec06b839106ea0724a14401b80363cd43a78001005e028c04f951300760adc37b86f90f62198494680cd010103060038b4b15e62ce48088ac88077001c000813f00e63cd401d85e516962bcc59c8ac920222b7a01dc0071e6a00046eb802f00360094039833f1eea03ec2c786db093500be3a78c4d103200bc2e98007004a006c039874f0a8214ec36d86f90f360b4c3ad402f989a1d3c40c80250b660e0c1c487b30cc60d8a012c01b0e9e00ec3728419000e3cd400080430e9e00ec00d817f237e2a44372865b01821b245ce8241078e13c479a801500e6000409f8329143a2ce4591880315921edc2b683a9135626c44d488ff192a328c2e88a23005e178c2f381b121f600940b240c187b61ada01dc01b02fe1d3c32d86f71e6a01cc000803b14fa081403d926318761b2406087b71356031c19f8142818f338c19492b28077001c00d817f0cb63cd4039800115224a642448043000204fc2f28af316722b243db89ab19c6282c4108ade8037000438d801b007612943c5851f140629f45e4403b800e000409f8f350076031c02140cb8226131c1e1887c818f179459188030f6e15b47b7403b9ce23cd401d80c70002048c3d980f91bae16dc07e8fac818f001c01d801b0dfe3cd4065832916962bcc5588dcd1c6e031a065c01b1e6a000409f8c23000e1d3c2198819189a0ba430080731e6a1bfc7388185000204fc21b8329143a2d2c59c8b410e422ac432383ab0f6e4b742f189b1136626d44ba89591092190c69d812122ca09f2063c9ab136a3214424926929e900ee75e8f351ce21ec43318661018e000401d862d025219442d780cb0b1e375a065c00701ee03bc2e140c78002049c0b480d701ee375a01dc78f0dd2198433187b10c8a1c6c73886ff1e6a01cc3a780170652001c5a5844f025253e418a937f1ed603d41bc819d01ad006e738874f018e39c400d87b10cc61984374816f29a9006e00d803b1e6a000409f80cb0bca3cd43528b4081971794067401b80761c6437f8f3500e600543a7921f0196006ca2c937d1032072c0e78347174a29641c883f926020e648378f3f13562ce456f8d3508e1006e3a780cb0035033e5918d03140d032e3a7878b1c3100ee0038f350075031e5ce857f01d2313205ec6ad047101ce3a786550e2a) (ReplayFast.packedGroup 6 0x164c1cc80d501fe03441d3814301fe043c0dc909506de00348f780a5111903562c9833f07320dd406a858f083e46cc84a8525001a0a8c0e59025171a083224fc6470e76307a24dc1bb2691124e3eb860719c1123e30482d889130e34151415d8c8a057437b4345868a4ea404c44778f62198c330920a88c70e1437d417b82e611847c9817a88c30e2433086f488b70e1434a44598ca6390a1c0c7410701108632d87610841113e37a838500f906962f2812681df05cc29981a501de0e24006444d82e60ed2225c385054510fe16f891a886f1cdc1064421871a1bd220cc1730019105e1ce80d084d70054093826b19c110569c983f0880b3a1406b43f382f60ed21f7c3b326b5082607c82092ae10fb607c81290ce631342d941f983f24182064c201023a032408143cd9bda55dc83042dd85ba0f321f5c67d05390f9e1fc840f0fde049a1f1c17b01ad0f7e0bd800c846f125411b4105883e3c3c655810506ea0de41d8814887bb078c0858e8883bb050416c81dd025a085c5be438b873e0e2c00b43db8256078a1ddcfa31416034412e81428743072c0c0436f854654240064349850a11a2189c347083e3f9a142c1df03b6201a137c1410bce1fbc446813b025a0fe407488cb05b210f40ed815708d60e6c193420581d20e641cd826f028507a6142801b00c207a437f82050147113c9eb809f01460cfc02b87672a261ecc330812917020e5c1848f0f0df20eec03c81810fde0dbc06b41e980360a1403081e9040b047c75e41e98dfe007207ec07b2c0101de0f08aac803b313419f80571d7a00747ba916f01f604a406b86b10b6607242e98449101615040c08077134d007675e833f00ae03f43b28331101642fc315812b07220ec412f82650626008433182050df60eec03c81e9003a0d2207ecc4d1032174c5ce833f22de1ecc33081290b6616bc2a080fd16ee269c18080f115250b762e9876907420b721e4c65f0cba0cfc1d995d127760f221e6c3a123da206490d8a1f002d0a16929806180c22b3a105c5e30509018607482a500261a4402b87f300362b6c030811f0416180430486051e260f6c37f80130cb61d7c1e687b287b71efc4d88993285a35dc18e88e4879b1bdc3f7948d14f1082e00d8061023e03a41528adb0f7e26cc4ac80130ebe196c34889f500ae2fac2f081e115a22a7405e8ad321461ecc2db8a8b0b0e1bdc5ac820b01e502f63df89b312b22fac0ed855b2302015c2f189b5109226a465189b113261fcc50384bf10ca216c47282fd1e35018607482a500362b6c3df89b312b226a465189b11326004c3af865b13ea015c67f8e7915a63ba405e9183140e178c37f886480272b3c030801b15b6004c56b80e9079a1ee44da8849136625644d88c7313262b64ade89f500ae034c39b873b0e7a08a43008609103221a413e8433113a15541ed83250ee624fc6c643db83220f72114c55b17d608a48c081db07bd018607483cd0f7226a46518ad900ae0f6c3ed8acd159e3744569827b00362b6c0098ad701d20f343dc89a91946015c56c8acf1ba22b4c2f08ad113ea26c4639899313662564069873d0e76156c1ed80610972447427685c90ab62fac114918103b635d43828058835b1cf439d886904fa241c2708ea10e0a1dc40d643db80362b6c00980e9079a1ee44d98959135656f402b89430ace15b45688ad307c612e40308acf0ada2b4c1ed81e102462a721f1c05700362b6c0098ad701d20f343dc89b312b226c44ba8c7313262b64ade89f5187e417c39d8acf07b644740ed81df107a0f7e13e83dd923635d21edc5c717d50f5e0f081e680c316cc0308601159e361c54e43cd836603a205ac81d0c721e4a009c01b01d22b6c56c89f500ae0a94567855b0f7e26c44d489b3132631cc65189591ba22b4c00980d30e6e0f5c05a86010c8617840f08ad10b6e2a7205ac6550dee1bd41f3881901fa533c05a8f4a81a7156c3bc877d01a6130411486090a320a162f3883c81a7156c3be831d0596351427684e7203e4aa41e6401381d22b6c1528acf0f7e26cc4ac89b118e6264c2ad80570026099c14284ed09ce034c165877d203e4aa418e83cd97d6182430285e700b1034e02b83d70caa1cdc069867d0de90a1602b8acf15b203a456d82a50f7e26a46518dd115a626cc4ac89b1132612e4260828507ae034a142c55b13ea1df478582298ab6190c2f1828481a7004c02b8acf15b203a415287bf1352328c6e88ad30e6e19542d883db0d1e08a43d980d3017e4532009c057159e2b640748adb054a1efc4d48ca31ba22b4c4d88c731326156c55a83cd002650dc24887370dfe139c32a84b907b72d6437a851d179a1eca1ebc5e50bd10f3655a8adb1d3e351437f87370caa1bdc35689c521e6047a08cc119002d0f2632983d6878b197c1308d56861f29941878182878326444b0404f80c6013a1c1c3b113c5095600a825480070cdc00140c588fa031218cc3830631016e32b805a877f171431b401d8b8a00721ddc5c50a1506062e2818087731714318400d8bba00321dac5d9001905ee0bd800c82e705cc006417982f200321d2c4fd00190e7e313800c871b141c006438b8c4600321c4c50900190e16280800c84d31f7c00a8b6480bf1f5c279404f80be09a2013c027009d095612a81268007000c48c403b8076049a022c7d70089)) (q (ReplayFast.packedGroup 6 0x2b3415281528193026c01787170fde0fe49c9842302f6046408e809501d2040c04087d7030a03642c78491212a26fc0668dd10c8e032449e835518950616081856d0fae080401780e9023a0d1c5cb80cd1ba2350432383cf1efa032449e843d087607dc5c28ce3073636e208cc17b07720a943dd89a9194604645838b251ba252b45a14119854a1eec4d48c2f02f61f5c63b937508661cdc7c5819f069e06142c5858f021e42542908fd9137e0adc1f284dd01ae153408c41859f1603cc0c2419f8cc213fc37a4185821e067c8488de323a6161c0e990950a423f644df82b709ba098a0bdc385001a059e0bd81790ea1026e0ad813f010a00bc3f687e91daa0b9437f8b6d030a02840d1819d0fae163c84a84b11b76176c010848302ce050408e813502060a2421c8fb70136275c4ec899312b2178c4324167810a0a943dd8ce113521cdc6178fd90d0245a415d415b827e4f0a063cad3159a185c80d40a3a95a0332050c1a3033a163c84a800c80bf42546dd86fa808f437c151402f805e028c0b38425084e031c02380ff17fa017c02b87bf135626a466d8ca3067e16941d982110142042c9668b1b1c6e163c3228f0c81430e441c9845126fe0794141815080bf059c8d980a3008e2ff407f8425083e0fe4017833f07661eec4d489b5185e328c424926d027e017c0508c7708d22c1c59281d51ba24b345a1810b14b2541a050c43302b640245928fb715cd017e3918385054600345c681cb0ea20832023c167008e015c05081672366043c31a823c808f059c02380a100bd04362a886050c85028619f8427083e45bc7ba80fb0f6604a405080d680bf059c20f91b3084a0cfc0d580470f661cb41c286631eea0a8c094839f0716094c7d7951680bb26ac4d489b3136a23746178cd7109227b42338469220a4b040f081df05262a7a023c1672366143420f83f9014600bc087823d03d6011c3dd89a9194630bc4d588ff037e043402e87d726ea10e402f85351e562b9a02ecaf5160e2c9421a8603140e4b3484684bf00b906fe4d489b5185e21246c0810c808f011c2c541ab827e49b2086caa5153e410c559405f887a10ec21c82d915ce248c4f7810d00bd066e61386748303179c16a82c71a7619040f0877f155902861d081810b6602841bf415b8c06181c59240a3805e49b40b383f9083e031c3f38081028204740518057281204d42ad819b020608042b69253019a191c2618dd11efa2ebc2f38e69128234f417d81e103b61cec4c9895502b606aa0cdc33f172e0072051c289012a10e43ec80a30206342c4ed88491b0603442d280ff05121f6468589d51d2e02042c78491212a21aa051c095067e2ff47ba80fb0b1e034484a8d8303fe584200ec0a30039059e19f862f1eea1fbc90a92652391031e8d9841f0e6212b40b3806d94ee163a023c38506dd00fe7ba80fb06f100be1cc833f008e031cab9802f033600fc451402f8732011c0639573067e00bc7ba8176805f011c063957300da112401740a5867e089c14b406d818e01b411b81bf00a60e64023957300f20cfc25d87b3049e0e94052872d274e08ec54b858f094e04a40bb80d719e60602129c75126f508ee19f8371052e0c1404c848d0a4e1e443ca8a3e814b01b41cc8047018e55cc19f87b3049e12ec09f87e926a20dc432d80a4846f01b403c841f111a12843f641bf8732011c063957300da043c01f823c8337043c2c540c780da0cfc1cc85a501fe2a5406382270b1e129cae880d7037e0544141831482270ea455e8a41156d03561d48aca818f01b424a85a5067e03fc1cc958c814b014c063823b0536095c88d406d808e0cfc1cc91b3152a0dd41b9810100fa08c4ab9404781aa0cfc1cc806d0216011c2d28a9505c202949bf8392814b011c07f8a950b4a428c081842723660c4c09780d500da042c19f835104ce089c1d7858f11b2129c43b80b901ae044c0d381810149011e1cc80d1067e08dc1ba858b083e0a2402380570336043a11dc053018e0a7a11bc0d1074e050c1cc80d500da042c19f839304a6228a023c3a70286035404a8439046e040c02383a4846f025408e80d500da042c1d3814319f6033418680a481ab08dc06883a7028658a411a92ff083604047cd91b280db0cfc08e806d00ae502409a87b301aa03fc5fe83c90b1e040c06684910ada568a06ac06d01aa050ca048057067e0e64029823b05ba066c0638cfd114508ee19f80d502861ecc3228057023a040c2b6823b04824b7c0b4423b873200fc19f8393071e0734912810f151d00fe129803e81ab502409a8057023a020419f839904ce0e9c03980d10b4a03fc54a82e10476066c1e28103019a15b42618647243a168413889410ab63c92036c33f0732035408180470f660e940a1865b00da0e9c09180d0874b0cfc1cc8bfd00a612ec20f91b3074a163c54b9095094e04a4151839304ae0e2a1d2c33f22ea0dbc14b83a5013112ee19f839906ea1fb43f7810109431cbc09f40478336040407f8053008e066c0809215033603fc06883a702860cfc1cc917511460a5e12982971aa50c1619f8585094e08f40bb8253052f0e4c14b81cd060a114a0cdc33f07320dd420f91b3084e428c2c5858f01a2129c1d38143152e05dc0948f090302035a06ac0950732029419f897d086610e4144841f19820dd40cd9214814b) (q (ReplayFast.packedGroup 6 0x15c34880bd141a2bac3ed833507f6023c58d87bb0ada180c4d589a919c6250c6518d2506be07cc503911708fe10b444b40bd801200bc152801f011e1eec4d58ce31d26196c3af806100ae02f42b68b9700fe2b9c5cc912c817b023c32d875f00c2015c74987bb135626c44d48cdb19c6237464a8ca3180202f419680c70fb60cd41fd8e3b1416250c1af809b01764b3455e8b9700fe2e6204dc6490fb610b4460809b2271031e3af805715ce281c25c8b9715222e6412089f6817b006c02b8aef163e282c5038ac5013f12e412d8a908137178c417401f8012007c51c809b013e16dc5459059017a1acc241862d149502f62db81a90b5a16345ac40b9850a029a04fc009003e00bc04f40a78bce190c096848e8147031c73a409f889239d41a38a3904f63dd480b8397028e095c1f68c4d17822e7204dc34705b9025e10b8d3280e31eec4da8849136625644d58cdb1a6619b41a992a4808f1eec4d48ca30b36131c4da8849136625644d58cdb035a126c0ed84548047103448d401f80124e2c017806100ae007c0a0811d0102040c09a82010046028a01ec06107320e6c0b489e6804715b42ad8dd10986191c5d7893d1cd2178c66d873d0e7612d4142401f803e00bc152800927161ee44d58ce3008e1e9cab08057007a2bf458d8023166900f600f802f054a00249c587b91356338c02387a72ac2015c3d189b312b226c4639899300c20db401e8af9163e178c5f585e703b604b4a568b1d10d2034a01ec7b9135626cc4ac89a9194626c44ba8cdb2716015c2bc8a07259a042c038803d295a2bfc263834708920e5c749839122de09041329385076e06b430c8aa080e352b4a36405f8e0635b2023c02f054a00249c5801f008e283457e8b1b007a2cd2023c02f00124e2c15287b91356007c4d98959136225d4639899319c6336c0308057295a34841a387b30c8a011c57c8b1f163a178c5f5832d093e034c39e8284808f1ee44d48ca31356015c2bc856d140e4b342f3896f128651b419c803d15fe1854263843f022100f602b8023a2a202f200fc02f054a00249c587b9136625644d88c731326015c3008a890c06281457c94ad163a5764069400b801611ec3cc401182e60fc2004c02f00be004400f8ae1012a0ad40928af5167602141fd8009135626cc85c8ce312b234941b680230fb600f2011ca2115c215e43ef8023008e2acc30081e101c2026a00fc01100be00bc00f807101d20204144809707320e6c1ce814301a209742db8b570246416c06684b90a8e0efc00c864703a227547318394812f047401782890c0e10e407483350fae15e465c91930032015406889d513b616dc5ab825d11a225cc42484b9019a4a842f184030c8e3a34001859080e300bc008801f054a01c45718c57003101c602f802f0022007c15286070fae1eec4d48c2f003229bc3fe8aeb0e6e01c454f85b716ae416c2a3837f077e027c03fd16f03f61eca038c7bb135230bc00c89f9136625642f189b5109226ac67187d703c2032467a8339012e00f4577401f8022017c01785790fbe011c3008023003e03440a080e901020a241ce81e107f6463c47a88f911a225646988eaf043e026a00fc05f0022008c01782a50f7626d4424801f1a9a2b8a00fc02f054a017c00887bb136a21244d98959135230bc0238601073e008c7db801f153d008e8519059212a0dba00fd16f03c233d457787510e2e11843f780f902520fe45cb846900e210cc70380488023017c01783c7014e00445708095056a008c0428b07025e38d40f0876f136226cc4da897512b221240868717068e39d4a56827b0c8a2d0c00f87ef07f23d5c237843305de405c1cb85a7028e0a2c0d3875100e1007e30086090b6612e434c905f00fd0046053805f003e020400880b8818f19841e640b98c0e00bc074811d278604fc38b876f0fae164c068839d03c20d1c73a94ad04f619143308663019a02e474680c713aa27644ed8e9712e6256442485e30c86153c1f38f5708de10cc21d8317072e0e441378241028e0a2c10f893a818f0d1c0f086070e2e1f5c017885f10021ff4174828f08661cdc43d87ef072e0e4408b9393028e0a2c143879b0a9e1484321858f12aa0364637401fa78604fc38b80a70fae017c01782a5018e16dc29f8ce10e6e11f400f40c7805e0a949e1813f0e2e029c3eb83c700be1eec4d589a91366338c47f8c2f19ae25644f680c710be20043fe88e108661cdc3f783f9272614340cf834f017209ec1cb8391028e0a2c143879b0bce153c29086430b1e4b0c96080d921d227a40a9821f03860484448827d02ca14c421840c98bce1f5c0f09111004a01140908557043e3a446c840c78c0e029e02f802f008e0e7c1c593c3056e04fc1298717070a4e5a04dd16b04e5011e02383b5054616dc84890f480bf00bc04d80c900be031c5708095056a049457a8b3b1a360fec3ed89ab007a029a063c05f0192026c01787d70e2e031c074810301020a24100833507f610e47db831b13a639240ae40c781361c5c02f87d7019200bc15280c70f7626ac4d48ce3185e328c9ba8c772afa54043fd80f3007a365c1ae40f386661eb42ca8335172e544202fc0c9013600bc23c87170fde0fe476a80a108523afc16b82e100be163c2c380d906de043c1c4814b029a03cc3318b870f0a0a7c02a8f650512) (ReplayFast.packedGroup 6 0x3934053811b027e017c5068b1b28e62bac86087fd100a0d1c93687a7086610ec1528ad70f7636bc2fa89ab199e042c671839704b62b040a28c3680bf04fc04287b7199e49b4152805f0f6e26c44c9909d1356310c0c28163100a17d421e843b00fd058e3db89b1132642744d58c43030a26d44248ce30c263ba40a9c14b05321fe40a6c83d242d017e308802b8aa630da003c0a70236196c09f808500121cdc3db89ab136626d467188dd19ae2564424926d054a017c0158a0d15ae001c7db8aeb068e00b40a683230816119c237843325863ad416482b70bc20e2a016c7410e7e009413e87f703b63a0465940078e82180430987f50ff60e0400388bb1552045c1648aea80571edc4d989591356338c66d81530e0a1dc465983810b3a00a6016802900564c3c4fa41538f6e26ac66d8ccf0e821cfc96d81530bea063421e87f704fa052c0a6806714e22b3a0a9c7b7135626d442486130ff60e040a98323240608820a9ccdb25b6167202fc73724da1edc4d48ca30d22054ca4184b900bd054e3db89ab188606144d989590e821cfc0bb81530e0a058a0a9c7b7136625644d58c43030a05dc2fa89a91946336c66787410e7e063421e87f704fa09e40a5814d12262b4c033856521520f040a984cc831b1edc4da8849136625644d58cdb0e821cfc40084b726164a7c1428454830b329450241778fea052c77440a7823604fc0428009161a029c76e80ef10860a94249835b0dfe1b94210838b002e0b241ed40ef94022c243db860d218226ac4d88ccf0ffa201466d8ce3132630dc156843b213a154c1528ad105b20cb414c812c814f0024586811b010a03bc3db87410e7e28043ef89b1136626d44c9895910922bdc4d280a719661c143818773129e0a148c087fb033211aa053c9b312b226c463989930e821cfc39b8a010ab650dc6ba8cb315760c8c1c0825b04ba251c8778aa30972078488e8cf5014e17fc3fd8199249103be32d8b090f6e18344d889b31f6e264c4ac8ae501de2bda0b1c7030ee20576142864281df1cdc7a9860d0e821cfc5008cf5045207540f080411546108c077411b9a0a196c042815d1c9a046a0aec00916221cdc3db89ab0bc22c040ae86ff02c3118422b415d9886336c59a8c5d218e490c32586490be2494c56d821f01cd054e8d18ba2829b17d42f881208297336c671832d219a3cc493984648233087c42b4117866a0fec8e88d2480170a3c16c88ff19c6336c3eb896f06da11cc2c8800b003d043e236907708d103f65b680fd0081043616c8923051e191c2b28cdb12de250c17a801f0932143c24040f388760c7427a8191232220aa070c1f70495008e3dc89ab19c6336c13e8203170a353c01192ac81932aec9149246817f13a4726408799b6310c4a1962117ad01fe13e806d907a246c3bd405f96663464877825b00e501369f48cfb039a0c2a020cb6d089d00be2228eb4801300bc00486550e3a4554123806c805f02dc004401f866e0bfa004c00900360104040804d019a191c017800900c2007c14483fb066a015c3ed8141026a017c1cd839d028603440fc81030ada250c480889912e2263c46f8b9f0bce026c25a807f086a417c39e886d031a131c84e882e80ff191c2b6894312e201fa02fc041026a0134017800900c2007c14483fb0102015c043805f11e6254c20180c90b6e41841e68a8b0b1a02fa064c0d103c2050408e810d03c2082c237405f801200bc03080410102007c144804d026a03341fd833519c60d7410b805e81371f6c0b0949480bf00bc0308cdb096a2374323833500ae1f6c0a08e991286031c02f811c810f033432383fb066a1f6c0a081030ada250c44c88f312e22e7c20180bd0bce12d403fc44300fe1c0c48d812d04fa21a42648c3e80ff191c4a1898f12e214ac105877e809b00bc00480610082007c026839b00fe050a026c00900360104017800900c2007c04d88af010204d4047875f0cb63a4c043807f0286491c120804c80ff096c03f40878d22087404340bd886a470a04dc691005e00240308041003e0a240408ce31416021e0b4807f811e1d7c32d8e93009b01fc5484041803e00bc004806100ae15e43ef82a5017a026c5758b330fb60cd41fd801b166a1ee485c89ab136226a44da8ce311ba3a644c989751946212469284030082021c94f8d3b059e0b0421a81e1009a0f6411988752389021e3228d2501b20fec506805701921ecc07c808726da2aa42db81231f59021e0f98087001e0ddc192898110d21dec8c88712819307cc5068b1b0c06281c88b80870d1a10d4817404188060fec19a87db141a3ff427a857501921e5c020828f059e0132064c7db03de173c1ec404186ee0b7c020889a818f0cd43cb882f117a0d0c09b409b817a00bc152801f0012018402b87b9135626a466d8ce311ba328c69080c90fb60cd41fd80c706da0d7c32586472b22026c0b1936d0176454c55592cd08660edc513941902ed0326017800900ae018400f82a5017a006c3dc89ab19b634844d98959136225d4639899319c62bb4577832d15c602e632380d30e7a02e2063c06107f6426c19a80570af2338c4a1836d1a4a0d7c2ba8573042e1e5c1e18875018e1eec46483fb136626d44ac88490806371c2348435051e181417b40b98ab6017c24f80b8818f077c6de40bd805e0a9400f800900c2))))) (q (q (q (ReplayFast.packedGroup 6 0xea41d5814d0fb204fc003414d81de1c5c5758ab7153e1edc15f89b1135201ec1c2813b12ea30bc3008011100a2e3421b413981de1c5c3ef87bb135230bc09c89b5109226a461789b112ea26ac66d835115d627e42aa814d096e056c5ee88050bea1d0c415834882b70cfc30087f5262e30fc25c86350f6616cc0a9c661025105364da88490aaa27e44d48c2f028b332479895df08c902fe084800701de051415287bb135626a467188dd185e052c56c8aed07f61f6405f8fb682971c5c3a68160828b001c077925315da1f6409fd49d02771c5c08641399f6e046e300810d88965802084c00701de1c5c0048ae501e62c3c3ec87b7135626a464f8ce311ba30bc30086110c26577c04888c1022e112cb008ad081e729648f140ef8e2e059c0bd834b068e4e4c1f883f5088e0ac400b807d071a1062071c1df07fe11a206ec6470f7626a461789ab0486094466f862505b1029e45380e280ff215c75092dd1b2e277202fcae50c0e406a02cc9b112ea26ac0048b171676001c1cc80d507562acc52c8b4300221cac5ba8d8e80230044027c30f071501067988943054e030c1eb8642805715542ce401194ca048c1208f330b65001e09f90330082001c0408011019a00ac00480f7026a02140ad8289087239346d389d513ae276474b8e8f1326256495a811c808300440038081019a00ac00480f7026a04fc04286010c0e1844309926d01d20104144844b089a4e4c09f8f368083191c3ec84391c9a0cd41fd89d513a6275c4808e9711a225cc46e89930ad215ac25a82ab07a6427417981dc802304fc8198085000e004409f80a68023001c00480f70bc201644ea88d1000e06ac040800901ee04fc00893c301d20214144843907750046020805913aa34f44e98007035603a4040800901ee021408185f50aca357c8fb801100be10e4027828880bf159446e80e90282013c14491531ff643ec89586491475013e69f876102f2073c1a3807e8023196c0038085009e10cc21c8289068e0042027c007001203dc0d5869100be01644ea80e9010204d406e80848083001c100804f0356002407b813f27860102015c13f206600aa03fc3f70de2003202cc02b000e04fc042804f014e1ffa027c007010a04fc21c807e808303a41448fa301a209740b7402b800e020400480f7026a021439b87390e7e033432d802b00be013c4ea8041010a04fc00380cd014e03a400480f7026a0374003805901d103761e580cd0206293425c90ef04820c440b4405f81d2033409a839b073a04740ec814302d203442ad90ef04ba12e4081820106ae42a2027c085027e001c053804f00bd029e3ec807fa7860a2202fc007026a021439c80cd0cb61cdc00480f700be0106219843905120d1c2f080119ea60104211801080bf200404240598012001c07b8135028204fc9e1828907762344430404f81d204d439f86070fea1fec9e1828907f606d431e84688057001c04281350e72494c0664007827e40cc003813f010a00243ef81ab054a1ee44d589b11352333c66d8ce3132630bc69080a700be00ac0278b3315ae17d402c8ce1100a30dc5ee87a7087a17c42a982d90122110c69c883d06d622ac205827e80b31ee44d58ce30bea26d442489b11326184430980590f4e1fe49508465063a296c8c8885480b3184c30885f5136a21244d48c2f1362264caef85f11d5220f4165840b02f9013e3ef8009010a001c0d582a5027e029c02f802b0f7226ac66d8d21135230bc4d88993199e427403f87b91362264c84e89ab19b634844da8849135230bc67186110c26054c30986110f7226c44c989a9185e39344d58cdb1a4226d4424897515b256f4a27804f01e61192015c2a50f7226ac66d8d21136a21244d98cd7135230bc4d889751326338c6678b0d161e28ac56880ef213a0cb4a278d09097201646708bdd100a1e9c21e802b0045016630086110c2616cc0858123154607846a8813d107a016421d846c80bf1ee44d58cdb1a4226d442489a9185e26c44ba8c7319c62c4459a8b3d15b6191ca27805f0b26037467085f517ba121c3d384b7270204ec42b88ab01c7358c12540dd8c8e30ac6718cdb0c2203743d384b702120a649c0812d10ae243c7058ea081bb191c6158ce319b609443ff95df0e4e11cc2fa85f10c51017e3238b110f7226a461789b112ea2a2458f8bdd2c26017a053c009010a001c0d582a50f7226ac66d8d21135230bc09f8c6521da029c39c8b3302961f649e18aec814f06ac04280070012319415287b91356336c69089b5109226a4617813f166a2cf40538fb727862bba053c7450e86184c3fd855508c9017e2f087b9136625644d48ca3185e26ac6718cdb15122c7ca3e8c350bea17c402f87a72702088c0ae405f9e620432003c13f2066001a017c71d0dee1bd44e294cf21e5001e68280850012029c0038e4d00be03745758843054a1eec4d98cd715ae3934575865b1bfa0d1c071838b056e1d8c01740e385920f7455440dd80be001c053811b027e021400487b7135626c4667926d19b6338c4c982a5213a00a406e807f900a30dc2fa843d0876154c03f40dd8c26184430087b71362264c84e82a5136a21244d98cd71356336c0a2843b0ff20b640a5868305922a7487481e3021604e409e80dd01c601642ab91f91d4d051630986110bea053202fc085000e) (ReplayFast.packedGroup 6 0x2400082a5008a1eec4d9895919ae26c44ba8c73132626ac46e8ce319b6000c03080570fe628045868b0f001e1eb439585750ae60db405a8b11017201442f3801880a3280402b81a70c12076c04d833105d62b942bf84df05bd0066004800300ae280400080610fe61cac67187ad06da15cc3d288dd00322b9469282170bc6031a00cc009000602d45888a010002017c0968050801f000c00d800300ae179c00480030002018415280450f7626ac4d8899312ea26a465189b312b22c44586805719b631cc5008b0f19c60cb405c80591612335c00c87a7001e0d1c02f812d00a2069c1988b9d010615fc62683f917124e4c76c819f245204a4339405f8a1a42749c987370afd01462248347109e21a49c2824113ce0e5c08581231546051c0f0813d04ce014200cc9ab1362264c4ba89a9194626cc4ac8b11161a015c66d8c7314022c3c671832d017201645848a2b136a212447f896f0032250c7fe833900be069c045808d0c12076c198807122d615fc09083f905be11a423a879880bf26ac4b785e3136a21244d88975135623fc090812d199a0b7c4348165270a30fc262847b107a09f403782f908d901666718cdb161a0cb45878a2b1402015c30192cd140e179c023810b098e4e1484e8241026e007c768800e808b001c0048b0d001200041528003008a006c58840458f7626a465189b1192a015c0228a910972281c0478b08808b090412d80c8803b039c24b8360803328ac7fe8ae4801f28ac9518ae480030004004800b81ee001e08a80028003573c0018057001200042f08b0c8003000c02b85e124da0cfc00183510fe60024000872b0f66494c31a81e9003a198458792dd0fce2db407a8bc680030024001801b0f6e26d442489b1132626a44d5805700022b943ed85e30bce2c44936833f06a238ec0038b9703d200745878a2b25ba1f9c5b6894304220dcc5b58399154609640c0400780020024572800300361edc4d480570fb638ec65189b112ea26ac5888a011612180c50392cd24a62c3c51590f917de131c4a18111067a10fa000c33f0006002420f844900020412001c009001e01ec007800905c6002402c82a50f7626a4617800f000e1c5c3eb80030caa181c63b87fd08661cdc00580190bc2017a00cc347018a1052005c6551e821b3c0174003854a1eec4d48c2f0bc22c345688a010c0e1f5c4d98959135623fc67185e70bc6002c3d685cf0b9a0db4218812d000642d4022400b8bc6179c3dd89a9185e00642f08ae5161a2b4450082e90fae181c3fe885f18ee26d442489b112ea26ac671807f161e28ac5dc821919be21c409683391d86102c005831f2c1101fe1a384330f7626cc4ac89a9185e26c464a876f0d222964372837b157648a42948cb519ce005c584845d02562e2c13b4059801e002402c807b8bc203da02cc00f00120b8c00780070012178438b87b7135230bc00c888d15c9013e1818632801f001c0078ca901de195438b80f908c20e243a986fb2a4e29e4706878517e1003e003876f00121f7c02c8141012a03dc04080ef051210e400780e900f6013c1cd814314b2033411c864713aa3a5c0ec85f10bea19c408c866c809f03bc14483fb066a025421c87d9009e033411c864713aa274c4ed88d11202237442485f525420d742b58c9c80f7016404a800701de0a2421c800901ee003c0748fa301a2180410081230b66013c33e82a2809f03bc0798288801f016400380ef0512020404a87170ede002419f9253019a191c0278399023601ec03c850d070a003c225800d0f660e2c7978faf202d003e21c823913b225644ea80cd0fb203dc0a08103038e15945268d41079e0cf419d84c7001e24a42ae8cb30c86078403f404f80b202040039253019a191c04a80ef051210e438b8009014e08e44ed88490fde0fe46c1815701a204ec027807f8472275469e80cd0fb203dc0a08103038e1594526859f067a0cec065407b800e1c5cb004059800e03bc3b780090fbe01fc5108b1716762bd407987b7168626ac66d8ce300b20a940928ae106da41b41fd835f01be20e42f8885680b301fc004800701de2bd40798059017e10cc38b960102760e1407e87172c020e1403d80ef01ca0834184937a80b301fc59d800701de2bd40798b430c8e01643db40bf96761edc4da88491356336c5a180ef15ea038c2aa8b3b14421c5c3b787df2c02143442b8b751d41029e300813a80ff001c077876f00121f7c03f84392a0210ec21e89f915ca02fc1528acd0f76052c4d58aed19b6338c32385f501ba1e9c3fb84b706da513c0968857090e029a06ec6470f7626a461789b112ea26ac66d8d9501ba0a3c232801f043e46ea05fc0ef0872494c57687b7136226a44ba8ca3017e0eac54f8011262e56e205fc43901de494c57684330e2e02fc08487f7289e0904b00813b070a039407ec75103960032072d601070a01ec03c833f08c203f4106866301ca2e32084c33f01de1c5c670873708c25804086807900f60e1407e820d26f6198c5c6830901c902fe19f84330ff64c5ca2782410c6a1ecc0a9839680ff001c07787170ede042405f8139054a1edc4d489b5185e212403f87d900aa3edc93d83071992099c13e88c50c7a043a03fc7b7136a21244d48c2f1356338c66d87df15d62b344fc8555146e051425b807e827302fc08480070272)) (q (ReplayFast.packedGroup 6 0x34840318b4f15c2001457a85e500a200341da8389071a0d3c05f838b002e30a40e88295080902fe00089ab169e00141a58af480c7000400a87b9135230bc4d889751356321466d864700c62b7c03d8f3100cb17e401740638ede02fc06080150f7226a461789b112ea01a43238d951e6209f446282d9129226d442489ab19b6018c032840d03be371c3888de8818300543dc89a9185e26c44ba80690c8e365479882d910e226d442489ab19c6336c2bc80c10816087c9c08ec308e20ce480a8e90818300543dc89a9185e26c44ba80690c8e365479882d91356336caf5812c817f17e400a87b9135632143238cdb00f626a461789b112ea3cc401740b58e3205ea005c34b0015029e1c5809f871a0a7204bc00b00a20d2a049c015142251c458e87bb135626a46428c2f0bf217dc4ca885f012600543d687bb1356338c2fc8c85132a17dc090885d042e0d743f18082812700546518c2f1cda56ca046cc59011700544e14087802a1ee44d48c2f136225d403489ab2bca191c66d8c8500f626d44248087258210f4af3842b021d021e00a86471b2a01a401780910826508a03dc0150e1a1f94166866e806b1ee44d48c2f065e17bc090401f803e015c2f2801f006a1ee44d48ca3011e000402b8b23013e281a01ac0350f72007c02b865b0ebe061c00089a919461dbc5918a07097201cc35b4071800212e43af865b1352328c4d588dd00c2015c59191bf0dfa3ca415086011e2610cc6948015066a31a201ac0350652007a01ac001003e006c5a3401f803e00d43b78084806b007c037803500e201ec00a87b9135626c44d48c85000a264c6178ddf0bf22bac9398afd0ab6022c0438b628117005404940878dfe1c1c75481a700fd01ee00a806f003e5104038c015003e01bc3dc89ab1352338c46e8c2f24e643347988091118252b4022c001002a2bcca7f8116806b1794000801f16721ee42498f15136226cc3a0899312b200043038a1d04522c1200fc00100de01145a78b49160e1edc4d58cdb190a338c2fc8a59000200545a78b3b132a2884565821d24d600d409b801f081e0d72022c001002a01c4022806f00f62d1c50a840f0f72333c13a8f3f105a2bbc37f843304b60d1c21086e5072e002c614800680ff108422f407b94b201c2033c001002a287457994ff066a0fec9ce8e4d1f6e33240da8781006611a41788207118a0c9c0318067254242f41494071800200540388b39166a525c79f8001026601fa038c001008a01bc03d8b47142a599c56287b9043a103c6d689ab136226a437f870d0e16338c64a8c2f194601c437291fd06ba57d409b800b1a66007c41991b1163d01ee000801500de04cc03d86e100ff1bfc32d874d0dee1bd429c83e1075901ee0008045003a01bc5648d350f7226ac66d8ce300f601fc19590990f5612448b8836080ff000402a8af30dfe1b94005407b800200543dc89a9185e3cc43488b2328ea1ff442f807f06561ea403d407f800201bc02a8af30f7226cc4ac8b05136a21244d88c95143a01fc28c821481070054370407b996a0dea022c04500f6296459a407b808a1d1c3dd807b008a01bc4d589a9199e32140028c2f1946296400a89950bde28545778f61105a0ba437f870b086610ec372812d05b2096c1a385290c360e5c00b87fd025614d40ac407b808a000452c8b46808b011400085e51671011602280010bca2d3a022c5e5000201ec0378691003a15e450e8ac91a6a0cac3dc819b0f56192c32489ab13520b6c66d8ce308e20fe40ca808301820db40908137068e0b7c48480db1dde2ac40228b23059237b426b8f3d077d020e000849d160901ee2f2800100de2d1c69a87b9018226ac4d889b519c63254424851900fe01c403d407f80022b2437f82bd263a288c11f84330482083c32d874d21de4c340ba407b8002287442b4071832e06641b2406f8002005456b8adf00de1c043dc89ab190a1f94a568c1280df2b6c52c94ad20e9011600a8ca3185e15b496c92331cda4a1c17e837a803b000400e80428067005481e4029a21a132a00ec015000200a400e8ad1161a2c54a208b10805f00540c740298002010c1528001002a00745688b15161a2bdc3db89ab000a2b9464285f9132a26a46178ce3199e280400d8b170bee04b45b187e31e6222d4969843b05b20d64a568b0e803b0a94000962f00de007400080150f7626ac6718cdb143a2c141be85f504a2268c2b085f1008a1eac324836d01cd00763dd89ab19c63214019801d19b600a4017401d8f560072037c001206900be00a802e803b192c32485fb003901a600a87452c71017e00a8621193e06dc771405980d2048448582df0946025a028c1731ce2059a022c015010d00be3de89ab04a200543db89ab190a265466d85fd2ba6048430f8cdf06720b9c86b8d3280330a8c1c483f2802b000400a400f861e097c532400b8716001a004c3890539001e24483b502f2005a001c5671e750006004800b0002001ca8680028003000c02b85e1000200240018061054a1eec4d58ce3003255844d98959136231cc4c9800f000e015c5878b110e3a1954017835d042243cc0c58b590e6e034c57b402f800e1954001800100c200241fd8e7515c900661998ca9000d003e00386530002000c004871d0ebe05fca678459005d001e0018007001201ec02b4007800e) (q (ReplayFast.packedGroup 6 0xa0206fc009017e03a420b80bf008641846f685470b6e1acc2c340bf854a0022017c5f924f600ba004c01b001102ce22388b080cf51a4144400b8bc2032a004c00d0012019c005408b809e17cc045406794b20022005c4b3138a425a004c009008600240ac876f001a1994004806701661eec4d589a9136630bc65189590be6046400580c680cf0024021800902b21dbc006800900ce199405985f3018e1dbc3dd89ab135230bc65189b312b2002e0c380150bc201440054015831e02e409e815b021e42a45dd80e70be21a4c00a400b8bc2002a059c7bb136a21244d48c2f1356338c6428ad10196280458781050bf2063c2078187031217dc13e89e510de065c16781e10165019e13387bb1356013c04585e10be6019a045c0cb000a2b92004c00d0012022c074405580aa0112045c095007300e4022c0b7051100e606e800513a602fa004c00d008a00245a180c515c22b2ca608e57135626c42fc85e50bee3214671897502122c9406281051442037c332876f0072279439b8369195e2c1a004c04500aa022c00687bb01be26a4617800882130d1c73a946b0cae092410483e2801300e439b80e701ca1804303843300a200240b8408b801a19943b78acd008e304c4fc8ab71cae26ac2fc85f719c6022c4f2865519ee34e2022c00d008a2b84048c0b7009f036c5668c1304e90116006804f018a031c3db89ab1352338c46e8c2f031e061c0c48091118202dc022404f801a1b3c05b8c13011a1bfc5f2400d803e0034020c1a500ad00a6737919b28b216340aa400d803e02040148139003a03a409a80dd012a09a44e08c2f017e52b41444007868e02d40288163242201f4003800d07120e34027402981be007c06e81bd012a03a40408141005208040818041019a04244e98c85000a018c14486ff02bd042606681030402037c04a80dd1afe03dc7db873708660a241a3810902ee04140a18169138e3dcc1cb8d3d1c4d042637f82a88083191c08489d513a6276c4b98c851092584c020815705b210ec3a292ab265d04263b7818f02ca04240128177020a28b446289cd043e0c9c424846f0bee0a12014c0df003e03a401481ad13a606c20d6c08101ba00140d641b1803e037c014809501d2020400e80bf035b0a2406e815f0dfe05dc52c814282bf1d3415440bf81ba001421c8fb711e646340af4029803e0254040801d0af2033401480bf01b90426385870d031e00942fc8120808304242fb85f90259005600a804080bb005402e4001800209aa0d2c001034906ae000821a8353005464f40438002010a012c015004900ee000803a80eb000403a406b800201aa018c0010061067e000834c833700541b34197802a07120cac0010d49064600a8d94831f0054121418d802a39b20c5c01514a1062600a8f30830f0054aef4181800231ea0bfc0151dbd05f600a90cc82f700546484179802a1a020bbc0150f1905d60008f2082e7000412a416f80021c820b3c01519bd059600a885e82c700047424161802a2dc20aec00106f9056e00094dc82b3000487041558002075a0a9c0012215053600082ae829700544704147800225ea0a2c0151a8104fe00095b0827b0004a3a413b80020aca057c001015d04e600081b0826f0004a9b4133802a3382095c0012b09049e0009582824b0054a47411f800253fa08dc001293504660009484822f00544184111802a49ca087c0010489043600a8758821700546ef4109802a2652082c01516c503f600a88fc81f300544a140f7802a342a07ac01519cd03ce00a8c3281df000450e40e7802a1ff2072c0150ffd038e00a83d481c3005440040df800204ca06ec001024d036e0008ade81b3000408f40d380022ac2065c001162903260008b46818f00045a040c580022d3a060c001160902e60008b22816300541ec4093800210ba041c0011671018e00a87e480b30004564404780022bca014c001002a191c074812702820a2419a8005080e25c44e98d9500d249ec147809105b221cc4608029008e1f940588a2d138e27048918901181250f40c491b6808f17e401140298002005409380e90512101c0a085f900461f940588a2d138e036c10f8e9706c5008e386826c803f00040118b390652008c56b801f1666011c59a8b3b2b8e000400a8c3316721ee44d48c2f0ffa06ec4d58c851bbe26c44ba8993141a090c7a385f90ab23aa409b918905f224440144047803600040118b390bca000400a80231672525c59d876f15ae28340238b1b0f6e3cfc2fc8f47135626d42fb82750dfe2794167873719c621245758e9106ca11f42308051069e4b0c06c8154808f31640008b39000a025c57540238002007c01180570abe000400a802300c2015c00f801d0af2191c03187b9135626c44d489b319b6264c6398975194625646908083168e12d408f80b91d7a10242f38a070ada180c2638943008e0ce484e805881070ca401140638036008e000801f00c641a40118b41167a1c040414023802a000400f80630f7226ac66d8d21136a21244d48c2f136225d44c99069010a00743238d9500d23cc413e828f1152024cb2f8b4719c2427434d806d0c0251d4011840d20c203848228f208127005464289950bf2257a031c001003e018c5a08ad91686024c62c80011682001457680bf8bca025a031c001003e00743dc89ab19b6) (ReplayFast.packedGroup 6 0x60c242824107d23b4c22987b7009202744d884b9091625d445f80290105003e2f2804f00aa0004b028cd1001e221c5db400f8f6e26ac642891d188600940074055809e003402a83ab0be62a8a02ac001061e060c091838b08a616cc0e483ea809f00040068a7f000e01341d58ab3153e2904552404d80022a542d2811b0462028403e404989b602b2023c0010762096c67d825d05a6014c0528128808b04f40d44041838652a201ecdc1000100e66168e32806f013400040338002060c5328261052203c4679400d801a00be9298000801b00cc006802f01b2031c02b8ebd007500ce00d800c805f0ca4006402d80020ecc19f85a501fe08bc984802b8b1e12acae84029a87e0002013cc651db9003600f800c804b061450040238002016c00e401f8caa007671b8000801b003400e8047018a1ee44d48c2f027a3eda00ec01f15ea003459d8b430f7226ac66d8647190a01ec93495eb136a21244d48ca3136225d446e8401164a28842f285f921b6008c0908879003a43c49739021223d00766668647086a110416c84c917de22fc2d187ad10ba44ac00e401f803e2ccca8080f30f7654045068aeb135626d40128c85109249a498e851913c9007e00f8a1115da535c20087bb251202344d489b5004a008c6178849021a119a00fc7b9135230bc32389b112ea26ac66d8c8500f63484017801e804b10e4af3401f8f7226a46178647136225d44d58cdb190a01ec690800d15ce05fc032401d83ea02c2006c00d003a03bc0638047018a020c06587b7135226d46178849060e49ec0c782d9023e00aa00ec00d0f7226ac66d8d212c0a2edc0ac89ab190a2474007c70d135230bc4d88975005e04da006c00d01de031c02380c50106191c3dc89ab136226a44da8cdb12ea30bc424819100d249ec16c80070012034c6c195eb044900362f28001000e1ee44d589b112ea26a461789b312b200240068c8524d21464200833f00920174219843922de3dd40428129051a05ac958400d99b634846428aed15ea2bac54f80692bca57cc0c7818903c220cc13e82d08013000400785a4800f00041d8833f1eea1ecc8b780fb08ee04a41c180d7033a024a002c3510003001c0008691003a037407481bd026a00241cc839b073a050c068825d001a00f47ac809508660014040870104023522006c01d05120074020801d01d20374004839b028600041ce80d104ba0254100822a801300740068095003e0024000401f800200740068095000e0364252400d801a1fcc00e8055000b007400086530d8a344c39b8067003a03a406e8005297d007600e81b3003a0004030806f15c251a4027401d803a0a9400f800700021ee44d48c2f004e009406286530ebe01c487786b700d60e1ca7b40278002009404780c4804b02dc000804702a61cd4726400988921d7c004401d8bca0004152801f28d2015c20780070f7226ac4d489b5190a338c0028c2f109202a45778af502fa00cc01b401381b200a2004c00700e900060008057034a000400982a5003e015c00380b7003a002406380c9008e02e468d83fb066a15b485c89ab136226a44da80f919c623746398ca3109219542f491fd013602f4108868f092203040ca859709d6185405d813103cd0076000800701b23af2004c3290003001c04280010272010c01c80e880030a9400f8007010a000406380c901e602dc08f4001854a007c00380850122001c15280010f7626a46178085058a00247af813303760a943dd89b319ae27b44d48c2f1356321400e817d006d007615280070f7626cc66b89ed136a21244d48c2f167a01dc0c38197045900264da884913563214152801f000e02dc207810511862bba000c001003a001c0048084803b0a9400387bb135230bc042805f054a001c3dd89b5109226cc4ac89a9185e26c463989ab190a04bc042801d017e03840858d7f0c1a20fc01686ba8003009409782a5000e0214022808b01de036c06380c90302032c02c87bb01e600044d885f1087610f43088993192a0b6413e85f5210e009a045c123054a1ee44d5808b068e03ac3dc89a9185e26c44ba899301561c3c7af8133086618041cb8ce50b6502ae00380de808b007c8308ded0a8e16dc09183cd289a1acc0108044804b04bc13380ab004903ae0039658803b001c00e8b1e804b0a9400387bb135230bc042810f004a017e8768d7f15a5009605f82a50f7626a461789ab190a042c00e819b01c2017c5089471004a1aea02fc2a50f7626a4617805f02fa0f42070caff0e7235fa00ec2a50f7626ac642810b135230bc50285f902fa062400e40bf800e2cf45448b0102122c7a055c2a5000e02143dc89ab135230bc05580bf068e4ddc21980e50302037e2f98c64817f001c0458147018d022e152808a8157001c8308ded0c02151c0bc83470155011600380cf20a9009e0138321025900de08585f9003b044416c85f70259002609e81aa800f001c00482a50e9a0812003c01b001202fc074841701be02fc100809501d20374003822b0089001e09780df017e080408180cd012a03a40a080dd0012007404085790c8e047426185f71afa1cdc1cd81bd0286179411585f9051200dc00389d513a63a5c4688d3d12e6321403d8c35117e070c09087ad0ae221740f6887501d5001e070814b0866001a087c13d0172031c060810980be)))) (q (q (ReplayFast.packedGroup 6 0x8402b85eb0022008400d805704ce002c0068a0115462c445ff8b0d14562c3c6e683ab0bda36344d589b1135217bc66d8c85132625d4176806300f614ac1fc812100de09f40f881a701fa0cc42bf80028043004405180110f6e26ac66d8d2104ce1dbc01085eb0022009601381588043002c5518b17161a00ac5874017808e00b4059834b014e005a008c025002200841fc85e5001a0066023802d0052023402680a10032014c04f8f3d00fa129c7c68632802300443808b33004a2c6c3db89b1135225d46178033003b1dbc006802d003a279c2248645048235bc03a40338e022ccc3b7878880230ca400840138036004a015c3ab010d00462f28010804b0034011c047005a00a473a827b0cc202841c88091020d0046133800b001e2cf459a90d5006e2854043400f801a002c0238067016a014402a807d07e2014c74e400b801e0094005400f8046015c008800f01920034a5681811e4e0302011c023004a00ac005c00f001500ae0078057018a004401280cb01060324077802b0172056c05789a9185e05ec0bf817d04fa246c0ae95508057015c015800f0022003402394ad209a031c2198172804b00340088025001e0314097800d22fe00e40874025889201ac1988074801f1794012803d001a009402d803f0066012400880d900ca021481587b7135626c44d48cdb132630bc007805d004204ecaab81990c1a03dc0b2843d08222e3a02ec6ff00fd016e223806a809300ac008800d008e017482681230166403c21984490b660124042403f804a026c0158011001a017c030824d04b61edc2198449088e26a40428017185e039439b86bf09a600a4ae84039813639d2012c5e5001a004406c803900ca00fc0128085006640ac02d80110f6e26c44c9808880b7004401c80330056003406c8065007e027401280711a0a016a038c07909523db40a780cf038201c403940898be62c446328da480b700e4008800d01b201940428125086600fc012809d0dfe396c02d802b13e6116c1ca84f72ba1019622491671c3201ac81240258066009201fc011014600ce01f800d01120154027858f095a00ca01fc00d01120154027808f0bca163c1c284a707bd00e6011803e804b00340238025013200e404583f90126019401086ff0d1e533c2548a9900e500fe2f2803f0022015c051c5f3029900fe051800c800300fc00040a188ee000204fc345000102761f7800081370f24000405b80b6000204cc92b0001024e0c98000812303ec000408f952e0002046cd0d0001022e9ad800081132a5400040778b4a0002039c0f10001001600280ec80e340fc000406f800a0b52035c62b0001019eada800080cb3624000406199f6000202fd3e900010176532800080ab4c04000405382020002027c0ff000101361ba8000808f0d040004045883a000201cc235000100b61d8800080570ecc0004025877a0002008c01b004600940158083005a1ee44d889750072067c00694ad000203140978010807300ac012800101fe00b43dc89a9185e031400683410766169451481fd14ca02e472f80f6806b17ac2f68a0115762c340228b0f16ba062c01a402b8bca00aa019c00101fe00341a083b30b4a2a54514814907f2008437f858f212a29a2015c033004a000407f800d06820ecc0158a28804b000401c80c5004a0ef4097800d011210cc7ac8183021d00e62f28025804a020c00087b7136225d4062812f001a00e4008c10f0022031a01cc001077a1b247ac8cfb07920c62015c00100a200aa012c00d004a00ce0138cd0805300041138212804f0034028834b004e00a2012c001004a2a52015c2b90a66198c980871908c500a6000800d00a2330421984470352005c300809e804f00040068025816a4c02007c039142900360078025001a0eac06940258002573c012400f8652003a012c00f00ae067c0008a9522fe046c0dc8dbb0039003e0068399001e009cab980d5005a00a40158045004a011c0268001067e00ca026d3870aca1edc16189ab135232146178ca302f606340b64047804e00341d48ab6804b0034013802480570ea45624029800200340139573073203fc2d28a9505c2024c0d0802926663db4015402980020034013957301fe0cfc0078399145201cc1e28028804f00040068399004e0cfc02680472c524bfc08d81a3260e12bc855404d800200340138399008e08d4b1492ff027e0e8c0808053013229ec0494047800200340138399067e003c01b825b27d233ec1f49135039a011c91284d9035d00de1d58174804f009c12e8036804f013400780850f6e26a46178027026e04acabf8126809b0004097800f22fe2024042810f0bca0132024c601035100863db8c8700c5003e000800f1b820004024800d0732003c027802d2ae60cfc02a80ff152a28a408d8021096206e202ac3a92055013e000833f0d92096c9f48cfb07d238540e68f070792489a024c001067e003c0068399009255cc019d04d061e0fa47698123191200ca024c00127d233ec02383e9226901161d48aba805b0ea402c400f801a003c012c0d5004a044c0064029801a55cc0168028805700ac0a8402980020034ab98a95023603fc19f839914520084927402580020034ab98301061e060c01083e91da6285a007c00f018a047c0228001001e00341d580d3018e0cfc1cc830f14ca) (ReplayFast.packedGroup 4 0x45400180c5000a032c00580d31b9a26a4617800f019205f400689b11326020c0c4811104fa52b406480ef030242742fa806c801f1dbc0068003000a032c00580d31b9a26d442489a9185e0eac062816f0bc20624028800f018e00442198b9b00aa01141c289be802303945f38116801f000c06280050196002c0698dcd136625644d48c2f02de03d40c485e1136a212465189b112ea26ac66d83ab010603bc0068069002a09f400b80590bea17c40908e91137900160088003010600140078057018e191c064800b01a60eac3dc89a9194626c44ba8c951356336c077800d0bc6004c00e80b900b215b450385e7259a186430a84c702ce030c399400f818e032400580d307561ee44d48c2f136225d400680c5030203cc15580e70866090409e804704f60e5a002c011001e000c00d80c50ede15e4041800b01a6031c32383ab0f7226c44d489b312ea30bc66b895900d20644197886f124a008402c80d302de181c2f3803100960012010c0c7001e0034011803a8007000c008d4ad0019003e006800f0001000e19480110006002c3db89ab19b634844da8849136625644d48c2f2ae6002c0ba808503c206240cb80f507fa061c0be8b3c802300440018021006a2da2010c0250023003400185e50003011c05a805100aa34b40a480008007)) (q (ReplayFast.packedGroup 2 0x44eca4c88f51d2e57ac4194009800a000c0408289012a10e402780090206080407b8f9713aa1bfc74b858f212a12444358076800f000c002800b051202542f284390802020408e85f7000e040c10080f7098605147cb85f913a605843d6870d00822374071400b80060502002c0dd0007007c00180050196) (q (ReplayFast.packedGroup 1 0x179400240018006010c0038001000e002405a80550031002600285e5012e001e001800b000a0a2404a80cd0102191c021800702862d740c5800901a2) (ReplayFast.packedGroup 0 0xbc00f8001000a000c1948138800300bc00d801f0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466538 : (runProg 6 (evenMask 217) (s2466538,get4 s2466538 0) p2466538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h96 h100 h105 h112 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466538 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3234 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1485 32),Z2382⟩,⟨⟨(R u7 Z286 7),Z3433,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3998,Z979,Z979⟩,Z1661,Z2579⟩,⟨⟨Z466,Z3625,Z466,Z466⟩,⟨(R u71 Z1139 71),(R Z4109 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u117 Z1886 117),Z2764⟩,⟨⟨(R Z630 u69 69),Z3817,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1351 91),(R u46 Z2135 46),Z2886⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3301,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3937,Z866,Z866⟩,Z1516,Z2401⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,(R Z4020 u100 100),Z1004,Z1004⟩,Z1710,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z507,Z3661,Z507,Z507⟩,⟨Z1176,Z4129,Z1176,Z1176⟩,(R u70 Z1944 70),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R (R Z2194 u44 44) u59 59),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3958,Z898,Z898⟩,Z1550,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2674⟩,⟨⟨Z556,Z3721,Z556,Z556⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2815⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R (R Z2274 u100 100) u112 112),Z3095⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3382,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3978,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u32 Z1599 32),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u117 Z2727 117)⟩,⟨⟨Z596,Z3773,Z596,Z596⟩,(R Z1293 u58 58),(R Z2061 u112 112),(R u117 Z2844 117)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3897,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1459,(R u48 (R u46 Z2330 46) 48),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3921,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R u48 Z2386 48)⟩,⟨⟨(R u7 Z294 7),Z3439,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z4004,Z984,Z984⟩,(R u65 Z1679 65),(R Z2588 u122 122)⟩,⟨⟨Z473,Z3635,Z473,Z473⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1895 117),Z2768⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1360 91),(R (R Z2165 u105 105) u110 110),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3316 u96 96) u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3942,Z875,Z875⟩,(R Z1528 u96 96),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4025,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1725,Z2624⟩,⟨⟨(R u91 Z516 91),Z3696,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1190,Z4134,Z1190,Z1190⟩,Z1958,Z2791⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1393 32),Z2203,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨Z911,Z3962,Z911,Z911⟩,(R u91 Z1573 91),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3547,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2680⟩,⟨⟨Z563,Z3743,Z563,Z563⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4164,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z2003 71),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R u46 Z2279 46),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3982,Z952,Z952⟩,(R (R u32 Z1610 32) u64 64),Z2551⟩,⟨⟨Z442,Z3610,Z442,Z442⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,(R Z1821 u44 44),(R u117 Z2733 117)⟩,⟨⟨Z607,Z3780,Z607,Z607⟩,Z1301,(R u57 Z2072 57),Z2849⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3901,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1466,(R u46 Z2334 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3927,Z845,Z845⟩,(R u32 Z1496 32),(R u48 Z2390 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4010,Z992,Z992⟩,Z1693,Z2594⟩,⟨⟨Z487,Z3645,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4119,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u46 (R u6 Z1920 6) 46),(R Z2777 u53 53)⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2169 u110 110) u122 122),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3946,Z882,Z882⟩,(R Z1533 u96 96),(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1039 117),Z4030,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1742 u100 100),Z2633⟩,⟨⟨Z529,Z3707,Z529,Z529⟩,⟨(R Z1213 u96 96),Z4139,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1974 7),Z2796⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1403 91),(R (R Z2220 u105 105) u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨Z925,Z3968,Z925,Z925⟩,(R u91 Z1579 91),(R Z2511 u53 53)⟩,⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2688⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,Z1269,(R u48 Z2016 48),(R u117 Z2835 117)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1449,Z2302,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,Z3988,Z959,Z959⟩,Z1640,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z450,Z3614,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,(R u117 Z2742 117)⟩,⟨⟨Z613,Z3786,Z613,Z613⟩,Z1312,(R u57 Z2080 57),Z2862⟩,⟨⟨(R u1 Z800 1),Z3905,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),(R u48 (R u46 Z2340 46) 48),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3933,Z856,Z856⟩,Z1506,Z2395⟩,⟨⟨(R u71 Z308 71),Z3486,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,Z1701,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z501,Z3654,Z501,Z501⟩,⟨(R u32 Z1168 32),Z4123,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u46 (R u6 Z1925 6) 46),(R u117 Z2782 117)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3832,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1375,Z2188,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3324,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3952,Z892,Z892⟩,(R u32 Z1538 32),(R Z2433 u112 112)⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨(R u117 Z1048 117),(R Z4036 u100 100),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1746,(R Z2642 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3713,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1226 57),Z4151,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2811⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1410 91),Z2259,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3974,Z931,Z931⟩,(R u32 Z1592 32),(R u121 Z2523 121)⟩,⟨⟨Z421,Z3581,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1794 u100 100),(R Z2696 u100 100)⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,Z1283,(R u48 Z2025 48),Z2839⟩,⟨⟨(R u48 Z746 48),Z3885,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1453,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3994,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1650 1),Z2570⟩,⟨⟨Z457,Z3618,Z457,Z457⟩,⟨(R u7 Z1127 7),(R Z4103 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z622,Z3792,Z622,Z622⟩,(R Z1320 u122 122),Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,(R u48 (R u46 Z2345 46) 48),Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3918,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,(R u48 Z2383 48)⟩,⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4001,Z980,Z980⟩,(R u65 Z1670 65),Z2580⟩,⟨⟨Z468,Z3629,Z468,Z468⟩,⟨(R u71 Z1142 71),(R Z4110 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,Z2765⟩,⟨⟨(R Z631 u69 69),Z3818,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1354 91),(R (R Z2141 u44 44) u58 58),Z2887⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3313 u96 96) u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3938,Z868,Z868⟩,Z1517,Z2419⟩,⟨⟨(R u71 Z313 71),Z3496,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z4021,Z1005,Z1005⟩,Z1715,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z510 91),Z3663,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u32 Z1178 32),Z4130,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1947 70),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R (R Z2195 u44 44) u59 59),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z3959,Z899,Z899⟩,(R Z1560 u27 27),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3540,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4042,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2675⟩,⟨⟨Z557,Z3722,Z557,Z557⟩,⟨(R u121 Z1251 121),Z4157,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2823⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R (R Z2275 u100 100) u112 112),Z3096⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3979,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u32 Z1601 32),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z434,Z3598,Z434,Z434⟩,⟨(R u70 Z1102 70),(R Z4078 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,(R u117 Z2729 117)⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,(R Z1294 u58 58),(R (R Z2062 u100 100) u112 112),(R u117 Z2845 117)⟩,⟨⟨Z766,Z3898,Z766,Z766⟩,Z1460,(R u48 (R u46 Z2331 46) 48),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3922,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1492 32),(R u48 Z2387 48)⟩,⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4007,Z986,Z986⟩,(R u65 Z1682 65),(R Z2589 u122 122)⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2770⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1362 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3943,Z876,Z876⟩,(R Z1529 u96 96),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4026,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1727,Z2626⟩,⟨⟨(R u91 Z519 91),Z3699,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1196,Z4136,Z1196,Z1196⟩,(R u7 Z1965 7),Z2792⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1394 32),Z2214,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨(R Z919 u27 27),Z3965,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1575,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4047,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,Z2682⟩,⟨⟨Z568,Z3746,Z568,Z568⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4165,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z2004 71),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,(R u46 Z2280 46),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z3983,Z953,Z953⟩,(R (R u32 Z1611 32) u64 64),Z2560⟩,⟨⟨Z443,Z3611,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1823 u44 44) u52 52),(R u117 Z2736 117)⟩,⟨⟨Z609,Z3782,Z609,Z609⟩,Z1303,(R u57 Z2074 57),Z2850⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,Z1468,(R u46 Z2335 46),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3928,Z847,Z847⟩,(R u32 Z1497 32),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z301 71),Z3462,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z4011,Z993,Z993⟩,Z1695,Z2606⟩,⟨⟨(R Z495 u27 27),Z3651,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1156 71),Z4120,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),(R Z2778 u53 53)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3829,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R u91 Z1372 91) u123 123),Z2170,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3947,Z884,Z884⟩,Z1534,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,(R Z1743 u100 100),Z2636⟩,⟨⟨Z530,Z3708,Z530,Z530⟩,⟨Z1216,Z4147,Z1216,Z1216⟩,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1404 91),(R (R Z2222 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3359,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z926 91),Z3971,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1584 u96 96),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z408 65),Z3568,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2691⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,Z1274,(R u48 Z2019 48),(R u117 Z2836 117)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1450,Z2317,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,(R Z3991 u100 100),Z963,Z963⟩,(R u1 Z1644 1),(R Z2566 u58 58)⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1875 u5 5) u53 53),(R u117 Z2745 117)⟩,⟨⟨Z616,Z3787,Z616,Z616⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2863⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R u48 (R u46 Z2341 46) 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3934,Z858,Z858⟩,Z1512,Z2396⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1704,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3656,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1170,Z4125,Z1170,Z1170⟩,(R u70 Z1935 70),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1386 32),(R (R Z2191 u44 44) u59 59),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,(R Z3955 u100 100),Z894,Z894⟩,(R u32 Z1543 32),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,(R Z2644 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3716,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1234 57),Z4152,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),Z2812⟩,⟨⟨(R u7 Z706 7),Z3867,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),Z2265,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3975,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1593 32),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1795 u100 100),(R Z2697 u100 100)⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,Z1286,(R u48 Z2028 48),Z2840⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3886,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1454,(R (R Z2326 u110 110) u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3995,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),Z2571⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4104 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u117 Z1881 117),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z625,Z3810,Z625,Z625⟩,(R Z1321 u122 122),(R u46 Z2122 46),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,(R u32 Z1482 32),(R u46 Z2346 46),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3236 u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R u48 Z2384 48)⟩,⟨⟨(R u7 Z292 7),Z3436,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z4002,Z981,Z981⟩,(R u65 Z1673 65),Z2583⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,⟨(R u71 Z1144 71),(R Z4111 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u117 Z1890 117),Z2766⟩,⟨⟨Z633,Z3820,Z633,Z633⟩,(R u91 Z1356 91),Z2158,Z2890⟩⟩,⟨⟨⟨Z35,(R (R Z3314 u96 96) u112 112),Z35,Z35⟩,⟨Z872,Z3940,Z872,Z872⟩,Z1525,Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z4022,Z1006,Z1006⟩,Z1718,Z2621⟩,⟨⟨(R u91 Z512 91),Z3689,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1181 32),Z4131,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1950 70),(R u117 Z2788 117)⟩,⟨⟨(R Z682 u110 110),Z3841,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1391,(R Z2196 u59 59),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3960,Z902,Z902⟩,(R u91 Z1571 91),Z2488⟩,⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4044,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1758,Z2677⟩,⟨⟨Z560,Z3724,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4162,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2824⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u96 96),Z2276,Z3097⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3980,Z947,Z947⟩,(R u32 Z1608 32),Z2541⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1812,(R u117 Z2730 117)⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),(R u57 Z2067 57),(R u117 Z2846 117)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3899,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1462,(R u48 (R u46 Z2332 46) 48),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1493 32),(R u48 Z2388 48)⟩,⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4008,Z987,Z987⟩,(R u65 Z1685 65),(R Z2591 u122 122)⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4116,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2771⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3826,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u91 Z1365 91),(R (R Z2167 u105 105) u122 122),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3944,Z878,Z878⟩,(R Z1530 u96 96),Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1034 117),Z4028,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1736,Z2630⟩,⟨⟨Z522,Z3703,Z522,Z522⟩,⟨Z1202,Z4137,Z1202,Z1202⟩,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R (R Z2217 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z162,Z3351,Z162,Z162⟩,⟨(R Z923 u27 27),Z3966,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1576,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,Z2684⟩,⟨⟨Z569,Z3749,Z569,Z569⟩,⟨(R u121 Z1260 121),Z4166,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2005,(R u117 Z2833 117)⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1438,(R u46 Z2281 46),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3408,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3984,Z954,Z954⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z446,Z3612,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4084,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1824 u44 44) u52 52),(R u117 Z2738 117)⟩,⟨⟨Z610,Z3783,Z610,Z610⟩,Z1306,(R u57 Z2076 57),Z2857⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R u46 Z2337 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3931,Z849,Z849⟩,Z1499,Z2393⟩,⟨⟨(R u71 Z302 71),Z3467,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4012,Z995,Z995⟩,Z1696,Z2607⟩,⟨⟨(R Z498 u27 27),Z3652,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,(R u46 (R u6 Z1923 6) 46),(R u117 Z2780 117)⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1373 91) u123 123),Z2181,Z2905⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3948,Z886,Z886⟩,(R u32 Z1536 32),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1043 117),Z4032,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1744,Z2639⟩,⟨⟨Z548,Z3710,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4149,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),Z2805⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1405 91),Z2252,Z3052⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3372,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,Z3972,Z928,Z928⟩,(R u32 Z1589 32),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,(R Z2694 u100 100)⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,Z1277,(R u48 Z2022 48),Z2837⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,Z1451,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,(R Z3992 u100 100),Z972,Z972⟩,(R u1 Z1647 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3616,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1876 u5 5) u53 53),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2869⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R u48 (R u46 Z2342 46) 48),Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3935,Z860,Z860⟩,Z1513,Z2398⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1705,(R Z2617 u52 52)⟩,⟨⟨Z504,Z3658,Z504,Z504⟩,⟨(R u32 Z1172 32),Z4126,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1938 70),(R u117 Z2784 117)⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1387 32),(R Z2192 u44 44),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,(R Z3956 u100 100),Z896,Z896⟩,(R u32 Z1544 32),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,Z1749,(R Z2645 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3718,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1235 57),Z4154,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2813⟩,⟨⟨Z709,Z3868,Z709,Z709⟩,Z1415,(R (R Z2270 u100 100) u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3976,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1595 32),(R u121 Z2528 121)⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1796 u100 100),(R Z2698 u100 100)⟩,⟨⟨Z580,Z3764,Z580,Z580⟩,(R Z1291 u58 58),Z2034,Z2841⟩,⟨⟨(R u32 Z751 32),Z3895,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1456,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3996,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2573⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨(R u7 Z1130 7),(R Z4106 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3811,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1349 91),(R u46 Z2124 46),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z3915 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1483 32),(R u46 Z2348 46),(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3237 u59 59),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3920,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R u48 Z2385 48)⟩,⟨⟨(R u7 Z293 7),Z3437,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z4003,Z982,Z982⟩,(R u65 Z1676 65),Z2586⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨(R u71 Z1146 71),(R Z4112 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u117 Z1892 117),Z2767⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1359 91),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3315 u96 96) u112 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3941,Z873,Z873⟩,Z1526,Z2421⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z4023,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1724,Z2623⟩,⟨⟨Z513,Z3690,Z513,Z513⟩,⟨Z1186,Z4133,Z1186,Z1186⟩,(R Z1952 u110 110),Z2790⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,(R u32 Z1392 32),Z2201,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3961,Z905,Z905⟩,(R u91 Z1572 91),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3546,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2678⟩,⟨⟨Z562,Z3735,Z562,Z562⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4163,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z2002 71),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u46 Z2277 46),Z3098⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3981,Z951,Z951⟩,(R (R u32 Z1609 32) u64 64),Z2548⟩,⟨⟨Z440,Z3609,Z440,Z440⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,(R (R Z1820 u44 44) u52 52),(R u117 Z2732 117)⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1300,(R u57 Z2070 57),(R u117 Z2847 117)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3900,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1465,(R u48 (R u46 Z2333 46) 48),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3926,Z840,Z840⟩,(R u32 Z1494 32),(R u48 Z2389 48)⟩,⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z4009,Z988,Z988⟩,(R Z1687 u105 105),(R Z2592 u122 122)⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1370 91) u123 123),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3945,Z880,Z880⟩,(R Z1531 u96 96),Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1037 117),Z4029,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1741 u100 100),Z2632⟩,⟨⟨Z527,Z3706,Z527,Z527⟩,⟨(R Z1210 u96 96),Z4138,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1968 7),Z2794⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1399 u27 27),(R (R Z2219 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z163,Z3352,Z163,Z163⟩,⟨(R Z924 u27 27),Z3967,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1578 91),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z402 65),Z3564,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),(R Z4051 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1772,Z2686⟩,⟨⟨Z572,Z3756,Z572,Z572⟩,⟨(R u121 Z1261 121),Z4167,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2011,(R u117 Z2834 117)⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R u46 Z2283 46),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3987,Z957,Z957⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z448,Z3613,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1825 u44 44) u52 52),(R u117 Z2739 117)⟩,⟨⟨Z612,Z3784,Z612,Z612⟩,Z1307,(R u57 Z2078 57),Z2859⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R u46 Z2339 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3932,Z854,Z854⟩,Z1500,Z2394⟩,⟨⟨(R u71 Z303 71),Z3477,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1699,Z2613⟩,⟨⟨(R Z500 u27 27),Z3653,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,(R u6 Z1924 6),(R u117 Z2781 117)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3831,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R u91 Z1374 91) u123 123),Z2185,Z2906⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z889,Z3951,Z889,Z889⟩,(R u32 Z1537 32),(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1045 117),Z4034,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1745 u100 100),(R Z2641 u123 123)⟩,⟨⟨(R Z549 u44 44),Z3712,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),Z4150,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u7 Z703 7),Z3865,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1409 91),Z2253,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3973,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1590 32),(R u121 Z2522 121)⟩,⟨⟨(R Z417 u105 105),Z3570,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2695⟩,⟨⟨Z577,Z3761,Z577,Z577⟩,Z1280,Z2023,Z2838⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1452,(R (R Z2324 u105 105) u110 110),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3993,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1649 1),Z2568⟩,⟨⟨Z454,Z3617,Z454,Z454⟩,⟨(R u7 Z1126 7),(R Z4102 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1879,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z619,Z3791,Z619,Z619⟩,(R Z1319 u122 122),Z2086,Z2875⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R u48 (R u46 Z2343 46) 48),Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3936,Z863,Z863⟩,Z1514,Z2399⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1707,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u91 Z506 91),Z3660,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1174 32),Z4128,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1941 70),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1388 32),(R (R Z2193 u44 44) u59 59),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3957,Z897,Z897⟩,Z1549,(R u48 Z2444 48)⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,(R Z2646 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3719,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4155,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1994 71),Z2814⟩,⟨⟨(R u71 Z714 71),Z3871,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R (R Z2271 u100 100) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3977,Z937,Z937⟩,(R u32 Z1598 32),(R u121 Z2529 121)⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1797 u100 100),(R Z2699 u100 100)⟩,⟨⟨Z590,Z3769,Z590,Z590⟩,(R Z1292 u58 58),(R (R Z2059 u100 100) u112 112),(R u117 Z2843 117)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3896,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3432,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3997,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1656 1),Z2577⟩,⟨⟨Z463,Z3623,Z463,Z463⟩,⟨Z1132,(R Z4107 u100 100),Z1132,Z1132⟩,(R u117 Z1884 117),Z2753⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1350 91),Z2126,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z3916 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1484 32),(R u46 Z2354 46),(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466538 ok2466538)
