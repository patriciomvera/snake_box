import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2306288 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490073) (lf 155653) (lf 155653)) (node (lf 3020202019) (lf 102264782405656) (lf 3020202019) (lf 3020202019)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 1695889) (lf 3178821) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 139654889193596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 10671562903) (lf 3506539) (lf 10671562903) (lf 10671562903)) (lf 3959840787) (lf 5704933443) (lf 69826572574767)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 16711884953) (lf 210015244632126))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 11275206696) (lf 2751782947) (lf 2751782947)) (lf 13758931139) (lf 811075)) (node (node (lf 1712273) (lf 3211601) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 5436448837) (lf 131407411962027)) (node (node (lf 10330428900450345582600) (lf 3473779) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387141674337337364) (lf 14698569875) (lf 62129722499121)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 121510733373595) (lf 17249042680))) (node (node (node (lf 1368199) (lf 3309867) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 13893165251) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 5436465227) (lf 68726792478765)) (node (node (lf 50029859676187) (lf 3441021) (lf 50029859676187) (lf 50029859676187)) (lf 991289) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 1318945) (lf 1106032) (lf 1318945) (lf 1318945)) (lf 12819325103) (lf 139103053717661) (lf 3383707))) (node (node (node (lf 1417361) (lf 3359035) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 15638143113) (lf 1062977070777794724)) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 16040714443) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 1187845) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 122609976631447) (lf 208915598770236)) (node (node (lf 3422904355) (lf 14362484822) (lf 3422904355) (lf 3422904355)) (lf 1441185969646010416) (lf 52232909938767) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 6778331173) (lf 125354526933016) (lf 6778331173) (lf 6778331173)) (lf 14161600707) (lf 6376005665)) (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 129207314784459) (lf 13355938164705535475754)) (node (node (lf 118208171532435) (lf 3342701) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 5839151123) (lf 69826438324271)) (node (node (lf 14832378013) (lf 1089648) (lf 14832378013) (lf 14832378013)) (lf 499771) (lf 52232909905947) (lf 141304358887647))) (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 116560715481146) (lf 11342766243) (lf 11342766243)) (lf 125908377182403) (lf 15772459235)) (node (node (lf 3422724115) (lf 3342675) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 101715094462601) (lf 3375481) (lf 101715094462601) (lf 101715094462601)) (lf 12819308695) (lf 186922681647172) (lf 1657386792661942320)) (node (node (lf 86441664369572614550798358) (lf 12483354682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 138551150198956) (lf 120410684874907) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 3440943) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521225897) (lf 139652204838996) (lf 128105521225897) (lf 128105521225897)) (lf 963883583311200390) (lf 128108474425541)) (node (node (lf 14161240211) (lf 3473755) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 5302214727) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 990910679573102740) (lf 141303956185305)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 1135028616763637916) (lf 3326217))) (node (node (node (lf 1679493) (lf 3162431) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 136354743648356) (lf 129204361732267) (lf 129204361732267)) (lf 1044953874094915720) (lf 196819964149830)) (node (node (lf 702645114753925252) (lf 3506533) (lf 702645114753925252) (lf 702645114753925252)) (lf 7583703085) (lf 8781650092566125297862) (lf 1067481769849749676)) (node (node (lf 981886983818403986) (lf 10201636888) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584825526706189451290) (lf 972895731106496662) (lf 141304224653533)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 69825364451359) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 138548666662936) (lf 125905424130211) (lf 125905424130211)) (lf 8338874188302428700867) (lf 193520355377184)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 129207314768067) (lf 13355938164155175485482)) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (lf 4094058533) (lf 14430150867) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107771) (lf 1558297154224275482) (lf 140754603065566))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 14027432133) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954128038) (lf 186922681532436) (lf 679987)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 4228341807) (lf 990912328639266970) (lf 3293443))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 14362214486) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15638143175) (lf 130307766132933)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 10404369013426501148690) (lf 3473791) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416524441) (lf 1540282755446358086) (lf 140754200363224)) (node (node (lf 88521290514576) (lf 10201735192) (lf 88521290514576) (lf 88521290514576)) (lf 4228358201) (lf 6376087631) (lf 3260685))) (node (node (node (lf 918828892453732484) (lf 3375425) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 43435877294147) (lf 196819963920422)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 97318457409680) (lf 7583965263) (lf 7584211051)) (node (node (lf 1946378261) (lf 12483338298) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 136903762043093) (lf 140754468831452)) (node (node (lf 12013854883) (lf 1187952) (lf 12013854883) (lf 12013854883)) (lf 5570601027) (lf 122610245099727) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3391779) (lf 1335443) (lf 1335443)) (node (lf 1026913085091496068) (lf 117659019165736) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 55531042021443) (lf 7181475939)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (lf 11611234469) (lf 1679437) (lf 130307900334283)) (node (node (lf 10330320810210796666888) (lf 3539313) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674337452068) (lf 14698602707) (lf 139654017433774)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 499741) (lf 122610379350219) (lf 140203706269886))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 139650460008506) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5302181955) (lf 55531981545509)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 15906480325) (lf 62129722712109)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465551376534) (lf 121510330785941) (lf 1728691)) (node (node (lf 12819095703) (lf 15301927012) (lf 12819095703) (lf 12819095703)) (lf 8523341855) (lf 121510733455517) (lf 3449251))) (node (node (node (lf 630813) (lf 3424565) (lf 630813) (lf 630813)) (node (lf 32438613270563) (lf 125358956118106) (lf 32438613270563) (lf 32438613270563)) (lf 15638143173) (lf 1062977070778040516)) (node (node (lf 1946361877) (lf 3473761) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715651750) (lf 14966989007) (lf 130307900350669)) (node (node (lf 120407060603027) (lf 1105925) (lf 120407060603027) (lf 120407060603027)) (lf 136351858360472) (lf 12617996332616565440534) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 4228325409) (lf 8523604055) (lf 3211535))) (node (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 16912449648) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 10256524826167014998022) (lf 3359083) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 483379) (lf 114912791199888) (lf 8523751535)) (node (node (lf 4093878293) (lf 14362386518) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 136903762043033) (lf 1153060608667254972)) (node (node (lf 8338730055520019054755) (lf 16912621692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644359235) (lf 140202699612319) (lf 3375385))))) (node (node (node (node (node (lf 548871) (lf 3522841) (lf 548871) (lf 548871)) (node (lf 6778298403) (lf 116558433779736) (lf 6778298403) (lf 6778298403)) (lf 14161584323) (lf 1144036915530088606)) (node (node (lf 1302663) (lf 3195205) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 118208171548823) (lf 3539307) (lf 118208171548823) (lf 118208171548823)) (lf 1532083) (lf 5704933395) (lf 8523735147)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 1117012018962530456) (lf 210015244501054))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 136350717116456) (lf 3154452519) (lf 3154452519)) (lf 14295802051) (lf 811043)) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 7315529805) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 3506547) (lf 84122774184073) (lf 84122774184073)) (lf 12819308723) (lf 8043744303020015894674) (lf 1657386792662171728)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 122610245066955) (lf 3162371))) (node (node (node (lf 1630343) (lf 3391789) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 14227996756) (lf 128105521160359) (lf 128105521160359)) (lf 14430036163) (lf 13134568224772871192612)) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (lf 91277957943850287122169894) (lf 5436465223) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 3473789) (lf 50031738724379) (lf 50031738724379)) (lf 3825541145) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 12819325087) (lf 1135028616763703500) (lf 3178761))) (node (node (node (lf 1679505) (lf 3391803) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 139652607492186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044953874766020804) (lf 7449894983)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 7583703087) (lf 14966972615) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 1089553) (lf 120409073868947) (lf 120409073868947)) (lf 94902964506261946789871642) (lf 122609976533143) (lf 25502392380)) (node (node (lf 6644129827) (lf 14630469649) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 69825364451415) (lf 3522835)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778363941) (lf 128653061865496) (lf 6778363941) (lf 6778363941)) (lf 15235342531) (lf 23623090256)) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 120410416439491) (lf 109411845445267746617638954)) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (lf 12550824083) (lf 6107586627) (lf 8523735119)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 52232909840411) (lf 141304358887615))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 117660227125306) (lf 11745435815) (lf 11745435815)) (lf 14295867589) (lf 15369789635)) (node (node (lf 5570207763) (lf 3375445) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 119309428007063) (lf 3408249) (lf 119309428007063) (lf 119309428007063)) (lf 12819259543) (lf 186922681647124) (lf 1657386792527724592)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 138551150198940) (lf 999920078253867210) (lf 3227907))) (node (node (node (lf 11342651529) (lf 3457327) (lf 11342651529) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 119861129461846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564253893) (lf 128108474425509)) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 6375989323) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 1761367) (lf 141303956185273)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 17114325167) (lf 1135028616360984732) (lf 3178765))) (node (node (node (lf 1417373) (lf 3277119) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 1044953874766020744) (lf 196819964149798)) (node (node (lf 954846693886673028) (lf 3539301) (lf 954846693886673028) (lf 954846693886673028)) (lf 7583703081) (lf 1712209) (lf 1135037413930401964)) (node (node (lf 981886983952621714) (lf 11274616837) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 141304224653501)) (node (node (lf 12013838499) (lf 15704342545) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 69825364418639) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 139648178307096) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 23622975520)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (lf 7315365933) (lf 981897982156300482) (lf 131407546245347)) (node (node (lf 18143619768341) (lf 3457393) (lf 18143619768341) (lf 18143619768341)) (lf 4094058517) (lf 14698586323) (lf 139654017663182)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 1558295504352788506) (lf 140754603065534))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 12483166266) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 1053967672365564066)) (node (node (lf 3422773267) (lf 3490133) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 14832771277) (lf 62129722712165)) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954128022) (lf 119311307530437) (lf 203416228479026)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 999919527894007962) (lf 3326211))) (node (node (node (lf 630801) (lf 3260721) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 136353804124246) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564253833) (lf 130307766132901)) (node (node (lf 1946329107) (lf 3375457) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 7449862223) (lf 110016824868412175078228012)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 16711622825) (lf 1540282755446358038) (lf 140754200363192)) (node (node (lf 88521290481808) (lf 11274616849) (lf 88521290481808) (lf 88521290481808)) (lf 4228358193) (lf 8523604059) (lf 3293453))) (node (node (node (lf 253969) (lf 3408193) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 1612349146315407398)) (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (lf 97318457376912) (lf 7583965261) (lf 69826572574827)) (node (node (lf 4093878299) (lf 14227767301) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 119311441764505) (lf 140754468831420)) (node (node (lf 15235080355) (lf 16643981329) (lf 15235080355) (lf 15235080355)) (lf 6644342851) (lf 140202699612375) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3457315) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 119858042454056) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 1187977) (lf 3391821) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 5436448843) (lf 130307900334251)) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337452052) (lf 14430134467) (lf 62129856946257)) (node (node (lf 6375612447) (lf 1105937) (lf 6375612447) (lf 6375612447)) (lf 1024061) (lf 122610379350171) (lf 141304359002361))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 117661971955796) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5839052867) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 15906611405) (lf 68726792478821)) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 121510599237829) (lf 15168323762)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 139103053766861) (lf 3482023))) (node (node (node (lf 630829) (lf 3473717) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (lf 14564237449) (lf 1062977070778040484)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 16040730831) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 1089543) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 119311441748119) (lf 1153058409375531192)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 4228259873) (lf 6376054815) (lf 3244303))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 17046683760) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328513094859710530) (lf 16712016041)) (node (node (lf 10256777031044682629126) (lf 3391851) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 417827) (lf 1728595) (lf 7584211023)) (node (node (lf 10478020867438799962132) (lf 14630469637) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 102816351084699) (lf 16711885013) (lf 2089087)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 140202699579599) (lf 3408153))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 117657945423896) (lf 3020234789) (lf 3020234789)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 1433735) (lf 3227973) (lf 1433735) (lf 1433735)) (lf 3288703019) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 14429659287) (lf 3178861) (lf 14429659287) (lf 14429659287)) (lf 1466531) (lf 6107619411) (lf 7449960527)) (node (node (lf 10805813397) (lf 15704563818) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 3154436131) (lf 138549740404776) (lf 3154436131) (lf 3154436131)) (lf 15369543875) (lf 7181459523)) (node (node (lf 1543675923) (lf 3195219) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 7315497029) (lf 129207851638955)) (node (node (lf 101715094462613) (lf 3539315) (lf 101715094462613) (lf 101715094462613)) (lf 12416606359) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 122610245066907) (lf 3187075))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 136353669906516) (lf 101716705222821) (lf 101716705222821)) (lf 14430101703) (lf 1603340847750348836)) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 6376005711) (lf 62129722662989)) (node (node (lf 50029859659795) (lf 3506557) (lf 50029859659795) (lf 50029859659795)) (lf 8120639529) (lf 972894631594852500) (lf 25233924152)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 17114325179) (lf 995415378645057692) (lf 3211529))) (node (node (node (lf 1286277) (lf 3440955) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 972891882010476680) (lf 6644359207)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 3288703017) (lf 16040714439) (lf 1135037413930598604)) (node (node (lf 837756402579759250) (lf 1187973) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 999917878962176198) (lf 208915598770236)) (node (node (lf 87650737709102135901454371) (lf 14630920282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 52232909938719) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 10201464856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14161633475) (lf 23623090208)) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 129206509461699) (lf 13355938164705535279146)) (node (node (lf 14429708439) (lf 3375473) (lf 14429708439) (lf 14429708439)) (lf 3825623077) (lf 6107586579) (lf 8523735087)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 4094124077) (lf 50033349713947) (lf 141304358756543))) (node (node (node (lf 1220741) (lf 3326247) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 119859250413626) (lf 11745419427) (lf 11745419427)) (lf 15369609413) (lf 15369789603)) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 101715094446217) (lf 3424633) (lf 101715094446217) (lf 101715094446217)) (lf 12013854871) (lf 1531270608053633044) (lf 811091)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 138551150084252) (lf 999920078253867162) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 3522863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15637995717) (lf 130307497681093)) (node (node (lf 1220629) (lf 3539291) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 7449731147) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 52232641470535) (lf 141303956054201)) (node (node (lf 270365) (lf 17046757502) (lf 270365) (lf 270365)) (lf 17114325151) (lf 1826911) (lf 3195149))) (node (node (node (lf 1679517) (lf 3309887) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766004360) (lf 1612349146315407398)) (node (node (lf 954848892909928580) (lf 3359079) (lf 954848892909928580) (lf 954848892909928580)) (lf 91882494582086001678942224) (lf 5436465229) (lf 1135037413527748780)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 999917328870719638) (lf 141304224522429)) (node (node (lf 15235063971) (lf 15704662122) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 69825364418591) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 46734412128323) (lf 1859683)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (lf 90673421238059478307651620) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (lf 3422855189) (lf 14295916739) (lf 139654017663150)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 12765570287405265141786) (lf 140754602934462))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 136351925076026) (lf 31338833174565) (lf 31338833174565)) (lf 1630279) (lf 1876069)) (node (node (lf 5570256915) (lf 3539285) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 15906513101) (lf 68727060930667)) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167016493206) (lf 119311307530389) (lf 1859795)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 121510733455565) (lf 3350935))) (node (node (node (lf 237573) (lf 3375413) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (lf 15637995657) (lf 128108474179749)) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 14027448523) (lf 110016824881924623227781164)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 1540278906820018198) (lf 140754200232120)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 4228358177) (lf 6376087583) (lf 3326221))) (node (node (node (lf 385041) (lf 3440961) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 58829979639883) (lf 16712016101)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 97318323159184) (lf 12396716465226540220432) (lf 62129856929871)) (node (node (lf 2214830101) (lf 14228168788) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 16711885015) (lf 140754468700348)) (node (node (lf 12013887651) (lf 16644186232) (lf 12013887651) (lf 12013887651)) (lf 5033746499) (lf 122610245099679) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102788) (lf 125355600674856) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11953868503918561476612) (lf 6778806307)) (node (node (lf 1319057) (lf 3440973) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 5167996997) (lf 130307900137643)) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387139474911428628) (lf 14430134419) (lf 62129856946225)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 121510733439179) (lf 17249059068))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 119860995244116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5839118407) (lf 1603340847750594628)) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 466985) (lf 121510599237781) (lf 2039929)) (node (node (lf 14966841503) (lf 15704580202) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 3506485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026554915) (lf 14630649946) (lf 58827026554915) (lf 58827026554915)) (lf 15637979273) (lf 1044961022799544484)) (node (node (lf 5704458261) (lf 3514795) (lf 5704458261) (lf 5704458261)) (lf 26941189365801) (lf 13893198023) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 1106053) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 122610110881943) (lf 2072701)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 4094107681) (lf 8523604047) (lf 3260687))) (node (node (node (lf 1302673) (lf 3424579) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 138555109113976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328519692063703115) (lf 136355080077480)) (node (node (lf 10268893331) (lf 3441003) (lf 10268893331) (lf 10268893331)) (lf 417811) (lf 5839167571) (lf 7584210991)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 14564368537) (lf 69826438225983)) (node (node (lf 2751766563) (lf 17046839422) (lf 2751766563) (lf 2751766563)) (lf 97322144410151951708749891) (lf 140202699579551) (lf 3424537))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 119856968712216) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 1144036915261587614)) (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 129206375243971) (lf 13355938164705535475786)) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (lf 1466515) (lf 5839151171) (lf 7449960495)) (node (node (lf 12684894365) (lf 917509) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 52232909905995) (lf 1720444884026638398))) (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 139649252048936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 1812111379) (lf 3227987) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 12249124497688531386436) (lf 1071986469458690250)) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (lf 12819308711) (lf 46734814781461) (lf 13577312605488510795824)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 103916332482716) (lf 122610245001371) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3522861) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 138552693194836) (lf 128105521160357) (lf 128105521160357)) (lf 118211393151171) (lf 130307766132963)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 7449747535) (lf 62129722662957)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 990909030104334484) (lf 25233924152)) (node (node (lf 270367) (lf 16912449543) (lf 270367) (lf 270367)) (lf 140200551866543) (lf 1135028616763703452) (lf 3227913))) (node (node (node (lf 1417349) (lf 3522875) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 15301738596) (lf 102816082665643) (lf 102816082665643)) (lf 1044949476048404616) (lf 7449665575)) (node (node (lf 117108525703317) (lf 3457381) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 16040845519) (lf 1135037413930598572)) (node (node (lf 981871590655615122) (lf 10200743941) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 999917878962176150) (lf 208915598770236)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 69825364451407) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 136349643374616) (lf 95119098552483) (lf 95119098552483)) (lf 15235375299) (lf 193520355377184)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825623061) (lf 102157552558725185994768402) (lf 140203773485263)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 1558297154224275530) (lf 140203773386943))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 125356808634426) (lf 783718705347707014) (lf 783718705347707014)) (lf 15369674949) (lf 15772442819)) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (lf 12819161239) (lf 1531270608053633044) (lf 811059)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 999920078253801626) (lf 3260675))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 128657222615126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277897) (lf 125909316706469)) (node (node (lf 1677893651) (lf 3277151) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 6375989319) (lf 68726792429613)) (node (node (lf 10404369013426501156891) (lf 3441023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279021593) (lf 52232641372183) (lf 136904835801273)) (node (node (lf 270361) (lf 10200743953) (lf 270361) (lf 270361)) (lf 1144019321196232862) (lf 6376087639) (lf 3244301))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 15704391786) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 196819158614054)) (node (node (lf 954848893111279748) (lf 3408231) (lf 954848893111279748) (lf 954848893111279748)) (lf 97318524526761) (lf 62127843434573) (lf 1957999)) (node (node (lf 2214830107) (lf 12482723845) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 14564384981) (lf 139104127525053)) (node (node (lf 11476983971) (lf 917521) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 105785658223678075989245982) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (lf 55530505150531) (lf 827491)) (node (node (lf 401425) (lf 3260747) (lf 401425) (lf 401425)) (lf 11879686315) (lf 1053962173398221003) (lf 131407546245291)) (node (node (lf 31337759301653) (lf 3506545) (lf 31337759301653) (lf 31337759301653)) (lf 3825508373) (lf 14295916691) (lf 131407344681134)) (node (node (lf 2214846487) (lf 139271) (lf 2214846487) (lf 2214846487)) (lf 499757) (lf 122610379350227) (lf 1153061708313116862))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 138550948364346) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 47834057990211) (lf 59930162520101)) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 14832738501) (lf 62129722712141)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954029718) (lf 121510330785989) (lf 1859763)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 8523341871) (lf 139103053766869) (lf 3416479))) (node (node (node (lf 368669) (lf 3391797) (lf 368669) (lf 368669)) (node (lf 58827026571307) (lf 139652339056726) (lf 58827026571307) (lf 58827026571307)) (lf 15638077637) (lf 130307497435301)) (node (node (lf 5704425491) (lf 3440993) (lf 5704425491) (lf 5704425491)) (lf 16040583343) (lf 14027448519) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 57349) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 1540282755446259734) (lf 136904768684216)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 4228325425) (lf 6376054863) (lf 3162383))) (node (node (node (lf 647185) (lf 3473729) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 16643981424) (lf 129205167022243) (lf 129205167022243)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 47830836371475) (lf 3539303) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 14027448525) (lf 62129856929839)) (node (node (lf 4093911069) (lf 14362001413) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 14564384921) (lf 139104060407996)) (node (node (lf 15235113123) (lf 16912449553) (lf 15235113123) (lf 15235113123)) (lf 5570617411) (lf 140202699612367) (lf 3326231)))) (node (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 11953940561512599404548) (lf 876643)) (node (node (lf 1450129) (lf 3178833) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 7315497035) (lf 131407411962059)) (node (node (lf 10330428900450345598984) (lf 3424627) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387141673934684180) (lf 14698569923) (lf 62129856716849)) (node (node (lf 4228112411) (lf 10200743943) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 121510733439131) (lf 17249059064))) (node (node (node (lf 1237127) (lf 3260715) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 125358553464916) (lf 101716168335525) (lf 101716168335525)) (lf 12027664488512300269574) (lf 1603340847750594596)) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 1695823) (lf 59930565189677)) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (lf 466969) (lf 121510330671253) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 917511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732696719070832476190) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 14564335753) (lf 1062975421309026468)) (node (node (lf 5704491029) (lf 3539297) (lf 5704491029) (lf 5704491029)) (lf 3288719401) (lf 14966972619) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 139269) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 119311441649815) (lf 25502392428)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 3825606689) (lf 8523603999) (lf 3293455))) (node (node (node (lf 1433745) (lf 3490115) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 139654620758136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113813212455107) (lf 1925227)) (node (node (lf 118207768879251) (lf 3457387) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 6107603027) (lf 69826572574799)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 136903762026649) (lf 210015244632158)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 13356277955) (lf 1144036915530088654) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p2306288 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a5f1c00112ce160460c8027004a1d5c5f1879b1326302417b8303063a25bc42a83b5181930260788c0906692f8e4c7839b17c52e3e4c5800112ce03c44bb857918322e3a5fdc029004e00945fd4b8f8eae009c0128675171e25fc10f8bdf11ce0cd43dd82f710b60c7259bc027004a0c7459982f712de2cdc1994c1b96a20c825f1c027004a2f8a60cc00106aa259a60bc39b0ec530565938550982724bc45d4c11929622da607c5810ead30363e0894900a9302610f8b8e979f2c3c4704b8f8cea2e3c5e7897e90d71f74485886a980b087c3384bbf8c521cea000c00113160d340128023177e2fb2263c4c5098d1f8601480250a611ed603d87b50fc12fde1f3871f0c21000619f800097930e441b3400197ee000460281cf0052009401181210ff21fec3e087b7118622b45e48c09070e263c3ba853112e616dc4bd8c0b8a0a173c2c84c0987362f22602c1cf1809301e39b86a8980b008c01281210ff21f044a48bc90736263c3cd89871326300e2ec8b969803058c2d94bff97be25fa5fbc33f17ed2ff6456893f11a92fee42b88ad063a2fe6398852c97ef25dc0788029004a008c0e781210ff61ff43db87b9115a235c5fa8b090a6225ca5fac5cd0c192fce1cd83e297e31edc456853097df17343c14bed839e04825e7cbcf17bd2fae0b18384906f1efc41b4833925e20ca5f4cb4911c12f9e385877e97cb06f416983ce97c70c845f0cbdd0ec52f7e014802716790d7e21786588003073c1af800097bb2a3c42c435f875e04f419f8bc9070e0d7c4b78bdb86060dfa403ca8f115d00060ce81cf0002201a5ecc6f917af185c3344bd58c2e19ba5e9c67b0ea5000619f800092bf185c37c866a80032f240008993027a0e1c4ab838912dd255e18183c506fd0006011802502421fe43e089490ffa1ee443a800107cd01562ec8782800301544af800112ae1e0c3c085eb0bc60ad45cf4bd18052009c01187550ea20d4c33a896b130e25fc1758617047a19045e7cbb710612f363c08aa5954a25225e5cb4911a52f260138025004604841908bc397761fea403c055033a00044ab80fb0fe21ea4403814b039e2f0a5e3c2d3011d2f163dc88d697870cfc5e14ac9959225225e1c025004604843fd87b710ae2cca5e0cbbb10e52efe4008bbd8f7a24cc3a144c7898e1dfa5c7c027004619ec5c74bbb927e215a5dccb4b0efd2ede49f88e2976b23744004bb3964a1e025d8c42f0cb92ebe3818672975b10ac2a04bab929621c25d4c7b91259201649b8804974f24b44978874974b1be43c04ba390ea2e863dc892d0e812e7e03d814d0fb22e7649c880697371b0c5864b93972621525ccc7c112922e5e37c877e972b1544268877e97271f045c8c9490f052e3e11c896a971b25243e0890d0e492e2e014802517092e263a1861f170f24c456c866a970b13f42964b8387161d8a41ac7bb10692e062f8848f0b652dfe371807096fb1d143b18b7b92562de649f893c96ef15c43ab4b758ae21d52576c23915da252258ec029004a2c725b9c5110ad12dc62ba875096df174c3c14b6d96320c625b5c4910b65217e3df885e96d322b45b3c7b716cb24ac3a14b4b96961d0a5b1c745125624fc42b831c96c31ef44594b5f8a5a2d76473891511612d6e18e8b5991662d5e46e885c96ab24fc4564b538c822d46567885a969f1c2c3c04b4d8df21d1c3c08b4b92522d264a58948968f19a45a2cb0f12512d0e56e8744968324b44978910967f17cc2b64b3d8c2e190259dc307060a007a59cc927105121863e08860966f25844ac83c30782023a59ac7c112521d12599c2f91663009c012831c965f08f441a87bb12621d12596c6d70ee52cae2bd8750965310f42a884d30cd12c9e45d8b25925e253a446c92711192c8e30f8732964314142f0843d0aa12c7e21a8668963b13fc2964b1b8a2215bc2b44b198e8a2b6e56d8856962f13fc4b94b15901620fe485883e96270be41c8831896232154587c94b11d92c3630b863e9617063c2e484ad09761ab2575c4ad15d52c2628885710acd2c1e1578262960b0fbc24e8479083e2c0e448893711012be62728af8960309dc3574aff8c321acc3444afd8c321aec3434afb927623e64a588f895f30b5c0474af78c321a4257ac21f03f12b9e3158ae695e709c41c24af1895e16c2577c8ed15db252c4174aeb895e1dc2574c73906e616b2573c62d003d2b96133838095c714a421a841308212b86316873a95bf24443924add91c62b6e49f892a95b324544794ad7863207ec32f4ad5879217f43cc4ad3831e0dfa568c1630b592b3e3dd88e6959b154c2958ac9116d2b2e34d873a95931f044554aaf8016082c5574ac78b7601c2562c3a515412b0e184830b003d2b0635486af055212bc0384abf8f361e5255ec7d9157701743d487cc95731bc43354ab78f46002a55ac62f09221ab2559c62f0c62007a558c00b155f01743d18aad926e1f2a44fc89f0fad2aae3cd879295531544553c8b7154b1f04551c9290e7d227e49b889e95431b7c36e8070953f123c2fb85aa953b1b0c54dc39b0ec12a66220848b08212a5e005807b0f4e24e43ec4a958fb201ea549c0cd01952a463af8a8f8f722502546c7330e82246c4a589289517101420086a695130d4409c4a87820a15a2542c165001a01c2541c02d017605fc0b2807d00e1) (ReplayFast.packedGroup 6 0x24fc48e47a58e761e9469d89f4987330e44564d3b93ba2784694c5811a46274268cc8d519a31edc4568c72990f028404d8081133a018c4b28cd08f4b27744f0873f09fa26744b28929125624b43e087b70f7222dc45688e311ae154c2a88cf90a52182c30680f1014a03341f684a1039a032c55989ed0f4a007c31589e917f6321a3d2c9ed1332258404881d50c5a002c4f487a317f61e9458687cb0d7e0172566c9dd13c234a44fa8acd0b9a027404d8d3913a204e4099833b019a346269cc34d1a6f073c3a1860d178b2f144964d29810201f4031805f1a52181c3cd85ca9a5334a43aa4d35875e1e0a699c7bd116633e2698c209064134be21a80a1013619d423289e9082634b61048b3c84770bac11d4d2b886a1192694c9e10b9a2774693cd231a4b0d544e84d2381ba33e445687b71a432354640c1cf0c192b364f089dd0b9a020403e806300be03c430385cb159a27d43cd87551a420cec4e880dd19f222b40e787b70ff6046a566c9e101e213f404e809b159a154c06688b70f8224a406e8c8113a1348604e809b00be259407e835501da04ea640cc8102752b3627e8acc9a3f018c02f85970b89347660889289a370e244ec4d1996d233e268bc07d00be345606481669a27154c5decbbd117d344609983290275343e02f8965017e03b2686c3c5074d313e040807f00c21e4c3c887730ee234341b6827903ea07dc62786a69a1b020403186ab0d52166420784929a170bac3924d0789fa14a2679cd0719e534262e7860a9a0f239c3dd88b118e934160f6873a9a071bbc3344d018de61dfa672c43508cd335630c86b319a9334e1a98334990b334c4e8858119a6274467289f513da1ea466989d1190a03344ee8cff8e7e33f649587b7115a33e2642c6190afe27d439f892b0f6e238c642863e99f7176466c4cf7870e1dda672c57713c1334e6728cd319ed33e627e852a99ef27b430c87a913f233d662c863e99e715ec4ee4cf180ba11e444887ca99df30f431f4ced8e8e2b7431f4ceb89fa2a3266ac6f319aa1dfa674c74312521f044a48cd98e061dfa669ccd3022218d4031806100be25943748cd90eed339e30c863e99cb32144f64ce3892a16ca670c3b516dd337e1da8cdd839e0f8a669ccd313ea0e1c06687a9068e336e58c832099b314f40774cd78c661cea3dfc7bf10f1334e0888cd299ab25243e088e10c7d334e02f89650af603ba668c4330892119a667c7030cd133361c380cd06760c82663c6f3198317643bf4caf89fa330429547a993da1ea43db88ef198e32ba660c8070ec932be30c81fb198232ba665c58113a1331e5fd8cc713e933265478caa998f0824662c35313a9330e11987249983027c04d824b043e2ae44f84a8f951e2392647c09f0136323a5fdcbfb0f5132fe381866a997b08cc1f04cbb8a0e2ada65cc5cd0b5532de0e7811a996b104c2a34cb38d621dda658c5010a062ac235ec6190d7a106c31e47a98f5232be10489d4995b252c3fc4cab8d761d82654c79b0ee1329e3b889f8994b1864651c6b30c7932860e480d90235327e1d78338993b002c41387a792721e9a64dc1cf07d132660e68abd957a01ea556c05d155a209264bc28f05160fa23d4c9ed0c3227c435986f10f5132562db86008f53238c0fd863d105227d439f8929125a1f043dc88ed122219ac39281d705161ea2414c09f013619ec64747a9846222b44cc896101221cfc494892d0f821ee447689110cd619a4391872507da128441487a90f4e1f34441800b00ba107406a85030a5520a61588999104e089a3d6c07b0fb61eb4414822699271a44344849f08f1324606c831a970b03745c24c8f86a6094a646c21f0cd5322e1a08c8985f20e2418c4c87961a321635989f099071f2c02e4c8186761d12636c5cd0ba631b263fc24d13a931f61cd8c7b98a61d8a63ccb7b0e852a46548892c98ef1cfc4fa4c758aea16044f089d118e713f4638c0dd0a5531be1a3874298db16ac4f24c6b85fa2ada634c4fd01ba2d7e5af863c956f1e9455b4c678d761d7a632c73f01ba318e4998c6196c214aa62fcc5513e9317606e831a98b718f462cca9111c9315e35a8c558ebe314e5fd893c98a32d742944b818a322e02627c73b081a311c2ce8770989b096c13085910b1e050c0a4847708e62ac2448c93711210eae20084ab08650ea61d5806b0751312e28985ac989312d42588658988f2bac2494c45896e10ca621c5190b6616ac2b680c10b7a0592563c5bd158d310639a854496e715cc5b94c3f86821d0a61ecadd0e7d30ee1d7833298731edc46a860c965f2e3c1a08b2e986f08a419a4c358e720cca619c52d115a2fee3db8b6792561cfa59bcba90e7d2cbe5c78b2f12e62d9c5fd4b2f965e2e3c0788027004a2cdc4bb8743125224ac3e087b71292215c18e8b3305ee25bc19983af078a01544c94b37971e00044b380f10ae614442b4856709c62c640788b36965f2e3c000896706a225ac59789869863173c3064c2f8e862e2c616cb55125530ae1528070889f04dc2a2844f0ad12cbe013802305d62cba614c7bd11d1309e10f8334984b1f04610c8b70aa12e3e5c7898b18420cf433d896a9847307c3af4c21867600046078966983f2d2449d4c1d8af21d5a60cc67517fd2e3e4c58b8f0002259c606c35517c716043aa4b8f93162f8c5c74c099282)) (q (ReplayFast.packedGroup 6 0xbac1f3874b0276357a6efc9e50ba62e5a6eecd9513ca1e6c4fe85d313e22ef46d58ddd0676028404e809b08ca11ac29f867b027627541a489d09bbb27a421a86f91aaa2f626eac7831baa253a6edc43517b137663618c549baf03c409989d09bab24bc4788bd89ba71be43344bbd80be018c5de85c898f331e45c14dd18cea37026e2c64b0e7533561d783b519a935162098c2c977b35143b48dc513ea36ac4f287a50142026c02f8965133a018c2e2842f1b82119433c843513aa0d2c6e889e10a0a173c5de85509ba310bc28884430ace151405c801f0c5a2b840f5865e9b9f0cac39d4db1875e01f402f83b513b20c0c1bf81671a2e03042b34d459b6236ac4f287a500be018c2e289f10f2227f437c8d449b9b10d42a84d458142026c2e9877f129e2534497893f11e223142178465086a19a430a872d0c3e163c4f6846f1a89371633a8dc49b970bac3944dc98e52371e48a89129b8b36ac02f80630b8a370621780a1013611b2561cac304f136c66dc807f010236c46e04dc3867604ec4e84db980fe02046dc4c2d8e7e30b42944dc180be018c2e2808100fe1c5c0308965085e196432f8679042e0204031801d03d2124c3564dbf8ba6355a6dec4351b7714442b24b5791662d5c18d4db98c521c5a6dbc3b50f0136d603d87d912720ba43e6805c9b671acc6734db18dae1c5a291c019003a148a6d7c33f07120be418d4bfb93da1acc5fd8ce68fb71f6c03d4b47968e1cfa6d5c9e500be018c2e2857d1b5615ec4fa4dad8aa222f448a88f30cd136ae4e8856f1b4227826d4c92d125e235c6d3c5cf19013696306805507b21d1a6d1cbcb0c19236e46e88da9b43173c69c4d9f878a1eda6cec6b50ebd35b600d816319c52b9e57389e895f71acc31f47b995f61a223dbcd6d0f4a01fc03e806100be1e64181837d06fe1ee40b38d1700321edc39d47b98b3e058c3dc873a9b372dec3b34d9398f2305a6b6c76d00c2017c1d647bb8d8618f23dcc08100fe26744b28ab30e2d1ede350827a8f4b35b43dd806300c2017c1d687a513b2255c2cd85c88f4b1eec4fc839b1b2627d43d285cd17060be449e89410f6e1ee446a8859013a026c30681cf13a215ec1aa8757027619ec06689d5067a0c6a6ccc75f0d8627a26cbc4fb0e7535ae6b581329b27314c6c94d9580c6017c2e44d938f76364660b89f89b1f24ac6c6c7b7127a305a3e0c8ed0f8224ec3af4c958c3e27b23ddc7bb0f4a020403e8c949b17020403e86069b132c3c49d4d87929236164a5890c9b07307c3b14d818ebe35fe60f877e95232a443a04d7d8b9a35ee37c8d569af31e743aa47bb8f7635b64fe8d6d13f21734040807d00c2017c1d6839b0ec624ec3e089490f060ebc1da89d9060618142cd837e9aef18343b18d7596f223526b9c09d013604146b8c355027135b63d2808100fa16dc3024d5391c62c323ddc05f00c617cc2e487a50b9a1eec4fa8d531a4a1e942b780a1013a026c09c813b0ac635ae29f84649aa71e942e6805f00c617cc2e487bb13ea15bc28880a101360cec6b5874112521f044768d6d1aa61194217867c9aa727c40408063086a110c249867d1aa627b46b7c6f10c3e19a26b6c3511a4935ae4f887a500be018c2f985c90f7627d42e680a1013615bc236846b082610bc21a89e90e82185c494892b125a1f043db87b911da238c46b86690c7a35a638d860a9a4b34e44e84b018c622c023ddc79b0ae21d54662879b0ae21d442f989e50a221eec33a89e88f771e6c3aa833b13e21eec1048d250f260f1464489d89a4b27c42e6808100fe1e3c38b879b05d6349419d81cf1ad20c641f482f70e620be4438873b13b21f043508385118604f42c84d69870e0e243b989d90d2e359e181837c989f1ac43b947bb90b61eec47388550f8223b430b879b0142026c1048cc30c821ac4359841313da119462784351a0535760668d5c9acb0ebc39286ef0f25358e04e809b06760d344e881050ae604e26b0c10516e50f561ea860c9abf073c4e84d5d882615126adcd3d0e75330e1048b0c8f4b018c02f87a5198617cc2e24cc3998627c26acc6a107092e463e083af1721355e552877e99ab2f6c4ec4cc38f4a1ef4031805f0b8a14642cc8cc313ea1cfc49487c1129227f42e68b96998727f42e680a10136020403f806312ca15d438c86f9198627b46a989e90c2e33542198465086a19a46aac8f10f72253c3bf4cd580fe018400e862f0d5e1cec181827899871be430f877f1292253c3e087b9121a23c46aa86750cf619ac4f489d50d66330c66a4d558142026c58f846a9aa701fc03086d70c521ab439d8303060a09e26a8c7190d4d353e358863c9a9b15d43ab4d4b81ba0c726a4c94f1a8f24bc4784d458dae1a9a6a1c0dd18c7318c3a24ae3813a026c19d834715c5347e37c89f095c72744566c10502711ef6031805f0b951e96040807d0c0e018c02f85cb00fa0204300859913ba27845668d1f0f4a1ef418289f50e6e17344ce8965060e007c61f84fd125224ac3e087b7116e22b457185509a830e241b347bd8f7a0c143cd87530e6e26744b2845108b21044183801e8f7b16043de4d3f80c225940f582168f7b27744e8833b05ee31d406e88b30f7a217468dc31b0606346a3d2cd1f00fa0204300859b159a17343d2491b8f82246c3994d3d8032006c3194d3b9172) (ReplayFast.packedGroup 6 0x27404d80f106a204c2610c0cd013a026c2ec855301e204c41a8867c95670be418c48e78a522d7432048af93d2277445788e713f92526078855491cf185c27e854b0142026c03e805f133a020439f8c2d126224a42098915129634ac47988b708ca19bc2aa8449043e03c400d851f080e16cc6f2816511670f1419c48af89fa176439f8c2d1252104c4a58d2b18411ef64f888e7115e0d7456587bd0b6e1e944f4861713ba13f404e809b00fa017c4b28063116627f43cd87951be62524695866911de23cc49f8915115a22f42958555019a03746eb494988660eac00d84050a3e16cc39d837702c922ce30b84fd0142026c2ec86f91b5a10d4695846b082619ec29489d5116630a469748e7915e0d742a580a1013626740408df0915f27c456587bd15661e6c3d28795075e37cc1ae85b713ba25246cf88ad115e22c449f892f122a21cc4878ddd11ce27a430b858113a231d41c387730d6218fc39281fb05d620a641489d49bbb21d43cd86d70ee60e1c6ee86750ea5367e2c08d9f13a13746363863e9b3f2b2c3de835d0b6e31cc4ee4c75839e37741f18ac38ea60d2433d89d495670d743de8acb0b6e27744fe85d913e21be43bf894f125e22bc63a494993e213f403f808113da1c5c378880113fa17643bf894f129224bc4a588af1176234c2a9860d0b022744472c11319f120063cd87908f7b1ef44f847c18d621d7a3decacb0f7a144c4fc87a500fe01844b2899d00c637d43e086ef0de21be46f989ed13fa367c3cc89d9075e0e2c4008941127a24bc49f88e511e221cc6ee8dd113d21bb430b8ac31bf21cdc559854501720cd46958dfd843e19ba6fdc2eb0e5520064fc87a50f8237cc37c880113f91f064fc87bd1bea37b44f486170d861f04695841318b51f064fc86c30c2e1f043344d2b8142026c6954df9882610bc4f48df78c2e1eea6fac57b0f7934ce5c180dd1a6625126f9c6ef0df21e444fe4df18cea11b42358425089137be18183389bdb15ec6e84deb8ebe37a640385289bc724bc4574cad96ba18f25d2c92f11c9215e4b2899d02162aca1aec9e106ba27d42ba835d13ea378c56589e10a321e942b388570f361e54194875490af2b2c4f085190f4a0d744fa8565086a159c0788de30b6e27744b2899d13fa35cc08589d11bca1cec30a8ab313da215c3aa8703067619a406e88ed039e32b408d485793c21e941ae89f5159614642b3810b1bc615946f2873b0b6e27746b989d113fa03c43b689f1039e215c1d780dd067e2e9408d894f0ffb24bc3fe4de59bc237a459d485780fa017c4b2899d0102018c39b88571bca0df40b24de9880e16ca6f2cde50e75379e35285b29bc727e44f0835d13ea2b2c28c87a500be259403185cb0ae22c242b28d73021603a42a2844d1bc61d5a6f2cab30816338a6f1c05f12ca0d4c07489d5182e15144a08413125e37444728d2d13d1215e03f806112ca267442b4da982ee1832561c73b0d4e1aa424881f515850d764f0835d13e12b9e00d80c119c520065c18da886bb0d742b7880095c71a941c2485783ee2acc13d47b78f4a1edc3ca455f8de219a21aecacb100214643d2873f125624c4496893f122a24bc47188f310ea235c2af835d15ce146420385b31bc21cea1aec7a51596146440089dd0f7a1cfc495893f11c624c448a88f3125a24bc43a88d70abe23ec42b807f00fa02042b6810513a22b8c4f687170c3e1bc439d82f706060cac4ec8c430f3211bc4fe834701ba1a445a6835d06352b8e28c807d12ca2674571873a95cf2cec39d455f92ca26742af856d02162acc5fd8ae68abf1cdc30a84350abe19bc334821f0aee0cd419c89d106760ebc0e786130e3e0f9a59dc965133a2cea6f0c07d00be0c0c6e9c30702c92b8e28c856d02160c0c1828c430922007a400cacb0f4a200428c8567021627e44b2899d15c61d04495893f127a36745c189ed13b22acc6d5c3030e7536a66cf89d89ad718546e948018f4a2b2c28c85b713ba1cfc49988dd1002159c08289d101e2073c1a68d6381ba046a5dec6f113d92b2e02f80630b8a36ac4f280a1013a026c56589f5177a278428285cf0e7e36a449489d1129622dc2a88553086a03c46b54bbd8f4a36ac4f28bbd13d22b2c4fa89f11bc227f42888565086a159c6b18965133a185c3a08931122a23cc33486ef0de21e644f6832b02162acc39d4de18ba635ea6cacad91179357e050809b133a0204235846d0846112259acb3511d92b2e6ca8bbd1b561e946af8acb13fa1e443ca86ef00c2017c6f086b11a1a1dca6f0c9f10ea227a433d89d51bc224bc4888d0a9bc319ec4ea88e51985377e6e38876959736546af8bbd1b562b2c4f84dd58c2e1be4592c7330efe2c9448f4acb93ca174c56583871ba9377619d83e307c2073c17589d106ae27526eac75506760d541a989d113aa073c1758cd587d221e643c887b11be1832565c9e50ba627a403080630ee61ac43748dd5075e0ed466a89d91a2e0c0c565837c9bab028404d86f91baa1e0c21a8951122a244c39282eb1b63275433d846a9abf36545de89e91b5627943d2876d0f3627f44f885d31abe27842888db10aca373621a8dd49abf37746ca89e50f3627f42e989f10eda36ac2828ddf129e25344a4892f127e252c45d88c510e2164409e8cd51b9a028404e809b08ca11ac29f867b13aa))) (q (q (ReplayFast.packedGroup 6 0x1eae49387aa9043249c41047f3924e1fca3f4c9270fd11f1e49387c68a1f24e428748939272224a41dc9391075207e49c881e8fcf24e43f34869926e21a241cc9371071209649b88248fdf24dc3f74847925e211a1fec92f07f921fe49f8e02894f24fc2534811927e2042406c93f101921f649f88c490c724fc431487b9296230a40ac87b10290a5643d8294835321ec0d4417b90f605ea05bc87b016d219e43d8866900721ec401481791ba205a3eec8dd0fb9213646e88ca9097237445f42c3922a0b0a0f2c91503c91cce49287329093248c3994847923e1cca422c9210e65143e452850e908722a4287481b914e143a253c89b094d206644e84a687fb21f41fe481790fe0ff2161c84b0585205642682c2902721241614295908e0a52408c8430529203e422829483cb206c0f2480d903207920d4c81703511f8e40981a88fbf20540d4417b902205ea3eec80f02f51f56406817a816f1f8c05b407b8fbe01ea3e8c7dd00f501763ea805c8f9f1f3c02e47b38fa20172005c7b300151ec63d8800a8f5f1ebc00547ab8f56002a610c6171841356e0638d5a95cf14845734d6d8a4235b2747c0271d1d2d1630b8b449cff18a473f4ca1867e32825d7c61f175d1d6e1ab875a9c27010c7094e4f86ae393a176c09705d9038601280e0841b009c10640fb806e03ea07cc03701f1089e01c8226887f00ec21f441f8052107a582c02916091076014841c808f008c02344f5813213d2024c02300913a4e33a8d4c9d1b027c7464d738af235ca622c03118891126021844889f3028427c40e9805a03a2075c02d01d503b601680ec85e7027c17942f5813e0bd20e9c09d03a5013601e804c960f0a145834af980862be2087c03f021d03be01680ee85e3027c178421d805e08720e8c09d03a108be020822e886700c4219421b805e086a10cc02f0431085e01782169caf00b472b4c75895631d21d5c03107553a4633b87569d1f185c31086230f47002c10687a3126e2072746c29705e13a2e0e7833f07c53a260c785cb1d0f01bc1d64e85891e16aa591c48f0d59247649f891d16453a0e24786a69d03123c27448ff922a23fa6cdcd9b0e852166497885891f724fc47d4e7f8db21a9c25586589cfb06dc1bf4e7b95421dca73cc26f06f91f5e3eb807a9cef0a7413d4e7589d61842739c1c10c2539c614883189cdf0e843b14e6d81b20e8418d47d380ba23443e94e6b8bc614142a84e698e5a18f2733c6b10cbd399635a87609227244c48a88d89c4338843914e639a02307c6ce4e618df2290a72fc617147d21ae435807a8f4f1e9c0054c07980e0df2442c927110939761c380cd0635220e49c88828eb719ec2c0875a9177141449788bb0aa5396e3598a409cb319ec6074e57817605fc0764e55809604c2729c1f103de0df2728c7370c5218b413d837c9c9f012c2c08138927b1ac449e48f3843e1cfc498891511e6257a49ec93f127a1d82726c6ef0f31392e2ec8d569c930b341c247598cf615d43ac4e478ba6336244fc4f5113e01ea722c27706f9390e2e6877e9c83104c3204e3f884a196271ec6b5148138ee2f987989c730b6c10f824a9c6f146439d4e35882638c621a8e309c67104c718c4eb08c938be33b87529b0b1b0c71148ed9b0a23b2716c67b1a9938ae33d87569c5312342084e278c3e2902712c5051479388e3928e218ec22de44874e1f885a196270ec38506fa06045604e1b80f61f5c3e146e78dae1aa2372c6e500de1b9a6adc0c91ab5222649b88889b1336243354e1980da01ac3744e178a2616dc3ba8c4b1c2b16ac154818115d601c25d5c1b9037a2c2245bcbab116d2ece39f8d1d0aad23c65d988f09a2b0c0c39d837d07060f0c68a4e1387862be2708c2d104f5383e2e085bf00e1383626185509c1701b403783a6986b0d540828c35027211545f28754986b06140e881b1035e30d42b34be58ad215ac39c8333066a1e345f24b458e822d143374e09871628c2703c0310cb9381617b873a9c0724743994e018422196a5e3c041178d37fe1a987529bf30f2c3c94df5805a00c42a24df3867a375a6f8c5110ae2150a6f2c4b30ee137761e287929baf08245a88cc29b3f27140474d538bfa0f343ca4d3b8b5a16bc20684948faf24dc3eb4b5196a20c6263ac401092930a62bd8a5e984319a45e7863c925b1ccc69d855091c700b40188546915f1e843c848ad826610d44a447cb86ba2b2c2db89dd09fa152c3de89f513d21e944cc80910c2e22bc2c181110f961cfc4958931125224fc48a894b115a23cc45b852b0cd22ca433785550aa20afc05285db0fb301ec07c87dd12161fd23e6c93f1aa51f2e3de89f5154e0d743de8acb0b6e152c4ee84fd0f4a27d44578583086a27a4616841b0136028420984670e7e24ac49f88ad0a5630844fe892d125e21d4498891511e6244c471843d0c2e266404f809112c227c433e8c290aa6176c3e6866b043e037c1a8824b03f618fc363805d0f9624dc3eb807b05c61ca4304821f0c2e266404f809b0122258412581fb0c7e1b1c390805d0f9624dc3eb807b057a0d041f347cd8e7e24b449788d710ea24c448a8913125624fc47189990122258437786fd00f61f6449c87cd18ea184c38d871f161a367c06f805c9b3f0a3c1f28d2f875e1e6263ac09112c218240e6805d0d8e0ba43954c29819a) (ReplayFast.packedGroup 6 0x322c0fd861f14ea1b5c795c42f0cbd3b5e7638ed71e53294c7658a189e4f1c0c5274ed79d8e3b5c5118aa51d493bce2be84629daf3b1c76b8ea5129e2ea47798f1b14bd3bce4a78ba91e3625543df8ef310c62eec17c85251316270c1da833d07123a2c18d836706ca2acc1f081430292076410282df01c21f9441c8ab70c4a0992792c6b919053c8e28a842908213c761a2877f0e5a1d0c4948c110cc6154276bc2f91dae288c50d85051e093b5e17c8ef310fe14147658a5e93733b1c1ad89b91dae29b478e8a691d4a25543df83b507123a2c504857f12b21d52790c61f14c93c7e3818a649e3b2874765cecb1e370d143a04f19927e3b9e56d8c3e9daf3b1c76b8a571726286276bced71dcd3c5e2bf8f009e1705245584ed78a0a0be47858ed69e1f1e9c3f880f89dd71fa43e74ed98132025430849b99db228a44b789a7142a28bc5168a2b09fe173c4dc8a35068a1d0c616892b125210645aa8c110a56037c06b8edf90fa3bec2c849b9945228b427f89b916aa14ac06e8c0d140126e65168a2b0b9e235460689b89db33b7c76c8f071dd63c3c52584fd1e253c3e27f85cf14a628644bb89df135e3c3a783ca4d0b9e2962775c2f91dd6292c27f8f069dd70be427e85cf1dd6286a770c9e5002e004c00a88a49dbf3b7c7708a3f14d225fc50e89b7149a3c561a282f909fa1d0c495892912662d5443f8c111e1b236c2a88eed9dea182a770ceed142e28f451d8ee114893bb67768a53143225dc4ef89af14960d1410484ff1e193bb627e8eed1e2725ec4d989e31436297c787c209068a3c363a18ee512553bb617c84fd1dda288c30b8f0592362a8a76fcf05147e25fc4db8a4d14b20be427e8f0d16aa21f443f852b0a52163c1fd80d7093a3c3c2a88c1111a6182c2608ede9e23107c00588869e1f14a424e852b01ae0fec4db897f09923b7a786c4fd05f222e446a85510aa6182c30681971e1a246c455852b0a52037406b83ed0942107c3f7c8810fde03e2786c60b098626dc4bf83f91dea22ac43d85910b1e052424d8edf8c46187c76f4ef587f214ac29480d709423bd2782cf05142e28f451d8f0b8a0a3bfa782cf05149613fc17c8f079e0e22ac784c61712353c1e29580dd181a2812782c4fd1e0a3bfc50d4f0589fa0be4776861710922d8427e852b01ba3c0e60689fe9e030d543aa4eff85f23bae30b8eea9dfb0be443f4efb8aa6185c0ce887f02960bec77cc7ab10113bde1aa87529deb107c4408623156d3b5e5138ed71de725347524ef1860a08ba777c87f12993bb630b84ff05f23bae3998ee990be24fa773ca631726286a772c2f916aa2eec43f831d1566186c30e80df01ae0e3455b8c831dc7106c2944ee1868a141476dc2f91db53b7e23d8edd8f56225276dc7431dae24aa76cca3d0b9e28ea76bc61710fd3b566f188c697270ed45c9893e9da72e7454a4ed1934625ac4e98783077a0eec39f892b12662d5443e887f11b614ac2c8858f0c36187430580a709822a5a767c5050aa53b363a18ecb92523b265a48ea4927f0e2449f4ec79d8e174c2ec8a4a9d8f295c2e78a629d8b09a43554ec38a8a0ffc2b44ec18bf617f400b4ebf89b2138c2354ebd9d56102c2b44ebb87160f8275cc2771c393ade27984f115793ad60db81669d6710c432f4eb185a20b540fc4eaf811a137c357892704f13ab604180870c013aae021803f0ad13aa62718448997f187c65f4ea7943e282c0e7834907c53a961da87829d3f3a7c53a86bb14d93a8e37886869d4306dc0b24e9f94ea3a645364e9d8c2e1aec31e4e9b918a22fc74cc6190c7926f64de8a6f0d76299a703c02f1c0d3a5e27386051d2b022438c4e8d89ce1c64301c0890c0d17fe301808b0bfd380e04380830c0d273628a89c98c5e1cea4e2c1bb021d27062118464937b1ad43618a649373320450049b5803a07d424986ae936318bc318801e935b15140c6854092971e942da894a9353042c19949a587221b0c4ae89a197ba1d824cec03f00820cda4cdc06d02c9264646881ef0661248e0f4892292bb0824589495986aa28224a5c5990b72249c038493f85f20cf41048318889f15f43ab8511020a30d422749398922104249bc57b125f19d43ab49278d4e0a743574925839e0d241f449238532085a490c2071619247e307891392261caa00fc989003d24564bc8914921725d448548dd93222372468c98d11a1232e4ca88ca918b261446248c392d2230a45fc981117d22a64b688a8914f25c445348a592fa2292047c965011d22764b2889c9137258c44d403d805600f2019c95b006521be010886e858b0b14746404d80560132023c093008d01260498048808f00d40234049806a0122047c95d011d005e00b808e802b005404740138026023a00fc9c1003d24564d8801e921726b400f48dd9392007a468c9c5003d232e4e6801e918b26f400f48c39342007a45fc9b9003d22a64d2801e914f26a400f48a5936a007a44ec99d003d226e4cd801e810b021400f40838106007a021c043003d0106020801e807b00f400f40338066007a437c959003d021e043801e807f00fc00f405d90de0172005c86f00151fde43787f6905b21bc41647c990de1f2203dc8d100f51ec646887b08fdb23443f647d192161f423d9c90b0f651ebe48587ae912f242c44b48539216214a40dc9271035)) (q (ReplayFast.packedGroup 6 0xf841758a429c2b1dd43b88e150b593dfe104897513ba2e9442c8ab3070e1dcc3ba86b10b7a2a846738a409e670be42c283b507120cf479987829e5f029c7974ee586b63b947684f778302062c2d885471e27137c63a4ee58b6e1dd43b882a906b6017c1d34ed18b6e1dd43b882a90a26238c70b89b9031601c457585b101763a824dcc5130b6e15ec2a1497d8c3e246a384c86712a908ce17c897d137208cc4c989cb13f6289c5408a4914c613fc3848a7f068a1d0c495893112662d545dd887d10fe371c46d852b0a523e0430a80df01ae0fcc76885d10baa3b945368c8b082627ec4e5899303f607f432f8ab70f561ac436b8c830fb629d453d84a10dee1c8a772c2091dc93b461f9858f0c1612742608c8311222adc313847a8e13292427f8a2705f23dc450983430d0703747bf423385f225f44dc8ed104660d1434185d30bbe177451e897b1366278c5308f1314b21d0c495892916aa2eec5a487090fb63ddc43f85290a560fcc06b87ab03b6322a7c0c3451e9b0be47a64f77947a26cc4bd85010a061eac0fe8c8a9e270d143a1892b17762edc39e82f904123c4c765c31d0e5a149c32046839d963b42119c233148e298453e85d31d4a13fc4a789551bc61efc6388a110af21d5419d83b507120f841758a78846708cc75285d3147a297c3418f769eff31c445a885f1ebd3df652e8f458df236da384c3bb0f021bbc3848f4514b53de640188f696b707f41028cb08d07174c17c820916b61a0c7bc4f7b952a02b43d34b5b8ba6173417c84fb16b63de67b88a0696b708241a180dd063a216c56c85750aca376c52e468386860b7606e8b5b18e108ce4a6887d129e0be41ad8233148a262c4e189f314be13fc2e988470b22163c30a81430292051c2378b9314d20b745388f450dae1dcc3b886ad031e0a6c16885c504f212dc0f4865e85bb0fec4a6887d12aa3134313847308ea1a0c3d38ab719062a541c6820505ba0a52119c2330ba63ddc4a78859127d08ce1198b931eef29647b9c5751e291fb62808503156d08ce11989550f7e253443e8863129e216417c83b507120cf4745836715660c6c1b283e11662050c0a481fd040a0bac16f8265108220f43f680e109fe163c42383fb1e5b26fc3d5423392aa1efc4a78d4710b20ed41c4833d04653b4617c8a25142e286c27f85d31ee6288c552877f0dde3b4450e8f451e593b462e984ff1da13dce50d85d3076a0e243c189550f7e3a2c4ff8f718af23c027a4c7030f013b3628687aa92fb3d244be89b91ee23dcc1a28f1914b2174c7664f758c822a542528aba8da31b4402e89089ee73dcc52c8a690ba615c4752875512aa1efc1da83891d1625627b9cb930ba6297c2b88755076a24fc1c48bbb10e63a2c1aa8a069ee33d244dc8a1b0ba60ed41c48783129e25545d487bf1d1627fc2b98f71187e288a7b8cf0113fd3dbe2b887509edb08246ae4f4992fa26e45138a6d1e9229fc2b88755127e0e245dd88731ed23dae1758a7a9ed324941aa8a129ec71bc46854f579dd223aa6aecbb7177619046ae831c9e9329b478c8a269b7b14442b989e5820a159a4becf570b9a3d244dc8f630ba625f450d89e514c2297c1a28ed714b615bc381861f0e8224c456c8dbd0cd13d8e7ab8f49132a29fc4c989cb13f627f45138a8114c63b5c1a285d10baa29d43a0892b1ec624c27b3c6251ecb142c43f4f6395b20be430f887f0a1a142c7b0866b0e0e1f6c3d5826103fa07927b0c22304422a5a7abcf49137214447ab8a7f144e0d1417c874112562eec217856f0a8a03347afc38906353d760e6860c9eb71f5c4404f5983f6322a7abcf491eae28947658a7c9eaf3a944a7895510b2351c5d487bf187e0e241da898d13ea288c76b833d14e208ce1f08ab3046632fa7aac65d0cb20a9c10b4f5394463cd453b4f5185d60f827a7c10506653d361c68f4b840a0c627a4cf2913713d1e17589249e5315c478ac6750ea13b5e36b8ed71c1e1dc2786c50d0a16051c54b4ed78dc618a43b982a50536197c35486ad085213846234ea7870e1de24dccec7137218d476b8ea7148e271c4c78a5515020be47528eed89fa253c4a98de318263c344234ea78c6a3b1c7538eed14fe264c4e58a2714ae3c545244eed9d4e3b1c7948ec71d4e3bb2612cc2512513bb617c8eed147a297c27e873f125624a443f8c1116921544331877e9ddb0be431a8ea50a0a253c4a98de318262ea442388db0aa2154c39f803b171e3bb45224f458c521b5c35387710ee62bac79f4ea79d8e3a9c52b8a4909fa0be433a8f4114ea187c496887f123610d445c88d51156154c305860d0a5614a427581130826118c2c08a129d4f3b1c7538a3b149613fc17c86751e822c945274ea78cea3d047638ea705f228f452d8f4389fa2c92753c2f91e823b1c2828b250ea216041da838900aa3ce47534f418c521b5c3b887730cb212dc79fc18f0b891fd63d787f49e7b2c9c3bf4ed793723cdc76b4f3b80aa3a2c79cc7bf12a93cde33a8b2a9e6b0bac19e83e09e67253c4a6895510b2218c3df8f3186360d9c74583e302de029c0ca8f2f829a03843f488089e5b287c592c61f0e062c9278ec94d0efd3b5e4dc8ec71dae298453e8a55144a2a0428282f9068a1d0c495892910fe2d2478e4ed785f23b5c53f8a2714ae298c1a285050e8624ac5dd887f0c2a) (ReplayFast.packedGroup 6 0x3eb450c4fb9867a214a7dbc093012e08f27dac2b5057e08da7d7c74312562d547d7436b8e8624a45a487830bba177c3c0892b17763e4c4318b5503fa009c17c8f9d06d614042948fb387e621fa1b5c7af0f56202c3ed814d05760daa7d8c7d71906106c2984faf8fae1f6c6418f970f563e7628180d718c53e5e28084150a513d4e5d4886490a70ed41c4847110a63d4c559885f177624d443983e105d61d0c53b4f538b0a11c44298f9d0bbe17742ec83b51f2e1e0410285cd05f20ed41c48f9f1f5e217c49a87431ea6283a7d7c2f9076a0e247cf85851f260c6c06b8f53141e273c4cf87431256218c1b38b9f06c93d4e1c483b51f5e217c5dd893510e61d0c7a94faf83fa0e241da82f90b0a3e4c18d80d71f5e21941b38365029a0aec405883f0e0609927d7cba90e86294c7d6c5191f5304147d3c5770acd3e762c28f971d49131e263860a9f2f253c42c8f4d1f260be459889550f7e25344318ba9076a0e2477283e106ce0d94559831b05be076406b873f029a270c644c80910161eac41f84a704c9214e17c858513a6268c51183b50712214c3a187810f0624ac2ef85dd1776218c7c9831b06ce0d9406b8b9e88e311c419e8c889da727446b989e0991311c47698f9706b63ea464485cd0bb21df47ce8fa70d623eae17c83891bad3e761ad8fa90ee61dc41c38e0b0b7a2acc1d38bbb10e61bbc7ce4fa389f63c22644c4711f2e32244a78ea49f2f3e5c104835b1d4a17342ec8fa90bbe3e9c7d14fa980be01843de83a70ee93e9e7d48fa70dae1b8c5638e150a323c9a7d3cfa9149a146470a85bd1f4d3e8e1ad87730ee2382c2de83a70ee61dc42de87bd070e1df42ec85cd0dde0d6c7d18bbb10e63e7674583e105d63e727d1c7730ee216f43de8387040a07f437782f90b0a0d6c7c9831b01ae03747ce82eb0de61c041f0887310c60d9c1b28b15829a2c541324f9d80ce28347ce8a509f2f3e8c1de8f969f53260436b89850de626227d3caa11e3d3e8e2c28fa2991321646444ed39da636da7d2c21f197d3b4e2388fa50bba177c1da894f10b23e4c2c289550f7e0e241f183e1012a0bac4df8ed29f4b1dfc4aa87bf1f4a0ef47724fa58b0a11c43bf8fa3929e253443189550f7e3cb27d0c57508d90b86392872305c23ada796c8591f260be459883b507120f84559831b06ce0d9417582df05ca07f406b814d1012202c41f82651e5a129e2808625108d11c625385d9143211c419d87550af20cfc4ff447193aa25b425385cd0bb2286428c8e15158e16f42dd82f906b611c4377877d07123e744ff8f9f81ba3a2c5e0831a9f3b14642bc85670aca040c07f81650b66137420384951d563e665508f7b8c6209b4354447193aa25b425385cd0bb2286428c8e15158e0a0c2ef89a312d6274c2c283b508e21e02253c9a312d6274c17c84a7076a0e243c1894f129a255460988630f7e0d9c1b28e8b057627fc429833b1f3a1d542bc8a1909fa211c2a8855303c613441fc8f7a90a725543df894d10c6253c42c8389076a268c4b589d30b0a2acc772885308e1129e3bf894f1826253443184a7077a3e647cec33b05f20e2419f836713fe06743aa857914323e6e27e85529f33129c1de877f1f2f25543df8ee58712071c1f144a78efe25446e3894d10c625b44ea82f91dca0a0c1c68ac70ee2129c35882850e4a2882429c38d05f20a1c253c3b506c911c64a788591f2625543df894d10c60be41da83891da60f841b3836515660c6c03c80a703b20534404880b10421eac42987b3041a106417684710d8a13cc2534f9589fa211a772cee506760cfc5f189fe9dcb1dfc4a788591f263b946444f9385f20e3c799c0df06353b964a68863129e21645d289a312d6274c17c8585076a0e24769831b06ce0d9403c80d703b20534404880b104220fc3d9820d0d7a0992769c9550f7e2534431894f10b20be41da838906ce0d9418d83e1014e05341578ed29c2f08cc7728e171e662a027c8c017002601027c7c31b02e20d9a7c4c689093e1a42799ca7d144a16147994f85973a20ec1328369014e05327bbc6290db6197a799c34513ee271c1da8f310f021e0c26985df1f09385e1ad8e17132a27f45138a4914fe144c2db83450eea1dc470a838705523e3453686d71eee0e9a70bce171e6629127c3c6c509e61c8a7bac2090c2e330c3868f749e67285c1a289ab13b63ccc2ef85dd1f0b1d0449589351776218c3df82f9076a0e247c34e179f0a0cf47c285b70eea1dc415483870a26238c1ad8f891d4a173470b8c4b0b56018c04089f515063e342a389e90dae31d27c6c20916322aca7c5c2090c893e262c28f309f0b288c55285b70a26238c4ea8e150b9a3a92772c2330b0a3b945128a81067a3cc47a28a789f070d545084f3192aa1efc4a68863129e216417c83b507123cc27bfc6f91b953b961ad8ee513fa3b445244ee585f2161477289dd12ea285c4ed89ab1e6617342ef85dd0bb228ec28c8e15158e3e147bf8a3f0dc60ed41c48f891f061e0443a887310b2218c18d836706ca029c0b88b9f85762e7a7c4c38905f2253c4a6895510b2218c3df8f8786360d9c1f08e8b07c6029c0b782df01c21fa43ed4f8586760d0c3aa857914053dfe4ee89751e6617342ec8a3b0a3238542de8f7f10ea24447c186b11542290452186f31a153e0e3b98387076a)))) (q (q (q (ReplayFast.packedGroup 6 0x144c2db88e30f0601542e68ff30b56312c2a185410956100481580e701c62a0c0b280610116020c7cc8c74a0af3a842d850558b6e1614292903b20521e0c09e85cd1895414e2bd8fe6a05f40bc2d550518f4e0eea827c65f12461ab2826c0df19f1412e3cf8002a093185433550478a424116183873aa08729c430c8a68a08325543df903f876a40f61c48e8aa0770cf47985039860a40de318873aa06b0c14570503382861642818c0f90ab140be0db85b0a05b08b4198502b82fe02ec074502985f20e24745836710c621ca813cec71b7a281a812c6d70eed40861a38c6f01ba24ac5dd8f5e9fbf1b5c32f4c9185f20e3c6484f9f876a3df617c8f9e8127026404a80930c2604843fe88d6978b095435443bd813202544f98613178a3c6a1ddc3bd07762a5266ec38b19b93ca610386cf161908ce6588528800708cc0018f7d144e3f7c5249021144e3f7c5248b83128a236c4a08ba910b22574536874314fe3ca478b8c8114253ca67948ec69d933b2449d50238c421eaa7bec00304660ed47be501f90be251c5c14f7d973e2e0c49d8b491ef93eee2888544973f174c5cf499788f6226402e89970015000e7dd8003144e292480f9021868a0d0c8108a7e815b0674056814ca0433c5c509501f9f76000c5248513144e0be4119839118f229fc5c1894110b20c6c4ae8a6d019a29242bd901d885e151280dc1eb0e7540660d18199023d405e0d385d715293fd65ce814c907f2c6418d40039f76161411983b50006285c41f833b1fea1e0c4a78ba90e7e288c80ac57b0ea93ffe00a88a89feb0cec2ec8a191fea2dd45114ff5868e39b67ff89fe907f20fc5cfd00f0f0520fe34289a313a60be41c885df0bba2e0c4a0893b10b221845a4831b06ce0d943c080a7173d000e19e80029037005446847e99fea283a001c0030d0b0be41c88e6c8007161417c83911706250449d87fd10b221845a48ab31e9a0c6c1b3836500aa1e043c181fd014e0aec2ef814d1012202c3f487f3107e038407d82650d0a211c40d800320260254049811e9f1f13d43084e6d9cde250449d885910c23e3a5eece6f17ba39b2809c5dd0bbe0be41c88b83128224ec42c886116920c6c1b383650f0240460678b9ea01f40144a6500d9dd60382805cf310f0540261a28c78a00f24ac802cb791705400e4a2900191b618325b9c57316e502c62ab8551016203e27ffc5cd0bb236f450c4ffd951e1d827fdc0a50a12154a7fcc6290cbd3fde3818a7096e704141998b73066e0c14183854107fe01027fac5cd0bb236f45294ff38ae215fc5024ff1804a008c000811c9fdf280c7df8a3a9fdb10bc3304feb820a04da7f4c42f0a8d3f9e21785409fcb2acc7a681fd15613f8e28480ad0aa53eee1198fbb144e3f7e19e8fde9fc306643064fdf970625045d488591bc60be41c8874315660c6c4ae8a7f03f603745368a131ee2295c27e8d071fbb211c20986151fb719d432e4fbb84660ed47dd405785f2250449d8859108e21841b3836503c61a141328057040a05347e9c0d7063d3f3e17c8941127621644308fd906cd3eee17c8391170624ec4308b4906ce0d943c0878305763eec5c1893b16921e0c2ee85df0f020e4417c886106ca0aec1b3894511b6250442c8de30b0a1f847eb8fcf13a6268c3e88a951016053406f831f0a5607647e34fcf867a3f3a7e8c0df063d3f3e6f18fd70f06177c2e687810576015442c82f915663e4c7a6831b03fa03747e88fbf1fa53eee2ee85df170625045d48fcf14463eec3a14fcf8b0a3f3a7ecc2f91f260c6c06b814c9f9f2e0c4a088591bc60be41c887e11f9e0d144e189f3152a2e747eb814d01be0c7c29581fd1f8d3f5e28180d70a553f3e5c189411bc61f844a288db12762d245d4885905f20e443a18ab31f263d3418d89c313e607f406b8fce9fab2b644224b958bd62e52268c4d10aa130562f58c1517cd3f4e4d789df1f9d3f464e7899f1f9f3f04263c5dd098d3f363ba87730dc62b1a7e5c7d7152a3f1c63185290836106464180d50f4d385e3eb8a951c2e3f1c6314e1781b603446418f970f4d10de30e861b0f4d0dae2ec8f9a84670be41198e17086e2894540836b14220d0c1da8f9e9f9331c47e3c5010a061e9a7e2c0ad01f53f0e314865a9f831f5c3ed87ab1f2e320a796c1ef04f10dae512833d144a16141b58a7d076a3dc452a8055129e25344aa88630f7e3b947964fbf8a3215e44f2436b93ee271c3a1892b17760ed41b58c8a886f385c21b82329f73037c06b8c830f9e2adc238c7c70442011c11c443788e2289c19e84369f3f0e247cf4f6b8b023c523fac4fd14ad10de513843714fe0be43fa8a571ed6284c06e838910a53dae5138437181a29fa429cb5719f11fd617c83891ee2284c06e831b177621cc7b58924886f27ec4e5899305f216141a28743125624d45aa8bbb10c61efc7c98f4d0712322c18d81fd01ae37f421b8ee5029a0d9a21bc3450e8624ac5dd82f913f6272c4c983890636037406b8c8b03fa3d347c9892918220ec41d988531f5e295c2eb84fd0aa6154407c84370fe937f6404880b0f563e5c3d948538a320d143a1892b17760be41c4831b01ba284c4988ad9075e04142bb8569086a110c429873b067218546fe4853860a0c1c465447188e2214c7dc834114453ef655287829f770d1c4ff85cd0bb2) (ReplayFast.packedGroup 6 0x2e0c4a082f90722289c7cc8a13162607ec16f85cd20be378c17c8fdd0a510b7e4c98a27162607f45c189411bc63e4c4fd8f4d13960e4417c831b01ae37f44a387bf150625f40e3900f127621ec4a08de305be0f6c7e08fcf098213fc2c74b5b944e402453f8b1303f60e4417c831b07f703341fd497da0062e0a1fdc57b0cea10bc620865c8007015c51389fb1396264c0018a81209629ec1c4833d05d60fec4be8a6d041224fc42d8bbb1b8e20d4439823d046e24941f48f6907c2011415e8a13038207343048fd90e56295c36286c71576405a4beca2714f60bac1c49013144e0cf41c48ab303f60be418d80cd07f6173453d897d14923e64509905d10e2417c8058b5aa0bf13f427f8a571f7e298a82eca2705d6403a4bed03b1fd216dc763857120390fee5138a7b05d60cf41c483fb14da082449f885b10aa2eec5678835182221cc11e8237124a0fa47b483e1008a087c50981c1075e3f6419b8a5701e20cc439c897ca0b71f1c3e7497d9f36154c524872d0a0a15fc3208a63082616dc2a043fb944e29ec17583892026289c19e8389156607ec1fd8a4914f625f45adca750dae18a47f7497d944e0cf47c9838905f22acc5ad82eb12fa21c48074b5b944e0bac1c489fb1396264c5ad84f30c164154807d00f144d41060e780e087f7289c53d82eb07120fec809cbbb10e6403a1fdc525144e29ec175833d071227ec4e5899305f20c6c55980cd03f6404c82085b714c60fec0e68f5d07d241563df88de87f70cf47a682eb071241541fd88d310e2182c30683e1122713c427981c707622af21fdc2f910f6163c48d859107f605247f284f3093e244c3055055867a0e2455981fd05f20c6c175850d0a163f943d784f30fd6182c07088df0f7e2492820cfe90e6a3fba809c38905f2289c19e831b019a29ec17587690dae29d47f484fb201621c4807c9251ed20fe4509500b85f225f27c2c60b0336184a798c13d0b653cbe27984a50e453c3e12a813d06d139b631287aa99bb10bc5ee4be58a0a3c225eec5110ade1502170c6f105c12e7e28985b70a851a1628985b71fcd0fe62c0892e80af412c1fc80570d0a285c5c1893b16920ed45cf878300aa286c2e68be48d0b015c1fc83b5201e1e0c736833f19ba40144394093895616c202bc3f90722412c17c8685076a2e7c0498bdd170624ec4308b4906ce1e0c02a8b4f0f0206842e68f0f1f0a015a5eec093173e0cf4798878300aa1734797409387220be45ee8343173e024c8054f0f9366267c7df89ae80af0be449d886106ca0aec1b3894110b23c3c03d87d1152a210440580570a063f1c0a681fd1fa13fbe33a865a97bb407c7cc40938686024c17c8bdd173e26ac8094f99868631727c2c9e3139e3efc4ef4f2f9fde28f2049c9db01ba024a342c3f907220be42928f850ba6177c1da8f99067a1a145c1894112762164430831b1e5e0d9a7cccf99170540ee28885131d8d3e661a189470f7e33727c2c525076a2e7c81d87829efb141c2a84f0f804a009c18f4dcd812e1ca2541cb831aea182a227c0991d6d0fe6825800315060ed42278a1707f217342e985d914362f9650c8b931f7e27fa5c9c33f1ef90fe651083b50f0625543df903f13fe0be41c4894d10c60d941b3894f134625ac1ad81e3143216041aa8105125e2f946e68a1c83c7304c17c84fd0aa23f8c7cd884707f206740f18f0e889f412c5418a2506b6113c2e685d30bb2286c50c85130b6e15c458485ad0a8606cc060902b01ce0592227ca83209628941da82f906b61e0c4a689550f7e40fc4ff8b93143615fc4ea8355125e113c50e8a190c2e141443f4b9392aa1efc81f89ff0afe0be41c483b5129a218c1b3813d0a2616dc2d885ad0a86150420084df01c631d481c88a89507412c0018a8317261e72670c21f12bd322627e855097270be46448b93076a0e2419e82eb07c221d4439887110b2218c5a4831b15663d341b387830f022d3c0b881fd0342174c38086f31366278c7c28a9497270be45218a5d137e261c4f78ce10ba613fc1da8389129a2e4c43f886310fa299c30a8365189a163c12a8a6f08de1b5c3564c898b0a3e64820894f129a255443187bf20aa322282cc88b087d3f660828579027135c608285791ae1322642c82f9148626fc4c383b507120cf477283e106362acc1b383651e9a0b7c05381fd19123f62820c58505f241045cb85df076a0e2419e82eb0f020f8438086f310ea21cc42c88631e9a0c6c559836706ca029c0b881fd1629410650683b50f0601542e68fbf14a13e661a18f9920823d12814c6a71f3f1da42d54f999f3e290a541ca831f31409e43d88d29f3314947cc9027129e25344aa88590f7e40a482ac3b51e6b0e2479a502990c60be452e89bf130e0ed41c4833d07c60f8418d8ab306ce0d947a681cd05be029c0fe80e10fca20e455b8f6704c9409e7cc83b50f0617342e9902699c3338452e4f99a0823e62808c615163d3fce26b84f89f330d0c1da82f90f061e045a785d30bbe26cc4f18a5d071240fc814870110ea1f4442c880b19220c6c067814c950714942c283b5150640ec3c180550b9a29547cc8dbd14213e663c185df169e1e044fb89c70b0a0be41a18389207e40a443a887310b2218c648831b20220d92541c3b50b0a1494541903b0f012a0e82585850a4a0d6c37790552076)) (q (ReplayFast.packedGroup 6 0x24ac494893516aa2eec4318b490f7e0c6c18c8f9306ca0d9c3c08783169e0f8406b81d905160aec0d08fc0a2031ce4018802d0022003c00685470b6e174c45250ff9f3625e2703c3550ead2a1630d861d156d078e0f185752206003400780111c0e2374542879b0cf6000c68c4b7180ce00ac017824f04a60b1c1784a8583c62a145b850c796ae14c2542c00d001e004470388dd03c615d433a867b0eaa26044548209218e23ac66186b1150a1dca873c2eb046d431e19d81e321ce25d417b885f22020c72703c2f70022003c0068e0721fe19d433d89811152007c36190c6a20f0e6c882c2eb0df2388a87fc1e30aea0cec0f1833f12d23fae016802b1fd5381e0f18011001e0034703833b0eae15e419f88c29c0f1cdc703898103c6439c4ba85750eae43fc880c0dd06aa25a287fc2f70022003c00683531152082418e885912820c0c874cb8312e1346618188a69343268418d4c4f84120bac85d887507c12a16033806521d1259619f838921a5078e4bc873900ca00c4016802b0022003c00690ff11ba2a140f189650a8a25d46918969035b04ec09b81ad03a125964bc8965132a0034007801121fe23742bd8011001e00344ba8a850b02230c68c86751302185c88041e392f225944ca800d001e004487f88dd03c61ce487e8c4f0e9a1d2c881c031005601a42348ff308d9313e4ba84fd00d201942e2833b05ee1cdc008800f001a0d544618c4f0e9e381c4c082dd06a60824454510189fa0bdc4248b6118e5346639b8e071302185c27e803100560044007800d003e1be46d6843508ce13ac68c860a989f25d427e8a850e720194018802b0022003c034800d0ea219d44c0801f0df2185c6d6843508ca13ac27c84d50c16022c26c88d91b8e16cc391816506e6313a4b2c00d001e004487f88dd03c6259439c806500d2440c2fc9100a20725e4008800d001e078c87f88dd12ca3aa43cd91030f26139c54282f7006200ac034808f0c021c4416a85b709f226144ba861f09fa21fc45c8f9b01e2119c232874f066d440e0f1800d001e004487f88dd12ca06f488183cb011d440e39c806500d217dc880496586061ce4032806912ca440687e85c4950b1ce4008800f001a17342ec85cf132a22943cd88010f2a0b5c4b283c906ee4404047496590021e6c3ca82d70e722594033806500d20f340478a85220313842d950ff83c61ce403280690eba172c87ec57b1be9396633780f51ec1078e4bc87390022003c00688e312ea13f40f18e5911b943ee2e68794a1f31b0c00f50f191da007a72cc30312e225d45c189411bc62164638896906aa43c44c0893f1cb225b287bcfd70416080c06f90f5883643ce20c8ab0a1e31cdc018802f1fb543be35886c30cbe2602875c91b1275078e4bc90eb132a176439c88e312ea0bdc4ad8021060625c41c483b500aa2e4c4a7894d10c60d940f18366a1db137c2d850eb80ce01943cd877521d30c0c1d350e78e7215c46fa50e583620742871c1d10261339e1058ce6a1c31b6c36c80709b2b15546ca866ea1bf102426b8448a1bb10ec21e8a9698571dcc3b8865b031e30aa86dc3a3074a383c03884b90ee1436676885b70eea1dc41d183a5097201c286bc4ff18e143361c2837d054a433286ac9410ec1434e27e80dd16ae14b2868c3ff0891433e4a08ba50c7943360c083aca1970dfc14d8384a193250454e50c78736375a862c72316832d043a050c3856e077413150c187360cf410490baa123185439a90910c7942fe68590bd976e243a85dcba510b242e631f90b78e5e0c626c3cd871a1542d61e2837ca167127420e506fa0de18f2858c61d05f6211a557c203155d42b61cf86cf0ec1308e30e82fb10fd23b636186170df2308c3c088ed0cd223bc6a38b7912221d841e9872491db1b0c47690af121d316e01d90ac91db1be4611877f099e00ec3c088ed034e185c3618dcd0f6a223c62d84cf07da176421f4c238d86308a857cb79153542b655d90a691db1be436182bd0566257c4768724a1570e44854c31b16b214aa853c4cf214b069c54a50a3819e0bf418d50a1809611a255cc61f1571427e2158bdca13b005400b803ea137188c48d50998bce2f9a84bc3451f19425628387a6a12700b401885488bd717ac5f35091882615025b2c91d16c9423e27f8590a11b02e4074508b819a20fa844c0dd18de2b6e56d831aa10f07641438264a0db41b44a1508583b60832689c4fd1a25420e0a187dc9183200c4605081927621ec2c74c258e8213f4612507f90ce251a83ec621108d41ee0a4814301c141e65b08848a0ef0b8c1f04c5d867e31727cccbc11f3141d615483a69b6708246d95073994a41c65f48d00a0df2b3c422506d9b8e1c8a6e6c0991b992dfe3708b7e9f6f3edc10489e6a0d718a436b802f0062197a834c03b006e1552833c6f30f0141963eb90638f86011a830c4ff1239417e02e88a29fa30be41c78fd0a0bb106c3628f8aa097198c43f502d87123d42809c93f14b1403e334872d0aa1400e1c9900319064026364875ea0070e543b14fdd860a40b21c9c3931fb31b2c3b048e59826378c4728f9a9f9f0d247b4c1cf07cd37f636387249883188c110866a97331d0c5cc892892bb16b416fd02b0a8d000e02b8a2700060cf451382df14da407c4ae4b5b88262cf216fd01f144e402453f8b5b1492) (ReplayFast.packedGroup 6 0x2a6c4a387bf1e6a25b48b3c3530cee2dc28b2c761221f2de44394cbd8b46124a2c3c21f0671126e008800f001a126c45483450e7a078c018802b005e007c17587411262371c56c85870d62197c30a8629130a1bc439486690cd613ac21a821f08ca32f4198833902560d622c3c011001e003424d88a9068a1d044988dc712562de400f82eb0b0e1c9437888c520d6443a2c3c011001e003424d88a9003e0bac1a2839b0e822374498906b1b8e161a8b1c22f0671458660b88dca2bf078c198833922bb04141ac4cbd926a1efc4948b4912562eec1d78781132a0f144b88389197a322a8acc7811329455e59b89108b0f2614378872489370d04008800d001e1d0c4958931125223ec56c849b070e0e6c1cb83990712237483589850c3e007c378866b0022003400789850c3e229c5a4896312b60194010866922b2455c00481df03ba3e24348891b1906132444887d7003e11e40c985850b0e059c5cb89571329455e118915722b7209c113515983c6019c00782ad057a09ec3c090b51329455e4b1802110762aec8618f88893700c4017849b0d6219e43305153857a454a8aac1df03ae0c62556caad044d454e15883e089371d0c4988ad91b8e24ac47d8bbb00220034007823112c600ac010802f003e366c46e906b130a1bc430f90c50e4a1a1c344866b05b60b8c17481dd043e089c1258b3909360d4441e87cf118632448614fdf8c523f7a8a8c6170c7943be008800f001a43ba8a7c6130e431c841f4514d8f56106429450ef8d6a1b0c87788c50c5226028a5c4ff0a553d2e1cb8f4aa2930f1c1be5147872e0c648a2c28b07c102de06b80b6a2870e1c1bf51418732073489a4fbb8ae63eea89fc275070944f62678668a27736344395139859a1aa289bc275078e0e123c3c70d0f0d3cce1cc8f32a26b1d0c5d383e2a2471e9c853511d8736037488c511b85a20e125abc0dd16ae31ca88cc31b10b244564a08c16a2271b0c3b3509380ca00c401680690a8a424c28985c8a21b22043e1804701ba1072880c0a702953f661cf8fd89a3b34742aa50e3806200b4855c5b71fc3144c2a34eb78ba61e0c2c883af027a0dfa733c90b196715c42888df4970f1b343af491387de11e21e9c4ff07a5238e2ed8fe087a7037485542bb970e1d02119c33b0495078e39b8031005e238c4b681e3130219e432e41e38022003c00681e311a244344958bbb060625c46458389222a0aec49a87bf1262371c00f873912b60084105891305c608cc3918cb307c60ecc1e9844f121632446fa857d12d132ce4b1895b004207340e38eb68467003c006801103c62344886892b17760c0c4b88c8b0416244c10182bb1262371c00f8f871266236c5aa896312b6008431d8721223a184c4ba81cd0465244e007800d00220c0c4b88389222a0aec88689350f7e24c46e3801f12c6256c01083e90e520f840e6891291c70aec88689311b8e24ac5dd8011001e00341818971003e1cdc018802f05d624fc3928e6713010aee181897111c6265488082bb12e9238e008800f001a078c468910d12562eec181897119160e240338065074e1bbc47189350f7e24cc46d9113003e1cdc4ad8031004200bc659896921c61e643c985cd0ed23d74305860d0cbe448c0e38981130a082c37b844ea1c70c8c8714cb39d1634e41d785cd0f31238e88a913512d21ce44718975221a24a46089119132a446c87f8cb30dde44344958bbb001a0044007830312e21ce447189751f2624d43df89311b8e444c00f895b00ce019401083a70eee1ac4391872505c60ba42278ee587663b92659d10d12562eec18189710e72238c4ba8f93226a25a4889806700ca0e9c659910d126a1efc4988dc712562eec0068011001e0c0c4b8801f03c623444ad8021226e0d4445482eb205a3e0439583b10766113a89bc065005a00ac871813121ca1e6287fc0f1020a43fa871c065005a00ac871511ba2322654886892b17760c0c4b8873911c625d47c9913512d2444c0338065005a00ac2e683a70eee1ac488d86ef0f320c8c871c3cd0656438a88dc00f001a004418189710712443449a87bf1262371c00f87230e4a182417182e922360f8a88cc73911c644644ba51358e72238c4ba910d12562eec008800f001a078c468830312e20bdc1a380dd1ebd44ce1a3908882ef0f9c0bb83e0a2631284683512fa25a0f8c0ba8cf8a25b05e467c511da2261ce4018802d0022003c0068df50a8e16dc45286130c16073c2e7911c87a70044007800d003e0bdc4b1895b00420ba41e98f331d6d44ae49988db1262371c39483db0c2544a637f85dd0efd449e37c8784a24b0dc413c5123a2261cdc00880690ee61ddc3c486a709be16642495113801a00440079112a2430e2c3b0511f8722366a7adcf5b083d44764b485731229446e1d78011001e003400f81e311a2256c01085cd034e1e6422786ef218943be018802f21dd446618182bb12e1445e105839706310aee1c482ba9a330ed468c51158022003c00681e306822342889c8dd03c631f446851118396184a880c011001e003468c8011001e00340f188d106820e241da8743125624a45bc8b490ec61e0c88088dca21f1d8446e510d8022003c00681e322171cfc4685109841233b2881c1bd036e0e0215dc30312e20ed4008800f001a078c468834105ee258c4ad80210e86))) (q (q (ReplayFast.packedGroup 6 0x337c1c390b505a2023c877827a90ef45e424d89810022003c006887510ee2ea46e387471a162634361879b11b925c67248011001e00344b888a899bf0044007800d11522494175898892e325c48bc849b130224fc5dd892b0e8e2634008800d001e0e242ba802f06aa230c439885b15b2393466f89949c9b146424d89810c2e17cc2b28567086a0ca472686689c9339244b883890022003c00688a9114a39244b8849b1302185c8bc849b13020044007800d127e0be47c688551236263427f8e669c930034008800f114a39241d783c5132a003c0068011005e3ee41aa8cb3118625d406e90ff129a2dba87fc4ff16aa14aa7dcc00f001a0044454802f22f223441ac873f125624c44948bb7177620d45a487830b9a36f47dc89749c9300340328c3b02ce004400788a5005e45e4724885d17762d844958747131a0d5465988c321ae25d2724c011001e0034454802f22f2126c4c081e3041239241aa8cb3118625d406e914306413dfe24d898112c600842528419035a320a724c1e3001e457c724822e9877078c0078089021a458a613c10d06710e861d080d906412dc611782d5227125b628290fe835b256c01082fd00d30bec55b402f8022003c00681ad11a200bc5b888a922f21d1c4988dc7126a1efc4948c11187625d47bf899512da25e427e8c270022003c006801f05d6126c4c08031005601a423384eb0e56372c35886b30dde231427c8067001e023426c84d50f321aac1e2827892db0044007800d003e0bac018802b00d225b4233846909d615dc6e584f911861bbc7e784d91a5d25b624d898103c610d4222896d0662087c5a24f7f8022003c00681ad11a200bc00f8b71115245e424d89810e8e24c46e38ad91bb600c4015846709d63dfa8c9c4eb08cd45f61e183c1011d309e21a8c26a2ef0f043cc4c27a2f2126c4c081e30aaa2d140788c26a1ff178c2a950e98022003c00680f1020a358c461402f805e26227dcc49b1302258c4ad80210412330c59e841b0832261417e82fb156e1eac6708321072e0e643e74ce18936260420c841b0412258c4ad802101ba44347dc828d0479261624d89810412258c4ad8021063a3d2c06e8fb8805f06b424d867d22f20044007800d035a23443a38929182224c456c8c3b12ea078c01791770662126c4c08617001a087c115866b12be1bbc4ca87990b9a06ec87f808f0bf62712017c9350f7e24c456c849b1302019c016802b005e0ebc4c2824b043e0cbc4af8995078a25c417c838921120f8c4b481c11ca906b60d68ce1132a003c0068011187625d48bc81e3022203740e79093066603c408d87fb16aa405446e879b0eaa15d44e28794a1270ebc1e28b9312e1338667081ad92d21604032802d005606b2670cce112f2176461d8d2312e93fae6a3895e99c30044007800d003e30ec4ba9179093626040f18feb118603740e7909311ae1ff46a3811b01e2338419a5093802200340078feb1186073c61d897501ba007c8bc849b130200c40158011001e003430686130b9a174c27588a50a3215d42328567086a03c408d8f7917b1405688e873118e135d63068d75182d30ee008800f001a43a48498995202a45f44618cb312f2073c2ec879d21c62294306850503c6235c4698c131692154c8c080f11875424e008800d001e43a484988dd0f364052849c75d0af6424a8c8c6170cd5463e1db918987722af28c0c5e30f0543a6008800d001e23448c088c321d2003c006801103c60ccc1d7918911ba46361cd918b9d162cdc43a5189875e45e4008800f001a438c45287471a6e24d42e987bf132a40f41e288a6a1d30034008800f230243a48c3c9150a2215bc6fa50e981e2003c006801122f2078c03380650a961d0c087892b125206e40d98b791822461445290e311ba0eb41bf90e8a30b14148c1c5cf0aa54606032802d005645fe2be81aca2fb0194016802b0afe06b27f5c5791fd545ee007916ca2f3003c006801122f20cf445451798682263419d867b16e145de0f18332a2eb13f443f517389fa15528b8c5ab22d3139c35350ef8e1e17dc3cc506b8332066c3c14cbd85d61d045d383e0930b0b24178496d87960f34047449b93120044006800f12da41ac4c28031005e1bc465e86610d62126c5b890ee893700bc0188cbd0cc21ac44b6906b130a0044006800f09362634378835321df22a417590ef0e4945663df88b4a1df003c0068011067a43bc1d7896d20d62614378890d12322d243df902d114e0f148ac516785a608ba877c96d20d6261424d898d006200bc3788cbd0cc21974358873521de459c1a98b70a2cf087c008800d001e1bc4454822f05d60b5439289111a8e32fc5558994a1df003c006801103c60cc419c833b06aa0d4c07888c311520bac39289110ffa459c6fa90eea2cf15ec877c9751ac7073c6b14cbd893619d44c6496d801e0034008849b131a23744b68995003e45a48778677220e22a24b6c989197a0ebc4b64cbd80220034007849b131a459c45488dd21de00c40178cbd0cbe18a44c2916f8de245aa8b6c2d5045d45ae175839b1c4532f68b4916703c6019c034800d0c8e1bac39d8cbd06620ce41aa874b0f2a15844e24cbd8022003c034822f011a0b541668799197a1aba8b4c067006201a401786610cba18a4375496d801a003c00888dd21de126c4c683c512e2) (ReplayFast.packedGroup 6 0x126c017831d0b5a082c45285cf230a1544079843b21ba2adc37e8f871905399e20991509cbb0aa439c86e91c3210ac6c3c5410a8e33862be80e89967003429e82f7007e010c44e87690ede383c2db85c11cf61b8c45288c5117e186458d89150a0a32cc78288d09967003429e8769113a1dbc00f85b7007e010c58d8ead114a24542e785c11cf623143588085010e15ec3a8867b0e2e22a437888011196361c5cb453d801a00fc021853d1636245229ec00d19c22344659873f1266236c04385bf09f216dc452803f008600f42e7860d038214f472681cf118539362be813299c3337c670891499bf003439c8cde99c3003465985c1010616fc0e8808709f216dc452801f007e010c01e85cf0a7a15ec235867b11520bac09988c3039e0d2430688df0f7e0fa47e783871a321dcc3cd88ca99671dc43bb8cb30f3600344658739010600fc44e857b0a8615040c5842b00e2074407483a31c9e015c4534cb3801a02143bb8e311966007c39c8737010e2344670854708261cfc4958bb71c921ab44628ca5085e22fa724c4ab092538c614d91249beb0a841784ce19dce37d2659c00d01061ddc65987710e7233843cd878d11a21cfc4958bbb1bea151c2a1800d05ee234439f892b17760e1c1a0831903f624d43df8041007a26742be88c306b2073c22c83e905b609326fac38705ee03341a0831a99c3003439c8083010e1e7c3038cdf8ae23aaa659c7390b5a2ba45f6c18102c92abe4a78ba9221514f60c685c50a7e14f42324995853209e24c6c18302cd262626290a4930b13fc2e98b24930317b41dc878492f3176430549758836106455749698b6e144c3bb8e5d0a8d258e15e912292b72ca421d847d102d07fe30b820703fe21dc4ad49218aaa133c2a941ff961a24840ff495b9ec22a5411b828d157521de1118fb50cd5126e07a85530336046a103c20703ff07fc55841e389fa14b4104802f08320c74190872f05fa44b431f87ab05261f3a0d6c5e3172d00c60068041007e0bdc17c88b3114d00be10182fb063900ae8b383328043407c58940118366043a007c5e31a0100360068011001e00bc015835311a20d44461803112ea126c4c0917904621cfc4958b5512662ed45dd80dd00ce06b47998bf1093626044b1802108362aec3e281c980922fb20d6c0dd093626044b180210e6214b420d8419035a1f0c641804903920482033c39704160c82032c5050b9e1542018c011001e00348c3800d0022003c01888a5005e00ac1a888c306a6368446840318022003c006802f00560d4c468873f12562de4871916080570034008800f00ce00c44858513114a126c4c088a9005e00ac1048355118613ec032897922f2258c4ad8021039e173c0f18b21230a154407980f508763d844c688d7106608dc175801e83c70034008800f00ce00c44858513114a01944bc85cf005e00ac1aa88c3039e023e60988d70c1900c6008800d001e00bc01583551186019c27d806512f2126c4c088a90c2e45e406e808f0ff622e446a88ef039e046c4c6854f0b9a176433489950dde424c3cc402d81e20ce2015c0670022003c006806512f2234439f8931106a24ac5db802f0056173c452851312ea078c1ac402b80ce13ec008800f001a01944bc88d10e7e24a4608893311b600bc018802d005615442a9843501e221dc485898512d215f4232813309d639ca4c2c11106b121de008800d001e234439f8929182201944bc806709f6154421a893311b624c441a892b176e00c4015852503c6230c2c181cf1cea1192033c06512f20044007800d115200c401589850a4a13f443b898911a21cfc495892912662edc60888db03c6230c2c181cf00ce1544718861080cf0044006800f093622a40328979130a2624468873f10ee24ac5db81e3118614942c180310056173c03384350cfa11a24c6c02f006200ac2a88611086a13ac232874f08cd2626032897900220034007802f06aa230c4c280dd22f2073c454808f0ff6046c07980f509fa126c4c0861711de22e4594820912c6256c0108d2311ce153c20c8f610cdd2616008800f001a242c87e800d0022003c485806512f222a48bc849b1302258c01088d10e7e24ac5db8b791776261445290e311ba2624088820919860e6c36686cf06420c6473782fd201926261ac802e90d721ac1df49858022003c00688d10b9e37d44b8c57d1a72230a43bc02f22f20044007800d106220d44988747131a0d5446180dd011d1a0607a86808353051c1d981a88d0317947cd41e389362604008800f001a22a430b802f22f20d54468873f221208244958b3d1776078a033c06512f213f424d89810022003c00688a90c2e1cfc4988ad912523044594892b176e24cc8bc896312b600842aa8b450cd203d407982231ec22a5420c8817112618f424f868108f90196033899500ca1be44c441e3811e129420c8ce1035a2612032c9711c9221dc2f8917d00ca43940179179005a00ac0f18105187715dc099487792e2392428c802f10ee45f419484450ad921de724802f22f23eb40f1c00f001a004424d89811152185c0f188c306b232cc4ba80dd011e1fec47790e90b0f161c335408f893626041048bb71776330c59e8321063a0a4c1cc8f7e80cf39244b88011001e003445481e300ce0f142f98c3b0f2a1e64377917b003e0ce408288c310ee)) (q (ReplayFast.packedGroup 6 0x1902327c7350142026c04087bd198a2bec4f486290c5627b482985750cea27744f0844909fa119c209864d13e2193c6c58ca919ea27e2327ccf315f627a431489ed0cea028404d862b010233142ba844908ce19344f886f11b72193c20989e10f7a1cd482989dd09fa16044e8809f19ea27e440087710eee27f43a683870efe094c4aa89d50f7e3d1a67ac6b51bd533ce662857513c2018c0408afb13d218a431584950f7a1cd403f807d190f17342e7915e95f727c4662861519e62bec2ba8c8695f727b43d48afa990f33cc3178635198a1ef42bd8c870cf61d244ea8cc30d621b0c6534cf399e6331639a87bd1a5627742a0840519ea27a44f88543019a104c66286150142026c6b58631113a038c4e8917b13fa34c45cb894f174a21646a3833f22862f641048db0a2f71e6c4fc90918d86424431e4d6b99ea27a44f887350f7a34ac4ee8541082633144f68d6b13fa1e6c4fc8e9d21232b3c4a18a9c9ad727c43788cf513d21acc3de80a1013634c4680894f12a2351c6e38d6b1a1636c621a8db09a5734ac4f84ddb839e368a695cd2b00c6149467a901113d233143de80a1013611b433d8ddb13fa1e6c4fc8c5913aa330c4f44ddb9a62376c56c8951172d404620284329bb7028404d8ddb08c934c639a807f00fa020403185cd0bb227842b285670ba631b42058ee1092a16b431880c1113934ae67a89e90a4a33143de873500fe01f404080630d861acc4fc89ed0f3618c431789fd113a10cc37c8d2b17b22b644a88db713b21dfc2e685d315a23b82636c73518d933d667a89f09a1b058c2d84cf58c5227b467a89f90cea1bc4050809b1b3a25042358d47202133d666286750eae18a44f6862b0f7a1854050809b01021e6c4fe835313aa0bac236846b0c9a10d42248777199e152c1c388f70f7e24947694cc58ea219d43aa833b0ea21ef439a89e919ea27e43ba8771070e1ac466289dd0a86424406688eb0cf6217c69889d4998b27a43a889f10f7a33d44fc87710d6233144fe806100c61ba431780a101361494219867b08ca275421a8cc3179e2f6267accc513fa27c447689e8998b27c43a8867513d234344fc8755198a1b0c30a820919e934363de87750ee2018403187510c8e1ba43498d0d0f2545e62828eef2301459e2ec8d1f1aad458e4ee84fd0aa2458669584130a51457e2d58ee0a2871904397831ca273112420584070d4d109e36c84270d4e1394208512d8d661a1a015c02b0669449613b86aca2170f1c3888798a1ff09d41be82d70d5139665878c11201e15442ab870b0e5a141c2848e58a01f2c3c608900ea1fb0bf455850f7809a119a876c84d12a543a628885710a81438e25d818f00e13b362858ecca1c321f42c7908f0f0613340cf80a702e20b043e887db152a202c3d5843702960bfc43f489f8ba61cfc4958929126636fc616887d1692236c20d908f0f06131c305819f0582227a835c3a30ee52d3e5d28859216e190215ac781169e41ac15a8a948c8b00a40138644a1bf1d0456e8ca4a1b7144c8768c4aa1b3037c7ae8bfd19f1225e23d88971015429606289c4a13b274400a80170026230a849c4f312f1407e39c8331066a06e4087500d88da437c23440bf817e03aa7e6c18b01d136863ca89c506713436030805f1a190b7e03f807d01020b7c6d08ee085bf104c16f85cd1a713df61f68f7c85bf312c08882de9f7301fc03e808109f6144c2a885cf1dc134de209807f00fa02047dc80cd0a8e144c77085cf1a6d3ee63a38933176a073c08d854f1a6d3ed62098bdc9f5b1ac438e8777070e0fa2006c00d21b13e4600690da9eff003484e4b7f801a2dfa773c00d21c139ee0068e7a985700346154e15801a385276bc00d1f992dce0068b729d7b00347c84eb9801a3b5a756c00d1d71021600680849c070034701494b801a252a041c00d010500fe006803e933b00344ce4087801a021a020c00d00813aae0068eaa808700340214e5d801a3af2707c00d1c1d38760068e1c958f00345634071801a01c2560c00d15812a860068aa0958b00345624d1993322584659c0dd039e00bc0908fc90f8a01223d2c7390b621e942d94971831e060c1c0453da1ee33e224dc53d0af614f44688ead117e007c24d85cd12e114f60068ead117e32cc29e8739008600f444e85430a82104c25c8d191542007c72e88c50eea3b9c2358f7f11a23e3661e8ca49eff0034041803f007a1d2c0e8813901d13466006853d0e7232cc2a084b91d5a104c2a188bf0d62010c01e80e70316230c3ba8ee708d6007c8a888eb159e1efc498873f11a21e6c33d88cb11520bac68c8fce9dcf003404384f89d5b32cc39c8ead20a62342756c00d010e14f436b86e1092a22745bf8cb30e7200fc0218ee7163610bc2a3817f0b623ab2773c00d196614f437080870dae12544628739007e010c2b685ab122a229428282f70e7e2474495449b801a00fc39c80430ada2454659853d0d62021c44e849b0a0a22942d685ab095e1254550817f0a8e30f47334e758bc61dfa24dc2f70936231430c8f048937003439c8cb30a7a1ac444e8aa10936150c2a080e70826230c6378e7392562edc8a8449b801a227429e8aa102da00fc39c80430ada245465986b105ee00cc44d886f0afa1cfc461892b126224a44998347176e2eec6e38c11176a399c2a380cd02fe) (ReplayFast.packedGroup 6 0x3b8434c85aa90af08cc2a5864d13d218544cc89610cd219ac267843f03ae222c3d487a70c6218bc051889c8bdf046432689e90c9e27d439f893115b2173411987350c2a17bc33484350ada215c3d445ef8c9a27a42f786c513e117be26981190c9a27a431d864f13ea07244ee873f126a1efc49988db12622b644958b550b9a08cc2a587350c2a17bc33784350aca44bc445843f07ee14a208cc64d13d2193c4fa81c913ba1cfc49988db12622b642e682330a961cd430a8c7f19de106c20c81190cde19ac21a84cf087e1594897888a8233193430a864f13ea27a467786b10392277463f84190836370439f89350f7e24cc46d8bb512622b644958b550b9a08cc2a58735133202444b085ef0cd210d4267843f0aca223c44685770f9227440cd87db044a088c005804901a2073c08c419b9a5627e432687cb0eee0e1c32789f5034e066c1a683e28bdf0afc2f781a7033634ac4fc864d0f961ac43bb838713e2233e38e83e48bdf134c3778d2b13f219343e586b10eee0e1c2e6854b039227744cc809d0136024454a87d1119e44bc69889fd0bde1e6427f89f1075e14ac38e911107c203346e1512f8aee27444f891118c9a27a404889610e361b1c8888aba9b8319344f4864f13ea1cfc4988ad912562edc2e682330a961cd430a8999012203c40d2856d086a102c334866f09a60afc3ed87f301f627c40518bfb0c622272119c08112d219344f4864f13ea07244ee89e10e7e24a4608892b176e13f403190111a5627e43e587350142026c03f807d08ce08cc07885530b9a27c45fd86311b8218bc44e8ee1018216b26e0c1c913ba13f48c14c858c9a27a430a821f0cd61bbc19789f10f32257c4fe496988161122119c64f13ea0d044f0823312d234ac4fc864d0f961ac43bb838713d2193c4fa81c913ba1cfc49a87bf12562eec27e87370c2a26640488961190a31fc190841b0832308c06f80d70f560ce43e783af1b730a341f04c858c9a27a432789f50392277439f892b16aa18ec68349698c9a27a432789f50e7e24d43df892b16aa2edc39b86150c7a2c3419c864d13d21ea4318862f113a028c4f083af0392277432689e9133202444b0912f12e908ce30a864d13d2193c4fa81c913ba1cfc4988ad9126a1efc4958b55176e34ac4fc87cb0e6e2664048807f12c2087c0f9866b045e090c4f8833317f60ebc317889d225e028c1198b0d12ea18f2119c6b10e3a1ddc1c383e08393193c4fa864d13d234ac4fc87cb0e6e1cd430a80a101360724209840512d2150c06682330c62227405c80e313a20d1c3a0892b176e2eec31e86410d6208243bb89d5070e0c6c17c89d9190a11ac58d89e122ce27f41e28d6b8672090c1994c858c9a27a439a8d2b13f21f2c4b48543039210141198631113a185432789f50826038c4e883470e8224ac5db864104122754030821b013e026c21a844d168a087c126423393da25a432681c9082627a4050809b046611ac21a89f10de21acc6104233990a27844f687351a5627e432687cb12d2150c0e484050826113458d80b904662272642c9ed03921014209864d190a18cc119c1ed03e619344f4864f13ea027c04d89f10cfa08cc86f4c8592d2152c6af4c7f8e7e2b7432049699a5627e432687cb13d2193c4fa81c90826185439f892b176e18f43588777070e19040fd89350f7e24c456c857d13a2116404f809b13e20d340e78fad07d219ac175821f18fd072669589f90c9a1f2c4f487350142026c04085470a82321431781c908ce2f7422441c980fa01fc04089691dc234ac4fc864d0f961cd42a389e90a823214318862f113a038c4e8864f13ea0d1c066873f12562eec01789291822028c4cc89610ade278428285cf0aa210ec55b87c30c9a193c4fa873f12662ed433e8231039125a669589f90c9a1f2c39a854713d2150464286310c5e227407189d10c9e27d41a3873f126a1efc4958bbb01761cdc2d886990d4a25a43bb82f9070e27641c28cf3875e3a2a636c0a1013610bc233464d9ad6253c8c389f1232a0d7463689fd13c2193c4fa80a1013601fc03e80810c9a17342f98d391dc227442bb8dc108da27742098cf28c9b46544f0862913da27c4378864f13ea18b4315889d0e6a185432685650ace10d407f866913a22b644988c6e8c9b35ac4a78d2b13f218a48c389f1232a0d7463689fd1b721e641d789e113da1bc443a864f13ea1854050809b0aee1cfc4e88931069a073c56c83e30cd20e1c21a87770c9a119a636c063010218a4315849513da31b468051958c5602042a58449230e193c4fa80a101361cfc4958b5508ce104c2178d0713b9461e4f8864f13ea35ac39f893115b224ac5aa89110c5a18ac44e80a30c5227b431a8d2b13f218544cc89610de219a48c3835d159610ec2db89dd1a0e19e4797841f13aa22046208ab6a30f461c33c89d4a30f34ac4fc86470eee0e1c30a864f13ea35ac39f893115b218a44f686f10cd6087c33488750c5a18ac44e80a30e6e266404889611882088c175834b07d20f840cc83af21ba0ce408589e0a00f401c39f517d82c60e0a8bdc6bb0c7d457e86b8ee0a0bf1b0c4f84deb96f239ba6d8c10b0ad936663588c549a5734ac4f84d8ba0be13d2695c64f1a5627d26b5c64f166e27d2695cc531b3a27b43148d9899e713fc6164cc58d76316474e4afb8412))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc10f833901e20494082812b13c246147708b9f13ba417427e8f9b03c615542ed80d70c2e21dc11090dc9a6f2c7c2324439887219a2694c57d0a8534664fa834107362df44fa4cf784ee1aa259fc519167d31de1cd90c121a91f2e5aa8bb71cd10b7e114833080c733dc63b8afb13fa018c56789310e7e27d447587bf039e18d43e5877505be0e1c1f183af10be018402f83a71a52082468c89d49a53046418c832105ee037439d89dd0a2234a268ccac318ef018c567893115f627f467b879b18ed33de0318acf128632164fc8a9d13e1018e03189f097a727d439f892b16f23642159c3e307d20acc176482988921192031c06313f21b0c5cd8bd30f4207ec661882897a72f4c4fa80631bb227e25e9c06313f21b0c5e9406395f627f431a87cb00c627d43cd87710d622f4e66189d515870d4c5e942df8f360cec5614063869a1cfc49a87bf0c6a1f2c6428063039e3eb2031cc8500c61cfc4948c1112622b6431a87cb0c2e18f416f866f1a6e3ed44f042df882618d43e586671f722f7416f89e0990b018c292873f12622b646e38617232219a47c38c85198618f439291bb07da0ac4643c41d104b22044128226990b1cfc4988dc71f0e2b6430b8669232224d43df893311b62ed44958bbb0c6a1f2c4cc809112c21ac43638777070e428c8aa81cf0336454c74584cf034e316c3ed90dd19421fcc07d406393ba018c3778c850d62321a642c73f12622b648c88dc70e461c9427882b11909321e39f892b17762d5431a87cb19ee03740e4863b0641018e39f892b177627740318933176a2d546438cc31a31321e4ee873f12662ed44958bbb16aa1cf431a81190142026c35886b313da1a9c1d584670cfa08c468c406393ba1cfc4948c1112622b6457d89fd0c6a1f2c30b81190102018c21a866f0cd20afc37d86f113da321c2218c850d621aa435384930be614648ca4c858e7e24ac5dd80dd005e24cc5da8b55133202444b08cc3161a082c7e48e170f8a07146424c8793c213f421a807f00fa02044f084490aa210242038c86913b147428d889c9cd339a42944fb98a223ee44f05195a32a16b28ddc61d03ae18fa64ecc9d044d46e61d783c5207a27628dbc6190d6633ba8dac5dd17cd46ce3868781057a464237fc4f10dfe43128d8c1fb0f9b1cfc3e6892a9ce739cc39f51af90aa0c628d6c01b01d146ae6a48784a353360c3c051a7877201528cec07f00fa02042e685d31dc246742d64afb9a3e2bea8d2c28d05260fa28d1c4a30c25468608580caa33f177c8c1c3b90f0535ce55d8d638f8a011a6afcd7300be0c0c18389d901d20ed45c98df113b9349e07881051ac6274257dcafb076a276469389f50e7e24a45a48d5f2305467624891949abf01fc03e80811c96467a693cafb076a276418183af0232357c4ee873b2342253c4a98c1311b646742ec836b01e2349c19951a18606046439d807f00fa0204660919f93c214648cf519d93c23b4c0e7919ca30f0cfc80a4d5fa30e357a8cfcee122c7174c3bf4d5f8606046439d8d29860601f428985170a2a345c44e838503de0cc419c8355021d2bee30b8bcd13ea467c4f085d90f0a253c5d28de31826351c334843513c2185c050809b1a5227742bd8d5f08ca19ec2098afb13a934a62ec85251a52458a8cfcbcd13ea152c76981cf0f02254c4aa88db0f7e46748c1903f13b1467603f807d0102146477085d30c19466e28c8daaa3331b1c64151978a42147c44e421b84a609440f3821aa32b01f402f9195003209dc0b2519580fe018444e816304f1461e2889183823236aa8adc2790c9944be3c191118346154a844c09d0136017c09d8139017203b26dac2e31b693bc636582e90e49370e1998ef1066d370627e8c2c9b6307bc1c24d658a3e1cea15ac2b507c5134e07a85ed0aa5134626984d0972b30445a48b9495a314845684d31876e1c343c04d2b982e3496403914a898b13142698722999b1bcc6db4c95892216aa642c04902412fe617588579aca0f823d4c2eb07d1193e36b8c948c9b1c6435445ef8c3e1a22119c6f91799066e39086108233193c4fa819b023208cc2bb8d2483930d1c84480dd17f1066e32789f50392193439f89350f7e24cc46d893115b224ac5dd8b55033604641198063202234ac4fc87cb0e6e1854050809b08ca10d42b1866f043e17bc3bb87a9066a27441c387370676073c64f83e28f530e1c0e489dd0c9a27a44cc809d0136024402f8961027204cc19d80cd199a03b47ae831b01461cc44ba852c8bdf1854326864f13ea072439f893115b2018c80880a10136119421a866f0cd2102c236864d00c2018c2f786310dd117be32689e90c9e27d40e489dd0e7e24ac5db86b1161a075c30a863d08320afc4cc8961113a028c33e87a70462456a0cdc19b04661cd44f2419b93a204643278d3913e9046632689e90c9e27d40e489dd0e7e24c456c892b176e173411987350c2a04640fd85ef0c7a106442b8c850f52066c318862f03ae227433784351b61321637781c90c9a1734119864f00c6404469589f90f961cd4050809f013611b4698856713fa32143cc867d0652092a0cdc93115b2215c26989350f7e1734119854b0c9a27a469589f90f961cd430a8999012201fc03e8961010215dc3d489d10c6218bc44e80a30f4e1eac445843f0cde0afc3ed85d50336) (ReplayFast.packedGroup 6 0x27e048876513f2027404d809f0abe0bdc39882f905fa1d0c4ec892b126224a4499893517522d545dd883518222ed43df89f105c20c8406680dd13a225844f088ad13da04c41a889d505d608f411b83e907c2011c8a981c70f8614a4434864f077d27b608c807f00fa0204078812b06d646144fe8ee119961cec0f39196915b028404e809b115a11aa4b0c09d0136349c61d455f93e202445b682e1813e1cf403189e90232017c1c3838913b20c0c39d855f05c2006410881e903ce044468a83591c6e407a170c38913b20c0c1c3809f0232017c2af81e905c2345471b89e08abf01fc1c489d9060604643b289f90e760e1c03189e900c2017c8cb8acb1a2a409413d42e1987e24c46e3838913b20c0c3b289f9072e0e641c3809f0122018c4f4821103d2275485a8b130d6239a204fc07f0e7a02443b289f900c627a408c809f0136018432d865d12c21d0c3588be3084a322c498855f13e22cec4ec8dc705c23ccc18c8d4b070e0e5c3ba879f216a255c39d827b03de345c1268e3713aa2c4c4f042e18e8624ac5aa806313d2046432e84130e6214a2048c06313d204640fd865d082610bc4f889dd12c2024418a831105c22fec64789d113aa0bac5f8899990e624924b0c06313d2046432e842f13ba109459d841310ba2eec5b0892b0e8627d45fd89d101ba365c296409180c627a408c81fb0cba10bc4ee865b17c627b44f884130d620244170d01513e9024679981fb133202444b08bfb191e27444ea81cf01ba3d2c1758bf10ff621cc487811b1f9e068c170501580c627a408c81fb0cba10bc4ee84251676104c3a1892b16aa365c2944d19900622d23b2c7650d6242244ee811900c627a432d81fb202a27445fd8d18a02b0e6c19f80dd06422d6480a508980c627a408c835e9c2f1d1c1c3892b17762aca2afcba90abe0d7244ec1190eca385c66086b113da27841ae877f0d521a9c8ce8277113920a603189e90142026c040842f1fb615f4414505f92522d246634fdb8a960d740318cdd13d13ed6085802a977b1ac45f18bbd0e493eb66d589d89da70c2439d4e698eee1dcc3de879e9933071c64c4e178d6a1d926f0c5110e7535ce5aa8d069a37033c18e4d0fa2ae1c8a67ec40d09252f8e03189e90d621b5c5f14ccb86060f141984c5f803203a25f1c76513f12bee2bb846c8c9f104c4a788d700c627a408c899900c2258484985d91a023df44f6841f0dae220432f8afb156e075410b455f8eca27e44958b5513e2341c209891100c627a45f18afb0c9e157a5f1c76513f2018c4f489d505d61c945f186d717792f8e377806313d2046432f89230d522ef2589c931106a24ac5aa809112c20bac6fd823d226235ca2afc92b16aa341c209806313d22bec36b89ed0abe27c257dc06313d2046433c86588abf2bec4958b551a0e104c4988ad90142026c672855e95f7018c33c89e88ecb2bec3b2833b16260cfc4e8858121112c4e1a089f48ecb1d946f18c088ecb30243b289d9152227d45f18afb13ba04646098b1313c231cc67c8d0713a203342098c5f0e7627844ee875d013a026c030805f232e0d5409880f106d627f41e283ad1ca60cc262fc9e100c627a408c809d013601fc03e80811dc24614078813102660d5c3a78f550a461cea589cbe315f6277408c8b131b2e31c2589c54b15223b4c4fa4765952227d45f18afb13ba04641c887651282378c42c8d97162607ec03189e9023214a42098fda97c72f8c62f4c85872226825f1c30717c627545fd89d115f6277417b834322392fee03189e917f30d541fc4be395f6017c076806313d219dc17b8afb13ba0e6c54d894110b22f8c19d8357223a27425f1c2f7013e027404d825304a207ec18f80dd13a20cb40984afb80c627a462a8ded13e91e961ab87568a6b0c0c5df406395f627f429a8bfb17c61e6c4fc87a51282321429a8bf900c62744653c3571c551e9629a8afb13fa1e945f14c85a18227525f1c53500c6274478b8be313f214d45fc8bfb00c62744844833b06ae27541cd8a9b041242ec4a04bf98a6a018c6654be393e214d457d89fd0f7a1dd41c38bfb190a27541048be3067642ec43a891117f12f8e29a806317c62742642c53500c61d6c4e84bfb8a6a1ef43588bfb20be329a5fdc53515f627f43cd905f13f12f4e4588acf22a11e963cd8c848a6b2f4c4fa873f125230444958bb713e2018c4e88119013a026c03f807d010214d409880f1020a2fec4f091851dc233f439d8b3b1bc212443d24cfd80fa01fc040806313a22f4c04e809b0a6a27d439f8929182204c4078810513c24614770892b16aa27c44cc809112c213ec289919713ba075467e80df01ae343c36286c7229a1f3a687c06313a22f4c04e809b026204144f089f50e7e24ac5aa8bb7133202444b087cb0c2e14f431f4cfd80c6274404e8bd3013614d4098810513c227d439f8929182203c403e807f01024614770851319fa277229ac9f5010201fc03e834117a61cfc4948c1112562eec03189d10232027404d80cd1a361cec68785350a26144409c8ee113c2364607891849a370bdc68d45358a6a343a5e9c9f50e7e24ac5dd8bd313b2018c4e88351127e27525e9c33b13ea2bec4fe8bd30e7e24a4608893115b220d44958bbb16aa2edc4f8806313a22664048807f00fa2584040835106060f144ea820905d6)) (q (ReplayFast.packedGroup 6 0x1c9417482e3089e10ac0e687d5019a03642a4857d140947268e38c3f12562de42888a510d861d841c38118a38f144428b8515122a09dc5278255187e24ac47d8a5115fe144428b8515122a09dc52791c58de229428e1c61919561aec3dc4db9852636e28a2c28f228947060b38071036a0e8c8dfc26b06f946f63c9879505a2139c00950e381c634a202fc05f21c543de02f90f6801b017c0064f9180be3e427bfc05f1efd2dfe02f8b7e9dcf017c7734e7b80be39ea615c05f1855385602f8e149daf017c76b4ed180be3b4275cc05f1d713ab602f8eac802b017c00a401380be004a00bc05f002d30d602f8c349c1f017c7074e1380be384a70ec05f1c392b1e02f8ac6809b017c0264af980be2be2038c05f00e12b0602f8ac09543017c5504ac580be2b124c6c1b5131946e61058b0d05260c62566c351159946ae02f85b90b6a01c28cec2f91e09465e3e7813f0fb545ee30c917aa32b0e148b3c18102cd45861a88f4ea2af0cfc851514d8c5618b4468481b80be005c40d4d9f80be17dc2fc8d9e9d83017c76085fd0bf6004a896c7a715760bec44e4ec180be17f42fd80151d822342892c79313f20ce288ec05f15421aa2884c05f0a3e01c456384850b553ffe02f80171ffd440627090dd8a3216cc59f85ab21ab060c69f50b5878e0df416887989cfb06f473e4d498f0a35248c850b38df246ac4af50a78d5a1a9c16882789bfb0ba46fe508980be00540098017114d405635386ab0c623f6e16782789fab017c2178fe70cb219744d684bb054e01c27e2c4dd080e124a246c01d091a09ea7dcc10b067136fe00d810e913f36fc27f86f9113d34fe0d98d3e9f5706f47d54fad888a15927d5c1b50b593d8627887229e97098476e4f2d85d20f820d0c5930b1e06848804f2384aa0aaa77dc21f2321042608480829deb06e40654d8b8bb213f44a7894d12a6378c6098b7911b6341c67c85510ebe1d8c4bc841b02f210f43678d8a9a07185c6814edf8d4616ca761c1c7089d3af612a8688872b36dc60f912081ab319c4a188ff15fe2bf449d887b1b8e25045d289450d76186484886bd0c7e1c8c392841903b20a1c27882af089e2a5441d88931f8e1e9c58384790292035481983950c121f72757c2a506f939a625684949cbb43ac3af4e31945e082450a4df38b6616ac0c181649bdb01ac2e54d5f94661b0c5174d3f81820592589c05f0f2a2c4c3c84d2780be004c7bf4d1f9486345e30b909099ff09c41be44d5895216cc2d581830966172a254c4d5095213e2673c3ab0b6616ac0c184b70b95333e7ea8d6e9873073c61c8c70996f08ac1984c8f81ba0cfc65b4c6d83a2074c0c2804b026d313e727804b03a2061409b4c3b83160eb25fdc353070a07bc1174bf184aa1aba5f1c93f178240b25dec3cb17792f1e2fd870f0f212ef6388879296e70b5c38b4b6d80be005400b801311b92cee234846b096210ca589c1b915f12b2e10482dc93fb29345288a1907361b0c6f949f985aa01824fac10d0acd27c64568a0480c3017c03049ed80be17f47608015002627a6020803f0671277683489dc93c31cb477a49a98462015a213c62f084d1afe35f8ce68e2b0c1c4d4471380be05fc03845c78e26023438a45c38b8601b42e349dd9fc63bea4ecc5051dbd275619e8c4e840f009c1034975804e25d24e8c03b21b9015e3bd805688ff00e47b0442788fe109a1e9c2f907a526d61a2910893331cdc4da49958a2a3b0a4c4c6192259258619e8faa915b0cfc88e489d867a3d2a434c51116e520a62738eae8f7b187c66747b78e6a39723b2c0991311193e01d90a68abf18c4892435d87de42ca08cc303216902860ce8fc4813f18ac791409d859a3cb204dc1f51c6102460f4899480ff11a426b846c80fb0cf44d2401181820042031c05f178d018600a8ebc80bf01fc4fe806313d201f433a89f513e219e44ea82eb06821d044988dc7177a24d43df805f13a224948dc838707360e244fc89d90f6e1dda02fc06313d201f433a89f513e219e44ea82eb06821d044988dc7177a0464030805f13ba10bc414865f003a085a02fc06313d201f433a89f500be278403f89fd13e219e44ea82eb06821d044988dc7177a24a4608892b17760464030809108b2197c0fd8d3f042e322c0f389d9078a27b419c409180be278427e806313d201f433a89f506821d044948c1112562d5404e809b0122033409980f122c21552048c9e100c627a433a8cff13e9017e03189e900fa19d44fa89f10cf2275417583410e8224c46e38bbd1256046404e809b00c2017c7ed81050aee277409980cd01da2fc400c84130103085c32f407f80c627a403e867513ea27c433c89d505d6020403f83410e8224c46e38bbd12522d243bd80030df21e7c38c89d9113a27e43b8916706b901f603e8341067e27d45fd89d080fb020403f807d00c627a408c80a10136027c4fa87bd1bda2fec4ee89d101ba02444fe855f13c215d46af8e3708da3b842098d1f0ba62fc478e4091813e27d43b289f90f3602422afc06313d21d944fc809f13ea37b44ee8bfb13a202443cd89fd05c31764691409180c627a43b289f9013e27d44f88ded13ba2fec4e880dd0f7a02443a9877506a60e1c4ea832102630bac5dd8998813f024403189e90232027c4ee8c6d086a30fc4958929177630446458fb91f59) (ReplayFast.packedGroup 6 0x48f492f90b324c33554532525f94de299c3818d48a47b29ec5138a6d247a2752790ca79150229545398a6b0d6618f45f48cc69b1717346c54f018c2e3c82634c5f10abe16c41b785cd1da618543bb8f011b1629e452a8a7314d6291c50886b318d13c063ce8f009b170ebc9298d8b129a497c5cb8f8da4d2295a6c5cd8b14850f461e8842f07a218b41e28309075e104c7c685f109be157c9338d9724a1495e9308a769f1b0f4431683c5075e104c92b8f8d089a115c927848f1da613ec928d25114f22a0453e8a5514e6417e82f873ea4a3496492892610e7e24ac4948b5516920154934cd07149149865388cf5148949465218c2d14ed493e2af85c709d13e36316919a87a30f141e8851321b60de41b7926909ba169c240815b00e211642b2848f0eee0ebc209867d041e0aac16d924f1f1a26f4928873f125649845db8e9f0bb24972928ca7b14a21764928526b8bb2294a934c3d121b60dbc3bb815b06f2144c1e284130abe16ac2e6842b00e2498c1d785cd137a494433e820f05560b6c927873f24c324ac4948bb716922e5c74f525194f629bc53386190f062fa431e43d1878a00742098433075601b4037855f08ba0f4428c92510b9a169493092678f3e1dc2930d26324c20c2404683af137a19f46c5822905e20eb41c181e9049649a41a8872f0c2e22b45045251878a0eac00e855f0b8e49421e8c55f0b5616c42f8837906de1ddc2e692630cfa173493083af1b1649ac0fd83d10c2e31fc933526b875e17349308d8b011a08a44de830903f21854934c2f104960cec93483d194d229b41e88a4ca4d318f456789310e8e499e4768a7e9b1729ec4f78a67130e29446c58782a4cb186463f526394f22a04539907314d5498651f8a49148241cc521525f915622c45a48acf0f063a7a92eca4d14a23294527525b9db61efc47552599476294467a8a4ea4af495424091d2a4ab16bc1b78776a4a726f485752518b56144c21984b1089a13a27c6ca7914e63e34535524f94e229a453b8a7d07361bc46c2524d874a01c2925cbb11fcd492619d8334a48f242c899909ca48b2db4921d0f1117d49060dc81b3070908e6104833d04712cd659a9190a47f0c2c1c24c958a3e3252383c2230e0e19aa8ffc01523fd333e30f8ccea47b1ac453683ab0d4e29d43598a7aa477144c86d8c750b6148e68458546a46f16dc2898ed70ee21b5c5bf81810316436c2d88c750a8d48d6683852909fe292a919c08901161c5a3fcc8f90ff148c643683be9d873b0c1f34f0b82863c2a917c34b1ea148b61d58466a45717f42fd8060a45303f41ac522782020d62912cdb30d6642fa911c1b706060e1473e829b04f548860208338a0ff0e44890907f06cd487e1828082a43b0e641f4521b900a052a407c859101d48661c29217859a0ce290ac3911cc93eb62b78faca42708ac19c521184062ada907c3cb079a005a906c545135a03a2905c22b066d049e2a381270a8148168fd85fd240948261e681070671481e1e68101066d48168fd85fb0025309e1e68c26a4073574495520188de163a8ffc013002e232a8fec4e7037a0b5c00a51fb821614742b651f990421f3a8fbc491214d3af675e837ca3eb0bac71151f3802e004c00a8914a3e31f5c5d1c7c300910a7e3d0879484a32e8c76d424f84a2093c14f82f09b4b1c3c3cc4d1d878a1e620f8c1f103d609321eec6ab0d4e07dc13c43d589fa347439f43d18bb236943b183d10e8624a44998b4911b60f5402a43d18bb20f441ee8da300a936962ec8941127625145d48b4911b636928f7c4ff18c547ae8f585aca3db144c62591eb8b56056c2448070813b1cd4357892701392f061f08bc1063147a61aa83530099479e2b88dba9cf30e8c73c51e58cf615ec1a98756a3c70d3450551e1a03e08a402051df853609f28eec101037d3f3e108865c9aab1c0c6aa8cbe9db70bac7e74e17809a11925d8c5110682385c52a8bb118f228aa139c2730029385e2888e17149a2ec476d8a2a96330d0458c8c8a9db70d0427d8edaa3af21941b24e178a222ec451585170a2a24548eb821114320d140fd82131c1e13ec8ee8e170eed477617c821114320d1436b8b65149d475e2888bb1145613ec8eb86d723b7293c8ecc61f2339475e39a8f2aa39f3d4c1b24eb587820052759c7170f312ec62888c3f12562de45d88c1714a92ec62888a511d6a293461f89350f7e24c46e383410a2e145448a85130e723acc5d881e70422084c50c8e0f05d6473c3bb8387074a0f8449283af140a0e1419c810102cd473e35886d7239e1c925d8cbb123ab1cd432f84310a6e474e3bb91d1874a0e8c0384bb18a221ac436b8bb1239f1bc452751cd8eea1dc41d28b7e8dcf1cd43734eb38a22145c28a891504ee07a41358a4f1c1e3acc1d287770d621bc45d8c5110e6a1c941758a190cf22ec28e4c47315793ace39a807116fe3aca8e3c08b1d293ad675a8c3f12522d242888a570a26292c28b8515122a1ce439a8ec716de1dfc1d786ef1d5a3c9a75ac511239229548e38c3f12622b6428b8515122a144c39c873514a23ad435886b3149e1aa42af86ef0e221c3c623801523221e2c10f91cb870a06cc19c4eb58a2229448e387392392295461f89311b8e2ea428989af12ee145c1e2837d070a0e1c1d283a3027a01c475a81671c1e1e640c986ef0e46))) (q (q (ReplayFast.packedGroup 6 0x2abc3c1530d95a249bc2d5530b8026137c68652f98c920c0c20992f90e754c261818d649a1b148468653078be6367c00b8013260b47cc6e0890aa42b28d45388a7d242a29da981ca3514fe26a64d48a22a60328d45388a7705f21ad483f52f38df228ca822ca351ddf0be41b34c51a5e631441e782d325820ddc3248eef085241140424eef86ee19d477752e380ae28aa777d3010b9a31441d792e325e23ef477752e398a20b4c97983cf25820ddc22c844d084a4b8c2b45301a5e631441e7808d18ea0b4c96085aaa5ff3fc44b352fd94621ad451952fb94ea1ad453d4c5186ee19543248fef18a14be627d851f0a422374462890b19ea007a628cc5125e617dc3c68771079642245b690071b3d4bde48592f5985a2342979c08b18ea4a9a6a0c2f91a813bbe5228a3514e2294c17c84fd0c3e3bbc7a452f1949228e453a8a5714fe4bbe17c834125db187c67552a5800628e293cc2f920412cce599896e98a30ddc32a864905a60f3462887390a3e1484020803d007e49bc19a85af253605940be8fef08b219e4099835898a31cec2d685ab018e49ba1bbcc510a264a94169923b02c649bc2d5836f0eee0ddc1e2851324f21cec2028e030ae23aaa939c3af082649ca937cc750802021a5f4d26f17d14bae2ec9072a5d317c400b80131d554b9e1a98754a5cb11342118b1b25c7042c04252e18182043a965ca31145e28d486f8a32a54b314491d81b52536144c93f525587520aaa628cc5107564b2c92a87710f1a0b4c970851f25494b861d5845925be14642908e02a5bf16c40b192dd9d56380a965cc5105a64b2a96cc013003d4b2e1e2830325b2147c96552db929a1e0a96cc6331b561484967c8dd2486232a966c3770e752b7646288bf0e7e2b7474e4c5187564a9c16992cd18a20f3c1d592a725ae266c96785ae98a30eac95383cf07564b5c209899b18a14b5e2fb85ab25ab147c290808698a349ec2d8801700262db427d890b118a22fc6288e9c9337005c009899b08653c865358a730c323c8293cc3af082649e2969cbed0eed4b465368a75194a29ea967c78d0ee14b3616992cca53702ec94d52cda5820f2c044808d075616ac3038459075616c4226856901820cac01f92cb880a1cea964c63d20de2b3c941894322414b1e78092c3258b1cfc49592bf976e4afa961ca4514fa294c27e9256a583147c2908084a57f2de465192bd937a1d7a651ca6b14e6328c53c52bb937a1d822aed2a90aba181a95cca8f22414ade4768a76a4df49bc75dcaa5255d0f4674f8a8085a73aec1e882d3256a3ad275dc3d105a64ad475d8014a56b06f40da8c4aa5530ca46bc5295937a4aa453550578ec20e445174ebb9d7618c49554ebb81120b4c2898019252a48ea169c3d11d76415c316865525620b4c00a8161037a16bc63a82770c990b4e18482d3256709c40fc52b1878e0f2400a50579d760f441d59057037a3ad2954ca730d6629e2952c77706de16c282bc5af02c23ad275dc01d00323aec39a864908660eac03690570b553aee1e8844d08b2104c95486550cf219d49528c75255600540de92ab002a06d40dc856b0b5a13ec39c92a30e321aa40f781b9075e0cd43cf833b0ee23414957894f12aa2ea43df874714ee288c51a8a7d05d63aea957c7830f021be492f52ad946a28a48998a00a5570b5c16786a8a54b4a9495581bd002a018c167830503f14aae2d78155002a018c16781f90e7216aa954c3d1003a10cc1d592a700da00640b285af254616c428c860697d32fa453f52a5a54a4a9e0de81b50b5d4a9600c801500c6059416785b10e7207e2951c3cd07960052950d299253f000c94eca39145e23b4519529b82fe059294cc003146d477e5a48f4887a3477c28983d10116006486d929582ca05fc93fc4590a8549f6535927d14f12f2617c8bc8a4fb329453951df87a20234045927d0c5a195493f848f09c2137c7f7845908ba19e48ef83cea51f288c5388a7d05d61bc435a8e22a3bf00641d788af0eee0c148ef81f9043e0cbc1939297252a290c522928f187d4a5e09b8139030a03b294ad28b251e30fc949ca3525232e4c507528f926224d456c87bf1572287c79a8a30a51b187c33551db94a6476c515528b94662e4c5065289948613f4528528794862e1450652858a32159293fc3d1011a022c93f83cea50728ac27e8a28a50311642268564a4ff49f432a862d07a202340458019075e104c2fb927b0b5604f40b284fb0e7201ac0c0817d0eee3fbc22c845d089a115c33c84e90dde1c3c13e81f9043e0cbc193813924fe29f453c8a25142209461a08250a4ff495c61f892b10c624c456c866b0e5e187c7048367146149f61e8808d0116007400c8433075601b40b283cf24f717dc2d752798b9a49ca93bcf0124eb190474e8209143d49ce9378fbd17d149c661f892917522d2488a8f4914e52fa65388a6914fa3d245f48e9ca4df29fc540873f15ba3a7a91ecf1f0f01341653f8c2d149131a653f8c7f14d90f4618483d118d2144c86d836f02b60de433d842b00e2341491e526d9502176452a52698bb2293292fca7b0bb2294291ec08d21670bcc1554c6987a219d46344d8b94f635545374c6987a20f14184801d075e104c21983ab00de12c42af8459089a19ec2e3924f0b9a17c463487351e02362c7908777043a0e1c1b681f9043e) (ReplayFast.packedGroup 6 0x4aac1d783cd03a22c8c39d9331060e0c8c40d9089007a04ec1c4918b21394c7e28f931ea64b157412883770c924aac04984130cf24c9439c85210b3a1a9c38783cd254627e469391f3103649245b4890aa64b4aac20983cd0e764cc4182830723e63ffc40d890b06962da298fc01b09224caa128c377084a094297eca491872284a128c377085e0942872cb8325fa1d7a128c2510126165c1bb86550c92104c22c8fef08ba113433c90e5263e49ca990ca4709fa2952872c1bd0b2e104c3c685f70e760bdc99085bd1dae43941c3830701da0f2c9518d11248e206a990c5f325864bc6878873f12562d545bc8b832553291c6838a54a527021498342518126094400d851f264d48f66f18ba92479431e5228a3514e2294c27e8d070c3e0be483c4c69948a28d45118a0f01ba0d0c17c90c684a30944217837684a30ddc32a864901260ebc22c8fef08ba113433c8251250a31a2939d303000643c65149283185931a697892af129e25545d487bf187e28d45118f3514ed31460fc808497d328a402b8a4884a33fbc5f485bd08260f341e581d118a2148407683af1a2209425b4cb691a0d094627d825125262912128cc2d1486285c1288a0297d33fbc9428be898a34ca4998873a97d312dc20985cb031a062496183af079622bc688871726621cec27d8c2d265a28a41c58a4686ef024c1bb8be9037a16646288c691516139c00b4c6986ee024c5f4859918a206f463491ab1646104c1e785b7037a1e3c2fb894b00262db430a933498d312dc6229011003a20a400b4be997d20ddc049844d0826116422e845721e2144c29f85b72356108c939933d18d24c947bd83cf2556314404292a926414cf60458089267e1c647bd4c6998d24c9616b83ce964709b400a8631164531a61d78e811ef64cf403182c92556314404286150e6e168433e80cb0652092c0fd8c691d764c9299fc1b9036a020c18380caa4e7024c1bb90f10846115c226841324e54cf67408f7b16da004c46888bf2677376400f5273a35616dc93953218e6e16840655273879a0f2c990870f254649ca990ce811ef649ce5b68013003e345c45f5255970628ba5f4c377012612dc226855d037a16642f88c51002e349c58d84328abb113422c928486ef49545f481bd264249cc5f481bd012649541bb85b70a76144c22685f10aba15a2939cbe90b9a495404983770b6e49ca5f4d25501260ddc2db83af08262fa433d8003146228bc51b86bb07a12fa6049844d06ee14ec92a92850b6e0ebc2098be8a67315ac99bcd3f0b65495604983770b6e104c92a81bd0bee3c041e5801700262db400a9335917e424400f4add96da367c00b801500262b7292ac3770a26024c92a801b264f1004995525586ee144c04991ab0b6e14ec29f85b908ba0f2c99493270cf64952999cd5b02c9495617993310e7618cc0fb81ed24a94cc61828307010d4cbe78092c526494c9e99388af09c234f4995532d8e7e24ac5bc876323162842994d32918ea004c995c2d30b654ca604581b518ea16ca993c3af079a074439d8d11060a0c1c46188a711ba23441c5918aa64b29a453e909114ed0dde04984b70756113462290110036147c22c82d306ee16ca990c607011a0f3a1bbc377037a147c1e781bd011a181c98fce37065615a298aca3f259b370453452b591d22b3c5b08931247b1cfc5228d0714a543c61d58c4500360b4c28f85b287a33c041e84aaf948e29546e08a7c87a31d7c4a0893b174a2d241e8863d24790dde2fb920e85a7060c0da8164846740941d183a506da01c425586ac81270ddc049864925564b3416983af263e08cc0de930b0cea10945574233a63e0ddc04986492556195496682d3075e32545689319010e232c7f7881b0466007a049d2cd262a144c878877707460e941b7809300e143c698f9315256a4b34878932126160b4c21192cea6430f0496650f1a62a4ad4966837705a632545688c4b010a22fc043836f0eee2db498f90f111954c7e1e292cca62b4b341bb82d307564a9c6869315263e4c843c784e7002e4c8e0438718a6431a9c355873506f216c298fc2d71516021298ac5ab0b5e1cd41bc86aca59b4b342179314a63b004c557531586ee4b3432492ab05a6104c98a88290cea06f400980170b9a0ebc9838fbca6371464974531586ee4b3432492ab05a6104c64a8459089a19d498c8e85007e15ac98a4ba7987e2e9c9174e858a423a140095319836a020c29085aca62b242c46893139b82245297acc951216021c8f984fd0caa19242098fef25e94b361bb82d3259a4ad498993150ee249fc3c683cea62b4c4c1698377259a4ad41e7931305a60ddc96692b50a262a7c5b682d306ee4b3495a93130a262a7c00b8013117e185c844841324fe1e3422c931511a219ec3aa801f262f22a419d89a4a62b005c009873f12562edc87c863ca4ff144c2d6929b24fd4c4e1698377259a4ad4289808d05ae2a2c0428459089a150c94d80b918962c6c1e5860695b728e43a082f915b54c465348a7f256f4adc53e52cd87564a9c628899b25aa16ac41484e7202201bc80a499b8756266c00b85b108661cd403790a698a30b5c762901486ef0ddc62892cd261f1ddc97cc3a3074a10b403852cd86ee314432492f90a264b3491d4aaf9196173455752f985a60ddc97c8c509f7b23447de88ca955f)) (q (ReplayFast.packedGroup 6 0x4a1e61f89350f7e24ac5aa9287185a4b929c9c729051a1c8a972ca031e8e285a95cc09325724b92132c36906ce0ae4132539194321ea4528538f8d4609b42d7815500e14e365c18a2aa717487c39d53878bf24e0e044808b1d654e06009815926fa01c2972c20f085e083c04992e50a421ce432a864908260a7c2fb9293002a3ac49bcc7a10f254d6639c822d06714c1e9468a72a5eb1ce475892c0a5cb083c9ac87a1153e024c209879325ca1c4400a9306a5cb2a7c97280930f2e1c44009801525e94a4e2fb9292a6b3024c10787a126b216ac2d885f726e2031c3c98717060a02129b8c6490e754d6663a936d0bee1e5a972c5f32501456e392899b85d62872107c20f1336144c92293570865266e10792450ee21e7c1079245133640bc1d58459173e11742fc85ad0cfa06ac0d98a892055266e8ad820f248a024c33e8459089a266c3bb8b9f0ee249fc94d818b0f3e0e9c86d878905364d9c88e87371ad646f605c803e9337491421983ab00da16ac2d88dd302ca46f400c85f713361c449ac515b841e49149a2845926a210cc1d5806d266616c2107c09326de083c39a85130a42311421983ab00da01bc35386ad16ce429c8ad808b0e324ae62fc829ea2b7059413984e70b5d392e51f9371148d2d9e35382d10d59083e209937916ce083c2fa93111c96173439f892b12522edc5bc8b490f763a946af8a9a841f2d9c9c1936f0cfa4de45b385f12486116422691bd085611741078543235616649b292e4841f17c492192b922b601ac17782690d520b549b080bd0ad24da40748125041e092a921c01324851eee53686170f75490e5b68015248647fa8add2b900e203948ad52b98c624da28add15b010a0c149b0515b802a456a8decc4508660eac036806f0b6240bc69f8ea1003215a474686070d56023413c4b6788262d9c8de4c3d987a37da8deca3514d229f453b86170d864ae431e4b67a6de024c9bc844d08ae3a048de85f916ce46ac2cc8ec527022db2762c7111d892d9e9b7867d08b2113422b8e8126f217e404991bd0856104c2a1938700e22d9c0498413176e37dc388938985de09a411582d89bef004c6fb538781ca1cfc4958bb71bee1c449b380849bef2db400a88bf1bee007a8dec5f9188a10cc1d5806d0b623a8468887110d561e848de538594aa291c5c28a10a6f34de42268459250a4e0e98893811c9729e452a8a810df2392a9aec20f03f13a562d5848f0a8649fc74a935ca7031cfc4958b7926fe2e0c6ec8a2ea6ff2e0c519537d8e2209a4354537b82be020a90fc307243d4de6049829ea6ef144c28c92c69eff4dd47bf5057a52a1cfc4958bb716f249f431e9056a6eb08ac198833906a24b829b9c79926da16aa9b8c8ed14854dbe209932e9803300491d934f0a854db62708c74a6d70e441b453698ad202e475553678c6209cc35453658c6209b4356535b82aa057c9ad8070a6c706cc0af833903de020a914c339066248a401f53618ad21cec0858631007d4d7e2d5934f0b614d762d6927f0e2602ec9adcf7b01054d661d5899b0d5616c41668d3f06714d5e7058776a6ab293c92d8054a6a70ccc198803f045a349a9a8d23b173e4d3e0db929aa69b10ec2a8534b8efe0cc44a7833b17413dfe0098f7f00c20ce29a4c5f10bea15a438a8d271fba3aaa9a3c7830efe1c0c92d53458b5630041d55329876a28ba98ac3b5146d4ba67d28330a4b70ed451852458b6e311256ec5f70bf22b72688c01302c930062d5927f011631d2591ce0916f90f4692a876318ce3822128c6f90e0629ba049c2511d76344497483d1012612dc68882510826113421985130b7214fc2db91ab08ba115c33d826f16464cfc3188c01091e0f0c1e091ff00264912600c6ab05ae1c642738c01010d2c8e1d783c707923a040e88b230026349c5b68fff003e22fc72686c30c2e18f492d909c87a334441e892e98c9219547f743d1812612dc22c82510826113421985130b6e0f147809295075e4afc4a683c125d24abc1e88a8085930b3c16482aaa6134a1c52852cd8f3e1dca95bd2b5256e28fc5218ca514814ade95a925d262a37045388ca514ed494651f92cd1499463613786ac9a2309446888ebb880a4c22688d251085e024c92893290a7e1164128844d08ba34423ddca6d14f61eec5404d118b6e16e428983af07860f0497481d11a22463475d92b714d1463653f8a81231a284a9a1c30904314ba61e192850be200549744e818bee1c3c74053418be64a12928c09304a23114324932924a14cfe955826f0d521ab42478718a6474c9453e5251988a104c6d584fb0a3214842ce92512556157c99186a6a4a30ebc9289335958e0e8c995c79f1dad4ca61e28250a64b29c45118a770abb1ad48b743778be61572128c09306ee192432a825125564ca47f79324a653007498f8829037a005a992d32506ee024c20984592656144c2cb9328a657024c22c932504a20ddc32492ab265646ac99a81bd12962c8c27392e90c0d4cae049932504a20ddc32492ab26564cf62cc86a709ce1c6299ad32504a20ddc3248093265614fc8d592ab267a0f3a996c003146e28d450a83451b254cae20984592653113433c928524e54c9612883770c92195404993291fde4c92994c5990f1e1a9a993cb8314694c960498251263e0ddc32493250a2616e429f853b2356) (ReplayFast.packedGroup 6 0x144c2198e8108ba116403683ab0a42146439c809319521dc43a592f701da074409d92b29953144c7408ca9276a10cc037867b043a01b422683ab08ae148439c809b01264b3c1d6837f02c2493a654ce810a264ed433d845d08b210cc037806d0136024c2098e9d19523c0410e85130a4203b428c87390e6a4a5465692c30e960eb41bb81d106fa0dfc31e813b04aa169447088e90f3223e45b086ef27662bfc98453b58cea3a024f4c55f13d14bde9cf8332a567043c199524f8e721cd41bf8e530b4a493c95947b98d6a1ee473252c38f2a1e4c2fb8eb10e2d492621d8ab09d03026c74087770ee2144c96183ab0a421cd492486a70d5a3a543c492f6a4933a049249266a72f090416c524988261ce429092c301363a04924867d0eee144c1d5873501264f0c9cb81f92763091c6655397845219f2924c8d1008200fc45f801f118a492486f537784122892740c513258611341d584570a42146439a809b08263a0474a92c69d03144c1d585210e6a104c9bb855f16ce3a049e488d0a6ef104c9bb4cc594fa29a46628a70a62f0d441254e6d9cda1f6a617cc2f12e5496692c8a54a5ef0dd42d752c38a26026c21691d30caa192404d8093089a115c33c852109f6104c97b85190e72104c9e78d05272e157c96193170e7e17349da53178b5e493c0b09316a72f104c28c8d050e7211bc2d4939706fe0e14756838704aa4b0c128873f12564ec447d861f0d214f3e39c829f0b4616942af837f27860e129e6ca6f0f52287a9cbc73926da16a495fc277070933a667488ca86ef3c0494a8a67143a299437882eb257e0dda74ec1610bf24e5a656c90b117e007c46e89150c2e1b0c6568d069993332474e53b194e2287c1a593b0a797234404280872793020c61e53c7a3662af29e1c37504e24e5c93d93c2a78b1bc48fa52b3a56600529e1c5f900294c5e00a8271045a07e274ac55f010e30063538b670e31026e049809b16a6083c98b92450ee21ddc3a4874b1c1611342198513173e300433d935f03163a5426f807126923a343038f7b243e06ec01553c180064e949d38a2f142a4efe37992248c07023430153bd8a264d7c2a153bba37a00aa98bc20f16a6026c93bc67b254149ce37c8670a037144c9af923b18ea3546045929a9a3f2d9c8b88d5096a72d4c04d879b1da21dc43b98c45158e0a943248fee98371a7c39d4b53841e026c209867b18362d4c51b4c1b813619ec0498d1f041e0ea42898413183646ac80d9273145e38c45198d5f18b22e6a939c3a9182e25045d2885924e6299c49f8a20a4e749cc94a927714ca45bc50e52739d8a4d94179822f04320aac9398307117e24fc45452738e760cc4350874b0f25406e2cc86a30f3208649b6869f2035306e33d84590a26104c6008543019a4d7c9398a2f142a38c45198b9b07360cf460d5273a4e64ae65338949144149ce93980bd060a22fc98b899ca4e71cec34f86310f2646f43a5802a8d4716643cc936d0e221a8c8594d1f8136104c107844d08b219ec9a08c6998d228fc68f8a4698d331a45358a2514aa185c8edc2091a2f13f44734c69982e25046f18d07149a345c528407d80fa285a5a9ca6b144a252630b820916a624fa1bbc90f0e49083e33a809b841e192404d845923b619e41bb85b7082649cc28c92b886ef083c04d91db0b6e19e422e84590c92104c1bb93bb131627cc51a8a771446291452982eb09fa0be419e838918d2341c45588b51822217c3df8ab306360fa479a8ee503fa033406b81c1076227444a48132a7772b1c2db90f10e7e24ac5aa93bb0e760c14183890b1a0e24529ddc4fb0a421674616890b26ca47645204ec99d922e0a95cc73b060a0c1c75551dba572476a978ca351706307c6db52b9841e10bc209837725e229f45228a531a0e378c4a093268137026c93392b8a773023411753b78662049419c53af8b5e4ebc0b253b5925624a45aa8b490efe1c0c9d9ca4f1a0e29029d8cb7d14e54ebe29085aaa75b01846938336a75734fc2d6528fa51e29da9d4c33b066d4e662909398a74f015c51953a580ae28c29d1c0c1007d4a3e9478a35071629f2682c7f51a094e7e0dd939ea74349ac53f539f836616ba3fac7f5149145c62479170a73b09cc6285169891e45a29c3c5d914554cb68448ea523fd4ae604d91db841e19e49964dc38302374a628c6a913f2314438c409b841e192404992b90eee370c04d938723b54e6e2d685b10bee31d28edc73b060a0c1c9378bed0b61026e6e1820f25721ddc3b88649153e476c2fc87890e764d9c354809b060e0212943c36906ca067c0a651db9b862a7c10792b90eee19242d685ab030212ac038937d271634426e1d2b90eee024c28c85211b864a1c5f693970b9a17dc27d939b146a29c430f82f910fe22e48ed539b987e24a460891db89f64e64078855323b54e6639c833900c24d6402053978f324db42d75287841e1954324809321de19e494386a70b461e62943c73925ea27e400a92289b87083c95c8521012617e49c380830f32146428984fb0eee0e1c3248093082619e4216938f0d5a16a46e18a351446294c5228a7705d60cf417c90d3141e04040df81c107d221d46f18d069b8702246e18101037e07049438c2d14854a1e61f89350f7e0d0461687a9142d370e61f8933176a0d646e180f1250e28ec9cacc8f1409)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1d1829b0dde2d4c55a84050e760bdc33a84590cf61d5419d91bf149e29445268a190d66375a8dfcf011b9245c468384fd20f145c650b8a41244a28fa6e4ca211486476c5334c699b9223621bbcc590bf217dc0498b990ef2166c2cc84b7082645c42e5818f18d24044219867b002e2d9c1bb8f01252a18f44748acf16c2250c5ed90e5255145c662c87792356024c2cd8d051c07108c5a94b4388522d0c04d4c5997321de42cd80931c062b1c62c8603080a31a433d933d1a0a3c869e092a49c072e643bc84b7012631a43018e03086640442e5801d0cf601ac99e827b12e23c82701c7792356108c62cc7790b36024c62c4c698cea2e6262cc09b1d3a432c1858e02973331a462c85f31732104c21285cd22e21cfc61e8a7ea2e324ac4948bb716924dcc9684c5998b231a42099171256d0b1e16682c6a2e310945cc516f838e2a52572c3a315c9425669c8a10a0e3166c8d58d058606432a634cb99080a1de42cc8413151645a45b386ef1f16005c62c85f90b9a34143bf923d129d31662118b998ef2166c2cb80930826026c22c8c591732491456385b726e23a74185890b11a23aac9894b99896e165c2e6841318d210cc9b8830b06122e64041929298d3166c22c859723563a74865830b08262d0c6344e9d861209ac1c24c69810a2b7496e4c598ef2024c04d83030b36165c1c2937104de46ac62247798ef2006c28f8401080a31a462c85aa98d31ddc2d8902f0e760dcc5f64c598ef231642098e9d0be61094211867b18d13ff66858a249d3b3a743bc8c59084a49da790c413084a4a7c7904f8b8be217d400b4ebb8c3e43aa74fce991f16287a74ecebb0ef133fe2028daa98b31de4200851f003633fc62c85b1205e4b4a67fc779084233fa74dc209142d30f65388a6914ee1acc61e4e819672089a6fbca41191e282a67fc7790802147c2d8815b1d3a31663bc8401080a22a4212936e858f0b1c1554c3d94e229a453b90711d312a3e5218dc114a127a61339397055522a628f902f22e22d9c00b477993d2026c0498c3d18b21de456885ab261a2ba45a183ab08b2150c6d58e9f1f991de662c8c3d0ef227a404d80931e2634342d8837311521dc43cd87490e961cec96e81f3066122a604d8c5913d230f478985b106e6056c68683870ef2024c45493710e7607cc5478e8708652a3e22c8543276e3f32454cf131a1a104c46288dd003e22a495d86b5151e3a6a62ccc3d0ef227a404d80930eee31649869095061246fa62cc4131e2634348178df70bee31641848cff0029316646288dd003e1ad44548c591d3522a6462801f0d6a19dc8b788a89bef37dc7898d0d16864b3a6fbc30906fa07dc6d54ce98c6636aa61ec9e90136024c6748c3d15a216ac2d691eb1d022ba40b08375054a37dc60d87989bef123c6fb8631273937de24780850e321aa432492ce987b33a43bc89e90136024c9d48c3d074a0e8c3b880710f361d2425592de987b024c04d93a919d20e1c4f484131bee30f400f88dd168622fc30b86c31ffa18f26fbc09301364ea46fb92bf0126026c9d489e909be2b8c326873a9bef024c04d93a913d219248b8864d177d33a64f4809b01261ddc67491eb04de359a674c093013639144f48ce9187a010401f92f70b624e6c9274ce98126026c7228ce91bee4afe68692cea49f1ab41bd873a9bef169c1bf830b259d33a604d89e9168719246d5477999d227a404d809308262d0c96393a90ef24afc5718d0d0b6240bc4688085010e0dd492787410d5624ac38c8bb70f121dc46fb52bf88264afc25591d12752314461e93ca8ef34b1c049809b19d22d0c9d484130ef22b8c3bb8d0d27951de69638093013633a45a193a913d2104c8b893b31a1a300435387890ef24f2a9d9cce9258e024c04d8b432752104c2d3877706fe0c2c9e553a98abe169c8854ae38e6e169c571539b8e6e0ce2722c3091c89314695f85a7221645c42e6864d070a09bc13a807103162e64628930a8c9b0c2c1b880850c994c262e68c010b4e0dfc1858b9991a2007c465924f17314bde2d38956a58f33a44f4853501354afe2d892b386ea1ab2885c309257d31460dd80ca987b17e41858163226e4c2a5a1cce913d2026c049841315a216ac2d691eb1d02123c0b0826f256630f41be830911a202149278b42987b09bc0b08ad115d20a9461e8c510c624b3a61ec161221630f440d4b43968637da959cce9013627a48f5826f0126359c5748bbea4c7332453e4e9f83e64eda674c09b13d2024c67492b325ee4c2478985b102b640bc9338e9e848f08a4198824703f13a7e2e683090826498c74f92bb070e0df4135827100e2005421585f1258d3a7e4a0893b174a2d2474f937384a21dfa984c3090b5616b41d5815b08b2006439d854303e64edc07452f7813627a49cd816125660c2467480930cfa1164226934126e617dc7bf52c394e229f46648a68a567026c4f48ce901264c347898d0d249e4c347898d0d11a2231445f841321be007a674c9e9013619247698ce8a12b16ac2d684ab02b601c2674c09b13d24c347898d0d11a2024c92788c50b9a4254674524f807e01049d4509593d2026c9868413273617e40b1842f25253a7665680709d0327a404d91eb195b0e8c3bb4ca9952a142484a4b8d9a021bcc5c649e98136024c39c85130a424ed41d589e9276a) (ReplayFast.packedGroup 6 0x2d244958b7913ae269c4b786291dbe4b8c2f587c116f23f64314865f124637ac35486ad091e1c641568a9520122aea76fc5190e760c1418388a70f82361a75ac81b0cf24a6400193a5274e28541a28d059a0a1d02628c1590b5907ae28c86290cbe1cec49181eb060e2ad44684b118ca2024a1a1cb11063504761a1811c9037168c358864710363b9c36d815b0606466c33c8eb518a20e1c76f8a7714fe29f48828a229dbf30fc4958b791dbe1d845404edf9262371c4958b790ec2289453c82eb0df21c9275ac15b031e0dfc1d78eb5187e29dc53f8a7d220e288a75ac92b16f23ad44948b4912562de43af8a7924da449a628c3831dbe1a742e68d0d0b621ce428f838306fe09dc6284edfa3d616bc39c869d07053ad654d8a809d5f49b49b94c5784a21e0240dc5a30cf2315c128881b0dd612bc25d932306822ee42e685ab0a320d043a08bb912562de460b926c9037315c40d829d0552359a728d1ab1895380e9858ad08c9b18a4152933f0c9a40922d1c5a3266a499a547d267151e2b1a6f6c3c31d69363e9178a1e951f0a9499546a386120e1416c81610029169e185917c8b47024c54786291bda363c2d38e031196148435191690b464aac0de91fe9c07147c6c34d8f9b1e45a42d192ab037a1de26f6c6290612157c13b8d2d0912123c354821300e21c640ad92ab2215363e6c7851f0a4223426c7cd870d462342628c3af1f79169e54786291b1e45a460084910b460ebc95581bd002a4c722d1d169180212442d385a30b3212248858c512611363e39f8a8f0c52024c4948b491ff237b46c386a31b1e237474a8a7904ee084c24486f923d601c43c083af12e137b628f85211d2a123c2d48ded04ee442c35492ab0e3137b628f85211d2a123c39c8085007e007c38c86f90d521e0449183af1ad51a8e185816317322b442d9933f2556122424780710d46004a6c3c49108221a9c2728c009a5b157c13b81f9091e1aa416a8718951f2a3c62bca8118ae29fa682cd051255315e53a8c5714f534165bc8d9c98b3110c2084a8f8cf22a3a242c51f0b5a16ac0ad848500e12afe5398d6f14f12a3e128881b151e185439a87370c5a2afc0b18b99070a432c1bf85cd04aa09ec1c382cd269629dc53e87b914e12e660b18ad121960dfc2d991ab031e12b42e54abf8c5a18ac39b820f24412a3e547881b90364c8a547c965151e085c184892321992a6628991ab1b0d2a3e49182a52646206c6b349e99532021a4b2c0930cbd206e1d792708d4706e435147798026206a351c18d01951956757821686ef47ec1bb4457a19646aa226c48b002d10ce0378dec86f718ac31680851ca10dde107856c852f394c163420f8c5618b401f409b8a3e005c0b085b281270ddc049837b052e2afc1bd829706ee026c3bc84b7041e10cc28f867b075616cc2de801b202211340b2808b18023c82226c09b0ef212dc10784330a3e40446d542978136083c1d58779096e10cc28f837706f616cc56382830b7a006c22e84592022113420984572682195469f8165035619f495b8a8b156a0a5c14c873b05ee1bbc5479251256a03b409986a3148a294c507896514691a8e878873f125624c449a8bbb1b8e2b643df8dcd1f0e185c5ef86692322087c125833b0d46370450183891a723a2c648915318b51a8e51d9021140919568c692b688af026c10783ab0ef212dc219851f06ee0dec2d985bd00361164808844d0826115c99c81650116300495b44578136083c1d58779096e10cc28f837706f616cc56384572022113404983a3231a058433e85c709d2005c17789e88c93288c6968a6886f7026c1078779096e10cc28f837719cd0b1e163822e841f0dec212820e8a774bc453f437b8cea0dec32a86490ef2024c29d8ac7074619e45cc86a323192e6604987790a762b1c68283771732168462c4d058e72167c8654c5986f610941bb80930b66058c9b883090f32021c557c0850e2d2a3e5478a768a770dec04d83770ef212dc049841308b2113433c93410a76172c0ad818f12e20dfc3cc87391dbd0dce1b98a4e86f719543248fef0ef24cd404d83770ef212dc049841306f601c40ad818f12e20dfc39c8309061616cc9378491091e09d422c8eab01062d0a1bdc0930ef21924212864d0cf2026c209837b0a7714ec5574b4390360054982453b98fa4c921bdc64923350dce5388dc11481026e04d8e03237e0ddc3bc8b43089a479c04d80930f2a1d2c8d5853f0b7214ec22e84230cf634140b1816103a204ec970833326860c241b9837b010a42ca04dcc590846026a62cc3770ef22d0c22685b72356144c0498c590b8e2e6422b842302c616840b092cf09d20c24135924306fa08b415082d898b346ac62c826f156946fe8df877906ee024c2db829ea37f1de42db8093082610bc211809b265e31662db91ab0c9a1cdc31890cb02c64b3a326d18d04de16842478e9d219619341c04bdb808600fc2b54b998b663a74865830b24dd2d0e2898b428b2f0a6c356437797321de42cd85990b2e12dc04983770be617c42fa8c5908b2113433a867b0ad240446938c011e422f6c5728ac697b7172c0c78bda98b30ddc2f987790b36165c049853b2356108c04d90cb1d3a0c2c96e4b53944229e45338a33141a08241a1802086ef2e643bc85970126104c62c8377158e16dc3cd87730f26)) (q (ReplayFast.packedGroup 6 0x316414785b70f3e4ce415a93cf276e16f456385bb27820a6c150824b06761d0469b8631060a4d729e7c519250a08a43e0810b00854ce62dd91d10ee53c7677e8f1c997324ac49488fb16922624680846f19713f2e6608a3a9a6f14644958931176e2b645ec8d37086a12a427c84d90b664ce4479c163010d130e2d188f30986270c4f98a7714e21acc7e5857d0aee29149358a53187a4dcc27e894f12a62c945d288db05fa2c349e4cf5d12e93f2e2618a7711e629c435982510b4619f40258e391f96336428c93a09f97130c53b88f314e21acc12885a30cfa012c71c8cd90b9a27949d044c38f3e4f6c1c385a30cfa08c44798f01099e0944025828f27921ac43b782a91c320e9c0388aeb097234343e68a99004e080c1058c3f068224ac4988929126a4f3c59a90c516aa2b645a487bf0aee00e48a9809917b24e9452784c3148226047e553c98f3e4f6c2d1867d11e63c041478231009609442678c3f12522d246db87710b764f248e886b314614f7e28993dd8afa15029edc5a30cfa0a3c4798f010f3e1dcc3588231099e0944025877527932b1c1418c3f068224a449993cf166a43146768b4911b615dc01c8099004e4f229ecc7310a554f269d28a4f0bb225e44c08f5d0f0a0edc22744cf84a227bc4df8a6f0682133a479c28f0b4619f411888f307ef29dc9e483870f3e02d456293d6816b1be430b89c3131628d41da82f91b6e253c4a68d47108e218c4af8bd907ee41141b280b503ba0adc64e53d7a3a24f462dd8770a7930a3c3cf91b1154216f43ba51b18ee60a3a71cc94f12a22e946a38dc7279123ce9e888f30d6238e2694c5131a5138e62d1867d23621cfc37c804b1262371c56c872512be0d4471c48f38f3e23cc3b8828ea7ab0a94150824aa7a34f44479828f0c2e0d043a0892b176e353c3cf877115422b140c58fe105694f4e24491d0a7a323cc9d9828e856b0ad41c48a32a79f1be44958931176e371c56c93c98e4613ac69bc6170df2353c69b53c395421dda479c28f0b4619f42db8ac7276e4f0c1c383a305420d4402588f304953fae7f5894e91e723cc15ac9ef130e26fc5218a330c2e0d0439f83b505f224ac49489351d9621fc5a487bf04063f1c15a931ca7870a3c3cf93c18b7a39ea9dbc28f0f3e2b1c2de82a51cf54ed628c9292a7671e7c3ba434d84a227bc4df8a0d14de0d34267c4cf17714ea627c8464a74b133c66c51ed924e47b2147c28f14f6168c5368a810d863154988539d862a1902949c51f0a4247823d6c78110fe0af40ef87aca31309dc0fc428f8b464c448ed85a30cfa4c441188617051e29e439f86f9125624a41a08bb71692353c76f877f0b9a29e437c8b3513ee271c30b877f169a44a42ef926d099e0ebc1db807b0a3229cc97b882b18b24b3c0ea8226851f23b44f78987137e1cfc495892925262d245f38bb717be2de430b877f0f061be438689ef14f20a3c8c44f4594023d14506539b94a223b452a539781560382943c00505fe0764943537186120e0a9b7c2cf06fd4d2e17c891aa68711bc2d7533584ce0df2765cbb717763b2c43f532f9a7a4cae185873aa64b0e8c137918d0e6e0e0a991c31518654c761c4834107c14c563da888f22d11b3e09e8d40851f1b3c677828f0ec10b7e18282de996314c429480df19614c4e2898540a61b021c24a51f7803a18bc8fb530b9706229a77ac4890abd2e661858b991dea004a970c60b1576130c45092e0a61314640b1830b17322e041c293058bea09d40094ead8c620c2475652f786162e62978c70b087a19a2971c3c307821de2970ca9509ea4b7e0e3860ea3db46ac8f64c598c5e124462c52d386022742968c095012e0f9a7ffc0131ffd4b1e2618668a57f0c0c926d2bf1cf2493295fc37f06fa056c928518996f22e1c8c452bb9266236c4958bb7039e468c30984a122a14a4e495893112522de45c38ad916921d7c8d986cf252524e63178938a553026404a8612a52717742ef8a951cde2aea938c2230e1a4642928c26f00e12e1e5bc8b86a49f00ec01c866ea47b000c51751eb958e47aa910c3b70f0147d624484bca3b731f45354d4f8826353c04951899cde46228dfc41b0d9a18f28bec1cd0c25132e2658912899f1c0c3a08b35125624c44948ad916921ef47a484cf076e069c03d87db10562234113916903be21fa8b4c4cf0a9a0fdc21f512781be0e6419051059fc215f481550cd910e10727fcc88308393dd63858f749aaf03c408f4a8f8216110c02145eb997e29ba2d1ca8f14fe17ac5888d570c521b5c2d1865f147207ec58c4d578cf22a3c53d8a2705d629fc53a86f1187e24c46e387250d62168c9524a8f962217ac6ab86d70c52197c36b8a8e9aaf355c7fc8a3514ee09441da8db712aa1efc79a8679144542ce5638776a04336dc5144d578cf23fe42f5825106824cac61f93a71aae0e1c4988929126a371c5a487bf1b6e28541758dcb201318241f44ff98bd6168c5bf83a52655206e47f89508bd719e42f5881b25492cde59b88fc8bd719e42f549a98b66060c77345eb8bd6206c4d48a349fb30e2c8fa4fbd81fa00fa76fca790df24c543c04eb58c4219a26f5c4c5099e24446a387bc8bd7206c75a86792532000c33c93a71622285437c834517721d044948b490f02069c2f547c18ada11442b345eba74e28541a287411252) (ReplayFast.packedGroup 6 0xa041554de78f4219f411880b51bce29e4535873f125624c45db88fb1b8e22bc3778f8725ee386a9aed35d0f294bde535861715b21bbc8c88a790b0a12fc387929514e649f415891bb0d0e089c97b89129c371e5416b8e1aa74b22bc05a53158e4611bc21a84eb09d1379e3d080b50f2a1e4416b873f12562de46f3870f241e0f3498a535d85ae14646be87c115f2440469341af835e06e409c53178d86448298aca9b21f3004c00a90f9117d338e3e093411a7e110c67152f7905a226296ec92b1c132de447d87611c121a1c378912114654b3653c8a6b236e29ca93fc06d09764eba935ca4718e62952688c3c9010606ae29092f682fb06ac0be8d10a3f712b42d951ed872242227c0c34b19163e047728f9303fa3eba140c62d050146c631492ab0d52024432f51238616115a828c48f23d92f161c58b7910c644841b286b117893fe600a8017117d3f2618191249f0b1bbc68e44578b36115a753c4fd2695390e29e8c8a9c73344400b8ce29c370f345b64ca997760be41a083891dca21fc8aa8ca89bcf2de41e84d7d8be606e43e04d29946e33be1c4834105f248e265cc3c71d5a0212658d27f190f144c2d6929b0a8d22a631784911151169e39a81631bce169a61ec6a90e6e0e1249cc51f12712b6e9c68a5492b7237480388a68f5b0f2495880170026242a3b2cd39213903fe07f803e8b47039c69442b195b2371c37e919105621c92261c95b156d118637e871b1f0a2a52147c26f08c22ad446540b5816a168c536861714f629fc147867d04621e7c2618a750d661bc41a08c3f21be33b459a90c5125624c449981fb0406087c2798b551776371c56c8bb50e4a35bc16d82e307da321c4e58993046232cc509804b262d130e5368617139627ec1a08c3f12562edc6a784c30d622a842678ced22a205b42de8a3907122b6c06685311fc22922298c0d712e9130e61f8933176a24ac5dd8b5514da272c4c982310986284c6598a490b6e1dc2261c4c3149216dc9ef44c394da1dc453d8c3f12562eec5aa8bb71396264c4fd8ac726723e741418a391f26322c4ba834d04060fde3628cb083934d7c7f040b58b4619f411880b513ce26dc5338a690df207247808a650e7e24ac498892915b22d243de8ab919b23d2489485df057a1eb20e4c0b50b460a3c53386f914d21e7c61f8929169236dc51784cf2672499a05ac5a30cfa0a3c0e48a770986283c1fb80b51972386453886b30f3e1d9452285310eea49ac1548c3d00e20e9c20984af1a1a2a623b2c6b313e6270c3b28cd918ae253265cca710d6608c465c47658d661be44e1898b0b9a4e8428c85ab08de262447e88ff11f62e946f18d4712a2243c586895f0f021c8c10182bd1f921d9265cc1cf067e1be44f989c30b6e291406e8c570ff62354477890f129a323c090860d12be1c9426381a500920ac470d4c57867e2edc5aa8bbb0f962c346388fd712ea2a363988f3287ef072414785a30cfa08c41fb45318a261be42b78bdd0a8611748158e391c86312a1a6c6170699133e55085bd07772b143ba434d961a25d431e40b5839229dc14785a30cfa08c43cf91b1070e4f5c05a42b58a320c1c08587c10b36032a0e4c5a30cfa0a3c26181c907761ac411884cf04a20d3415a85250a2614c439f46ff8a861bfc9894531925624c4499853119722edc56c8bb500b2282c8a88bd9068e072c06c83ed0242107402487c9110d0ad630b82b492c740ac2a1434d8c2e0d3237fd02b2475133e2d1867d051e07243588231154205b4267873f0a631be44958931176e371c56c8bdf161a45446e687251e5e257c101820b05622ab2267c5a30cfa0a3c26181c90d622a8430b83bb13de261c4df8a0d18de24ac498892919de2edc56c8b491822080c6a79151099e144c7f08bdd2056062c92f8a511896436c2d88f7d25e2181c34e910314663bf4957850920a1133e2988ac527650eee2db8ac70dbe3c0415ac231099d0726261828f0b4619f41188093056a3c041dd834d03923f848158d7d189507263cf8ea7187e0d34128892b126224a45db8b551776371c56c8b4917be37349278bd912be2a341a3915521464b740e48419172e258c62b43bb856a168c78084c3051e16dc2dd825123f614c48918a031356276c5208a29068e1acc17c90df16ca2d3486286ff07e20eec2508ff8a3f7474496651238e7e24ac4988929176e2d545dd88fb1b8e2b645a48bdf1b9a493c5ec895f23f6282c3598ca515fe33647a48fd72376106415b9122899f0944267873f12562edc5ef8bbb126224a46e38ad9169237349278bd9151a0d1c8fd92dda74a29028fdc34701ba31940178fc7172e222c8b44a8d94160d049d2453193de26fc5068a43146631bc1a380dd05f224ac5468ecb107e2d54281838f12ea14c215ac28f056a499a7a2c5190b5a1f040608bec856b130c14782b50e7e24d43df8929169224ac2db879f26723d148fd903f145147ee5aa8c73207e28aa8d0c4a909f2136c35347ada62a1eb269bc3471401118613785a6856b0a3c2db879f26720ad437c8d3708c2114439f893112522b645a4895f043e390c147879f0b46024c28c8c59158e19f43b993d523f61f041929037007d34de14785b70126146462c84c30b7a03bc5638d370be2166c2cc936518021cdc8d092dc9a6f34dc22a92849a6f168c33e80930a32))) (q (q (ReplayFast.packedGroup 6 0x371c4958b5512521bbc315864b280216cc0b280a321e20a0416b82d527c50a0630a92490c5a0bcc117828127c60e1c1d7922f2805492650b8ea7143143c64b789a71466275c50a8a29146228ac87893fb1ade310479780df2491338e5888de70f82338c078810508a20ddc32f8c3f03f624ac4998bbb176a322ca03540985d64c72a03ca29191e2802a00c4e109294fde5bf87770cbe3bbe15283a69c8747743ef8e430b5a04f405a8187059616ac9f693f30f3211341d7933115c21cec323877717da0304015833b0e8e24ac49a88630f7e3bba998cdd326624fc603684949ddf191c3bb83871dde4d16519922f1429477633c82ca9e1f073c5054e438fbe061c05a82cb162219e46e2cac70dc616f42dd93ed27e61e4471c82f30eda4fac14093311b89370e05a93f11c8616ac6e187c09c8702d49f885bd0f8234fc2d98dc39c764fcc085832b089a2b8401f4b438b6e321a165c67d030e2d0c1654aaf8a42147c96a8aae968713ec289823116861cfc4948f0126950b2e0c391dd24661bbc33e87df059616b42d584e116e61c5c72193751b864fdc6e94e438b5611bc9a28bdd0f820414078873f125624cc47d8bb51bee4ff44c4940085974774377867d0462061c3ef80b50b6e0b2c95b873f12562eec5aa89291e022d0c72194030e7e24c46e38dcd126a1efc56c892b11f600a44948f0105f24d2c1a08389107e149c51f89ab14763c3c8c88d6f099250168a98ca8a8074a249a54e43805229944f589bb1482390c52742cb8b7a2b1c2db935d0f82379c08287690eda03c469f87170b660b44165846f05561cfc0fd892b126623ec5da8df727fa46dca00cf0f27ff323c50453fd9486323c5064f0f9e1e28fa9fdca29250614aa8eec1870fbe02d48ee93f98b5a4fb46ad8bed02ca4fde70c8776a3bb1f7c05a91dd0ed21e428eec0b527e647729fac9d11add4fce1e58798a3bb1f7c2de85bb030e02d48ee93ed1c714fc66be8e3aa7db0f343cc51dd8fbe16f48ee93eb8116006c24581650b6547760c3867d04621f7c2db8b43016a1e641d787910eda2b1c998873b0c6607dc0f682ab05b61cfc49a87bf26393c3e3788988968728bc4b789a7146628a451886f1187e1acc8db8341125624c415887cb04062cd47ce84191939061e3ef8b430cfa1b5c31480b51622197c49186ad09121aa43888ab51d0612a478785130a3216a42ce8449204a1dc49f082a50f16085c0388015030e47729c7d0250b5a0a9499bc18100e13c3e3ef8b430cfa02d431486d71d062c4432f81fb12461aa43888c3f12562eec5f88ab527152fc6645908896871f7c5a18b110dae18a49e7865f158e47dc0fd8211204a1cfc1d3892b03022eec2d685211916229a5a1c0b50fbe2fc438787111e1e14645a185210a3e1ce439a92818e1e4a0455086950b5e05540c08f7f0f161dd2940c7110e1e1dc43bb878b1c1635ac693803f271e091a5a1c5130e7e24ac5dd85210a32147c563859d0dbe4d94453808310de2d0c6454f0f97e21f7c78785ad192a16ac34f86950e761ddc063921f17d9441688293129e1f1f7c56386df0b7a16dc05a8bf10e221c3c787935d1cf60a6c55a9280962b0f841f182af032a2c52940c73f12562eec5aa8795079a4a8c00993ed21113c3e5f887df016a1e2c56386df012616f42db87110e1e3c8c39d82f7060a0c1c94093370e7e24ac4318bbb060e0c1417b83891916009c5a1921f09222ad478785b2a66f316401f87c0a503229c1a08c5921e52d0e39f892b16aa005c5a191f3117e226c01993eaa28310d449c4f238e6e1a7c99b8d6a97e302d43ef935b1e461e443cc91410e7e24ac5db83af0a321cd41e583cd25021ac4550876b02da4fc41a0873f126a1efc49582f910c62fc29f8ca2f134e275c5148a2b0c2e0d341a093ef85fa33aa5f8c73507120f8c41f81c1019a064409e85a917e20d8a940c7770d523a0c139829b04f1450639a8ac70b3a249a879ca2f145228ac30b8cea9e4702d43ef873f126a1efc495886326b61e443cc83af07960f349408f230b5a2a7c09e8d4121113c8e1d7886317762b1c3b4876d050643cc17c8c8b07124c740fd836505b63c8a879cb55145e25bc4d389d7145243c49418ee31fae308c1a0914121e54fb68f98c8b168622fc44d803310de4fae29e890aa5034a0462c87c10216349c19580870c6238da9adc5130b6e16b46588c950b5605542448aa126b54fa69f1873b0cbe0c146e9806b042d4f8e39b862b0c5a48a29ebc4e509c2104404351018b664d949bd4e838e1e3a0a6f3c4e522011f7e9eb93a5016a1f7c9f24ae781822b9c2d984ad0b591f7e9f193d7274a1bbc6f380b50116139427090dd0fbe1cfc495892927ce28dc5238a7314aa187c75353e796f243923efcb110a26321c2d985b9027a4a6c0b28545014615f439f892b126224cc5d48b7915b2236c8728a79131e27dc5128a7314aa28446b7861f0e0e31044e885db11c603d40e287dea7cb2dcc14f53e38cf2379a9f0c5831c2d4f5e9d280b50e221c3c9eb93df879a0a7a9edcc95086626a29ebc017002a256e009895aa7ab144c4d486db1eee0a6455a49a9892232544d491f6a79f08547bb53c188de3a8a9dbc6210c461e9c4e890170aa14e069b3938101093a8e30f8ea2a76716e48d58ee71eee0a6435452f7891e249a140cf770cbe) (ReplayFast.packedGroup 6 0x1b0c8368c77142941b6361867b2242250483689fd85f227f2836c61709fa0be4423502394662884805c209067a008203eca4300fa28a27fcd277027d3e669d38a7a9e9b29e437c8a809e4f299c37c8a6c9dbb49ac5084e3989761bb26e9ca5114862d5c5064dc58106021c0428e389b87010c04393a89afb09443788a74872b1be41ca4ccfa0da1d7a658cfd9142d321e0098ff896871c3c8444adf83ce0102433cf2714ad07b63c881ed0f29061e37093d0827f04fc33c818683db379c5b941eb8b5643542d94187830e07ac947813f0cf2061c09f80b503d62c4451a8a77144607b443392331686291456f8de70f822b9c8a6873b05ee0bac1c48105141e3e644924adfa4662d0c5228a23146a29c430f8a7715be1c5c1568a5309fa1bc430f89f31386262c17c833d0ca6333c140891b076610f448888550fae342c7c98f4d0d6e320a56fca4514a613f45118a35011a13842d585b30b7a34fc0b28dd3003208bc19c83af0ca5219e0c38a2303da04fc05a81eb146a29c430f8b1114ee34bc6e18a5327da37146438a4509fa194a0f6c18714ee02d417581eb146a29c430f84fb03da34bc329c2f91e6a11463df873283db04fc58887350a3e061c29088d11c862b1c2898a450a321ce453b81eb14e21bc451a861f246607b427085af17da0be43bb82810d622b7a0f6d2331622390c56387171d62194c3bb8e0b17da34ea0f5c13f1622061c05a862903da1b5c741865f08a2248c55a86a90d5a1c4424481eb0ef211241e6921f0e76144c29091a111a24f840f381010671114631486d70cbe4f3c1088ac723ee2344853852109124e3a0f6c13f0c522c440c380b514fa07b439c851f0a42234422893a50dde1c3c3888779144628d453b8fd9079a1ac432f81e70662489c19c44518cf204fa0f6c0b5030e04fc5888a7d274a1c3c388877903da29143778a35071629dc4f989c313161d8c4a08943127621646a38dc71de2114452984fd0cf2288c7ec8c410d920cf417c8f930636246c3e780d72045114605a8d7d053d07b631493d5271504fe0c38451027e146428984fb201628d209fc18708a229dc51a8a6914e21acc0f692330dde270c4c5813f0b5a16ac658813d08de13845228ea30e2e23f448188fb055a2e9442c8867121e2c343928723051635041d983d71f26113a09fc187146a11440f686ef05f2161453b813f0b6e29145348a710d66185c4e1898b20fe294c14092b709fa23f420c841b199e21247518aff087a2d8448982611fae3b7283fc9f313861f040788105141e315c3fd8c8e88a3061c0f6867d016a41fc22887350e72147c28c852111a24a04791cac70b3a1b7c9b24451a0fe061c0f680b50e221c3c3bc8a690c2e19f48ee8a531e462b1c36f809308a13c8e388870f1e461de2961cc9526f616b2791cc950b5a3eac0d98f22a56b2c3c4384f23a43e35aa228c5b7148a16f4388870f0ef21bbc1e68f230e760c1c90f80ed092224e42d9843508a2115469f817d0cd204cc4778cd1141d477608687c0a0ff061c0f680b50e221c3c325d3df0ef107b60c3864b146a07b427d85130a32402a816c2f90e66211443388ff1a823a8c09e9342a01729145348a7714e21acc30b89f313864adc9a588e111562c343efc52b04fb037c29841ed816a061c51a858514ee192c09f93f9030e02d43ef81870b0a29dc51a864b027e16dc52285bd05f229a453886b30de2185c05a93eb03da09f4529828109fa23f44888ccf262a3a8a0f6cac70de234f431987910f320b4c0fb81ed0ed21db42d982ab08de0b6c7bdcea30e4a361647c890c827f29a453886b30de2185c4f989c3131629f4890838b1b0a250c96187b9048e0ba46e388ff04c21c8c75184a107de1304489889900ba1ed400583b3027e0bf483f464b8cfa061c05a93a526b6192c3cc83af148a28d45c98a0f00961f7c39a808d091e4bdc17886af013a0d44048824a8c97061c05a864b153e1f7a6e7d2b506991f7e9f693f30ef1192e9d28ac70dbe061c05a864b25ee4df49f687788c974e9456386df1ef616f40c380b526b6291433e862f0f3223441d782cb946a4fb49f9877903a22e4c2478a0f0b660d4407e929b1ca90a067ca8a5284fb38ec6e787c0848f0b8c37e8d84830f1f7c05a818705962c4414087350c962abc7218ac70dde144c28c851f0e721cfc49889291b8e4fdc03694010b5e060476b87770f161ac432992f504fa091c8054e438dc6084c32f464b816a0a043cc83af0f22144c3ef81870a320b2c588873f125624c449489351776371c3df91dd0682192c72186b124923d148788f63205949265198a310de2338a721c777070e4d147a2922f21e1192e290851f0e6a2b1c3b4865f03f6084c96a92c101062fc2140c1871c8648cc05a82810b5613844fc87df059638543c585ad23ba2c445a186ef187e24ac4988929126623ec6e38bb50c964fa4358900b99c643c46858f45a512402c5374ce39466342c50a464b8b5611bc91987c11e8a03c408287770d6237dc75193fc850302d43ef818705962c447219233168647742dd85bd158e0a0c3718ce30dde30fc495893116aa2eec6e38ad90502197c0fd8c8b0c9540b68168a6ea1e3287c30f92488c9728a47eb90f08503477405a87df030e0b2c5888e4324662d0c2dd85bd158e0a0c3718ce3187e24d43df893115b2)) (q (ReplayFast.packedGroup 6 0x196265dc509197549ae50585d91649195e8a38e8e85c3195c51b8a4714aa04fc170875724b21604508525987120be406e833f10a547865b38dff81221ab232bc65703e204fc8a080030f3a37fa8a0ca29145628e42ec90039a462fe450047a58b021e926f4ca3b149224f650183b5207e3ce402a46578cae28a40f88bf92515195e0f8813f071624f45fc8de90e6a13ec290851f2006450456f901f23d22d0c3a6900d085a195c8d08e83089211aa8a0c65d202f104c4ce5003827e1d8c4a08de32006104c32e8659054e1bac25784bb24fe4a9c9c150039a0e49626f4cde90c524f6c39d82f7060a0c1c45688c29bd30e2c3b1894110b20e2c17c8c5d1416187c935493d8716290c4d589db12e607c417c893d125e0d541a98a0325ca37a443a887309f621644238b7922ae18843118ab7200524f61c58a4303e204fc2c08a031bd213ec290851f1f0624f43a68b4396861e4249ec90b0e6a478480f92e503ce21cc49e865a9f070e2c71387631c0f4d2c49d4de99bd218a49ed873b060a0c1c4854de9867e073c17c838b148626ac4b98a411c4e4f9c35a86f10f72097c12d887311aa321477280d9089e184a4cecde9182d25661ab83f88f5328fc52189a5142d07c64ac8a4703e20b8653c8a371f060e2417c833b039e037418d8bbb06a621cc3d48a2483e32564170813f0eae16045088a3707120be45358a790c2e291c09f8b9301ba073c19f83af06361e6442d885d17761bbc56c8bb510e6323c09083e901e2011416d82eb06660cdc51287370e7207c4183821f0456339c9eb899d0cda450438b49599c0e04fc4ac851919ce13544ac8b578aea47a42364959a02e0cec9478a2f149a0e2c17c8b5712b14a3e80b83550c2e0e6c3b189411bc6461c500910f85f249aa80bca3f06a601f2703ce07027e405c887872f0c2e22b46078a08a21f04fc80b8c171282378c5d2910f0e620be45198a2f173649ee18a852aa02f28a44b989db135628fc51d8a430716185c54e82f9048e25044a28947181e2e9442c884711b61efc5018b9b0a0e142419f8e8b1922073c10582030f4e3b9422790170c21443e607926a9f2b3e544a74e07827e3532293c2f9182e0e2c72e8941174a21643218527063d0b86170813f1c0e443c3ab4e078aea0b823e0c9d10aa10b8693d87c1027e381c3ab835300064a941708a2a9c0f49ec09f8e06a4f71f042c0927b14560b8451c527b8f82408c30b82f924f5443e887928f146e305c4a08de3230e3efc500528f86a6000a887ca2917d20d5c88747c18f8228a2945ca012503305c4039186a4f749ac52a926d24ef348c508526b982e250442384fd13e1443e5238a491406305c887903e9897000c952882b945628a4170c2e114011f065238a4914761764764413f827e20ac3e085131da216dc3a48543189615040bf80931542406a70ac79b030e3b5c3ca88011c2a1dc428f86d716fe50045b9818124f51f0609f86750f8149165158a3b172628123e0c7c10cf604fa8eec20917811f063e0882b027e20043cd8795079a303457c804d16862dcc27084db1c7a16ec90382d30b66147c92291dd0e9e11926e9ca2114660e2419e82f91ba547763e0882b027e1e6c3ca8801181a2d0c5b984e11c7a16ec9038f0126ba0ebc377918f23ba49565178a15244a28c2913ca4d1432489452752079ab642f28eec2d30b6613ec80f821f0cd63bf4477518fa516290a5a1c795079a0b5c1d78b430e1e483c9518013213a2e4c48550d5988a147c9f550bd80361484a0085b29c7b1e6c3ca87711c3238f23e0c13f0cea04fc33d87c0a04728bc5368a3f1412386e1da8b928f83408c09f882b20f214643e08575021607ac2b2840709ba010c1828e370c62386a83cd23d1baf185c5f48003254a25bc4eb8a2b2506269c50a8e310df217641758dad087610f483c8dd7070e1ddc3588ce3217a330a6ebc2eb067a176437c86171a2e436420d90d51bae2f04363918ea1ab0bf417d877f0f56253c3e786c7217541e619e85d9158e345c69190d90506106c3e787c70fe6011c11e8831105e2d545a48c111fae260407c836aa04704fc33d8f989ff341e42944e3da54e4eba70dc49500da16ec9d54cb19c7a32c2415c13f0cea20aa5edc7910e1e386a5a1c7950f222ef41e68b42905720ac5ed8ff8905704fc33d92a1105628dc5358a2526ee0be45358a79127e0cf44b082eb07122f0442d8bbb252a0ebc41a887321de1e543cc8237124a1d2c388821f1422481c5b6482b827e43544158a67145e0e4417c867b143a15ec28992551282251c19e82eb10b21efc18d83e9124a03340e08a0912b2151422e813a905704fc86a867b20461b0c4158a1521934304864482b827e1b0c30b867b0a4a44844fe894112862e946a382b118322e6c31e924f05f2330c10188470a0e14243d8800b1056221c113841d0cde12842a68a82a1ab3fe409f8bdb20c9429e00988be97b704fc28c87c10aea042c0868565088a110c5898d2717b61d2c1e58fdca0cb19ec8368a37138e27dc53c8a6b148e289452a93770c2e13f417c893f067a0bac1c4885b10aa2eec5e0883515b2304443983b3076208f4594892520c941b633d906d12fe26dc53389e7147e28bc50e8a4d24aa0e2c17c84fd067a25044a3884710a6304c3df80d71e6a3b9483fc3b1276d41b633d807d2046) (ReplayFast.packedGroup 6 0x214e04a809707d11136330865d16fe1cd4315862d0b7a314446243fd8dae3f0a165cc3f126a1efc4988ad912560d041c489ab13b625cc5208e271ade2ae421e940482fb11340f8813f0b0a262c4e189f3148a294c05684fd05f20e2492c8a0f15ea05f416583fd0c2a185c310862314d21b5c32d865903f6104c18c885510ba2eec4308c1116c221cc2968ee501ae1ebc405814d20fe4112165c0df10a505f6522833b067a288c0258b5702fa148418380fd06660cd41d783cd0796018c742870f0b7a0b2a0bec8d10c5e147c64a84910b7a2b1c2d981eb154203b49f5937d02fa39525abc2df04520f2c12747c1838e18243e0463b8bb614c60e3860c844b1bf4112866a87fb19fc1c482f9148a294c2c283fd0c521b5c32d865903f6104c18c885d16c2341a1feca7707120be45228a5309fa27cc4e1898b14d20ff406b831b10b6215442e8bbb159e2b646088b6110e62ca42968ee50a622c34363847d1f6114c6105863b05623ec21fec38909fa0ff442d885510ba2eec5678ad918222d84439834d16523b8c77286c719061f5c23ec6fd22a619aa1fec38905f213f418d8ab30416080c29883fd0d8a373a1fec38919062aec4488ab708760ff443a8ee508fa23d4337866922a6205e37d8a9488fb212c40b85510bae11f21fec43b1826351c1fe8b2908f92bd60f88a4514a613f4538861f269622ac57a904d1bad2bd62c281f1015a2bd419e8a2306760be45228a710c3e0a0447e8a5309fa29dc5ab86b116fe3a8c2de846f205a16ac1d78d2f05be2aba5abcb570422085456387771c160e9c0c08d3b25aa16b26ebc4fd0c3e4d2c45588e11fae2b7a57ac1f1148a294c27e82f914e2187c4228ad926962154470828111fa21d453b86f10712161405689f313163b9418d8f931566035c0fd8adf16ae1ac45bf8ea30d1216f4237825504be098481685ab13a234bc39a87390ce62bd45574b5783e204fc3308413218d2b7e53b89f3138629a4359834c889b07c456f81f10b0a113433f8dd703e22d5c2c282f907120d043a18c79125624a449a898f138e27dc52a8bbb10c630443df831b1f263b9406b8e148987035c27e8ee32372080c298805d190622642614e1589fa0d0417c8ceb0c42188c3d7880b029a41fc6a04dd79316270c5228a5314fa0e6c27e82f91706250449d8945133a378c140886111b60fcc7eb852b0c2e188c3d887af0016037c420880b110e107c02d84a104ca184c3b7c19502991136226876f170b401c523444d889a29123c3c3b70f0d02b64c589c3148a294c53f93a109fa0be41c483b51d4a253c4a689531826211c43188db06d6188431190451eba02b47f18ef896af291463e8a4695f3029c1324adf946a31f451b47f9a1d6305a3b7c2f9089a0d0463c8a5525da29ca226c2f914a629f453884fd1d762e0a109c2f9115a0e248998a7c83e304fc10981f10a3215d42b3875703d612a422683ab16ad113631483251c6d07c6226876f03e2084c09f87f917f220ae31486d70cb210b48d0882b0dae18a432c842d1856196c2128de9208e2b7c57c873b203e47a41a9874d124611ac37384e521a12be61828e1b11851fe63b781f1027e1fe43d2923d1bae3e623fcc44d0ede1c24811882b0df2185c71e8de88e13312c519444d8ede04fc95287a521a5084e109813f1e610cb61da8db70e123502109c21303e21dbc2e38af9170a14642d685ab08de38540788d3f018204340358181041e1ddc71b86b1060a0cac196933104fe113416c82db0ff209447bd8f1d14653dee62582511e3b3c743c0894f129a1ff447d8ea31bed3c767bd925a8ff329245098a7514f63a8c3fc8c8e970b04fc7ca8f1d145228ac9418a33140228c42ec8cc7039e037419f894f12a6378c3fe8c1311b62e1409085510c2243562098045086a464a78ecf951e3a0ed49224f1d83e23e543b78de904a22be4109813f1e3a435430a904700060d4c94985ad0b561cec182926f0cb24fdc4f486e102aa1254087844d04560cdc1d792af12aa1efc81e50d5876a4abc4a684fd1df93c7627e8a0b0bb2187c78e4f958ede434a70ac5750acd376e5a1877703020e9a5a1c4af0dd10b8651d8a03148217646ed8cc684273e545fc8f95168607c43b48ac70ede04fc70a851905c2084c547c5750ace2a3c2b24e15a1a6094441590d31bd20be400182150cb6185470a50d394922dcc51c4f95827e2be4798c355181d2be63b78f210ede04fc1a987570aea2be46f48b7304a23c0471ec2f91c2b0ed46db8f952489312e1da918e96e7295c92c8a1285c3146432d862b0aea159c2b2844505c12d0e3b7813f1dee1d4c3a883530aea312a57cca2914564a0c51c8a010bb230e23b7c1f10f3604fc77b8b4303e21e6c3ca8801079a2be409f875323d20d4c77b87510aea0ebc5b984db08ce104c71e8ed7030e38541c3876f1856374c30a92451e6228a49418a0118e245647454f318f361d4c19d8795075e3cc427e82f921a6194c4ff4e3d9002138471e85bd21a93cc6400879b0f2a2dcc27083af0dde45c4501903d1dae061c70a88730ede218c6158d410e6a3cc297ac31b256f4d2c42a52a7a696215462e42e1a56e07aa0f8d2a705c214640f8813f0aea159c2b28445088607ac95b8629064a1cea95bcae718ea1254107928aa54f0b8474981f0a51f22b4506528b895e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38f62ec84fd182e250449d89451bc6304c8588b4911b61f847eb87870c161f043064d658c5e3592699d39b14992dce7258a48933b2b1c2d6492d8b322b1c3b48ec49097253c609836a82fb1e6c56140ad8cf62b0c1a987570f1a4eb42c0822b066e0cc4183810e80fb01f4425861f14e2185c5348615146a2914529817d0b9a161405685f70bf2367c388892d0dae4d9c699492d946a267453e484b80fa291452984fd146a386c5b9863502fa16140568a7d14ee367c2fc85f705f21734424884b1f3603c44968a710c521b5c98f8d33a08e4df48fb88d0925b17345228a53146a13f417c892d087a0a0446b92f7055a19fc6994de986a2482a699c9c313e6294c863860b0c7613cc7ad4b7380fa291451a817d0b0a02b453b85cd1b3e0ab45348a3507120be452984fd138627cc4c582811092246c496886516c2212c470843d1f3649bc54a83b3033a41121c9cc5d141101f60be839300f91d6e37c8a0c87270e4c30b875b228228ba3adc3930c06187c30b86150b9a3a34001875b263229345278a550cee20ae36b83fd01221aa23adc39300061cb43ad86170e5e34cc625800316e6408c33b882b24b249aa699c0030eb6185c2e68c4b133a4c4a4f8cb8314e51d6e5148003189637a21c9c5f90bee187c30b86151c7a0e4c3cd8d330eb628bc51889f1211134ce5268a4f13e247ca3adc75b0f36185c8328f6b0f362ef4780475b8f361d6c30f86170c2a4adc4f89259141527c636b871125561e4a3add25921390e4e71e85f90bee17341c98a2b1f0628da1c9c75b072526763968c17133a2a0c4a080291bc6304c4f0855087271cbc7279313055a27c431186210c2e1cbc9478d3312fa2a0c4cf8967038e07341c9844ea0cb004c00b80151ed622fa727d09d115a2db271ec6171452389c51f8a4317f217348369315148d303e0098017221d1d6e1aa858117f241943ab407d82fa01f43ad8c0f1c7a0d541fc8a33146e312c83c4e3da27228da607ca290b9a4a0c61c8a008eb705f4964875b0006303c625c581009619ec75f8607037606c47274c0f96e6312c37c8e3c8eb71d6c5fc913906aa4194607475b82fa01f42fc85f725920be42e693130f361d6c76b8387248a28140e7833f18ba2eec56188732721491627e879b05f22b0c6e992a709fa0be44cf8967213a27fc98d90d9055a0bac378934b0ca6243442a83b30e522274227475b8f361d6c528924523e60ebc3c986ef0e224c9656192268eb71e6c561875b256f4964504475b89fa4adc3ad531ba13a2ef4505531394aa496450852c98b9a290c9648a49076a3a946f489550f7e3cd42c083551c56285a964c07d148e173483691398f363032887c015121541b63cd83891406073c561887925c9400e3788a408eb70e2417c8c5d127e27fa03ec5cd00fa28ac3ad8a289f0728a42e6875ba1b20e6c80189d7134e357c517876312822e946f185279fae0d3203ec5cd2626173403e910f17f20be470d928909fa140c4ef938d135e29344a286c30a4e4b2446d93c880fb17dc17c85cd14863e0c98a8bf9148628fc03e86c3259241b42c0875b0096104c3c4846908da44e425ac4b509f14c562fc85f70716173498a8a3f0c52411c4e2931b263f005418292a326b21cea98dc6751216109400b920f1eaa08ac1a98336a62b280c19f8a9d0d86091c4a08945128e42ec42c88db0f7e082c98a4f83935625cc51d8a4307163e0c3b18a411282250c4a289470d6a1bc45d2885911fe236c3df8ea30f72098412f825b197622041ae93150c7a2fe451f5315935625cc501833f039e3244772844f0c214c4e98a931326333b2452b53158b9a3b24524531389fa386a97bc507087624b2976c8ff10890e4e1c989411bc6016c27e8fd71e2214a2957cc830f9e2adc41080d706360c7c19e820ca5270ecc6a0526f9dc6490c55d925b81be14aa921c6c704162c320bec1f102fa28d2870c4ff21c148f63bd92aea343468494242338dae08ca0b4c01902d13ed600c8fb4a2b316dc8ac5135a43e44d2911c5f52635438e0de90e2a4131b7c99240b785fa02da8e0c30724113ee61838fb89d7348dc75c4ca9807232a2659c33f1965438601290e083c72e2c0f147c1812a1f0229ec0290a792e660b18b9893c300ec4f04c358b0230d26e1c03d1b85468628c934882d347040b44c15887a30527dac3071f6944162db9104a32702249ba5159a6a23c7289ac1b526c543e600b9242a1c7022491149ed8bf627b2112c6230449437600b90f8a1a718a49d949e9a5aa27a280dc53f203542960de9318a0ff147c9cc47078c3e1c1a816c5f321b9321617c8c84816f140c05b4f419d723d0280fc5b90b4532e63888cb898b3147c62c43778e6a0dda803c2f926d53f0e98f8c949f2b145c8714f7b8a223eb2721c62d1c853c762db931289971274265448d811a1232489c49d12253be62b090a49c931004724405f8552017a75dcabb19062a541128ab69c370be48758b829c2b320c7d78ab70bb64d326ebcf2f083d373e30483e69a5f0a2c1488c970c121caa628c3b3038e44d25abc73f12562eec64581fb068224d43df8ee51266236c4988ad9176e0be41c4883f01be035c49489af13be25dc23e8439149a0ff4527934b1ade2ae428091550f4e222c54a916915eb13c43054439a3720d3410186c51f5e320c37d8439156d) (ReplayFast.packedGroup 6 0x31ae19e82eb03c6235c104861709fa2f3c86c8c6b0dfa1bec6688cc320ba490c38d8abb22de1842668c8e111d6304441b85510cce08da635d0d9067a0bac0f189110412185c27e8bcf0fbe3e1c3948dad0d8e13c421d8abb19061f146358831117223bc43b823d1f362a5407a804698d721fc6118c6a83c7082430b84fd179e2e946f1883310b241740f1926f047a03746b149678c2e093c27e8cf5179e0c5c39e8d1110ea235c488892119a2176437c90d91db235fc5c788c112cd3346118861709fa2f3c4c989fb1426037419f81cf1b92175c2ed8cd10dfa2a543eb87c3009204843fd8e3d976e2d549374cd18bae073c19f861709fa2f3c7c381a50d8e33441cc914e99a3073c19f80dd15761f14024812119a21fea0d2c33f0e4a0b8c0d24dc989fa4bf2460cc8f11823e6a265c94f1222185c27e8bcf1afa373426585d9198e43644c18d7e899724446be8dcd1f0e23f430b84fd179e264c53a86b309953446118861709fa2f3c39e807d174a304c5ef89211a220dac37c80f11a8e464410f8da18606334a688c707142533d61278317015a1cf403e8cf51442497c86c8a7b1a22253c67d8a6f247a36561d783031cf249346b28ac70dba122477a8d0d003d3446104833d0c2e27bc4df898709fa2e946f1883310b2304c3208ee303c60dac20c80d701ba03c48968a0d0f8a0d541818047066a087c11c4cf5849e33d446b831724be24846408a0c99eb08c44df89870e0e19ec3d28a0c849f0c5c056873d00fa28ec4b989db135628fc5248a430bb21be41278a171d360cf417587df0d8e32e443a8911129e1ca44c08787089e073490e4cb98df21f7c36386c505d60cf430b8ba51066351c320887717b24bc462083ed083a220444387d7156e01741dc82fd07322f023efd0bf1985093e52186f90bb208c433d87df148232e44a787fd1a8e257c10f830306a61d5c19883350b020f040788a03049e0cfc679c1cf008a047a65cc785075e0c0c1a98e79249a359419982df158e1224686803e8fbf1be42ec86170d66331c6aa8b8d129e25441718ba51a8e371c31e91bb10490c5e056873d00fa1e6c34586b1099e3c0418b8a6514ce1bc40be8a1d1a1624446a387df0cd50c5e056873d00fa1e6c34584cf0d62161418b47df843e0c0c1e28c0d1b421eee69e9046862f1e6c18b8a51149e471499241a5839e037462b860d0ff6323c09081a523e11c1e6f187fd10b232ca18bc3171e020d6c3ef887511ae23f448887070f361eea657ca1f067a4f323ddcc0d0f75328e3788c1f85c61c925e7c03b006e00e46ca47bb8c762f3c45588b1161e2b3c158924f17be490c60f81cf0f76184a60fc9cf14161bc41bc8722979f2e2c63989cf1416267c37887250e460ba417183788e0f3c043cd8a6f09fa2b0c5108cc311c223a44758b0f18222d8442f925b1fae28844f789bf130e13f46e4841b08322ca4383912d152a22840e385db1f1d1f7e5d28de30ffa216460984fd17161e6c8348cc3158632cc78143178f360c5c52147bb839e18ec306844f0b9a0e6467987948d174ce43b8431794821bc45619170815b02b43dd8a55148e263c4e389f71e9a1f7c53541ff982e307c66040ad8e7a01f41ad8585015a2954523898f138e27dc5358a7909fa185c18b8a73252a07fc37888fd12223e1c265c7250e460ba417184f106f2176c86c8dad0fa6017421d8841113211e43458263218600143358bcf06990de627886f10c2e13f454a844f1076224c06f90d924b62d7c26588ab0d162c3c8618ab8862f0de46538b6d079230220ffcd4710b21ff46f18ba514d629e430b89c7131e29cc6518db31ade104c5128cb3086a19ec5088581214102b639e807d0b0a02b40ff8a4d14ce13f41cd8cb9137a299454d8cf512820c5c6574cb986f22c1218bca6714ca36744a1894511fe236c31d8316960b2c146048c87194f32e41858163226d30260b0910b18792c161e392b10792005c85343179826279c4bf8f01160a211c03c85d705f638f20ffc0ad0e7a01f40ff86c3062e302261ec0890bf2026c68843178d862e946618de3230e0c5c50c8a051243160465343179826378c5d284fd0a56496c7eb9069062d07fe5289289073607fc4a08c670ece29bc35883791242392c86e871104ea32e40b18c3c9c9702242fc81610356442c00f809b8922026a490c3c7079243720ffc9ef137e261c5d28de31066304c6a38d07230e3b8c92d8fd7083228341aa858106060f14199875701e219ec7cd89211442176c19e81fe815b1cf403e8a3f015a290a65cc71104ea32e43178dfd89221aba1bcc5f721de123c3878b0125aa4b5c2d984331c720de435548258c2e19ac4128dfc8f5b0f1c3d64e3d8aa23fec4e84dfd8c2e19a47c3843b083902b63618617153a25046a390c1142e0f141a98ccb043e19ac55c86ef1482347487785f901591f7e53c84fd0c2e2a0493690d91b5a10ec3ef4d7f8c2e13f46d6843d11ae24444a790930f0e26043eb8dfd19051f7e30b877f129e2e946f190b1108e490c77190fc8f771eec72587df24d23c9c6bf8c168fbf38f49cd47bb9492272c4fd87f514da29ec1cd86c30ece25045d28de30f761f7c5cd4b0594ce29944de8b051d450c5e1cd86c322262e6c1a68947062e1efc4294e8d886638e25fdc30306662fec19c4e4f8f061dfc1d786ef1d59)) (q (ReplayFast.packedGroup 6 0x273a326d115182641a437d86fd0dde19342a985cd1a3919361cd87d9038e18ec0d188d511be2de43df88cf15350dee53c86ef0de229cc3148303078a411c6b28ead11b90dae0a8873d00fa02b40f182970c9a0dec385870d0bb213f460b8d23128225146f18c1311b63f5c834836b0c763b643ec464d8e7a01f405681e3052e3d321bdc37b1bc6461c5fc8a1286f72504438429792ce0dec53d829704a10dee4b38d7d052f1b5c31489670cea0ff432c8425085a19348e890b2849f0e6455d420f92b20d4c170822b06060ccc16f93b519ea00445df820f247e07fe865827a83c702b40f1824f03fe250448888750e7a01f460b8967144a2fe433a8a1114f20f1418182eb1a162494358838712ae04640b1801112460ce432d829706f5078e0ff81e3129e25046608871982e2a020f1c24f03fe253c0a880ad0e7a01f4438891110ea2fe40f185d9144e284c76d8d0b05d6249418183af0d620e1c1bf837d0eee00444918ac7052e0ce20f1cd23129e24444ff8a131a1633ec3c281e306061ac450583af09d639e49268ac7085a47d2438ca7b24be33ec3c28d9514dd1eb61a98e90849f1cf403e80ad02a207fc4a0894f17f2093a170c3030661093e11884fd049e0b8406e833f039e1eb445588b5161e3044401885f1aae41a47f88c8f024203cc02487c3156e188c17d866b03ae352a3d6cc7305c3284c67d8a0b0c5233d2127c9670f5a23d45da8c1716b907fe0a882e110e202b41278635122a2fe40ff4d5788763ad2635c7c31906011c102823c922b378c63941ff9bc607fc27e8c1320d22e2c50989cf13fe176448a424f8e7a01f4056815110e22fe46f18c731a8e304c509824f06d521c639e807d015a259c4388bf918d3378c76e4b5d9422323c0788303078a0d4c199487185c202b443881509303087c66548719bc63f5c27e8c1320d2341c8c387e10c6a21c43d28bf91a8e0fcc4ff8c411e210fce21d83f30cd121c639e807d12b2351c3d6c353199633d410f904885c302b45fc81511bc631cc506424f99ea03c430a8d5683ff461c0ff8a12834b17e41e4879482a302b439e807d148605444a0894f049e1be40d2424f948633040d2ca4912ce31ac5234151815a290c0a8873d00fa1be452489670f5a291c0d28bf90736459497241a58e7a01f437881a482a302b439e807d148621640a88a49049e1d7433a85d91a8e18d45ae8a17067a0bac6208d6317f217644ed89731406073c438839713020e64170498189e631a43064871a2ae0fa44388b49201e26043c389d09ac70bac6858b8d121a29045a486290dae1e1432c83af085a4afa5aec0ad0e7a01f4521815114922fe45ae4d57991a3682170c9db12e61f4c48386d30cfe0b825aec30306a64ed45df82e0849f2924523879d073633044aa87bf17f22b0c972415194860d6c2c28967148e1eb40a8824e862f0e6c1f490af10e505462ed85d710b226ac4ed897302a2280c4ac8b5c82a30c5c1cd833f039e428c68882e31b6a2a5473780d9173a251c0a8817a9a231c946ef83e899eb36ac1a993b4849f259c3d68a47049e2d768b58a168f5b291c35886b50f59093e4b38a4707362d7412781cd0c1a23545bc8c6b9536367435887ad948218a46538e830f5a30246074b5d85d21b2c71149678f36061e76b818723a1093e12787a58d920c5e2798cce849f08c43fe89db12e62aec3e2804906060f145fc835314060ccc19f81cf1aad0696520862906a62fe49da8daa815b0c5c056875d0e7a01f412781a514da25fc4db89e7149a49a47938a6721b21e9450e82eb122a24444a781e30e4a331c4c087870f0a1ac4532844f075e0a0c181924d158e35942448ef51a1a22fa48ac2eb067a436427e88591826351c2a88c4108761dfc4a8895312aa371c46d87bf0e521c9484989151b72469444e83b705fa1f0248ac7d31906241c55b86d305fa2c923d2ca4d0cf60d4c3ab85811a462822265c5d90c2e13f46d6843b087a2e946f18c131a8e490c82e926f24b60dac9388c410f9e2a5407b87aa851f072c30641e3929e244446b828f0c2106960f18a51062e295c37c824f015a1cf403e84cb10ea24444a781a5244e286419e82eb0fbe1ca435883031aca1c841d78dcf0f091c8673c924d158e122477a87a4834b295c265894f122a1774118891111ae21d452886f9135e277c4b381cd0732184c4908a05067e1c840d2496794ae17742ef8a510df23e1c4d789df12ee36d439487250c121b1c2278921076e281419f83e6922b29445cb8a568f4b343448a44cb94a2295c37c89af13be25dc5d2883310b2351c92184cb14320cf410482eb20ba310459e823d0832449c55d8c830f8a2adc02382fd1a95132e118867b0f4a26bc4bb870714090a3e3c283db0e51078e67a8617049e13f418b80ad0e7a01f45e7896709960a3c2ec86f921b2078c474c8d71db235fa265cb8b16ba2f7a0f1cba510662f7c0f189d3067a3eda0f1cd4712be087c609836b01e2185c27e8bcf03c61c1c4ff830306aa0cd20f1c33d05d6078a147c61709fa2f3c1ad8585132627ec513833d05d6078c43a88d71222132c63585d70bb60a3c37e8a9511d21b14363871b19a345f455d48e985d60cf430b84fd198637ec47088e90c12246c5b083e9062633e2147c2eb067a1f7c39486b10c120fa41f38387075e1ddc722828f158d) (ReplayFast.packedGroup 6 0x5c00a8ae69b034894536420f8b76474456385bd154209bc1074ae995d21ce492686dd09121ddc95985ae95d31cec8f58ae90dbe1dda69dcd3b02b62dfc98786589a7716bc69d84ab2515302665b8d27181132de1a98cb69aff13545084d6794d629e43ef8a248f6f1edc4a04d4b8c5618b40424d498c5618b40434beb86162faa696cf55084a021267ac25505b1121619c80110709099e568827104ce12140424ce78c5209bc77386ac98130c0c1a98da100c60cca26aca0d11da28220f8c65d054e19620d5c09b02c206ac885808281370224045809a815b02b428c802d0be607c42ba93410ace11142218b130f3613546048d27078e38ec0d589f915ce0c243848ce719e9233e94a88cf14cd33d62ba87591ac6332c026874b1f4130260458ad5079230249194cc1878a1e5262cc983137627ac55e4c0192fe26dc4f38abc95cf010c01f856c8eb304141aa8c3d1e9d1c263168ed289634dbc1c14357861240da195c0dd02410b5e2358469096213e2167c81d041903be33d8357183900b601680ad01de1e7416785751e2a4a82167c0ef0f3a1d6405640ef805a07c42e680ad01de0b3c2ba8d4b055a0b5c952832b067624bc790432b8e1209449b9895112a625546e388db0f7e000c4b789a7142a28041758d0b1db6073c1478729234a0ee422742d78aea14640828355183a0b5c22a856885af04141aa8fb5252d0b3e05682b58aea358a077c0ad005a15d46b192a5065602b428c85751ac600b40f885f115ce17d46a582cf20461c2416b874b19821ac4049877118b216f4563859901de4d9415a8eaa85af02b42ba8751005a07c42fa8d4b1ac60b3c2f88ae70e12408c02685cd0df2330400186b11402073c16b801b167610d45eb900111e90b5e28c8cf505ae38da195c0ad0a3215d46b1802d03e217c457385f51a960b3c81185cd1f6a1d5c3aa8cf51c6e0c14755849118021ac41958a3912c2289a660c6f900061f7c50a42cf8aea146408283550ad20b3c7da8443045a0102573c5190c521b5c71b904705af300418284911d550b3e19a83370e6e0c1418383cf059e0b5c6fe808486571c2428c86f90c2e1dfc4a78ba51a8e353c3348435127215a49b0832b234100b6056857500591a2e0c680ee89730d4c71741518b6639a42d6402d82a212e43ce85c7015a0c0c78a8b730eb2330457385cd0be234b4345929504a200b46c08c4f94e629e49128a2495cf0c0c28c92850ace2a3c222810d1bda0054138822d06fa359c16c475986a61d6225cc15115ce02b428c932f0aea12e23dbcd4717ad12e66278ae702a2171c0568519060636ac6b18d7f1a960f043db856309721a2a657d17114851a2e6a48a6c897302b46a585f10b9a013428c8dab195e36543a5868b096a119425c90108f6f1edc0f983389b2b11a42028b3a805b29945048cd9129e49843fe821f005a323a657c3c106063c04170821f059a0df41c38d5504a23c3c33592b5195d361e358876b1d7935fe28c8dab06064a142058eab03e607dc2228ded0d460df46b3c2a105e9358e1a98e2a9a9717c42fa8015244532de18183c1196d313e0568cc11f7e04141aa85f5189d352653d8a2714ea2d766be9224897b1ddc25e91d095cf2b9c2ba80ac95cf2d74316862b0e6e054405685191d56058c57385f10bea004c3d681630a32330408583c101960dfc0c580ee97872f0c6474ae78a3215942b38ae709ba16ca5aed19b0159169e2de8ac716fe085432d415196ba02b42d3875d02a218bc31892cf2612058c5c08d2d87820f0c87c4d1f854a08720a8c5a716ba1d74056851902a23b4c28c932b259d05463ae8519092205447468c950b623e2c0ad82750d5e0b5c6b38c3785520eb25b3c105186d169e5ae80ad16ce169c5358a79144a3d343ef86b11a5a18bc3188d1e9a5b0c0c05681511a3e09dc696855f0d5208742478719054a43fa68fc5750a324b3c547922307824c22660c3031f7e04141aa8f4f0be237b401545a7a336133c28c873719ea058c6608b8107064c142d34cf58c6218bc39b8eab008200fc3a68334899f133c3454b6796ce02b2660c76d23a212246864b678606466c1a98d650c622d9c38a816302160f0c5c08c3d80c60cd25b3c03f00820cd25aec0ad0c52466a107c20f23192bc61d78d489597289c5658a1292cf123c96a85b0922b0d7432148df9e1e4f32467ca1d14d64f1453247219ffa29e2376c36b0c9b30f4438436b994e00549588c08852f1bb471c8af082a3147c2488d1f1b0e2d9c99e8ce681f701b403586ea815b1cf403e80ad02a228ec07d896714aa0f141b58a4f14a20a5c6ce436b994e43bc60491f281f7054405680fb14aa28ec60b82979282378c8c3837a841f16841c040fb82a202b4528873d00fa0a5c52b836b149e03ec17183b71e9225543df8bf9140a0cfc7b440fb947619342ee85df135e277c3ed87f3041e378c3fe8fd701f6323c1bd420f8bbe29444d7897710ea24444a78f49075e083c50c833d05d61c9439486b90c12113c1cc93908c9b33644a988db0c1a073c1bdcbf914090dae18186290dae35941b58721267e2b1a1b5c3030c521b5c6b29025208e4f4c74a41e385f63c420a8c73d00fa02b40f182970dde05441b5837b0c9a34742e68d2317f22832438c0611a4e0c0c459464d8e7a01f427e91151bc6461c7eb864d17f2))) (q (q (ReplayFast.packedGroup 6 0xc2c0b1825508de0dfc347838711fe250c65546bb80fe367c1e385131e3a42ac882857d0b622b945a187771f9a2fac18580b9242d031e2fc85f700fe14942c280c70dde1e247da8e9d1da6004c00a8c87003e231464e86bb15ba13c47dfc35d1606244a74ec0c70f121e3c2f990491f7d2f162cd91ab1d3a2f12824cfb50a4a41c43b34fbf818e0b443c48fb50f1e17cc2928fbf17d61d9a7dfc0c71e021e247da8fbf08264b127dfc0c70f123ed42f985251f7e1d9a811c4c912253efe06382d10f1e3a6e28985411fc215f48158e9a9f6b16dc3b887751f7e0aa437440c78bf217dc06385b720463b4c0098fb4a04701fc06385b720453ed600a8bed990e4cec5b64767a52a1cfc4958b790ebe28dc17c8bec8dcb01fc1e387670f25031e2fc85f70a261b940638ed300260054643801f118a1acc30c873f12562edc47d863d08263f849e0935e9a7b186469e934a9d53101c7544ea18942182a704d34b146d2fb6780873f125621fc5398a7914aa3ed428484f31c11031e5f68f951d4248ec06385f3002201fc1e5833323260d62750c01b0032144c7f080bd19ad382639f9057125600a45bc887f07e2107444090e5259a271c9088a6a97db1b942fc8e09082648ec7508bed1c321ddc81bcf0120ad382637285131fc22a649af818b1c3211bc3bb92951e021cfc4958e091a51408e1e59378a02319f487b4ffd80da10ac54c46e58bf217dc37288709fe31bc45334fb594f229ac3788c9c99c31e8489246e580fe1b941e393789533144c2a08ce11fc11b9637285130eee47441d183a508564cbc54c46e58dca38641e385f90bee3ed47df849523a2343479380849f7f144c21584af220a16c27dac01b08462a648828ae49f5b40d40424fa1836a1e627c8c62903e123ce387848f160223ca4aec51312b932b62db86df19593e3e31092f69f170ce410f8bd49f07329c4384f698f422ef2701c7890f1a16dc2fc8513194e380c1ab8ed309361cec9268ae30dba1aac2d883750eed07b63d081ec9eb701fc7a9c7a119812f265e48f53187d3c9e184801504e24ac41be4f2198a6439278ad00f15453c3e1e58de89e07386483a4d859f221dd269fcd850e45343e1a0883e993b1acc6874bc99a8228da5e2c3c72246021259bc30909351d9e2db87a08d77321c3bc8b6d166e2bf2326ca7114d21aec53e43d1945e38c432142c783d612540a8806d1a7d00363a58093001a1b920d2c1cd07c504ee0e78a0880ff144c0d2879b00fe17cc7df85711612042c0868fad151e47949518d27206a40e471d82d11e024a543778bc5241a04646b38413070e233c3b38941174a49d203fc1a50f36144c2bd91e500fe0b1c326813b06760d543a591e907a227f4877848f075e2d4c5f185f70b6604f45e44be3944a29ac5f18a3697930e6c3b1893b128e21843df8bc907c6073c50049fda1a20b5a1e8c13b23d206943a5835500fe479428982c7207208642bd920d1e0611a400d8ea8827706943cd807f0a26479416390390c9a15ec3ab8f0f0bee17e43c68789030a4eb409d83d10846024c04286b1208e18545a98c9d01261ac41cd8a9b1282251c5d287bf1a9e12164cd8a09124a28721e8c545241a0c1c05c833282770c8c211845d010a038c09d43238a2615042a285b51296038c3178dc280ff15ec4978675085e47a403f8322858f47940d2879b0a264a54163835507a2104c211848516a627f464eca2514d6258451b49fd9e0242444674485878a36ac181863303ee07cc24247f980220ce2163c1a50f361b9494a91e50af6144c3ab80930a823c3c2fb85f90f1a16649d6907107a20b1c53c8a730de2359a1e8c7bb0af6144c90642c7a52a15ec3ab91e50a261b94049854107a2250c6e392491282351c5d28fdd055a46ac2a28f0101c6233c10c83a9010a306416389fd07d60cc439b82f7249e10443fc84350a1219bc8dd8cc319393c3e09f8d1d1b56332c0f9916c9e07258c28981a50f3619341d48545241a40ac82385b30d3e1a64352879905560f2c179464d878a329c1ab90ef0c993bd619e89fe9dbb17dc2fc878d275a08ac19b8331060e2712769c5f70bf2005a479c51311e5233e1cd88ce9da3243c68548f38bee1c3c24790510b6618bc4794ebd8026005c01e418583a206140c485429ab71bc47104d3d840632ea60dc6291fa92f164b1806f0a2648cc9038df326da48324b1c5131ca246ac4b149a58b66356c6f942ef84d20bbc16c43238a2615ec829842f1faa16d44b484f908c506967488d3d177a0c8c0d283c521de21c2191c5131a7a2ef478b8ed106461e543c990ef0bf21bbc5b680131ffe005c00a801f22d63cdc86e4323977a0f344d28791027e1c3c3a980130646306c6f949a5879a0ebc2fb878f21122db40098fff002e4a8c84e903d003e0d2417c8873134a2f143148c869d6b144c2a3935f01d2103c9f84e958736446269ecf170a2634f474a857b1e6e1d44372809324193a6e7e683809d2b144c2db8775001a3f342a34d3d9a7a411a748c57b25cd34f679b8d3c9d1b4b945214e87896613e2734c2cd17d5392e0448083061607fa6c1cd830efd38e652892890aa107fe0ff8384989f313c5354d6d82c635b45684e2f80da3a1a715c5af061216ec56391d11bfb09ac1c14d6da3f635b26efcf51144d2e662588b989b931a1c40d87809b2b) (ReplayFast.packedGroup 6 0x1e244fe93670079072e5eb8a6a81731d9c06380b90396144c1f9829702bf1c3c009815f0b661a7c82343f3818e02e40e591ab0dda04fc7c881cb0a26031c05c86ed0b6a01fc14b85b707e61d9c377878d086a24e43cbd03901051e363c6873f14d229f43db93268f1b24ac4988b7915b219a430b8a2f170629aa3b3c07f039616dc05c88ae87e71de400a83f28ddb031c05c81cb052e16dc47986ec8b731bbc89545b58116123c6f94297818e16dc03f82358e2222ba0e5c6bb0173031c11a80b90b32072c8d585b90c52434c7738f770e2237fa0e5c0b9052e01fc0e58235018e3da4191c5f90bee367c5b69089213a43741a3911e852f16d406385130afa15140718d290e22252c3188322817308d40e585f90bee01fc28985410afa02e46cf8b6d211242748f682f919dd02f633c8fce8173031c11a85131fc24d7c24880b90c521cec05e8fac8173031c38885f3046a144c7f0935f1d5212a424885410afa01fc0e585f90bee404414b80bd017216861e59212852f144c2a0857d1fc240ac54c808500d60a5c9b342358bf217dc7c180c6839717e42fb85f3018e01fc28985b71e3a42ac2be80fb26be12440e5862927ee062c81241cb9d5212a4808903903961cec34f86990eee1dc40c58fcd074e1e349c48012839702f424d40fb9c06133a063c0fb00fe072c209842f046a29c453b8a690c321acc06390cf242908d607d80c7039610bc2099036818f072c21780fb018e144c2db85ad0b5631d46ed808b00d64cca0e5c0fb018e01fc28981cb0d7616e48d585b50b6e04fc0f886150c5a18ac6e280a3046a262c4f98a7114ee29f451a92150de21ad41c88941128625143dc8d4711fe236c12f82610d0e11bc2d9813d01764c042a2856f14a6238c9fa4235818e072c35d85b5235603ec09f81f10c5a16e4289862b1b8a01fc2db88af217a04f414f83af1e422f220e5c0fb00fe14942c287970b6e4a540e58a7114ee29a453e8a35242a0e444a188ff0de23a8c6ad84c10469072e3cb85b701f6031c2898525027e072c25485a105a6118c2b7876685a71374203815083971eec28980fb018e16cc03f87970b6e37cc169923303951e5e06386ba8dcb48cc7d046bb8a264f744ae43f3802e2fb218fc3c72669099e13391488493197c0fd8b62846b18646ce9091128623fc7df8afc81f703ec2db80c71eb5072e3d0879681f7144c06385ad02b616ac5688a9926da3472063c07f07e629c435d8a351b3e0ab453b89c31316031c2e6851305f203ec8d585b7050629f490a8391128221646a38235141e2a0c0e5897c846b10bc2be8545019a038c3789119063e45340f88679251a08d451140fb80fe29c453b842f0bee144c7f0935f08de03ec00d8495168629f490a86b5128623fc75140fb8a2610bc7f0935f08de01fc7f3857d14e217cc53b8d9f0bee3ad407d8fcd246e1ddc3c687890d621cec12486f11d4608ac47d8ed114451aee5e2807f07e6367c1e380c7085e3f8435d82cd163e144c37243f395ba46ac14185990b6e031c2fc85f70b9a332474d8d3d00260ab439f892b12662de446d90e514f2263c4e383f3142134f62fc85f70a2634f4769801516da427400f88c523da1ad41a38d9a9d37332456e85b70b3216d4063842f0a2615f42a280e31a5234f639f892b12622de456c90e5157e10d481a809f010934a62fc85f71da600546e14cc995ba2f161e2907095bb031c2178fe10a263f9c2be902b0b6211bc56e8cc9178933be1a3923881f7144c2178fe11fce15f481585b115323ff475a806b01f612541af865f003a319e33c8216978b34a45e28c670d6a1cfc30f92dc9993031c289842f1fc23f9c2be902b0b6233bc56e807f0f423322677c5f90bee3b4c0098ffd0929332621783c70d760b443c94add8a26031c2178fe11fce15f481585b10be617dc03f92370f1a1e2456e8b43092a18ac39d8bc518ce3b4c12486f10c3e087c1a082ba98cf33bc5184bc599de28ca5a1c6e126ad0926289842f1fc23f9c2be902b0b621cdc05e93f71ffa27140358495003a09fc19b82d906b2091612482450cb92b7606392370f1a10bc7f085131fce15f481585f90bee1c2456e8ed300262cdc0ff4add818e48dc3c6842f0d760b347f08add163f0c2c05c833895bb144c06386e59fce15f42178fe120563f344ab46bb97d63a6a1f9c60b0c1a072e0e581c5089d031e03f80c714e229a453b861907e6104c35d85b7212229f235dc3f31e2610ac211841300fe031c5348a7114ee1acc30c85f314a6270c4c585850d7628d417c863d20de1bc461088e1176e1424283843d11f2243c75185ef1f0e3d2c23c46bb94d217e42fb8d0d11a23c9c1c391d124c50fce03f80c714d229c430c85f30a4a1aec2db8a7d18ce25044a1893b174a351c6e386e507e628d2372c59900fe367c28983c70dca115c5e286ef0e6e2c7c20846bb80fe031c5348a7114ee1acc30c85f30a4a1aec51a8add14fa48544a0894312762e946a38dc707e70e445348a770d66186452989c31316332431f86f11e5e0fcc20e8d3d11012b7603f8a71146a0be42e6851322b242ac2be80cd26be283c2378389067e073c18d885b10ba2eec47f88db10e61a1c308871f07d11aee03f80c714e21aec03f8a6914ee367c1e386f100fe29dc3598a7d15ba0e6c8e182551d352b7630c8beb1a1a)) (q (ReplayFast.packedGroup 6 0x30449a58f9b146603c41e3824d078e0a5e18183f284ff2aec898860a848b161402085cd0be60f4414b82cb048a25dc4ef89af149e28ac39f861f06820e248ec892b125224cc63c85030a022eec46d8a551eba2d5c305867909e63f948784245852e01042f982cb09fa16142e683d10e7e24ac498892912662de46e38ad91822236c64490691db217346088f9b055a09145188341071210f417c925918a220fc06b87d8848b17346088f9b01e210d427e80410bf217dc30f86f115724d2c10f8d9d07960cdc19c80b920fe382439b82f7060e229c21284110b324fdc035827f048a0b643c48ed70ee20e1c35892ad1bd2338a122c24505e90b2e51d82cb14510a5e02085cd0be61cfc4948c1112560f1c126858507a20a5c5208a4f1f36166c30a8daa8b3703c42f98a4f008229041e3824d22ea0bdc1f9c73b1a9639a419c4297808217342f9873f1266236c76c8bb512622b646e3892b11f62eec5bc8b55078e09342c283d10c6a166c3528977135e471430f8ab91ade0d047ae8d9d14aa0a5c0c387890e120fcc3248c8f140a169457a86ec8b4b1cfc4958b5507d6169407e80848ddb10fc44588831bae14a2324c73f12562eec47d89311b8e187c1a0893311b617347ae829707e609343848b5501e219242d2c3eb07da1692324c0f1043e187c32443f3843e0fcc35886b70d721ddc641838722aa1fb2352c0410be616142e683d10c3e166c39f892b16aa41344948c110b9a3e6c0788c8909fa41a45c5893311b63b644988ad91b8e23ec1e385f90bee0d043788ab90876087c35281870f12192632482fd05f60fcc55b86b71e491a963d08fc88c930934181873b1a96058c25880cb070e422a2d2c0850a5a058c1858a928b3701042e6873f1266236c76c8929182224c456c892b16f20f1c2f9858512e626ac51d8d9d157235bc21e8a47043e0a5c29e855301e237ba29ec73f12622b643788d571266236c6e3892b11f62eec7ae86f1068214f439290c51d460ba42798cf08a7b1ac435b86b90eee320c1c3915519750fce392868905b633d21e8c2ad0e7e24a41e883f309873d1451943f38e7e24cc46d8ed9125230444988ad912562eec5aa8bb71e020fcc52089831376293c5328a31191641341a0838905f21216261883e87e71cfc49988db1db224a44988ad91b8e24ac5db8f0105de0fcc5268ea7145d0fce39f892b17762d545db8929236e32941f989af145609f417c83411ebd0fce60884fd20d214f21e8c73f1266236c76c8929182224ac5aa8bb7055a0f1c1918a43137e261c9448a5114de299c71c904d1dc61afc97043238e7e24cc46d8ed9125230444958b55176e0c8c52089831376293c532904d09fa32247cd9243087a3b8c21d8c8318b203dc6118ab686471cfc49988db1db224a4608893115b2371c4958bb705de0c8c526836b9f362ae4078821f1bdd0c8e39f893311b624c456c892b176e1acc65286bf0d7a191420c8323238a35bc64e8f5d09e2320c444843e864746dc101873f12562edc35986450d7a1afc652835b1252304447d8b5509fa41a46448f9b04fa41344ba8c8301ee20e44488fb104c61bd415342ef947628fc1a086b3198646dc86f86f104062092169c7751e061dc2153c68d20463a6214bcac70b362b92126c7390b4a2bcc960424b8d62454211ac04b1c9908b616985b282bf09ec08c40c78096093205cc3cb045a0c1419c407f9f6e274a020c24b01720104063807f0a2608d40af88ae846b01fc12580b9046a031a125c0b90082006406385130b6e4b0c74281658e224fca05cc0c70bee01042fc801300fe3da403f85f3018e02e402085f70bf2004c21785b71f2a329c2e684130a260c1c8238165146a29a4507833f0712073c1258a231eae1922125c3cb0e223dfc11585b10d4a0b6416d8cd482cb010482386150bee17e400983cb060e01fc2f980c7017210bc2db8f95194e0ab42e680190846104c33f85130e7e24ac4988935176e2eec56c87bf02ca0d041ac92290666087c07880110b621a643bb8387249e19ac14b82a30c82092c1048c9113fd0a8e2428a6684971cfc4998bb506824bfc46d8ed91256218c5db8e730c82082417c89ff0496288214bca3307a21c7407d4165817210bc06380410bee17e400987110be616dc7ca873f126a1efc8238615177a0f2c1838ca70b9a028c21584130a2614947bf8edd045616c419d82ef0d4a1a6403882d90eee05b416d838701f6059464d8a0882cb1cfc4998bb511b63b6449a87bf12562eec5db8e730c820a4497f82f90636326c0b2424b85221b1437d8c830f9e20e43eb87c7210e012408f9019032a0d8a0b2ca0d01c21b1477540fb99362802020c04100fe02e421784230826031c28990392795010605c8423018e144c3cb8513008216dc2d680b90856108c063807f01f601ac0ad901f12c615bc08783f281f701c465681648083010403f80c70172104c217842301f60a5c289832320720212020c0c70172108c2fb85f30a2615f402089fd207200f2020c0b90856407c038807f018e10bc21185130126117433e82a7054640e41a8804104950a5e2fc85f7194e0dac5828d9f16da007c3618e7281f701fc2f980c70172108c28980fb052e27141f9d039114e010446888c309360ce41c483af23150a5e2db80c7084617e42fb85f30afa407c55087710126) (ReplayFast.packedGroup 6 0x3044594906912562d545c58bb7055a14f41e842d9842601042a5829700fa16142a5873f1262371c3788dcd15b213f4780892918222ca4834892b16aa2e2c15683d10bb61ed454a889907e638f4517429784260ab4044808d00d2161465383c7052e29dc53882a722ee27e416883c717d6352c6538a710de227cc4e1835b055a02343bd82d90bb6175c03d87d710da10e451182eb067a0c8c439890f0e520efc6e7432394460cf417589f313160d6c27e877b16aa496c1df8ccb02320d641c391d102220f8424c8875106631aa16cc3c717d6352c6538a710c3e1bc44f989c306b613f4156808d0ef636b421e843914460bac19e832300f621b41df830302320ce41c380f105b20f82191c33d05d6071c181811906720e1c07883e905b322dc7cd42a794ee1bc44f989c313160d6c27e8a690d660a9c2ed85d7152a38f44878f870e461c941748db506f2496c5b08900854f187c53b86f106b613f46d682d916aa496c153429786460f1c034917705a22fac6a586ef0426329c1ad84fd055a02342c2873f125624c4494893516aa2b646088b8b20d20a5c6ab85a713de29bc2ed85d70c3e4a3482687d10cd2202c2a78439029e02dc23f8a208b4f13f439f8929182241a449a87bf1262371c1e38ca706b6152c1568089011a1dec6e685a70bb6175c03d886d060604641df8385070e3dfc6c745a78e7e24c46e38dcd15b2355c27e8929182241a431a82ad0c3e2ca42ccc5db0f6a221c6eb8dc08a9b342c6e586b9089d0a5e10984fd0e7e24a46088323078e154c0788089011a41fc14b4323878e329c2a58089011a3c0439f893115b20c8c37789f905a22fac33484350606332c19c8385021e3dfc09581290cfa0b5a29ec4fd13d629bc53285db24de2a52191c06927e5084e109832287e71bc439f892b126223ec56c8d6f1aae1534649887f04c24b4a13fc4a92459084e15680411356276c13f85d70bb601ec4368a4500d2329c10983f284cf099c18f8ac68427010465383c714860d6c156808d0ef61cfc49a87bf27e60b445f58d4b0872285c08c83bf042510e633c85a71a750fce5208a430de2291451f873f236e1acc4989225040639cc6e38ad9104909fe13f8323808229142a5806914864fcc38882ca84ff01045228069078e290c6538a410de23c54156858504fe061c21e83c7148626ac4ed8973148a1cfc498892915b2304455c821f060642d419c876d01e214f42a9427f948a152c1918a4280d3010405680690bee17e46cf80151da6004c44d886f006617cc8f98041181e17344389089048b0be486c8c3f06820e244958929126624d4628913316aa2eec60888db0f7e0c6c7cd8c8901ae10f43ec80f907621fc48a3827e84270e1c9174069808202b40344207806e1f62034c0410be601a41228ca700fa166c02085f3048a329c03e873f008217342f982ad048a329c03e8069040e0fcc4948933126a166460888db0f7e00ec21a843d1f3603c405c8ed90dda0ab41a082131dca1f621f9c73f1a72275c4d3892b125224cc2cc8b551822236c21e8cf91f3618ec3244207808217cc1228ca700fa01041228ca703fb2e145144069848a01042f981fd00d218a4318862f010a0f2c2e68ca700fa1cfc49988db1db224d43df8bb5125230444988ad912562eec5db80a3055a10e401d820712ee28ac5288a4d1eba0be41a08c8b1dca0fca103c245008217cc0fe80690c5218c43178085194e01f439f893115b224a46088933176a1cdc1e584390b9a236c76c883512562d540518f9b01e20ccc2d083390676087c7ae876709fa00ec5198a2f142a10ec77182eb040e08da21cc7370c2a17cc2e68c890cde087c19c80f101fa4e52034c1fd00d2091402085cd194e17cc03e873f1266236c76c89350f7e24c456c892b17762edc15686a500761d9c4bb843914a11d9e21a803b0e7e24cc46d8ed9126a1efc4948c11055a3e6c07880b9087a1bb41a0838905f23b9489987d88ddb13f439f89291822028c7fd80851866104c49c46a58e7e24cc46d8ed9126a1efc4948c1112622b644958bbb176e38e46448977135e10e67ae834107120be46458ee5107e07ec06b83f3149a1b5c4b283fc87e7185c21c4069848a01042f981fd177a24b42e68ca700fa1cfc49988db1db224a4608892b16aa2edc941896f134e28cc51583f30aa63d7421d80f101721a94517861724863b8c8ba8c83015e01a2352c6d71152411c45346499ff61f620fec245194e17cc020807d148601042e682ad0be628ec6538a290e7e24ac49489350c922eec60887bf13b625cc1a0838905f2322c18d8ee503f63fec4e8820303fa28fc50b867907f9192649a87bf125230444988ad9125628ec4ed89730b9a403c2a886fb0e5a32a433745a5925624a45bc85a513e228c22d2c61f182e38222cdcc5315b51666495892916f230446448ada87e728d49418aa914550dae5228a29147e3c6450b4245808202b412242f59b3a2952126c2e91559091602085f3048a29c403e83c7049a0d6c53b86f10c3e010452285cd0be6294c86c84fd055a16146d682d9054e0bd44608a0f06060a5c39d80fd1a950bd6078829685b322e4477836a854f29dc53486b30de227cc4c58bb711f62b7c35f86bd000a01743e988991082098c15342458be601042e6858507a20914521928914a229bc61f861f1252)))) (q (q (q (ReplayFast.packedGroup 6 0x28fc1e691910c2e3e1c10f8669086a031c90f8339066203c4080833b0b06280c6798b3a818f1e540208a431452276c4b9851f192a124431781eb158e1da42d986ad066e0ce4141813d04aa0244162833b05ee0dac063838914060d8c23e8c9118b634e2107c06903da04fc02087991f864a8c1e6844900260b2c1078ebd04fd0b2e6f987350d5e249c7ed42a79a8a24e2107c629105507f60a7877901360f240fe83d0835702dc0f68069041e0f1487781ab10e1083e05b81ed00d2083a0a7c70f029e1e420fec161221607f404186a117d5083e1e2830321de39e49268871158e12240b085ae83fb083c574414f891e2c0496a92d723d61da413786aa816f02dc0348041029e3d4c03e414f816e053c2cd873f03fa13f40a780b70b4907f605b814f008207f20a7c0b7025301a47a940b7816e01040f6807d00d234740a784db09c21bbc1818a450b0a04a42a68aaf1c56056c2cf8b7f0be504a653b83c514e2294c4e1898b14d20a9c359922505c60ac4511872511621ffc42d89111966351c5078ab906a2260205bc0b714de02dc020812914663d145514129816e01a41658d1d0dde139426d8c3f126224cc56c8bb506060f14020928d043e332c19c80f127fa0d44094812b08d61194588867c859701a40f683231d650a5e38b8d1c816f010403480b7027e0b2c51d8a4f052e28aa0bbc1771d850b2e02080b700d207b409f82ef097e0b2c1f98a3113d61cfc4958b55171624d43df893115b22eec5db821319160d041c4824503f614f4226841306e514f6780847d0a790fce25f873f12622b643788d571b8e10e46e6861f12562d545c58213068241342a783d50d6e0fca165c041016e0b2a177c7170f320f34951920f2112303c00992ef118902de0f68069008234741e283030dde1c5c27284db016e28ec5278c3f126224cc56c8bb5251a087c665833901e2323c5028351025204ac2d39226816f01040f680691a3a1bbc39f893115b2355c6e38dcd12562d5438b84bf09b6138418180b7148226ec1a0904d0b320f5435882ef0a9a2abc715859f0be71ddc97c84bc85df1cfc4958b55209a13f44dd898312622b645db8f0114ca490c77193ef1d7502de02081ed078a01a468e92330dde1cfc4988ad90e2e12fc26d84e509c20c0c1ad85851572087c6658339067603c461782ef0b321cfc4988ad90c3e493c6e384391aae37344958b55126a41341ea86b71d76320c40280b685df010439f893112562edc03482ef0a9a14842f9810e8a9b1cec2a685b285df2b646e382ef147e1acc15845f3825204ac2d3c46b1622119214cc29904f516663a1854f9266236c31d454d82c63522261c39707c1053e38b83d10ef102de826814f016d099e21e826688730ba435c872487e73e7475d43d59b9a2e2c3928723226236d21e8c3c90f310c8e1e692a3241e4b6216cc03b006e45cc4d742c78d720b9c39242678bae3222109c03b006e0f544d741ed808202b40f68267146a01a41098a530a3201045228089011a4fcc1e5871113f23ee46f982c7080e2cfc0788105141e0be41c48bc318b9099e0f6806914ee084c5298519008229144f989c30112023465383c71ada29c43cc89f906060ce407881052336283c8a6824d991e29a43fd86b318ad07b6034816500d2093410982d903da099a163c08d058e02e404242d980d2059416c42f58d323e7a16cc06905b20bd4537873f0c3e24cc5da893115b24fcc37780410cd210d459f80f1020a4ff217ac08d011201a412682d90a320f2c9f989f91f7237cc63a813f0e7e24ac498893305ea2eec56c8bb514620c8c7ac844c86474fcc37780411e0219a421a8b3f01e204146fb42f5811a0224034824d05b214641e593f313f23ee46f98c75095211bc377813f055a0104495893112662eec47d8ad9176a187c3358669086a2cfc078810508ce0134118940713123a8c34886b904c2089c413881f041a322a16cc24d042601a40208a3b149e2944515813f052f187c5ab424d849a0f1c034829e84cf293c528873f16f60bd2126c3c700d2329c10982ad01120234020824d1a3a0c0c37789f905a2099c1c28ccb06722fac1c383a507460cec0789109010a07543a1892b126224cc49a8bb716aa371c56c8bb50f7e0a5c28c8e37020a1c2430a92ff27fa0d64927866b1b9a08c411388271f8e323c9378a08852f0ab4044808d12ee26bc5278a511efe4e4450c81cd038e1532126c041078e329c10982ad011202344b989db147629047138a431c760d0461f86f113f20b444958931126624d45dd8ad9176a1efc334928d086a2cfc0788105199604645018359070e47440e78ca10462455424c824d07d1084e034816500d2084c04693e527e5084e2a5804100d20a5c09f807d05b20c8c1098a330e7e01047a289288647022404687110c521b5c73f936726fa47dc9c092c11339084e020854b04260a5c03e82d900d204fc39f892b17760c8c9778f59042601a4226837988263702191c0410a96084c27e807d0e7e24a4608906912622b646e3863500d204fc15689d71462187c3788ab91ade2ca46ab821f086a16642a980f107964fcc044808d008202e419c907f0e6e0c1c6f98d2d09524db46f4858308c50b6603481650082152c14b807d0e7e24a426180410a96084c14b807d0b0a0b6427e854b0e7e24c456c8f011252) (ReplayFast.packedGroup 6 0x16dc70785bf1dc20a0c0f886e31b86173c33c86750cbe15f47ff877903f642741a28ba10e8e235c495893112521834147860b17762b6460881c509e60934032844f190610ec1128ab68b972f742b785bf1b8516d6035826f2239141e283862510fd015600b801500261e0c02a8b6f0b9a16a68f988a50a322b9a2d3c807182d169670c82ca8b3b43843bf459b9762150a2cbc4750e0a1a1a200c05f031e18bc25b84010b2e01c22ccc9e3008227ea0b9c1cd02e60fa22aac06b0b91153e54085d314c115363fa8041052f153414b8a3a8a9b0a5c712453d9902281226ec1cf140512ee68c812083fb0d546de8869020a07f418284e3175630f2245ca811e9a1dfa242d0cb18760dfa240c5711ac510868e8842106fd11365198bd9145d112e1848dfc88831b148cc44339242284a210c30b166d10460fd832087e7082436190ba87a3378c52480ad21ae298a1d5c3ed087d0e4e27f8c3886f32eec43f8c2306420bf41b9cab70732320a1b5c42b0a910d0e0dd82da864701c45bf8e1e85eb1cdc39c841084ff108400b844104fd0bbe221844105b718040208606859712ec2e242c594ee2ae453840b5808202d2153c52b052f13fc27e8a4a84ff13dc23342679a66295a126c34705fa346a122c5150a2e232a109c4ff14c507f62b98a8683db149405641eb87360bac89d83e0837f010451641ab990a28d20acc7890f1606fa061c5650ad217ec2fe80c3007e349c3888998814b0294521414f9082098a09fc4eb1bf5040e943820c818f005c0098015118901a637890c4808301040568068816f1ea451440a59962291a034c0a500d2040c05b814f018e1464020808b21de1c3c2478b81153e16d40ac84330b9649fc80a40c7818e040c0f680690c95040e0a780a5016e040c2478244820702dc0a780c7014a14640f680690ef204341e68b3f0ace04fc71d87950426040c314844b0cb1040e1e68e3b0dde043459f8435146a0104522851914d2185c0818443141e487c6138333043e0cec1c480dd05f20d0c33640b7818e053c51a8041148a029403480b71bce38ec1d78445167e0414948415190c6350205bc0c7014a07b40348779035602da0a7c0c7014a07b403483c50f2a1e8468e8041148a27cc4e181fd14e229dc14b84e5167e03c408281eb049a283a094c16102a1031e0948069014a031c6f3814f115d094e5238a431bb228fa094c129029f031c052851900d2053c0f58de70f22094c24786292051094e03480a5018e053c0f58519206a022c0f6825318864814240848b2619094e0528445018d07ae28c8d1d060613842a6414f818e029403481eb091e053c122c445205907ae02080c7014a01a40458519048a379c71d83af134a11bc26e8b3f01e2041439f892b126624d48c788fb176a1efca038df703d61bc44c493fe848b01a478080c7014a010425f85190a9616141e28d1d0f2a1bbc27084e50b562cfc563876d01e2041408c919b0e7e0954135892b126618cc47d8bb507d637dc5a3843f1116224c64940c780d2029428c81ed018e0f340528e3b0dde01a40f68519018e043459f84350e7e24c456c8443243e301419c410382063e9a109c6951f3d06ae28c81b9036a08b459f40c78026365205bc7171c75029602081ab00fa02dc03480a5018e1c3c457420f819a3952063c06903da02dc05281ab053e3f0c95183cd12b5029605b80a5018e18a436b8e82818f01a405b81ab014a1c3c3cc8041027e031c1078a2b14a2293430b8b56841f010410984bf041e1cfc4958b55171624a4608893115b22eec5db893300d219fc2c2824513de299c1c4861706820be482684851915091625f870f0f320ebc39f892b16aa24d43df8b8b10c62eec2c2834105f241341c48c8b1dca4c748a392d1107e0b8c06b8faf152a07645ce814d06c5083e39f892b16aa2e2c27e8929182224c456c8bb70426275c5198a2f1dc60d04921904d190643cc61182fd1c2a2adc37e8d56818f28a439f89350f7e0ebc1b580c703d64c740fd835105b6012c12941eba07a280a052c0b700d206ac0528a2b027e1cfc4958bbb03d63d641fe41eb814a01a40d5813f1456293430b804114762d5c52840a5816e01a40d580a5008218a409f83fd03f6031c36b83790cb1031e58c8a28814b02dc0d5820f0dde07b439f892b126224a449a8b551b8e30443df80c709fa084c5c580a5075e0c8c1e68dcd2112321c1338ee306823b948268db52639029605b806903da1cfc4958b55018e2e2c109893115b206ac10786ef027e1e54052844904fe07ac51782ef13ce299c0c9873f12523044133893115b21bbc6ab892b16aa2e2c49a87bf1266236c6e38bbb054e1a5416581d5207216742d48777070e0d0417c904d191609141c983d51a5e040495781bf0382468a153c2c50b6616bc2908f23010507ae90f86ef0082464410f91c10672020c080858303d612a41d5846283d707ac791939e84ff07b403480411a4e004c00a907f1d7a09fc6f940a58e7e24a4608826712622b646ab84fd1266236c4958bbb16aa325400b82a7158e064c21a8cf925520a0c2aa86690ce2029430b847f145e3a3c64542ef8e6a18c434f82f52586440456342cba08e020a162c155226a2a8435640c7808202dc03481ed0e7e24d43df8933176a24c456c8dc71256218c5dd81ab041e1bbc09f8a43181e)) (q (ReplayFast.packedGroup 6 0x18a41ab8bbf1eaa0c2c21480828fff019c18e802f06420bf41cc90f488e31f3c23890f486f30cf41048617176e2eec661864100ce0c7425284190e620de23fac443150d1f8e37d92c70e451f663d3841715751eee39a87b78d52138435647a98e6a146c28c84af8d521abc25784928f2f147428d80828ecb0f0489f475b8eca0d4c29280ad1c5a3b1c3ad4765a3ca29223adc525015a2484292876485b3185c20c841b0052351c27f895f0df22f64423924f0efe077c4a6895110fa23ec6e3908f0b1e373405984c90f5620f444a847b0d662e3457f8c4d160d005e15a80ad0b862b0c3b6879b1d8e0a5c49092fd05b228f400b8a0285b33b1c3b3877906b61d6c4a7894d12a6378c609887d11b631cc5c58fd724b6341c16c908f141a3df475089dd0f2e078c592475b9cea30e43ad4017839e183418180168f2f43644a7894d12a6378c609887d11b6341c7eb8f7d211e163c849878d8c76182c0a584c1112d1de661c8a048a4f2edc5aa85268ecf30e4503476594c613fc97e475987920f1c00947478bfa004a072c0e501050b7616e8a948e0b325456880828ddb395c24246a59a4a1d7a28fc51f16d51a7e13b93708d3342043af46958c423d92325c5170a2a020c39a80bd885e02f229dc53b14f9192653685d314b1021e29080858a3e020e0418087010a004a323c1550b6118062f18a608bf329f46c18a7e8bef29745288a0d14f2173c2f9c1cf1ae9172e3ab91e91d7d16a68c08b2712d914de43d893a8937012c4f28105159a06c4636447f808211fc35486a71fb601bc7e2447f80821b6436d8fc51fb61aba0e4d1ab03910d3e1c3884d128a1d8a16ec83b0f4e0524132424d8cf20d7a0e2c6290dae1dc432c84b71855070e1a98a1e82d70f3400940e9a026286a030d003148501560b581d3032100ce2bd8f1c80633afc16b401791aa234c43e8b491d6d005672d8a3e8027005c009801500c200cc1d78d27006247fc1da8def114d010e7508528806700f43bc80331ffe0d2c01891ff0e8e24a45a480548063349c0208ee1007a1de400b801500260d3c3a2892b006214148f984ff1216010c58d4031802e00540098031117e185c126403190e200c2063c6d70c52413a018c03d0ef2005400b801301d2242c0208ee109fe30b42098015002e004c074890b007a1de439f892b038623740208ee1177613fc5f8803103f621fc30a861f0cbe1b5c06340e981d22db40e1c871007a1de439f892b16f2005c00a8013261503a600b8015002603a2019c1c5069e070c8ff8017002a004c018803d0ef21d0c49a87bf12562eec8a3886300823b84118803305ba141443888a717e20e246a0887f0636029c74742dd802a005c00982dd1216010c6938b1b23e50d3e01e83410ef10b760e191ff00823b8427f803d0ef207141188017002a004c0198871114e0d0401883890e8624ac49a8bbb10fe1efc5f8831b228e035c74741c5838647fc01e8779002e005400981c516da1cfc4958b7910e24c2a0e2c1c323fe21c401e83af038647fc3bc8d27002e00540308013114e0cdc19c835100620e2424d9246838700f43bc873f038624a45a481c50efa01520e2c92916921dec6938061265a1e0c1818c9e838707140e1877e838b005c00a80130b9a17642e985a8838700f4552877882a313fc16e413f828e070c1d985e501ea05443f140d992da178c79e403d802a005c0098043007a03641a782d681b30d3c00b8015002619d445f86170cf63ffc09f80d90082071416d801f08fe23743cd8801188e1e543aa8717075e0cec2e585f3188a14dc2e0898d1c1e39ec904838705d60f84453887305f23db22f9c0150026005c00f87710eea1ac41c389d48b97010c01e8dc308ca1b746f2447f802e005400988bf003e010c01e90dd199e38cc848413f81b2071416d80150026005c00f8043007a1bbc4008b6d069e0b5c33a867b117e43747ff86170ebe42444a184131b8e04fc232434f81b2010400b8015002607148f98ee10b9e14142c0857b213a30e448540d9802a004c00b801f23fe1be40e291f323fe17643bf894f174a0d3c6a380d8869f07148f98015002e004c021803d0e5a13f4282890b114a15ec16b8675117e43e46a78f1c81b307148f98d570bb200540098017003e226c43780331a4e01843bf894f129a25445d28de31826371c2a9834f08fe22fc7c38c2324863bf443f88a705ee02bc6d08335156e3ffc19d8355190608241bc80d9213911fe00a80170026010c01e867517f20b5c84e857b121602b48af434f838a47cc00a80170026010c01e8617190e19d416b85810af64274639890a838b15d400a80170026071448580431a4e3aac2b58739069e27b44388759075e229c5c9909c869f005c00980151d5614640218d270c0a15aa126c03110fd07162b885111d5503a60438085010610bc2e591f301d216dc2df8ee11b86173c2bd857d0eca1de2074c1c50e6a10bc0218087007a3f9c2a3857d01d213e423386471f9a1dda074c06d01d1071621781c500da01bc370832318ce197a0e2c1c5010e020c042842f0b9647cc00f8043113600f443784f91b86119c2bd857d0cf21de484e80b51ffe0d3c77084930e8e24c44948ad9182201948c28b21087603cc07a847f1572031c36b865f097a47820e2c0870106021421785cb23e6007c44d886f0066) (ReplayFast.packedGroup 6 0x174c50d402d95023d345e6401f80821b5c042801f1b32109c540401f8082021436d862900fa29dc0168513039240d4823801e80fb010436b80850db63b9c03e81ab015a29fc37c853a835746ac2d1407d872a010436b80850db61ac4056807d148a29f453f8a352606283c28c86f901ba0e446c191a9035617341d7833b13521c5416f8082872b1b6c04291ab0a26010436b90530d620e5228fcd7b1501109e39f892916923b7a1caca7d14fe0e5451a41c98a26124421481c881970ea40c84085810a032c0564085884e173435880850a3e29dc3af893b169201045cb8a7e8a3f366404240cb9dce056c36d80ca810b1b5c2138ee702b61b6c3148a7d010a291c065c513235616c424884f5177d02162e6815b0a3e0c0c04292d51702259c1a08a55031a344c5b480f10826032c4f4408582b60c0c3b280131cfa0f0c0c783850d3a191c68680848a3f442c13b91fd0d5e137c6f644279dce056c213910b0d3e063c2d7848f1bd9109e773815b0a3e13d436d86d70e0a109c041805f031a14845cc44278e0a4b5424785b30306058c0388427010513d6184887088231ddc330838708210b962e9937281fb152c2e780fd24bd088639b833503e600aa07ec04114b903be2c08d6301de1d745fc8a6706aa03f4510822114ba01040fe80ac8443082419e839b060627bc4df8987182e26e44a0893b0e620bec17e8ba510b243045a7887b1e520c8436682210ba6173c53d86ff14a108862c8858f02e20fbc55840fd944228cc5fc8a67201603be53c822114a203bc606879b1f3229e4606879b14f6088452880ef14420cf42c082e514ba174c27a82f7020a0d545fc80fd02720ccc19a929714ce0ebc10f804504122bb43c144f594f230343cd8a7b05ca29742e9822114a203bc510833d0b0204141aa8bf9060604e41998a6714860ebc30b82091d964b6a09cc511020a0d541818a870272115460e42e58b0202b478e89dd08564742110ca79181a08840568a5d0a964a24521879b14f6497c60a90d90b0204444f789bf130e358c5fc8a2114ce082430b8d170836106417284f51a122354469837916921672110c54b0b0214945fc8a6706aa3c5c6b1879b144229ec92f8209274e0c0c07e89b1006608842828a5c93630c0c3cd8a7b139a020c4d882770d621dac586837d1722238207ec01901fa00aa4d8c3031362020c39d82770f761aa438c8ded1fb908861048a7b137e261c53782511b164dcc5928221129e0bf45d28d47161a2cf46ab84a5001643324f5c1af07462b147078770835f1dd42e08e7a82730ccc09c8137035e039c0e849dd8afe00cc2db8b9f01ce4f0a4dccbe106311bfe1e28f4e8c0f220444388390fae2adc02e8b070baa143481946038a2646ac2a08543247610ac38941fd8af635e2092c67b06a602b42bd87568127282c5c98a40806702b404980328247062c77740938126406c4dc40938b6e144c092857f0a822e7c91d80e702c2074404981050245024e04985b70a2604942bf8541173e039c3018a6501c6104c0208a75149e17647809373129e2e9431e86b11ffa474a049c093024b15ec37f40938b6e144c2bf8541173e038c04981fd19fe020a049c57f173e038c049812514ce18640208a7b0b6e144c92f937304a2253c4a68ba511f63ff48e887770d62330c3438a2108de312c2d541258b6e144c092857f0a822e7c0738602824b144c37f8571024a181a37fc5b70a261bfa303c70901060c2e3158daa824b16dc00c830a812715ec2db85130a822e7c91d815b02c240ac0e8809302470d543ab845d0271024e30385b70a26150491d8161173e40ac0ad81d10c061bcc092812313ba0bac9128d710eae49a404986b1171927765cf85b70a26150491d902b02460494303816102b6074430184130de635c43ab867b143a4bac91346078b6e144c020857b0a8248ec0ad860314da1d6c5ae8a268c0710c45bf91d28617144c020816306162b4486d86030c0e3eac0ff49d5a39a383c371906a81830c0c1e28cc10f26139c9198717224a0b4408c8385074a03040b349c5867a2a741cd83f3128126961c2916706f926766bf8a1293330cfc77a498da07a3cd44ff4981a1ae2d6462e47a9942231c452342738f2e09cc3d4497d8e1e1c4400945a585a616943e4496392c629024b2c3af21f5258e50590d714b525765168a2921ae28024adc4752391228e17c88489143087c6aa47c98ee6382c46142e5867a22844518abb0f920b94023823d10622d545dd8fd72259252e2e98a3c9273286c27f8a16925b3554527492794ae1414531490b949a28ac77f8a18920328fc5148eff142d23ce86b8a0491c70ed451648dd8196020a083c2f9147100fe083803e8427084c5244373859a08ba033c02f00ce0dcc19048d1909a2402165c77505961dca44dcbc7177a354c009484b9096331a44bc8971135232e8768590918b06f416d48c38ee23cfc3b948c18c5a085a45fcb71067122de291870891531e6c453c7950f2648cc452c4e705b5226e31486d7165a1dc40c78071054a3fba44bc6dd0ee22bac25b80c690e30c2c041486f94721eb400148698af6306a415c6290cb2196c8f08923100f392427086a8848b201c289824510d20cec415486984ee18a432c87bb1c92157a415c39b0d623b9c53d8a9b128e1efc6ef83af104b39140c0910a900f))) (q (q (ReplayFast.packedGroup 6 0x24ac4988bb71b8e20d456c86410e5208f486a86688caf0104516877b146628bc30b896f13ae269c37d86fd0cae28d478d8933126a236c3df868d073226d4220871b0fae175496f468d86960bac91783e9033221aa32bca2f0f36271451b4651970e4f1a2fbc6c7072e082c85c45cb8e0248822e1c3510aee126a2d9c2fd01ae0c722d7c72d0e623b2a21bc4370c7e18f410187d88b4715bc7ea45978d1a1a3c37b86f51cd9156e087873a897712ec295451fa49e3aea060c0410181030e02080c28a3b03b491445178c2e1f8a250c75d119d0f36076936083d70cf40f543a9836e1b92192c61f0b2d0c1e1828b6683a3057472541678f2e4da20b1c797151d055e1818764821f145408740ed860a03b2041c157010505760ae80828217042c04140e381c6020a09ac163010503260648082821f145c04140bb8176020a076c3070105031606280828147028c041401b8036059a00cc01902cd033e00c810e814b28a403080a4817f11142bb856a80ab1e5c39c80cf066a07bc19992a300aa02fc1e6851d078a0ebc114851109f63a4c07681d1064a15dc09a432580820c941d48a5f148a28d4507838905f226021d4c99900821d0c30f892b12522d549a5895c864b29045058b93146102fe77387ba80ab1ce40678333079a147402083c5066a1e5c05c922b25460ebc0f78229043e14441d48e93088a15ac2bb80bf00aa26642e1875d064a463c28f8743125624c45aa8ad91572258a1d4c739019e0cd43cb80b924560ccc95183c5075e07bc114821f0a2213ec1c383a90eba0c942508e930a3f291451a84450ad62e4c2bb8a0e894304341a082f909422d9453744a1821a0d043a08931126a2b643df8ab91e6a287a192c01f0f75043650a8ba71465033e3cb851d0e72010408680cf078a332c0f791951ca5033e1928511020a13ec31a80cf1a6e28046a18a28819f043428e81051df203c43cb85110a361ce427d80cf0f320b7c9a9870f0a3e1282290c91d14dd147e1a382f916ca319452044a193fe282c17c834516c9033e3cb81d50a2213ec1d780cf06820be44cf8a030e8624ac49989351f3a2eec43f8bb50f7e322c9fe94090cad033e93c84fb07120be41a089ab12e6290c3a0919d107e24ac49a8621019e2eec3df8ab7156648bc8a382ce864b156c2888105125e043428d851d0e72283c52284a1064a28d2250c041078a26444d24325867e03740208a5f07120be418d885d16c2435a139ca0d13fe3cd4500402d8ad615a42fe85fb04e5007e36b808514fa147c00f8a61148e13fc53c86b10e7e24c44998dc711b600b42508c2d0e461bbc7a688af0b9a3a82016c6d7010a29f439f8929169224c46e3801f1dce05b4358802d010a0e5436b87a1113500b653c8a6113ee271c4c78a811e9a00b484c83250e49147e1ca856f072a1444773842f1359128627f84a118590e5636b808514fa0e54508801f033a34e21cac6d7010a29f400f819d0222298452a85050c6a0e54523873f125624a44998c2d16aa304446d8ea11efa107c15391851ff618ec3f74395810a1b5c3d086b1003e067453e839517b618a428f86ef0f260ebc1e283cd146e0b6c26f86af04aa1cfc1c482f9239d147e52a8a7914fa147c39f83411252431480784eb086a15f4217867908c5147e512872106962d021caca790a3e29f20b2c08d01120b6c0b240f980962a22042c6b10dae007c04283950cfe109c07c8a47147a28ec3af85cf128a236c4ac848b9902280a07cc0f9033a1d7c4a08de312b20a5c6388a0518e2173c503419d94c2173c52a40f981f21d7c52a895924ed03e614b89411bc603e44ac87a881f311fc14b894511b6182c2788bf91282378c294894511b63a84306852b127621ec60987670a7a1a642c891851ff63df4472847b033a03e43fb889888ff03bc2fb4427810a15d43d643d18a9e122a1cac0850cee192c434427980ae28b20e4c77f1d4a4bca042c6d7010a0724122c79d1e6d072606586d7003e021477386b10c5207245308f4d253236ac390890d169239d43c08a55075e20943cb41c98196007c3588bf9039209e4506824514b909e600f8ee702da1ac4314805704f21be45fc8a9b073645ac4a0893b1c4638844e9896b1346286c4ff8de31692037429790990f021284192c3b91b6909e627d84ff1b5628b2122c0dd0d49072606586b11486441c50b40eb81de2832065c0850dae2a043588675019624dc2bd824510dd032e5fc8a1315021d7c1e88940813b48d451d40858dae007c04285c31dce18a404e8bf90cea15d413c8f55084a020c183873b017e0324062802b0e9a2ef4117833923820f140e980ca813b2fe4026801f010a027413c80eb039109e62919034839319d436d86291eaa27f4046870f105209e43cc86af08fe12a423540eb8cea0274042801f0c520f1445b8f5513fa172c6d2409d810a007c77386d90dae07243cb8bf90cea02741e28824813b1474075804d0e7213ec2e186b1075201540458c27096a33f404e846d0dde104c1ca832507ff073c508439593320c9453c8a25146e0bac1c48d10864b0e6c54d8941128e378c3df85291d190726314873b20720c1c04181c90cea3d520e4c65107fe1d5c1928568810b3b9c31480851bc214442b88305060e26b42148cde83572504419823a810b2fe433a857b085e0134806886880fb) (ReplayFast.packedGroup 6 0x4432033c20913f6264c4e58bb717762cf482e9243083243d406f806690ef29b452480ad042629ec0928acb06aa084c5248acb144e185c10489fb1326272c952891b1d9621ac47088d3105e22e44778a571d8e330c921887716521c524acc4f50e750e461c89118925f038c2a148c59b560c0c4e6810f04ee24943dd88c4836b06d400c49258d521ab42708492918b38bc21948ad9d621c623a9c39b0bc6360a219c37d07860f040094125824a00cc4564125918a289c8f288c5144e1d4c4a08de31492049453190d70865231653a8a7b0ea625046f18ba51b6629b41228a4915021e748c38f6b142522b645688c48ea71d4c462c8c5124a1d6c513492594ea008453d922517f229b2467c675085e2ddc0968fba918b29240108a7b14ea1d6c513804d037e360207ac0f501e62a5a3a9c753115b1d6c4568a6d14ea29ec3598a2700421f7a456c525042622b47638bf925f922b63ad8a270a4a29ec1758bf914264bf463885cd116a058c40187bf060a323c4928edb01e20e1c1c483af01f6394c19c475394ea29ec6ce804100662a023a8cc891ae622e238fc79b0ea1008601086ef1afa1c7c438879b10021d4c6fc83608ea700843788a4f00421bc43a98a0b1afa1bbc38f887110021734456879b0ea215ec69180608ea700846be871f115a21c43cd8ef68e3f00843788d7d115a1c7c50587530d4b0d543524753804235f402086f10e3e282c49084a08e3f305c19f8945128e236c3df86ef0736073c5f983e9075e1c7c3cc85cd0c1d008612888ad0dde03ac53d875314f223140e78c17128225146f188db230e290c5bb802117ea3472462c6ef0ea6010423f48c18c3e39723a9c79b0ea22aac3a980ef11820f141a9857b1ba5230655583af0f3603bc1e38f6f231d134e8d38b2709a522b612887c890df15fc0c280e302651f2643788ad0f363034456879b15861f2433a88af9fe229923e4c8ad0dde2aac1e280fb10021e6c6fc8361075e00cc4cc82f90f9229bc50f820905d60e245e047c9a38a1bc452e85050f9122b645688710cf6288433a8a67252a31da456c675252a21c433d86f114ca432450f487194f21bc4539486f9afa29ea382c3031aca144c6d590390e0a04d40ab85b121b6004c8528ae290d70c0c0828f4f0056088413b8ded017e47f426f86ae90d32c0c23d48298e721502412c13d0b250fee8158484804303ac07d82f9115a290c1cd875d01de0cec1a9802122322d4c0fd83fa8bcb03840028af88bc317842f287da902f3fac0d641bf885e19d42bd81be89db1744276860a810301bc3708080878f1e443c983c706c11fde52e90d701d512861cd88170d6a157473289d31346285c50d89410fee2e946f184a117363a6413e914a902f287c19e839b0ec62df453889411bc627142508bf912c51fde4a08ba9187e378c2ae8939144631c45fc89fe8fdf2a045368a7b138a289a0b3d1ad18be059a3f1c6fd102d1f660648cd68f933bfc51043d39436285c1e989fe8e8f281c06e8a3c857f14142f280f50aa50a4e33782bf0cd1065e2e7892b125224cc5bc8c1111b61d8c149819686c317ec3a3419790fa14142a98da90c1a4aa443f8591032e02bc641836124351d962fa85f100251c8640581a08bdb17b4897471b8e3606cc00c471ba74606cc00d47158c1618342518c988dcb1bec38d8cd108c11b6e05590408d3b2f9c385913c8caf1cfc5bd8e6e8bd317a48c145b389be231227cc64b1fa906e60dc80ce896b15fc8d6444d83ce085a07dc44d015a12d407d88d71bc6257207dc44d015a28b425a8a01039e13e451c80fb0cea1b943a8879b146e169c22680ad096a257227cc5d31b4616ca25acbf901f511c6076873a889b479407d834997f215ec2178675009a06fe236846909ae10bc25a84f906be198403788c081f706fc8f280fa822b2c4c8f340fb837e03ec5008f17142a195c22640fb942a113432b8a15069204440df8a3305d628bc2268041145a1b6c44d8e3114561a7428285cf035e0e1c07d887510662164609823d064204542a9444d947206fc517861714664a7451b8471145a144c01985b70e2a28ac240857121d24ef42098e31092219041e688e1086a2c3c2264715837e144c01990390b6e1494517896f13ae269c2bd91e51e3a2e7c50a842301ca0bac71880e3278632e4500838710ea2492238ca2f146628e42e986f90efe253c6a389511b8e254c46d8a390df23e1c4b789d7134e183430581cf039a071c2788a011b6a24843928a150d8e49c422741bf945202b451684ff037e28e42388a010ba630e237fc5d309fe06b44a78de305b214a2238c1bf08e24a7451b46e58b0215d45008da7145506fe0df8a2f015a1a720dfc0ad0f3606fc2d246db94621bc492a41bf945e28a40568a2d09fe28cc3cd861712de275c4d387c908e21ac45508a0112ba05b406e833f039e30e46f18b5f0baa06fc36d841b1b691b6e43a88d707ce259430646a58afe1d5a238c0ad145a44e451c85b3129e11c45fc8a2e8b67174c0e444719452044451986170c6a25bc4eb89a7174a20cc42c924312422854718833d20ba16cc320847101be1ffa34eca33146e2a744e28941142a378c49091e512b916be10185af18451a362db9266837f17742e881bf1471195e32b8a3305d608c45178617067a38c43ef8d5f146e1e6c51a867d1e36)) (q (ReplayFast.packedGroup 6 0x9921fbc63721090fc61f88fb2871f1cfc4958b551fae30b492d90f486bf108c8d6854485bb04d41c1424b86264f6211ac4f10ba2182a109c4230215053e1c78264820f10ac91c405f80be041c5408c5514fd041e02f8a8114f64bec54086c314da18a436586c90d6229fc083814f0e7e24ac5aa8b79170628e405a86590826466c7c6414f94922a044fd899314c6084c39f8c7b185a24ac1c5839d16aa21f464187cf2296201444281a107de107a083ca810d8629b436586c90d6229fc4fd8993139610bc126835f0cbe289c05a81fb0e7e0d2c1758a63126224cc5be8dc7106a236c1ce82370dca088c6e584f1089e175438a40ff8baa14c2054c4f10dea327202fc0a914721e7c53f8a7b254a0d040838389029e29243a0892b176e2eec645831b07ee03340d78eb91c1629b402f90ab0d1a104c125405f94fe1d04494892b1266236c5dd8c8b07120c6c7d18203041619fc49a87bf1dca24c456c886313f6264c4e58a6300be174430b869508fa0b7202fca63019a2f9452b856f0a8615142008e0f00be183469c829b0382284c3a980ff04690fde53a80a90f3e4a9453f8341020e053c5248a39071229ec1fb8a6d0e82437c30c883f1256104c43f80cd09f642ac2a2856f124d0fde1188635246e298c53a83891326272c6be8c3f23b224ac498850d0a162eec6e38ad908724a348aa87a2829f08c451c838914fe29ec4c989cb0e8624ac4988bbb1b8e2b64645831b01ae053c53683f7038a29d46be91d908721fb416743f794da075c55c8a75038b19e40e24187926a1efc5d482e322a60ec437b825f1025053e51c8a7f0e8624ac5dd8f9319162edc53d89fb1326272c2fb820312ea2d541fb87ca81531e7c0a78a75099e27ac1098a4914fe061c53d8a6d0e7e24ac5aa852b0e420d04494841701523c22390c9eb01be292220bc4cf13d6084c5368a49185a298c1ad89fb1326272c3a0892b176e2d545dd887d1dc6318c2fb85af0c8d067e39882fb21ea14a20c3c14f14ea1e7c8e68b2d038a474457584b70cf2031a0a7c79f06b629fc53d89fb1326272c0a78a6d030e27545318a4904260d043a18f9d18c624ac49480df16aa21f4294819f06260e5c7b3891b0c4e191c3d7849d0e41067e4ea8a49030e084c1a0874312562d5429489350f7e24c46e3887d18c6037c7ce8a6306b627ec4c989cb033e474424c84170c8e189c17d8f04882f19fc6be8438877f1cdc17b8ad6833f23ec0c389d50426298c8e689fb1326272c3b982cb0d621b8c0c1819f05ee24720cfc67f06fe12c41c183af04f609541f083e303aa0b8c17481c712b6165a0a7ca7b0c321acc4fd899313960d043a090df19da24ac4988933126a23ec6e387bf029e0d043a0892b177624a430c835b13f6264c4e5891b033e02ac28685030636298c52483870b6e1dd20cfc34121be18643a0892912360fc44988dc7125623ec5dd86b319da080c10587b100162104443819f10ee3ccc20e419f9e5e127442e414f8406082c30c86b306b60bdc17e83150622067c43b8f2f082e127437b87b1029e1a3a0cfc6190d660d6c0e683e307d21f741d782e3027a067c1c283bf04aa21b42cb8689099a01ea43bc6190fa61f3c42087ab07de262442ec68f0dee098a1ddc3bb0ee1191e3d987cf10161eac1f781a0810f021c0c7818b0c8e124446e480781c615123a9c01d0c622492152c2a5031601c2324d2710e1a0edc478454f91da298226ec649094223b42a744a18ba62972007c07d001e093e3ce8f72801f2fe403e8045049e094405684a114c229e452a8a73001e31a44a744a189ba12843a98a5c89bb1284528424f815a049633a80850c52137432d407d808a02b4065812517f23dcc74985750cea1fbc128804d00fa290c5208a17049e351c42e407d900e01f449c8c3913fd201e33a87ef04a215d47498f73009a201c6f18d4712c61fdc42ec3030c3e19a421a80310ad60ddc23582d7065213ac27b91d106fa248c32d86b11a7e361a403c94f0efe174c52e8a5b049f253c4888875236a391c66c8dcd058e26cc4bd8a070bbe0bac7b185cb1e8e2a5439484a3049d04960228675015a1fbc1288bf902491fbe31483fd0dae13764918659100e1ab20f1c95311b6253c6098de31a0e2e2c8498f7d1fae078c77641259d8e0a5c026877f15921dfc4a789531826236c29e860d0c161544275843508ce104c29484dc8197000c07d4045808a19d409286290196196c32c8425085a019c49180ad1249032e02280cb0249019e3148675048a1b5c1af404580ce15ec5368a27041204943f7885d008a23ac6618b3d0d62104c00180fb10df0c0c43787770a82347c1d28735021e09dc56087bb115921be2e08e0f07460c0c13789cd086634541c187bb0c6202ec2a24045944e29b4033857b024a1fbc53d82eb10ba0cf4104883710be1efc873823d127e087c02280fb13d60c0c4e688770b82383c3b6876904de39e42198d1507060ebc1e187bb0c624e8c76d886f142521de2bd8877070e4744190842b019a152243bc303139a1ddc9e186df043a21dc39a9189021d21de81c80e50a85217610485b71e3a104c59e870511d63ba407d4067944e0cf45138a6d14f602b41098a4910ee0bf417d80671062292430b820913f6264c4e582eb047a239c20d841912ba2adc42e910d18c1257620c87ff156e) (ReplayFast.packedGroup 6 0x19a42648ea2845b00847fb41618cf2118c097c64b1fd1021e1818087002504a64c987031305026e2898765045a479a036c12900da144c04d84910c5e40bc8d5826f231a0aa4881412980da00740b080890606021e1e181fe80db05840368e5109ea0f0c865406d80da13d428981bd0376115c043902e80db144c27a808b025206f422b902f092a01b40b0838503a207bc2898161247615042a381bb037a317c0978336917b29f46558a68810f05841bf90cb0912442c0438070915b0cd4199821f15e1227e0828f0f1d81225e37e8c1e90ef294c9d085cf0082297a261c7d7098521b6365880a834b0e640d2485d9e8219dc44b48538c020efa1fbc569077d013e30b9178806b00d402783f688e3013c238438f806a013c1c7419f809e00d40cf4841809e00d443b4647806a013c32345e1806a013c2f041e3806a078a07ac035009e03d23f1c035009e1f8a303c035009e181a2cbc04f006a165a41bc04f006a256a21bc04f006a10da328c04f006a1942220c04f0881149e01a804f0a4d0de601a804f06f11ffe02780350ffd167601a804f0b3920a601a804f21e905de01a817687ab00d41ea4207809e081a409c035009e4aba28fc04f0a3d200601a8f108da3013c36847ed806a23a23eec04f18d51c1e01a87068fb7013c01a8cb8899700d402784ca8faf00d40278db484fb013c01a827c88c300d40278460869b013c01a834c8fa700d40278f808fa300d40278f0a8f9f00d454247cb809e00d48cb40d5809e00d406a47b5809e00d444f47b3806a3b323d8c04f006a39623d7c035009e25d2327c04f0c9d1eae02789d08f4f013c62d47a3806a3f1a3adc0350fd91c8602780351fc91c5602780351ee91b9e01a804f1f5d1b9601a804f1f81113e01a844e801700d400546cb806a1eba346c0350f4d1a1601a804f1e1919c601a87aa8c0300d455b4599806a013c54a4583806a013c3ed4569809e00d43eb4559806a013c3da4557806a013c3e8407b806a013c03d44df809e1eca257c04f0fa50176027805c8937013c3e74427809e2aea1dfc04f19050d2e01a89d8847700d47764239806a3a3a0dcc035009e31320d5ca6922f629c208ec55f095a1d4a05ac33503720cc201dc793070a06dc45240398d5e137c25740378e3615a201ac0b5135e0d2c0d58039007600d430a861f0c2e26ec4db8427006e19c4377811d13961be44df411d8f261e449558360806b00e401a924f11ee20dc01b89b70472155c1a5403791ee23d45da823b13560d2c0d580b5135e00d401b8f710972267c4d180dd023908ee41b834b035602d44d78039006a3dbc5ba8677067626fc11d89a28697270c1a089c3016a26bc1a589cb03561d044988ad9249e187c44d89ba869702d44d78559077e1e5c183834b13450c1e1a88306877f156405a89af0aee0d2c4d1835109350d2e1a583bf0e8915664cf8c6f077f24c456c8559137d06ae05a89af0356270c01c803500760d045a28741136e24ac4988b79106a2b6492786710c2a187c37789bb077e1cec3cb8c17138e1b9c4df81e904760ff433c89a2877f2eec18180ed134e40141c4801f15160efa2acc039007649ca0d5c039006a155c4d1855913961e6c4e389bf067a06ac60b45598aae268c01c8035007626fc37c833d0ce22bbc11d4557816a0ad44d744639fda085470740b5816a26cc2828039006e00ec23189c30b9e156445c88bd10fa2b645ea866f0ce226dc30a861f0dde26ec04292010d4d118e23180b5806e00ec02089cb016a270c2ec8bb2816b02b402089cb016a17642ab8c1311ae1a94640899e8aaf01044e585d9006e00ec2ab40b5937e00ec01c80b5136e2f5456c89510c2e2f3c28289b30082300c4e540b5816a19d44e142398472268a05ac73d016a118e4d98505154e41a21e4c735077b18b43158806835f1d9c51e415387920dfc1be8e4502ba054c55087730f3609bc0d98777154201c43178e0f096612dc39d87970812025c19c83330b064f841218462830b09dc137815d02a6121c0384099811610ca04bc33906660d445b840958c022952039c04f0046416c0244067809e008c01a8abc809f01cc4f9806713c602b402791e513a5019e0c2809713be01cc4f9804f13a6025404c80670c1e235c6f191e521ae276a0c2c9cf00e627cc027892113a5025e03989f3009e274c1a9807313e6013c71689d280ff15bc217864b135901de35990c480eb020c038407386821d0c49988db2551019e2e785d90b31014e07684231051013e02783bc80a314442bf8dbd1ae206c40c2404f8d1a27dc03389fb0f3601044f78097012a026403f86ef00422aac40085cd009e247c3588773118601bc57586ab06da4052027c68d13ee019c4fd807f0dde2aac1d780210f36025c03b807500e6014c02780510af63cdc4f581af0eaa30044eb838706760be48ee407f8d1a27dc03389fb0f3616644f782311b9a244448b883311b61a1460689cf067e01fa342c0991ee634244ef40678d1a27dc4f782310ef61be46e6890d16921b2c4f3800f0af61a1403382e513c51b2e4f786f91b9a244441982310c6a0cf403f468d87360cf489d88528a67108c2a0453194c239ac52a40458eb601121fbc0270f661f3c1fb880b0f5621fc285814c899f185c52644719386262c54b43f7852247e41fb4417885214cc2384401907a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1d045b38d1a41621e7c921074100ee33a867b07420f3c52a804101d2141401d874b0cf6289433a8a6b0b663bfc07d45b382ca01041e28ccb045e18c481c85231ca6442c4628181186d169e0f3822e879f0f3c33a867b074112be1e28eac879f00ec3a58a790cf619d41e786ef0df61bf420b8a37078a0c0c7568797139223da20bca25067a29ac9bb82eb06b60e2449f8be310b62eec1d9883510e615a411e8f4720c50f3e33d8a25067a19d4535937700761d2c3a48a7905d6263c6b386c7079e03ec5f18389127e0ecc1d8885b1776371c439872907d2073422743cf85d6185c4358ccb009a087c8738831105e20cc5db8b0f122219043368e350e5100ee33d86750076226c1d0c021189d00ee33d83a1146e0f141818cc10f26229c01d84e70d2e1a8413b8343117d0e8652a804101d2141433d8a250cea3bfc53541eb94fa29c453b861f0de21ee2042c0850b6603f417581eb0dde0e6c19e8c171286251c6e387bf073b402439441eb879e3b1c07e80850b6617343cc83af03d50c5e41d8598810b0f3c07485cf010902760c0871a810b0f3c3a38f070cee0c5c31480850cb2104c60b89411bc61eb420b809c862f0e741e780e90ba2175452889770b4e1ad43af89411286216447f8ea308e6248450281cf067e0c5c1d087d6873b0f3c52887471e0e19dc0fd865b0b4e1ad41e787471e0e19dc0fd865b0b4e008407485d10baa29443af89770462250c4a388ff0f7e3a8c2f781d908e60a1c1068921103a208c5028569095e073c17182b9073a0f9232dc629010a196a3a3c231079e03a43ae861708fe1b0c54e839b1282250c49d8247174a351c6e3915117362f7c26282030baa160c2cc87b30e8e245c337474787da1a34375c2fd12351b661d783648cab035c06f8852879f0f3c3ae80410f390f3e1e78b2b079e02b40748c171282378c77b854f11e628ea2d9c54f1431169e527854f8bb2173c022804101d10f3e1e780450bb23b1c3ae80ad04ce1d7412243cf8a9e010407485cf0b9a03f407d877b0cea19ec5268a190d860f3c3e48fd88a9f173466040f78e7e24cc46d89311ce60ac4750841d01ee2202250c6f90941112e5038a2d068e3242223c4471c510d2646780cd0e6a14e432f877703f60e1c66d41698b7e383c2db91d102d2112a1a2c3450691132e39a854288db47444ab446994aa293454e8a5086f3480c3a0434984122d8a165c88d087d09e63788ea30bde3e1c392860706b906be074873f14bd04c63f18dca81d304c452c8349143629742348a5d069205dc13c8a610f3604c40d789eb01f603a478b8a06835f09e453081770f3606bc3ba82cb03061dcc3588a5d0692286c175813114b2082419e83790712255c07d41af94ba0d2450d82eb02ee09e4530879b026229641c381af0d62082419e8379a17621d44888856835f05dc13c8a610f36230c7058cc1181a226c2e68297035d09e61a48a1b026229644e28a5c82ef2974022813114b2153c0988279147a296439e837902ee30a423686170692286c0988a590412011437c87df244a1dfc3588a5b129e21bc5d28e4088db09e451e8349143604c452c85cd20763b1c6d581630c6211a652d802124490de61a4833d143505de02288e301f60d2450d82eb026229644bd86f90c9236dc4a889551b8e1efc68587290d8e05da13cc04514ba04c41a4846914b2149450d897b04f2281c3a382eb0df20de43ef87fb10e623bc48786c7191e3d1c76d92710e52068c1cc844e84f329740228349143604c452c83550df209e4912886b14b511a67638a4b008a29741a48a1b026229644bd86f921b2132c3f643498692479451e4349869224845034349869229840888525056a0a5c561879b1d8e1d9a1a4c0dd0b4e31cc2958a4b0e6238b419d8e9483e307c432c846d0692312437543498cb211b423486d91fe504c61a4804502621e6c530865514962fe450383cb0b65195632a8a3d0a961cf46148675126e1e3e8f484d68cab04c41a480450f36298460b89411bc6461c5fc8a068ca7248c32a45b3a50228f21a4c77b0692003e15a83cb001d0d263bd85b30692003a2d9c73d14961dec76387ad17f2281c6148d23147904c625c81310b66296c25c8a1b0ca603ec52e80c10aba2982329cf730972286c52e85b314b6187c45383af1e6e0a5c32945b38c52021425c889b177a0f3c2d988a50f1e06ec0db8bfb0cea20aa1e7ccc1079d16ce3c985b30d4d04c679b800e81d30e2450d813101d10f3e5de8791079e1e5217ac2f509e9247e046808905b50b0e37b883683c3077c0f082c2922f3a042c1490d84be096c41b488d911a160a483c05d110d0f3e1e7870f02d502d618280b491ef03b4085802a89af10bc234846d09ae25a48068fd491eb36e40bb489191220efa478c6ef0df22aac02243cfa38e0f3a2fdc4af120e1b4a096c42f126e414c33a900d0a92192c09643cb890206fc1e5804c822b045458444638cf21704231407f8cf2337403f846396fe118a2aac5fb1ef501be03785548ff30f143fc895681fb03f452842c985924cd2139c0fb076a40fc13948cf8a9215147078e43021d0f2e46781be825b04b4026416b879605aa476c62923c2197a474c42f0c52093406347659902282224ac1c70fad03de2b480f70c01124665e8a1c866f187c37c8deb0efe253c4a68d4711f6) (ReplayFast.packedGroup 6 0x28f41a8804b22fd0d8e52e897b089e184a070c0e914be0d0417c83890636322c0d2914707c240f417180e1014e3502070c557101615a43f282f901d2297c4bd80e1029a1b9c0ec8362882f029c7fa441185c601ea1f9c929182224c46e384d1098a383486243d3861246221e8c5cd1d8e46ac35d43cf8d5a1aa48e384e113f102f631680bc83d70e6c0f543a1821e15042a1842b01ca01c203dc07b24610d3e2278610860f3a8c192830588ee09e216ed06114890b5e58b87b2854f1c743f1819987c206641f440238046009c11e428b8e220d82127c547019a104210acb7f01ce233a0f8c4730b1d07b62e183070f2d07866dc91450f99072e2b7924a837f07346bb41bd990203820cec3fb0a8606742a241b5842a3fb20cec4b70b92060c569417784ee39147178752828319c444a4137949a271450c412d80520094297412588f6068208bc1b50705036e26084cd199d0356305853d09d63394644402d8736036c0168085008203a427f8763128224ec4a28de3182621ec46d859101aa045c48d80b30c6a021406d804101d2435c17d837b1716341c7be8ea11001045e06a863501b600b402080e90ec6251446d80851282304c6f190d706f6044e6448b8b13c2342206ac0db008203a4016808509fe1d743b1893b128a236c4a08c131bc611fc08b8e1b123603ec17b83c501aa044a08bc4cf19122e2c684861713c1044e19980f109fe1d8c6bb8941127625145d28de31826351c43d88db0fc214a47eb925b230a163c2c882351d420fbc2678a4d032a490c28f40d586aa0d4c06a402d8aea00b40898d6301ab266406d8041182e25044a38de30f7e1fdc1cd918705460fcc4ff402d81b63dc40778355183a15e40828113124203544358c35026e115401687890ad5035606d804101d213fc0108f01257a26f44a089431276333c5d28dc711fe21ec2798c190e4a266c31f90910516342c50f85ef01aa07642ea8591037205140a0884082272fe4089833b1d25044e06d804101d213fc292875d02260c0c1e286ed056a013433a8575022e1cd480b81f0822f036c1e28303008203a43848dab02c618ac2e683610216237419c813d059a423c1a781188227036c0208c171282378c3fb82b501b6010460b89411bc6149407d83d3012a15744b140db808a07b407485d31d92174c27f8c17073624ec6c18b4910f61e1c2f4858f0b2213342cc8b9d1a56034605381710295025602081248063036c52380d114d600c45408a79015a0f4426e809502ee253c9bb8ba505b22cf204ac2b501b602b404a40f39172304c5aa894f1a0e14ac20c859c812b295404a803102ee2a047a68e74812b29540188a81129e304c298843d01a229ac06d8a4714aa00c40bb894f1bc6045c9908a81012a044c5d2898f01e604b421340f381a229ac06d8a4714aa00c40bb894f1bc6045c9908a81012a044c5d280f3025b490c53c41178836341a089c94d10fa253c6f1852b02e21642079ca55006205dc540894f182625b407889550f7e254404a80db264229e452380d114d6263c079812d142103ce1df8de309a603cc3eb85990f9e1c041db884703c220a4296811702260f9a096c03101b64c840688a6b06aa2a0430b8f4d108e0bdc45640dba3ca289401880d114d62a04096864902ee185c7a680db1422263c0de8bd71882067452a92f11aae03d406c41bd95b225441e8419d8a2200c454080d10af6036c8f28a2514f20bac0268f4d086a36ec2e6877f12a2371c6858729252a13ac4e083cc825b00c4096879d1d2104b601880d114d629e4512937725320e84181806d0a2600c406d8a110a4a03445358a81131e0d5c3828dab235618bc137813505ba055c1c380131e8e2e0443a87db14a9018e0de806281b700c41aa81fc81a300c41278bf9142200c493680d10af602b4523829718710346018926d17f2284452a86751af247a426b80da807715ec0964031806200ec02080e917f228441ff8a7901a2353419d835323d228940df8a4709fe30e486b80dd0b9a22d40b188030f7e0c1408d8edb1e8e03c41d7838707120ce47298a3681a300c45fc803b033a15ec8f2804d09ad00c61e7803b008229e406886ef0df61bf40e58d4d0aea0d4c8f48417146e0f1418184af1a3a27b475f803104ea44dc2218119010638bc61b84930d55072e01d8f3114f2034437e86fb0dde0f3c0ce857b23ca013420b8a37060634744e68ebf089200c20cec03b1e62284452a8041033a036e6918a4681a329ac53c83cf0c2e00ec02080e90b021b1c36281cb0cb6067452a8f31142203442bd91e51b5a01344cc843505ae00c46d283af078a2f8a068ca55033a263c5238dad087a10ec64088d71bc6304c6a382a70d02036c068851e8cb7072c01d8a6b14f20f3c30b898f1a9a0cec1aa8353142228949bb82eb0cb6291c3d480dd11ce22d442f87fe8cb735348f4833b0aea14442aa903902d60b5c0b184350886158c0768339043e08dc577866c839729ac30b803b008203a427d87310a0a13fc52a8a471a9a15d42aa91e5067647a416b9377086a357447781ca8b0329ac53c86170ef6196c2ba857b0a9a160232dcd631acd160652a8041033a03a42bd85811b5a291c508843d1902235c46c8de31826371c153868101b60f521e7c0410ef60f3c508865b0aea15ec0ce8a470a9a30e232dc03b0eae)) (q (ReplayFast.packedGroup 6 0xd451684e114c2296c52e810706821d044988dc7112e24cc46d8ad912562edc4bd80e31c8a15e40ba83970732157436b86dd0dbe296430b863d0c7e145c209831110fe0fc427d81a30a12140c0518a4b147a18bc2238ad5033e3b842a382750e260e020d1c6170c7e080c31e8437069a1804005859910860efc2ed8ea082eb15e40748a5f006a28b452e83410e8224c46e38897126a1efc4948c1112f605d439882fb05fa347415385cd149615442a987ab038e068c1f141758af203a452f83410e8224ac5dd8bb7107e07940ba8a3d01ae0d3452c86d70a6505d60748a5f006a28b41a08175033e409491c8e6714b1067e4f58769033d07960748a5f006a28b41a0816d1e662a8451e8777033f301c1378e0e81c7298c0748a5f006a28b42708a6114b6297408383410e8224c46e38897126a1efc4bd91d10932038c377897d0e461c940c984f10fae01ec0d240e381d2297c01a8a2d1d5a0e948e88ac5070e298c52e83410e8224c46e38897126a1efc49988db176a2b644958bb70f261db40cf86150e6a18a4317879914b2028c2e6863d0c7e145c20981e5147a48e42a3831501c6281c0e78e8b0236068c03d41e59eba0d320cfc0e914be00d45168ead09320e1c52e83410e8224c46e388971252304456c892b17762d544bd8ac10d4e095413a83710906121c00980a303262b5452587990e76173427d817507e6154451e87ab0876496c17d862322aa0794100851e820f13845318a5d006a28b41e2836301d2297c1a08741126a1efc4988ad914b629844bd8581033e1bbc4be8193020e0bdc39782fb05fa11f43358669043e1eac6138a4a820f03a452f8035145a29848e88499074624ac5dd8a5b068225ec18c8417147a05d47078106882f0a444958bbb12523ccc1df85fb0c2e080c298419f94c200d45168a5b06c61604756819f0f320d8c0748a5f06821d044958bbb06320a4441f8035145a29848e884991266236c4948c1114b625ec2e6841714963e3c7fd8f5d093617ec1018670882f17340748a5f006a28b41d291d10d620d044bd8361078e09d43b686ab223a427c20786150c5228f4051891b14b23d7428084410b5e18020cfc0e914be00d451691d106821d0449a87bf1266236c4948c1112622b644958b5512f60bdc397873105f60bf423e8d1d0f2617343b6859d06c2427c20b8a3d14b2496c363819e8b3b25ec52585510336071c3d5458181d2297c1a08741126a1efc49988db12622b643588035145a25ec3bb8579180e09bc7078a3d1f3a14cc39782fb08fa347415385cd1496309431d87aa8a6703a452f8035145a301c13a83410a6515e601a857914590d8e3588a5b14c200d4516838706c615742bcc97d0606054a2aec38701d2297c01a8a2d0eee0d043a0892b16aa301c13a826f1c1e28f412585338a661a9c30a8ceb0f320d845254533806a28b4722807512ad14c63ad891a89f30bf433844e181d231f452f44d394b6187c53185dd14b61c0c3c08f890d221ef494682bd07ea11e4449864e89a315f41d044618df611820bac175021d13363cb82770f750a9e08c8d1d04ea0d820b4c5c102d105d60ba82a706c700d41e28a2c82eb0a9c1d780e914be298c0ba8b4d14b90a9e1538363207640e21b1c1af12522d241538a5d172e298a153ca5d054e296430b80e914be18c40ea897b006a0d0461f8a2d126224a449a83091d5a391456c87bf1bc21bbc4be838717ae292c0c9873b08fa1eac27d86ea854f0d8c2668631003a0c2475682771c8a442c388897d0302490477382a70862197c10885a70671133601a8a2d1d5a39148858181238e0062260c1810031123610f8c2688ff4e74619416f82de1f5a1d0c10f0a660e820dac6790369112e0718358882f09d43148e1c87b70c0c219809d813a0e121b1c03514590d3e284887e854f49444924185a7460ce203ac27504de06140098483091a01d2106c89108f105d6074834114bd053633c862909f1040e1be8385074a1c6a070c30305a20b540ab837d013a0ce203bc09d06f900d652e835b00ee0ec41d980e914be06bc4958bbb1266236c4bd803507b60bac1748103143603845258613089e07b42254035871229741ad807711c6298c1d781af126a1efc0748a5f06820fa401a85cd0c1216e43cc410387b60ba40a64035835e24ac01a807707620ecc0748a5f1776322c1a082f907120c6c49a87bf1262371c4318a5d12f60fa40ba81cf0206286c44e844f0e5237ec17c889d06820e2418d86f1054e1bec3f3883b0fa61792081c3e902ea18d44bd823102060a44143872506d2105c3f14103889e1ca439582a7173a207c081403580ee0ec41d980e914be0d0417c8389035e24ac5dd831b191624cc46d89311b8e218c52e897b14b2425c101820b029a05d41ed844f0e5611043628637107221fc3598265015600d20a6c97b014f3d741a74077871203a452f8341035e24d43df83e305f224ac5dd831b02ea297479a83e1228e322c431897b06ca35040ec8195014e0abc58a814d1012202c41084df0aae083427786f500ed03862a585cd145a0e240748a5f06823b1c61f8c510bae24ac49a8bbb10c61efc52e80e1075e1e64377836307d218248954363945a0ec40748a5f06820be41c48c3f12562eec18d80cd14ba24cc46d8b5518a20bac17483db14360d8c0b6904d0896) (ReplayFast.packedGroup 6 0x31e3dd8ac50705020e6a3803f0106287437f8a1881070bac6208d0b093e11ec44c8893001605142cc8223102900fe50b8a3f147608243ed4039801e005c0568303116e21743f78bbf0c521b5c3a58b71066a03142068403018d003e00b80ad0072003c33a87ee801f030400780398a96005c05680050072008478080c1008a174c01f81d5195e13fc3bf894f129a25444aa8de31a8e211c43e8dc70f7e04b43fb908f0b1e02cc0418bd709920fd42d9408394ca28744cd833d058e05cc0d7403f807203042ba8017015a1e5c0b18dab21c618cc1778605080a2a1c26c8e16807315d400b80ad007200fc6d583570c5e058c08583cd088a020c04483c302ba2fea041c03d0c0a1e6c5de403f899a1e5c13b80b11bda0474070836b0e3100e636f8ac5043a00fc39a87970a3609dc1e98e451bda046419784450ad63a5c01c403f958a2a841818dab06ae18bc34d80830705005e1a98e2d01b21d7400b80ad06d603541dd8d630e920c0c0c8803f177e22dc1ca86291c7e031201fc0d91242064400880f1002e02b41b580d50776358c3a482b5196e0d4c002830303a60ebc16f8e7906fe0bc410d91d1158a116c22f836d097a00f4243803e83a7011491e85a9129e254c52888db06c5064606c8921002e0dac0568ec701aa0eec6b18749000a0ad427f8045196e0d4c1818333075e0f0c91e8c0903a6253c4a68de310fa08cc1b68aa1158a14ac2c880cd027a06421b6c777074647446fa821b09ee120c22d84bc84671d741ca8629046619621b5c79b0776030215ac0ad008a252c52186f90efe254c46d892109150366018802d01b228fc52186c30ebe25046098d4716e600c401680d9147e185c1a98303078a0ccc0788ccb043e32dc05680050cd61bbc68e8361230a28ea06cc031005a02b4002835306061cf41cd87631282304c06c81e5078a0ad41998d91147503663bd879d097103561818005008a00842e3836b0f5a0ad433b88b71d8e17fc14b937301aa290451d80d901e2228466940d592a6236c4a6887d129e304c6f18cb7000a16442c785290c1604f4237841309d6248404380d508a613a21b5c005008a174c1b58a3f12e6290c520801519b235545c69073129e25344a882b105d22e9443e88fb1b8e46ec183436b808a00142e980210efe253c4a98de311b61fdc1b1c0450ba60d4c490867b1a9a183429e88e50dfe28221a6ce75129e254c6f18c1311b6341c20980d4853b071c1dc83e2832b3c0414e803301823b1c39e81e526e6253447d89511b8e0264181816f069a045c8e881ef06da0cc43a68355069e0daa08bc02100660c0c3bb86b1022e09543448a6f1a16479450f4117822e0df20b7c01d0a2a156c2028541096a151a04cc03301823b1c39e81e5053a4dcc4a988db12a2371c4a688fb10fa253c5d285ff0b8e001401083030eda17040b4810f0ab618cc205840f013212c404384bf09d213ac2bd8d6306be1a940778729244e266c282860f1f0e164460c819502dd0266002813d0036164404c850504aa29445278aff14990a76019830306c6383c2e081690746156c3b98633053a0e0c04c801a86c73c5c18187711b0a38641b140c18f3603021b1c57b0a920d3e62f91ad069b18cc2ad434581f628d20f2c04514fd06be23b847310a5068e70783a082f30d0488b4131841226d41a2831902f21102074c2eb08fa0fa40cc81cd089e04c2034c6fb1ec100160748a5f000a31f4530400580d206bc4988ad9034600144af8a5c816318c467b40358f560bf41a7400583ca19fc0748a5f034601a40d789291692467c69891b50b061fcc49988db182224ac5dd8bb70eba25ec00287830efe35ec333834d006a245c52587b101610d3630b834105f6080c8dd91b91eba31fc25286d0800b03a452f81a300d206bc4948b49233e34c48da859912560d042ec834d000a002461185af0a1d0d36034877b1d8e03a452f81a3035e24a45a4919f1a6246d42c18b390b3224d43df893115b224ac5dd8bb7068225ec1068035034a1e0438a8226806b087c0d78929169203a40348d31236a467c01a8a2d075e0c0c48b8339066208c48ae420d8c2e0d048dc81e104160bf43be8c7f0d1a0fb45eb41e5834601a40d789291692467c69891b50b3220ec4988ad9125623ec5db80350ef6296c66c86bf197e430c26941a381d201a40d789291692467c69891b50b062ce42cc889312622b6449588fb006a28b43bd8a5903463b1c0f28781075e0c0c1068a5b0c3e0d341b18cbf044e07740048c9286c708c41ac92e8869b04147d28338841b0c0c36b8bbf0f2e133475680e10e31079603484a1034703a452f80691af629720bac56f2039038e3968639186502ae750841c80d3138453080e914be00d4516834114c6038c33f861f00d229743a086f10d661adc495893114b223ec56c8d6f1572087c0558b6509f60f141818339206a1cec081862b2746042c0a0d0cb03fe3844083c91f27e502ae01a8a2d12f60bdc17d82fd078a0ce408182550d2213241fa814108f101a60748a5f068225ec03482fd020e2972034c0e914be0d044bd8a5d0e822d943788069020e24ac49884f309e2001c05588fb1b8e20fc751843907320832083c61f0e821bc4034892b126213cc27888fb15b23a8c3448d6f15720fd423c81dd0281038e01a8a2d14c60f1453180e914be))) (q (q (ReplayFast.packedGroup 6 0x185c875931680df073c2e7838900db21e47a3403d83d20a6201cc31704c500de2bd867509ad00ce27a8d5912b1003e137837d07021cdc27a918d156a101c01b400d8606003c01c80410a2601b4022800d139a1c1481c8bbf0b6e46ac09a826f0f3a432c0ab83831e2e0ebc0098387133a2e0479d8266801b01bc8f48355007200cc181800f0a261cec2bd860300d60d7c006862d203a19d409a83fb09ae0f0404d400d801e00e42bd860300d601bc1aa85130132317c2a2803d001a030201ec039006600c4020806f001e0d542bd860300d6026462f83030a261cec26592bd128623fc2a2841303ee07cc0ea89bd05061854022806d06b60e1422b833906fa00442b2838705423dec21a86a3007a1bbc1568d830bbe17742cc883b04c61a246108a64818300e40198031008201bc007857b0132144c95e893b169247a402283af1bda0ca475f8567010a1e0a04cc06f06aa003c2bd80390a26180c035835f19d101be01c8033001e01040fe403b80d606040af40398072479400740398072003c01d879b13d6030201dc099007600e403780c7078a0c0c08c895703061c6c1b98338813300ec01c83c5001e0c0c0b4806f0132031c4ab83a903060062063c18f07590266722863104ee2c2a01dc039078a0dac04c803b1c8a442c0c08c3702ed00ee0078039060602644e6836b078a043c01d857b0339026601c83c5001e0c0c04c855b018e033c085840521d1033e08780cf274600442028126819f05041c240c78072003c181855b021e0dac1e2833306aa0fec0ce8df10a8e1d342028cc10f260744452409980720f141818099067202e47298bfb03020ea400c409980720dac1e2800f060601f4665835507f6022c6f880ce811748cc0dd8d1c80fb07bc04e8e528077043c2bf892e807300e4018803b00fa003c181855b021e47942bd8219034601ac045863302de0d7c09c809881170e8c36f826f05560b24179407d801e00fe1e589370af619d43c7403b807200c4007830302d200fc5708511007500fe00791e5008a00142e9803f007200c40228005018e01f468f80d901aa25345db89511b8e23ec43e81d5001e14940458a21143a25ac37c9243143e1acc4c4833719460c1483940d98c620f4a03ec9511b8e253447d800f060605a43bb807d0dbe18c410e83d281ab0c0c1d2836f0e360ce2063ce4f26e5022e01f808b0c621a7c68f83d2811700e4018804506064dcc4a6895112aa23ec6e387bf00fa0e1c1d2808b070a0ebc745833d1ea203aa045c00f060607dc6f0819480fb3c04007830302d21ddc70c8116807f00e40188005008a003c181821f03e607bc114873b09f640ec288803f00fa393c1e7894d12a21ac4562887d1b8e391434f832f064e04f42ca846f0d5e1bbc456915b14cd01f602292611b16205c496403f8072003c181803103e61cec2888169007500e63ae8045001e00e426e879d1e2e17cc26a40398eba09140074017929e254c60988db230a14f2007c00f0062005c0168c17128e1efc521802d142e27141cd8a3f17f24b92007c0390042005c0078caf0182005c03e400f801e00e401f8021002e02b400280c1008a3b1c3bf808b0222020c1bd92268117254c46d80450a7a020e37f81e2807f02b414b8a4301d603f461c4039815a003c00b80050072020c0458f31018e2aac0228ec7007e290c0758d2314a100fe02680d512e628ec01f894f0359035637c877f17960352063c017133201340568005075e0f140228ec70f06253c4a98de30ffa236c97f80c701b200fc06ac34d0a79031e37c80d88117005c056800f018e0384117808300720c0c798804d01aa022c39d83c31c26004c26d846b08ce100c0628c4500561d341dd40e18782038206ac6930c5e005c0418f31009a003c37780ad018e00e4117808b075e0f0c1e28e130026011476384db0f0a119c4a78955082631146f187bf0eee0e1c91a8e8c81170c0c0458338818f148c81c408b815a038400b80831e62013400783030022040c885837f0d4203548e8873b018a3be4201827f201a471c3a68cc0810702b40078297002e001404186310c5e022c3cd874b008a3b1c11080d501e23ef41d780f28117020c31786310e6a005c0568303181a0eec345808b274604741bf83a5018d0476078800f015a0a5c00283af078a011476380f38b521de451d40c7877602b42e284b31cf60e1c00b80830e6a18c43178039181a1a2c04580f1188a01340078615052e0014181810301aa1a843a7879308ca01147638435018e21d446b82a31d1a14f40798552818f1ff46a393fd11e219a2045c3bb060623740c18aa11cf617141b7837515d60ce435580e1045d020e01c8017015a003c14b800506061cec291808b00560cec1aa874f0e960eec5e880c7075e0f0c1e083c500260114763923d129e25344a8895312aa378c609887d1b8e236c2c8853d1cd610ec04180d98fee290a063c30306722dc41178aa104ea25c2045c0ad001e148c06284090806031c06a83550e9e47a43a58dbf08ca0eec0458e86818f02b40078523018a0f0c0638c0d1b7d035600b80ad0606040c1708275045d031e05680050f3601140078ec70a4603141f58039002e0a5c18183af07860f0491e8dbf0026253c4a6895112aa03bc5d2887d1b8e30642c880838df212fc1d7867f027a031c12a80830b1d) (ReplayFast.packedGroup 6 0x4c9a079c00d0a3903be006930281d7003493340e1801a1fa206ac00d06b1032e0068a22818f00344c540b7801a1e7a056c00d14e102960068a76813b003453e4093801a294a046c00d148902260068a0e810b00345344083801a19f203ecb45145d01de27e87631aee250449d81cf038e378c6098b49172a14ac2a98ffb0f0e081a036cecf0a0a02bc7f18849109a164202fc00d14fa28d40208537170501060068041000a294c28288770b1d01460068d4717521d04162403b80a20f1418180410076022402f833901720b341be83850fb2060400d405f807602341e2804107b60b4468e85cd00be04140368c7d212901b600680510076010404683c507b6017c1688d1d020a173453e864d141e42bc690405f8076010404683c507b60b44049403b801a0c0c1e2808506fe0e1c01d804100be01b40fb873b00ee014403e8a7d14d21934511876112822e9410481aa80fb00341818041078a00ec02f807d199602141bf833b00da07dc39d807709f6095413580f1090a031c1ac81050256148c2cd8741010624a468e8c110b9a154a042c30300820f1401d805f00fa332c19d806d03ee1cec03b825501e20144002871b030605fc0418d1d0b9a0d8477c85230256152420980850e822ec44948c111d9d02160068cc48107003402886ef252a020c0f58a7c81073c043a0892b11f61a2450f89b514c901de00683c505be0d4477c8f5280bf07fc0428076807701441e2830300820ce402f822903fe0ea43ec803b0035017e0068303078a0ccc19d8339043e0144020822f1e0207bc7298083070a0e1c0db8d1d0dde017c5388d891179017e78082ba80a3003402f811904aa014463e81ea80bf0c0c1e2805f067202740f782cd06ea07fa04ec303078a0e140c08c37001a017c18183c5013a35ac1c2833900820ea4041822f011a338204ec303078a0e140c0838700be0ccc19d833900a2010404e85a1045208fc1d483ad0062198400d801309ce139420980c90ada06d43bd854d16fa003492b409d80be0c0c1e28385067201041d480832772003418183c519c1025611782d50127247c68e405f878a0c0c020805f013a0df202fc05f078a0c0c020808505a2347448f810b0ac20c2a045c62b0806197a042c1ff04f601ac38d405f878a0c0c020806d04e2017a036d2410105017e00680511ea6003402080f1000a17341b08c7d14a6305c45d894080a3014401b8ddc80a30f14181805f00a201b488d81fe80db010438d806b0302384408c405f80be0f14181804100da020e1be84c1070901b6006805f05a2004c2738f5280bf022c1e283030672014468e90e3036e36c2028c00d06060f14199833b0672087c53e8a730dde2e22026c101012d011612093b080671cd4318862f02ba00ca01fc6a900ea1a9a01bc00d0f4100c60069378805b15f426b4021819a039c5bf87770a7e0ef4124401780be003600680fb002e15d46b1800300421494056802d0062005c006879b1ee6226c2d24021806e4794010803f001a00c41cd80170ae24a7c3b18941128e351c3df855502d601141518b530c2e14448488413135a15141af8167211a03b421a8f8a808b005c352805108aa3582010c0170796005c24080cb002e12042888571001a0104002879b0aaa3c5c44d8755022a05ac4cc82d30b9a17f43c98bd10b8227e41af80ed06720d3c07885450826008400692b901f5008678080211332003407d804513fe070c50e81cf0d663a6447088eb11f2217c0d48c9101350116780804505f2114477f8389054501164cc850d0a160e24175894914120a8c532813b10ea344442c86b719221c8201bc017001a290c2ba8d6317d200dc38f879b0cea226c0109170806f285c19e800d0062029404a80b6802f003401b80ad052e005c0228bf912422402022c045002e04440068037015a0a5c1bd8921121501160168031006e02b4002801701de003407d873d0a9e011489c81e4808b020c7524017806e003407d80ad000a0a5c17c873d009a011476380851d4a253c4a98017108e236c5c78617047614f2026c03700da0d4c02684b90f360352026c037015a0a5c00680fb0126281451d833f0099024e00680fb071200dc0568005052e0be42a78093148625cc5018e5f147e073c19f813f0e66211442387bf159e2b6446b847d2486029a049c03700da00b40be803080db003407d80ad052e2664036804d0a9e024c61c80eb13fd024e036802d00621e6c00680fb015a0a5c6e9885d11520ebc17c898d01262474439406d801a374c51d8a0300da285a042c93d1475013617c8683140900de8f280370d4a3c5c0658041000a1e6c018808501de0d5402683f9026d013600680fb170624ec43d89431b8e25045d285052066164460c814702920be442386210c4619c434687e30f4a3bc424d403781c2153c026800d01f6040c020800501e6141401b89ff143a073c30b90011145040e00680fb008a3a9479c827281e70384026800d01f601040028505006e03ac0368eff14cd03ae77f8a0880db003407d83890a9e073c03640e1809a003407d8a05143229441c48f4710ea00dc42c893f1499032e00680ca81b3010400240d5801a03ec018802d07162e0c4a387bf01aa38b474640d5805a003407d8b83128a236c50181cf010a1832067c15912f903060e6849481371a2448686868133)) (q (ReplayFast.packedGroup 6 0x17741138d5480b3140c1b2836704be0a24130875b0ce2213c482880905da1b541f280590edd021e05689850119015e075808d015a014415d808500ae0d14108898504660c0c6d587090c56042c09a808704e20904124812b2431021e043822b1d11021e11983031b561c2413384b1010e0924222837685ab47343b9822b84a64742108c09302ba3d0a0ffc62d1c01079e0f38daa80730ae401c41e98c5610a432c41e782160ce2075c2bb055e0274042877b01d602541a240eb813a0214075846300ad03ae04e877b0d6203aa02ac499069a3e22028c2af00aa0aec042809d00a20c1404ac0b713a9014615d809d00aa014439882f7010a1ac417c8095068906fe61c85d304d60c2204ac08d011202548e880b70ee503ce09a88dc812b079461c85cd02ba174c11982531b562b84138862b026901560df80f30b9a025402882bb05ee021417c80d5068a01546658d1d15c245b20dfc0f30b9a025406c805101121cbc17b82bb010a06fc04682f921ae0d1445588b5078a347458788030dde323c0788586837f0c1403f803a81e7025402882f705760214079851105f20d1401d8dab078a042c199807f01a903ce06c805101e6022204ac0d900a2022415d80850d62057404a80f38726023204ac08902ba06fc17b8305078a02d439d8ae10c5603cc04a8161045640ac0ff40f3878a27540f8833901e60e943b6908d025d02d608791d5003a079c10880d5016906fe0e7809d1aee0e2c19740518576021405680c70d620144046832501b20c9c0ae81e9013a00ec360834500be0c0417f838b037e06ba0f4c2f7060a041e06c83c5020e1cec08791d502d2079c0f4877706720e141d281010031041e315862d1f7a0ccc19c8351045e0b54083432785ee14442b98d611b7a0414271836102d60be419c8345059a00ec08c8dab23a210c41e4432580a2023415d80850d6215f421782af016e0f2404e89d5049a03ba182c2f906890a363cb89e480a30cd404e805103ca0c94056834f064e0a34148828906a60c14398852b1e9225543df830f1b710d4e0f2872f05ee02b41d783b707723d3c8b081050676032c19c821f05f60bf41168353105e08da1a9cb49161e23e48da8baf0d220fd40ab434f8e621cbc17b80ad0932127c252852911562d2447c822d1e9236dc34883af068a0d3612a91d106f90c9e1a6809d0e621ac417c82fb05fa0d140f280a5016e03ac8338773129e25348e88de310fa0c9c129434d813a079417b86b1075e0ed41a281050672087c05b80eb0ee6474412985d31aa90cd602881e50e6202b406386c105f60bf460b8941127625146f18b4911b6496c8cf8f49098e0edc372432f80760d12028c0d9064a1cc417b80ad05f20bec17e8345078a04147a78339014a0cec10f86b90d6e04dc02888ef118e2d54193d25b0a5608742944325864a057404980ad018e436419380a506531ae435b83be864f057404990d905fa0bec15d80ad018e180419386b901490c9e17e82fb02ba024c063832901b20794193832f09463e5c5fe8978865f017448486d486531cc40d7858f118e378c6098f7d0a510c9e0ae809303ca078c680432582ba024c3ae82f9068a0e6c03b803b03c90c5e1168d8286171cc42e988cb0efd099e09a82670c561cea184c25300e10c168ef88aa85e71664449861915ee324c1fa87bc85e3031c2cc8157084e080c7e842498492090400942ef83da0222170c17d269e001216fcf1318ea354413842dd8afa2eb2169c0ad19f6024a168c1ff123e09c2164c1cd038e0fda15dc63505750b1e21d84190ea10b165288a4f0d6a295215dc0ad014a1acc04242b5949e1acc52640b5816a031419a42af815a1ad405242ab8fc6220c0558d6922a10a8e21f888b111e1a34112855884d303642aa81950ade05ac0d187990dbe0d84762826904e618bc35442a18cb2197c33c8922843735bc61088ef1a8e2edc43e88fb122218fc3438aff064a3e1c392847706ba076410d429f89fe43ac3b1429985f24bd214bc72509461ca2089c5cf0225086e157821a8433176410c417f82fe237a01fc0b1007d0a160358ce6850316142e240198b0a006200dc585003509fe2c2852284f7161424b42738b0a124a002c5b1000909c62d68004826b04d4002426b8b7a00120aac1550009056e0ad800484cf167c00242638b6e0012129c5bb000909262fa8004848b123c00242418be2001211dc489000908ce28c80048443144c002421d804a191a10dc2850c0d086637c87ec8047008c3ee41fd8c8a10da086c10d0689030e39c80c280fb01f41a241f186061fe20f5c51506bd074e1a085f683a3094c04641cb89fe07c20e1c0250ca903d608788068003000407a41bb805220a20dbc029100106b639f809c8357152c0e541a98a22168a0cec303086505d6288817480eb09dc03a41958b7e427a0b4c30902d1064669b834482ff478c05641738682032a031d16100c605ca0bec5ab000905de1a0809c82e704141a8833482df094405280ad010a336440d8afe821718ac316810a82cf04146f4416394f235ec04e400d801a112a0afc00d05b90576006887682b3003444f4157801a11c20a2c00d20850506006853a827300342fc4137801a0b12096c00d053d04ae00692e2824f0034140411d801a4c4208bc00d2089045600692148207003496540fb801a) (ReplayFast.packedGroup 6 0xbf45d288fb19861a2434380cb04aa11dc11481f90c0207ec44089148253088408781d509f60d045d88743125624a443e8b4918222e543c3877f0bda39ac767859905962cbc34680af2095039e00b82bb033e06548e8856f0252021400480ad028a039c2e98cd9129e25345d288fb060608b46618689019609540f68383033a40ac22285430a8a2c6c0b4821281cf15bc13180e704cd067e15d819e807b27ac707876d0b2209bc01e419f825205740498085015a0514169894f129a21f40cf85052162211c17e81f7076e0ee42c782a988ee11d40ab41f785a6253c0568093033e141442382fd216225543df894d11f62e9400480c706b6149411686890d0e11dc3388601107a2204583835d0c860c4418683e0833f254c46d815d04c6039c0c5cc81011104a655282a90ba604a40ca91d10ade2dbc3bf83af0dde07dc0cf80e7031507de0ca91d10ade0c0c6d5837d03ee068c03586330fea07aa094c2a906821d0c4948b4916de458c15d8743125224ac43382c118221414735820f0cc63c7c0948c2300690b2e1fa858e858b308c30b80348553098c15d80e7055215bc133cbdd04ce150a154c34105521d0c4948b49060634d416240e785ba474407342c58576098c16291d1074a10ac16e85472056317c16842c584c6039a15dc0b713d50aa613180e70746474421583d0854b024c042834505f20ed40274299a05646b4210428d895647420c5c18b0a86166c08785e31c9d062e815828d03160e8c62f81a2851b4f0c34f806b0345099e815826682b708840ad403980722bfa13ac5eb14f5093e110824f0a85099e0028f1304e105860b08016849f088417082df0a810906398859283e3383c0b481f1063e08ba11dc5d3268d08ae6668a2a843707c408c83c51ca60b3473b42118aaa0c7c3ac83611d65083e0d3911083d3174c5dc41b58cbe07ec66d41a98baa16620bec6e902f9064678080c7010a02b400486f1043505f60388e0f0a86062c3bb41778bfa0d842aa856f1d8a0a2c9b381a282d7391c0f2416196de098c110877b016e2fbc0adc7710eea0aa40be827115d64cda0acc009015a07941168cd90c3e4a343de869d0d0e17bc2ef82b707ea0b2a0a6c14d0055050613a87110d5104fe3d9907d0ce1034e063856902ae034c1df41358a0a3e6c29580f1041d012e025867915f504ae0ad8270824708ec0be4115a15a39bc32840e58c02110205ec6ef2239027e37783dc80b31cfc8db8e73125624c4101820b10fa23ec6e382b1060d00ae217867900b200b404f8463025e0334015824d0cba1ac45bf86e1205607ec152816d017a039405680a50112024c30f86f1018e039c06c811512ae0d1208ac389027e0c8404d88f910a9039e05b877481cb02f404f8463025e00ac21786790cba07ec066864b0e8624ac5dd8e05063902f61a08059005a039a015c059005a00ac1a080e68057027c23180bd025e18ac0728b7f0eee0e1c33c842f0cc207ec0668cdb013e118c05e812f0c5603945bf864b00b219e421780ad014a057412788551692340401581e481cf0cfc044409f813e01642178017022a039c0da873f002e24a45a483d126e5039e00b81150d62039c61f4115815a029404e815d1cc5039e00b892b12522de45a4875f1d5d027e06c8059005a027c091811501ce14141628a9081cf04540918059005a027c01d8b2301ce2d9208ac12300b200b404f80d9007601640498505015a187c07390eb0229048e02c802d013e03640918505025602b430f803b0322381c08a412b868e282c506803b0c3e1ad40c88e072241048e0498347140900b633c804b005903d61a28a2b0a0a2d92073c2f9068a3414519409f81b2027452a8a73142214141a38b6505f201fe01d8a3680b3192c2b780bd02ea19e40d4862b237a159c2e6807f00b209443bf894d16f2305c037c09d02ee2ee202cc64b0ade02f40ba8679035218ac8de85670e6e005c2d0836080af0ca46ab8600807b04f41c140098d620aec042805703ca0abc052809d001200ae21780ad002219e40da80bd08c6058412681e90cc21ddc268902b0e6e46f409185a1078a00f41c24011885e187c06c80cb01d6024c28280110afa0f2446780cd01ce0cf401580ed020e1cec29c93f680570074087873b06060d141c4829880230364049850502ba1bc430f8089039e36b421a8011013e11bc02c40118112024c06580d901da004405a806f0689004607680890126032c06c9035001a151c06a85bf00de00ac1a2801108d90036076800d277503ae21785110ade40d44d680bf01aa07ac47b40bf8ade358422180f4817305646de40518aee041414680bf01721c5c0b587988013015c0f282bb00a20364056861f014a1ae435b80eb0a9602340af88ef0c3e13fc42388fd1092213448d88ab0de2031c7fc852b010e17542e8812b000e002423b83ed0b261a443398171056e1b92095c41f1102222421f8d6e810f13fc2c7908f08ee021a075c08d09fe031c049815d024e3fe47c788c71236423c455852b010f107c0b8890680b3163c813860c80af03ac02882bb010a1ac4043805700b20abc04e40598ef602dc16a4057868a0aec02880eb00ae021c11880ad0c3e08b43bd808d018e36dc1da894f129a2554253884710c61efc28181410eba0e241b2836700b2097c14482610d6e1a3433887cb104e)))) (q (q (q (ReplayFast.packedGroup 6 0x141452681d703b219bc1b484350b1235843b240838d1a180407482ce803b00140298001145e0e244bf834101b214947808a65003a152c53388af0e82476449589311266061c286850b00fa371c56c88db076610e46b78435054635842e8813b014d01f61c482f91776218c34a887f19160c6c6a083650a1a16240a181d91a721b2c3f5939680f30be43d987d1107a053c24d4053868200143a0892b176e2ffc02986170141014e00280d900020d04047874112562edc5ff893311b624a4608893115b228cc02987411256185c43f84fb0a0a28ac03c82030ade0de203cc6170e8224ac43f85050a1a1a545db8bbb17fe24c456c800b0d1a18044478827026201f41138079087e0a4a03ec50500fa2cd437d843e80a728cc06c852505ee0bec17e89cd010628ac2e78065230a013c029408f9e021d044958bbb1666023c050c389212e0be406c8525177621fc0bc8c8b0636143428582030f661b2c3f580590e8221441c48933126a236c3df8ee505660f8c1d885830ba2029a047c0d90a4a28c43a0892b12622edc43e88fb1b8e2b6435f8a33011e1acc8dd8ab8811f28c451981030d66225c18340838a2203640ca856f0aaa020c13981a30dbe05dc76285670212004a041c55501b20654139856f0a2218c439d81f501861abc21a8d0280b3073436d40338a1614348db80a921be1acc1018ca30f6618042c188810baa02aa00ec74312562eec599893311b624a46088a4d145e29942e7804f0a0a0be464583892696141c18d81db1ff618043f281bc800300cc000810f0a221ce40028277003a0f142578119221625f438791d1158a06cc224842b0abe0ce419984a9045203540418ef28067000428880050a4a0164019809280b300041a08743125230445d8800501b2043c8c280f10e72003e06c83c5067207bc7298385074a0ea400c4001800a00040ca856f0aaa01648e8875906ae068c03586df001d01660ca91d10aaa15bc06c817d04f6084427a842308860bd2017c203060d00060028001012600bc292833b067e332c18183c50e7602240f9857d006639e40d1402f80020574002809301b21494019802f1172235476780f106060f140b2903906720ccc1178351031500be29280050002024c01980850c2e057405280c701b22edc5dd8303078a40e44e68e790146383c268808900b200bc10180cd196a190202cc1cf00b210ec047806480b31a3430688d71826351c76782bf01e21f8c77d83388067021430b80d90a0a02940638009015a0644378843d087600cc48e8845108e41bc477890f159e23fc15888c7026e10e48dd8278806702b405286f1244a002430b80c705ee0bec17e86010d1a0f144408827006623bc48781371946089a019cbb711f63a6402a841c800300141a08743125624c44998dc711b600cc0008a4d00b2133c528874312562eec5db81d312ee24cc46d80d90a4a0c0c1e290391cf2383c2688a05051e4aec24d87f3110a028443f8695017a1eca05fc20318fd02860e7874312662ed4495887d0a4a1cc405f841306ba151c2ca80cd0142046a05fc743126a1efc49988db12562edc63f863d0622066a05ec203015631fa05dc60d0c1608d427982c880b329445268bbb176e074c4bb8a4f24ba0ad40548ea119460b24306403d8e8624a46088551087624d43df893311b624ac5db82ab041e071c5fb400180b200141a0803301b21d0c4948c11230a03c4282855112622b64495887d01762c8421d80bd06060f1439d8339207200f473c8615043e134443f866b14120bec37e8000817b3c04457887f0cd60bdc10f88b2817700141a0874312562edc5ff8059006603644948c11230a03c428285511266236c2928c2301760c0c1e283392072273410f80a3164210ec07b8b350d1a118205dc00501b214141a087431256308c5db8bff125230448c280f11266236c2928f0110fe0bdc17e83c50e760ce40f9863307d6180444080ab0c7a013c220405986821d0c4948c11000a0364019893311b624ac0278a67130e0364282855106b6185c21d8f0505fa0d2a019c00501b2173407e85cf01b2149418183c51a3a1cec02c803312f901665268977149e0ad402c406387321102029cb210876039407b404f839a30c2002c01701ce00141108511054a40ec094400581ce02fc0428345076a001402785d30f06253c4aa88590f7e24fc81f82ef0195013e002856f017e039c1a283b5010a098c1278543019a0b84122804f0b9a1e0c4a78859127e36bc065808900a6018a027c26317ba108c2b78543049e0654138813d253602ec3898155065a18c413680bc800b02fc073834507120ed417c808502ba024c0018ea51e7625340448863022e04f4027857d04c6093c0028271048a0b6c1a181b101f102fe1a08b4b01ce05a40ce85d306821e0c7529329047640e43a0892b176e34e450081ed017e38c45ad419d833a05a41a080e7169609242e6826317ba108c2b78543049e1e0c1d783cd00a640e42b19213001906760b482630ade150c13889e5205505a61a080e70e8624ac4948bbb169230440b48b6f22c62ccc99482c10efa3a942f48a2b00ca1414162416986821d0c49580e712522d244318263039217349c38271076a1b3a073c0170576039c81d8129010a031c110810f03aa1ce427d87350a4a00240568145045a3364592894f129a) (ReplayFast.packedGroup 6 0x15a43e193bf005601240f68089039e1c1c19f80dd11fa04847bc8158801f0214056861f00120294049815d19f635540b78b8d20e625344a981dd05d2236c00740218c6a078a007c08d0126057427e884b1eba21fc05781ba80071cfc4998bb512522d244988ad90006005c12880b7000236dc00782e501ca07240748a310b9a08cc6b784350ada03c40829406801f29bc5198e4701c9000e39f801704a200044958bb717fe03ac001854b12522d246db800f004229941a080e6804324a45a4893115b234048cf85cb225215644478d6f22d20282007c0170002003a001c001002e03ac4958bb717fe24cc46d8929169224c46e38ba904a2034c07a8781198e000c01083d70e4903d65278a650bb23d7410c400384a224a45a48db712622b646e3892b11f62edc7808bb90872331c93480210cd646ec00140eb84a224a45a48db712562edc5ff89350f7e24c456c88fb17763c045218a6f14ce09d466c8781057a1ed434e919f0b320bcc41d81dd041a430a074c01726aa03a4663822a81d303f47528a3281cf2edc5dd81d316aa172c8cf91290b5e166437387a324b5003e0078a4281cb473416a826b16fd034e00b80011482290c82f8a3a817b1afc1df40b589fe496a00cc62923a20e9421680810032442a058c5e70992163a050c3ab185902562528d0680c7077c11340578e8224ac5dd8bb70ad204c448b91bb00c6455201cc43f044e20b4447402b805602b404293bf019500ae61f8341001e24ac4988929176e2eec6e38b490056299450f8e9f03a626d4104905d08321cbc30e81c3063900ae47d86f30e4a0ba44cd85af0005008615a8a50801f003c52040158fae1104392401189fe3b8a007c015147e18641a0874119da24ac49889290416080c47d8dc71692000a002c59901ae1a32001cd0120ce1bcc26281a7007100060008005000610bc00786d71d7218a47ef82a1049a1aa44be87110f16169c008873906620ce408080d48023000c06c80050002003c36b8629085e0a84354897d1d7209347ef87110b4e1e2c0fd86ef01960cf40c98021068a0e2405e80930a0a057405282eb11d211bc5df903501da085c1f582830b1e231c46488cd10b2351c6e387bf216e0c843348c4108fa0a5c21e80d2801f029406c80c7001202b4015861f0de2032c7b18911121e24646098d4711f61efc34480110dc60394707808919ba3b6c04982b9057e35bc62080348007000400180b71d71000e002800103ca0024056822d0c3e003c1a282f9076a0cb46db8dc9129e000c423846f0c96118c097858d05c1003e04a8000800b00143bd83410002003c21780570dae18a47ef824d054207ec35487410dde25f44958931126a064c5dd8dc7106a1efc5998c8b146628541758d0b1b9608dc278822300f623d202bc001005603ac0008341000a036400780a1005610bc31a8743125624c449989351776371c56c88db0f7e2ccc02b82f90712322c18d80cd119e15f40bf8f670de22ae430f8b6508724554286808280af28c45158a1501ea1bc40278f6305f60bf402b40a194de28cc17c83890e82343c49580cd123a05d4058400f800a0d0400089d5085e003c36b8629028202847ef824d054225f43c585a700430c0c8e5400f800210bc1a0800f00421ce428883490afa02d2010c00f0002001401589d50682039c70785c10b7e1db40108303020e07c2010c1750ade1554108875905ee008414c40e7800210bc3bb8fe70a8e0e942be80c398be46b4006400f800200144ea80d906821da43b581ab0e8624a460880c30e72043c5d8918501e2003a072c42f0afa0852061cfe70afa086a058c50514a1028631486d7016216d40878e0f0c521b5c3bb838723a210c42a380cd036901ae3588b7f0d1205b48618839077d007617d84f8800b0d040008017016e3ae44ea8005076a0d045a58160800b28c451986f303d22ee413185cd02b5000600e80850c2e0014000834507120be406c80c7014a01ac19e833f0196022405c809302ba141443f8849108e2114477890f109a219456790330156490c05083b105261bf4112811708763e1c3e840a18c2e141443f88ef014101ae00e80a5000a00041a2808501b201ac05480bd8a2240e42b78269051627d44be40ab828e4a4a054c61707120be4063809302ba141443f8849108a21cc477884d159e3b9404790332486028622780a10d8a110421385690fc610f45eb40a18c2e2124426887f121e23bc83785170e561f5c24e858e80d7007405280850c2e00140008345071203640638009015a258437880cb0142144405c8089039e06542b78d1102fa0ba403581eb01da378431981d518be15142098e9911c223ac47c885f1d46324485181ae81430be4063809302ba141448e8849108e21cc42688fd1dca40cc04d408f876241da034c1fd0b31014e12a86d8803b000400280d90a4a1d741a08053145e0be41c4801d0cfe299c3a0883f125624c44948933126a2eec43186951b8e2b6460888db0f7e322c772808f0142451464b8291050e0ec40e7806906d2155c3f5907a8143185464580cd071225fc06c80a11bc203b40539157141215cc0828994814f076c11c800b0d1a0bac48487e30e4a0a5c36940a183b625fc52685cf00ca3fec11c87ab07623cd2047cee507120be44bf919d08fa143404787b30106160c1488068811f)) (q (ReplayFast.packedGroup 6 0xab4279807b098602ea033c2f7018e1bbc8c88f87043e1f5c613872512fa0022024c0d9046a03fc063809302ba02a469190d9230a34241a2808901e213cc18183c506660ce43eb8351043e032c1048236803b000c00080d9004a02140528617011a13fc0638bb716aa2eec92180b500223f5c294849b0a4e1ebc20c81bb003a1ac4004831903aa0e1c1c4834506060f144ab811902a601d412a897d0d4e2034317821f030900ce06f8399215100960018341006600940248742808708d427f85290b9e46147be8043040e08940db40499262371c06c892b16aa2c7449988db01fe3e7427f852914ce08d400589350f7e2b64494804900d219fc033400b8c42188c346800b0fc6221c6eb406981b22d5486b8a0909fe1dec43f919d05ee092c517847d078a01ec8b0849080cf24ac5aa84ff0a5202d449988db1252304443e8a4d016e173c6058f7d233a010c3c6858e8093299c5aa84ff0a5202d458e8a65115e3c049a58b651572009c797824b22a6019a012c0330682000c06c874312562d5405a84ff1266236c5dd91ef01fe3e7429487af191600840128179016500965aa84ff0a52106400880b5163a21f400e8025101222542e8812480432d5405a8b1d004100ce00083410e8624d43df893311b62ed44988ad91b8e24ac4318bbb000603643bd8973147e397c034873102f2290c0198079009207340d283990c1a08d423e83190b12020403d82031076099203cc0ff01b10126000800301b225cc3bd854d148600cc5208bbb0e6205e42858863009228a4645807d0762080c16b807909da160a024c0010006290c4b980bd084e0122034c0011cbe0d043a189350f7e24cc46d893115b2000c06c877b148601a40e681a50732183411a847d0baa467403d40698002000c1a080690e8502f624c8f8723a21bbc1534049878a0c0c3e287e32322087c665833901e2041450180d5039e047c118804880d324ac49988db148628fc06c8bb712e62eec0e98e5f10fe467417e80ff1256308c49988db1262371c5db80bd0d8a13b444b8068817b24c456c892b10fa0efc21388050c021f8c0a58bd707ea164a059c74312562d5405a8bb70166308c78282fd037611fa05bc93311b624a4608892b16aa044c52640b38e5e1d0c4958bbb16aa00440bc8c230c3602c60e180e30639026e17c84ff018e049c48d886511fa22ac05580b50135027e6f187d4810317440d4403980060364000808d09fe031c30682350382030401588c71222163c392846f013d00ae6f18c13026900965aa8fd716aa13fc2948419184621b4012402984663ea2013c87d09fe163c0128477003a2022012c4ff16aa0092010cbb700421afc5aa86190b5e1d6c43f82fd037614b418a9264804b21f429580d1211d008635e80bc8007000400b80b700060094052808d0052009c36b8629165a1dc401580e50746474427f85d3037e2bac25b877f004202242af808103da024a015c003016e009c01281c501dd009e01280290002023405280c7000619fc00b80850072009c27f877f1baa253c4a68951061602cc5d28de31a8e0b6443e8dc712be2f64297858f1f0e490c0ef80b102e20fd44cb402780560094000808d002e009c1a280ef076a2e4c1774027800602dc0134039805600940428029000202340528003002e17342e985dd0bbe08cc01c834501a603a4135812a81d3474400180b71cf5034e12981228073185c1da8db705f20e244a7894d12a2211c5d288591a8e218c6e385010a06490c4af83651f0e0adc178402b804a021430b80290002023405280c7002e024c0ae84fd1b5a10ec86c8219174a378c9218ee3093600746ea4029804a029437c8016804b02dc001802500521bbc00083410e8224d43df8929169224ac5dd8b550dae1dc4596818f070e18a400b829d03d236dc0729021146625bc1d380af05060a6c3db81c50e320434156844f225500a636b8771165a063c31486a90d4e0a6c5758070804b005c00083410e8224ac5db8bff004a00a4015803917721d042ef85dd12562d545dd80af126a1efc4948b491262371c3c08d310142019a057ca8d24b50286279912a80cf30043eb9393072e402201cc001002e0d04012802900561d044958bb717fe24a45a480e680570d040f4874112562edc5ff89350f7e24cc5da8929169224c456c8dc7177628fc7e58f8703a62f641198435177217342ee85df0ada03c40828a03039e328408f87d700ce0edc1f340298e8224ac5db8bff126a1efc4948b4912622b645218a671772185c5a38bbb16aa2edc2d787811a62193c3d1820d24b63b8c3d34025802e1be400b80011cc2000c1a0874112562edc5ff89350f7e24a45a480b714ce1ed40128ea51466009e1dd826b04a6474473d40258e1a1c2c2ef877d0b5e06940f086e6801f00a401280272285000e05b80170002000c052808d001202b4116800f0056152c050894f129a25446a388fb1b8e17bc7518d0b066e2ae444b8d6f03ba0fd401c40a182d636dc0728344805702b4049815d004233ea007c003015a005c11680090002023405280c7010a0cdc007854b0056253c4a6895112a62e946a388fb1b8e3a6435e8d6f157217bc751872508720eac060888b1076224c21390c31226037c1cc90828057000400b8003001e152c052808d015a08b40428009066e031c6db85cb233e) (ReplayFast.packedGroup 6 0x7ec2c78ab302ba0cf402581728013007431486d700060c0c1e28e7900120e941918003003a1b5c3148009078a0c0c73c8bbf008e036400080450ca600642268c2704fd0026181895702a625f401f400780060364000800b011a029427f80c7001202b4003834505f20e24013801305d2096c019887311aa006c11a90a9011e166406b80430d1a080440783188087036405680090c4a11dc976868e8067096c174838905f2031c5aa886311f620447eb836504020ec41548596804f03fc055886111a5004e001800b000e0d141c482f9015a002406c8001011a029427f80c7002621cc46a801b2152023c06e80bb01121734028815c8037036419e833f02e6022430f86f103da026a009c2f901b2031c5aa88fb016a3f5c02183b1106e3a8a003c00301b2002c05680090002023405284ff003a1dec1ad8049002621cc45c88d501fe08d400d800705d20f8403d82c104ae009c06c80ad001213fc30f92ed0d11009e397868911fa240c6f1927b0529006e1e2830301b20cec19e833f02e60ccc044916101e246140494007800e000400180d900160234052835b003a004c48788d501fe08d4024803300c202b400484ff018e189c034891b03b246ba003c00100060364005808d014a0d6c00e8013121e235407f82350c6a01240198061078a0c0c05680c70036001c7eb88ab116a23e442f861f0de20154409401b815a006c312802680c31cbc17e82fb004d00ce06c80ad0012073405a80df1eba22ac45a88f902f6162c7514027815a002427f80c70065004e31a808d009202b406c84ff16aa14ac00982e900ce0c3c013819920aa03fa013c2fb06b602b406c80c7004e1744030406782be0362030c0d909fe2d542958fd711f60d6c0568009018e1cbc18a80271022173412b8d1d02ae1bbc23b86868027036427f8b550a5614a405a88fb10fa0f14181835b015a0024063801300c217540e5808680c3189c06c806704aa09741c288371049012606c80ad0012031c1c38399072e255c08c813d04aa012446a80ff00c20364056800909fe031c30f8069908a23fc033c68905861a3a030c4ff05fa0bec18981af0a563b54120404986b6036443e88fb0026423c31385cd1f0a1a22021c38909fe2d54431887d01560d9412d826104be06e42e886e4806706bc00d803309e610547cb8de3103100ce21384df0b32202c37b814b0d0e23442c9401b815a0024063867102ae126c17186f709e61c9a009c4ff16aa14ac2948fd710fa004c7cb821c802713fc5aa887d1fae14ac33881af10120682005c00100060d043a1893311b624a4608893115b224ac5dd8b55003a18d406c8013003613fc8f790d701fe035c2948413001619fc36b86291fbe19640fd8c8b06320e1c59690250066010c0248a2b11da280408284ad0502060c0c480cf23621aa449181670121012618183c5008a3914329403380ce0c0c519400b80060d043a1892b16aa036400d84ff0a5247bc06b893311b603fc5dd8013166224c46e3801d0c6a1484005887e8037000400183410e8624ac5dd8013166224d43df893115b2371c00e863501b21d7452180330cfe18a400d883f063203340fd8fdf07fa011c5148ee50d2a10940768d970e76117422c8679233a285c74682eb113a0fa405381c1014601240994047803a0ff47ef86290dae000c18183c50e76022c0238e45051a157a023c0c5067235ac5b8401b803a18a400180d900020e1c1c4902514520c0c1e289570e76054c72280c90306006a019c00114862eec00183411662007431a80d90ef601845208e270cd610e448e8f67043e13ec2a6850d006628a41c48c8b22aa020a019c003003a0c0c1e281e68027000c1a08743126a1efc49988db125230444988ad91b8e24ac47d8bbb16aa03643bd82f70e5e1cc417c82fb002602bc8f790d7163a03fc18985290826011c01980678006007406c8001146629bc50683c50dae18a45df8fdf0282196402285a70ca60ce4024c10504fd00ce11a847d0065011e00180d906821d0c49588fb1262371c56c8929182224cc46d801323de0c4c07f8b55163a435c5dd80af05f60be449a87bf0ef6009c2e8804700660b8c37b839c808f173433f8a0d00a203f2009c00305f21cbc17b801d01b200045218a29078a011c52086d70c522efc0a08013147609fc8c280f1012e0ce419980d5047e090c1fe40478006000417c8a29078a25cc39782f7003a036437884391572015410f806b19960ce407891851476042c082873b01aa1e5c33c81fe80271e5c26684af00261bbc6468c26806b0bec17c872f164200d42c1807b0cde2ce4917806280671b9c03d8f2c804b02542fd83971ce10076012808500060364000808d014a007419d833d067e05cc04480331172235447781ed046a03fc03a8617018e024c0ae82c721b218340e0813511622b3c921806d0a3d00ce0128003003a000406c80850c2e023427f8b550a560c3c43f401d8002000c06c8025010a029404684ff0ef60074418887311722354477890f01fe08d40248047039a06941cc803307d20be42084047814a036411a80ff00ea031c03387d700e601a424d80890f8e011c0f680cb041208f203ac6c508362f4c0084073a486082c1cb8b5080d313fc0e780dd02a212ec64b820900e5019e06c8235018e1dec17c834500ce34742e683610c16))) (q (q (ReplayFast.packedGroup 6 0xf1401886ef12fa064c1ea80250e5e11f401a4005800230fc49a87bf1256218c5dd80d909fe0d0417c919d0156023c34a831b0c460012009c00118fa30fc06c800d004213fc008802b113500464988ad90002015c028804f0cca004a006c0010682001c06c800b001a31f400a801b187e0e2417c8505125600dc43f8bbb0c52007c85b81fb1e5500360008341000e002c63e801507120be4020883e80170c0c01d83c501b2273402c810f095e3914885870f00920604139804a8003005c00080a50df200fc017839b001a023400592810112014c2e685d300510036017839b00220d1400c805d0019006605286f9005e0e6c0ae8d82800300640008341002e008c3a1892b126224a4499893516aa2eec6e38b49176a1efc97f802718fa015400e80470042467c2e58dcb1a1602bc8d2844e804f0d043a18933176a24a45a4801718fa015400e8021004e467c2e591b5065615a45d140238682001c0008023035605d40c680c280470d0402e80068003000400ccc7d0086005a000c04502220d0400b806518fa00e400e8047004200643a18b4d000224ac49880a1076e0ee42ee8b55177620d42cc8569015e008a032cdbd0b9a364c0238000808b005c0228c7d008501161a080170e8224ac4948b79169201141819161075e1e0460b8046808b36340224063805e0abc05680091181018617c83908047008c173842680bf12942fd405d8ade053202cc5350075012e14280708087010c02e403781b2006c01b85050c3e004a020c0cd02e9002e005808c801b0c0c0178511001a2efc2e98316802300bc802894d00bd003618185111b561c24315810b001a03ca007c4c501b61a62001c007010a018406c802f014a2a744a288db1286371c4a08ba512761b0c06380030a4a003c1cd90bb04060104056800900223a6465189a10a1a142c300868d0fca220404080590c1e13cc20e40418056029433f80d9005e2a7449d887b10c2250c6e389411a8e2e9436180c70c2e091c8a8851700c60d140258041093a0fbc434835c80972f1c1e387590516012a031c2f91cba1ecc342840080c3001c01f405f805e40141da8ea510e640f40704001800201ba02ec00102c5016e000805e8077000401d4031800200c202bc00110e1015600083fe80a7000409c405180022afa027c001260d012e000812c80930004717404780023d32022c0011dbd010e000926c807f000408e403d80024e1201cc001131d00de0008a72805f000404e402b800200da013c001142100860008a46803b000453c401b8002295200cc001144900560008a36800f00048ed8001002a036400185250c2e1d044958931125224cc5db8b791b8e304446d8bff003229e4921801b006e226c234804f00ca14142e7843b10fe00f417e8f87000d006e000874112562edc53c924317fe24c46e388fb10fa185c94a927d14e60ac40178cec80331d044958bb717fe005492980d90e8224ac5bc861712622b6400c875f153a4dfc3b18197070e294418182a70dde25f42469190802b00043a0892b176e2ffc49a87bf12522d244988ad91b8e005c00186170d3a46cc8cf85690b062ce400d8f4d14f22ee47c3866b002a17349368057073236f40318f471339006e5bc811480331b345484013800224a49a5807e800700040018085023a0294000809d011a185c36190910ebe25045d28de3173609f406c914b011900460a280091235003e1cf820b2175000e00081d10002476c00783410005003e00081ad125624a44998b4911b60d040008a79131e003c06c80e7002d003e2d7887d17762d545db84ff23de02d40108011046a3e74616838f04fa10646e890b70ce20e3440488950249002e00081e5013a057403b809280071d0c4958b5517762de4856800b176e003c001400b8e5e1cb430e861b1dc602c2004c00105f20cba003c05d077e221c300841d017d000e3a2892b0b5e1cfc4958b79215a2edc32b91bf077e1d6c78282fd03764c8c63f40018002002c046801d0c6a000c06c875d014a001c36b862900120d1417c8389002620c443988b911aa243c00c803905220a2400d833b067a0cfc0b9808903da024c0ae860d03820f6401591d680370ba406c8235068a009c1c482f909fe42a404783e107d2054455980d7075e022442a909b003500e600580a50eba0004001801d0c6a001c36b86290012004c43988b911aa243c00c80d9011a20c41a2803f067a0cfc0b9808903da002c001800101b20234052800700120d14009883110e622e446a875d003a18d436b8629121e006401f833f01120cf40b9833b0506016c049815d02ca00e201fc2e9046a009c1c482f909fe42a404783e107d2037406b83af0112006c12c8201101e2aca00dc2e9018e055c1f580ed0036024c08291610672032c10f8205046d006e27f87c11a11006606c808d068a006c1c482f90cfe029427f80c7003217ec27984a5093e468c684860b0a5207040e780930b9a22ac044889b020a218443d8593027a033c35480530f31006604683450036009c05280c7007e0064227861307be1caa01fc02707120be427f80c72152023c06e844f017602246fd815d006707b4065401b8712073405a80df0286027a00cc8970149004e001800b000e00241a2838901b2007436b8001011a13fc5aa8bbb10fa14a486b8413011223b47ef846f0952) (ReplayFast.packedGroup 4 0x2c002800701260294017839b00020364001808d182e25044a189471bc6351c6e387bf18e602240068345078a0c0c01886ef12fa355c77881930202003c199829f22320d4431181c301960bac14b400f9aae1cbc17d82fd08fa19a421e8156801b000406c8005005e001c0498c171282378c63989470f7e24ec4308c130a0a02941cd80c705f20184055808f053e035c3108623027e1eac34685e10fe240c2005c00101b2001400380930a0a018a004c02f0df61f8c0ab883b0292421c803400380020364002800701261414052802f0736000c00580fb00c60d1402d8941128624ec4a382f908de371c430887b0f7e10bc42380ab1816023c47686210c460524358800f02ad001e002802f00020364003808d182e250c6e389411bc60294015889b21ae0abc05680891ec600ca003c0050002001c19e833f019602e40444007800a00bc1cd80010056000c44d800900824462002c00101b20d040038635001a31f401c801d004230fc27f892b126224a45aa8dc71822004433f8629003e004c00d8b21016a00141c38389072e00541e2830300623914377897d009a064c01e805f07a9001663e801d000230fc4958b5501b200340108013016a006c4948c11164213fc0088341000e19fc49a87bf12622b646e38bbb007218d43bd8005002a)) (q (ReplayFast.packedGroup 2 0x23414f8c170c42188c4a0893b1bc6216443080ab00123f5c01780a5200a243c77886230c42031c30082391fa20efc3648897199e13bc0ab400985f21bf437d80091fa6055a006c3c506060ccc018810112f9001e002800100060cfc044833d0196036400380930a0a0294017834505f2026401680848007) (ReplayFast.packedGroup 1 0x20014005800306760cf419f8089001a0d1417c867f014a00bc1cd80d9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2306288 : (runProg 6 (evenMask 217) (s2306288,get4 s2306288 0) p2306288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h115 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2306288 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z850 26),Z4018,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1673 65),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3632,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4167,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1880,Z2703⟩,⟨⟨(R u91 Z506 91),Z3808,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2815⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R u100 Z2269 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u51 Z902 51),(R Z4044 u120 120),(R u51 Z902 51),(R u51 Z902 51)⟩,(R u100 Z1720 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3690,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2739⟩,⟨⟨(R Z553 u44 44),Z3839,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2109 121),Z2875⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1500 26),Z2311,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4118,Z981,Z981⟩,(R u100 Z1773 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3724,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2762⟩,⟨⟨Z584,Z3876,Z584,Z584⟩,(R u32 (R u26 Z1388 26) 32),(R Z2164 u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,(R Z3972 u120 120),Z739,Z739⟩,(R u91 Z1571 91),Z2374,Z3341⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3589,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4138,Z1022,Z1022⟩,(R u100 Z1845 100),(R Z2593 u122 122)⟩,⟨⟨Z443,Z3775,Z443,Z443⟩,Z1170,(R u71 Z2000 71),Z2796⟩,⟨⟨Z622,Z3900,Z622,Z622⟩,Z1434,Z2209,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),Z3996,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1609 32) u64 64),Z2393,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z860 26),Z4025,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1681 65),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1886,(R Z2722 u61 61)⟩,⟨⟨Z513,Z3817,Z513,Z513⟩,(R u121 Z1260 121),(R u57 Z2080 57),Z2821⟩,⟨⟨(R u70 Z674 70),(R Z3932 u120 120),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2289,Z3245⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z926 91),Z4079,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1727,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z376 1),Z3706,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨Z561,Z3858,Z561,Z561⟩,(R u91 Z1354 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z709,Z3952,Z709,Z709⟩,(R (R Z1529 u90 90) u96 96),Z2320,Z3320⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3539,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z995,Z4122,Z995,Z995⟩,(R Z1798 u115 115),Z2570⟩,⟨⟨(R u65 Z412 65),Z3738,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2767⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,(R u32 Z1392 32),(R Z2169 u122 122),Z3095⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1576,(R Z2379 u112 112),Z3359⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3606,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z4150,Z1034,Z1034⟩,(R u100 Z1849 100),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z468 u90 90),Z3782,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u32 Z1178 32),Z2005,(R Z2802 u120 120)⟩,⟨⟨(R Z631 u69 69),Z3904,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1453 u61 61),(R Z2220 u123 123),Z3198⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),Z2398,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4030,Z875,Z875⟩,Z1687,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,(R u6 Z1076 6),Z1895,(R Z2726 u61 61)⟩,⟨⟨Z527,Z3828,Z527,Z527⟩,(R u26 Z1274 26),(R u121 Z2093 121),Z2847⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,(R u26 Z1488 26),(R (R Z2299 u46 46) u61 61),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4085,Z951,Z951⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z383 1),Z3712,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2753⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,(R (R u91 Z1370 91) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1536 32),(R Z2327 u125 125),Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,(R Z4128 u120 120),Z1002,Z1002⟩,(R u100 Z1833 100),Z2579⟩,⟨⟨Z425,Z3756,Z425,Z425⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2777⟩,⟨⟨(R Z606 u5 5),Z3884,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1409 91),(R (R Z2191 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3980,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1588 32),(R u48 Z2384 48),Z3376⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3614,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,Z1853,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,(R (R Z1213 u96 96) u120 120),(R u48 Z2019 48),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z638 6),Z3912,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2252,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),(R Z4008 u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1649 1),Z2419,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3479,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u90 90),Z4038,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1701,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),Z1905,Z2732⟩,⟨⟨(R Z549 u44 44),Z3832,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R u26 Z1291 26) u58 58),(R u121 Z2102 121),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2304,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),Z4089,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u51 Z1758 51),Z2551⟩,⟨⟨(R u65 Z396 65),Z3718,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u70 Z1950 70),Z2757⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,(R (R u91 Z1374 91) u123 123),Z2150,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z729 71),Z3966,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1544 32),Z2362,Z3333⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3566,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1009,Z4133,Z1009,Z1009⟩,(R u100 Z1839 100),(R Z2588 u122 122)⟩,⟨⟨(R u26 Z433 26),Z3761,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1158,(R u71 Z1993 71),Z2785⟩,⟨⟨Z613,Z3896,Z613,Z613⟩,(R (R Z1427 u90 90) u96 96),(R Z2196 u59 59),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1593 32),(R u48 Z2388 48),Z3384⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3619,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),(R Z4163 u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1874 u5 5),(R u100 Z2689 100)⟩,⟨⟨(R Z495 u27 27),Z3801,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2061 u112 112) u120 120),(R u51 Z2811 51)⟩,⟨⟨(R u6 Z650 6),Z3920,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2259,(R Z3210 u122 122)⟩,⟨⟨Z840,Z4012,Z840,Z840⟩,(R u1 Z1656 1),Z2424,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z854 26),Z4021,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1675 65),(R Z2431 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3633,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1881,Z2706⟩,⟨⟨Z507,Z3809,Z507,Z507⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2074 57),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),(R Z2272 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z905 51),Z4045,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u100 Z1721 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z368,Z3696,Z368,Z368⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2742⟩,⟨⟨Z555,Z3840,Z555,Z555⟩,(R u91 Z1349 91),Z2112,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2313,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3528,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R Z4119 u120 120),Z986,Z986⟩,(R u100 Z1774 100),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z408 65),Z3733,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1132,(R u7 Z1965 7),Z2764⟩,⟨⟨Z590,Z3877,Z590,Z590⟩,(R u26 Z1389 26),(R Z2166 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1572 91),(R Z2376 u112 112),Z3351⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3591,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4139,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1846 100),(R u51 Z2606 51)⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u32 Z1172 32),(R u71 Z2002 71),Z2797⟩,⟨⟨Z625,Z3901,Z625,Z625⟩,Z1449,Z2214,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3997,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),Z2394,Z3410⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z863 26),Z4027,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u65 Z1682 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1889,Z2723⟩,⟨⟨(R u91 Z516 91),Z3823,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2291,Z3246⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),Z4080,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1730 100),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z377 1),Z3707,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z563,Z3859,Z563,Z563⟩,(R u91 Z1360 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1530 u90 90) u96 96),(R Z2323 u125 125),Z3321⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3540,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,Z4123,Z998,Z998⟩,(R u100 Z1827 100),Z2571⟩,⟨⟨Z417,Z3739,Z417,Z417⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2768⟩,⟨⟨(R Z601 u5 5),Z3881,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1393 32),Z2170,Z3096⟩,⟨⟨(R u48 Z752 48),Z3977,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u91 Z1578 91),(R Z2381 u112 112),Z3372⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3610,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,(R u100 Z1850 100),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z471 u90 90),Z3783,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u32 Z1181 32),Z2011,(R Z2803 u120 120)⟩,⟨⟨(R Z632 u69 69),Z3905,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1454 u61 61),(R Z2221 u123 123),Z3199⟩,⟨⟨(R u65 Z826 65),Z4005,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,Z2399,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z4031,Z878,Z878⟩,Z1693,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2727⟩,⟨⟨Z528,Z3829,Z528,Z528⟩,(R u26 Z1275 26),(R u121 Z2096 121),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1490,(R (R Z2301 u46 46) u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z952,(R Z4086 u120 120),Z952,Z952⟩,Z1744,(R Z2537 u115 115)⟩,⟨⟨(R u1 Z385 1),Z3713,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2754⟩,⟨⟨Z575,Z3863,Z575,Z575⟩,(R (R u91 Z1371 91) u123 123),Z2145,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1537 32),(R Z2328 u125 125),Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3548,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4129,Z1003,Z1003⟩,(R u100 Z1834 100),Z2580⟩,⟨⟨(R u26 Z427 26),Z3758,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2778⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,(R u91 Z1410 91),(R (R Z2193 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3981,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1589 32),(R u48 Z2385 48),Z3378⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3615,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,Z1860,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,(R (R Z1214 u96 96) u120 120),(R u48 Z2025 48),Z2808⟩,⟨⟨(R u6 Z641 6),Z3917,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2253,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4009,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1650 1),Z2420,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3483,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z896 u90 90),Z4039,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3672,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2733⟩,⟨⟨(R Z550 u44 44),Z3833,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u26 Z1292 26) u58 58),(R u121 Z2104 121),Z2862⟩,⟨⟨(R u7 Z695 7),Z3941,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2306,Z3291⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z4113,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u51 Z1760 51),Z2560⟩,⟨⟨(R u65 Z399 65),Z3719,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u70 Z1951 70),Z2758⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,Z1375,Z2154,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2363,Z3335⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3568,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4135,Z1013,Z1013⟩,(R u100 Z1840 100),(R Z2589 u122 122)⟩,⟨⟨Z434,Z3762,Z434,Z434⟩,Z1163,(R u71 Z1994 71),Z2786⟩,⟨⟨Z616,Z3897,Z616,Z616⟩,Z1428,Z2200,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1595 32),(R u48 Z2389 48),Z3385⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3620,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z4164 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1875 u5 5),(R u100 Z2693 100)⟩,⟨⟨(R Z500 u27 27),Z3803,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 (R u26 Z1225 26) 57),Z2064,(R u51 Z2812 51)⟩,⟨⟨(R Z656 u46 46),Z3921,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1471,(R u100 Z2263 100),Z3211⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,(R u1 Z1659 1),Z2425,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z856 26),Z4022,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1676 65),(R Z2432 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3635,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1060 6),Z1883,Z2713⟩,⟨⟨(R u91 Z510 91),Z3810,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2076 57),(R u51 Z2818 51)⟩,⟨⟨(R u70 Z670 70),Z3930,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2276,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z911 51),Z4046,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u100 Z1722 100),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z370 1),Z3699,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2745⟩,⟨⟨Z556,Z3841,Z556,Z556⟩,(R u91 Z1351 91),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,Z2315,Z3318⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,⟨Z988,Z4120,Z988,Z988⟩,(R u100 Z1777 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3735,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2765⟩,⟨⟨Z593,Z3878,Z593,Z593⟩,(R u26 Z1390 26),(R Z2167 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u91 Z1573 91),(R Z2377 u112 112),Z3352⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3593,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1847 100),(R u51 Z2610 51)⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u32 Z1174 32),(R u71 Z2003 71),(R Z2800 u120 120)⟩,⟨⟨(R Z627 u69 69),Z3902,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R Z2217 u123 123),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z814,Z3998,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2395,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,(R Z4028 u120 120),Z868,Z868⟩,(R u65 Z1684 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3645,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1890,(R Z2724 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3826,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u26 Z1271 26),(R u57 Z2083 57),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1486 26),Z2294,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3506,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z935 91),Z4081,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1731 100),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨Z567,Z3860,Z567,Z567⟩,(R u91 Z1362 91),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1533 u90 90) u96 96),(R Z2325 u125 125),Z3322⟩⟩,⟨⟨⟨Z188,Z3543,Z188,Z188⟩,⟨Z1000,Z4125,Z1000,Z1000⟩,(R u100 Z1828 100),Z2573⟩,⟨⟨Z421,Z3741,Z421,Z421⟩,(R u71 Z1148 71),(R u7 Z1974 7),Z2770⟩,⟨⟨(R Z602 u5 5),Z3882,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1394 32),Z2181,Z3097⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3978,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u91 Z1579 91),Z2382,Z3373⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3611,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4152,Z1037,Z1037⟩,(R u100 Z1851 100),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R Z472 u90 90),Z3784,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1186,(R u48 Z2013 48),(R Z2805 u120 120)⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,Z1456,(R Z2222 u123 123),Z3200⟩,⟨⟨(R u65 Z828 65),Z4006,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),Z2401,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4034,Z884,Z884⟩,Z1698,Z2488⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1079,(R Z1901 u69 69),Z2729⟩,⟨⟨Z529,Z3830,Z529,Z529⟩,(R u26 Z1277 26),(R u121 Z2098 121),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,(R Z2302 u61 61),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z4087,Z953,Z953⟩,Z1746,Z2541⟩,⟨⟨(R u1 Z386 1),Z3715,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2755⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,(R (R u91 Z1372 91) u123 123),Z2147,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1538 32),Z2360,Z3328⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3563,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z4130,Z1004,Z1004⟩,(R u100 Z1835 100),Z2583⟩,⟨⟨Z428,Z3759,Z428,Z428⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2779⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,(R u91 Z1411 91),(R (R Z2194 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,(R u32 Z1590 32),(R u48 Z2386 48),Z3380⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3616,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,Z1866,(R u100 Z2687 100)⟩,⟨⟨Z481,Z3791,Z481,Z481⟩,(R (R Z1215 u96 96) u120 120),(R Z2034 u36 36),Z2809⟩,⟨⟨(R u6 Z644 6),Z3918,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,(R u100 Z2257 100),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4010,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1653 1),Z2421,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u90 90),Z4041,(R Z897 u90 90),(R Z897 u90 90)⟩,(R Z1715 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3674,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2736⟩,⟨⟨(R Z551 u44 44),Z3835,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u26 Z1293 26) u58 58),(R u121 Z2106 121),Z2863⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1497 32),Z2307,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z4114,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u51 Z1763 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z402 65),Z3721,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),Z1952,Z2759⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R u32 (R u26 Z1386 26) 32),Z2156,Z3052⟩,⟨⟨(R u71 Z732 71),Z3970,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2365,Z3337⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3569,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1017,(R Z4136 u120 120),Z1017,Z1017⟩,(R u100 Z1841 100),(R Z2591 u122 122)⟩,⟨⟨(R u26 Z437 26),Z3763,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1164,(R u71 Z1997 71),Z2787⟩,⟨⟨Z618,Z3898,Z618,Z618⟩,Z1430,Z2203,Z3158⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1599 32),(R u48 Z2390 48),Z3386⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3625,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4165,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1876 u5 5),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u91 Z503 91),Z3805,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 (R u26 Z1226 26) 57),(R u57 Z2067 57),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R u100 Z2264 100),Z3231⟩,⟨⟨(R u26 Z847 26),Z4014,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1661,Z2427,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4023,Z858,Z858⟩,(R u65 Z1679 65),(R Z2433 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1884,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z512 91),Z3816,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2078 57),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z673 70),(R Z3931 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2287,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z4047,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z373 1),Z3701,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R Z1926 u46 46),(R Z2747 u125 125)⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,(R u91 Z1353 91),Z2126,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1528 u90 90) u96 96),Z2317,Z3319⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3534,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z992,Z4121,Z992,Z992⟩,Z1783,Z2568⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2766⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R u26 Z1391 26),(R Z2168 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3975,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1575,(R Z2378 u112 112),Z3353⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3596,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,(R Z4149 u120 120),Z1032,Z1032⟩,(R u100 Z1848 100),(R u51 Z2613 51)⟩,⟨⟨Z460,Z3780,Z460,Z460⟩,Z1176,(R u71 Z2004 71),(R Z2801 u120 120)⟩,⟨⟨(R Z628 u69 69),Z3903,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R Z2219 u123 123),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),Z2396,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4029,Z872,Z872⟩,(R u65 Z1685 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3651,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),Z1892,(R Z2725 u61 61)⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,(R u26 Z1272 26),Z2086,Z2846⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1487 26),(R (R Z2297 u46 46) u61 61),Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z947 u115 115),Z4083,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u100 Z1733 100),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z382 1),Z3710,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,(R u91 Z1365 91),(R (R Z2142 u46 46) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R Z2326 u125 125),Z3323⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4127,Z1001,Z1001⟩,(R u100 Z1829 100),Z2577⟩,⟨⟨(R u26 Z424 26),Z3754,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2771⟩,⟨⟨(R Z604 u5 5),Z3883,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1395,Z2188,Z3098⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3979,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1584 u96 96),(R u48 Z2383 48),Z3375⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,(R Z4158 u120 120),Z1039,Z1039⟩,Z1852,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z473 u90 90),Z3786,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1190,Z2014,Z2806⟩,⟨⟨(R u6 Z635 6),Z3911,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R u100 Z2251 100),Z3204⟩,⟨⟨(R u65 Z830 65),(R Z4007 u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),Z2408,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u90 90),Z4037,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1699,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3666,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),(R Z1902 u69 69),Z2730⟩,⟨⟨Z530,Z3831,Z530,Z530⟩,(R u26 Z1283 26),(R u121 Z2100 121),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u7 Z691 7),Z3939,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2303,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z4088,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1757,Z2548⟩,⟨⟨Z391,Z3716,Z391,Z391⟩,(R u7 Z1122 7),(R u70 Z1949 70),Z2756⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,(R (R u91 Z1373 91) u123 123),Z2148,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z727 71),Z3965,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1543 32),Z2361,Z3331⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3564,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1008,Z4131,Z1008,Z1008⟩,(R u100 Z1837 100),Z2586⟩,⟨⟨(R u26 Z431 26),Z3760,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2784⟩,⟨⟨Z612,Z3895,Z612,Z612⟩,Z1421,(R (R Z2195 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1592 32),(R u48 Z2387 48),Z3382⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3617,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,(R Z4162 u120 120),Z1048,Z1048⟩,Z1869,Z2688⟩,⟨⟨Z487,Z3792,Z487,Z487⟩,Z1216,(R u100 Z2038 100),Z2810⟩,⟨⟨(R u6 Z647 6),Z3919,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,(R u100 Z2258 100),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z837 65),Z4011,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1655 1),Z2422,Z3430⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4043,Z898,Z898⟩,(R Z1716 u36 36),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3689,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2738⟩,⟨⟨(R Z552 u44 44),Z3837,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2107 121),Z2869⟩,⟨⟨(R u7 Z700 7),Z3943,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1499 26),Z2309,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3522,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4116,Z979,Z979⟩,(R Z1768 u36 36),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z403 65),Z3722,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1129 7),Z1958,Z2760⟩,⟨⟨Z583,Z3875,Z583,Z583⟩,(R u32 (R u26 Z1387 26) 32),Z2161,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,(R Z3971 u120 120),Z735,Z735⟩,(R Z1560 u27 27),Z2372,Z3339⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,(R u100 Z1843 100),(R Z2592 u122 122)⟩,⟨⟨(R u26 Z440 26),Z3764,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u32 Z1168 32),(R u71 Z1999 71),Z2788⟩,⟨⟨Z619,Z3899,Z619,Z619⟩,Z1431,Z2205,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1604 32),(R u48 Z2392 48),Z3388⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3629,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4166,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1879,Z2700⟩,⟨⟨Z504,Z3806,Z504,Z504⟩,(R u57 Z1234 57),(R u57 Z2070 57),Z2814⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,(R u65 Z1670 65),(R Z2429 u112 112),Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2306288 ok2306288)
