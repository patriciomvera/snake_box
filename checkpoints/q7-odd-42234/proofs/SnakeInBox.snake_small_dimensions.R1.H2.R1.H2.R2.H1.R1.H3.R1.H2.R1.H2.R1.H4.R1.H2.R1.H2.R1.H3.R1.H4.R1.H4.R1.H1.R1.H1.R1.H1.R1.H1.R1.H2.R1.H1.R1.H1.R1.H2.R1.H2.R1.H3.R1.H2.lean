import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2472388 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 15435874321) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913244) (lf 6376087583)) (node (node (lf 385041) (lf 3227955) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 131955623329876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 129757540286628)) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695672361) (lf 14966972615) (lf 132507057873101)) (node (node (lf 85837127663781805736280084) (lf 12483338298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3825541145) (lf 1794139) (lf 9445818463007429755056))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 11611218085) (lf 123155503644696) (lf 11611218085) (lf 11611218085)) (lf 4228358177) (lf 1585320401457348640)) (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 136354877866086) (lf 3288703019) (lf 3288703019)) (lf 129206375243971) (lf 1071984270166999206)) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (lf 11289668610479358230546) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 4228112411) (lf 16644087928) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 999920078253801626) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3391773) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 138549740404776) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 9445746397716005191840)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 7315529805) (lf 61030211084363)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 1531274456545771540) (lf 132507192090831)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 68725987057741) (lf 139104127525053))) (node (node (node (lf 630789) (lf 3309863) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 128655343566906) (lf 101716168335525) (lf 101716168335525)) (lf 14295867589) (lf 15504007363)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 12819259559) (lf 14899937478) (lf 1657386792662171728)) (node (node (lf 1335331) (lf 10200743953) (lf 1335331) (lf 1335331)) (lf 4094074909) (lf 123709890928797) (lf 141303956250849)))) (node (node (node (node (lf 548871) (lf 3211529) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 16107044881) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 123710025195679)) (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142137864) (lf 1612349146651181126)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1712209) (lf 15906726061)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 52232909905995) (lf 203416228479026))) (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 1441185969646010416) (lf 123710025212121)) (node (node (lf 270353) (lf 3522881) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 138554169589866) (lf 3288703013) (lf 3288703013)) (lf 129207314800843) (lf 16175145191)) (node (node (lf 10330428896601853558792) (lf 3375473) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170899) (lf 6107603027) (lf 62129856897071)) (node (node (lf 6375858207) (lf 1105937) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 53332555817045) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 1859683)) (node (node (lf 10134659219) (lf 3539273) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14027432139) (lf 61030076801067)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 121510599237829) (lf 131407411994831)) (node (node (lf 2214830105) (lf 15033171975) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 105180088500219139439820828) (lf 139104060407996))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 14227767368) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 15906709731)) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 6375989323) (lf 68727060930667)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128038) (lf 14899789974) (lf 1657386792527724592)) (node (node (lf 6644080675) (lf 12080021521) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 139103053717661) (lf 141303889133792)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 16912449553) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 516127) (lf 14967070879)) (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 138553095848026) (lf 102816082649251) (lf 102816082649251)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (lf 797232803100295312) (lf 53331750395977) (lf 16175177933)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 16711622825) (lf 12765561280206010400794) (lf 3080313))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 11274879016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1441184869865881632) (lf 141302345490649)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (lf 7315234853) (lf 1053962173398221003) (lf 132506789404841)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 6107586579) (lf 61030076833871)) (node (node (lf 14966595743) (lf 11274616839) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 51133398294605) (lf 208915598770268))) (node (node (node (lf 79791760605864921497911300) (lf 3457315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 131953475846196) (lf 26940786663433) (lf 26940786663433)) (lf 46734143692867) (lf 7181459523)) (node (node (lf 12013723795) (lf 3178833) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 10404369013426501148690) (lf 3187075) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996881045) (lf 120960776315028) (lf 8855513644349823500462)) (node (node (lf 87046200935750735069642768) (lf 15704342535) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124061) (lf 123709890977949) (lf 901182))) (node (node (node (lf 1286277) (lf 3195179) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 15704342600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503777987) (lf 15235326117)) (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 7449862223) (lf 68726792478765)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 104465551376534) (lf 16711950553) (lf 141303419347177)) (node (node (lf 3422904355) (lf 589841) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 53332690051105)) (node (node (lf 1433735) (lf 3178813) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 113813212455107) (lf 131407143526599)) (node (node (lf 1237139) (lf 3391851) (lf 1237139) (lf 1237139)) (lf 3557187619) (lf 101553310987325458780586000) (lf 16980484301)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 122610245001371) (lf 25233924152))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 126455112319016) (lf 11745435815) (lf 11745435815)) (lf 5570601027) (lf 123709890961617)) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 6241755211) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 51132995624981) (lf 7449927759)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 116560715481146) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953868503918561476612) (lf 1925347)) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 15906480325) (lf 131407411962027)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 14967054535) (lf 1974385)) (node (node (lf 725166411895472272) (lf 16643981319) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860085) (lf 139103053766861) (lf 7382745150))) (node (node (node (lf 1679517) (lf 3522861) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 15906414757)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 16040730831) (lf 13429788191944845393964)) (node (node (lf 6241394717) (lf 11275378728) (lf 6241394717) (lf 6241394717)) (lf 8120639541) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 6510338139) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 15436226662) (lf 12013887651) (lf 12013887651)) (lf 1135011022429847708) (lf 12913153249393756454942)) (node (node (lf 647185) (lf 3277107) (lf 647185) (lf 647185)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101424440460528091144) (lf 129757942939812)) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7583703085) (lf 16040714439) (lf 132507057873069)) (node (node (lf 10805813403) (lf 589829) (lf 10805813403) (lf 10805813403)) (lf 8120639529) (lf 52233044189259) (lf 811091))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 12148088997) (lf 126454038577176) (lf 12148088997) (lf 12148088997)) (lf 4228325409) (lf 12986944728738600452128)) (node (node (lf 927837191354318982) (lf 3440961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 1044962122311188646)) (node (node (lf 31338296188949) (lf 3342701) (lf 31338296188949) (lf 31338296188949)) (lf 1482931) (lf 1008921229322190992) (lf 7584211051)) (node (node (lf 6375596059) (lf 16912449541) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 120960977551514) (lf 140754200363224))) (node (node (node (lf 1122439) (lf 3440925) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (lf 13624713411) (lf 9445746397716005126304)) (node (node (lf 3422740499) (lf 3424585) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 6241755205) (lf 61030211084331)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 132507192090799)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 855787295844221082) (lf 68725987057693) (lf 140754468831452))) (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 15504007331)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 12819259543) (lf 14899937430) (lf 1657386792662171696)) (node (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 8389107765) (lf 139103322218701) (lf 141304157634800)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 16107315312) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 15101321423)) (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 1663051) (lf 1612349146651181094)) (node (node (lf 1252017190627065862) (lf 3359079) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 132503030849709) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 138548666662936) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969646010400) (lf 123710025212113)) (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 129207314768067) (lf 16712016103)) (node (node (lf 10330428900450345598984) (lf 3408241) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1532083) (lf 5704933443) (lf 7584211023)) (node (node (lf 10805829787) (lf 1187975) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 53332555817037) (lf 1153058409375531192))) (node (node (node (lf 40134926082057) (lf 3277089) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 123157382692916) (lf 26940786663461) (lf 26940786663461)) (lf 1017924579749298371) (lf 7181492323)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 119311307415701) (lf 131407411994799)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 123709890978005) (lf 1153060608667254972))) (node (node (node (lf 1286289) (lf 3506473) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 14630469704) (lf 128105521160357) (lf 128105521160357)) (lf 12027628456416746422278) (lf 15638225093)) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226795) (lf 7449731147) (lf 62129722712141)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 104465954128022) (lf 15101272277) (lf 141303419363565)) (node (node (lf 2886000675) (lf 12080783412) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878276) (lf 16912621692) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4228341807) (lf 1008928926708908190)) (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 126458870415456) (lf 129204361715875) (lf 129204361715875)) (lf 58829979607107) (lf 128108608643271)) (node (node (lf 10671562903) (lf 3506535) (lf 10671562903) (lf 10671562903)) (lf 1080961229026328720) (lf 62127843418185) (lf 16175177901)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 16711622809) (lf 122610379350219) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3473689) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 123710025179297)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 7315365933) (lf 1679437) (lf 136904835915945)) (node (node (lf 119307280507029) (lf 3506545) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 12470404363979179180050) (lf 61030076833839)) (node (node (lf 10671579287) (lf 11275395112) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 68725718605909) (lf 208915598770236))) (node (node (node (lf 684626317392527492) (lf 3178789) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 46734412128323) (lf 7181459491)) (node (node (lf 12013756563) (lf 3211601) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 118761551593620) (lf 1080995317913600174)) (node (node (lf 123705863954589) (lf 15704580202) (lf 123705863954589) (lf 123705863954589)) (lf 8389107771) (lf 121510733455565) (lf 770110))) (node (node (node (lf 1417349) (lf 3244331) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 16107044936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15503843527) (lf 15906709701)) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 14027448523) (lf 68727060930637)) (node (node (lf 6241361947) (lf 10200743941) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 15101272217) (lf 141303419347121)) (node (node (lf 6644129827) (lf 1187912) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 10201137176) (lf 11611185315) (lf 11611185315)) (lf 105015844126878) (lf 53332689952801)) (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416455883) (lf 127008828350631)) (node (node (lf 1302679) (lf 3441003) (lf 1302679) (lf 1302679)) (lf 3557187603) (lf 101553901283135817486237712) (lf 16980484269)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 122060556427466) (lf 141303956185305))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 141302345474265)) (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 7315497035) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 46734814781461) (lf 7449927727)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 53332555767885) (lf 141304224653533))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 119859250413626) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111747289283) (lf 1859779)) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 15906611405) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 14967054487) (lf 62129856946257)) (node (node (lf 1008894837821505680) (lf 16644104312) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570860077) (lf 139103053766813) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453641) (lf 129757943185604)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 13893198023) (lf 13429788193594314162220)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 136903762026649) (lf 8892402629997261095088)) (node (node (lf 12013838499) (lf 14630920282) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 6510338127) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 15704342545) (lf 15235113123) (lf 15235113123)) (lf 1135011022027194524) (lf 15101321435)) (node (node (lf 253959) (lf 3375413) (lf 253959) (lf 253959)) (node (lf 10994736881380318601250) (lf 138552693194836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1477220814650114056) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703081) (lf 16040845519) (lf 16980484331)) (node (node (lf 10537361557) (lf 1089608) (lf 10537361557) (lf 10537361557)) (lf 8120639513) (lf 52233044189211) (lf 811059))) (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148121765) (lf 128653061865496) (lf 12148121765) (lf 12148121765)) (lf 4228259873) (lf 1585320401457250336)) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 131957099724906) (lf 4094009387) (lf 4094009387)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12550840499) (lf 1080978823360118928) (lf 7584211047)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 122060489179290) (lf 140754200363192))) (node (node (node (lf 1237127) (lf 3522845) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 12080185396) (lf 15503581351) (lf 15503581351)) (lf 15235326147) (lf 9445746397715736690848)) (node (node (lf 5570224147) (lf 3457353) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 7315497029) (lf 59930565173323)) (node (node (lf 32437539397651) (lf 3408249) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608667668) (lf 12544200348022960848916) (lf 132507192058063)) (node (node (lf 53328528793625) (lf 14630469639) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 68725718556749) (lf 140754468831420))) (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 136351925076026) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 15772442819)) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 12013854871) (lf 14497136790) (lf 13577312605488510795824)) (node (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 139103322218653) (lf 141304157634784)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 516155) (lf 15101321375)) (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 131956025983066) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 1612345298024710182)) (node (node (lf 10268893331) (lf 3408231) (lf 10268893331) (lf 10268893331)) (lf 132503030849705) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 12765570287955625001034) (lf 1851570))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 98967321215016) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969645944864) (lf 141302345490653)) (node (node (lf 663569) (lf 3457347) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 981897982156300482) (lf 15638257833)) (node (node (lf 10330428900450345582600) (lf 3441009) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1466531) (lf 5704933395) (lf 7584210991)) (node (node (lf 10805829783) (lf 10200743943) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3326241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 6913024067)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 121510330671253) (lf 1080995317913796814)) (node (node (lf 6509830173) (lf 15435874311) (lf 6509830173) (lf 6509830173)) (lf 4094124085) (lf 123709890977997) (lf 7449862207))) (node (node (node (lf 1417361) (lf 3522857) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 15033172040) (lf 128104447385737) (lf 128104447385737)) (lf 12027736546106338197510) (lf 15638225061)) (node (node (lf 86321931657363) (lf 3244381) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 6375989319) (lf 62129722712109)) (node (node (lf 2214830107) (lf 1187845) (lf 2214830107) (lf 2214830107)) (lf 101167016493206) (lf 16711885013) (lf 141303419363561)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 1843297)) (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 1253527) (lf 3539303) (lf 1253527) (lf 1253527)) (lf 1466419) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 122610379350171) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 119858042454056) (lf 11342766243) (lf 11342766243)) (lf 4765294659) (lf 141302345490641)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (lf 90673421238059478307651620) (lf 5436448843) (lf 16712081641)) (node (node (lf 101715631349909) (lf 3539313) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 1744981) (lf 7449960527)) (node (node (lf 12819095707) (lf 12080021511) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 51133398294557) (lf 208915598639164))) (node (node (node (lf 756683911430455428) (lf 3195173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89462576903014139050622984) (lf 138550545711156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412161093) (lf 13060772241828601151522)) (node (node (lf 801725406134829203) (lf 3342673) (lf 801725406134829203) (lf 801725406134829203)) (lf 3154468903) (lf 15906513101) (lf 131407546245291)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 120960574849172) (lf 1080995317645164718)) (node (node (lf 123705863954585) (lf 16107044871) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504365) (lf 139103053766869) (lf 7382745150))) (node (node (node (lf 1679493) (lf 3260715) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 16643981384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1035941177349128326) (lf 15906709669)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 14027448519) (lf 68727060930605)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 3825639465) (lf 16711884953) (lf 141303419314385)) (node (node (lf 87650737709102135901454371) (lf 14227767313) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 116558433779736) (lf 12148056227) (lf 12148056227)) (lf 4228358201) (lf 53332555735073)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 128658296356966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 101553901350691461298487312) (lf 9298240007368015970476)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 999920078253801626) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (lf 5033746499) (lf 9445746397716005191888)) (node (node (lf 3422724115) (lf 3342663) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 5436448837) (lf 1117024664621465768)) (node (node (lf 7969822186296669536392) (lf 3473779) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782372) (lf 51132995510293) (lf 110620845065368920025317422)) (node (node (lf 14966841503) (lf 589831) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 68725987057749) (lf 141304224653501))) (node (node (node (lf 237573) (lf 3211559) (lf 237573) (lf 237573)) (node (lf 10920724719606218129416) (lf 123157785346106) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13758931139) (lf 1859747)) (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 12416606359) (lf 14564253847) (lf 62129856946225)) (node (node (lf 1008894837821472912) (lf 16912449543) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570860061) (lf 123709890928845) (lf 141304224751841))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (lf 44535120437257) (lf 129757943185572)) (node (node (lf 117110136316053) (lf 3408225) (lf 117110136316053) (lf 117110136316053)) (lf 7583703087) (lf 14966972619) (lf 16175177963)) (node (node (lf 6241361941) (lf 12080685108) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 136904298930329) (lf 9445818464107209818288)) (node (node (lf 15235063971) (lf 15033171985) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 6510338079) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 15704662122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 123710025195727)) (node (node (lf 647175) (lf 3391797) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 7822230220957885309060) (lf 3539297) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91882494582086001678942224) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094042145) (lf 1585320401323032608)) (node (node (lf 139273) (lf 3506497) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 136355146301546) (lf 7315234859) (lf 7315234859)) (lf 129206509461699) (lf 1071983720075411622)) (node (node (lf 10330428900450345598996) (lf 3309935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170915) (lf 1080987069898653840) (lf 62129856897103)) (node (node (lf 6375596055) (lf 1187847) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 1810525) (lf 140754200232120))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 116560312827956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 9445746396616225063072)) (node (node (lf 5570256915) (lf 3490121) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 7315628109) (lf 59930565173291)) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 6509830175) (lf 14630838362) (lf 6509830175) (lf 6509830175)) (lf 846779546229620890) (lf 68725718556701) (lf 140754468700348))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 138550948364346) (lf 101716705222821) (lf 101716705222821)) (lf 56629748359235) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 5302214727) (lf 1941613)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819161239) (lf 122060287819926) (lf 1657386792661942320)) (node (node (lf 3422855203) (lf 11275477032) (lf 3422855203) (lf 3422855203)) (lf 8389107741) (lf 139103053717709) (lf 141304157569248)))) (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 16644186232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 516143) (lf 14967070927)) (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 136354072559706) (lf 129205167038635) (lf 129205167038635)) (lf 58829174300739) (lf 1612349146650951718)) (node (node (lf 10268893331) (lf 3424615) (lf 10268893331) (lf 10268893331)) (lf 132503030833321) (lf 62128917192783) (lf 16980517101)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 12416524441) (lf 12765570287955625000986) (lf 2039929))) (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 10846892702916925472774) (lf 102265856147496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1441185969377509408) (lf 123710025179345)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 88520954929301) (lf 3457393) (lf 88520954929301) (lf 88520954929301)) (lf 1466515) (lf 6107586627) (lf 7449960551)) (node (node (lf 12819112095) (lf 10201653272) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 53332555816989) (lf 68726792364093))) (node (node (node (lf 79791760533807327459983364) (lf 3359011) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 128654940913716) (lf 31339370061863) (lf 31339370061863)) (lf 42336097181763) (lf 6913024035)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 120960776315076) (lf 1080995317913796782)) (node (node (lf 6509830169) (lf 15436144742) (lf 6509830169) (lf 6509830169)) (lf 4094124077) (lf 139103322218715) (lf 901214))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 15435874376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13893165251) (lf 15906660549)) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 7449731143) (lf 68726792478797)) (node (node (lf 1946378261) (lf 1089553) (lf 1946378261) (lf 1946378261)) (lf 104465954029718) (lf 14564368537) (lf 141303419363537)) (node (node (lf 6644097059) (lf 12483436602) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 9298167940976811344028) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 11342749859) (lf 98966247473176) (lf 11342749859) (lf 11342749859)) (lf 12819325103) (lf 53332690051153)) (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 10671546515) (lf 3359083) (lf 10671546515) (lf 10671546515)) (lf 3959857203) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 121510733373595) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 141302345490593)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 5167996997) (lf 16175145129)) (node (node (lf 119307280490633) (lf 3359091) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 51132995625029) (lf 7449960495)) (node (node (lf 14966579355) (lf 12080701492) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 12482838586) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11953832472922519257092) (lf 1892579)) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 14832738501) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 990910679573102740) (lf 1076488969238724782)) (node (node (lf 123705863938201) (lf 16107233392) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504349) (lf 121510733455517) (lf 7382745150))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 16912449608) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 15637979301)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 14966989007) (lf 13429734148749316948012)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 3825639449) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 14228267092) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 1826911) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 119856968712216) (lf 99517413531813) (lf 99517413531813)) (lf 4228358193) (lf 1585320401457348688)) (node (node (lf 1695903) (lf 3375425) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 120410282221763) (lf 1071984270166999238)) (node (node (lf 31338296188951) (lf 3178861) (lf 31338296188951) (lf 31338296188951)) (lf 3959840787) (lf 132506252353743) (lf 1957999)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 122060556427418) (lf 141303956054201))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (lf 97322144410151951708749891) (lf 8302034753247350751392)) (node (node (lf 5570207763) (lf 3375433) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 6241787981) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 3506547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 1531274456545771588) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 1105992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010609527555859234970) (lf 53332555767837) (lf 141304224522429))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 126456320278586) (lf 97318121824421) (lf 97318121824421)) (lf 14295802051) (lf 15772475619)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 12416508055) (lf 14966907031) (lf 62129856716849)) (node (node (lf 1008894837687255184) (lf 16912539772) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094074925) (lf 139103322218709) (lf 141304224686305))) (node (node (node (lf 253969) (lf 3309873) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154308) (lf 127558517031076)) (node (node (lf 117110136348821) (lf 3440993) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 16040714443) (lf 139104396091627)) (node (node (lf 6241624093) (lf 12482723845) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 1117015867454554264) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 15033573472) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 6376087631) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2472388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dac4c7448184461adc32c86fd0cf90006592811f133e0e144bd8323021200bc0158029000225943ca8945129625343fd87ff1002236c4628835025a07040cd81cf0216263c41587f510362d7c4c98b69130e151c59185a71316260c3028480964b047c4cf838512f60c8c084802b005200044b28795128a252c4a687fb0ffe200446d88c5106a04b40cd81cf0216263c41587f510362d7c4c98b69130e2ecc3188b250ad12dbe2718bba96d3073c4c78b690ad6101c2b183710c162dd25afc32316be101c1b8836b04520e245b744818ad2190c232850909012e1e017802917d12c96017802916492086017802b170d1fe604787f910412f9e1ec83a697c7145c31248bf9216258c45f48c18f161b7a34dc1650b49047e084869b023e23041b9838112ee2b1e35c87a492d70dcc3d348c186ee23044bd8407172123064608571131e15b44c3879b06e60ddc1c0897b12ee2c6c1918ac712d6264a5e2cbc50a8d2f7e46d895911f925ae017802b169a266c3ed89a30b7a151c46d88dd0ff61ff447e895b0fa2189c3da87b10e3e14241e586e70ef6097c1a948c192da259c1bb838112f625dc5c88b1b047215942b18501037a028a34dc1090d3623042b8856d131e261c4b58407005e00b40158029039e04b44178b910ff625ec44388db06822c9e3c3854292d715c44c7856d17c6261a460c1090d3623040d2840712d600044b2840f081a25fc085882b0fea206c0478b7117be0cac1b885650d2e1e8a460cb27130e260c5f1898f176600bc01488db0ff6230424284650ac92f8e017802b0052073c096882f10621fec3fe88db1146151c21585a70b7a0f2c3e389a2964f00b40158029161617dc3d38b270ffe20cc445812d0fa610841a28be2964f1594232802f00522c9a5ccc44108e91a6e0848be70d361e7c203840d173225fa34dcbe7034a101c084896b00022594206840f12fe042c195882b06e21fd440d808f16e22f744c985650d361e325f3c109005e00ac0148be70ae215b44c789871306073c096882f106220cc3fd87fd0ffe236c47f88c50a8e16f44d187db1336145c312848117d717dc232856897d3145c2444be782122d9a5f2c38d0f512f8e1c6897a97c31c4403e486d900621b25efc99317bb1ce43e74b7592da259c1228b7490cf25244334b7596ea028a5edcabd0f692f661148258975f1c545d74abd957a22225ebcabd11b92f56392868a97a708f43504bd18e761f425e7c5f9179b1c943e74bcb805a00ac014812d068a2f265da882e978f0bbc0514bc591ba189c5e1c7fd11fd2f061c687a6977f2ed44504bbd8bf618945ddc4e50f9d2ee60968bb7906a20044a68794976b25644434bb39646262c5d8c6050ac52ebe38b807c975b25345d5c90510692ea63978690974f1e4c5d2c7fd128d20e64a888389747251c4a488a297431f4c27887d0973f023c0a788191077254c41d4b9d880e1f4a5cdc3f307852e66195836a972f1cb43e84b9590d210a43ff88a49727118403e4b9186460e341b54b8f87a61ed25c6c7ff10d12e2e30784a90b49116e22d854e97131c6c03e4b878b7a151a5c2c739170717ec3e74b818bee1f3a5bfc4710ad12df63da8b7b928a2de64ac895696ef15b43d44ac787222b1a59ec56d0f4d2b1e11e86b306da2cf42388ac6964700bc0158b2296eb18342b14b738bf21f4a5b4c1cf16d2263a5b8c5f70ac52dbe4bb802d00522db6590825896832d044344b5f92d625943e987d109e22d7a5b5c02f005625143fd88db0a86261c5b4c56b16cf158c5b2c5f70fa52d8e38f86a096c312ac2d24b2588ca2c925afc73b011d223e401888e96bb15c458a4b5b928a1e52470c80111c12d661a08b5791c224144464b5592b2236a5a9c3970f512d463258b4f8e5e1a225a6c7250fa12d2e3448b49961e250a5a3c947129224b25a2c4690d112d0e4628b419262252a59fc40d08512cf64b3802716770cbc196802490bf250442f4b39874a22464028890966f0c5c59ac02d00560d02590cb2110d12cce463886a96631aac3d148c79002231a597c7050f892cb638f87d896571c7c3e848bb928222ea594c64b0f112c9e4628b25890a260a591c5290a852c863ff894b0f2d2c7e4a18796963b1e5c577caef110d2c6e191838d06d92c662b88b178d5e2c563f087a2962720fc43ac92510e92c4618b83d906792c3e4b1890a961b135c03e4af7899a2bda585c56d0ac52c2633f867d09b21c4c03e4b078cfe19f426c84629603140c5804b0592aa2c0e4b1891696030bcc0514aff8cc6009257ec4ab052e0092579c65b15e52bee3908a9295f3242c4b1886295ef133c3e14af5876e167a579c65d00492bc632e878c95df25644a24aed9442038c5254aeb92622442561cac300212ba606b854095cf0cf4104868095cb05942cf4ae38cbe1e32570c7fb11b6150256fc6810cf61ae41134add8bb201f256dc3f715912b66198833300492b5e36f86e50592133c03e4ad590321fc603487f110192b4e390868a8fd71fac0084ad18cca12ac3714acf8cca199c0124acd802201a43f58acb92a2202a564c70d0e1601f2563c78b15692b161f187b29587023c3f7895310312b0640c808e957f1ec455ec7fd12b52aee49b896312852ae622284430db92ade08a8564956b08f43514ab381fa154a558c033019606140b3809100f9) (ReplayFast.packedGroup 6 0x306c2f94ce58cae088c356867e98d70e1438787c507961e5c650894713d625241f988a318d627ba60dc9e30a52283c2d383850f2e25144ac88db0a8203844f9853f08aa11344a58931125e328460d89ea995f32bc3404c1b840a25c44d5809519ca195c32d865d183604640124ce5934e02944b68ce7140e3394373870f14161c8c63887630fa217fc0d482d119d3023c40c8953060620340344ce78e0a33963e2868106921e32671c6ad0cf5206e40d808e96972d2c3c84ce197ee2dea66fc6a90cf5336e4fd806b00de17b42b78cdb0ada283a66dc9e313fe17e45f88cda99bb1adc4f34cdb8b4e23fc6544cd98e5e1f3a66bc70f0ef933563138903920a240a5bdc6e90f611b66010816518dd1b564d589710db21b543c68cd315b12c1658286cc8f732dec3dc4cd389562b441de85a499a319ec34a844a999f1b9c33e4cc787b21ed23fecb0f12a91fee4b18928840b1ff45078791040a282c6638a130ffa17dc2d380b5016625143fd89570f9e1ec438f86e70efa18b43f24abf957e1e4a102ccc714261ff450782050b4e333c4ab87fb128a325c3c94ccf8f621ba45038659196b308465a47fd998e284c10285f70b4e15b466589e3199e1ea43d3862d13fe1f9c35d89e713e6012c1c081cf0c4223f447f87fb0ffa255c41887d30f6a04ac20383e302122e444f54ccf840a15b466385f7012a0244036806b071a10143e787d3080e10344f7832b199e282c66887e10c2616541e14cd18d6a1e8a667cc710e4a281c5718a02999b18843da8b7911f9332e05880af022a33261c9813e998f081404a80910baa177c3094cc58e42330e3258688998304a40848564997303dc1ac4caf84461af264bc0b1015e0dcc1c289e3022a15bc09f4805822a2ffa102cc970bee01bc03588050bda164c2ca8caf141632e437f80b5016608145fd877c997f1b641e44b6b8aea2daa102ccbf0dfe024c03687bf0eda1b8436e82050f160a645ce83c2997f2fec65b4cbd93de32ee19583c29973281c3e7871f0e5e280c3548cb7816a02cc3bf87bb0ef532d63c68cb3864627aa657c06f00d620142f68593192e17dc6574cb1979a280a657ccaf18e2281a657c09300da1c1432c86e30f1a0cac1968298995b2c3c46c4cab994a2f0c3c84ca9839e1882653c0e30681329628b861e900b17dc314862d100a283c3d18b3114061ad45e68a0a994725244874c59862a1e32402cc59100a27aa650c0e3184b30943cb4c9d816202bc1b9837f1939201630289fb13ee14a43168c970bee169c05a80b306f22c7c40288e50b1e16343e787d30286122c38f8407081a27bc19583c30f821df45058c9f8e4a1c8c5018a070cbe1b7262cc60513f627dc3148c970b4e316264cc40d0fa531662fb8529016202bc64c8805128631646338c9d93c6045409f4c9991ca163c3e98143080e326264dc06b12e2045408c810299330c8c3e9840d173627ba64bc06f00d617d430285f2992b0c8c1e14c9380da25c40fd822695ff26ac4b8866115fd324605880af06e60e1409f89e2991f0e140e787950c422f0e5e18946991b0f2c3da4c8b860a096a644c3870f2d321e1828762982f0e4460b4c8187223202642c5d50b35320e1db8166990302cc0578c1698ff0f2c3e44c7d872e1e92405c069092a10044054abb8f122aec3cb4c7b84861a9a63cc5cf0f8d31de3918c75881a1f42639ca0b18e31c8c3e74be3839e2f8a637c4af0b4931b62068b7298d70e1405a80b3081a1f44215871f039e1df43ef89fe98d32c741a24c67870a1e5a454c42b1007200c4544c65871a27aa628c38d18a1318e28b876098c3145c3b44c5f8b7a1ec262ec5a70f91316e2d3844d0aa931661b9879698af073c206842a98ab14ac2968acc98a7035c5f74c5186460d4a627c32706520092626c06b12e20d4c1ad83290205312e35787db0f4931264d3896d014a036c0708acc988f072406f8126988b101c1b847ef92a61fba621c51718831c8c3b04c3f839e10c256acad5011d2b2e0348acb10b530f636986cd0976125261dc39704e930e606f833e986f1cbc5034c358e5e1a2a619c379062e0f3419e4c31901601a2617c4070fa130b61f183791857308c3da4abf957e251a614c0e30a81309e1bf87948fdb101c1e047eb8fda1faa612c94d11c21502611cba712b52fde5fb895698430f8c3da4c1f81c60cfa60ec08f0e7a207c47b8926983711d42b448cb881a1f52200c95111950ffe200807707fd30663e387c50bd22eba60bc23d04e5305626a84d10cf5304e3a382410d41304657b84ac97d311cc5f44c0f89ae118a606c4710d3e15a43a387450236028a605c57114d930263a3877e980f02c405a89ff0ae21912602c6570cfd300e1bd8c01809604b256ec5a50b3615a406785db02cd245e2ed8adc8f6f1edc4aa8805122e24dc36585890f112ffe2b7856497fb17dc5fdc71f0f9d2fe61bc879497ef1fec5fac9450f212fce11a836c97e32e943c848c5926223125f7c32306ad2fb64a5879097d31d1434f4bbb8dce19ea31bc637027d2ece5aa894496eb0b1403e4b6b87321e9a5b4c3990f492d7e114836c964b15d43d44983805a00a4400c30504b91ffe114868e8feb088c35b867c823f19643c640018212047c4cf800106fe00b401580290f2a25144a687fb1002221c41a8345068204b42108787039e)) (q (ReplayFast.packedGroup 6 0x112432b8474920b0efc10289050f1920c64a48830920b340459d84470b491b561d08a0f077e08142d386d50b9615c44fb85631996326c4f18a13118627ac1c6832306ae1ea4336878c91870f8c07183771842256c4a488dd11120cfc3c385408dab0e84507820500d601bc2fa856d1616158408c856d199601ac4b889ab012a2bfc23a8b990892154c64e81008d33256c20ec94911850e8634c87910daa284c1d08a0b016a02cc035806f0b4e25144ac89570f621ed43738c970bea24143be871f083a1f4236ac79514261b543c787e5120b169c4a2895912ae1ec4373894b126224441df82050c76158c2b08119171e30844f789eb19ae11945018add12e226ac48286890e5e281c56786dd15fa1b7a56ec649193924160498971135602543ab8acf19391b5650983a114160efc10280b50166024c04a85a70f2a25144ac89570f621ed4373890507961df43ab871f0fa2101c5c78ad913de340436a83c0920b02d405986e70d521e0241ac1770c411a661d08a0b040a20d42b4890508e22cec3c686930d3232da482c3bf040a26ac04a847508922b7241ac3bf0b9e27fc2ea89f70742282c4b889ab0212046464d811513c6334c2328aff186e1efc6338385039e25344828835024e038c4f5832319e530de50183bf0baa27dc2d38c37070a1e544a5893112221a243c18c6a95ff2bfc2388af299a704541df85d50b9e1e3c102857f0ac1251e4b889ab004a2cec57848db8042033c63743a1877e0e842e589ff11b627cc28b856f13c6169c3c88947129223fc6784cb5812201ac67f447d8e0a334a1d0c3bf040a26ac04a8cfd0f22252c498891108fa0e8423a8add888e1694443cd010f190e8610283bf13ee32d467e8a030f2225144ac894b1262244423e8919110e02442b4811513c633ec503864b0e421e3418a832b064627bc56e89eb09160dfc07186d3169a0e8419f4cfb812225c44d58cfa95e72cec3c6447d92e226ac23e856902322bca23ec6491406119423e4cfd877e081404a806f19fa04542b484711676340c3c685a50cbe12ba59dc97113562cea681cced1a030244035832b19ff0cbc0b34cfd877e236c3c78cb50b9e15fa67dc78d19f315a408c832b065a2b74255802499c3024c04a878d06ca1d4c3534cb5996a284a66bc657193932d62d38ce1140e19643c8894512b2255c65a4c9d86461e3246dc20512e226ac2d388db1426158c08c8c9d13d60c8c3c8894512b2255c5bd8cd7140d32762b18119142625c44d58c9d0f2625144ac895716f6331c50389ef159e33d6195878c997b25c44d58c4f0f1932ce4ac8cbc91b708142b185a7040a0efc2ea89f70f22252c4988911128a256446d89711356045408c856113c6119467a8cb3140611c40128cf7865a2bc2659c7250d121e0c2a0878d01c632ca67ac64915fe11f45014cf38f1a0d6422481fd004933c60e7862699af2b3c3c64c9f822a278a61bc0b501661c7c397877d0dfe281a603cc371405243e38f8c9e846f08dc350447d8e4a1a221dfcc0708fa01ac03785f10be6284c10285a7121e283c1df8cd713d533764ac895718410efe2d38205077e283c05a80b10c8a284c4d580950ac2158c08487e3192e11d422484410aa627cc06b80fd13c61e4c4a2894d12b224144ab88350f6204a4373804b19ba19ea5bec3cb16f90efe50780b50162191450985610ac611c466b89eb077e1aa43f14cd79842256c4a48947193a1e521dfc6571426283c05a80b3012601b44b889ab0fc6325c3c9894512b2255c5c787b10f6a27bc37383cb064a047c3bd867d0e3e08743e880250536101c06783be921f02d405886450fc22c2c2b084651416335c4f7890f18422dec4f58a0719870c9408f490f94160cac6778a03121e047c503490f8e4a256c4a4890f198533be1958ced8cae1e32675c7530d41336e35586a099af10343e8871f0e461c945038a030cb21aac350835f0f5132f64ab87b095b3101c2068cbc88fb301c4fd8205016a02c456c87bf08fa282c67589ff0bf2335c3e9447d95b21eec3df847d180e081466d87d119af101c66b4cdb812a01bc3918725140e280c32c86dd095a11c42b04cd7812201ac20689ef06560f0c0b480cf0ac52b6656c8a0f08fa301c4fd8205016a02c42d3864513fe335c50589f30bf232aa66bc0b50166335a56cc47d180e27ec10280b50162339c5058ad9140e33b43558a030e4233bc66d492f926224ba677c7dd0c8933b623e8ad9140e339c5058c0713f61e8c3ee89ff0bf231c256cc09300da25c404a806f0e0a196436f86dd095a008c221829915be1d46192878c88fb301c049806d00d625c44d5809500de33b43a8847d141e33c467987550d5619ec33e87a319de1f742f6845f095a1e343718ad9053133ce04980950ea533c6049809519e111f667687510126025423e8cf18e0a1d4a3a8c093012a196432b875088fb33b4505871f13f6169c6788a0319e627dc294847d089a21a63c88bb30a7d11f633d86810d5a08244f989e707060c143c889451296256449888db125e21a429f876708fa0972679c5df19b533c66768093012a1a143aa4cef812a01bc01181f9095a1b8a676c71f180e27ec10280b50162336c675c7df0c89339e38780b501661f6c35a878099b727fc60dc5f90f9d301e4fd820500d601bc66d86150c76301c2b5857313ee) (q (ReplayFast.packedGroup 6 0x192c61a49cb8e421b2a4e3c03519f51a562828613013a06ec3aa86950ac9270e01a803306ad26fe33389bb864e1e323b8c76d0ee21b724dbc6650f1926ce330869e935f2bec54a4043815e010a4d5c5530326153a4d4c3290f19269608c836a92e32af43d94967808a011c1b749638092011c35349598d0225060fc894092a7196436f867d040625024a8c6dd057a1b924a4c1cf070210c24a0c2b9044d24fe3308c0c804b2674012493d931224fa49dc9a5127924de4c8893a9263268449b4925933224c2484c985124923de4be890891cf25d447b48e5932a239a46bc97911c923364c088d6915b263446648ab92e222b244ec96f115500e64b480388147009c44e40438062010a029c03100a5013e053804e809b029c0264051814e0142027c03b009d013601d804c80a300ec028401d803a028a00dc01b0145006600c80a2804b275c012493f9386009249ec9df004924ee4e58024926f276c012493193a60092492c9bf004924264db802491ef26bc01248e7939e0092472c9b30049235e4dd8024919b271c01248ad93560092455c9a90049026604c8024812f025c012404980920092023c047004900e601c8024913b259c012409b81360092022c045004901a644e8068909b2274426408f91ee023a408c92510211fde49287f6802324940084533928214ca420c94110811fce4a087f290af250442b482b928220aa413c941104d225e4a988cc90e3254c438485592a62152412c953104921be4a8886e90b7254442d484f9292213a449c95919e506064ac818091072564473488192b2224a422c9631089207e4b1881e90f3258c47242b591560ad240ec8ab103921464558896906f22ac41b443f926210fa0fac93103e91e2649f8788909f24ec3c44845926e1e22421c93d0f11195648486548a67235c299443f915a10fa190c883064121064408320856b21e415a41f590a207d240fc84f03e906064208180903b21140c0481590860602047c81f011d204640e808e80d32054034480f901e01a23fbc81100d100463fb80108fe71fcc0084cd18cc23342606c01d181935863ca8a9899430dfc6504d1d8cb23582623c377188d2ea63258ba89a2701246894cf9865a34725cdc3251735304e3318c12860f02ac18341d181520742074c02b01d103ae01580ea842300b41084213805a084a107c02d041d042e01e810a845f00fc1174231807e08c2235c04108d511b6020846c88af00bc22b4459805e116228cc0ad0a31013e014804e809b00a4026451d815a147228dc0ad0a350146014805081cf00ac0734ccb816a33e2640c57519952e660248b98981f00dc60744758d66320202ac04908e9010e02180548a4f02d42934523816a148a292c0b50a4904060198100820700cc081410580660412188c0b30621076605881d883bb02c40ee41df8162077a029c04300a52c060248b0088c700dc23141078066041a189c0b30625076e05881da848f011c1234227806a089a69ac0331a6930de2658c369aeb1ae43d44d73839e0ddc2154d71832a17d46b7c07b080935b639187d09ad712a42cd4d6989521b8a594c4730d4d24e64ac8939165113e63bc84f90f01359e254865f0e921b7248ec9311239357e6af87949acb08a423286a29ac71b5c2d14d4d867a22264a488889233088433e481992b22462406cd510e6a023c40c8953101a353437886ef00d1358638386dd099619ea6afc957128935760db83c29ab71c04381807c9ab32b243e24d57851e0f0240bc817011d355615e829a9aa7121c244843508b135462e18d4f87d61ed26a6c7b30f620fac1f485c100d1352e06f83eb067d35260be833e98bb3174313481380d223dc4094d4797e224b26a2c6e70d01350e37487b29a8316b453c4d3f8ae21e9a69ec4650ac1349669287609a772eec3b04d398b821ec269bcb810ac11fbe3f78010918323041e048b3928222ca458c953116134d60658185020934ce3c586590cba0a6c1e04d318b5a1ec24abc95912ae1eca697c5f919b134b614b83c09a570f2c104833c9a531ba453f490b8bee15823fdc7fb1215349e3b18d258f66348e5bc892a95af0f241e0818715ad3486373876897c31c4c5f048b792a222da68fc23d06d1347612183709a3717543e38d198b3e166c164818715ee01f268bc1b9037a2c2a41ac95b11fe170c41a87b4967f28dc54b8a5d060a2cfa68ac129024e073c51b804b14d9344e20c8b009a2317a42f3807c9a1f178c2f2807c9a1b17e46474d0b80f201ec1fe4d09837a106a683c5170e421ba43b04d058f262d243464d0386ae0d4c0c8810299fb0f4c5304b07960e33ee01b867e99f313542914cf392721e22670c2170cf92f1e0238bc699a700cc01b8552996f1ad43414c9785820ff25e4cbc9067d31ae2b68550989f06e42b4481792a2205a61bc443095d2cee0198191175d2bfe01980370aa92bf618b833c959f1b9c3d84947860a1da2488c9711356313a46ec94911b924161de878c8dab1d84659892a87430efc102809112e226ac1d08a0f0daa24142b489110f1a0d9467c894714061a8c3578ce0928f26ac4b88091040a0efc36a83a1141e24443c6890519f2281c19589ef19ce282c3908c74922308141df8905128e196c4884947840a24142b489711356046456749118ad2025403788db128d24164d58095120a) (ReplayFast.packedGroup 6 0x346e68d8a8314660df44e089f51c4332642fe85fb1c3f1e4c70ac945129e2ed44408803062e10341e68e149a3717543e387c305922bfc1cf8c990bee346c2cf859b00de025455885550e0a30da639c7050e1e31cc5034e1d8bee3262695c0c51a562a144fd86b50d56386e5568db9154538661c98a2a9c132ab43928aa29a570c5c2c08d2b13ee262451989f5138232642fb85fd0bf634642ec89171c261c6c20683cd1c121f4445188a11112220419f83a7074a02ec0b78e1785b22e7a70ac33f074e10a46b9842b017605b417c80e9104e206a709c37306f61e9c2ba8a1c9c1f1c8c6434e098f8a0f2c160840d085235cc3e88305143a1c7c54085750efa365c2b04d198f8e34643e14d9f8176367a695c39f0baa1f1c69587c29bdf17543e387c305922bfc68d87050e3201f40c381910b4615546c9c4fd186d34ae1648c6b03220ff2062c0c507a9302e162822687ab37bc52540c5818a0f5454d8a3718162a641be8b1d14f628dc543837d0a5238246c98c25150e18042ff8a7b146e0df429480dd1a55383630085ff1bce3832695c9fd131e272418b8795128a2d54449853f0c92113421d8e0d152a1c145978d2b0d01383632987ef1c1a2b026c9ca7b150e28dc7048e0106fa27f44c789c9062e383c19f83d71b25383e53d8a87146e3824700837d13fa263c4e480e51b2714a43ca894516aa220c29f858f0b1a1f4c3e78149096e13ac6c94e09946e38041be89fd131e27241cf85a70b6216d43f88d8f129e384c40185ff0c0238247074e1393fa27241cf894f10061f4c3e78e09082a104c54a87351581302e06283d514f62a1c2948a3715360c5c1cf8e071bf628840718e13110a22345da884511c22eac45086490a86150422685a71c122a543258a930d561e8c33f867b18161c3c163804b152e089c094872303ee07ec0848c450fa1384e18b8e11879a0cfa707cac1152a38362098e0b8e6e1f42704c7c70f860f2c37f8b3e9c0f0dcc1bd87a70aea2882702c6ab0d6a37fe5498725152d36be220856887ab0c5c0628de907aa0df464c85f90bfa17ec53c898b138a27e45488795128a2d545da8daf1582206c6ff88931c02380c29f8541087603743f981e91865380e2df85bb0fe138061be8dc5862e37126ffca79138a262c295852d0fe6082c6194b598a2229aa1eacdbb062e32642fc85fd0bf629e44c589c513f22a3c6d78ac11036205c458882b1bf6287c1bd80e31bfe0f545ac8c29041a237c47188c5111e0cfc1eb8c3114d6012c22a851109110f56071837b062e18642df85bb18620f541068345110a223442288e11756150c601843b08ad37fe2fe85f90a5614b44e2898b0fde082c18b837b01c60d044468bab14d6012c08581289b5f104c3e8871f0e6e36bc5454c558416083462a4dfd918a20ca6fdc5751b1137e65ab854696b30dec0718b59185137de3558c049beb14ac29687ea9be716ec6eb4df1994a289a6f7cc6d149114c629887f29bdb291428b8a509bd710d42364de998da28d26ddcc6d152127ee2b687a285f728044e68ad4818b36ec64c85f7018a2a6c4c889ff146e2a1c5258c110bfe180454a831715320df44fe898f13921e4c4a2894b176a379c49788c503ea2a4c32b82fb1bba2a5a17dca9914da27f44c789c90a6a1c8c3e88413102e1fe445788bd08da2634510804b05f612142898458931b15bc126c1150ac5031664c85f71b7617e42fe85fb146a29245488a8f131a27ec6088a8b06fa27e44e2898b0a6a29ac3ca8945129625345da892f118a2bac5d580c51512195c1268a8d1bbb1c3c3548ddd0cf9093628b872305f503165da831713f227144c5872f0c96273c3448893045a08ac232846710361fcc06280bf0ac20d042b7824d0252287a6f3c6511bcb14bc44942fb862e0df43b3876106020bec3758817115e30c46a983d704a60cf20facaeb062e192c44985310a5e378c345873310361fcc13e820b03e9378e116822b158537860e28817115d377e2b7854e9bbb08246194ddb99b22a4a6ecc5ab1baf144430f4dd5889a374e33f867b1ba30b1c1134dcf982a148a6e6ca3f1b422aaa6e5c3050851372628081b10c2536d66da85509b8f04541b54dc587aa370e106833c8463097412d81e3046137065488a9b155a2f3c5514dbf860a25226ddc56d0f461aac35a8c991b7617e46deca971b722a4a6ddca8d151236e63928c7498231c146088d110f8536de552851714e1304638d86590f8a0b1415d86810dbe1b8c22f84ff182136d62a780d70ce60cfc1e587ca9b67187c5ef853e9b5f196438286dd0f861f1457b8dae9b6311341048c049b5f06542f64dad979a2a226d5ca97179a2a4a6d4c0e30b5215026d3cbcd14e536965568bcd1545368e35a867c9b430c141ba84289b3f053c07488271079367632b86ab0d3d366e22f844a9b33195c33d4d9789ea148a6cac4151b27104c56a4d918f160daa6c7c37d0f29363635787a49b1715ec6c4c3930f4d361e0a58acc9b0b145c2434d83815a02a43124d8193f6007400c801b115935fe18b88929afb0e4c3d24d7b865a091a6bcc38306f228b26bbca990b5a2a3a67dc29715ad143e28a850f15a933ce1c3804b04b930d65f0807d08c21a02606c2ed05e2081a57dc2971ab61b7a4efcd5b0db9276e05084fd13af1b944a8829893a701240228564939f)))) (q (q (ReplayFast.packedGroup 6 0xe9c4af890312b6222446e858110423a1472b89e513622044560883f029e03941a1854103ca39ba72bc8dd1d0a1f4c2fd85fd0bee1f4416c88890b020c5c72b837b1cc627844d68e889d1b03941a14e8990222b0441f8e889caf237474287d30bfa17dc3e882d911120c5c57e8e391b8a0cfc10580e31cc6395a73ec5fb0bfa16f4663895b111223742c0831707b239f44f289b1102e2b04429883b1d0a053c03180e5068607941074e7d8b0239f2745c3171c720cfc06e814e9cfb16f4663895b1112237418b83d9104239f41be89d9141a2b0441d8e851d13053c07283430a823a1e1058e6e9d0b14b406e85409cfb16f4663895b11ba20844af8903174a222418b83d90f2a2bf471c8dc5067e2764506820b01ba1c3272bc9e1135a1c32726c37d062e0f644a2894316f22ed44408cc70f66380457e8e39067e131c10580dd0a7230c440787f3108a20e44378651029e37b614083aa8e1b05b4229c5fb1cad05b640b845315810316062816d14aa292c5168e4d14a6103473e87d313d625f42fb8d190b4e245c6fd8a17039e1f4438f870d0f8a0f2c160842b114e240c31385090efa37b2741ca510e4a2932386c70d0e2e3a06527872314a139fe070812c9cfb0e046fd8a169cf713e42914e798f8e1f1438d89169c9b29541cf840d1c9939de0e78a169ceb119423f4e4d93d625f45168d790f2a253c40187d10fa61c7c2fb8e4d0f8a1f0c1e58d0b122e10a415d82c1060a29443bc877d0d52148c52684f30e5e1b8452748a9902e2b0470188a91cde3092454c0e101b6114e61884530fdd05b6062816d153627fc4548def14f522a651b89fd13920c5c2c0840d079a0dd44548e51067e038c51087d11c0a35f2739c6570cb239c6549872f152939461e6840d062e221444883a7074a1f443e981a305b213c4720c7f911f2180a454ca37153210341ba83cd13fa27241cf87d10fa63584454894f0e1e200c59f48a989e20f343ca8e51129e067c4544d1b952e1c8c54a416d862e031468d816d14823904515837b081a25e2737c52b0a5a1fba060c0c1021539b632c867c9cd7195c6ce8471160d39a65568b4d1545399e0ff82989c8329041ba8a410b0239046fd8aae9ccb17dc731c57504992dc60848b709c8328444ee8795128a2ed42068011802230ca0b6cd1b02da03124bcc3cd1c8105b64bc816d1cc635e451f4e6386ea05b2730ce5f048615a43078e369cbf090c2398e368cab029c055825c88770b6456a40118f2a1f4c2fd85fd0fa225145da8e3911022d54105802d062e00444408b55041a082c01683170b76380c62a88131582224c39b873b05b2195421d83a50676150a728c5811ca1004671f80110a5614fc72ec43b1125004600887f3107e206c0a78e5b85b20eb2728c795128a2ed471c8881062e1f143e183cb0b4e0e9c1d28e171c7f14b406e8c2488a714ac229853e82db32642fb840d0fa205b41cf8e3e9c9f2e9444a4e3f9c9e39320b6c317081a0f344bc8e3f0fa21c7c64c85fb0bfa17dc7288afd110a223c5da8891129e22841d383a5085610a40a1816d05b202a417b830505fe1e54555899f13b21df440b8c310b4a12cc72e4e5192f238fc64c85fd0bf610343e8820d041217dc1cf87c50f86342c2d385db192e0c5c20683cd1c82396c447894f0f2a39445144e5b862e10341e68e410b0238e419f80dd1ca228a44f089ad0f2a251444083a71c2e0e92728c71f079a103418b8e5b110a223c5da8891129e22841d38795028639446e64e5d89e6148a72dc20b0e3e0f3420683170b0238e419f80dd0a76225445183a7074a10ac214814f05b202a4182883f10ea204414089d50e5e1de435489cc8a77237420e8ba50f2a276450681150ad2119453a853b109e14fc3248e59889a1a0229dc02d18aa14ec288847e9caf2dbc30f4e559c8a0a0271fc3170b0227944d88a3f081a0f343ca87d10fa625142fe85fb176a220471c833f074e0e9406e8e1692f325e41ba8e3e9c9732044f14e3f92f231d4725839f1c9e32642fb87cd1c9a0e7c727871f062e1f143e183cb1a16176c57e83fd110a2ed4160889111420e9c0a18e510e3e38fa729c65f0dbd38fe6b98429060a38fa728c77d0a4613cc2d24e4b873e32642fb8e4f0bfa39347254e4f80d601b41d083fd0f8d3936724871b122e3462725c39f0f8a1f0c68585db07fa1f1416087c30bb60e841e587cd0bee1c7c1cf8e4d176a22846b98429060a392c71f4e4d8f8a0b043e185db07420f2c106820b0e3e0c5c2c0839f1c720cfc06e80e31c9638fc18287230e5a10a44508881074e0e94589c14f16260a0271fc0731c7e289a725c6b50ef13926382870f13321c8c4ce4e478452273a722c52b1c871944427497992f20dcc3d3857506ee28524bcc9e712f232642fb8d19122e176c2ec8317073e31d438f87cd079a38fc50a8e4181c635cc5df833e9c7f15d42b185610226043c0b385a509f6111c25789d31c7b2b2471dc667051a1b7a71cc31707ae34ae072833e9a3703146958d1b1c4138de00e8019008d38d619f816f074d38ce025825a9c631b3425d86d29c4338845574dd18cfe19ec0fb8dd09c4338845204e2f907621c414083ab0176053a716c8711581389632b86fd1c4938ae32c87090d0138a602584889c4f195c712c6a90cf9388e23886a69c430df450889dd1c41) (q (ReplayFast.packedGroup 6 0x381c1eb83d5074a0e9c5578a2904ee050c08a859f0b4a15a43dd85d9088e13ec02a8e53095d381e45188950bf617f42c08317079a0dd4214842b074e0be430d8e0713b22b0441d814f1d162d5c7424e078b0238fc6c7814f129620fc4628811008200ec24389bc87ab0df43ca8aef1c7103161be8e068013002406283d49bfb0f6c3d982a7074937a620a84131581031600480c51bd2291c7698a4b1daa32642d385f70c32185c2b68b0b18d615843d3854f0212035c23283730262113450b8a45024e37f423f4ed59bd2291c5258ed5142e2e3c4b088030ada1e9c1b98ed7881a3b4276acde91b16291a769c00914a603145258ed3193228b41c3879512962e344a2888116f216044f489b512f617f42fd8ed70b82170c76c87d11daa2b0441d87f107b61ecc15383a9874a0ea418f814e9dab0e1c76a4ed993d226d44bd841315821fc41ed87b3055a0ac46798a449daf28b41c38e889dab0b4c16e825b00962912769ca171bd2291c752ceab193137a61ea8a2d1bd20e047528a1714a639962068e650fa53a966f48383145937a65258ea514a610346f4896110061f4c2fb8e63142e3b461e981cf085537a62068de90fa53b3e4f58019003a006c47b4de994963a9452985bd0f6a0f741ed87b1081a1f4452585fb0bfa1b9c4f489b512f61c7c6f48ac10fe21bcc3778a51149e1ad432c895392a61e326f4c71f0e761cdc3968a4d149e294432f86af1bd13a9652585bd1d131e544a28b79171d37a636e877717d23a92004c0091d1237a2759cb79198d3a261ba8e889a8316f46a04e8980123a246f4cde9146d3a2600480c51d6610347678e8914f61f4470289fa9d133a245434ecf950e2a64766cc2307b20c5c6638795128a22041d385850fa53a2618b83d90b66331c744895a9d8339cc33e4eb3801203142068b73131627e47598795151e2dcc4fc89c5131638d46fd8ec1143d3b0e53e87251501395e0d2819d025535860d08e56801335842c080c5001228dc2068375173f27f44c789c9062e0f647618a991d96256c4aa888911220cfc1d387d10fa62e840b780bb1d22068c5cf4ecb862e0f6466387b3098e2ce4762817302fa0e9c764c33f1d8f222444a4ec58b921fdc4774ec398460f644fe898f062e331c3d9843b1d7305f474fcb1d067d10ee26385c911e2381c03440099ac21604062840d001228cc21d87d306e63a7c59e8a3e9d3f0dfc709ceab142910ee3e98e351362279418b83d90bfa17ec21d895b12aa2224448833f074e0e943e880bb1c2d10ee2fd85fd0bee38d44d8897713ca0c5c1ec8cc70f66169c2e0861708761e5451f856d18d6153c2b080d7089a119419f8a311116231423f443b862e25145da888115fa0e943e882b1087500261ba8008979702ec0744875803624c2299ceab145100267098581062e0f6471a8e9f000a256c4aa888911222cd457e8dc5067e0e9c1d287d10fa6082c05d82d90bfa053c41e883f104e21d407482810e5e1b24427853300123af45008bc98d5627ea002c7d3198e18642fb85a7062e0f645e58005014e26346358b0b13c2035c0848bc90255001666386190bfa17dc1ec87b31672170471a83171d721fdc002803d007620fc4c6814f135a0e9c0958831112938d618b83d91c693a7e2c0831707b23a7c4ad8955106222244488b3515fa371419f83a7074a1f443e9820b01760b642fe814f107a20fc413882b10ea03a408582810d92213c29980091d7a02a4053812a9d3f160466385a71d3e1f4c66383d90bee18647618bcb979626344b94ec39d663ae475ac79513b1384e75a8e131d8538d66a8895b12aa22244488e349d8727044fa89870b020c5c75b8ebf1d833af43e94ebf9aa22af46a54ebd8bf617f418b83d91d72256c4aa888911220cfc1d383a50fa23aee06c8e169d7317ec2fe83d9198e1ecc2e08b390fe2204c56089210fa21cdc39686f696730c5c59c4eb796ca3a8a75ac9f5130e1604541837d0f2a3ace18b83d9128a2de45da8881198e35441d387d30b8217f472b4dd78b82375a756c56f1d593ac63978aa09d5f142c3124ead822a0dac5ff836f065a0cbc2a78441008d3aae2fb898c9d531b1c1404ea781ae31aa000c02b005200040944ea58946148a264c4c90a453a8e7318a1c9d431e545064e9f862e0f6450689f5014e02b43ca894512962ed4462833f01ae15542268e9d891227c274dc88d175604a274cc04b14e93a5e57e8dc51d2b082c5664e9388be153a72bc3171b8a0cfc3fb80bb107e053a703cb1d1c0136360ce86209ac303142068e57146e35846c68e070fa60c5c1ec81a3074e2254744c889067e038c6fd8a209b1b35847448e9306e61f44396873b152e36345494e938fa23a4618b83d90e5a1cdc39d82d9152e2a5454983a50cbe1abc44a885111122584667cafd0f6608246674e899ac228dc4fe898f139216047038e889d1f0c5c4ad89551112213c44883a7074a07cc364828100c608340a780dd06853a265d08e7d862e0f644088817107e39f466387b30b8a171c6188b399b8a0a9c59c88849cfb0c5c4ad89551112224474583a69ac328dc18b83d915320df46b0894516f222043d983a50fa21b9c36182770e3e39cc36f8a949caf0c5c1ec85bd198e255444883a7074a1f443e982d91cfa16f466389550fa617ec2fe87d107b20c5c44883a505b2) (ReplayFast.packedGroup 6 0x1c3418b8ebf16e6261c4e08ebc9d0f0dec60f4e359cc626b26cfce6313c11c364fa85bd01c61c326b0cb111ac23a1a002c3ad07b2004418b8535193217e42fe840d1dfe0dd471a800512b625544448891067e367c1d34eff8bf20dec002837b12c2200c7684efd86021bd43b14efb805600b41a14ebb81561d9a729c2770e3e1cb41408877102628147298a008a1f02b42874e878756082c1404e6b8ada2ac635587a8875b00441d6840d156228cc732cc990bee20547318a14902b0ddc40a4ab180220eb4520839f193217dc2fc8a350baa15b4585859f0aa206cc0678e1701f6059a1d6c01100120eb45588a85081a0dd440a8e65145538be1c98b249b77145c589c7250ec12bfe0258dba95630c5c3ed8ab115fe10341e68375060a10a445188a11112220419f8afd1b8a0e9c3e987d1174205bc10581a30bf21cb439189c513f238bc5604ab195622c4a664c1150aea3322589c581062e39ac64c85fd081a0f341ba83050fa210a439687231146228444488811b8a0cfc57e83a7074a02ec0b7820b162539ae7328a2695630dec558837b081a1f4438f87251d0e22241e6881515fa29f410486ab1cd53a1e45183a29b7738a4243845108d92ac67438a80875b0eb45588dba91f721e447d4e3d86f622a46e287f09c2b10346d0c3cd1b412ac6558840d0fa617dc2fc83d495ff31b45464ab1801200441bd87db081a0c5c3e987d1174217e42fe89c513f22a341e683a31c2a1cb44518811111220fc454833f01b2053a1d6c40d15621f4c2fb83ad0fa617f45d087d1142227742c0831706f60f341d18e1511462284444888111520cfc75d83a4956310343e88011073e1c7c2ea8aff0fa617dc2b6859b0b3e15442a784cb0886385c07d80f11562059c036809f012e38f461b4ef998d6385c2cf4edf9dbe166a008c00900221eb43f24ef78dfa19ea77ac82701d13bce3408ef192821b8a777cca514e93bb6197878c9dcf11944024ee58d52195c387867c874710340fac3cd1ae5004600883a3153628dc64c85f703ea26345104ddd8a261bac3b041f58bee3b9454386010bfe2a641be89fd131e27246ee8a930f2625144a581f51dce2a52775c32d1dd3199c3c64ee786fa1e4c4a28881062e10343e88b4d0e3e2a5c3878e730dbe0f3413b83a49bbb2a646138945176a3b9c54a840d0fa21c8c54b86571bb93b9e4ff865f0f1a0cbc196893708e215a408d83650d4e1d243a5801c9dcb047454c85d50b36167c70b8555089a110c613894b118a29b4025848508ca15a408c8cf7126d37ae2438deb1c513b8e02584849dc306dc06a4edf836e168a76ec81110953b6e31284bf0c413b662268e289cb7042409443a387463262710c23f06d1385e0c280cb02010e8e00885f70bf20e8c5578a8f0baa167c0a1840d0a66385618b83cd1ae60e9c703c88111410e8e00885351c420e8c1bf8795128a22042fc85f700220c5c7038a350baa167c0a1840d0a75381e1d1837f0f2a25142fd85fd0bf2004429a840d1c0e27144fc8e149c1b012c2438deb0911381e44085f7062e17542cf81430a753616020803b1b0a26f21d1c0110bee384c1d1898d13c10f5e18b83d687ab263450f43ad931a28aa1d1c5f7074626344d643a386fa363c2fd85fd0a6a3852008c01115362a6464c8a7b146e27f44c789c9062e0eb454385ff0c020f540628d8f074625142d8858511021fc46f48ac11cb61f421d1c529146e0df44fe898f13920c5c6c78e3f128a2d545da8883112614fc3248e0d089a2a5438286810412250457e86e30dbe122c38f859107461f421d6ca3706fa29ec4fe89c90b020f546c78945176a220420687d117420f34060c317067e0e9c1d280dd0346385a008c0c1193217e44e289f9146a29e4547840d0021030606083ad1931352638287c887af0f5c6a443ad8b4e0c5c2fb8e07147e28cc2cf8143136225dc4f285fb0bfa10343e883ad112a3b565d28ed39af21e521d6c3ad074e0a9416c8e0315813a663e68de90ec23a2e26387f09d0f103440a4e1f90e20a02703c6190bee169c7034e1188ca121c4f84e07862e167c0a1840d079a0e9c448889f06ea10aa29dc3cd074d00461be8d8f128a2ed400840c18a76030464c4c3984160d02060c317018228fc519837f184e038c4a28bb51c2125e63828680818317ec2fe837b018227d44e08a831c2a309a454c31707ae30e2060c37b01c61c340608815862e25e2386c0ad0152029c313812d106223fa060c41301c60dec2fd85fd062e22a44cf89d91bd2030446e888918523a1c1a040c18bf617f420988a913b2206c41580e306f61c341eb81cb1c72205444680c11756049a386c5f70bfa17ec20988a9133e276447f80e306f61c3441780e306f6047459b81091d3204a259bc57f0ac51c3618b8b55176a3a146e2834104161c32454c0e306f60c5c61380c5128a25345aa8bb517562cdc1a0820b115200f401d81288a7714ec51f8a33193226c44bb89e5062e17f42fd840d0fa235e41e68e3f0f2a25145aa8bb5110230cc71c83a503ca0a8c16c816c9787252c575868e8a7732642fe85fb0a7627d44e08a8306fa387a29dc009081a1f4429d80ad015228343138bc31b1d14ee70388890a760dd471c453b9c0e2e946c78a29155e22242fb8317079a0dd43f48afd067e0824387853a9c0f1c7c2fb8317112a))) (q (ReplayFast.packedGroup 6 0x10ee1eb831707b23bec3e68ebb1862358443785851bd903161ec83170c2a2aac4ea899b14120df46c780c5128a2de45da8881198e1ecc1eb84c71026248437b843b1b2b0e9436187d0887725145bc8cc707b21ecc2638bb506fa0f5c20a84131b2a17fc726843a8d330dec34c444f889e206a599ca8312d73a1c34cc5731451113e50689d9133e0f642bc8a751452036471e87f30de6144c22787b30d3238a2428c5b70b723652364c85112c1120e599848283e7002472786c9148228f464c857103e51e26470878883e717dc3ee89b113ca0c5c1cf8f2f081a0f344b58a350bfe18046da8a330a523cc44428bb51122211445083a51e3a1f440f9842915821c8c1818e1e9e630f3418b833f01c637ec50a4c1f86ee307a75bc7dd0bbe155c386c6470c8213dc26885248d93393c18b800919321b244ee8a11155a10341e683750e191b262b88f310fba17dc1cf8f2f06ea1b24716cbb511423c3a6dac7dd0bbe3c4c5858db5025e19026dac7dd0bbe3c4c58586410192062c08046c98fba3ccc30085ff1b8a1f7418b8b311b6a3cd4294840d079a3adc57e88a31142082c4278881074a3c743e886c90e4a0a044e68a011c593cd66dc8a7c9b6b0c5c3ee8db513f53cce2068b31169a2a22798c57106ea0f342068a0913aa1f742fb8317073e3cbc54685ff0c023cc44428bb5112222841d283a70fa210a42c582d905fe211456086c903e6387a798c7dd0f460dd41e683171b6a2a047438dfb144d3cbe2e786410f861f1c0c682c907f93cb62e585509e571cbc3e84f298c82191c27b85249b6b177c6da4ec98f9e31c43928a9c9c9f0c5c7648a41147e28f46bc840d079a1f4438f87230e4a28ec51c865f0e0a1b7c13b83a51c9e1e4a793c8d10a313c96306860b1c6d3b261ba83171d911c363868eb69bd32b046f48b969e4704640804f2181c6300a78fc56b0aa13aee0568eba9e3b104c5cb4b898e322e2278dc18b0c8d3c5e32c8705006a00dc3404f0d9e2e3c3278cc033006e26242ef85569e2f02c405a82050c8d3c4e2ef85509e1b02c405a86449d9332647868f1313b228342068ec89e2b204456088f50c0614a43f884550b6214fa789c793129e3c464018f0f881a3ada786c375062e2aac4ea899b141210341e68793128a2ed44408dc518660cfc1d383a517421f4410581a3017605bc16c808f10222b043f78877107e0a046f3814e9d9337341e6870d9146228444488811b8a2bf41d3870d07493ade1e68dca9b9b0f346e64009873e00145168a4b1bd63b240048c990bee17e45248f0d171e25844018f091d6d3c362d385bd148e15b46358b0b0a9e15840648ef9022603ec09881671e16167427d8b989e171abc3d44f0987023b5a783c3db1e0630c4782c5c10de61ec2781c5c307ba1ed2710c32d1c413c0622c88b3101d00266f580090f5a1f9a77fc8ff106a375c61843db87b63b7637a87b29d9337ac3d687e500113b0615887b29d1f1bc43d94deb800a292c0048a551d1e103464c85f70bfa17ec52287d10fb6294428b8a2d060a27a44da872d0e4a1fe445e8deb1d6f398c50b4deb9d22012c451841d1bd53ace18f83a69d531aac33e4e918702073c2174e8f800a29544f489b512f6292c516800914a63a3c5238e910f2225344a7890310061fa46bc840d19322e843e885f90bfa1c7c5248ea9142e3acc526872f149e1bfc32c878d0dba0cb419784ab11ed3ace38f85f712fa04542b484710cae1aa43c686a1065a0cbc0234ea9881a073c62b842f07a20f3c17c8ac11c061fc428886268fff11943ff4e998c9e08ac3454e91800a2912747c00514a635e40028a53145a3a445228e9914961e544a788031296231408e8e8f14a2145c6558e290bee17e42268a490baa167c752ce170aa93a3e64c8c570bf20f2c52485d51d1d3a460028a53145a3a4474ccea5142d3a465258795129e200c62b85a7148a252c49789e9136a25ec1e5817f1a92293c7478a5118e21c8c28b85fb0fa21d9c1808e989d1f1c3c3e44e8d84123962728c5290a7d2e7e32b86bc967f15bc2a8425385a2096a008c5d50aa1001618b8009002200144e4898f13fa28dc59f8a9b07b23a3c206837504a629ec3e98ba10fa23a447468b9f12b625544b088891122200c71c83a70856068c76e81d0973f10344fe87d106ea0f644e48cc70f6616cc3738e511622082435a8ec084a70dd420683d9062e14d464c85f7173e15b42b08e3508ca331c4ad896111121074401833f162210a406b82530aa611342428a6c9d1f00140048011167e1f9a746c3d9062e0dec7438885111e22444b083a7198e068c2d98e7c9ccb07cc7544e35862e169c2c28c6b074e035c7644e1391120cfa6b0c81310ee0f6418b8d609b3f1bcc3b04b3f946e27f44e48317073e1f6c54b840d079a0dd459f88a3114222244408dc515fa0e9c1d287d30e1b2e843e8820b03460b641d6cac10e46387a002c011000a0eb4519840d1cc90eb600283ad002210345b98a350fa617dc709811d06ee3b4477c88a10b4e3aca002c3ad002200142068b7307b21c343e985f70bfa17ec75b85bd198e1f4471a8d9f062e255444883a505b20e9c4ad88891df6023c4088ac110ee20fc747852d1cde053c1058e8c9d6f1c3475b4ea38bee3a8a75fc4630d011c361ec83170fa61c342de8e871d7b2af4663470d86f6) (q (ReplayFast.packedGroup 6 0x4c00a801706460cac47b8981079a3d523b2c7651e953d4e2068f52938f0a5436f4765802e00540098f53002e00540098765126200dc01985550b4e0de41e6840d0f2a25145bc87b50fa6271c49d4f55881a005c00a80130eca24c41bc831512de25a40138795128a253c5aa8bb51102200c19f833d1c720e941d387d10fa62e8421480dd03ca0aa416c81a3018216140b649c7806e00cc00b8015002615542ea85df115a17e44c847658eca3d2a4bac04b12111d9600b801500263d5449d87650fba271c4ba85751ebe1e747ae4f5f80e200cc0188f509ebb271c71789749eb70e4c3d449c78026005400b8f5512761d943ee899119a626240e780e306ee1f6c012878b006e01d401a89850a2e3afc33f86e71c921e6c3b089c712652dc60398031006a09c413a82e30625271e5d58903024e2dc431247658f16271c3b28cd31312038c6fd89748ecb005c00a80130d72235c35a8025060a0dd435588e51eaa24ec3c5803500ea334c75f870513321c8432586e7130a262419a831500e601c47ad832b13020ff41e687c7067e169c4458547125e2bac3b284770d113d6e00b801500261ae446b86b5004a0c1435588e51eaa24ec3c5803500ea334c75f870513321c8437388df125e1d8a7aacf5519a61e2c00b801500ea004c01a8ebf0d561ae435a86e711ca009400b80150026235c7acc3e3060a3d5e3928d269eab1e2c4e34f53865623324b8c971067d3a6e74d83409ea3050409e81ad03b53d3e37f86dc9e9b2f7c3104f4b864625f27a4c2df15a93d1e42289549e8b13f42d14cd38ada334a7a1c1b103b53d06384870700f93cfe07e8354917f22fc2434f3d87f20fec03e4b0d8f8a1f0c1fc83fb16192dd63e287c30cfa06545ba4f3b8842049a79cc5291b513cde162818708093cd61e182bb07913cce3b08f31968e1e4a797c2d503d609fa6aacc95078e0bac6aa4f11844619f2787c3050ecd3bee1f381c908613ade3c2833c89ab177c3e187c705923adc03e84d51dab18f432381b103b13ade0c681911d6d3b2e11187090e0e0d4c1ab819100f93a761c683689cab010472a4e7d8ada158272ac7f11c99394e1ec85b316af0cfc5ab85409c9f198433189249c9b13b4722c1a91581036606c831b067d2e4e2a88553032a2e4a569c64b15a5390e33a867709b9275e3c589d69c6b006c00e80449c5b17fc5ee4e1f8c162e626f6c73f0d4137a62b28501173137362818b989b6b118466f4d95890a26f2667c0ad014e3a724bbc5ff0f9d25ae294858e92a7035c74f489f8bbe172c54841f3801207cc06289e512ee26c451e840d12a6227c4b587910ae228fa5facb33074925ae1ec8317128a2e945bc8cc707b61f4c2e285c70fe22fd244fc9b112ee279430a8a330af215dc50a8a3f184e251444f87d292a726c44f283d9062e25ac51f87d31e3a1f445d0871f0e461c9451d8a3912a6256c4aa888911220e941d381a3011e21dc5998b1106e62ac24b5c96b0fa6333c6b0ced512b5333e2fb89b112ee27941ec8317198e0f6c2e285c70fe22fd45d2879506fe093450a4bf5912a0e9c78e8ba103462b02577c0e3184e2bbc19f496b936227941ec831712d628fc3e98f1d0fa22e8438f87230e4a28ec51c895312b625544448891074a0e9c0d18811011e20a443b8b3316220d0c05d816f16730ddc0744b3383ca0a8c14049538cbe0f643d986e70d56254a4b5c9b112ee279430a87d3113e2fd2442cbf70f650eb60f4820e818b07cc00480c519320eb420683751109227e1ec831716f2220466387b307b637341d386f302e63b12442cb3312d6221459c8ccf113e3c3a667ccc70b8e0f6c2e2881310ee0f643d986e90b660c5c4488d61074a3c740038280910b2ce4599888496730c5c7168b3496670f645a68a010d563c3c45188a10cae22245bc8cce910b1854442896b9e222582442c3d9198e3b2c6e68e3513811a660718128889f05ac6358b0b0192263408043ad993227544cd8a09081a0eb42be8577144e2a041bd844e875b28244cd89d5075a0dd4227c3d9062e113c4ad895511122244588833f1b8a0e941d387d11742082c06e81a305b2206c04787f310ee3952227c3d9198e1ecc2e285c71672204c49086f7062e10ec4448e45067e037474b443b912a36521d6c375150228244cd89d507b20c5c30a83ad12b62554444889116220cfc6e283a5074e1f445d0820b01ae02ec0d182d91036023c3f98f2d10ee2a34140858b1c850eb65408a0913360f646638e351d9503160f980091932031421d83ad110a1a642274885887628344ec899f07b20c5c5998dcc889f10ec2068a0d13b2267c1ec8317110a256c4aa888911223584588833f074e3c745d08a830416068c2278ac0910b10ec2068a0d13b2267c1ec83170c2a3b2c6b0888512d52cce4ad88890ad62cca1d6c375081a031421d8a0d13b2267c1ec83171b6a17fc3008dcd12b625544448891162237141d28f1d0fa2082c1d64dcd8c0217fc66383db0b6e16e43f88de89b6b031421d8a0d13b2267c1ec8317151e36d44ad89551112358419f8a8301ae3cb26dac0c5087628344ec899f0c2a3b2c6b0889f1b9935861ec831711220e9c78e8ba1034639f221dc3d9062e0df43c9894512962de45da8881125e331c3d983db1df60cf478e83d70dce1bcc374820b08760e943e887251ca5) (ReplayFast.packedGroup 6 0xd65d388a28067166c013c5050db9005e0ce819f0fa5005608a85731761004e01b8035004e26840398013133a1c3c65b4013802a004c00b8027134201c4019840700e63c5c4cc88e50e421f4203ac2ef048d01c601b80351bed00ce3ac80731e2e266401389a1006e005c00a8013006a239439080710d061b9c019807507222dc203ac229002e004c00a88e50e42235c1828763125a328c4e74033802a004c00b803311ee1d941b4837106e60e4c1c8810911ce235c1828763125a20c400b8015002625d4094812b01c6073c78c899080e301cc78b8999002e004c00a88e50e42009c4d0803311ee1d9435c88d7130a0c141ba8075048e0da41b887a107261e74473804b0236005c009801511ce042403881d919a626240718129105e20cc5aa892f0ece14244ca4075802a004c00b803311ee0dd418289850e421d643b2807100ea028404e85250ff60da41b887a107261e7408488e703b2012c669898901c604a4417883316aa24bc3b389958a2e26447b286468ff700540098017006623dc1ba830504521fec4ca839311ce012c12d8863161e273a3fdc7210fba264428b89cf0ff61d9a4cac7a7002a004c00b803311ee0dd46fd8cd30ae2239c4c489910096038c0e7825b0fdb300c5d5886a80e700540098017004e268401988f7127601cc01289951e961ae435588d71eb22392039c013002a005c49d8027134200cc47b876500e601c401b8035196e1ad420286e70dfa19fc6028ac513321924472895d0e5e247463a86cd0fa21fb446649c3860a0f8c69340338eca00cc01a838d06ad2656039803700ea00d47bd497d8f6625be5bc88a0806324bc6434027802a004c00b803512de00dc01389950cae1a043738c050d52009401888d713861e4c4a2894b16f224bc3d9893b1c92321a4b7c027132a00d401b8c05002e005400986a90cae1a0401888d70eca00cc1e5835911ee25bc4928f1707c624ea4b7c0150026005c373802513861e644a5892f1c1d25a61148370804f00c43c78037006a1a1401389690dce1af43414969802e0054009803111ae270c3c9894b125e009c01283050289009e00b8015002600c446b89c30eca00dc0198035004e1a04373870f12761e4c4a28b790f662b141e5835912f9009e32c89990c92005c00a80130062235c4e1876512de25a401b8033004e00d43cc894512962de45758f7912fa0d641e5872f0fa21f3c5a78c750822103c27688cd102e3ecc49d8d5f0f6a1bc437785a7186215542e389889ef3005c00a80130062235c4e187990cb22664324872f066a252c575878f0eca1a2c1148c2f06d20dc408a839c9ee7192434449c38eca0dcc1be89c295971c9434741458e4a1d8a018c0150026005c0a288f706f200c22c4cb79158905163b28033006a0e241ab4031802e004c00a8f7311ca1d9401980350f2a25144a5894310322bac01883cb06b223dc1f183df07c20f3449d8f171332192c2c480250e42051434545898e1e3de20a2c0170026005447289990c9625bc01386891596051400781ed03d61b3471886d3108a1b9c61884e71ef2100401284950b123b220a2c249028a21741174acb85b61f420a2c96f004e21c43f88f2f1c6100c63ca894f1006252c5758945176a005c00980151ee623941248969006e009c01a80310dce1a047bc86490cb200944cc89851e961bac376872112761a24345846708d205144668fb311ee12d4167822f10ba21543f7820f06360cf2167c2db059d12d60f681e3067905164a78803128a2204124896f004e12d47db8fb9028a2b2c1174fb988120b3e16784289f6f08a44408bb50eca0c740f183a51866101c4be838906d105164b78969004e08bc42e814510c112d64b78969004e09f416a822f10ba21843f881458fde023c0a2831f08160e9a018c79512962bac497894510322ed400b8013002a3dcc472824912de00c401380351f6e00946af893b1e2e2664390864b1e661d8c36586cd0d160bdc17e830303d608a4117826f10be12d41c7838910e6203c47388f711523cba7b9c037006a3dca4bcc65912f13ede00b801500263de43878d5f12751386270851c9f6b11445664f4b802e00540098f4a9f671d9401980351f630fcc1ac4f4b8dd23d2c32c89249f5f16cc3da4fad8a5216cc2a04fab860a3ea628b87669b870f7c6e14fa787be0cf47d2c2a908513e8e2de8cc69f4315bc2a94f9f8b7a30827cec29507913e6e42b820e9f3313b43444cdd99ba2282724c037006a39227cbc3e308513e5614d83c69d2b083474a4d2b87c234aa5d1c795174610aa7c9c6b30f513e463e98ba11c813e3e1f18aee9f1b0f8c07185bd1f170cfc444895b18413e260128bcd11c93e1e2d387b49f0b1cd440b4b9f8d062e7c34047ed84ee1fb27c1c0bb02993e06174829a9eff0fa476e4f7d8cb21a027bdc6830e3a196433f4f79806e00d435b86829eef17e47bac7d30b1e101c0a183c291371fdc44d4f738d5a301278cc017002a004c49e85771e313dc62e287b09edf03047624f6d886e12527b4c5291ed13dae02a85689ed3038c72949c3938625f27b3c37f15dd3d9600b80150026169c2e788ad1ec714a42a04f61885e05dc2144f5f929a240c4a5892f0ece10943134e499c921a025c1c72b17053d761da82989eab0f646af4f4b806e00d46a24981994a24223b2c7651312))))) (q (q (q (ReplayFast.packedGroup 6 0x14a43ca8c25128a03845aa8b79110614fc7d787b112d616343e787d308aa0acc0d084eb1e9140661e589e30f7a284c603806d00d640648138795128a2d545bc8bb50f6a171c2e289f3205227ac3a88402a053269c052896d159a2bba813c3cb204d405e80b83cb20321b9c813c7bd1abe284a80cc38513c5405e29a8c4d0dce1ef45098c071abe0f4c1f189ef0ea227aa809c0d3196a3c5619888aa9a030f4c3d94c4d93c60dcc1bf838713d6279c1118c4c98e70f94214488789c613c43b047bd8c2a301c05a80b10126024404a901718e61f743ef8a0f1416404c2fb863f0ae615ac4f189f713e6319c4a2894f16aa2ed44018d011b0217fc3008f150f7a1c1450387230fa2221c56c4f158f920e1460389a7014a25b41e5901913d60fcc4f7840d1e3a10ac21481c906063c5280fc4ab0b3531ce80f80b50162405c32185f718e540963968ac0956b1ab455a5023860a10c280fd0170f8540763928a029a0302c480b80b5202617dc31f8d010ad627da680d017202617dc505901f140e1c8c80e86e70f7a1e44503894510321f4463a840715b227bc68083c104ee1b3c810c48b0b35407650387230162405c05a863f180e024c04880950f920f2c3c8894516aa2ed463a89ef07e63b3c1bc901ca03f405c6a4806d00d6407c4f783fd081a1f443928cd71405407e80b8d4907961c1405880b50bee18fc6038093012202541f98ecf06f21e4c4a28b55176a407680c857313c5406e05a80b10c0a18fa80cc0e315de3a341a250178b9e0efa80accf513dd404e3e99011881a403e4f7900d8656327e603878c992332441c28c9e964f0d5c0648be295df0dfc57780e3164d402e0e28620a013112402a5007855a10a2802c37104ca0daa801c5d5077d40060b283c696932d243ca4fff816202bc1b9810d0271301e603865b0cba22ac32b809500aa3ff608c8568980f17dc3e786570cb2301a7fdc5b30f613fe64b7842a9fef05942d14ff59a0e16f44958b7916f53c362b88f0c9fe702cc057823d071e09ca61cc31918713fc62cf8d809fdf166c6c04fed81fa15427f5c70708ba1b74281844a9fd31aec1c887a49fcf0fcc19283c09fcb200c2144fe386da01d41b54fe18326303c7efc02102053f7670383a49fb70a5c3714fd386ae0d4c0c88fd29fb30c941a98fd787de0fc403e4fd5864e19741ab83530cfa19fc0c884d91fa70b2403e4b9785a22e5a1eec7b10f6a1bcc1ee8c30959b114429e8345067e0ac40f3831b15993f4632e86809f9f15b42a74fcd89b6065403e45318a5e14c27e5c3251e7d3f267e285e518322c247e3c3f50f893f163e387c307ee2c221fdcac907f61f1a7e1c6b1047708ec35041779bae187c310850b02ee2b527dccc230f6a2e8e30c8ba29ea71f445d0801705a62b027a2c06912461bda7a0cf450b3d3cf64f1801b003a00644734f25839a16fc3104b0d8e42293a009c01316193b2e0098f3c9d5b004c7924e35802638d25c4c013171139e60098f409ab3004c6ac4e6180263b2a5bac01316e92e4e0098b9289ab004c26a4d198026346272fc0131cf138de0098eac9ab7004c72f4d11802638da687c0131cc130d60098c349823004c6084afb80262bea67dc01319f50266009809893bf004c4ef40978026025a022c0130089259e00989668137004c04d40478026011a024c0130091258e00989629a07004c6884be180262f8260cc0131a1d2b5e0098ad697ff004c6ad4be38026340a5d7c01318312c260098bae922f004c48b4af580262c2256fc01315bd01f6009807c9593004c5644adb80262b6a102c5a3040a16924e9c19503120f121a5c34b0faa24c21a5c34b115b004c4e9434b80262424456834b0e1e009438289250dce1e2c02380490f22252c4978af50aaa19cc35188e50e421d8478f8517126d2bd600988ad06961c644c0809b0e0a12bc4558b89012e06140c885a30f8e18c43094981802601140248568915b2424009834b11561eec3e08c19004a177c49b85a70026011402485690faa17dc65589308697004c022804917fe00941a585a70bbe24dc3ea89310f22253448185690bee26023eac0131f710d2e5ff80250f161f0c57a88ad06961f7449b8f791ea617e43ea434b8f922ffc012893106961e444a6890317c53f0626584ac97c73c7c5f189369ebb0aec7ae4fbf85820c4a1a5c34b1f7e23dc5da894517f12bd600987c917fe00943c5809715ea17dc7bc8f530fad3efe1e5831501ae0d2c47b8fbb86f20cfa7dcc56d13a52ffe009804500923ee449b8fbb0f861f243ed83cb12623d4c5ff88e71f7b0e140e78ba295eb167c57a818702cd3eee00985d51f72025c02280490136184c2b44fb98bbe3ede3ef87c297c7004c02280490ad22ffc2fb88e717c624227d9c2b905313de60098f789ef706240b44e4589c639127bcc71f0e4a258c4724f65802601140238b1a9e971cec3454bb39766150a78cc11b06d53af675e8b109e2f177c78f44e1809638a427084849c931ac45e94e0f823637de308856299a7169c6104b718e4a1d9a5afc1151ed525d60258974969f18043e94b29881a3caa4d0c3eb01be0d124cec4f500a926662038f2a932b142417b877a932304245af4989839e049a4c2cb6f0a3925d623384848ff71d2459447658fba34fa039c5bd1f1a1e1c6144071880e0daa01bc41115a9) (q (ReplayFast.packedGroup 6 0x19fc10481ef13fe33944f3830518c224b44338b6713c6310e2ba83990f512d9e025838104b92c4e37389eb140e351c0f78c4313fd27ae373870516251da6603876914161ad435b86a9141e279c4888b6706e60df41c389eb13c60c8c08a8c550d0207dc7f14b678ed2282c48886b50d521adc4f38c07012631244f58681043a091c5b38c55864604541c5836c96cf278c0258a0f03de27fc1d08323039e1e444a68bab025604b408480d706e21554203857f16cd31263b48a0b12221ad435486b7066a31245078797129a2eac4f38c0700da02543408c93044e008c0fb805518aa04541b88ea70ad131564fb81ef13c615fc071804b198131261d08c0700da01ac340854f0aaa089c2b78c3b803e0402488c6e70e1e2c4a3b4c3a10ed2283c35c86ab1f9e280c4fb8c49114624b448889e7012a024c0488ecf207a07bc4ff85171c9630ec0258833171a231424383050ece1a1c12d491187423f3c4f3809312220c8c1c68c8118ca08741238fe306d2326c20383550796372a624c769141e1ae44888769141e1ae435583a11f9e315420e8867106207bc4ff89f71406279c28b8e4b06460e34640804b1c5211542288c650412087412e82591fc60c041158109189204a2632c32317c62c9c00f8fe298ab20c44fb8c3b93ce025404980911d9e07bc4ff8e4b01c6073c601476997e21da2589c0af14251da60f789ff0f1e145c3ac83a10ed21b9c3f487c314261ba437986f5140e0e840f789ff180e024c0488095134e17dc2fc8d810b36167c25590130f19269e0f789ff170623fc4d380a512da20d431287cf0fe2005c8124769925a07bc4ff85170ec21da418289e70d5a40724b8c38d06a524464f383811c9502be0578c9e816316f455f40af816202540498091015e283c1918ecf1eaa0254049809106f23b3a09cc3d912e102be1978323015e279c0f789ff122227dc2de8c070126024404a8ecf192632044f180e318762c4c33f844d1bf202bc4f38c8113c624444fb809501260244767831502723a1a589c6b50d56282c4f98b13140530ee1bd80e303de27fc18a85bd134e02944b688dd111230a42a38c651a96315422a89f2815f24440358c3b020a02ba632c31501c60d0c09cc3d901630cac4f740af812a024c0488c3b1d9e1ae418a891113ee07bc4ff83e3158a256c44480af06e60e6c7c689e2815f0c5405980b1015e09d413982090686038c4f18365027124466328911141e0e446328911141e15b46ba4c3b8d7202cc0578c3a9d4f17dc5ce49119d4e278c04a8093012224447678c270b122512753cff318ca414c10b88ab01e23ffc75350539fe6319405980af20a603c4455838f046a09ba829d05306e63a9e6118095012602444888ea6a0a702c4057856f0281414607e904f872a0d5a488cc6504463fcc4888791128a2de43d983cb201b0e241a94ff39fe6280c0f789ff18ca301c035802108be0e842a785550ade27cc3c881011296088c497867f0d6e36ec5054ff398ca1ab40498091012a327c8278ecf201a27bc82684751fe6256c50789e3174a309a7f8c1ef13fe024c04880950bee17e41d08ff0a09f244422f8ce49877088c61d504d87b21eca825c39b0f5131964f38c65141e301c3c6809301220254195832313de3b3c1be8f5498cb15b46324b6384522d8a753cac51d9d31964f38c651562280c7538a0b1db31ad43d44ea783de27fc4f98c8113c60e8428b8ea7162707bc4ff8517125a2c4a632cc8118c93a9e20e8ed91f9d319663289e303de27fc0e7837313e6279c02583a1158a256c4188ea7025941261f987c89137226c1f6504781fa1552822c2970dbd410e11a8368a083007c08242d1885610c4168830696fb2df43c8503f8042040281ec37b1c9540c60f789ff0126024404a85f70bf23604818859ea0770ab41598430a073131c26086269d5f17ec75750378bfa40d620887d2a06723747d65031895640b2808d0110fa101ce1bb80729d3b0c8c74e502f87061e4a816c09100d640b400f829702cd40b6049806d1156059414c502b888e01521dfc6ff0f8507be0f789f7201a27bc1df80b5016215ac70e863ea05305e4215501b98020c1a69ac5b90b6e1fc23dec7550dbd0efe0f789f70b960efa0f7c1ef0ae61ef2674c3e71923171c3da4ad98b8a115429f47bd99d2283c3de8a1303de14d405a80b1015e024c048806d00d602541d0901b0c7e36042fb85b30a5232443e98115071604ec2028d3515b1324664880b1015e050406b8c2499d332040f742fd85fa33a2813c6f506061d8a6bdc36b1af60dba80cc6ab0f49405e2038b2a9e1b038c1a24cb18dea1ecc155876297a3103c5e8480180960e0440041ef93c61ef450980b50162024c0488095074207bc50785711e1a18fc3f085f70c0a282c6c08f4913d62f943558cb0977711345dd4f498b66038c65acc21189b2f5c7d641ef83de27ca566c06911f107be4f18535203231340488093012a405c7a481ef1b020e843de8a13159a27ac603859f0f1a0c9465a4acd8f2a25145da8b7916aa269c052896d07c62bbc6108ac508aa171c56641ef8f7a284c29485b3180e1e5461289451296250c0718b5516f22e344f5853f1f5e1ec4226845508a20acc3408c490412088c4f3804b04b207bc0f688449e931ef450989a7014a024c048896d012a17dc3028d810b66) (ReplayFast.packedGroup 6 0x214481ec72b12ed214620a83db10a2205c1ee4d359e3a25145bc83db0fa62e843008817158234d41ee42938526006a58ecb1d186540c61fc8358a05b192c55d502b848608d435e5025878e06d40b4501d882e006a80ac7c920270fdc1fa807ca0231f1c3e183f71711401e2468ad49f931f7c7e44fcd8566401a7d2c2af1f4901ae0358fcc9fa701ac7e94fd980d63f627e4c06b1f913f160358fc49fab01ac7ea401380d6004a765c06b1d953ab60358eac971301ac5c44e7980d639e26acc06b1ab139860358e6096eb01ac5ba4b9380d62e4a26ac06b09a934660358d189cbf01ac72f4def80d637ba6adc06b1ab5343e0358d0e986b01ac61a4c1180d6304257dc06b15f533ee0358cfa93bf01ac4ef401b80d6006a00cc06b00310076035801c9a0701ac6814be180d62f82689c06b1a2530660358c1895af01ac56b4bff80d62ffa59dc06b167524fe035893e975f01ac5d74b0980d62c2248bc06b122d2bd60358af480a701ac0294b0180d62c0203ec06b00f92b260358ac895b701ac56d4f7b878e0f040da8f7aa01f01ac0528019003a006c02486a4a00701ac2eb85d300f93ffe07e8ff3831e15427c7c38b01fa3e3a7f8c06b00a609ba7f7c38f1b8d3fae1bb80d89fb7196c32e893090eb01ac00e88749faf1fbc3f8831913c53f0e03582231e2219fc26c8fd29f6701ac7eb4f8f9e7e0d5c7c6c2c51f0706542014f6985920b1c1ad4825904a21227aec06b15921b7a4ffc06b06da1a8c4ff86a09eab06246404d5d837a35726f0cd531bc21892285c4690a16121a7a6c06b0bba178403e4f478dc61b7417682989e2b01ac00d8019003a2332743c2eb05310fee03583fb0f85399e0c983549ccb13ec22384ac9ca7008c253829a9c9f04641b84e4d842e3032640c1b31901392e0c581d89c8b1ba45274df9837a37e271ac6a90d4137e60da859e9bd705741e34de3851e1b7a6e1c3e5060610a26dac857042136ce2c8858d03463e0a185c30b0ef9366e08b80969a2306e406a44c989e61322675c0091485339e15b8310998315c42b04cbd848a1a8264fc72f149d326e16283c0983b21e43e987cf0b1a0b7c2758c1c99273d1c3d84c8380ee17d2640c0cf02cd301e03580191c692f8e17586e4979329f45268a9300e6288a586ca51161a29325e3cd4114f616cc5434af3839e3d346144a1384720da24c4c0e306ee2622507c1910809282e1c883c903fe091a503c06b0036007400c893a9407200c6b949ff83722c024fbc2f10149269608d8562814b01ac05240c5849203123a7c52913ed001619a80048933199424c474d865e26922f7c74d01421d3a2f5c5eb00f217ba4fbc3171ca507ce19a81f293e700fc6f1449989323faa4f7c3171ed127ae1c28f8e85f7264c17d49e786ee3e324f1c3751b85276e3888db4934f14144ed49918e8e3f0a4b6c0ad1c89258e0208e4c9223199c7ed490f854e3992455c65b1b351da61748e6688eb13ec81543bd84063d721d0c1f91f65081632f8e4e83df01ac00d8019003a239205ac06b0032007400d8962816728fc11e8aa0815f01ac5e340a58036344204ac2270d01024e41b88e280d701ac4f94091803e08745f1406f9062219c095899104b101ae0378a0f00d6244405980b50d6a1dec38f901080df07bc037878f00d6244460380b501661f943be871f18ea4052037c1ef13fe01ac4888475180e024c048809500de0e843e483f313de326463a85f70bf21c7c6c0859b0b3e30dc221902d0dbd01be03581ef0f5a301c0498091012a3b3c03786b71bd64052037c06b19ce283c3c88945176a2444603867d041230cc807406d8bf2232a035c475040a117c4f181ef180e01b4035806f20061f243e187e9014a1aac33e878d197a07ec1fe83331155029604a8475173207bc4f1806f040a400c3e187e90f92117c2b68c6b180e01b403585650f1a32f40648f1507f901be5058475040a117c4f1809500de02bc256890f014902be5058a131902281c05786f50de607bc3f38475040a117c4f189ff0a2e301c052871f0e4a1b7c501902d1fe22f245078791174a269a052c2051416284c6408a0703de1f9c4f180a5141e1f3c1d08bc90ed1029650580af0dea1bcc0f789ff0a2e11d422680a512da1e443e8894b174a103c7af88c5134e170c72a847e840b11d40378463088600840f789ff13ee278c5058517089a301c0498091012a279c6c083bd140e320450989eb0f1a02440358c83040927ae1d087c8877b0244049809503de27fc23a844d1416145c4fb89e300de118c22189e71b02008c603806d0dc60a643c683bd0409279e2fc85290b5236ca4f1c9e313ce283a4f1c9eb140e01bc37381ef13fe282c28b8475012602541d0875313c611d422f8c0715e5278e231844113c5320637480ae93c736744f14c618f6a18841598c49802e05da620c5f90b5a187a4f3c1ef13fe1b9c48889eb1416281c28b89e696270cf41a2831b01d11da66038093012a1d5436f90310db911d660387690cf6244450584751626283a4f3c791129624bc620447583de27fc60387690cf62444505851713d6281c37383a108ea278e501864b14161c840f789ff0126024404a8761125620643658c71091617dc2fc8fee88eb1da44f18475180e19ec48889eb0cfe024c04a8dd303ee33aa4f1cc070ed219ec4888a0b0dce))) (q (ReplayFast.packedGroup 6 0x4276197909c83571f8c32181ab03b1457e1ec83aaa2bb159406488aca2b7199c14986dea2b3055c0b08e3b9c7601f28abc1b302c20dc40ff8096a1470dc41b490a30089455603e829901ea02628a9c5650f1a04643338044a29f166c8a785a29c7738ec04b5151a16a00448a7c1b721d145361228370a297183c30885650e9a301c71088aca2931034533514794ca10348695145881a29828a1c01902cd45063e8913fa27e1c943918a9ca27f2a7c3978aa4a27b0bac17282ca9f2b105c1958f94a277111467a5139851e1b8a89bc66b0f1944a679586ef0e6e0bea1ddd117077537e61928df8a20343b414786df0dc612a43aa4d6b8372301a6b4c91707ea397a5f3c6e90e42270a1ddc3bb0cd62f9c8768d69004635ac4d381bd003935a61dd912317ce19ac8769129200644040de8d692205448e2a48c0ea2032f9c33583bb181e15342a4900321da448c6b49100a26b29946638a529ad700842558d6aa263174403e4be79d4e2f9a883d131220e1ec2899c327065222b25f3c3bb17ce00842218d6aa1ab435453f5131998e44be5288b7b149d44b605786a6a2570d641a9838b020543567958a7c9cd3064c0ca835897cf0eec2d391290b9615242ea8be71cd2447c35c86ab001229845338a5d14be298c52b912b16f539a62ea85cb0a9a19dc2d3840721aa1af488a8e69225944561c48beea1ab1ab42e5840719ae44525f3c3bb225219dc35b86a90d6a172c2a6840721a62f9c2ea85cb0b4e101c1918f8f06b20f2c86a512d954e2abc54c8a7515422aac84c912b9a46341a894cc0f0775449e52c81f3148d39a67348791128a1f445bc8b0d198e4442892c38b17dd448e77591209ad30a3400d86671ad144860dc81b5012e0cbc06a511f8fce2f02873c32d065e026a86ac791128a2de43da8a9b1f7a28aa6b5c5a5031206d40b343bb880e43546b58b650b3e0eec08f43b19a920fd41fb83b100fa132c3714df99f660d626b5d0e71bf243543358ea721da101c2cf8d6b02ce01dc743911d96561b7a6b5cd6b0031446e889846300f63d1a88cc01909fa3fda88bc66b19e942665328aa7155e2aac84c8a52a22b00245308d6d14c532e61948cb888773cac52f831707b210ec82640b58ea602d2889c4cb0886118a87fc56321fe1582888ca5f0e4a298a887cc07173215a2886ca6514a60c5c1d3510b94ce07cc52a510981e603524b9c323164e0db2000c00112e5441e53086e914c514ee18b853a9feb438c88381f314b2298452b8a5f14c63fd452e510794a229345228a4b149e3fd452350fb8f1a167c2cd80d3220d435687d90e7216a059486a9107986e110c04d4e07874e381c62b51058ad6440287ed0fd0b41327e64f8a4ca207183c00e8019115944062b18561180e43fe08c846f009143f68748550a1f737e420d8ea7014230dc2cd50f995521cbc55150f7872a0d5287ac4d10a4543ce0c38c80a1d3032c87450f180f201ec20150e7a1ce37e400d90f121ce30dc86a50f18cce43b2877ca6514b23d9c50c50ed85e60bac36f50eb947e29940628a52a1d306140b350e7813e435c872c0a10835438e0048a6697cf002452f8f2b14c12ece196878c827f0c5c5f3413d97661e42082c13d027e062c08250e18c961a2a86fca9314be29340fa8a22a1bb298c5288a97102a289a86dca7f0c9629f286ccb4d15591676011801f0b3a059c03c8462a1af0cc457850d59d4e166a869caa71e562a82758ceb1154d43465538cd91541433e1cb8352a19b198c3c650cb8fd21f0a864c3f700f93de62688462840b3de43928723040a2392863c4bf1d89431626d86dc93bf01f425189dea1870c9436f870117fe37ae7d98deaa183175c63550bf954616cc54450bd8cae15942b18501201107160e286212177069c09550b9845a1cce399868aa16f0fe438b87c49f630c947d850b59e8230dc2d1495392a61552859c77d0eee0b8415b86b7062142c635b8fc2a15f1e2c1ab50ad822e15a2855c6570d5a2eee10b8b0688ff24bc4628761177611fa854c56f1fd9429e2b78fa101fa154426b8d031d96087c1ad4fa181fa3e82852c6570d5a1a826c3c1471b0d372e1c18dcaa14704341ce50a1865e0cb41a5509f8dd2270a6d0c96f1b4142761968096a1370f241748370a1330f646a1509784720dc2080c5531356040284ac23906dd424e318862d0a9d42467a6855120d60402847c11106dd42362388048a1170f8c215507988e6344c20b841920f12ad632b8ab49cb7396c1b85069823241a273fc1c91cfd42263a58749180d0b0e3bf877705860c42843c857101d42165f0877aa10712ac7a34fe59fca2582840c3230712347a83fc3051a4d41f623884730032012283dc3230712418a83cd00f016a1a4c2b45077848a356c2b450758172042a839c6e71cd90c4e1398271057e0c4a838c3230712284a837c07d20db11842a7506b80f2062c292863ea0d3198c3308044975b0e1c0258799175a04a2833c38700962db2832c5791e9a15427c2c7371f09418e11e836ca0c316cc2c84f978b3e166c0ae84a300f93a2e1f188a312b63e5c2158ac518420ab47a981791d15417e214905d977e0cf26abc3f51aad416e1c887a8a0b30e241918fd2a0af0e1451250558f8a1f0c2f38ecaa0a70c1474847158f8e1f0c38a8eca9a6b3f343f88f5290a325145bc8f1d1a6a) (q (ReplayFast.packedGroup 6 0xf028c1d13b22a900ce76f803322c60072482c9050dc546065fd89de9a5b0cc46964f89a30616648b080330bee1ef41e4828f052a01f40c88f89230244623dec333076a02643de4b058bee452c2cc8b050785460e2d183b90dc545861989160a30306ec06a517f91ca3364492517d8cbe33d2582c333040b009410287ce90171ba45828d42816b026404d809701691b3e4a2894b16f220644978d4316f61ba40bf87630d9a1b3c1558651101545ae7848a80a2cf2064366516587c6350a8b0c297079145662308df8a2af16f453f5155a22e00e28a8c9110136452e36e91630ea944d68a78550a23745a47f14f8fa29e42d461b809f21d100e601c866b0d6a1ae488d917e9e132ab42de8a969c37459c5514ba786b20d4c1cc8102807300e45d385d5181d36862fb8630974f00e4891866b1c361aa43568ba71556299451f8aaf0b4e103478491351b42294a5d3ce1b0072448c33586a90d5a169c5d38f09a2661e3270dc0392246169c33b8e1b0d6e303c2a685cb1f1e299454c8a3f155e2e3c64c896110063c242994f8f8b963e3a895c561223b11945a84f8f8b4e3e3c004879114ce25145bc81349f1f169c899835906ae0f2c1b98793128a253c5bc88030f6a299c54d8f8f18ae28aa70dce1b15422aac39290a198ea299270dc0390b4e19dc60786bd0a9a386a815cbf70f69386e88a8791128a2de409a8d8f9c36299a5d3cd790f2625145bc910b026b1ed41e98c21148504be1e983e3148500e601c87c3025e1aa43f480390cd6167409a47718462012c0e8412f825e451c09780390f861f243b88ba708c242d4765818719021fa435b8d7900121e4c5308a5f12961cbc5f5caeb0f9e2fac5a84ba78cd6444c2d18edf230a1e323b8c12f00721f0c22685810c2a1f7c09a91510b3630dc89f8791129623145758ccf0fa21f3c8a2902b035504d688986050b3504be09780390cd60eec09a859da1421e32097c0390cd604bc35b91650f861f243f4803300aa460a0eec277223904be3e187c90cee19ac1dd86bd0eda1dc436f84cb22260aec7658c350ed2061c0c8859f002215bc2ad839d06dd00e60ee86a90d6e04bc01c8677077611342ce8ba7223600245328a6114ae28bc5338a5d14be290c3978d8f0f9e25144a585f716f223144c68a191c52185c610511b8cd63272887ca931652297287eca6115522a5451d8f0914491676231859d0bee1814307805521fa00245308cd914bd43f603c832321fa0e2c2bf90f10aca046489550fd8646371c632459d88c601e4889859d0b42320467f856906e201540508246a1f71cbc5a889cf0f9e010416d84ed03523902098c36902620dc287ac40d14ad40ae26f8b51139e3cac02081a905b6390278ac179086139162fb8e1d8f9e1f4c70e91449c770294603836e9c3b1cbc0d54bb38a0201525a1c791168638a25d3c6050ad643f461b84fb0ac1191e37487628c670f2c06b835883bb04bc01c866b0776077435e86330c8d281e72586408c8f4014196832f21f6387446641dd8cd60eec0ee863382322ecc02241dd83ba343c05a90e706e118c689f87ce8c5f00048c3430994c2273c52f429994c607cc528428994c207cc5274203819e01120ffce4514a1077667c824501320cbc1b841b7801229720d6ca6714ba16f452c41ab881a297a097c039013e30dc76f40398cd604bc01980390cee06b40ee90f5036e1f940d541dd806606dc36f915b03ba167c0ff855122aa387478a41ff8c6218bc0d541dd853230d41449142836f1c7c3a18c751e2906b6335909d0f1906ae85986de825f00e433583bb2226446c36e86e303fe1d04149820322ae04bc1b8419781f64192019c4a9006500e601c866b0d5a335c8bf41359ace444c88d916b0dc60cb467c9157025f06ec2d040398072458433b866b07761af48b28461025e152c09a81970356009e2548026835717dc0c1856f03ba06aa0cbc09f013a42740d881bb036e1d5406a81971c7504d62cf859b095211d48ac910f1ffa1e341968098825f15448a784a908ea04bc2cf856522960d748a9412fa2b243a201cc7e30cd60eec01c86ad1ace04d42308cd70f1a149484e832d065e259c0978579073904d66b38463223645ac2688cf90c1206b432140398fc6458433b866b07761af48b2846122fa4604292900d025e152c2bc81350c6606ac00d8a0700323c54767840d01462274498803906f22e9c74541aba2c616640cb807d05120c24165418399323c5209ac7e30b3e190c0c181aa825f15443238e4b026a03c4097836f2056011a806c3232019461e1eb8ec4a30718142b59182a2cb444c231911b0dba1b8c8b18079003e459404f8754a30b061c67f51838b3e43cc2b3517fa2fe1e328c0d17d0c1245642cf517f865a0cbc46681f311ed45f625486070b3545861ff8cd707fe0c8c87886770cd6118c35e9115229e064407b84a908060aec8b087bca2f70e940d0814ea2f31d9c1568760a2ef28746df8a32a2eb408c51c428187560e9c16b8280a2e73f5c5605171952a2b4c549429980ee056c04c8298a2df038c09e516d9b0627f28b5d1132236458c00d50efa1de290a8b4c0c9008945468a886310f85459e2de8a92a2cb059c14985050b4145568b184a322b61b7c1449154a2c71b7417686e2a2c30a2404c82338466081a8acc09d0eaa45620b0c161012d) (ReplayFast.packedGroup 6 0xdcc1c58cfd228a28946af87b5085210ac0e484c71a691b664a58aeb14be298431ac72f16a21f3c23285f70b2b465464e443b8ce600e2184c0a30d6e16041848a1115462abc5548a4114aa438c1be861508761e4a184d1470b020c244f48a43149e293400486150f2210ee4a58aeb21f50c263c88581128a252c5d28b79176a220457583090012331c8268615098e165421d89e521f628ea21dc3d9062e1034700837d1e561f443e98ba1166a0f5c50289d11edd0c264a58aeb128a2de45d2897f13da295c52f8a2f14c20c24397843b16a21f3c23284ed08ce17dc0d489f3063615a449c8109022a02fc5d68a188b2b165454e459986f604a22cac40d08750a2e6b081348147009c3348cf4804f00e401380a30cb21a040d281ef09ba466414589171a920fdc03e84a31fee4542145c659058a44041458d4889bb196435b876d12821b7a0f7cd690f85028e0f780a3227e009c2ca90cb122e0fd4617878b0786059426e459583de028c01385cf227e165426ec65d0cb645fc2fb9180875f106480e41ef804e00e434080a3227e07bc10b822104c609ac48b87c321961f241fb807d09ba16641d78b8115ca01141b6459992ce16565c08ae489bb44c424f86351c8507be35e80a399ea1e2c01380a31fb62a9c55081ef076717dc66c41ef82ca2b9448b90d3080e3cd2051ccf5004e028c82481ef0bee16545ce8b9a83df197432d889d0db1028e67a866d0cba196c3c580271f921adc01c83b30bee183c05187c30f921dd41fb83f500fa13742cc917f11ae10640f748d787923e0485140a38b4e245c2ea859507ea3cd46ae8ed3227a25144a5894d00322d54575890301450ece32e865b0f16227436c8ae50f92167c89c804707660dc236cd0090bb21b648c8489d81361d560b285a508ea3ff2115c333200106968248225122d028e492890911ca227405188d7126e23dc49e8b51139e3cac20884530455009e01c81a5231619643aa89d31262009c58290ed037a21d23aac6590662244414b918f094612a436f821b00fa1d540ae90ed22c124c68cc8df31261274e8c58659034a00e4657918b0cb206944e98ea7160b009c8a584ab0b32164c25191611f122c124e9c791231619640d280391efa46646f9919b127645445518aad052e086c25187251f2e01f43e8840713a5466e01c81a523163df44a28b790cb246646f991512336128c254829704361b7c7cb807d0eaa43b44e94df3866605947478ae50b4a440487684a3095201f46f98018a33700e48cc88f7013602643aa86df051e334c7cb51998956112c36e85032295463e4888297040e12a436f82f10ea9462e0d28cf51b421e2c89f9181185e3a3a8c0c65d0cb6463a898c59f0b36057424f807ca1a32aa46628aac9d1f05945728f35078616948018de1032a395e26685f487e300e434041a5a316069432c86b70072395c34082250bee19645b28407230205741f88c949caf19644ac8bfd0dbd37ce0dc8df290eb006443a4df3832603524e3c743138d37862e691309937326c1134dd788ea15a26c6c01d180e3daa630c4a90e821b72624c3e91d1d06968c585f70d6e00e4302860f0c2206941928c6121a23e8429a86050bee1e444a2894b129a2e945bc88c51756240c3e787d322da0b7c6c687350e5e27344c98aa3147229bc5498a23106a375c1c3804b1892395c6f0855505f6035c378812d0c3a1ec26c6c6050bee45b44e88997155229c454a8c490aaa03dc3c6865b0cba2492630d18b0bee18148688791128a25345d28b7912061f3c3e98c6105be1cd43978aa314de29f454988351c36317c6f986210de2071c17d41a5834a43420f7c417003106966c69199140227344c98aa3147229bc54e8a4d152607bc1be82cd0f2e1f3c4a2894d16f2240c40687d3189206942a785550ade035c5d68a22a333363429a8791128a252c4a68ba516f223145d589030f9e1f4c5ee916d05be327c39789d1132e2aa45388a3b152a20d46eb8c490a9e15542b780d7144a2eb40258c03034a3784560861d0fe20fa43da4c498fa61f3c16f85a720061ed4310829f189136368688791128a25345bc89030f9e1f4c8b682df193e318439789cd13262a8c53e8a93101a386c6c64c618fa61f3c16f916d13a2265c5548a7114fe2a542de8c6118bd465e1128df8a31733d432d865d231646567fe9190903f2bac4e7422b9d0a119c4f9420b84160c64115881ea327129400e4c8380f6320a8c8d1390ad1463e89c80490ad1463664a83c705d60a6a87dd0fb1e5544a600b9128a30b11d42d281652309462e23a869b009146262b48119230b33d489cc65b0cba0112891c01d02c6169288bc3e314a51ff63fe90e087772a8c55491491e550a265b787668073445c01c844307760a2422085a5031232042b447bd94f6145c53445979842293a222cdf9064a0ae48c2428ba2720a3c2cb84a905163cd43de83c48777448c1dd9187231611142208da10bee46228c5d123077611142fb86a919ea3872891c3bb17fa2ae21ddc289077600e426b84630b2a448c801828b1e6a0ccc456428b86620a2c1e45189848a2fec35351878c1e184400e5157a2ae2a528aacaa9152a28945278cfd228a35ca144d15508860a242cd5183898e1eca144d1550886460c22280330bee461c72286ad19ae0a646388288a30f1aa472251859f66)))) (q (q (ReplayFast.packedGroup 6 0x19b604b809b013231ba334c66d0cd21dd28ddc5cb0aee153a8dcc56d223d227601386b9071a227245fc8bf0d1102461938090a36f1c1c5194c538412314a8dac57d1b113d567aa8562a3671ad401351b18ada2f028d7ca59235b469463a51ab862a224a8d4c57117623d562b084751ea9469e3978a70a34b1cbc53f51318e3244c27aac59b1eaa1692494c763160624a28d1c71b04361a028d0c2250d01467e52e8a591486262450c50e789fe12ba67fccff21ce01e42575115952a073c51244a5844644520b3c09f004212940b385a4a33b0b148cdc18700f93a3e48b87bf1d1d463e1e68a5091b7033c46d85a5099a167a8a1d01f190622c2568c2b915a122c6255901f116239824e5c64b139510d621a8688a18b128c8624c618cb23182637d143003a31ba8c5c04b060d00ce33284ab0065453e8a78554a3031e1c695517f8aa2153c8a8ce172169451e521837f143144f6147822aa26317643e15129858a0b0413740c197420302880cac90f9137161bc8a4c9ac705746b18dc4a1ff0c8c1268c551b8e183c30880ae9ed33da480150fb86f2285a869caad1b72299a0c6c18b031a0d52864ca191b72289a59dcb3b0f85244629680e68e031c044884e578b4a064c72b50bb86620f1a841c2eb078541fe4378f2ea0870f341bc8428a053297418b8a4aa04302b40548626a03b0cb482150019932290a7edc71f18e93e260f5822e9f030fbc10f832506a53df652783d914c13dbe1e5900c9d1f087c8064e878f6241340d64e439c86006a730c0230cca420a721c74322b5254633284ab12a1244625189109c03128c0c9807c9be724f42de89369bd71f4420383c89a230ccc7478d11003137161928deb00f933ee333833119f535a61998e8e9ac3256c7458037881e00da6abc22906d121d620c841710e931ce1928fb318e534d605480ab085d341e6398d57219133f676587c8995f234428d4c7387860f040ae8c72992317ec2fe8ac10fe2170c1f387b498e70a3c03e4b47929e200c4a28b7907ce40a43da4b05808200fc3464acf922e3e5a4e9c2ff18e5259e1f58c9092b3005c312403799d200da498c3e10855242654f89cf1549165682c90f1201913761c183851429077652f872f14c1028e07b8554804f10ec0ee85950e0a196434080272332028c26e8217044209ac7a389170946352403e818712121c7c36f8e870e9a259a484c7cf0bee167a2cac5950146299401386d88fdf31d452c4595804e44fc05181dd17e2246c70e91410b2a17dc0d591450dce2e2432586cb0bb640822cac59509b918d663a8a428b2b028c0139141228a06ac32590f5080e38742fb913f03ba10ec2ca87e90f86245c11086350d0116562c0861517da06a44978aeb0d121a2c020846905b6390475d8a0889bb1af4013c1dd08761c3c01384dd0b2a19643408225043a245c7a38d4909463b2a2cac1dd0e1e009c26e89090d6e38742fb8323113a32742ca8af1071611d4804859b21fe17542bf44dd83ba242438780270d6e10ec26e800912fe26e44f68a6514be290c5178a5714c229746bc8ed30e5e192c4a2894b12861f3c5da8aeb0bee17f42fd8b511d3242e4560846508ce3ff48c887ef0d020c6c1048845017e0d0226ec70f0cb21a0426e87c31cbe0b1448b49098e1e173c7db422d8b8e171461841dd83ba2a841168aab0e4a028c85048b18b4a062473c470787a641fa0eec1dd064608b421d8707071222c446bc2230cb2398434048b1a28218c420385f70c6a3272086c10d00891dd6191868106ae196c32e911a8e0f08b435e46758cea1c1c7e94309910e13b44968ca316a107763c880a3045a0c243ba86590f1a0c5420681dc8eeb196421d8a670f22298c52f8725128a2de43e785f70f1a0cb419788cd203e46642d38ace83bb1f447418e09128a2de45d283d9209a1b9c0ee4309814608b418486d9a27e31d2367c46916a118d63c5918102324012184d13f0b0225fc4dc89ed14ce295c52f8a6314c2290c184837f1432005452e8791168e341a184c6e90f261f3c79987d10a2e144c28681a90d9e0b5c720422d845a0c24317c659193908b605183090dfa1adc21d822d0c5d0eee3fc88d5077518be5328659081a18d43e841dd912a07741d2422d81460c2437e865918c21adc21d822c85170f6418b83a4845b160411689dd14222a8c5338a4114ee2954871840d06fa18543c98015129a28ac5d5804b0fa21f4c5d0873b1c82094e00b90ba845b16041168a011472293452f83d9062e0df400487930c2a00544a2894d14462de45da8bab1ece331c8268dc5098e18ba116c659045a00243028c750e3e1b7425584751ffa15a408d915b008908b632c8635148628bc1be8793129623145c68a5713da26e44bf87cf0fa217dc1298a5d045a28644c681ad051508b62fd81a906fa1e4c4a68903129623145c6894516f2012c1168ac111622b146108f9f039e40e430b8d5284a706a44f689b90b02185400a8a19009608b47208b6f08d2121a116c22d04a518d638f89590dbd0eee2428487097a1472184c0a307760c2405191470f221b644a78803128a2de435b8635153a1dd444ec323193a196c32e866d223642ba3bac373071606ac5118c7507a6340421581c91f9a2e84894463592962bac31a899713a228144a78803128a2de41918c9d0cb6197449281191fc6) (q (ReplayFast.packedGroup 6 0x196c3c581a5234615d44728d8d0bb2176c48b8c0f20262e2472f822b0f360ae43414d8d82ca2b947fb860f0ab612bc06a8079020d2496110868291cb2494472809b0132025c1d98d8c91b733d432e865b0f1606948d188ad02ca236c3078611003247148e3c1652366046420b80d50786064408351c5872235d246dc5610ac6236c27d85a4a3870b9c13951b78666046420b8419014a0db25f9c11517e546ce1958e63022a0e4c6e3860f075e3f8a8d7c0af06d946a6022804706d9468e32c8cf4a27b12a42d150cf9b9e1e02861c223219d3fd620382771fcd3d967fa8a968e030c9433382971eca430c3a0801b02c60f1c3808fb29ecb1d0c14a90c29ac70fcc6b1913d1ec9358e48b90490e16358a862d0c500f9464e03c80770e39463603b822515e9355635c83971f8519a61928fb31fb20d5411280f900f906968c683f3064a0e343348fd506a606945c4815d1aa9463632c8705034a457e34080390cf9450e79a829aa2630f8c6df51198a2e4462891c32b06d1446617e8766809f201c618804f041a0972887c44d0909440e35a8ef6a1ff397c89890128397072c31050f38956448a505c32b06d6282c1b850ed8fa61f3c203871f19f543262558297012d42e635c8f109def196477b50b78bee4002574cb5516f22ba444950ab84523a7284ac38f2129429e35a91c68eff1dfc665cccb0ef141ae3908a7ea0c3196437e90ec8beb1ad42fa440b881614ea7fec0e50b7e15027f0c0e50a81203639b880c87bb0f6c1ee43b18e0a0ec226ac7dd09a93e3e00f8f8e9f8318448814e4f8c2a00121cac395214d37be29490609b070cbc7274c119bde304238ac7df216e306438a41779b0605da6b1cd6300f934460b28d109ea702ac7a944d58aee13527c7c32f236d3db6192918c9eab064c8354d55864a3552062c3350189111603d84449d1f15347c74e7b804642aa736c64b217104e618b81389a1f09146874e53871643fa105c64f0415393618b915e9c3344645724c7b8cc631ea6adc65d1c9930e61be8c389a3309146ad4afb8cce2bea67fc65d234532060508e52896f12dc7b64c798a9a3f824edc65713b531862218fc080d70b240354929815202ac21847ed8e0a39b23e0c729059e1a2a393c727158119b637e8c6086bb02ec14040cf8cda0d7410c80ce8f4343cc6eb4363a1ea29b48d48a4484331964382867b22c619f2067c0cf0aea3d52067c21906ba34643ee87a10bde167c2cd848b1bae3204067811b00ee061c89c87c90f1a3274373832d06c60d9467f829d23260bd417b913f0fde1f0452f892914c51f063e0913f0fda24a454991b3149924a63e891451252272a3f6d0c9144508661ae8d190cda1fb463c83990f7e245c74783230f520d4c1aa821902663f8a63cc7ed1a320d743df8ffc8fdb398c68c835d0f76245c3ee87a10cda31e410482210012296452e8a4314c6286451781cf01c60c1452b87ed16cd1f0620687c098f331e433e4d1986ba19b468c85d90bb6245c72f8b89058a2dd463cc6830cb6303a3d0c35d0fb638642e78c790f861e845844e1986ba1f6c3368e191a3117d63ed8e5f0e1e17d43e1865b122e0b141608cb71ef21e0270cc5d90bb6245c58487c5058237ce73d87808beb44c43878b7486bb19b42fa85710f52158c1ae8c8d823244e43c648cd971e25bc76b45f58bea0e342fa910f191a1f9c4664c8d950a386452a48cd8cda1e8c2ba85f506e6399c32c91430f1a2c1c646820903f6233447b8df31d79443e2fa866d238e443a8d6d1bd1ccf471473391aea21f443c5338a851536295487191492385443e2fa8e63072233ac0028e6714b131be8878a948beb19b43d4857518de0c8c0c285f4a2ab29648d68a7c991b034c0688b8b1ed531be33687a50f5215d464687e7238e399c6378a669ccf47148aa8a5d1cce28828aac5bd026a256c4b088dd10064554397863518ea01cc50c4c8d8cda1e9452c8a7d0fce471c8d64ae9991a2ba28e9c22320193f5610e8fd4a39b135c33d51c7a38e47328e5c57d239547463f09022a39f15f47ad51cd8cb21bf433d867d22263bc28e5c39b0f553e0e2068f82a3931f9c81151c78cb21bf433d867d2226088410b8f46a33b08745835163a2260e868b183a10dc517d62fa859e9ccf40a41e9898f139227f47338a4aa0470e343d24f8387a60c5c8ce4e67881a467270ccaad1536299c70c83cd062e0dcc0e780e3067e2ed41c888a1204629022fac5a5190613347c18e670be9279e4f38a18a38b297c53e8a93149a46fc51151c3902a0e6c515519d86ee038c709ce131d150616081835506ae43c48ce4103819606140814ffd871a3ff2825c57520952ba618a878715d20d527fec32306aa064c08180211ffa04643a6805516360bbc04f841aa37f0c5c4f350dd826a2f5e5eb8072913b136c26987808f83437454047a1830e167a336c89d004e1ae421d8f550f421e6c72f91311a32176c48b87c1058a38ac7e886810f16196c33691b782323f8a334c43b0cd146ce0d58814a353205450d47898f1214fa7facd6d152919a635c838d0cd23272694cd29236d2276013843b113a3fd42b691bf16153fd644e80270d7246cc8d48ceb000a3fd432c91430f1a0cb419788cca3831ae40f951bf8aa603247318100a37b299c5428c6f953628ac52a89bba29220523bac65d1375) (ReplayFast.packedGroup 6 0x54e90987452405045e3578657008e2fa40ef81171a32420a08bc6af0cae2fa41948d55231a027408b83110d3a0d3c0a98dcf2109077e3578657008e1a84351871f0e8e41f408b834f02a62f8461781de82a70ca40a99108869f18342b8856283bf195c357867b17d2310c1948d55231a373c34d87db03be0d3c78541df822e0ca42b6879f0ab2118c03c81df037e057c0c24e37812604b234ec1170d3a38dc8564ee18d5e1d1c3a2801d127e046c71bc1bd17210d3e89986571c4e2fa410e834f008e38dc00c8747238e47f271bc1171dc2158a5a9c6bb16a5345e1c9898d1c6e0454402832d0a02345c8d744ef915e22d440b806909de45e2507cf35141e0f0a91bc56d238948d62fc8ca49bd315b46f48b0aa4672e6473e41018aa60404064802116162ecc2b252318aee477a917c22500f947be19991ee9807300c17f80df0fe148b623384691585072e2d781caa4572f1c5488a9b0b522a12914c7c50f860fd460c46518ca21bda913c3190dee194c4494e1387c6384a7e2c65f0d664782748cfc5095d102617c84091d213ffe07f838d17ca2fbc1aa8677032a155a0a0c0ff073215ec7ff8140a44b433c05082e71b9e1dda867c4f9219d488e3ee87c50f86178c76542c7864a0d547ec80ff058e01f266ec3e3060a33742145221866a04d290fca650272294a730c6591cf21a04112821d1e8e133403e4ad195a23982013c02708763f3c067521d8c1e15648794d299a522a0290dc2250cf948663568f10a42f1bbc378880e9ee31bcc7b84d299a522a125d3ce69174d4856389877aa427195c354869ea29729bc7d58a3887bb00648a5422d87b608b41ee5211a1c22aa2907c14f07554836111868285370ae414d520b86061bb43b150a5847a4292904c0d71f6138d632b8e34a40f2bd4110807ca40b0f3c3f852038d56195c841423b8cbe1acc11d43f18e0a0fc43f647bd8b7a04d23b9c7bd15010b863b982e10dbd30fe52e8c3f14310d2e066834a9fa308747e851f5a3ea297a900c4c3097a187a8ffc6610cc60262715c2251c553c1e40b8f06a3fb373c3bd496f87b625bc6e151fb861e087c13a51f1a3e229528fcc65d043619f28fbcb8900fa1f24162867ca3eb29341ec8aa2a327195c7e28c370cf6464c50551f38cc2198c04b4e9f9af23a7a8f8c53b14cd47be198834aa3db195c22f90d70f1a0ccc02351eb87c63a7a8f4c4471365479e19690cca38708f41894ff386ea28520edc1db03163fca7b4c7211a49239647289f723852ace2bd8fed01fa0e647b4857b07322acc01c87a8a3cb117c6e9423b8e9608ea8f1cb071ba6089c03d8462a3c308f41c889ff1a3d477e3ee87a2a3bb298c5178a6114ce427c52151db9f8a111c84151d98e961b920c6c18d03b5475e04e80970666450a609cc13003547563738e26a3971404282869ea287450c1e451c785ce0b8c35051b785d20bb435046298c5218b43d151b388e63302381c28f0e061b7a8d6ca730e4629c26b7c0791add469e35580cea34b420c0578b010d41461e3aa8d10a30b0bcc3a94047808e0124351514b803a006c4c050f38d461a7c1788752a14f2a043918a7ea1071a8c4fb869e9fd333bc0674fc589fe13ec34f4fc18d42140c3514f3da34e29ba767c7e10d76472a733c3910455033e0d28605019e18146608571230a158a71dc64b0d990ade18882b705820f026c6c7e11fd135a637e8659138d282e49e867b099e01f2289c6f30a261b524f3c017085524f633f82c70cf524ee49d81631ad2458404b493b813a027c8794937873635d2482d1a514f923de4cb89d1140a2b52473c115072646bc6e341ef883638ea0d2c1a503de033c2fb862f1c3917d635d904a834b07bc0d286b50bea429c47381ef21c6010c73385751b19239e82591ac8eab420c1e3469b8f021ddc173831083df279c0f783250f1a46cc1c68f8f18ca07f432d91a883df3f0448281a503de279c1958cf50d3629f453f8f2b080e1d540b28119238e282a3aac65b0cba24f234dc9e712761a6c32d865d11ee3b3c3aa469b91ce2a4c54a83b3232a196c32e84750d3624da473c6490b7a2f5c6108a23144a256c3978ca30cb6197434488e708ca465249dc32b21f2196c32e893b02ca04648e38c2f141507be3ed81ef1f8a176c5844905920a06925ebc5bd17ad3b3e308860f06563b3c8e388f691cf1844307832b1e7a471c4734fc193ce46ca774c11b180d395e1988ee897af2f5c6104e5381c604b24f3c1a50bea279a482c65922061bf488989c7120a16942d19187181d38665f0867a93cf0cac1c88cf50456196c32e91a902ca04643a680d5083246dc70c860f1cad164e52e8a7b1442292c1b1c3cd183d06de1b18a56834b069406785f70c62279c2ba8e530b26069431781b693cf394c02185930fce069406785f71782363431881b7836e438c32c878d19d60c54893800913cd394e2c987e7158d368652b8fab145d3636729811507263e3c08248e5814a0c4a2c9c1a50b2636840674593834a033c307862f0cb21c1410c878d229610ec19685930d022b7c1628d48834b0cac7e08575034a1f9c8d18cf50cb619744728165023203545638fe3071a36340c98106958f0e445634fc199ea397e32d865d217a04644564a13952a44546db862491b7183c308801b1f8108ae19584171425069646d8cf50cba))) (q (ReplayFast.packedGroup 6 0x6de7e280711442038c7f48a870a5217ac56387bf0b4e0cac2a088d910f23dd2038cfc51fd217ac56387bb0fb6169c920924300e214a40db8af3144d01c650f81cf0c4223fc41889890fa60424195839100e106de7f485a70bd6032c56387db0f763f1492092430f7e14a40db8c291436329429f88fd0d721134441867b0d06163c3c586590cba08840a18f95078506de5aa88fd194a06da921c5f9151a287c071924315121acc9238547089a3662923cb5511fa49167e98a6aa48717e44e289f9131617f42fd872514d6038c1bb81cf0a2e3f4c5e288ff1202115446e8889125e30a48c09118a4830e6c2ba8d749f8b29ec7f48a790bd62b1c2fc87db15021f3c853872506563f127bbc32b1eed31161958c44a47f32945224fc59f8a29f291ec52915e544e66628a8aa19329ec2fc8a78a177294450b8a4b148a3f4e28b8cf09f6b15dc83785511d2603d607a80969e0f17f47834ae5a03e2b9404b4d69936e025a602ca7b14f21dcc6204133989a3fea064cfd506462fbc6028fe3026603248b48b272272117c33f4c058cae301433e84d91fa534462948fad0a7e2b6407080db1f692b3e14b90ba93bf196433686fd1ad21c0c36e86df0032277c8648ae5159e064c6884de58e76104c3e846e19cca1b82472c64d1bc90a4e189809d11c9090600c824105261d2c17a523b8cc211c491cc5610c16356e2b28d5b0ac141be7a6906ea44f19f433d822508c201f2902c0ff0bc21542901c723144947f68e59082816b1ab405a51f38bf229b28efd08d0d4e313c0574fc38d423f043a94c4f837a313a05ac6571f85026e3c58327065202d204cc7231555025e04b809b013200628e8c1570b4546be11e86b11bd946a654185b3151d1d1e3a38745003146467568568a2f330bc1b5514f8ad6158225fc4bf128d37b632f8deca2130e2c6e341779e9605da78dcf1b1da941ae38787f4992714a464950258ed21b927fbd0a5008e08f455a8b0103720db4238909c9f971ae455a865723c23dee197832d21193db6801914e9e971f3c16f87d29de7145c2d686d48bcb48a45c485e507ee1f1a6b2cb8d118a322c6b284849d1b196438287c30cf637be26b8b749ac70e4451d4cb98eba10c2163c57123bd0af63e385e51ab109b68358a808197028c136801f180e1f7419282c70196047c15e40cb87e60c9413680cb174d25c63cf90bc857b0c941f983c71eda01dc03d82bd0bda4122163c26d180e0c941f980f719720d54112879f1a061542051c26d0042007c7f48def15ca3fdc0518d631b2509b6746897120921c6c38283f3058e301c13681031eda008c32e8091043a1e745834e8d87e60c945d3c38d06a90b1e4b89049180e0fcc5c4871901fe0b1c7d8879f0cf2155a4b8c32507e637bc7bd8ba71a060ae44b84ba7974e07e47468ee98cb61e326f7c5d51fd109b619283f307323f2c1a983551fd203e40778def057201f413687c509b61f1a746c09b0132025c024426d864a0fcc1cc83530fba09b26f7c32507e637ba136cc43031a09b40214defa04a3f9a622c8fd11063dda603c32507e61f143e38b2f17121c6c0c48e69043a3db24c0cb671d1a38a2475c3f90f8916462e286ef0f610f76900853e840b012c1dd41ef97ba1ce4276868e83071e1418c831b0fe627cc7a5881a82a71c1432c8ef2814b164425d87b0803b23ac2638c310b920ac4786401b86f23a2a00cc01900361f346f7401b980e02940c187d30656311200cc7cf003a006c00c89808093054c2b8801b003a00643ea804907ba184c90180ce82a7007400c801b0092301c2b385f7040a006400d801d0faa07bc1c88153019e006c00e8019180e029458d80490d6a2d748f186132321054e00d801d003201240a94e858bbe0efa0f7c01d003600648d4832b03dd378e3848de29bdf007400d80190fa626062fb898099971e9c3d486bb0fcd1dfe1918fc2821f1dfc88482c2808b044c0878c1300891a7634e91c70e8e332a6adc55f0376420a0dbca450a6a185450d81b71fd229ac45ac5290f7316a42fc8af2835f15b41cc814101fa3d420c6c399064633246e381af03191916359832320f641a48f0463d8f0e0dfc19f4047956a11c411e86ad0cae3f048528d83008e0cb467c8d5b1dd1076626b83591cd215342f6418f8c7a19140c781d88d8b1ee43c8465189221cc4365445780d60654332868109ae110c03e82bb0dc50ce622f855500d61a0205ecb7916aa14a47d787b10a7e0acc0bd84c518621fdc0348829116a248c05e845701ce0ce474286511125115e0068456817b2d54294853f098a220c22886f71d0a039c05e80bb11261b146f74e8596aa14fc2628e85244e1faa456c00d017637bc4b584e9092d1dd64d487750ea222b422f8e611d251a1e18285170096073c31388ff1202219c20e892f1916121c3438fa8a26710ec8dd4f2d8aee3cb2884c52300f60c42856c3d1240942162fc8a90a01f197c3a84c5398a604b268ac66323e647fc04d900e830b1abc5f2856d0309343e51b8a21070234520c2c6af17ca15d40c24c4b836a106a0c2cee1071a312c91583230d5e2f940c2855b0c22343c1b641859dc2169c1c68323189648ac7f481850b3d3c2e41b812a9dc31abc8e84c09985e450a08bc1170d5e0e347ea4117822e30242388d9c98133b8408b469da38e30220efc0a10621) (q (ReplayFast.packedGroup 6 0x4406786571dd9026e00880cf0136133c01183510d561e340fd8b06899f1aac1a880971dbe166c23891fc86a3198433180968137099c00880cf13660d4424f80970cc6133c3e48fe91a16026c3c649b38022469a267c2670022033c26786ab06a30d448f48d151d211d4e23889b286a313fc3a990e7013a47fc8ed40118baa00447e740a383220b141a883fc802300442ea8e8f18d500460518b0d0baa15ec2a7801101e2345c89d8096961b15b42ea917e95c34044681871b1f8d2b4e3ee85e4935f18540048299179e296a45acbc719691f564508e148f3739fc2da8ae1105d1a5637a83e51ead13f627e8ff3142d13f61bb8381145911fe2d98ebc88973cdc1e4434b942e07cc50c43479fb6290a151ca23153e29bc4008a38852720042a088e110d5054e0d382670cb21c1403886ab0526033c317870b0f361f7415187050cb211d40a98dcd0db90a8e2b0856503761a5430984fd0db90a4e03886ab0ada047c1498fcf020226ac0658e6085271aac22f8de901a20cb43ea40718e0a069c16387ed00e209cc2b687a9023e0d1c0fd834b23de004472b42738cb21c1433d87ed0432444c0658ef080e31964382867b0fda117c22e84430432032c03841a7a46e1ae416382730cb6069c6c187050fda19ec22e844300e1069e91b82930d720b1c0d390e514fd069e13392370d720b1c8258293019e09cc32d8d8317be10cc93281a70f0e2ebc294922524b22a344c589c513f22a1c07185170e42073c1bb82a30b7616fc2258833111624044c48ca70c4a042410485f71b5e19fa225c7210a52192c4978aeb123a11fc9058ad308d230c42008df503d630f2151c1cf0a2e3f4c5e288ff120220c423f84790259069e35c904b246e0b1c1338293019e09cc32d8d8324ca2f7c0d382a3116a112c9338a1e916b29445868a49148a16a428b90bb0a7e2404226892f1a75112e0e78f3901c60ddc5468a6b0a861c8428b844d0cf61b9c3b0892d1062328c096847919890a8e0d38267246e1ae4163904b0526033c139865b1b062f7c932864b152e28844d78a4b01c60ddc2a1844d0cfe19ec10486e7116a222c575891d0d96122c88e844a834f099c91b86b9058e412c14980cf04e6196c6c18bdf24ca192c12488d911c62c0c44781a7152e28844c789fd150e26bc5258377116a082433e86e7171238ec36582a303ca083c42b816b091a203a45aca4b194e33d481441a796aa23f4471883711be24bc35c904b246e0b1c1338293019e09cc32d8d8324ca2f7c45a8a8d131627144fc8a1f14d629243908989039e145c7e98fa90c4a377423f85bf09da069c17e48b596aa23f435c904b04ce16a445a8a27246a286a45ac26704e6196c35c904b1b062d5447e82c70b5222d485d4bdf94462a2454f8a7d1526496c5378da90b522f7a6c1c6b9072e1dfa189c0d7094909ce1c88273046a025c3a68407065e047c1338293228109ce35c904b04ce0e44029827306260b947108d83012d2f7e5ef8fd297771ae432e8bbaa4cf48dc13380cf0a523ce46d48bcf144d499654a8a25151622d45274da994462a245498da914990a4e55a823d0d7211cc32b8cdb2096014c13383910525498e52d8a5914323ce452150078922401a26ac26709a949868648c98a4bf29646368a7aa4bb3cac545525b951214a453e525994d614a45344f13946a14a45194baf943a14a450f4b3b975e177c59d8f129807300c5605225949214a4523489d813e02743ab47db881a296a06ac0d5012d134e1cb835484cf1f6c35a870f113a1e943e187c5032a0b0403e84d709a632dc133869a9bdf37bc3e150cf8f4a099c867489d8e1e1ad43ed87810f461f0c31c889d1be5433e86792250cf9495e5168fab148949561798370a4a72de444187b50b1e0f2c0a183c4a4a3117c340524f8dce2212911c32b1b8d3d9652e840d1ec931de51e8a2f18ee28ea7a3ca7314e243d46b643f18e0a19644bc83f103b13afe33e86830cb6303c3e44327864e3d1a1fdc3fb057a01ac911470b8e163afa926c7a90f4a15c43f3519d804619748ce524b8d7231f2912d22524930afc1884cdf8cae337a194c3270652025a923c0f9248d1f2e3ef8c190d361f2c2908ecaa48f0e2c1aa41d983b21f22009cc070e0a0fec5978013032a3982921c7c50f8e1c6c60c40f381e6025a90dc71b243548be2fc8630a1cb29f40678a791a5e29ea847d22f06a52e561c0830507a610345ca8800a0d341a47144f47864a0ca47a38443012d41a646289011809368e32c86fd1b453afe32c8705165e1f0c0ca807d058a115c75f40718cb21b8c1d08941202601c46a44fc58d66412a385c70b0f863e7657b84d702a5347e104806e86670ccc04b49ff847a1ac468f906320d227fa7cac38f211d395e32c867b0cfa0e844a08c6198c213fc36f40eb8cb2395c08f8dd30666117c04b40b9825604b405c80ea9eeb1d043a180189e1b1f748da4e63864a0f1a622c6df09fe1b8a5eac3e31e19260620b8f9c8bd7027c87241b7860a251c373898080e33fa42d385eb01962b1c3ed87bf00e2291c5288a4b149214a42fc8c45247d01c67e280710b4e3fa42f58ac70fb62a1c29481b70bee398c51080e300a6150446c8b0f1cce2f546d5c64919e92f561c88a970d723fdc1898a9304522f520dbcfe900e217ac56387db036e0e6c2ba8f931b55) (ReplayFast.packedGroup 6 0x328c6628c7108ca242a6c7c5730499351e23b853e9a5338dc2a040c19c720302082c8e702090ebe3d683ae8f3703843cd4d1781ee428a66ec3351d3d32ee07b915297ab0dd466e4593a052164a5ddc023177519461bb8bd485cf192c32842e185ce0b825f9c32d17e5318e0af91d688fb11f419949818646491a197c32b130105a6191910881ef0cb40b4409781ee025a0acc159012d057e0af80968233046404b40ed81da025a078c0f1012d03be077809682cb059404b40d381a6025a066c0cd012d0346068809682d30cbc04b40b7816e025a010c02102d1007e00f816884db29f452c826d1a511a1e1c08686989b2ab4520880114ed21a66268fae8b6314a42d8845510d1062e2f08f1f03163ca2602cd4718c526a629485b1097a21a20ebc0490e0a1bf44d481d71b8119ce8428da483af1c1402486731352075c33a86fd0dce48ac35c904b0f62256c4ae895f11ba24bc4818c051b7636bc7d680e31b1d26a60eb87098ae24712339d23703af1bf473c80310ce619d438489a91976075a321ca4903e6296a0ebc01f0aee178478f81d71a2e39f4848818b09ea190a65dc6590dfa33d42fb88b18f9e326488846738dfa1c1473c80310fce22c20ebc56d135619cc3d440318e0a19d437e8659006233d48854031809219d437e86e703ae29445248e83145a291c7fd803112b9075e37e86e703ae2a0453e8f591465075e37e80430e0a012473c86e70cb2375465d81d703e637847ac8cf5145d37866e68a2683af288c0eb8cc899771b9c02486750cb2038c0998a3506f633d465d4dd5a4561ec44ad895d11ba24bc6ea80e31f5a36be6d78a8c9bab48ac3d8895f120636246dd4daf951236bc5434dbb943628843a48df09b1315d43f38d889b5f36ec53549af935e29726c7ce831836292a6b4c1c10861357654d81cf145532ee524813914b526a62f08fb4922f26a46b446438c7e1e7c32148b18ada27ec33989aa8ceb0c8c33a4749944217e450f46758e0a1bf41c686750daf0e3492646c5951a28d450f8a5b172a29aa30bd0bf14f901263178048875f34040d64049875e1c2432c804909331b5c120ceed1dd6025a024c70509320ebc362824100922abc5328a9914a62a0c8df8a2880931c1437e83af0092442c32c86e70e0a0ebc24c82410c2e1aac02488b1035a29645218a190f62038c4ad88dd0e92151a458c499009200223a4d1e71ba908ee2de8c2880930ebc30b86590e121aac3a4823b00921e3430888b12139090665d86c50dfa0ebc8758cbb0c2e0ebc38486590d56245c3a491a5009246dc8e391d9048212ac8f1474989521d248128fc0997732cc30b46c58e0a126437386c514aa292c5238bf718bd1b1624c87050dfa185c1d786c5221646f4659c38f1fed1b1638284990dce0ebc5fb8e868c2f1c1437e8499075e39e437380250c2e1b9c6598a7d1546386c8fa86c49967434c373812f1109185e6ae8d8f1976297c5218a5d0e4a36bc50c9147184e3ccc3e789450c2e32ca65dccbb149629344da897b13d21e445e689450bf62de478e8f069abb2ab46ae8a62804b1bf424c83af0e1219646f08aab034a1b5c67b8eed004937861d78e791c4236bc0678de09b5f15bc6d74e219c421c1437e83af0e121b9c0678a83155e2a848758a5314521c9407187cf0fa2487c2fb840706e622c43a6c74d203a025a710c3af0e12400c7108de10ada236c77c4e218e120ebc36b8e790142378402a856d21823bac8ae4de194ca36e45504d5d94a232ee5fb904c82b7056c04b41458f2205144a54cab9af204bc6af4145925e0512119c2170465126677584988daf12ac22f8f6c89331c246f08499012e181480f44998cb23bb21d7c3af19563fa21d7c3af093239e40ae87091bc2168c2fb86d689331bf41d785f70dce12646558cbb15562a645418c5f0b7a257c4818eee99770ebc2fb87d31cf205742038d5d079632ea6aed24f09311b5e25586d706662e741e44cab9cf205743848caa89331c1437e83af1cf22ab454d8499155d32ae80185a309562b3e199811e893317dc0ae8499227a169c6558a768933057419589810032357420c819507921b5c8e843af9cf2057424c9161159e06542d084a9075d126673c815d16c20ccc384870515ca126404b806b0326461a24ccae5095216940c4816500fa126404b4df78b8a0f8c4a78803128a2ed45d28d61102e40ec423801d03a10cce198833284031e2c1b682011fc537362ba8dcc820b04541c980431f1e06340824dcd87263734203840d2446298a6e6c7d30bee09326d7c0fb0bae154269dc0fd2249345608a8de899f3424c1264adb99f20fd456d8d030f8533e63e385e91ab12f6e5ed833c994f3a2c1f18d4c960301c400848e7872615d41268ab708e6329c0de8b010f16239a653c74d194d2c062ba8ab708e609340de88e716020cb419791de996b46947e091cb06ce41da653d08d0abe33e263ec1bd23492ebe06787a900221e9c89986b50fcd2d4e2b6905a961b15b45a949b399b22d442fb84651cf91c6e2b684ce87370e6c38d49178aea044c6fb471b8afa3e4a0b3ca59214e31d204dc1170d661f9c63e4011813617642ed891704ce00440678fe90d56195c38d867b23f21e340b391cb21e611046074167936611040b390f293673a4404b80d30b49133e1c88f9286a308f4352409b8136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e63bc84f90ead26fe0048024808b11c4239804492eb3dec8314959933205a20a0c0fd0af6362c0a087e11ea100864ad8ba50f2a1f4c54785f91531007e01081b3003d008610181b3004125262b584730ac1242e5ee87391f31226e3ef8e848f4f15cc55b47658e722d122d5c6012069022e1f18fae8067038c45a40258b56298c019802514ae239c50c808b0ae2133c51786ab058e2f94533847712ba04d2045c0250cae1aac52b85ab14c6297428b80330eca299c04587a68a4b101c023408b8b56298c52b852514b217e404547a794b6090453086e90e461b52120c04904822b4433e47658b56298c01286ab0a4a086453080110ec916ae2d58a190f4e00943578f5a8b571e9c0128b170b551e9e2ba8571143216ae52e826714ce149452c8033004a045c86e8a428a4b226c51787a7143214945218377004a16ac4858a5d04ce299c0978033244225844018c3f05f235cc4af890312b620c40e7897f13da26e42088a5719e23abc2888c02921715dc58b45ab913628bc53180250d56242c52e92310f4e28642928a4314ce00cc61085ab12b9242e53187a7113628bc01286ab143200cc52b88db9fa622b623b890091371c6c0124525804a15b4292428d86462b8a019c025051a296401985770b4e3a4c07b8cec8b5f34641b845ab88ee295a19dc9bf012d00ce52e803314c6099c53385ad14b600940c286af051a29642d3856d18d63f3c4738ef911b609146f68e8e806729741468a590b4e0094019833b0b8216ac5338a5b0022197c2ce84ab0ada44d2019c5a7004a05ac2e185af14ce296c008865f15921e3401980f68ecb1c8c503433b8676295a277c1f7044d0cee012828d14b20cec2bd839315610cee456828d14b2297450c92370a2e25fc4f689b9145e36844a3804b0e5a0cec48388c90eca121c2778d5286770e040258305039e20dc4368803025a20044a4903b06761ebc44d48ad851a296452e85170b4e24b4499841d12061e9c50c81cf0c4a17dc7e78e7d089a39d23d3c8e700490a360128535051a18542d481ad14b61c2c00847658bfa2562385c6ab04310a360128a5d051a15c4292c6ab17c911de1c0804b0cae2e346b28db11001024e2a1809302510a3601286ab14ba00942b882c72476299c2d98a5b0c0a2ec48d9802501ee046408d86630486304c8f086a10e3e42248ee4025804a033c52d8a59051a16cc2d48a6714ba11dc3ee8293871a34fa146c28d14c6295c01280cf14be0a4c52e870b0a4a04162ba81048e17296452d852914323f4c34388ff145e2374931835f86261502149c025019e296c52c835f071a1c2c14983cb1f5e1d94533429386be0c8c1c6828d14c6295c0128a59019e296c2948c5106aa430c104821d01ae28bc7f18293022a2862385c95b10ce0c8c1c6828d14c6295c0128a5f0e4a1f442038571172205a48e28b27143228bc210c20910010d7e1468a63004a29640678a5b0a52290c23b8a67025e30844ad896111ba200c6148a190e1628bc021830506ea0704218428d8d6a0a345ae8a5c851b00940678a5b14b2099c53385b306be17e44568b5511ba23f44ad87d3051a18821afc02514b218540678a5b04ce299c35a8a43116a038c7178a18851b10847d7408b8b52329447f88fd11ba2de4441808a804b00944ba8577051a345467c428d86be25d41468577020219643bac45f0cef03dc3c6435f851a19644ba857706463ffc3ba428d94be25d42bb8b1514c6009439287dd14ce48dc517830514c2242c323402592ea15dc3d18d8b0f4e2f0452f9237162a298c392802523ba1964080846108be19dc6f4818b00fa3bb41af828d01ee081a58ac6b5162925d64ba8e611de31ad4777c56d17c939861c68e610c5e15b45d74e619cc229720e0c1c1199125d691b8a2f12ea298c1828a4306ea297c52e8725004a368453387e7126a04bc6c58803187d25d62b6826714ce04bc52186b5246e28bc1ba8a5f14ae29744bf89ed13721ea41c98a190096073c72f8eef03c204046f4844d021204ac417883310622ed44628e8b1fd6142c4ba8411081e2b0a777d2371ba6117c776c1191bd13b7e3bf84a51faa3ab632d80969d3f11340804ccb8722332a559c0e32065281e60d8a5a935f15ec3d448438d7219f2292c70b14ba1494730470b8afa4712292c0cf0af6471226acab3019d11de0678a5f034e296c13389af145e290c52c826714c625fc4f689b90fba46d43858a1914c2295c3258375060a1c94294804b0fa21e6c207841109aa115422884771116210c716831b22e511de4978aeb0ece11dc66244d581c614a42a188d911be2c3c42288c51c5a25d40c14025804a398452e87dd236a135227bc525013e13dc5034e619cc2296a012c78f002200942ea8e87806639e607b811e9cc317e445844f189e20b4c40b42418cbe0902360c32906b1100662a8d8f04723ab2045c97f0a5216a42a087b502f614fc3d884c513da0acc61884011072163c2c680bb086e053404581a10d821f62456c5290b5214fc226811714be440c66c8a60811714a42c7858d115a053404584969caf03846124e3999d2164461880371f0a1f4271bc72d1c43103c3e84df18bfa005c3104dd58bfa402a05ecb55017a3eb2349c6932011370673c92268d931b2414541bb837642226d7c6e90e463bca27ac52509ea182c2b0490b925a) (q (ReplayFast.packedGroup 6 0x3a043d681770aee47221a7c56d027205dc89f87a906ba136c19a8dcd0e3e195c1a78cda827304e4473913e827305dc391852f152a04e4142c57117c904e614290a70e46480c1c98aa90e561cb474084830b662a2c7f480251efa0c5c0718377183e04e45da88a10b41120e7408285214e480c391839311862aa2142c7230a5e2a540bb85770f52358c3918393155244fc2418e81050a2f546779144869f090c1a7448382ee1c8c2978a950aee2f92142c1770e4614bc54a85770f520e3414242b587ca3b72142c5a702ee1c8c2978a950aee1ea41b9920307262aa4502899713a21cac3968e8107c6120c4ad89611112200c06c85a10c8a0d2c2db87070b7223dc17e808f1582370c43b840d1ac63f5c106800f050a0ad2383c4110386422a322d1bb22a23cb22d0c75d0de61bd465c8efb038623da241c72307262aa489f81770e3e2b14373875b1b3a195c099846519b619f48d6844d04c2082451d88010096120a297d2030c2a0e4c0bb87e70a5e408c740452f8e4614bc51d8393155244fc89888a3114a195c433841d125e46b46db81b68a5f0e4c30a87e70e4605dc1248d630f490e4e89f871f214a05dc008852f2462346c1c9834b0bf21c8c51d9203227e46b44568a12872705dc2978393135d14be89f88e700220d2c85385290e4644fc901852f0fba346c88a85f90b52188457989071d02200c06591450c8a414c51d452fa406429c89f81770f4600441a587230ae2346c8d685a9034e236c51d445998da00921a5ca8d0e462a2a120c7dd18da346a0bbc6ab227d04ce3558d988247048c0bb813311fe09020bbc12312be240c120413382462a345358a350266145c2ba8a1f00961074244844d10ce06143d88b7b0dce2a2c32c84210d01048e09981850ada15c42ba870702461d245138a1d194a23fc47e8daf11ba2de45128fad0f6a196406b83cb174e33d41a541238ada15d42b8818502661c1c22c8a3d150217e4025817711ba219c7d68ded01ae0e345d38bef079608247d7895f12061f4c310840702462f6474e417791fe256c0bb44598ada15d42b8818502661c1c2d085170bf2310447f88fd11ba10745bc88830f6a1ec45bd82b30de61d3c2978f130a521f3c22c87250e5622bc45b8e0c8e9f0f2c017858f0b1a05c421b874f13ea3c023a7c5171e723eb406b8ba713d228b4034804b119e121c27384968e0f47cc5348a1b195223fc47e88dd16f23ce47d687b5148a035c56f45a18b4228743b9906914651686294853f16aa237447e895b1b7605de3da87b1056637542fc8ca513aa266c0bb4241826606142ba85711b76491454641338ae215b454b81330dd22a5432c85a1150e06947f48b93048116862b88a9702661ba454a8659146e15d4510856d14f616845258aed19ea0dec3a780248b4315c454b81330dd22a5432c87ad19ea00945078c74826715c454b856d14f606143d685750f62256c44487070e4a346c54985a1150e04cc5768a0f8fce381481145a1946e28842d08a7a8e0f15c40c287b112ba24bc54b8c87146d16867f48025051a40a45258aed07b20dec19f41858ada15c43d6818522d631f48ab86e90e4616845e38fe9004a283c3838a3698fb15c42b68a0f178e3fa401281a5051a00225c9c56d234d06162b68571178e06940c28e61141f2f1c7e581a48b4315c42b68bc7034a3f2c50785bd0ada15d42b88bc7034a045c54087730b4e1eb432b862f0d5648748ab9193214e1ba42d08d2502062b7e1e58ba6941f39845e34a038e7e1b7a4bbc3e91d823ada335c40f1c1518a62d588171f0a25da26dc4db19ea2a5c3d687e71bc237343c5866b0c52280a335cfe9066a373470b8a0f0ada154c2a4866b0f45283e19a8dcd1c2e31ac7f44a038f163fa463583e30b4e400c6108f3512c2101c501462987c60cd43d68e17141e101c20c84171ae600644508f4116f23e1a26dcfe9066a37348dd85cb1e5a385c8d190b486bb00941c881f2869f15b43d6835d0ada158c2b2850109b6117c6f490bd0d562cc463e86290aa203343f3834f229a0062314c6ab0c521f9a26dc56d0ac6153c4d58b930c5217c403d84db217a2b7a5c9c56d0d5604021aec35d0aa626ac81f916886bb117c08c4339867208945c9855306aa117c194433986ae0ce41ad400b81d2002c1ae4ce7a36e339c3bd4cff9ba619fc33d81f70ed6336a5d3c323174d0ce63c583390651153668183f90a9917a632e8eac8a9b17a46818b89044a15341ac878b24a20ca22a6cd03044a17a45c4854d19fd1eee57083251d0a340c2ea87bb044a07641ac8cff8d0233fc7564e8595c2412438787e8812b01ec38c80949ceb48ac3da410f8d3a043a730c0091fd200926f6ca8d1bc23ce45284d8b9e562932386c6370ae23f3c78f8e4b0e1924de5f984008c6f473c2b88937008646d43ce81150c6e158a394c5b9101d1c9e39487269ad70bcc6b54d658b662e3a688c5b31a21353e50f80e314f11b263648cc68f571f842bb87aa817b16cc05e49a58c1a26924f3c41113cd30060e4817d180134fe1c58f3e99f33fe43da4cf18ada0e4c1c6810098f715b43d48be507260402601c6f119b23cac72a8b5097bb16e46a74bb18b4e30aa566cacd0c052e4667a8024968b0d9c5b2856886cf31ec08c83670cc21a9a564c60b0c1a00621a8c6b106a1281e308860f0031) (ReplayFast.packedGroup 6 0x2de482682b107b21ed4263802d0f562ccc39440bf8b0e3b12044cbb5062e0f641a1802b15fa002c3d5888116f241343da84c702fa02fc11687f71e8a20fc41483ad06fe224c36383a50756068405d8089029d0eb645487ab00162de41ec87b5209a131c5da8317068600ac0be822d1e8a2bf41b9840d06ea3cac51f8ff715410e9e5bc904d11020c5c449840d0d8e0a2a116c31711022de42068dfc817f2ed418b83d906862de43da817d209a2bf445487ab11020e7c29c80bf045a0a7c37882a71bfa0eac0d08587029e20f441380e906fe2a9c5418a8f0cb21262116c0bf0a7205f4263802b0fee20a459c40c782320352044cfaf01d1002e45487ab11022ed45bc83d9062e41343da8d431efe131c0448535018e16042dc822d15fa0d0c01580d70fee204c414887700160dfc5888d76845b031c4408b7907b21d646a18f7f0f6a413426387ab0b7200b44098877074e161c42c8317112603141d640c7811214d45bc83d90f6a41342638f7f0f562ed419a80c7082600b4116824906fa00241eb86151d8908b6063841316f20f643da8f7f1a86220443940c7873e0cd43d68b7911521d6482686e707b21ed42d38a8f1d0e4262044cb790f5622a4487899f0eb22a0c116886f1072259c59a83d90f6a41344408bb5062e031406380890685243e59a8b790eb23dfc1ec8d430f6a220420980c510e7031c0b98e4d074e07947cd8872818f00b45bc904d07b21ed42638f7f1a861eac44083170fee204c644883f10b221dc449820f074e031c0f2917a88272de41ec87b5209a131c7bf8d430f5622045da831715fa0d0c1bf802b02fa1fdc409883f105221dc00580898a720374449808908261054487920e81130a2c09f8089121d2cd65bc83d911521d643da904d098e3dfc6a187ab11022ed418b85811f5e16e48d4898713821fdc409880f105221dc0628b3315fa0d0c1bf800a96672de41ec87b50b72413426387ab11020c5c66d8b34874f0f6418b83a71c9a0b5c5994b359912224a588c5a71e3e46a206ccb79209a14d437883d90f6a169c26386150f562ed418b8b3516220cfc1eb89531d8a035c90b844d1bce154442b8579198e001c01d89ad01b2083a663c4c70f5622041ec8317198e336c4494cc78ca61bc46634ac393b2267c5614cc79102379c3638cc699b7161c29881e51c99331e6c383aa99130ac484383ac96a715dc58a40898112053a56fc13322c6457a35dc6bb16a5280e32f8a02915322a43ac8b7918422204206813f02e62b1426386e7062e37f43d58bb50f5a2b7c59a8b111026082449086f71c4e322429a80cf1e56185a644cb79158a22a43ac8317110210346fe8c21098e1eac09f8173176a2b7c59a881312421bdc588828b0d8e21640f2820f049201a44788c6196f23084440840d027e05cc56284c7062e001444986150b0e172256fc8a916f2308419a837306ea2b7c6308a3309fa15ec76c4c6196f230844548adf06ee0dcc35d8b25246e287256fc37706e62de43d685351f462b7c6308d8d14413186767922b1fee033a56fc375066a13f451b857d162922a65bc8c211102103409f8173158a131c14583171bfa1eac5da83d9115200ac05d8813101e30c442c8877104e20e456f8afd06ee03a46b28539029e0224487889295bf07941078c2102e60cd41cf82490532459459980890e5a053c2c288ca91530cfc1a18375005a0794421c81315bd1eae5da8b7907b20c5c45489f518c228345628c210f561b9c2d38a0922ca2814635865901ae0cfc1a183750412210c4f247ab915227d46308a0d176a2de41ec87ad062e2b1461086e70b4e32244f286bb18d6035c19f837306ee1eac4f08cb98af6332a644c40d0106020403f805b00ae01641ba8b110412368c71388f71e560bea630cbb507b20c5c63080d71f75318645489f516f20f643da85a70aaa1134630855106fe15bc4f04c618f26252c4628cce91532de46638535176a16f42d989fd13f222a450680cf18c2038c63ec8e713c1318629a80cf07b20c5c19f837318c227842be8ab098c30f6418b8c1e915316cc4fc85bd13fa0f6418b8f67002a278206cc37b07b203644548e97191201044a588c51b2910e621c8e5c98b716e46154c03879630aa5f7c32318aa01d46e34bd9843e0c8c1ab89b7012d2e9e21b8496972719ec49e871c95cf15348234adf90b2083a568c705165e25e43e18457181d284e3c5831515cd283e3fb880f107e1fcc21b8db2935f04541b882450032241e2b989a4918703c42a948ad8dde300a434c2c5032201f23dcc65922be2b4433b47a5951a17e454b474f951616cc53f47498cb21fb438289410cf63184371464586661e32139c6ab04e516be07e83388b43073c1c0812a8a5f0f0420c84170031136e1cb8d7489070e0402581cf0a2e2eac4638903025a38a47e980d718b50e4e32b8f1086bb025c1aa42418fce2cc209cc139069e2ab4008834b02ee09049188d1b0bf22e7409c834f155a00441a58177227e09049188d1b18da298c38f832b0ea615b4866811918c616bc2b2424182ee04e41a78aad00220d2c1ae80cb20460904012435d9d0204e41a78aad00220d2c85385291bc205dc16387b91a350d3e1a790a7027237841ae8e8101c628244cd89d51f060f8c5318fe910d20d2a1aec177071a1eb4926434f869e3a040bb8be5069e))) (q (ReplayFast.packedGroup 6 0x8a44a7880303b627d412a824d13c1095662a814113d1093605580a7018a28343c9894b171a096c114894d175602a4193812b01c604244f4832306e1076e05580a7018a28343c9894b171a096c3e785f70fa2101c114894d17560924054898d13c204ac08483710ac60cac191856b001227b2092c07f01020164041805700b601c417d80c5141a28243928f311d7500d60628a0d16420314506812513d200d405380c5141a0c8c32a820901520d4c1ac838b01ae2ee44f04125815202b4092894b129a253c5c688c51756240c401865504121c3c0ed87df13fa24a41e58c5c83b709240ed89fd1c9e27b487f89f90bf245b20edc0c5141a076c4f0828b01ae038c78b89f483b71c3c2b98115199e42f472c41259d4203160628a1104ce28240388125019e27e403f808100b2020c02b805b05f61c9463a87cf13da17e456989fc824b0314508812513fa1f7403882670bbe3f3c386819b823637a2092c61513e201fc04080590106015c02d807105f6031450882671412092405580ad024a06bc4f083810d0e120c2d38933114e31ac3b3819b01fe440409c41af808606ba092c9e9049a27841bd8124836315ec4c68cc90362076a126c9f1014e02b41268ee7090d093605480ad118a24047558624824b01c405380a913c215b408083571bd223240848f0a818b09344f480c5141201fc04080590106015c02d807105f602ac053812510ce095439286370fa2278420383812156096a12ac125083a0314504807f01020164041805700b601c417d80a7015a27f43928ebb1266240c4f887cf1882121c2fb89f908ca39f40674125818a282403f808100b2020c02b805b00e20bec05580ad024909360628a0900fe020402c808300ae016c03882fb015602b40928249008601c412a83ab075a033c12686371992372455b43ad80e20eac12a8249008634541268637199226ac7a143ab80e2095420e883113e20cd405489e11e4227d41abce9f199d095641880a7015215d42b689e113ea0dec729414187c624a2092c92d16e103160388249015602a406289e9024a0dcc1c089e1008605044fa80cf13f209547d78961100610b4140c40702d109561c089e106e601c412483cb18a22fbc0fb8c54824b03144f48071049204944948d3507960f4c20389ed027f0c946288e9d03ee091c05082e90a5d04960628125114503261c680c917c90496433883113d202ac05380a90caa096c104822906460e3458d83570212035c092813e818b0f8c1ba89291146107443383d70dce195410480c5196d01c667683150502335c4f48255141a01c41338a1107c60f5c49483ad114608246a6407184aa28340388a0919ae27a41408ced0f160eac49a880312520f34225425599ae0164041805b0102015c03f807111ee092405580ad04aa2824769894b125e104a12accd713d20a04354847d04aa389c50886e707c60ec223eccd713d20a046768315041211f450883e320ba24a223eccd7049233b40fd86a90f16374c33c8def0fbe0024225ccf513d90a06676844b19da11f41408a0c88fb0df4225c32313d1104e391876684ab09547728a0884ab0df432b825487af0f8c1ba83b192fa24a21d6c6e70cae3aa21d5c75902723aea193c387176e0a2e05380a9070e04b20cdc3cb125100d61e58035125103162268cce80e3066c32f8071141a0e0c12a8a090dfa389c10480c484ab02ac05680c50f2608244a5867d125e3482038c32700e2284412a819b022e28244fe865f049227c402183ab13ea37040d7807913c20e0446d828b125234d42d683d3080e27e463989ec8757066c0388a1104aa0c9c4f88117141227f42de88db13c21f9c5b4432783360c9c1b983810f5215f44f0432784aa3b8450480711422197c14589291a6a0f2c1e9840713da34b4191891684ab095450489e900e2284405580a907c60dd4145843084ab38941248941041201c450889e90336197c05580a701520f8c1ba83270862283445188a110ce22244548255067a27b411483150d423f04351852f1a26112a1d3c6fd14050c9e1be80c58f262d0432a40718cbe066c382867b00e2486c1938cec80e309240cd80711d1a197c382867b0fda27a43a489411ace1b7c371873f0e96132c06287e9003227b42e7860908fa0ec4683428b8336197c05580a711462294433892f1d762d8c12d428186f631f2116c2bb183106ee70886a68343197c23886a70ac206ec2b2419b8d5627c4354819b1412283432f80ab014e02b43cb894b125e2e344628655091208242268d210d01066e3558383141904fe62a89e081b304a40cd812c817f1ae476f4089888e1dac2208cd080172f843898196800f02240058b7907b21ed45da83351c9e35e400280bf000d02260058b7907b21ed45da824901120de41eb4089881a0224440828b03ca0362005cb79115241341ec87b5098e0224158802d00161eac440831713b21034145813f03ca05cc40987f71862248447781a1112637d406c824918c1068615886c70ded03660448b79209a0ac41ec87b5098e1eac0168842800f0f5c18b87ab011200b45bc83d90f6a41342638c8911260ac440988770c2a22045da833f0a723b140d08587000e270406c8280817f02245bc904d05620f643da84c7005a002c3d58881176a0c5c206837d027e0cfc1eb8f45074e14e405f41a18112) (q (ReplayFast.packedGroup 6 0x26b47e589b10d56195c4de803b007a1684419847713aa2fa40aacd5b08e219da0a0c0bf071a26d401389cd11ce26b47e589b10d5626f401e8b3113f615c44e089c9131220bc4198b5508ee01cc4ea826713b902fe01389cd156215c44e489bd20321aac32b803b00823f2c05f84851b0a11344ea8133022e1dac6e88e34817f009c4e68fcb13621aac558857113922c944d6803b007a232441b85a0804f02fc0138685007e01040aa86490c9627440eb81410d1e1c7c39289d50d6a368c5ae90cf0ef105565828141922a21b405f80270d0a00fc01d8141136a492c4d8815504b208245b5838d167a31920aac027017e2dac4d6924b070226c20a0c91512262eac0a089c1017e009c01d803d1bf62b1c4d689b101c616620a0c86d017e009c01f803b13f62cf435a86b906e6275464589b0817f02fc4ec4059807600f40e78058817f02fc0ed835713920c9c2038155065a0a046e389b106e605020aac1db017e0d5c4e48327080e028418989b1071e371c195815486af182c6c743278f223cac4a589d1118a36145b989d50cda27120aac1150f1603dc23785690bee269c0aa4313817e1a141248141048e0df462a89b483b70c4c0ed89b0862726f4013803f0076010418989c90f22252c4628aeb090e36145d4868f0a1227544e8871f0dfa1adc3bb4313817e04542b98d8f134a17dc00c8b9d21290a061c78bf283b70e0c0a0415599b2274205fc9ad017e26c41c38141804e00fc01d80410f2e252c5c688c515d6096c0aa8ba90d1e0bdc4ea89d10e3e1bf43be89bd0a12121a05fc9ad017e26d401f803b0082309c4a588c515d605545d489d513a21adc4de910f1ded02fe3c8894d17560e1401d803d062604a2013c141004e276419389b1017e26d40ed89dd05020c8c01f803b00820d5c4dc83f30f26252c5b68aeb04122ea41f889d086af02fc4da8323081a3cac08f89d082830c9c4d88027017e26d40ed89dd05021f7c0a089d4864f02fc4da81db13ba088c80683f313720c9c4e487df1b722752193c0bf136a076c4ee8223201a0c9c4d683f313720f2c25280d7004e0a0401d803d025220c44518c56864f12941c48bf301de0a2e32d8c9c850327641b98385070626b44d8893717e6129407787e90cb641aa12ac6490f19076e01387ad017e26d412a81db12962bac05f89b515ba2c1212ac9d906e60e141c189ad136224dc3f24203844634ea0aac03f00822b2a05fc02713b200fc0208379017e272410189d50fbe05544e88b491751080e01389d9007e01043928bc30f25055601389d906f219644ee81db128a001c0aa41db804e3ad205fc0270c2a1fa4020803f13b20de43f2870f066a1e544a2894b176a2bac5d489d10cb202fc004815599ea26e205fc6b70cfa082467a8c331371009e01380bf02aa26d44d88685007e01041ba814113aa1ad45ae8009004a076c5d489d103ae3bdc6d189410cb21b8c2218ace83b71ad45ae89c9136a2774342890d16f230842d381850b7a270463d8e9321ae3bb20a0c03f00760104392814082bf2be43474155804e26d405f89b1007e00ec020826713aa1c941ba81418d1e2be46454027817e26c401f803b0082009c4e487e113aa1c94347891510da322c3e88381080e05a44d640278d0a05044e280cf0ada3bbc013879d0876400c7158bae828317e466c89d10cb21d4464c89b8817f1a1435c8141136a0e5c26d877f017e15c432c80cf1392274469789c4828348dc4e081a713ba1ae482589ad17ae1c244e441258cba196c46140c5910625aa056c297051e057c0aa84a100f902ae04f852e81532a341338a8e814f233c24b409b8cfe11045834057806a00a401d8ad4806b015c506803513ca0e4402b8a0d006a279491b80a713fa026c02b8a0d006a27944fa80cf13f216a481088ff11fa069c46e8b7914223eb45c78faf1842035c4f683cb13d20c9426940a780ae283401a89e50ae235d204dc03513ca015c506809b13fa15c4267409b814e00d44f28057141a133c30a8a1100ae283401a89e50aea15b44f089f501362f5c4f440a7806a279402b81a71419020e2a6855508c2117c76586c0810317a42aa405b82b201f202bc12500b627a402b8795129e200c49483cd13da05045088fc913fa016c4f48057006a279405580a701521e544a6894f1756240c4019021125210bc0a085a707960f342038a1113da0cac1e18fef1c2e278409680e313ea15543e4807f8cde1e3202dc05b00ae01fc05580a9129e200c140842e80ff015c3ca405b80ae278405480a7006a279425280d7177101665db812a80af01fc04080590106015c02d803513ca0e144f0837913d2315411e82fb06e62fcc11c822902d2101c06289fd015202b45f68aeb139e28143c8894d12062dcc312902113f217dc2d38ae51896167a062c0c5070a27820ddc6e91ed104965048791129624bc4628ebb0e3e00d44f280a7015a1c8c3928a05140208f432f81ba818b0dcc062837913d1031601a893713c901c607e9051043e419201ac0c5141a0e0c03f808100b2020c02b805b00e20bec0628a0d0156029c0548125006a28443c9894b129e2e34401825b0452076c38f872f140a24a4217814107960f4c20389e913da0c8c64a8cfb06e2080c3328750849b129c00c41db818a2834092803514221e4c3e884070156029c4a58b8d04b6) (ReplayFast.packedGroup 6 0x3cc60484028e93088c35c839704e209d41718fbf18a10e6635c904b246e29e435c80a91522190c50f8bd7150e1f84139c391249902a63a480cb004a099c0d38c75027202a41cc81528153099c3c780a902721c941398a888e93190c3ee8a870f1e02a452481a7146a1d245358fab126a200c70a802521ae26f467a865b125204644b849bd8cae069c3a48a351492190c3ee8a870f1e02a45358fab126a200c70a8b908e93099c3c780a902721c9454486ab0e91190e3218a9104ce37ec0a98139137a032c4e449bd9bf6287c3218a91149226f454486570d5633d416389fb004a1f6c543881514f126f63218a9104ce37ec0a98139137a272663a8024937b287c5638643152229ac3c780a9146a2b4c8088a870b4e1a1a321cac7146a26f4546812316622f045448a4917ce190c4e2d1a3151527061068140937b1ad46be9023143e29244de8b5d150d26f635a8bd713f629e24dcc4a706f926d637e86b70dba13cc3bb49b186ce26b642f822e8e1b073c1c085a120ea04b213cc27b04f21c32161cd970585269e6268a2a931324b44becca3136504062b68975238a24a432d845f193a0402494c0f702323f8a2bdc1e504210e662bd83990b5d125e49484968c27184c919497592ea117c678497599e233dc776496d8cb604341004965812e1542492c45f0665152668185491249258e54c85f70bf232145474929912e0df2455c4711155077e34d8df303be148a40dc4611035245e38f90a4922b158c7aa8f22921f01dc90a82bf15e9240632b8cfe867303f41c5856f067123be35b88c387123b7a456c235225121ce07f85e9234201f2428c32d1e4d210e5cc867a8147028c340483d97d21d1c65e8018897303dc1b6430994923f9c52d40038006093e39283090f9d000e638800317e2246a001c4e7169a06a41b3885f064e233c1be8725139638ec001895b12ba328c5d2892f139e1e4c3b181eb049e08ba001c7b30f6205fc15284b90b06076c001849489cf192c3928d6d172e0b5c2738646813304e404c48398cb6197407748298e3e429489f480f8656203c00c481b8e221a0a40bc9930e5e265a409c17f0761204604e832b101f10648a1409981322a9a406c45f159e42d23fccd9b01a91fde37886ef0281139e8b3892a82e304342b140a791062de49158b7b0f621ed42c7858d0dea1bcc0b8843d09ce01a405347f3875605023f8c90d16f233a42d587eb865a050201ac03515851eae01a8c888f5300d47a24015802a00d4507476b806a431a05ec015006a02f23a5c03511591ca600a80351f2118a600a80350c511c9e00a80350e4d1c4e01a80151bed1c3601a8015200d13c601a801509e11b1e01a8015194d1b0600a80351c711a9e01a90ac8d3300d400a8e948cf3005401a922c8cdf005401a8d10830700d400a8182803700d400a801a8cdb005401a8e12803b00d400e4205802a00d41024655806a485a2ccc015006a4462027c035009d0bf600a803505f9161e00a80351f0515f600a80351ac1157601a80151c8100de00a8035006d155e01a801519210eee01a8015077514c601a80151d15143e00a80351f09134e01a801510a1133e00a80351839129e01a80151fad126600a8530891300547a9447d802a25b2225c03512c510ee01a8efe885b00d472a4413802a39ba1f8c0351c050f5e01a8e3c818300d400a80c0876300d4762416d802a00d40b643af802a143a1d6c0150fe50eae00a87ea86fb005401a8ac086cf005401a881a865b00d400a8816864f005401a87f88627005401a8810811f005401a808e855300d44094069806a01a20fec035101d076e01a87f0828300d461840bf806a27ca043c035002a2032042c3af0f6101667a68f1e808307f432d80ee807f2a342d98a80807b14a42d48c2480772fa46e740278ad641ba00ac0bf13b200544d88383004e273401f803b0082195c4de8797007a252c1048b8d118a322c24289d5089a1aa433f403d817e276401f803b16d9005601389cd002a016440289ad007a26d483d9081080e2cac1b34059804e2734042907b136a00f44d6838f12e900f605f89d9137a0de43c9894d1756252c462894516f200ec01e804100b227242428129089a035c00a856b1e2e155c66989dc810b02fc4ec89bd004e273400a803b007a010408a89ad070a01643cc89c9129625344628bab090e04a428480d708e211cc08d855f0aba3c5c08c818f0032198c4c887e2802b02fc4ec803b007a270400a89b1010a26b41c28795129a2eac094808701ae12944da4085802a26c40138cb31399005605f89d9070602fc4ec87931382009c4e6803f007625144a5894d16f22e345d58259041202144da8087135a322c4ea8ee513ba3e7c04589c9002a2712043c03b007a1a62042c085137200ec01f894b171a09641048027139a322c20689d50fa21c7c32b92130d52026a042c035007600fc4a58b8d04b2082412d82a9129a2eac4a28b79138202fc4ec8087010a00f44b2814102d226b4094812b01c2035c7d889dd0b42109421387d30f6630ac7d784c71599050601389cd007e00ec203841708320064645847313aa1d1c5a240bf804e273432b86ab017e3f2c1c689b1136a05043cf81db13921f843ee89a5247648e44ea89dd196a346407b86a106e21c7c84489c30dd227420edc0bf02821e7c01389cd11ce)))) (q (q (ReplayFast.packedGroup 6 0xe34549898f049203244948209086602fc12c41859e561ea2019c5810a6a061452580a9006628820c2c7ad0eb21f9c5b587ad0eb2061451b86b904e50616536853514421d6412484f70d5611dc4ae87ad0fce1e8c8118123030a3fa409a44f78a6a033c543824914421eb43ac8033026e292a053c5b306be14d429485810f5a17e45e78a2314de28e428b8ca5009623fc47e841d014e121a1afc98f179e264a163c03106be17d416343fb9e36134427b42c79e1a0fec012840d02a60b1c52786ab1b150fee3ee83fb04ce19ce09c89c88beb0d7c018802504ce17d48e082190b4117d613391c12461168609c8c7486bf2b4c01841fb8b563d2c1be415582aa07420d2c50f0281057e5b7832d195d0556189884a81d706f4057408982b2035201cc65723c22f4c55a808901ed00c60188039022e03ac5158a550cae1ad45ae8a9b02aa057c2b68e0f1079057e4058a8482ab00c435a8b5d01d628ac01c811714aa2a6c037908502aa2a14915923c82ab00c401c86b50cae2fa42b6815481d7239c01cc0310d6a38bc51580310d6a2d746ae8039034a25d45bb403980621ad45ae8a9b14ee00e45208aa300de057c2b68c7b17ca37a40848c6d0b42299c41980eb15d626cc554415f80621ad45ae8a9b210a01bc01c8a41070229dc0258a85245614a46548af311fe295419180c9071a347a01cc0310d6a2d7454d85f514563f2c1c88b77150a033c037922b210a14a46548af311fe295446e835e80632ab401c803103f63f2c0af41fb95362a8c06790851799057e018815f0aea09020afcaad007200c45208a2b0d5629dc54d847711b6229491590531fd24522018c039155a29dc31b8571145600c435591c5148211dc4198be5145629dc2b886ab0cae48ec58391c51482012c5588373150a29548f180e3134a07ec0fb8cb51cb500c62b891c500722a8c7048637145600c43e88673071a101c2328c651d3a0824114815f189919ce2b88e091a6d00c6704803108ca2e04660403180722a1431b8a2b14aa038c520837b14ee012c4798109025220cc5758571019e01bc2948673154638247b9803091e715c47048b810ac500c6551863700722e3457590d100621a0410489a68ce7113404981090ac6387c2b240398ada2ab453b88cd15361f9c3d18b310d722a8c7048a4118ea3eac5338989155219cc32c8acf009200e48cc48cd919a1aac31b8cf70201233667b88cd13f615b4479862d18d63a4c066878c91e723345bb8b0b07220e348f28118919b2ddc435c65712e9202e7f489bb00491ee62528fe28f3b07dc12345a1809616823c7caaf154e2aac550864b0e42202a221c65b088619ea3a4c71123991c76438837c8e27061c00f46c581ba03943f9467580921ee2204c04b081219d4386467f871e04341b6467590560d9a321c5f90bee0f5453c42f985f2094e0378a8f07061e544a788030822262c00b842b07a6296c1e587d30bee2e942988a49129a2eac1248643143e094c0258a6a8c870c942b9811502d20e2c62a856720f20d4c10e807485f301bc54783830f2a25145bc8ce90c2a253c401894b118a262c30986030aba23e447982f917a2103c42688bb13a610bc03481d10b8a1ec453584c115fd184e0378a8f07061e544a28b79131632643e98f4b14b60e5c52486430b22184a321c06f151e1e544a28b79131600dc1f28d5f0de2184e6618a8a872f1e544a28b7919d230b43898ac486b70f9481d8d5e852701bc3c88a8e84e31f8414941b18b82170c3f5419b8e560df209bc123223d04ce35c83970446136c3a48053026e413c857835b065242e433f82c908ba19d438e40a98aea471402181b1020901be0548a8d0d6a38bc03740a98c8602a43ac87e70c6e01be1388a3501522a44321898b143e0e0403787e1151a0c140998a890e4a38dc3e887cf03362e3443388a5125a3bec64387671dfa1bcc142c1db08f9066e50f8271146a190c037813314d6012c3f08a8d15121c9405487d1080e31d4012838115222004645820904523a748918a490f3a2f9c4e19073151504ce32180a900de1f845468a910d5609c451a8a1f14d611dc4ae81330dce2b141428a488267190c054806f0fc22a340cd8a7915221aac1388a35143e29ac23b895d1ee2195c4c581330cfa1134104880110d6219c463892d1dc638a4232850d1b3a1c7c3e88efd006d066e35586570c8601bc3f0827101522a440cd867d041233d4362419b8dce01bc2bb8ab104e228d432187e1151a02a4548838d14922b144b088031c2a33bc012406f84e202a432187e70d6a01bc0cd8657022e1dd4480419b80de287c0cd865d020109d64a08c9a833702a41388275151200240128a911492468c545819b0dce2b142c4c97d12b5066e5448643150e02a45488275149209c451a8009004a468c5458f2b082219ac3f386b5131619ec535846108be012c776819b1bd247e4309810900fa137c2d0816b065a20bc3fb858884eb190c0548ef10fcd01be1388a35143e0e04543864301521f9c0e78a7924562a445eb8a49022e2a2413a8209119a009419286b5131629ac8ce804b071a3f8c037810912b604ac08f8ce918be20cc545839995d639b43a542758d6a0324138c0a90d7248dc5dd839914920e5c111924100a609c413a82e30e92045c6d191fb1512360c54584a50646403432d872f0206) (q (ReplayFast.packedGroup 6 0x11e422a81e50d321adc51a447996aa13920f2c2091316113422a868303fa01a437386fd075a233c54581e50d9a1b4427584b681b32ed453c80e300de2a3c1bf87870682082431e83e91a9614b4295878316f22d544c587911ee2252c4a684e50d32076c0fe8aeb1756113429b8a35075a1ec40f186e70d061ab4544868d0d1611e406c872689cb01bc5478a7901c6150c3c389ea897f1adc75f4387870e16cc2e3898b0fed0e1e4c385f514f10b7632b83a70e7e339a15ac3831a821e4c182894b129e24bc5c688030052097416f82b50852370c21787af03b6321c4a3884911a6139428c801705b90ad61c183050f26253c40182df129624bc12e8b8d0052350415a8efd1e1e321c0ed87af109210c40ce81d1097e234c23e84e305b60e1c28c44bf87060c143c9894f10060b7c15a87ce85bf0f9c78a42b587061e4c4a5892f04ba0c145c6802908220ad212ec6f3097d00a6014802d04b90ad616f83830f2625145bc872b065a0ad40a042dd87061e4c4a58b8d128a2de418281d10a220b741c345118eb613943d9832d07ca05021c3c3871c6513de288861b0d4e10aa24cc03f058d113e3808ae4887325344818df0869f2d543c190db0a7e150421c84550d8a194c3278a9c83e707346664183970a1cd454e41779842255443c87d308223d2c1f181fb06ce20ec24c858f04e63e2c18d814c807f00fc2bb91c5007e2d4c1f1833509ee07cc012817700de468c1a785a10306162451d830502463d5c37985ab1c5a38dc3e788f70bee113a2c4c58922c9060e01f84f716a607cc012833502ee468c2d0806f07c637344cd8aa509fa19ac33986911946060a348c4111e5519ce1f1895b18421ecc13885f58b721fda0c1c8890c9628f44cd8c6b01ae29cc19f8b510eca119c0c145a196a60d3c0f9802502ee01bc2bb85a71e9a30843e887cf053e256c4ae89610822103c2fb85ff10ce328c497891d100609c41be88710b4226cc55245a18b4228ec2b086e90c9638ec2328f2f0d2116861f1837513060c145f38c8708621bcc4c681410392289227bc03f16a62a7c51c85a1004a468c27b45a191521f5227bc34f213e2a720bbc5770b9646ec4068e9321ae059201fc015019e29f40bb87090b421ad427b803e8b43005427b8b5d150113de00a8a33066a1d645f39127234629fa138c5ab1c5a0cb20bbc01502ee29f42b88b1515021c943748c7509ee29fa0bbcc2112ba24bc00a8a7d02ee2a0412cc571162905de00a8725190e1c24519412386061a5200ac7ad0246005409981770cae196c32e838d125105de64e8122827f15942b1860b2011005609182710029048e09f86b9024601bc00a863709fa096435a85b30a52022c4ad88dd02ee30a4513417781162584401895d125e256c46e83e30d721ad42d985a10656047c0bb90270bea2f5418289c3081e1044323876708621bcc5388a250a1a072447b45f59e9228522d0c5b30a5200946148e151429096609f86b50d721aac091806f0b6628b45288e83060a096463a84f78cb22e4209fc12300de16cc00a87ad0ae22d7492691c506e604fc5168a51060a096432c8cf5004a04d4097840d1fc90966528834f149e44bc6918646827f00545ae8571238a473c0f980250656047c1a78f49142a378484f8a248247005429a80cf0d563fa4012804916ba1682017c02f00561512053c02300a90056053801504b201bc0918117066a16f42fc8c99004a1f4c7a585ab080e04fc1e58faf12be13dc481882308a60cb209fc32b218604fa27bc52912b625544af88dd10f2240c2a0858f19523c9405d80e6824700542de825900de17e464c85290a6a13dc09185f9193200942bac32b0f9e047c64f44f7814e1abc00a825900de17e464c80250656195c8f08bfb0cae029c3578535242638d41218dd10882478a12cc0a70a6a033c7f48117004a002409bc91718e9048e61089550f9e21e47a585ab0b1a163c275837d107609cc45a40a78f5a14d405381230266033c3d681368247029c091828d04b1048e29a80a7002a17e40378fe9051a19ca053c0150b7a14d42ba80a712b6257c46e89030246239c73084f6887729140718a1a8247029c4ad88dd002a14d4067806f1bda14a42fc85f50f5a3622053c5750f5a048c6c480a6824715d400a85bd0876048c3d68240887714d47f48049220d029e00a85bd0f6a1ec41598535019e01bc00a80a7087629ca2bac0150a6a16f42ba87b10f6a0acc9208fcb019e01bc2fc843b1b4e29ba21dc0150a6a033c03785f90a5216f43d1899b153e37846f68b5511ba23f421d8b851e96375419647a3994a23fc46e85f5979a36a22bad24112be240c4ad88dd0a6a3f2c06784f780de37b46dd85f91e7248fa024c0cf0cae0122139c0bb02de053212cc1390f9d053e0a780c990760df205fc0e3017901267f4804915bd00ce78e8728802b263c29a8015149602fc5108aed01923fa401940c98a6a22d403740bf8a6a1eb42ba8ccb020900ce2c38024802b1eb400a81170d56472200ac535019e01bc0198a970d6a14a45e38a9314da263c6218a21071a02fc5aa8b7911062ba456c8fad0a7e1ec467487b5171e193c06d82b3002902fe1c683230a6a033c0378a2115264674536882f10ca38b42d580c9146e3f8c0848d0f0096036c1c080be81930e341918d55044639cc5939178817f) (ReplayFast.packedGroup 6 0x287c2bc852d149202b4548889f0f9218fc1e58d68833f3d843e98ba1085e067c1968367108e217c3b8433783922a2439284eb12961f3c3e881c915121c941258a6b0822103c30a892f1e1e14342ae424b839229e451a824b1492230c25283890d5a03fc5448b4d0fb63e04013424b83920cd40608a5b015a2a446778a89169a104471b875914f2007c30a87250f9e15742b5898d1e2e137c48a40ad80de2a3c0e48793128a2ed45bc80c114b618544c583e31efe350c6108ac515161bcc05683b0839329e400f83d5151a29e41258a3511de29240378a8f0182296c7e48a9107c629ac30a898b0f2a30b46af89451296253c25a84c7176a2314401840f0822072400e83b10b920cb481d82b111da2dbc1a288b3024304846a941c987c6018c0e489a11a960b4418c887d10aa083a125ca8d00de2a3c5358a790492092c524852d143e1e644a2894d16f22eac19b8a9109860f9c60087b4866f3f2419b889b0fb64974544452d8af20e2c2d744c380de2a3c5358793129623144a28b79151a092c524832314f218544c584c30f6a1ec41e583e51a7e287c025852d03fa01a445988d5130a354a296c4c1098a2d0a261c06f151e29ac3c9894516f20c8c53c8615131614b43d983cb07ca204c69f876b09862d0c50f452d8f26253c401894b171a1ebc26384b507621724208903b05fe0ac4296424b80de2a3c5358615131603043c98a5b128a252c4a78ba51f922de45c688031522308456285310dce131c207841104960ec42e4820d20760bfc296c8f119e621340e8424b87c601bc5478793129e200c4a58aeb128a2ed44c582df02fa47ac1a28c390f0a0c6c104824b1c4e2a2433c868c8a570b4c39444b5928a253c25a8b7910063f343d944b5928a2d1c5bc918307610e1e078809707390a5625a89b085230a5432c8ad684a7094c52441e787162e6c0818fb0803f007c54881a300de2a3c3058ac91d4e17dc3c987cf0fa6251420887db16f2079c5248c21158a169c295855b0a5a0a541488a8b0232143c74983868a5b0cac2978713079114ae00f806f151e2a440d18793128a2de45248ac50dce3a9c56485f70fa61f6c195860b17fa425c1b8836b073a09141748573151214bc2b28cd91ade1b8454541e79d4e2b2400f8a910bee1f3c3e987db06561044305861520e228d40f3837106d609141748a890a5e1ce41f7834d00b2184c53c41e78bee1f3c3e987db0abe156c0f387510cca32ea0f3ca8b0e5e335c544401f803e079c38a8a4883cf079c00f45119492079e0608fc914b5007e2fb81e7151a2b2475385f7065614441b8801f052a0d2c3e74511848a36b2282c07908c2155481f8e17019a0f0a270c2f3037a141400c44b79216157224ec1a905b61572056c1a307d61ecc4b386e714f20e4c08f405b852a0a3c0568019093a320402d4485834613aa22dc00716b50b6622d896484a701bc5478383070a28d450f832300e1068e12981a300de2a3c1c284b7143d094e0378a8f04a60e0c51a42af8b7a40aa129c1a3044601bc54782530f5a48ac5be900c84a701bc5478253070a287a129c203034701bc54783791491007e1e083c907ee007a060c3cd062e0e7c0378a8f06f21f6c63a8c991742053c2158429002e13c41698823062623d40b78945176a2204301833f018214ec0e681cf179505be0378bf9151d053e1e68317114622844448881067e0e9429d82d9034602ec0b7814e8427018c0e841e98ece1d8c15884c103b5079e64c8a5a81b301bc5478a1f18ce251429a80d9090a01bc5478a1f18ce25145bc8ce912962bac4628819070a262c52481e7055e0f4c0a082a914b621641928213042215ec0f4811f05f2094c545850f0f9e13a436941e796f218543ac820900de2a3c4c587b51abe1b9c1588e270282076c15487a9151222dc46988590c96084c108800f03ce078c74c868d11261cc429b84e108d5036606c8a6a89d701bc3ca8a8e89cb193c1d644b780de2a3c1b98383126e28d2242c06f151e2fdc2e28b8f14b616444e243db87a601bc547898b060a0e0c6158793056a25144a5894f0a6a2de4497880307b6097416f83b088f32a146168a8287d31d1c71a418b80f215ac0c540838106152c2f486808727249450940a58b6e02920bbcc21157a0f8c5ed8ebd068a1e1c18c858f0b1a1f3c0b784eb02ed0dfe2308ae6866f1c3c77286a9044a1f2a11dca830a5224e2052c8e912b602920f2c1e50b6e16cc4c381da83cb262c53c85c503b501360378a8f056a28d453c85c70b8a262c3d6922b0dce1ebc37486f5047601343a781db0c2e196442e8793128a252c4a78b5515d6200c0f283371492088c340844d04460e2425280d70a861e0c3458937045225ca19bc793129e200c4a58aeb128a2ed419e8eb706321f04117868a809b08ec53c85c71316171437a81db10121b9c0378a8f056a28d4356839314921e4c4a2894b176a231455a8651068a1194535804d0a7a121211dca790b8e262c2e286f503fa215c0378a8f056a084c3d5820f063247ac29c8aba83cb1d74393819d8852067421840d994f2038c0378a8f16aa03642a0854308a207943c289ea83cb29e42e38b5504762ed45bc806f151e0dfc4c5889303ce0cdc18d83ab003a1eca06cc819176a262c53c806f151e038c1bf87830f0e14ac296863d1a960d041f480d9151a))) (q (ReplayFast.packedGroup 6 0x8420380c114b60cd4184832504ee2c0c5878ced023e04f45444021803e2a1c81b8041143e03043e987d1174200840328a908043007c54381cf00de2a3c1c2898b0f2a3ee4010894d129e0f944818803085e0b4c0bdc55701f340e469c4065803e2a1c0e7806f151e0e1419a87ad0f2a25344a78bab1206200c217842b05a613c4155887b113223441f6806502f605fc313875f2036146a020c0c114b60c940378a8f0716068c51a83830cd2010454880f91a7e03f423083cb1762155207cc06f151e0104548838b0182296c33484b3034628d41c1801f150e262c53c922b01621e5421c8945129a253c0b48b791206200c2038ce908a6274c3e986c10aae38dc3d440418716030452d866900de068c192801f07e6301c38c80f906aa1fa4824821d00821d243548bee8347088c1c580c114b6068c4ad8ba5090a2a44149c3f32019068e0608a5b064a41441a980c114b6007c1e583f31cea2a42060c06f151e030452481a307060e1451a8a1f06460a4c4a58aeb193217dc08a8c550ad241ec114811f08ca2a245d48a8a83470eb40378a8f003e2a1c0608a4903462a44206839f13160f5453c8795128a25344a7843916aa2204481880318ea326438f83db143e0c8c1c58c55090e073425a807900f612cc3b482a108520f2c1e78355028220e42878f5d15150a862068489084e20ec0ed82a1075112d61c583231d9626048474487885610bc31383cb079e0f4427883550282035c25e854687b7103400f8a871316073c62b842f0c4e0f3c1e884f116b205021eac3ad00de2a3c00f8a87081a14d43ca843919322e84321801f150e326463a894f10062534481840d1316073c217862705a60df427b8a6a875b068c548840d0fa601bc547801f150e0e5c1e883cf0796169c0608a49081a262c2fe85fb0c321e544a6894f1756200c63a842f05a613c41be882310f60fc453c90a9143e02e46a48a8b14d635b48c54397881a2e8c64c41a3881a01bc547801f150e068c1a5c3d31f721f4a19bc5e90ce24562040c54d08c2020217cc65d0cae20e4086838b0f710766593900481f30fcc192835901f220e45c481d90d010b7607e90f6856b1f241e58952850b196c92842538f9223041478d02849b0c6c1d641e58cae0726354883c82f305e42fd837c82f325145bc80870f9d04f6545864b003e2a1c2fd8a8b0e5e1f4471886d316a2438416d843d092a225c225412799b22a2a06cc68b0d1e193423540ad8a2a367a026c5c10dde2afa019c3790f26253c4018945176a018c1f08d2b01ca31a43c38319063604f4612845102f20eac2188853060a083a00fc0ad00de2a3c53580d9003e29240608a5b06560de43c9894d1756252c5758535131601340f2836906e2042408a8a1f073a353c093804703862a2412581c90065092e392878506320c6c71b86790d11079606c801f149201340608a5b080e106420b8d6d1b022a2c32c8b4d0ff62a220e4c06f151e02b400f8a4906f21e4c4a68bab0a6a042408a8a1f1a9e3cec7b3404d80de2a3c06c801f1492030452d832b06f21e4c4a58aeb0eb208a408f8a8b069643846768a888067036400f8a490182296c1958d6d023e2a2a00fc06f151e02b400f8a35070603643c9894516f214d430a803315220f6c15a8a5b16f62a2c807806f151e02b406c8a3513162a241c18793129624bc4a28b7902461c947b88ce90fa21f3c71b82851e1d00ce0378a8f003e28d41c180d90f26252c575892f0066301c66b8a890e4a321c37390490c76072467a403394b601bc547838301b21e4c4a78803060a18543ed8033002e10ba00fc0ad0a6a007c0cf804d04460c8c1c484a51b1e4034593819107e60dac7ef85eb1ed5072606c801f0cb207242b0404d844601bc54780d9015a2a440d18793128a2de45aa853503ca1b9c02686e9171e2a2c52d8659064a1a0422685470c6630aa0f2c06f151e2a440d18793128a2de41118f6f0f65067e111865719ca1ab433e84d920b1036606c8a6a833b10442ae40d981b228d40378a8f03ca068c3c9894516f2094c195894b15d623140ce8a8b015a0be426f8ba116de1cd420387cf09da2d442438a89009626bc50f40d980de2a3c0f281a30f2625145bc825306562a340568ce9129e200c5da8535003e1adc6c78a1f01b219445248389044640343bf8b2707963644203819e833b07940d1806f151e308c546824b15121bf432c86bf03ca068c03780ad0c2a2a3c4c58ce9049a1fd45248c21158a17143d48ac5055a0f8c3c989451296253c5da8aeb100625dc5e8819d12160e5a126c06f151e07940d18a8d04962a243c9825306562f444a58aeb0c2a0b742038411049a1c7c7ba87cf0aba046c4b481ee849b0cac546824b0dfa196436e8cfb0522091c1b881190236093216ec06f151e07940d18793174a19644c5801b193a2922129c94f100607940568ce9034614d452d87db07a6067a125c6fd0cb21cfc35491af24260b742908e650db907965488a8d0e2a14420cfc42b0f6610a43da8fcd03ca1222056ca79033e02b20e4c4652271067e0378a8f06f2094a056c4eb12962e3419b86850392092c1828a6b0eb218544a788031c6e067c3ed832b015a047c1a540ad8c2a29ac0e4824b060a0cdc3428b8d129e200c71b819f082224bc53c801f1e1e321c284850d0dce0d9c42f82310096) (q (ReplayFast.packedGroup 6 0x1b9c1e5805b1929041681b8f4b065903b61f381f2806300c485440cf821a15a202dc6df00b61b72054c0ed01a901b63328951218901260de81b90b4a380406a40398022267c5328aa70296051c15540319f42135c16e9051072a3ecc7c640259486299c6168308802b0dac1b8837304523412008c011031a14d408288e700da3f2c27e8011031a00540188153007200943558b01003e14a42d480491bc229448c780e3062e2d5a024c18d0b52054c00a8031007214d438581390d5601b40248a45145a236c50b4049831a16a4294806d09fa00e40128317079a08445ab892d01c610ec7d58a148023054c036818d009200e401280cf022e00445238a7d079a239c7e58a1d22ee28cc534877311462294433841d125e195c0db4011819e004491b80a8802301242b681530482054c0c68039004a00440d08139038906862b6865f15c619dc23881a106ca1592008c0390cea004208bc0cf02a601b401c8a9f15021c6c14c40cf822e1a140c68039004a48dc0674211879a0c5c46e88890a7e36c419e41538072009403680490012099c018801500720094036818d0d76291c00388a107463a8c64c4117809201b4108410580720094067c0cf04f101b608b806d020a48dc12e410580da045c0248039004a099c5868031019e0054930406d822e04140368031002a054c08b8049007246e4136406d82a6099c09c806c82a700e4012811702a6033c00f8259031a01241468267006248ac00a8a1d07a6073c2fc8ccc851b045c0a9825d831a033c12e801e82a709640a991b1022e01243f39237020909660c6811709aa096400f425d8bf200e44584117822e0974133828d027109e6636801e84bb045c146806d8022007c0c6803900da00920e2c06d003d06be36682790d95045e35581170dad06360c6838d009206bc108418d807201240c681af146e047453681c51cd61aac53d80150062099c54b84771116335c2c941c5809206bc01c8025020a36f20d7c049246e3f2c53d80150062099c01c8dbd004906360c681af04ce01245108039004a3f146de418d809208440248a21008606320d7c049144200c400a8a7b038a06bc10841c5809228840188015197229ea0d7c049035d070623288be815304140218049007200945498a39153e02a40e08a4d031a288c20690528383012451c8a93007200941e683751b7e45d40e08a22815301240828a9f152600e401288a311422294497914b0272071452680070152054c01841c590ce20c45378a3900922a4c0828043031a0e3451182a30702073c0258c52820b00e413380310d6a04140d5801514fa15b40248039004a02a45f28a4d21be001c450410584ce00c408286b5007200945bb8049071a0022082c015009200e40128a7b1466033c5348d41171e256c4af8961106210744818803020a28741c0804b0a160714204425980721162108c039137d01261638015119a01241088a470ae2136a108c049058e0054466849904220e6c50e4211858e00e401288a911421acc1e9840d023a0ddc21482f700a6305a024c2c7002a233401c80251466012452388a9114238545408b190931012646682c7002a28cc01c802507a610344c3833514d218dc50e838100960964540830512de2e5421488a3114222944338b79125e322c5c78d4304ba078c53f82110092216400f85b90551075e0fc829a83871c7413f41a7a0fe2ea20d1c333197e1912080c6dd157212844d5807c80730404195803910d61e32080c1a3065600e43c6865d0cae25b408041a3a46e00e2065c195080900fe69887b307c6292a01cd1a30072032c018801514663fa419581a30ae2069c00a87e1162e2f0401f8a46834f00545348a7f1502429c31b86e9060a287464389c31a4e24b452383cb10ce0e342108352834700c400a801f2456432400a8a7f18e22a0400a8a7b020a28740e78ccd07c6291c08b8d2f14f9032e3d682c70152032c13380391fd233bc5ef8cf521ae192432d8119125242f43cf90110b4e068c5198a8114f629a43438a1c8347007c29481a31bc2294454b87a515e5068e29484fd06be2f3c5258a3714da2884576804b0a8234a446c81c3161e092c4224039834e00e2099ce2d03f500e67338031002a04cc7f490c9007104ce5638031002a1f841c88133148d00e65638031002a1ae43f387cf00721c7c48286591dee075c0d143918d722b1c1c891cf0fc200fc02991c2805700ac01683448613009453242ab892612343f941798cc204641b8416f8dc61b7c27f852e827b0f8c1bc8c2d0f2a357c2e185c1174a1bc429881db206e103c0bc40c18dfa1964037c6df0dba132485940218cce411200fc06f003e2a1c0108a4902de40dc09e8a8917a22e141b3885f06fa225c4a58aeb128a20640608a5b05561f44203832b23462a2c325830906aa0ea64e7800f845e07ac0078c3c86ab09241ce8d57139d0c2608a8e4706e10aae09e8a890182296c39789c48347444c36e413d818233bc52d4127881e40dc3108453084a0cb44e0825680cb0f846238feb021501061958cf515c6198c3308c63023241dc1b8402180de2a3c0208a1f070a2c7c00f8a870082287c0e7806f151e0e144c590370042103c0328a910f2a25144a6894f174a2de44818803177a0d6c196817b106a3b6c0a0406580ca030452d832519da047c0938a8880cb) (ReplayFast.packedGroup 6 0x1b4a01dc787036e054c0d086e70f5a145c37886ef0b7a00ec1cf859f06320c6c610895b12be23744818ffd206e0324229840f02d9167e3d6814302a603b42cf895900d9167e1ed86570d5246345f48dcf0d3500ee0a182830e3e0cc432b86a900761dda2cdc6ed0dd605022c9c06912461bea2c8c189036e04e427b851713b6163e1988c1a8517335c14589288ab717dc2ad45899c2e155422f90d702c915e636983f18916139a0c0cd2f00d90546774816481930cd40d08f2b0fa240dc5d087d30aee03240368737038e17e40a0883b07e215e407283e102a2060445040c98fa21cdc0644581895601f22bfce630eaa075a064d03717420df202bc411081e2bcc02b85f90bf603240a8405781c60ddc0e78411081e2bcc6148d290bf6238c02b83e11039079e0f38c648af734bc0db41a5834a1f3a2bcc0ed03421f445d085770e3e1cdc0e381410a4224c22bbd0370ae3143c3e8456d84f609f401a456589520a9400c455b839a054a2a5c5eb201114f618b80ed036e1f1476587c318da12aa29cc3090a6f10340a985339e5601b2297cc990611149e26181530a5a01b42938cd88a5b33d4020866302f219841528165101d149e2fb82ab09c2132c75241cd99b201b20e3c1cd038e1faa290c0ed06e60dd41c881bc8a37289c0e78a968a2f054c3748146897b12f40e3861d0c360df42c68897174d0b3e32582cf0e6514461f281da87d302bc1f444e389c626a42ae450b8ec613043b342ef98aa0bbc0b445039592363a080c665020113fe1c48bd888f31d0423c405b8042016a001c6e900050be632d82f889fb182c4a444f78b0217c227ac5810be513ae2c085ec8963160425844ad8b0212b200fc5a3003d139e2cd801e89c3167c00f416182c2007a0b2c165003d056e0ad801e89b7174c00f44d98bae007a26ac5db003d055e0ab801e82bb057400f416382c6007a261c5d5003d127e24f801e8957176400f44a98c22007a251c609003d1286303801e8937181400f44998ba2007a246c5cf003d12262e6801e890f172c00f441d8952007a152c60f003d07a624d801e837712ac00f41b18946007a027c6e90e42145c3b0892b1032139c3e785fd170a24b420e8b871c7606ec15281b10da90076015801c805300a4027402d805a07a21fdcc7907f51216294879a80bb028434e403380ba00ca23cc659136911de1bb870688b313d4293444f8fbe2cea223c6b7240d10ee07b867e87170e2c5f7428d87e60a32213cac922090be619482f8884b19847114409805a1eaa200c32b0a5d0fb614084008467197411943db8cae48621ead05702a50eb62208f7886cb1d1c1c8425586f20952075cfef01d60d921b0ce1d0f9e1c7c7a74255870a285c5258d7906e604541d68dc507aa08a412a871f202e3fbc5f6832b15d6290c3478465081a0f6a12acd79070a285c1b9811505020eb46e283d504aa2fb45758fef0656290c11c8229081a273c1ed8a4f08ea275a12acd7904520dcc1c28a17022a0eb46e2840706c20f6c232879112962bac12a868c87b735e411c81150ad2281c5b9801e87ab0dcc6bc8385142e04541b2836f0656405c1ea90b70ad10f56203832b0f160dcc6bc8385142e045414083ad1b8a11d47958a4f17c6275a1d6c23d20c60dbc3c580f708e2388c2708568873b169400f439b822a363c3d38ac9047242541b282eb05e61e2c07b84470dc90e565278385142e371464f81150f222fac4a543918d622f4c3c589fe871f29541bc8138871b140c4fb92550ead0e1e4ce856886cb04541c7836c86bf051c0db8fa9024d05e63c58663048a05e21aac65b0cba0462086c1cf070a18944ca843081530434054401180220d52198c0111d610b7600883868477004411d42c7802211e2155c01112c50a8e0088b9e853700443c7429780222cda01ac01100690a3600887ba850700448504279802221d2136c011222d099e008910c84bb004487742598022345a120c01121d5084600890ca81670044059420b802214ca0f9c0110739071600887e2837b004451f41b780222a620d0c011133d063600887e882a70044553414780222aaa0a1c0110fc904e60088aae824f004453a4117802215fa082c011150503b60088a5281970044514407380221af2036c011154101260088a99155e03b42fb85f9003e012438f8f75214230bc49d404980222a645578a8301da17e400f85f7020a256c4aa88dd112201243178011155e29941e9840d153217e400f85f714a600248868073028628a42d28b61050246bc08c8dd68093045c0938ae500da012464180cb16c20ccc1e141278cce008457d829706621c0c0ae83c700d63e5a024cae500da320c0658b610666012208bc325089e1c04641806d0b4a128c6398fb3009101b60ae806d02c901265c5875516c2012400c410580222a642fc801f0bee2abc54185bd171e277c18440ed80222a0c2de86bf0eb2326418490370f9e1f4c7a590ed0e3e101c1958117011e04141be8877124e1cf407680670506049c6619116824f00442de899f0f6a33344ad895512be073c46e8903145248047f781690a7e28fc529820b082503b60088c9906120cac3e9840701da267c0a083e50f6a33344ad895f039e108c4338903145204547f7816906e228fc5298229024d045e0088b8508a62a8447e865f16f230843d887b514a6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c05c80ed06ee131c0db81cf027206843738759055a031c2c982b120ba40ea063c5a7036e04740a9816b02e61f24063901308c2276c2aa806d1c2e40fc7918c3b019a3cac20383c922860ba484b8258818f03b418483a3081a228444082668173131c09c81b70dce0a34184840d20aa063406480b902e605fc70340b98eb2068405c82b30b2502e620681a10eb203242c98c57054e3f72041c535007606dc0a981a10dce1eb428b86e90de21bbc0a180830b4e1ebc2d685c302820aa443f80fb039e04b407680c7019201b447781bd0172049a096c11d036e1eb40a18153066a0ddc09680d70aaa117c230812702be0cf41048e2700da3cac203840d061203dc2c4837f226e3cd40ef415f839e22345da890311423abc23b8d73081e0cb2096c377036e073c0a9833f111622345da8aeb175622840968ed71ae60b4421882510612101c4e7852d00d903ee0a980fb022f057c03640fb81961eb40a189db0d52389c6f982bf00fa03ec59f408382a61bbc37885170a6a00ec0d086e70106032c19c80ed04da30844ad8889022e06f435b815f00da195c4ed8e27088e19ec104821702d6117c1a180b71dea07f20afc20b19b1045e1ba8bdb0416082466c8e2700d9020e3d6814302a61bbc37886e90a2e14d401d81b703421b9c0e78057066a031c03683310192020c1f38283024e02e40de80df8d6e0cda05cc6f10dde07f4413804b01720e6441940c9870223bc0de40838f5a050c063806d01063caa063c3db048d020e0db81a111de06f4208840f0f6a257c481815e80af073c0d080ed04da0ddc6668cf91f1617f42fd840f01be1faa01dc1530076032c04181bd00ae032408b81b7039e1e1c0d0817d081a103c2088309051a031c09c86e90de2057c47e8b790f6a155c1f381a482bf073c313862108a6057c2ab83670096256c41588310e1905f67958cd700d9045e064833500ae14d401d80cb010606f41c081b702a606842638117061210341f0840502f90f861c081cf2076414c768842b07a2164a0bec1cf114620c4096857702fa208c05c4117898e032402b8083036e054c0d086e7051a04e40a185170de2170c0a0811700da091e71389db0d52091a08bcf2b0d22103c08b43ab87960f8c3e48138819300ec04180c8855b0f7c1f085928193002418481f319de0ab467a40c78dce12cc26084c709761bbc09c90130f92130c2fc862311f6163202bc03b0196020c0de8381036e073c0a98105018e03b400480e30192015c26084c7098a2f12064c2b1056640ec5df834480af03243ac81b717ae0c6c3c381a10b2616fc02b40c9836e2f5c09c831b0f0e1b9c0a382110dda1bac2d3805780ae0322063c6e7018e145c0c6848f0271031e063831519d9031e0a9806d018e3caa0f3c5bd0aae32a2063c33100da031c112803b020a020c0de81b70196054c0d086e7080e103418483ab0272079c202c04b024d0eae8248b9b0312306c2c041e78822103c1c081cf0f0e16f469480e10fee045e19685fb19b1031e01d8105010606dc3c3815303421b9c713806d022e3cac0f38139018e113472f868083cf101c20681e70611031e37886ef0b7a0eaa041c03b01961e1c0db815303421b9c04185170de21bbc35b80c7020a2f5c2de80ed07b6088c0368683089a0eae29f8b5511ba23f44ad8453052700dc79540c78106145c35b86e70526031c19bc2230fea0cdc34140c78106145c14987ad028600ec18a81530dce03b418c831b06fe085c11080c7080a01f44ed806d1e56101c1e185050b220542063c1a102d61fdc1d5843301ea0564063437f8d6e054c1428e270cfa206c036865d1be63cac187830d080e01f40ac914285270c2418b88ef01d9020e01d86e702720a4c1bf8309062e03b4111854d201a020c8368eca86ff2b84146818d0d6e0dfc33e881b20261f242a48e5e86ff06dc0a982211a061f2480989db00da3cac2038d2f0a4d0a4e09c81b70076032c0e78787062a06843738105052603b418b837701c60c241bf8209044212fc10887c90eb20f2c8098345096622345da88e111423ff481d8592897f169c57985f909aa16021bfc0ed020a032c1bf90130f8a12fc0c644cb82ca03521bfc1b706fe2bcc2fb85f9095633d457884b589c2196c0b2437f8b4e16a410886b70d0619f422e84cb0cba059400f429382721b9c1ed822306620a4c14142ad86aa080201dc03b020a0c542b78115217a1e3212bc37f0969091e11281de80770c540db8153007616a4676806d1e56101c2068fef0612045467a8cf706e2196c12382e902db05941e4403b807604e418a81b702a614f40b6829f055a0ac415386ed028e095c7958ced00d9095e3c2831502a6101c20784111b8e3fbc08a816906e606f41b880ed045213bc18c831b1dca01b4198859f10c6095a2cfcb0f16062e145d486d3087a00d229ec7870f0a0c540a984b30976131429f88d9160633b403683311e5631d4369840706120fd613b9013078105b609c81b70dce05b406480ed07ea1d640c6848f980e14f418443f58df615dc48f40c9836e0c5c18d80c91ada051a0b6c139062a06dc0d086e7080e103420784111fde0c2408a816906e203b40b68759031a08443e283f5202613bc26b84ab0d0217e432b81cc82db0c6c18c87870f0a1bec2c9891f1ffa21bc1d5850f065a236413f848f1606) (q (ReplayFast.packedGroup 6 0x11fc18442bf8cae045c33b42b78dce195c35491d519be0adc55a86a319ae13ba15bc4410ced0a4e1d68cde850f1d1c7248cbd0032147c924877a839b1aa432b8e4924260adc1d6877a8383062401d86e703821aa432b8be903ca183466f811b039a2dfc23141cda1e235bc22e8279233a318a0e0c9db1c4e0b14434805883131b9c0558fb7007502ae01d86e70156147c0e0803b031212342ef81050a5230640a980ab09be01b4198864b039a18040938fc90612103414383cb07f203b418b8d7f109e243444a86890a760e94233814b0ad90a1e01d81890fbe490a0e6c8cb1f920c220c4c03b0156147c37381c10c1606220e0c0a10e8a195c35490a50ef6243c18841898156028404f803b031233dc21341898076054c055806d0662062431d81270c9604e437786f109be02840d08105037e237465181c10a52213c0e6866f03a7140c06541cd83da34f45d441c18156137c198803b0c2a1f3c3e8840f0339062604f851f03120a0c09381c10392196c32e919502ca13ec1ce41c999ea0a0a0e0c4df034204e437886ef020a06fc2d58f2b080e103c19687f711ba06840c78fad019603940b480ec837f256c149418f8a52192c46e8ca3109e19bc0f689ce831326342b5818e815700ec05585f70c1a054c0f281cc8157072401d86e7015606240df86a919be24fc60741bf803230643ef8757037e1df431c89a4837f0b0492141898076054c04e81e500da0cc4325809d03ca01b41668c19091a169c3ef85e50612103414f81050a521eb43ac81a1024e1f642ff8601064e248c37d84bb098a1e2429f831f063a237c33c843f006902ae0e481050b4e00ec0a986e702721bc437780ab055a062400c81e5059a01b41988283065609e40df8115019607041b4828705da0afc2b0846503a50afe31d863921650a1e1b986ef0de206841438127057e03b41c481bd009612143a542bf956619ca0e9c64b059a1bbc37881d302090a1e294890d0fe217fc92941d383421a2471687f08383192c1668105034208e40de81c10c761584232868919b217fc3f841c185c60bc4065877d024e142431c804b038215820dfc37105e20b8c2b1863b0c721df20c4c03b0dce072405582ad0272169c0a9809d023606fc0c484f509ae01b409c815306620a0c195827906e20dac11481d30ffa1ed20e9c3cb04da34cc1c4879d0d0106260cc81a1031106fe08d8199039200ec373813902a60684143818982d6074c0c487f7037e101c2b842878d52195c05582ad0e9213d2055c5a70c2a01ec03b84f5050e046c4d285690c7618e405586a908e21e0460782bf0d0502ae44e833121661df414182c1065602aa143c13902a6006416681e500da0cc43258283065609e414383c107961f3c3e887b50822256c2ae8ca31f31072601d86e70bc23d344c6856b0ac6453c4d28355039201545cc82850aa6089481f42ad8912126403e42ab82c6128c27042a9891a412205dc0bb0a890a3624687c284cf113466f421d81ee0b7488d40a7814e15a2054cfa108be0ca42b78fa11fda135c27b8e6903120874054425f900a2ecc4c64057921e1dec12f84ee807700ec02b832301d900ee676803a84af0c941f990490afe1d240c484ea80af00ec02b825199de0c22108c39d09c21334748416d8666006460991b702d9071e49f84a91079015e02b8004825b31b418440578076015c0a381530a4a35b2041c23d1f85015e373808300760f6c07686ad0cae04140db80570e8e05cc33d823d156a110407b8d9b08760dc406584071a26205418440578cae392201dc083020a00ec0db815303421b9c0368331042204b429c82470272050c28b86f10dde16f435b8057059a0c343c082510a120f2c3e787b50bf6257c0e38cd480af06dc082833102a601b409682470272095c2de87d1080e0cac7f791430196040c252805684af1adc0b942518d6e1e0427c877905e60bb41e283c102ba1e2c60a8446848f06940c683b30d6e05cc10b815d02ca196c221867b088e135c27342178d6e13841ce84d50956110c25790e700fa13cc1879214825b04b40a9421180da020c0a981b70a6e0c24697832b19ea435c32d8355125205940bf84e1054a159413c909a82ff435c67a865b02ca0cac1aa80d503be0d340bf8d7083bf0cac67a90d702a21d542b29195038711d41ce41a5a0221f140bfc4ab202505f61148c8d06e105ce32e8ce082bf0b5c0e1412d8af601b208bc65b08be19ea07dcca5024d03261aa83708173195c35689188107054c05c81170172032c041813919de06dc18480c918da130a064c2570dce1f0c3e4818d1a163b944348b3e8173020c09c81530dce02e4076828d0a9a4154184818d165201b44ed8cfc817306dc08e808302721b9c19a80c9061203ec05c812d1ae5031e25983f51c6102e6041813901920c2405c80c7028e06dc37383ab1a06130c2fc87cf0662195c35491ed127903ee064830902a6020c09c80b9018e0cd40db81cf023a068437388a3114e2224481812d01f640e4156412d836e054c2038cef00da34bc2618527202903ee1bb8f2b00da0e4c67640c982a6020c09c80b9018e051c0db803b0dce0e8c20683cd11423cac440806d074a195c4ed86a90d8619ec5f487d708be12bc15540c7836e1d640c68ae106120e8c45389031fa6049a05cc08302721b9c2d382110076) (ReplayFast.packedGroup 6 0x252c57591a315262a5466c81c116a1081e0d982530e1e015c03f80f104aa130c3e483cb202611842aa80d718d20b44104865b0cba206c35b821c836701fc0788a4b040e290c636820701e2094c03f870f00ae130c3e483cb148610345258fbd142e40042fb84e109ce15bc59f90e9036611d42b3420781e201fc5258057040e17e42ba420781e201fc02b8a4d04aa081c64f8a4f0c961e644a58aeb04fb1a243e781c188ca070202bc07f01e20954129870f13b63b94104827d19de09ec58e86a90cae29742fc87cf0e3e1a8434f8d9700ad09f6129807f01e2292c6778a43081a2dcc13dc6a90e1e3b944ed865709861f248fb82c505da061c14f8a030e7e13842ac87690d49094e078818d18222b84129840d04f63d92129ca5d14c2298c3918c1b0f9e130c2fb81ae8293052420542458fa61f3c203871f04a508fe08e81f2840f130c56d818d0dfe1f2400f9012836332cc065404199ea198c67a80410cc2105c20c811920fa15a200fc1b1003e04c614e81631ee904a63878fb681e315ac22785df1e2e15ac4d2854f02522adc1ab81150882006407b80f1047e04c41758197217a086c10341299e2e177c2b5854f134a01fc7258e9305aa03dc31f811f0bee2b2430586310cae091409481f306da0da42af827c85eb0e1487d42f182ba2e22176c191030e0b8c2aa42e5881a2972040c40d14c501fe03f8ecb0bce0202171c01f1b26138216ec2dd18dd01fe2a6807e85bb17e470e42d589a2116203fc3230f8e1f2403f85550a9e03fc2b582d481033b2c1f9871908c20204051c0a30aa90b6616c807c85930c2404c88cb0bf20b220dcc323042a06e216acb09031906e611a901d06da09bc0dc82e508350b46340820918d10a7e03e8d030aa206443e4427da30a44b201ac03500da306438b85e30fbe195c3548b74806b1cbc325848d0bbe04142948c19053e1afc01d82d1109e225448d86cb1c76124c7e48309081a232c13e860100690b4660c87170fbe48a460c8309062e23ac07642c9898618542fb818d035d09ee5b984c3031a2d940d7c7c30f8e0b2427384e115ee466a01cc41d09cd00d6184815300761b3413d86cb034206bc248803907a23acc01a42bf8d6e483215bc78b0cce19941ae42a38b66324a14ec15d050e2bec0b242878376199436e42378cc608da0b8c65719c502862b98ac9014205c20cdc72d033509ae36e8703036201f2134c11702e6075a131c65717d1096e03e81e382ba13820e4c41d0942139a0cbc19720dd02862b9923a812706c4273408d82ba007a01dc6e70076023428b8139012604142ef81c90ad63c5c4d28cf71d26109c8ae80a100a907262ef87c909fa04a432b859d19ae33dc6058284825342948c280468193404c1e140ab891a139a049c08d028e00ec0a980ab0c1603248ca8093156a01b439081c8812706f40a9803b011a145c09c80ab0192182c29a81470dd61b9c093809903c604a4226911304c6096c076826902120454065804b0702038c04942698c1615a2131c52909cd096e04c825a8253049c0de86e7054608242b48109022a032c025812901da096e824828282530dec0718129105e2ed463f834483c7049c0de860b232a30640f182a30412089407687a719ea15a406583090212012c1bd80e3062e3a6a0f1c48d0a52178c60c85a7024e182c8ca84df0a6a0684226911308c610cc3d38cf50ac2032c63c83090c7214fc28388df11c617bc462888f0d0a3b8c23688b907ae03b419182252061063e2d38f6309190326232847308de01b44cc812700da2d4448988c701ee137c05086e7031e06f4039835701963b8c22682a30cf61e74064418f828e2d444898bab121a2ed40d0850301961d341c480ed1c6e3cac208832d06ce166c41580648157054c04681470dd61bb401d86e7031e078c12d8693015617bc02a8b9900e6008c340826b04d2098c1108cf506de0a7408d82f5003102ae2328147008e11c434b81bd01ee0dc41b489af023207cc1828fd1089a02aa12dc12708ca096c32b804708e219f433d81bd01ee082422689af01963b8c464886d1001096e804884283c7023404c8c750f9e0c240e0c5f72311063e046809903810626111838912e502ae1b981bd024e068406581f300963b8c19a88c9106e21b473f8b6704b607f40f18db4811b00ec05581890ab605f4046810482fb363c2b58f1f134a3a4c2b08e4b00aa147c31f408d83120cc4373803b01563edc0a981390de2156c6c780cb0dde01b40c7808d194605f41438ba908ca46540e4428783420adc48e8c75050d0ade4ae80370fa10a1e273848b0c960a1c369887705aa1a44047417d82a602ac0c4806d0dce00ec7db81390ab6363c0658331031e0234651817c850f3cbc2bc41e189da2d420bec15318ea1f443e78309080e13b4195817d1751023637786f10c96068448d895b037e33a463a87d10f9e137c04684e90fee0c2421686d310de09dc797827f09c210045d481e103e20f2c4868165176a196c60f875101d9063e09c86ef0de206840c78e2d037d063e6c780cb0342063c09342798c1615ac78f854f1d262e6467b915c83af059427041c184f20a0a0c4d1d50cae1aa4373803b050e027456486e7007602ac0c486a923aa195c14382b7231a088409c81c1013a075c04f8cdf186e0afc08281bd01da0dd4104840109ce))) (q (ReplayFast.packedGroup 6 0x8ba00bc02d028e005c036872500ae0a0a00bc017002a00b467782190d5a090432c87050066444c36e871f050500ce38289791fa238ac019409582e2025203fc1bd0736032a019cc1901563522016c017002a01fc078840708221034207805714b208644bf8a570f2225144a58bb5125e2bac08587cf01a61a14039839b14320e1405185b10bfe0df408186350066092c07182fd005a0d02081c3230712088c0ec40a3814606ec73c40d38f221f3c4a7880312962e3449786bf0c2a1eb452f804701a628bc2d885ff190e0c4c1b3808f1096217c490810305661be2085c6590e0a1c7c39286dd0dbe297c889804712f20ae40fc8cd7044d040e52f86ad145e0e0c1828c870462142c21886f90096084a069c49b091a028c2708eeb15c606ec06940f180fe005c00a87d10cb21c1438f87250dba1b7c88989790cf6082415c81f91832352467a80ab14be01cc3c88223128a3a0c5da8c32815733b40b88349044d01fe00b801500ae298c38282190cb21e444a28bb518ea1c7c36f86dd222625e410482b9186630645288d4904460d24676807280af468c00bc615002a01fc02b815314e22a945308a7f228a1e443e9894f10061f4471b8ba1105228ec1c183051b9610bc7b083cf002e23dc189845509c6212c5a181d080af01fc055872300ae0a0a041c6570d5a429402382f30105015e7a3801500ad03862da8e5680af1c8c30a87ef0f22252c497920b1bba35b43e78c751c6e101c0d4897f01e231dc1c18f0f0a1a11f42ae805703b614a452185b502d230940708a1881e317dc3c88d6d0352101c4a58aeb0e4618546c780470356192c3b290e10aba08a40c4818e815702043e8913f0e3e429466b829880ff005403f803b028e026407880ab01da054c0a3812703420cac081892d1256328c2d58ced00da092c11d41038132051c0938153007637743b08763190e06f4081837306ee08ac0e94103824e051c2868099020a14a409381a10fa216ac203841f05fa011c2da80e500da2d5c2a08cad049502ae1f98127002a474c0de8c87125a219c3e88407192a05a408180cb08423ec2051c49b015501fe30a80150216028c4cb8a7114fe1e444a2894b129e2d54497880301e214a42d885ab1c6e01fc5278379006640f4189836705fa23dc42583df086207448b78f67021b1144126407f802a03c42d5807f209204343738b89227e3b240b587630bfe0bf2078c49b01e1028e08587230146185400a812b036629141bc87930f9e25144a585f7065620644978aeb1ada38dc6778407035229bc078864b1216438413885291126031c0f689b111a2146478741b3802a31c42fb80f119de063e3c8894516aa2c8c63885ff0a5235b40d48723129624bc6ee8aeb241638dc02b8629149a05048708cc5127216d40f689b11a8e3c3a078c48d01e21f2427384e120260fdc1db83b92226058c0f4849f19da00640eb865d046601cc505412b8e46291c1bc87930f9e252c2fb8aeb19de29f466284652311028e08580a307e61854391812b23a628c41c18793060a40f43e7894b0c0224bc2858f0f1c6e2142095c12b0e461e442d8894512962d544978b2300fe31c482486010bfe1b9c5c4876302d60bf2095c72307e600548e98a3307061e4c182894b125e1d8c6b686e7080e41240b48c951832040c22240a38936123405184e082170054085812b150214a45288a7306f21e542d5894b15d62514552899b19de2a7c484893916a22f440f6831b0cf104ae00a8a81154a1e444a28b55103201fc82486e7021a44fc54f91411fea38ea086c32519d9042e5398aa50c2a126c24684e709c205740b180a314a20de43ca894b15d62e243e49013076e07a46768019153e450431882cd0c961d940ce405798e235b40d4872300ad03c60f18b8881470bc4154407f9832063c112920880af38dc019920b0fd5005600a80f1036e01fc1848c6d00fe015c32c8705098635243ba80a280ff468c02bc01500ae0c2429b801500ae0c2403f80ed01e2042c086837306ea3fdc0de410d836e17e432b840d01da04ac08689db1dca1aa41048be90a46060e20683cd062e417c17b8b2d0ef504ae0db85f9081a1c3c086c0990fad042e00a80f1036e09ec1644057802a054c07881b715c206343878cef00da34bc078801500da054c03f84c3048e1f2480983f708c215546ef8f2303e6080467a4015802a06cc1298057021601fc078810d0bf21c3c12a8c6d05ba19641b08475100a047c50c831501ee323c22f85a70569043612a902914ba0f3400287930d6e25145da833d05ba08243f6410b80fe03c402b80150986094c38787c91a161f0c08585f7095215941528e1d1eea4184291915b0cb21b7c14382e105d21dec35b8258821713843d084e6802b01fc129820703821c3c2fc87d30f9e0054203871f0cb2091487686df0e06404c1fb83b504e9005608681c1040e17e403f80f104aa015c3e990370f9e3d2c5c28d2f080e3cf41b3832b19ea1e444158cf70c92196c1aa894d016e097c5d5890302164454512812b0c4a11ec00a410d8382081c2fc807f01e2095402b825303661c3c5378795129a253c48188030fa640dc3e78f4b1bb2101c38f832b19ea047c32d83551b22060c12f837103e6288c13281cb021a0f7c17d4275986a347435b8274849b0c6412641c180ae01fc07882550f26) (q (ReplayFast.packedGroup 6 0x16347a58e2d086e125a046c62f0069007e0028035023e007c32c86ff01ee0a1c0dd87430dc60e841de87ed0eda2cba00fc6ff02620234255801e811b0cbc195901307860f1c20c828f003201f420e84d5011901fe1e58754806b01fc0a98017036e00d40c0807f002e06dc00a8105006a16a429485f9000a1c3c06280ed15e6032c77286a919be0824226853f16aa23f430f8509196606f41ba818304a103160db8153030206dc3878ee50d52195c12b812c806b01fc0a98005006a0c2420681670a6502de2dd83dc80ff01fc09480050e1e005c00a925f016e16a43c88529128a2d5429f826705b902de3c8801700fe297454a8129002a497c29480050e1e25145aa8bb505ba31d42d58ee50d52195c66f871f0a1e08242268bd30d421d4c4118c330a7e150c51b8229048629b405b85b520ce039a03fc39f025204ac677807f018a2a74035c5a90bf22dcc09985ab107601ac47e89450c42108c3ca406b8a522d5403540c58b5217e43e78f4b0e6a16ac069837d0f2a00f441d894504e6031203fccef025604a400b8a951ce22a4c3258017131e14a41958f2b0b5638b45e8840706ce0df403f825514961e544a28b55103224e40c780c7049a076c24986cb054e1b4a03fc0170a520e7c002870f066a01fc8248169146e169c51084dd205e40b461280db129621045758e98825704a400b801514f604ac4828c1a825704a42fc832b000a1c3c00a86a90cae337c5b987cf080e1c7c65e81cc8253005c094803514c245143e9812b0bee056c0044035800a059c01a4129800a005c09486490c9605840b38c9d14be00240d58b6502b505866d581298252001400b8167025609543ca894512962bac01a8e1d0bee056c0048a2f14ba077452f85fb12fe17f43e884071d322f44007c81906fa0d9c44b885f082646ac007415b800a1c3c35b815b0f1603dc33d845d0886111c26a84e682b7001438782170d6e059c01a8cf70f1a196c1aa9195070e056c0b0838d0ef60c3c64b807d09561f2201accf7065633d432d835502ca00d40eb8565082e426a01ac0350f7e077a095c00502ce005c00a817f1c8a04aa0bfc3f303bd059e67681e501ee12a408d8b7e8253005400b812914fa455486a8cd9080e17dc67a8cf70cb60d546c8817f03ad04ae64e82f906aa0a5a094c015002e001477286570412327412a8a470f2a25145da8c3319de296207dc0ed036e103400488150361034e2d485290f9e1f4c2d58c990e6a108c0fd8621107623fc47e88dd00d7220c2a0827312d5004e6ed8a94801f2d2c8708465001e072c2b4400580261f3c0028013002e06dc03585f70bf231d418480d301f613540f140fba02601ac00b818d1ab1034e2558092802701ac00b818d0e3e03ea002c017031a01ac07d871f002a004c38287c3165e065432c800501a6306c01a83fd058a2b4207dc7050f862cbc0ca86590dbe1b7415d8af700f9034e6ff8c7519ea297205cd1811ff902662dd85151ebd00160358017031a005432f800500263a3412a86ad0f2600244a5892f012a1c7c60d80351b42298a04ac7050dbe1b744a0911312f100160358017031a1c140098b2f1d1a1f0c52586ad000a29747ce901280d7005c0c6806b02a6026404a806d0af631d401a8308812b005c0358099028e06dc0c68083037a02547d58126812b06dc49989351206200c04a8309202200d42d385f901f5025670a8cd701d901ae3c8894d1756252c575801700d644fc0c6801518ea025405c922f006a22c45308a5f0bee331423291950ad232740848115233d02e65528a9f14c634bc01a4095802e01ac89f8c7512962bac497894510322ed40c68015131e2a5453d8a97152645c47b2920b0fa231c471b8cc50c96301c203841109da112c12a8a4b06560d9c43880c71e5e10b43698d2b087a0932035c791017201ac00b8015128a252c5da892f1eca40dc71b8b83065a059c04a872318ea25fc0418ced18ee335c18a8383190e18d4695859a812b01ac00b818d228a025453040b980d6005c0c68a970102298c04acb730fa617dc0d784ab09aa01f45c480b911d60022035c017031a404432b8c0700d61f1480984d721ae0252035c017031a301c80885a7002a1b9c5c4806b09aa034c29482550f2a25145aa853f129a240c44181291c6e04ac2fc845318e2188425e861e8257252c4978d1b190e020c51b41298a523ddc54b40d394f62a048538c0514d100d680881a509aa2e2200bc0170256034c0a98017006a04a2069c0170256034a0b8c317079a2fd4619412b8dfe1f7c095828c81a7005c3ef870f051a06cc7e48015038205c42948791128a252c4a78b55176a2204575880316463874069840d18ea327c79e8379062e35fc29d8fa70b0a0d3a069ca6114be290c0ee8f2b1272273c1bc8407062a08a406983710397045400841c1802e06cc7e4801522a906ce35487df0e1e195c6f78cde831f14a42da8fe082e31c5400b416b86ae26ba088c37305ea35e4831811106c904ae38a86ff0fbe3f2432c8b2f0f8605ac685812b183105ae3ef83bf045a0af2095c2c5188a1b8c22b84ac8217126c6c7410394fa29347b38a2281e30cac7f784170a05034e3c987cf128a252c2ff860112722bac18c89cf17a226c2055c49b014733d41aa856280ff0fcc8e9405786ee0dd403f403385ea0e6c6bc402d83da) (ReplayFast.packedGroup 6 0x34c612401f82c62044011821080270e9c4a08e24801f007c0098009001e04e407681b700da041418485bd009230840a9803b06622574195864b0fa2306c3e7891d080e17dc71d86cb04ee122c1e081d309cd003e0098009003e1d6403f800f1526292c0ca898f14ba28dc1f1902f185625144a585c70b662de45758ac517a21d2c0548a94801f1d6400f801300fe00243ca894512962bac05881cd042606940c08b8500d62f4481b80a90396081c3258f2b19b23a6420385f7001d02a602d832f02e2045a03fc0b714f501f62d98529194202f2009c01f002604e407681b7020a01245eb833101961f4414184070151004e124801f0eb2050c03e807f1526292c53d8195131e0f8c3ca8c2d1abe25144a5894f174a17142e38b7910322bac401801b17a2279c0a88e71152a004c3258c490fee1b04216885b09d22ea47c486d282a3065453d8a4b185a16cc02d8479022d01fe3ac801f00fa09243ca89451296206457580b7016206945e8903700fe0e7c035814300b611e41cf806b022f0cac19780170032074c20c83c281631e544a68903128a2de45aa87590b7a02c441084390f6a114c1598117149a33a45e886c1065a1ea441184c5207214fc2a381cf1221045e4a28b791f3d02de3ca894f100625145da8b79148e06c44c38a7d04ae2b146a88b8507c604f45e890370b820cb43d4882306b60ac40e78b1280fb01f412480b70f2a25145bc813305ba045c04340b784921afc3ca894516f204cc04380b7022f1ef403140878362001c52c407d9496065422d8a5c803f007c07681b700fa0024184832b0182047c2c7407d836e07d4184814300da06dc09c806702a600ec198864b158a306c4ae891d0d96336424585f706560e7486b815080cf1adc37e8ef7022e1184033401f80fa00240ac801f1526292c0ca898f146e40bc5d28bd106560304339811f1529007e03e800902b21e540a1801f010e06940e58d2f0181021e060894516f217e42d687cf0b2e327c40b8439010d03061958cf521ae196c1aa821d0995007e060871f0f9e1f442fb85f9080e016c00f81a282b31d64521817f025e25fc52f8a5d145e40bc61589451296170c2e08bb512ae2bac5e8874b14c21ea432c8c5913c501f603e8a4b149a1e444a2894b16f220645758b8517a240dc047832710c2233c0998a4d170a0924195811f149e327c32581608267292c0e08a43025e0e5c09a407d80fa06540d28791128a252c5da888110322bac5c28bd1206e023c43b812d01130694124832b023e01fe0e5864b02cd019e19986b70cb21bf4033844702e63dd40ac80f50ff101f635b81430f2a253c401894b15d625145da8b7908b6092411b832b023e049403f846108be01f43738be11a62057203ec32b0d6e05cc6f98119061e01f407a8088824b2a4c7388013152a29b43e890e103521b3c1f182cf052901fe35b812506561e544a28b7902661e544a68bab000225144418173022e1a0c104822100fe17e42d68176846f04bc4bf8a5d1abe04f43738a61022e39e20aec15d09b20b8a03fc16500fe136426d807c80ff155413480d70aca01fc63441258ade04944d58e1882f31dbc31f41298d621f4c3e784070e3e39241a882370ea605e409441f58272001c2068c99114207d410540a986563fba002c00501510996002838e84b300146d24049800a0122012c0050049095e00282c684a7001414d424b800a2e4a123c0051c11091600290d8847700146ae4233800a4342118c005242108be00291f0845b00148694219800a165210bc00522d5084e00290e2840f001487c41ad800a06b2100c0051e1107e60028e1a83df001487e41e9800a45220f1c00521e10766002910a83a700146b841cd800a268a0e2c0050389072e0028aa8828700140a14139800a04e20e0c00514a906ce0028a2a8363001454241af800a2ab20d2c005154506560028a9a831b00141ff4183800a100a0c0c005148105fe0028a66825b00148a48f2b025905c62b2841d0739059e0028aa312160d9c42f8327119e2aa487c81619a5e0ea20adc2710282053e1f38c5a82671b9c5624131800a29da096c00514ce45240b8412b8de616dc55f40678eee132436e4063800a268c5339149062e0f3463a8c991742053c82189e708560b4c278887b060e018c0338fa71d8e0a82094cc6320f903a6031820d05fe278c1a284310636074441280e881cf16ac2878e210c51034e05f8944819300dc0ed890b16de07bc42e864f1e1e08ba063c2f5196635e2062c377019502561f585c701ca3e2a046c3eb1d7230aa02dc15d17fe04c201cc2090ca100d624d8562802f159400b401f83760e7200bc03909c2058c00c401591ca13944494005802a005c0028035003e023406281b70bf231b418486590dfe1f3c3e9871f080e025402d40c5802a023400b82550f2a007c00280350dfe1afc3ac8659018a17e45b987cf080e1c7c04a805b24be02de2d480b680b70cac02d80c8812b196468e86b70129031601a8015002e001437f801f011a196412a8795128a2ed45aa898f14f6292c2d58529031e031471f853f089a19ec66f86b7152629b451b8e2d17a216c422889b8818b00d44a28881002e03143e991a305c9031600b808d1496007c01a858523462974172853a816f17e429489451286253421c8b551106133c48180b70a7e)))) (q (q (ReplayFast.packedGroup 6 0x863c9894b15d629340078021193e293c3e78b51002317dc232914e8017004c007800b034a0f8c61585a70b66009453e400b808a0054009800f0c2a01f476981cd026206044a2894b129e2d545c68aeb10062f442d58271108e002c0d885b1031e05041ef82ff041a10c467981d080170cac0058021040e072c3e88407002101f630a8759012a1e4c4a2894b129a2de45da88c517562f7471680b1000201f4519806314d2095c1f18bd10b5608142db8feb06fa119c25340b18f2625145bc8c2100ff169c01240218ad61bf47ba807f00420164837810101e9025630a811d00160174031408797a2056a03fc6591eea1c0a005c573032e002c1958805131a0454012811f071a2b24032c62b0c5a0c2a022c013001e011403f806a808b0054009800f008a07340988793128a25345da8bab1c5a2f442d5827106ce20ac07881b300fe01940d885290b6245bc0a0845107be09347b340458c2a1d64078807f0f2a25144a5894d129e2de45da88c51756200c7168001008a2874534825708ee0f8c5628bd10b6e0cb40ad88af11a20d6c158851d02420d1203fc56b004a17742f0844706aa04fa035c1a500ba29f2031c98714660f8c8178c2b128a253c2db8bb510062f442d580e902b501165aa80bf1f5900e62b589a4806b2f8435b84470cb213e200ac013001e185400a8139034203b40368309062e001c1ec88a1031a01042068c990b5631d4082866d0d8e422c2148fa50662035c104817505ee13c40a086fd00b20b2c2db82770d91007e082813913de032a00ac013002a07040d2817f0f2625145da88811bca38b409685ab0e39005600a85a7184604d200ac0130eb200544bd81c1149a290c20687931d1225144a78b470b6e2de4401807f1a010056009801f039a06940bf81e9062e1e4c4a28881045e05247168de51932162c0a5801506cd007e0098759003e003c012c27902f9007e22d897f00d6296200dc17f14b216cc0124013801e004c01a800f0072006c00f80cb027203b418481a1134a15ac2c38104803f003c00986a90cae007a01cc1e50025006e009800f003600d6354865709362fa40e3803502c60aac10884990e7e1bf413540358d52195c1f4816c8037004c007801b0382290c30a8795129e200c0f28199025e18d4206852b0851006e00780130d52195c3ac801f003606cc0bf8063079a0c5c1248f6719ba06c406b84871e3d006e00780130cae1aa400f849b03ca269408d856b0ad21e5400d8471128a2ed40038a1900722c1a00fc5732472011401a401b810e2d6a009c013027209b403680ed003e003c30a849b0152054c01d83310c962b1400d895d114224744f387d10f9e1b2c207809480372de440c87b10d96169c1f84013803629340098a47003e003c0548c9f149e1e5c325849b038225ec30a894512962de440c8aeb19d22f443e887cf080e10441958d8f0aba004427484ed0d961b4c5d4865503d626b200dc0b10026003c24d801b1326069454e8a7d07c629bc3ca8945185a357c5aa85c70caa363c5118103021a2bba00dc0b1001e185400d82070396192c09887cf169611a45e8819d1e55006e00780b1003e0e7c0098759017a1e5424d8945129625345d28b79176a20645758bab1b1e259c0008c2d158a2f4400d85a70b8a139c24580d30c961cbc6248cd90fee1b4c21681a681a728943d482b10ca102f630a890521b60f8c53487930f9e252c4a78aeb10061d945e889e70ab902c6007801f01531bf402d8659093613841ce8499055a06ec135828f06661c7c6f5401f8026003c30a801f01da01b4082804106110256274855c808304e400388a107b20c5c0d080950b0e103463a89e708562e8439d8154803f004c0078759008204bc00f897b148e2934521840d0f2a2d1c744894f1abe1714401807f9f9a061200fc00f0026010400f845b025e297c4bf8a5714b2077453080250f2a357c32585c5174a1bc45a584690af9007e007801300821bf422d80250b4e007a020c49b038206c40bf8317079a3d9c6c781b2807b40bc517401f893607242738475037615a408d8e430231004e0078487093605f2007c00f0cae1aa400981b7003e17e401e8143009232643e7830917d21c7c094810e803f004c007803d020a03ec00f8308807b004c0db80ed001e07d41284013807a292c0ca8041002629ec02ec5b31859004e020803d032a292c1f1898f001e01740098797152a30ac4a2866b0b722de431487f7007d017600780410286017435489db0cae2fa403384b111560ccc676405d808200f40ca8a4b14ba0b947664041807a0654525800f00821e544a28007003e2972020c03d0286003c020800919de2972020c9db0cae111c26c86a90cae2fa402e807e807b1d6402080a90bf202c40e081b10f2a00f42d48945129a10e407280dd1106240c4b58c6d08a6053441d81fa816317e42d68795185a2514647897b017a291a054c00f13b601040a186a90cae17e43e7871f214a32f41619212803f1aa432b80a903ca12a400f40418082003c05880090cae33d40bf40b1801e0104009865719ea0024675897f027a2982020c00f0162034c0e087590492018c32b804081a71e544a28657016e01064c88565008102de5bc8135026616f404340b1801e276c32b844709b21aa45f4899100ff159400c815709c101ae2d985290f2a) (q (ReplayFast.packedGroup 6 0x2c1f180291502266c54f80090c2a25144a5894f174a2de45da800715d6200c2988ce9011630845628a6317a2279c203810b0b8a0cac51380150ca200743e782b1065a07843d440298012002c0148265034a06bc1238793169a1f3c4a581e90bee2bac2b591a30ac211941194029801600a45288a4d0006293c5a6840d2346290a01fc3e313ce38dc392815b007e0ec418282de807f056c1d8808d0f0a0c64345890b136100a61bc8009001607142b5803f0092062c3c9906f128a01ec5bc8459005100fe004856b06f2002c0e2818b0f2641bc4a2807b16f21164031802999a63b52004c00b0012051c0368725036e04e40768029020a2f5c2de8283019630843e8832b12ba101c4978fef06be0c140de4029836e01b4076800b03ea0c240218146801300a412a800b00121e544a2894b129a253c5aa8bb5125e2eac4018001007e01440e08195047606bc12381b1206e38dc7878c87017240ec1d74051849209540058795128a01ac195894d175600044818b7916aa2f240288a4b14a2291c73b80f9170a048c01b8b4c80a307cc12a8795129a2eac000894b15d625145bc807d158a3dfc3928b4d179a1bcc203836904521a2c3478785011a38dc216403f84aa002c3ca894d175600044a5892f128a2ed45aa803f038206540d2823b035e091c0d881b3206e38dc5c282451ca602e41968099100e1664028403f84aa002c3ca8945129a2eac0008903129624bc5bc8b55179200fc5258a511d06291c50b8cb1015a38dc0f3403f84aa1e544a68bab0002252c575894516f22e9403e8ac51efe1bcc01f8a7b144227ac2be8785121500fe5a68bcd03521e544a28b7900f10026014800b001206540d281af048e06cc6338b4d128a252c60d81e90822103c40c8aeb01120302004c2550052002c03b80090f2a253401f8a45149629445168483142d00fe00582550f2a25145bc807300ce08dc3e780c1234617e401f8a950dd22a5a03bc25500161e544a28b7900ee29145258a4d14a204cc02791a3149d01de12a80290f2a253c401894b15d625145da824908b6019c3e887cf00ee0b948d1812480ef06a412a8795129a2eac000894516f201dc03cce37003d01de12a800b0f2a25345d58001129e200c481894516f22a7c28d8bd106b605ea033c94f100625145bc8255001644fc8d183e3158a298c3ae8c3e805301e408e82550016012403381cd038206540d281af048e06c40c08795169a1f3c4a2894b0132103c20885fb16aa2ed44978b8d06fa0cb405c8fab0051019e08a825500161e4c4a5892f00ce292c5288e8324ad019e12a800b0f262514033832b129624bc5bc8ba5010e2b1403e86f30dea01dc4c78dff14da29ec787850d0af901de3c9894b15d624bc4a28b7900ee452c3e887cf080e17dc1b887ff0ad101de0058076810f28dc51983e3055d01264c688050a0215bc08a825f217a2e64011804880fb002c54b8f9f150101e612a800b0f2625145bc806300d60cac7f784070fa2091c6ff8e8300ef3e7c761406b8016019c11681a480cf09545bc8133000e02dc52e40638016263440285f70a0222c419580ea8093002c0398dd2808b126c156809304b5010e09c8127009e468c0a9402980520c040ed4033882a2d3a00fcf7f1aa22e0c1be8f0503b5006e81e812b0fd5005638f913f0522196456b8015051e0ab200ccf7f1ee2259c0ed40158556072400c400f8ad602aa005c00b001e1a1400a80ed0a420dd41bb871f0e8e06f405980cb1f2a106414140158016003c1b98379022235e419583470721003e005800f002a04e4076826d00ae0ddc01c810b01950056007800b002700cc1bc8394801f002c00780ed018a003c0db80ed0272002c009837504da050c0de8c6d00720c24033804880270dcc009804906621f4414184072445004e4c6811d04160dcc2b28375037a08ac297400f84aa002e00586a9001e0054022860d0086004c00d893f03e60ccc20c8f188037004c007800b002a011420c80468027003c0058013002a011402186a90c1a007c00d879500c6251449f81f3176a01dc03586e7195607040d881b3062e0d8a03bc11b097101ae03181f30236090c07b836b2242041c03c807708c6089c341401f81da007c18440638cae2f4c02cc71f0a4a1f42021c60d013a1aa432b857303aa044c05085671cf6026c02181f7027638d4820819302f21902022c6a904c6195c3a380192106304c3a98991238e1aa432b80450e22118c6e940458d520a4c3bd40158ad6269467686a904c6304c3a3856b2476195c06680d100b23c7c2b1862b121d002e0098015001604e4076826d234600e603681a10272054c01d83310c962b144ae891d1c760b9c36585ab19b23cac16b84930b060d9c12687b68043192c4a28b7910321ec4365858319b1002e0098039001625ec0e08a4d148a291c2d985b118560f94043400b8072004c03580390016066400a8013001e00840e68131036214a42d88795128a2d545da818f1c5a2f44138836702820f7c0228907036501168b7810d183d008630a80450f2625145bc808b00c608fc0104045813a027c35b8795128a2de4195811b08322b141b583710dce08d4130919117321a0a01cc00b0072003a010c09d023610646bd400b802a004c005897b038229345228793128a2de45e88021148e3ebc2d883e502b5) (ReplayFast.packedGroup 6 0x17ac6848b5e8017001c0058013070a06cc191837305de05a414085eb1a12106c01f8c4f0892006a005c00702860c8c00983730016006c8e984a505f206240f181910472060c18780348017001c0058323002600c41c28a1918da2882005c00b002601041c28a19144228741e982ae8083001c1778169022a159420d8569036a070a005c0070646004c005803107aa0e145118b29143100c60188006807f0154067403d800e0e2411e907b1966109402981b9023100ce66b80068027001c66b8012803f16b4686401d800e05a462a8243015e03bc890401ba162001a009c01303d20694795802b0395004e00d8013003e264c52f801d153d007e00d801e803b134c3c9401b8026006c52f803f07a6007453e85b31855007603f8e888037004c00e801b000e004c0198a59008616cc60191d28067001c00e801311de00f400dc793081a25144a7801b16f2200c6808b8f1c5a3cac0198de51f9a131c47b403d802625fc0ee8a61007a28bc4a5802115d61bc43778e6d02b50076003875900261afc240804100861e5420683d3128a253c00d8b7910063ebc6808b8f130e0072021c01312fe296401e85b30a5225145d28c2b157e2d541f283e71c5a16ac5e8815b06260294262883f01760532020c6bf0eb2004c3c98945129625345bc88c5175638b42d58bd1064e248c02180411a02017c03086f68087001c189882d0dfa12043ac8a2f14ae0ce450c804b0e1a0eec52e84650ad626942b09205004a3dd4564806520dd004e009804314be00ac36c40438026007e0158043169a298c4cd801e80874514001808080733b0c3f74013802600e452f81ab07a6264c085802b14462a746338d5f129e006c40187f70fa2279c287403980261854015879312962bac70e80390c96273c795890b093900e68a28a61132e007a009c007005600fc0098793128a2de40428e1d0dce17dc01c82f902d2315408a87f50bd6029c03a40398f2625145bc8085129a2eac4a58aeb000201045308a5917a233a43a54013802600e2020c40d003d00e601c803f94be06ac1a58a928073001c4778007067200ac3c98945129625344a78b7910322bac5d588031c3a00040f7872f0c962d444e78f2b12160b9487a81a905b601342338327011e0cb44678877187a12540f586cb0de21fdc781827e80571964014cc9d000d007e5a687931d1225144a7801b16f2200c6808f2b003b3f3426387a8803710345a34019800e087c10a8f4d05b1004e2b584870aa2126c4d290e909c1002e0038389064626dc3c68eeb06760adc08c84ff01aa061c0c14009866a001e00580070026090467780088027007400440078012031c3c9894f1006001c0098a2d003600244a5892f22fa006200dc007001629440e090010c6a04bc3e68dca8033002c0038a51038207fc7408c868027001c00490a500260d1a003c007001233bc004800b02fe04dc0ec4007800e006c00c4013a14a2ad46898046800f001c00c800b0025001e00c801b000d007602c90a480370f8c1bc8793185625144a785b916f22ed44018f7f0056279c71b801a800f002c4cd81c506f2002400c83e30f2630ac4a28ba50b4e16b40038531152e298c203856b1e3e0cac0b583fb0a9d006600e800907c60de432b8793185625145bc80070032459467a8009035a29840858ae3062a097200cc37907c6002c3c98945176a00ac0038ba5185600745408a63042e14c419580190216101c51e8a7303e6289c1b580e302122eb200ec00906f233bc29a83e300161e4c6158945129e2e945bc8bb5000e255c401802b14c61bcc37a86e90a6238dc4f39145003e2b8c1d8831501190066004800b22fa020a009c05d1501002600980ed00320ddc065813904da002402b803902150066009806d01da002430a801d020a0104184832b020a04e4136801912b6258446e88891946200c4f3800b028e1c943e78e37027209b407681a1024600a42d985291c5a0df41b3803f03b634ac0728785049a10d42a2403f86ce22ec379851313860a5406c40298c2a042c2ae80cb12161e1460f4019820a04e413680ed00161ecc610808b0a2e169c24d80190376139a00ec0130016051c0368725027209b4076800918ea0c248d18039001d006632c849b008a005c0eb8de304363032009c009001600a400981a5048e06c43e7800b035e2d340f4832b03822fe44a58aeb0bee101c30a8019036604542b983710ffe159a00cc1c1001606bc5fc894b15d624bc4a28bb516aa09945a6840f0352038c00c801d002a0c0c1ef814505620d1200ec1a909c6142c799841f098a2bba00ccd2b031e1e1425b40158352073403481db085a248c1be8cc50df2221a009c009002600a400a800b12f629345288e83148e1e4c0918b4d081e25144a58b79125e2bac7b88ce9019100560148009002a010c3c989451296253c5d28b79125e200c7bf801d132629f451c853107c6279c7b88019060a00dc0cd8288803b25145bc8f7f129e200c4a58aeb125e2ed430a8725169a0f8c6108ac50056131c01f803719d22dbc4858f0f0039010e3ca8249002a00a4004894516f22ed40038f7f0086264c53e8a5f07c63dc467480f1020607f4511831910ae083c3284043928a2de47bf894f1006252c5758bb5049218545a683e318422b1401584c7007e00dc674890b003b102475b40158f2a))) (q (ReplayFast.packedGroup 5 0x4e677800a80030074000802b0f264504318913f0026007c001899b0041007e2078793128a2de4674802b129624bc0058aa5132e3dc4658842d19ea19245a54001803a00ac00080711501000600e802b0c6217dc000802e8027252c497894516f22a7454f8d43083e191a000c01d00561e4c31885f7129a2eac00c800b0ad6000400f80c1008a169c009402f8146002a010c7930cd625145bc8ce912962bac3258f2b12161044017401d804200ac00e402f865a0df43fb8abf1abe1714288401d8a6a1d6400580230f2625145bc8b550b6614a47d78ffb005e0acc6748e51098a00743d44023807e33d486b865b06aa059406a805d17c2008c033804303bd008e0378c0f05c5005e37e8659138e016c0548023002e15941ce84cd0099011667a90d70969009e2b58057004d001e01a86b7000e206c5f0804500a10086015879312962bac005802114fa241486d827c80430064005806101820084012c56b0049008600c8793129a2eac000801f8f2600640a7806b003e2a547388a9312962bac5e8874b004101ae5118a251a5e2882012c057004a2f8401385dd0072014463c806a80eb14a4070401d81ce0502002c01d000901c653e800314fd001e06f800680df0afc003406b90e6001a034d1d3000d019e1458006800b001400340658902001a031c0b5000d0186477800680bf17a4003405d81e6001a02cc169000d015e902800680ab129400340539f02001a028cdf9000d01367d9800680972c9c00340499fb2001a004c0091081011e0048320808b03fc0034043869a001a020c359000d00fe1928006807b0fbc0034039844a001a01ac223000d00a61c480068047001c0a183250cb2016c4e3806f02de159436d839c803b001c2b980fd1f42065c23091968033001c17c80288027001c5be91d28017004c1b9800b09ba0064003832300390066011800b800e004c1b9800b0646006411184a523a6067c0f181910062060c7ef82c100a6118c137879111ae08a44a5881f07a90066003801300160dcc11184a523a6086414280ff00a6025c4568182801732cc00380190446129417c821901ae1a0422683ed00161e444a28b550072151c0d682011b7207e200cc203000d002e00383230016004c1b9801909ba00766e382ef0bd6342408a8b7f00390066003908120f600f42f58d6a8017004c005801909ba001c17781690ae6269420d4019800e0064005832300260dcc1f6801b0122062432d835504721d342a591908033004c0058373003100c61c28a228033001c19180710ad62694902801906a6060c1878ff1046a08e4213400b8016008e003801309ba0e2c17781690046) (q (ReplayFast.packedGroup 4 0x101c20788dd123a016418986cd019607c402380db1f590016000800300560cc460d81b7001a00140124003801a005c0118003001b0004184800b8056000429b400980020682003c1390003004c00081a5003206cc00381b100160e7c1c28c67128a252c40c892f15d62f4400481af048e0964122802b039608cc118864b241613b42258871112e3cbc71886d3002a10f403a8c3c801300040d28007036200640d98c6717a2252c575894500160e7c01581cb0c96273c5a88f2b12161044047832706ce218445e800f0a5224e40f68009005a003406d80c3175a11aa007c0070056008c00540078026001c0e28001034a002c01581cb001e006c0088019001600fc013856b00f600f401c804100be01cc1fd824a802300a40298026801f002c0078001034a00ac0e5864b000e06bc00c81b3070a002c0ca8799169a25144a58411081e2064575816704920302003c007003200040d98385034a00ac0e582070c96006c3cc894b15d61a2400887ce803700046978194800f002c001c0070181000600c800b007e00041b9801f003a000400c8031003600ac001401b86e6002c01f801909ba00d4025801b00ca36444cc83d480070f540018385144d007e03184dc803b00041b980190016137401a805500d2012402f83cb08c2351444240018002) (ReplayFast.packedGroup 3 0x33000a000c0008007001201b4392800b020a048c006839f0056145c0a9824f001e06f4014803500d201241e584b304a606fc65189cf0fa207ac208815e801f001c0018001000a00ac28b800b020a01b43928c8712562de4007400b8006001c002800100da1c94093800b0612468c28b8153009e06dc00881bd190e31c449685f7194615ac8954011800e0014000806d024e002c18491a302a6013c00881b6801f001c0048005000201b439287d11ee2048c01b824f0056054a002c0030002051a001c0330002001c0018005020a00341cf806d0056054c01d83310c961f3c7fd87d1054618042ff895b12ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472388 : (runProg 6 (evenMask 217) (s2472388,get4 s2472388 0) p2472388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h107 h114 h122 h125 h127 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472388 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z4003,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1530 u96 96),(R u63 Z2398 63)⟩,⟨⟨(R u7 Z286 7),Z3557,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z4119,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1821 u44 44),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z468,Z3761,Z468,Z468⟩,Z1176,(R u71 Z2002 71),Z2782⟩,⟨⟨Z656,Z3912,Z656,Z656⟩,(R u32 Z1392 32),Z2276,Z2911⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z884 114),Z4024,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u32 Z1590 32),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3615,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4155,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1884,(R Z2642 u123 123)⟩,⟨⟨Z538,Z3816,Z538,Z538⟩,(R Z1237 u27 27),Z2051,Z2807⟩,⟨⟨(R u7 Z700 7),Z3934,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R Z2326 u125 125),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3452,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4046,Z937,Z937⟩,(R u65 Z1670 65),Z2484⟩,⟨⟨(R u1 Z379 1),Z3653,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1097 70),(R u6 Z1921 6),Z2703⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,(R Z1293 u58 58),(R (R Z2140 u44 44) u58 58),Z2835⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R Z1476 u125 125),Z2343,Z3204⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3505,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z4085,Z979,Z979⟩,(R u114 Z1736 114),(R u121 Z2528 121)⟩,⟨⟨Z434,Z3713,Z434,Z434⟩,(R u71 Z1139 71),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R u91 Z1359 91),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z792,Z3979,Z792,Z792⟩,(R u32 Z1493 32),Z2368,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z4007,Z845,Z845⟩,(R u32 Z1536 32),Z2412⟩,⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4134,Z1034,Z1034⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,Z1190,Z2011,(R u114 Z2786 114)⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1403 91),Z2287,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4029,Z898,Z898⟩,(R (R u32 Z1609 32) u64 64),Z2462⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3619,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4160,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1892,(R u114 Z2674 114)⟩,⟨⟨(R Z551 u44 44),Z3826,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1252 121),(R u57 Z2070 57),Z2813⟩,⟨⟨(R u7 Z706 7),Z3941,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),Z2330,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4054,Z951,Z951⟩,(R u65 Z1682 65),Z2488⟩,⟨⟨(R u65 Z396 65),Z3660,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2713⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,Z1300,Z2154,Z2844⟩,⟨⟨(R u32 Z751 32),Z3963,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1480 u125 125),Z2351,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,(R Z4102 u100 100),Z990,Z990⟩,Z1752,(R u114 Z2568 114)⟩,⟨⟨Z443,Z3737,Z443,Z443⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2755⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3983,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2374,(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z870 u50 50),Z4011,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u63 (R u32 Z1544 32) 63),(R u107 Z2421 107)⟩,⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z506 91),Z3789,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1210 u96 96),Z2022,(R u114 Z2791 114)⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1410 91),(R Z2301 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z924 u27 27),(R Z4036 u100 100),(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R u32 Z1613 32) u64 64),Z2467⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1076 6),(R Z1902 u69 69),Z2680⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,(R u121 Z1260 121),(R u57 Z2083 57),Z2818⟩,⟨⟨(R u71 Z721 71),Z3945,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3483,Z164,Z164⟩,⟨Z957,Z4059,Z957,Z957⟩,Z1695,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z408 65),Z3689,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R Z606 u5 5),Z3866,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1312,(R (R Z2166 u105 105) u122 122),Z2855⟩,⟨⟨Z761,Z3969,Z761,Z761⟩,(R u32 Z1484 32),Z2359,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3519,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,(R Z4108 u100 100),Z1001,Z1001⟩,(R u107 Z1786 107),(R u114 Z2577 114)⟩,⟨⟨Z451,Z3749,Z451,Z451⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z2762⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1374 91) u123 123),(R u107 Z2255 107),Z2896⟩,⟨⟨(R u1 Z809 1),(R Z3991 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,Z2379,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4018,Z876,Z876⟩,(R u91 Z1572 91),Z2439⟩,⟨⟨(R u71 Z309 71),Z3598,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4144,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1879,Z2632⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3803,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u57 Z1225 57),Z2033,(R u114 Z2796 114)⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1417,Z2317,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨(R u91 Z929 91),Z4042,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1649 1),Z2472⟩,⟨⟨(R u1 Z370 1),Z3644,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),(R u6 Z1914 6),(R u114 Z2688 114)⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,Z1275,Z2124,(R u63 Z2823 63)⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2339,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),Z4079,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1718 u50 50),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z424,Z3707,Z424,Z424⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2739⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,(R Z1320 u122 122),(R u107 Z2201 107),Z2859⟩,⟨⟨(R Z786 u96 96),Z3973,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1488,Z2363,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3534,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1803,(R u114 Z2586 114)⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,(R u32 Z1168 32),(R u71 Z1994 71),(R Z2778 u50 50)⟩,⟨⟨(R u6 Z648 6),Z3906,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1388 32),Z2262,Z2907⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R u63 Z2385 63),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z4004,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1531 u96 96),(R Z2404 u43 43)⟩,⟨⟨(R u7 Z287 7),Z3559,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1822 u52 52),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,(R u32 Z1178 32),(R u71 Z2003 71),Z2783⟩,⟨⟨(R u70 Z661 70),(R Z3915 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1393 32),Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z886 114),Z4026,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u32 Z1593 32),(R Z2459 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3616,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,(R Z2644 u123 123)⟩,⟨⟨Z539,Z3817,Z539,Z539⟩,(R u121 (R u91 Z1246 91) 121),(R Z2059 u100 100),(R u63 Z2808 63)⟩,⟨⟨(R u7 Z701 7),Z3935,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R (R Z2327 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3454,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z939 91),Z4049,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1673 65),Z2485⟩,⟨⟨(R u1 Z382 1),Z3654,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2704⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,(R Z1294 u58 58),(R (R Z2141 u44 44) u58 58),Z2836⟩,⟨⟨(R u32 Z745 32),Z3958,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1477 u125 125),Z2345,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z4086,Z981,Z981⟩,(R Z1741 u100 100),(R u121 Z2529 121)⟩,⟨⟨Z437,Z3715,Z437,Z437⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,(R u91 Z1360 91),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1494 32),Z2369,(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z4008,Z847,Z847⟩,(R u32 Z1537 32),(R u107 Z2413 107)⟩,⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4135,Z1035,Z1035⟩,Z1852,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3784,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1193,Z2016,Z2787⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1404 91),Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4030,Z902,Z902⟩,(R (R u32 Z1610 32) u64 64),Z2463⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3620,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1895,(R u114 Z2675 114)⟩,⟨⟨(R Z552 u44 44),Z3827,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2072 57),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z714 71),Z3942,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2331,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z161,Z3472,Z161,Z161⟩,⟨Z952,Z4055,Z952,Z952⟩,(R Z1687 u105 105),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,Z1301,Z2158,Z2845⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1481,Z2356,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3514,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,(R Z4104 u100 100),Z992,Z992⟩,(R Z1768 u43 43),(R u114 Z2570 114)⟩,⟨⟨Z446,Z3742,Z446,Z446⟩,(R u71 Z1150 71),(R u7 Z1974 7),Z2756⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,(R (R u91 Z1371 91) u123 123),(R u107 Z2250 107),Z2887⟩,⟨⟨(R u1 Z804 1),Z3984,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2376,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z871 u50 50),Z4012,(R Z871 u50 50),(R Z871 u50 50)⟩,(R u63 Z1549 63),(R Z2432 u127 127)⟩,⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4141,Z1043,Z1043⟩,Z1869,Z2623⟩,⟨⟨(R u107 Z507 107),Z3791,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1213 u96 96),Z2023,(R u114 Z2792 114)⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1411 91),Z2304,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3436,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4037,Z925,Z925⟩,Z1640,Z2468⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1077 6),Z1905,Z2682⟩,⟨⟨Z557,Z3831,Z557,Z557⟩,(R u121 Z1261 121),(R Z2086 u43 43),Z2819⟩,⟨⟨(R u71 Z723 71),Z3946,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3488,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1698,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z411 65),Z3690,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,(R Z1317 u122 122),(R (R Z2167 u105 105) u122 122),(R Z2856 u127 127)⟩,⟨⟨Z769,Z3970,Z769,Z769⟩,(R u32 Z1485 32),Z2360,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3521,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,(R Z4109 u100 100),Z1002,Z1002⟩,(R u107 Z1789 107),(R u114 Z2579 114)⟩,⟨⟨Z453,Z3753,Z453,Z453⟩,(R u71 Z1156 71),(R u71 Z1988 71),Z2767⟩,⟨⟨(R u6 Z642 6),Z3903,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u107 Z2256 107),Z2900⟩,⟨⟨(R u1 Z811 1),(R Z3992 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2380,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z878 114),(R Z4020 u100 100),(R u114 Z878 114),(R u114 Z878 114)⟩,(R (R Z1584 u96 96) u127 127),Z2444⟩,⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4145,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1880,Z2636⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3805,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u57 Z1226 57),Z2034,(R u114 Z2797 114)⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R (R Z2323 u105 105) u125 125),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z4043,Z931,Z931⟩,(R u1 Z1650 1),Z2473⟩,⟨⟨(R u1 Z373 1),Z3645,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),(R u6 Z1915 6),Z2691⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,Z1286,Z2126,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,Z2340,Z3198⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),Z4081,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1724,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z425,Z3708,Z425,Z425⟩,(R u7 Z1127 7),(R u70 Z1951 70),Z2742⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,(R Z1321 u122 122),(R u107 Z2203 107),Z2862⟩,⟨⟨(R Z789 u96 96),Z3974,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1490,Z2365,Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,Z1806,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z460,Z3758,Z460,Z460⟩,Z1170,(R u71 Z1997 71),(R Z2779 u50 50)⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2265,Z2908⟩,⟨⟨(R u65 Z826 65),Z3998,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,(R u63 Z2390 63),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),Z4005,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1533 u96 96),(R u107 Z2409 107)⟩,⟨⟨(R u7 Z292 7),Z3563,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1030 u5 5),Z4121,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2594⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,(R u32 Z1181 32),(R u71 Z2004 71),(R u114 Z2784 114)⟩,⟨⟨(R u70 Z664 70),(R Z3916 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1394 32),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z889 114),Z4027,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u32 Z1595 32),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z315,Z3617,Z315,Z315⟩,⟨(R u6 Z1065 6),Z4158,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨Z548,Z3823,Z548,Z548⟩,(R u121 Z1249 121),(R Z2060 u100 100),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z942 91),(R Z4051 u100 100),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1676 65),Z2486⟩,⟨⟨(R u1 Z383 1),Z3656,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2706⟩,⟨⟨Z586,Z3859,Z586,Z586⟩,(R Z1295 u58 58),(R Z2142 u58 58),Z2838⟩,⟨⟨Z746,Z3961,Z746,Z746⟩,(R Z1478 u125 125),Z2346,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4087,Z986,Z986⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z440,Z3733,Z440,Z440⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,(R u91 Z1362 91),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1496 32),Z2371,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4009,Z856,Z856⟩,(R u63 (R u32 Z1538 32) 63),(R u107 Z2415 107)⟩,⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4136,Z1037,Z1037⟩,Z1860,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3786,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1196,Z2017,Z2788⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1405 91),(R Z2297 u61 61),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4032,Z905,Z905⟩,(R (R u32 Z1611 32) u64 64),Z2464⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3627,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4163,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1900 u69 69),(R u114 Z2677 114)⟩,⟨⟨(R Z553 u44 44),Z3828,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2074 57),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z717 71),Z3943,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),Z2332,Z3158⟩⟩,⟨⟨⟨Z162,Z3475,Z162,Z162⟩,⟨Z954,Z4057,Z954,Z954⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z402 65),Z3663,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3863,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,Z2161,(R Z2853 u127 127)⟩,⟨⟨(R u32 Z755 32),Z3967,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1482 32),Z2357,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3515,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,(R Z4105 u100 100),Z993,Z993⟩,(R Z1772 u43 43),(R u114 Z2571 114)⟩,⟨⟨Z448,Z3745,Z448,Z448⟩,(R u71 Z1152 71),(R u7 Z1976 7),Z2757⟩,⟨⟨(R u6 Z635 6),Z3900,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1372 91) u123 123),(R u107 Z2252 107),Z2890⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1506,Z2377,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4015,Z873,Z873⟩,(R u63 Z1550 63),Z2435⟩,⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4142,Z1045,Z1045⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3792,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1216,Z2025,Z2793⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2306,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z926 91),Z4039,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1644 1),Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1079,(R u6 Z1909 6),(R u114 Z2684 114)⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,Z1269,Z2117,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z726 71),Z3947,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3489,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z972,Z4061,Z972,Z972⟩,Z1704,(R Z2511 u50 50)⟩,⟨⟨(R Z417 u105 105),Z3696,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2730⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R Z1318 u122 122),(R (R Z2168 u105 105) u122 122),(R Z2857 u127 127)⟩,⟨⟨Z772,Z3971,Z772,Z772⟩,Z1486,Z2361,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3522,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,(R Z4110 u100 100),Z1003,Z1003⟩,(R Z1795 u100 100),(R u114 Z2580 114)⟩,⟨⟨Z454,Z3754,Z454,Z454⟩,Z1158,(R u71 Z1991 71),Z2768⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1386 32),(R u107 Z2259 107),Z2902⟩,⟨⟨Z814,Z3993,Z814,Z814⟩,Z1516,Z2381,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z880 114),Z4021,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u32 Z1588 32),Z2450⟩,⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4153,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1881,Z2639⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,(R u57 Z1234 57),Z2035,Z2803⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1427 u96 96),(R Z2324 u105 105),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z933 91),Z4044,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1653 1),Z2482⟩,⟨⟨(R u1 Z376 1),Z3651,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R Z2698 u100 100)⟩,⟨⟨Z577,Z3839,Z577,Z577⟩,(R Z1291 u58 58),Z2135,Z2829⟩,⟨⟨(R u71 Z732 71),(R Z3955 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2341,Z3199⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3500,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z977 u52 52),Z4082,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u114 Z1725 114),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z431,Z3710,Z431,Z431⟩,(R u7 Z1129 7),Z1952,(R Z2747 u125 125)⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,(R u91 Z1351 91),(R u107 Z2205 107),Z2863⟩,⟨⟨(R Z790 u96 96),Z3975,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1491,Z2366,Z3302⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4117,Z1022,Z1022⟩,Z1812,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z463,Z3759,Z463,Z463⟩,(R u32 Z1172 32),(R u71 Z1999 71),(R u114 Z2780 114)⟩,⟨⟨(R u6 Z651 6),Z3908,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2268,Z2909⟩,⟨⟨(R u65 Z828 65),Z3999,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u96 96),(R u63 Z2392 63),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z4006,Z840,Z840⟩,Z1534,Z2410⟩,⟨⟨(R u7 Z294 7),Z3564,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4132,Z1032,Z1032⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z473,Z3764,Z473,Z473⟩,Z1186,Z2005,(R u114 Z2785 114)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z892,Z4028,Z892,Z892⟩,(R u32 Z1601 32),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3618,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z4159,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1890,(R Z2646 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3824,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1251 121),(R Z2063 u100 100),Z2812⟩,⟨⟨(R u7 Z704 7),Z3940,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),Z2329,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z4052,Z947,Z947⟩,(R u65 Z1679 65),Z2487⟩,⟨⟨(R u1 Z386 1),Z3658,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2707⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,Z1297,(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨(R u32 Z749 32),Z3962,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1479 u125 125),Z2348,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4088,Z988,Z988⟩,Z1749,(R u121 Z2532 121)⟩,⟨⟨Z442,Z3735,Z442,Z442⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2753⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1365 91),(R (R u107 Z2221 107) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3982,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1497 32),Z2372,(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z868 u50 50),Z4010,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u63 (R u32 Z1543 32) 63),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4137,Z1039,Z1039⟩,Z1864,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u107 Z504 107),Z3787,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1202,Z2019,(R u114 Z2790 114)⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1409 91),(R Z2299 u61 61),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z919 u27 27),Z4034,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R u32 Z1612 32) u64 64),Z2466⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4165,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z554,Z3829,Z554,Z554⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2081 57),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z720 71),Z3944,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2333,Z3178⟩⟩,⟨⟨⟨Z163,Z3477,Z163,Z163⟩,⟨Z956,Z4058,Z956,Z956⟩,Z1694,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,(R (R Z2164 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u32 Z758 32),Z3968,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1483 32),Z2358,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,(R Z4107 u100 100),Z998,Z998⟩,(R u107 Z1783 107),(R u114 Z2573 114)⟩,⟨⟨Z450,Z3746,Z450,Z450⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2761⟩,⟨⟨(R u6 Z638 6),Z3901,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1373 91) u123 123),(R u107 Z2253 107),Z2893⟩,⟨⟨(R u1 Z808 1),Z3988,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2378,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z875 114),Z4016,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u91 Z1571 91),Z2437⟩,⟨⟨(R u71 Z308 71),Z3596,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4143,Z1048,Z1048⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨(R u107 Z513 107),Z3801,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1223 57),Z2028,Z2794⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1416,Z2311,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3439,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4040,Z928,Z928⟩,(R u1 Z1647 1),Z2471⟩,⟨⟨Z368,Z3642,Z368,Z368⟩,(R u70 Z1086 70),(R u6 Z1912 6),(R u114 Z2686 114)⟩,⟨⟨Z568,Z3833,Z568,Z568⟩,Z1274,Z2122,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z727 71),Z3948,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2337,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),(R Z4078 u100 100),(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1716 u50 50),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z421,Z3701,Z421,Z421⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2736⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R Z1319 u122 122),(R Z2169 u122 122),(R Z2858 u127 127)⟩,⟨⟨Z778,Z3972,Z778,Z778⟩,Z1487,Z2362,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z4111 u100 100),Z1004,Z1004⟩,Z1800,(R u114 Z2583 114)⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,Z1163,(R u71 Z1993 71),(R Z2776 u50 50)⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1387 32),Z2261,Z2906⟩,⟨⟨(R u65 Z821 65),Z3994,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2382,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4023,Z882,Z882⟩,(R u32 Z1589 32),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3614,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4154,Z1057,Z1057⟩,Z1883,(R Z2641 u123 123)⟩,⟨⟨Z533,Z3810,Z533,Z533⟩,(R u57 Z1235 57),Z2045,Z2806⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2325 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z935 91),Z4045,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1661,Z2483⟩,⟨⟨(R u1 Z377 1),Z3652,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1095 70),(R u6 Z1920 6),Z2700⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,(R Z1292 u58 58),(R (R Z2138 u44 44) u58 58),Z2833⟩,⟨⟨Z735,(R Z3956 u100 100),Z735,Z735⟩,Z1475,Z2342,Z3200⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z4084,Z978,Z978⟩,(R u114 Z1727 114),(R u121 Z2525 121)⟩,⟨⟨Z433,Z3712,Z433,Z433⟩,(R u7 Z1130 7),Z1958,(R Z2748 u125 125)⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,(R u91 Z1356 91),(R u107 Z2214 107),Z2869⟩,⟨⟨(R Z791 u96 96),Z3976,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1492 32),Z2367,Z3304⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3550,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z466,Z3760,Z466,Z466⟩,(R u32 Z1174 32),(R u71 Z2000 71),Z2781⟩,⟨⟨(R u6 Z653 6),Z3911,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R Z2275 u100 100),Z2910⟩,⟨⟨(R u65 Z830 65),Z4000,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),(R u63 Z2396 63),Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472388 ok2472388)
