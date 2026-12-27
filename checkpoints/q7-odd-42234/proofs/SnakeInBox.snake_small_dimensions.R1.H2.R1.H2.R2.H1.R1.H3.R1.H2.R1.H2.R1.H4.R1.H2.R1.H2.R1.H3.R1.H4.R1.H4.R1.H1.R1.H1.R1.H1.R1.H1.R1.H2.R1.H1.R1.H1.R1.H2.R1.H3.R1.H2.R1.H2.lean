import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2464016 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1089608) (lf 155653) (lf 155653)) (lf 32438613270563) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 1302673) (lf 835601) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 121510599237829) (lf 3219847)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (lf 11584834534455803985946) (lf 68725987057741) (lf 3309867)) (node (lf 6375596059) (lf 35738356162593) (lf 123710025113761) (lf 3375457))) (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (lf 7315234853) (lf 6376005711) (lf 1153054011597390000)) (node (node (lf 1319057) (lf 117657945423896) (lf 1319057) (lf 1319057)) (lf 103366241058964) (lf 122610110881943) (lf 3244301)) (node (node (lf 119307280507029) (lf 119860995244116) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860061) (lf 123709890928797) (lf 3277117)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 7449927719) (lf 3309933))) (node (node (node (lf 684626317392527492) (lf 14630469639) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228243499) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 29138736029715) (lf 11275124776) (lf 29138736029715) (lf 29138736029715)) (lf 66524279021593) (lf 1008925627905638552) (lf 3227927)) (node (node (lf 120407060603027) (lf 14630600794) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138605) (lf 6376087639) (lf 3408201)) (node (lf 3422904355) (lf 47833655337027) (lf 1630363545496281130) (lf 3449251))) (node (node (node (lf 1417349) (lf 11275477032) (lf 1417349) (lf 1417349)) (lf 35737416605737) (lf 5704933443) (lf 141304224751857)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280873) (lf 122060556427418) (lf 3359011)) (node (node (lf 85837127663781805736280084) (lf 136355548954736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362592287) (lf 1843297) (lf 3359063)) (node (lf 95668787273862) (lf 58829040083011) (lf 139104396091565) (lf 1089543)))) (node (node (node (node (lf 286727) (lf 14630469637) (lf 286727) (lf 286727)) (lf 10994520702001000833058) (lf 14832738507) (lf 7584211053)) (node (node (lf 1433735) (lf 16107044881) (lf 1433735) (lf 1433735)) (lf 11289668610479358230546) (lf 118761551593620) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3375413)) (node (lf 12819112095) (lf 11806208975238511067168) (lf 123709890896033) (lf 3514795))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 6375989319) (lf 25233924152)) (node (node (lf 1812111379) (lf 10201415704) (lf 1812111379) (lf 1812111379)) (lf 104465954029718) (lf 999917878962077846) (lf 3162383)) (node (node (lf 6789122479188201341064) (lf 131955623329876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311901) (lf 139103053717661) (lf 3408193)) (node (lf 87046201075363972919820304) (lf 5570617411) (lf 7584145449) (lf 3342703))) (node (node (node (lf 630801) (lf 1106022) (lf 630801) (lf 630801)) (lf 7449600047) (lf 53331750395977) (lf 140754468831452)) (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 12416622745) (lf 1794139) (lf 3424537)) (node (node (lf 120409073868947) (lf 15033221216) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472861) (lf 6376054815) (lf 3162443)) (node (lf 29140078370853) (lf 56630687899719) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 1679533) (lf 12885426193) (lf 1679533) (lf 1679533)) (lf 91882494582086001678942224) (lf 5839151123) (lf 141304224686273)) (node (node (lf 6641530511650192507012) (lf 117660227125306) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184537) (lf 1810525) (lf 3309861)) (node (lf 14832345243) (lf 12953575611) (lf 1585320401457348688) (lf 3539287)) (node (lf 3825541157) (lf 58829979607107) (lf 1957999) (lf 1187973)))) (node (node (node (node (lf 548899) (lf 835589) (lf 548899) (lf 548899)) (lf 12483674283) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 1695919) (lf 16912449553) (lf 1695919) (lf 1695919)) (lf 11363464596172608782356) (lf 52232641470535) (lf 3482023)) (node (node (lf 31338296188951) (lf 14630469704) (lf 31338296188951) (lf 31338296188951)) (lf 1548349) (lf 123709890977949) (lf 3506485)) (node (lf 14966841503) (lf 106115557171377) (lf 9445746397716005191840) (lf 3457383))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 12684992677) (lf 14027448519) (lf 140754200232120)) (node (node (lf 3422740499) (lf 98967321215016) (lf 3422740499) (lf 3422740499)) (lf 35737953542169) (lf 119311441764505) (lf 3293455)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 106115557187757) (lf 9298167940976408625308) (lf 3547567)) (node (lf 123708011454617) (lf 46734412128323) (lf 8121098313) (lf 3391859))) (node (node (node (lf 368669) (lf 16107233392) (lf 368669) (lf 368669)) (lf 11745452199) (lf 101553901283135817486237712) (lf 1153060608667254972)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711688377) (lf 51133398278171) (lf 3162395)) (node (node (lf 1946378261) (lf 138553498501216) (lf 1946378261) (lf 1946378261)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3342673)) (node (lf 12148088997) (lf 13826056326) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 647185) (lf 14227767313) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 1744981) (lf 141303956119745)) (node (node (lf 1237015) (lf 12483117114) (lf 1237015) (lf 1237015)) (lf 34638710399027) (lf 53332555816989) (lf 3260711)) (node (lf 12684861589) (lf 12953575583) (lf 1585320401457250336) (lf 3490139)) (node (lf 89462576903014139050622984) (lf 13826097355) (lf 7584211023) (lf 11275378728)))) (node (node (node (node (lf 9798992004) (lf 16107044869) (lf 9798992004) (lf 9798992004)) (lf 4094009387) (lf 8707854109071898132676) (lf 1153054011731837104)) (node (node (lf 270353) (lf 102264782405656) (lf 270353) (lf 270353)) (lf 103916265447573) (lf 1540282755446358038) (lf 3178761)) (node (node (lf 10330428900450345598984) (lf 16107044936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33539064504365) (lf 139103053766861) (lf 3359035)) (node (lf 53328528793625) (lf 9445602264933595545776) (lf 1613989) (lf 3441003))) (node (node (node (lf 1368199) (lf 589831) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 14966972619) (lf 68726792364093)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 66524279119897) (lf 136904298930389) (lf 3227925)) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665309) (lf 6510338135) (lf 3227973)) (node (lf 2617548835) (lf 14295867589) (lf 1621361844068073544) (lf 3252619))) (node (node (node (lf 1286289) (lf 16912539772) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 1080978823360118928) (lf 770110)) (node (node (lf 117108257235091) (lf 12080431156) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 12765570287955625000986) (lf 3440925)) (node (node (lf 4093911069) (lf 16912449638) (lf 4093911069) (lf 4093911069)) (lf 9298023808193998979228) (lf 122610245099679) (lf 3424597)) (node (lf 10846892702916925472774) (lf 44535120437257) (lf 16980517101) (lf 3539325))) (node (node (node (lf 385055) (lf 14630469649) (lf 385055) (lf 385055)) (lf 132504104607913) (lf 1531274456545771540) (lf 1157561459784024256)) (node (node (lf 10256777031044682629126) (lf 12885491776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638576115739) (lf 68725718605853) (lf 3162411)) (node (lf 4228128799) (lf 1581121) (lf 141302345490653) (lf 3342685)) (node (lf 828755251310133384) (lf 6241755211) (lf 7449960527) (lf 12483338298))))) (node (node (node (node (node (lf 286725) (lf 14227767301) (lf 286725) (lf 286725)) (lf 58827831877675) (lf 7315497029) (lf 131957436039342)) (node (node (lf 1433745) (lf 1187942) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 121510330671253) (lf 3227907)) (node (node (lf 14429659287) (lf 12885737536) (lf 14429659287) (lf 14429659287)) (lf 11584825526706189451290) (lf 68725987057693) (lf 3178801)) (node (lf 4228112407) (lf 35738221944865) (lf 123709890961617) (lf 3408225))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (lf 7315365933) (lf 7449747535) (lf 679987)) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (lf 12752191654) (lf 122060287959238) (lf 3260685)) (node (node (lf 101715631349909) (lf 123159530176596) (lf 101715631349909) (lf 101715631349909)) (lf 35738221977645) (lf 139103322218701) (lf 3211583)) (node (lf 53330676293657) (lf 4765294659) (lf 1612349146650951718) (lf 3342701))) (node (node (node (lf 756683911430455428) (lf 15033171975) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468971) (lf 1712209) (lf 141304224653533)) (node (node (lf 46730922074131) (lf 11275157544) (lf 46730922074131) (lf 46730922074131)) (lf 11511308769138242289688) (lf 1117012018962530456) (lf 3277079)) (node (node (lf 120409073885339) (lf 131956025983066) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 6376087631) (lf 3424585)) (node (lf 10699336765825203077155) (lf 56629748359235) (lf 1630363545428901930) (lf 3473785))) (node (node (node (lf 1679493) (lf 12080021521) (lf 1679493) (lf 1679493)) (lf 62125695672361) (lf 5704933395) (lf 141304224751841)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280857) (lf 999920078253801626) (lf 3178789)) (node (node (lf 10805813403) (lf 138554572243056) (lf 10805813403) (lf 10805813403)) (lf 4228341807) (lf 53332690051153) (lf 3408215)) (node (lf 1384489) (lf 58829979623499) (lf 16980484301) (lf 139269)))) (node (node (node (node (lf 548871) (lf 14630821978) (lf 548871) (lf 548871)) (lf 10994736874783114616866) (lf 15906480331) (lf 62129856946257)) (node (node (lf 1695879) (lf 16107315312) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 120960574849172) (lf 3350935)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 123709890978005) (lf 3391797)) (node (lf 14966595743) (lf 11806208974138999439392) (lf 123709622460577) (lf 3359079))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 7449731143) (lf 141303956054201)) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (lf 12752044182) (lf 122060220711062) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 136353669906516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3440961)) (node (lf 123705863954585) (lf 11880072519325024026691) (lf 8121016393) (lf 3457393))) (node (node (node (lf 237573) (lf 868359) (lf 237573) (lf 237573)) (lf 11879702699) (lf 62128917192781) (lf 140754468831420)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 16711622837) (lf 52233044189259) (lf 3473689)) (node (node (lf 837756402579759250) (lf 15033253984) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 10773096719422698307588) (lf 56630687883331) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 12886089792) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494649641645491191824) (lf 6107586627) (lf 141304224555201)) (node (node (lf 7822122132367603810436) (lf 119859250413626) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614182553) (lf 53332555817045) (lf 3162407)) (node (lf 10805813397) (lf 106115691405487) (lf 12986944728738600452128) (lf 3359067)) (node (lf 2751766537) (lf 12175256455500821782594) (lf 62129856929895) (lf 10200743941)))) (node (node (node (node (lf 9518817198302440767492) (lf 1089638) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 14832738501) (lf 141303419363565)) (node (node (lf 927837191354318982) (lf 16912621692) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363446580124630417428) (lf 52232641470487) (lf 3514795)) (node (node (lf 10330320810210796666888) (lf 15033172040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738222026805) (lf 121510733455565) (lf 3522869)) (node (lf 8191210140627843104918) (lf 106115557105825) (lf 9445746397716005126304) (lf 3309929))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 15906349229) (lf 14966989007) (lf 16711876792)) (node (node (lf 5570224147) (lf 102265856147496) (lf 5570224147) (lf 5570224147)) (lf 66524816023605) (lf 136904298930391) (lf 3326223)) (node (node (lf 50031738724379) (lf 14362132566) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187741) (lf 1826911) (lf 3424579)) (node (lf 7084274890716363292816) (lf 46734412161093) (lf 8121098281) (lf 3424627))) (node (node (node (lf 630813) (lf 16643981319) (lf 630813) (lf 630813)) (lf 12819226795) (lf 132506252353743) (lf 7449862207)) (node (node (lf 83418980840616371454885892) (lf 117659824472116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416524441) (lf 52232909905995) (lf 3195163)) (node (node (lf 4093878299) (lf 868454) (lf 4093878299) (lf 4093878299)) (lf 9298023808194401697948) (lf 123710025162959) (lf 3227987)) (node (lf 12148121765) (lf 4899528773) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 253959) (lf 14228267092) (lf 253959) (lf 253959)) (lf 106114751766697) (lf 51132995624981) (lf 141303419248833)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 68725718605909) (lf 3309863)) (node (lf 14832345237) (lf 12819325103) (lf 1585320401323032608) (lf 3178845)) (node (lf 97318121824421) (lf 1679437) (lf 7584210991) (lf 12080021509)))) (node (node (node (node (lf 1089541) (lf 16107217008) (lf 1089541) (lf 1089541)) (lf 7315234859) (lf 1695823) (lf 1085498367919390896)) (node (node (lf 401425) (lf 105563317338136) (lf 401425) (lf 401425)) (lf 103366442524836) (lf 1540278906820018198) (lf 3227913)) (node (node (lf 10330428900450345582600) (lf 16643981384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064504349) (lf 139103053766813) (lf 3391803)) (node (lf 53330676293663) (lf 9445602264933595545760) (lf 15906414757) (lf 3457387))) (node (node (node (lf 1630343) (lf 1105992) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 16040714443) (lf 208915598770268)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 35737953443865) (lf 123709622493337) (lf 3277077)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021045) (lf 53332690001951) (lf 3342661)) (node (lf 2885984291) (lf 116561924366468) (lf 61030211084363) (lf 3375481))) (node (node (node (lf 1417361) (lf 10200743953) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 1080987069898653840) (lf 7382745150)) (node (node (lf 99516339626131) (lf 12080463924) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 12765570287405265141786) (lf 3178785)) (node (node (lf 6241394717) (lf 16107044970) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 1008928926708908190) (lf 3473749)) (node (lf 10847144904496058220550) (lf 12101424440460528091144) (lf 16175177933) (lf 3383707))) (node (node (node (lf 647199) (lf 14630920282) (lf 647199) (lf 647199)) (lf 7084346957107568115856) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 10268893331) (lf 116561118134336) (lf 10268893331) (lf 10268893331)) (lf 34638576050203) (lf 53332555767885) (lf 3195179)) (node (lf 6375612447) (lf 35738356260913) (lf 123710025212065) (lf 3277151)) (node (lf 828759099802173576) (lf 7315497035) (lf 7449960495) (lf 12885426181))))) (node (node (node (node (node (lf 548869) (lf 14228168788) (lf 548869) (lf 548869)) (lf 58827831894059) (lf 7315628109) (lf 16040706222)) (node (node (lf 1695889) (lf 868369) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 120960776315076) (lf 3252619)) (node (node (lf 14429642899) (lf 12885770304) (lf 14429642899) (lf 14429642899)) (lf 11584834533905444192282) (lf 68725718556749) (lf 3309873)) (node (lf 6375858207) (lf 11806208975238779568176) (lf 141302345474265) (lf 3440993))) (node (node (node (lf 1122437) (lf 1187847) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 6375989323) (lf 24830951474)) (node (node (lf 1712273) (lf 123155503644696) (lf 1712273) (lf 1712273)) (lf 12752191638) (lf 122060287959190) (lf 3293453)) (node (node (lf 119307280490633) (lf 14227914836) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311925) (lf 139103322218653) (lf 3277119)) (node (lf 87045020344130017658339344) (lf 5033730115) (lf 8121098343) (lf 3285391))) (node (node (node (lf 237585) (lf 15033491552) (lf 237585) (lf 237585)) (lf 4228243495) (lf 53331750412361) (lf 141304224522429)) (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 12953526453) (lf 1117015867454570648) (lf 3375385)) (node (node (lf 120407194820755) (lf 136354072559706) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472885) (lf 6376087583) (lf 3457353)) (node (lf 1351717) (lf 47834058006599) (lf 1941613) (lf 3506553))) (node (node (node (lf 1417373) (lf 12080783412) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 6107619411) (lf 141304224751809)) (node (node (lf 117110136316053) (lf 12482838586) (lf 117110136316053) (lf 117110136316053)) (lf 106115288604825) (lf 120960977551514) (lf 3195173)) (node (node (lf 10537361557) (lf 138555109113976) (lf 10537361557) (lf 10537361557)) (lf 4228341791) (lf 53332690051105) (lf 3424599)) (node (lf 3288670247) (lf 58829174300739) (lf 16980484269) (lf 1187845)))) (node (node (node (node (lf 286739) (lf 15033171973) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 14027432133) (lf 62129856946225)) (node (node (lf 1433759) (lf 16643981329) (lf 1433759) (lf 1433759)) (lf 33538661834773) (lf 990910679573102740) (lf 3416479)) (node (node (lf 18143619768341) (lf 14227767368) (lf 18143619768341) (lf 18143619768341)) (lf 103366643761306) (lf 123709890977997) (lf 3424565)) (node (lf 10671579287) (lf 106115691421857) (lf 9445746397716005191888) (lf 3408231))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 12685025453) (lf 7449862223) (lf 17181909208)) (node (node (lf 5570207763) (lf 136349643374616) (lf 5570207763) (lf 5570207763)) (lf 1515577) (lf 123709622509781) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 138552693194836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3506497)) (node (lf 123708011454623) (lf 1613893) (lf 8121016361) (lf 3482023))) (node (node (node (lf 368645) (lf 1106026) (lf 368645) (lf 368645)) (lf 11879702695) (lf 62128917192777) (lf 140754468700348)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 12953526441) (lf 52233044189211) (lf 3490073)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 123710025195735) (lf 3342667)) (node (lf 99517413531813) (lf 56630687948871) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 253969) (lf 589841) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 6107586579) (lf 141303956250849)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9150449853405299277976) (lf 53332555817037) (lf 3211559)) (node (lf 12684894365) (lf 106115691405471) (lf 1585320401457348640) (lf 3391835)) (node (lf 3825606697) (lf 12175328513094859710530) (lf 7584211051) (lf 10201636888)))) (node (node (node (node (lf 1204357) (lf 868357) (lf 1204357) (lf 1204357)) (lf 3288703019) (lf 15906480325) (lf 132507192107217)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 47834326425623) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 835656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738222026781) (lf 139103053766869) (lf 3178809)) (node (lf 1318945) (lf 141300197728433) (lf 9445746397715736690848) (lf 3359083))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 16040730831) (lf 140754200232120)) (node (node (lf 5570256915) (lf 105564391079976) (lf 5570256915) (lf 5570256915)) (lf 31339638497305) (lf 123709622509721) (lf 3178773)) (node (node (lf 50031738740763) (lf 14362165334) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472891) (lf 53332690034775) (lf 3457347)) (node (lf 8264866511433774596240) (lf 11953832472922519257092) (lf 7583899689) (lf 3473779))) (node (node (node (lf 630829) (lf 16644104312) (lf 630829) (lf 630829)) (lf 16040452267) (lf 132506252353741) (lf 901214)) (node (node (lf 86321931657363) (lf 119858847760436) (lf 86321931657363) (lf 86321931657363)) (lf 16711622825) (lf 52232909905947) (lf 3244315)) (node (node (lf 6241361947) (lf 16107044966) (lf 6241361947) (lf 6241361947)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3375445)) (node (lf 810742502202318980) (lf 5436416071) (lf 13429734148749316948012) (lf 3473789))) (node (node (node (lf 385031) (lf 14362001425) (lf 385031) (lf 385031)) (lf 132503030833321) (lf 46734814781461) (lf 1157563659344150720)) (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399003) (lf 51133398294557) (lf 3408169)) (node (lf 14832607389) (lf 12819325087) (lf 123710025212121) (lf 3195229)) (node (lf 101716705222821) (lf 5436448843) (lf 7449960551) (lf 12080685108)))) (node (node (node (node (lf 73733) (lf 16643981317) (lf 73733) (lf 73733)) (lf 3288703013) (lf 5436465227) (lf 9445818464107209818288)) (node (node (lf 663569) (lf 10201137176) (lf 663569) (lf 663569)) (lf 103366442524820) (lf 1540282755446259734) (lf 3178765)) (node (node (lf 88520954929301) (lf 16912449608) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860085) (lf 123709890928845) (lf 3440955)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 15839297700) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 14966972615) (lf 208915598770236)) (node (node (lf 84672462880915) (lf 119858042454056) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023593) (lf 136903762026649) (lf 3162391)) (node (node (lf 120407194837147) (lf 123159932829786) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021037) (lf 6510338127) (lf 3162439)) (node (lf 2886000675) (lf 1630279) (lf 61030211084331) (lf 3408249))) (node (node (node (lf 1679505) (lf 10201735192) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 5839167571) (lf 7382745150)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184565) (lf 122610379350171) (lf 3211553)) (node (node (lf 4093878293) (lf 16643981418) (lf 4093878293) (lf 4093878293)) (lf 4362592315) (lf 1008928926440472734) (lf 3490133)) (node (lf 10847144907794593103878) (lf 1663051) (lf 16175177901) (lf 57349))) (node (node (node (lf 647215) (lf 15033171985) (lf 647215) (lf 647215)) (lf 8855301943827497320592) (lf 12544200348022960848916) (lf 3187075)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 11584834534455804051498) (lf 68725987057749) (lf 3244331)) (node (lf 2080595991) (lf 35738356260897) (lf 141302345490649) (lf 3318163)) (node (lf 828759099802157192) (lf 5436448837) (lf 7449927759) (lf 12885991488))))) (node (node (node (node (node (lf 155655) (lf 14362001413) (lf 155655) (lf 155655)) (lf 58827831861283) (lf 13758980293) (lf 1974385)) (node (node (lf 1302663) (lf 1187946) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 120960776315028) (lf 3260675)) (node (node (lf 14429708439) (lf 131954281152576) (lf 14429708439) (lf 14429708439)) (lf 104466222637226) (lf 68725718556701) (lf 3277107)) (node (lf 10805829787) (lf 11806208975238779568160) (lf 141302345474257) (lf 3490145))) (node (node (node (lf 1220741) (lf 1187975) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 7449731147) (lf 2039929)) (node (node (lf 1543675923) (lf 10201382936) (lf 1543675923) (lf 1543675923)) (lf 12349390998) (lf 118761685827734) (lf 3326221)) (node (node (lf 119309428007061) (lf 14227947604) (lf 119309428007061) (lf 119309428007061)) (lf 68723839311917) (lf 139103053717709) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 5033746499) (lf 7584145481) (lf 3309935))) (node (node (node (lf 368657) (lf 835591) (lf 368657) (lf 368657)) (lf 7449468967) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 29139004497941) (lf 136350717116456) (lf 29139004497941) (lf 29139004497941)) (lf 12416622761) (lf 1117015867454554264) (lf 3408153)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472877) (lf 6376054863) (lf 3539273)) (node (lf 29139809902627) (lf 56630151028807) (lf 68727060930667) (lf 3539321))) (node (node (node (lf 1679517) (lf 12483436602) (lf 1679517) (lf 1679517)) (lf 91880723694654925561987088) (lf 5839151171) (lf 141304224686305)) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184553) (lf 122060489179290) (lf 3227941)) (node (lf 12684861595) (lf 11732417495893935505438) (lf 53332689952801) (lf 3473751)) (node (lf 3288670245) (lf 58829979639883) (lf 1135039063399170220) (lf 1089553)))) (node (node (node (node (lf 548883) (lf 15033475168) (lf 548883) (lf 548883)) (lf 11678351531) (lf 14832771277) (lf 7584211025)) (node (node (lf 1695903) (lf 16644186232) (lf 1695903) (lf 1695903)) (lf 11363464596172608782372) (lf 1761367) (lf 3449251)) (node (node (lf 18143619768329) (lf 14362001480) (lf 18143619768329) (lf 18143619768329)) (lf 104466155389082) (lf 139103322218715) (lf 3473717)) (node (lf 14966579355) (lf 106115691323553) (lf 8302034753247350751392) (lf 3424615))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 15906250925) (lf 14027448523) (lf 17181909176)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 35737953542185) (lf 136903762043093) (lf 3260687)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 3522881)) (node (lf 123708011454621) (lf 46734143692867) (lf 6912811049) (lf 3359091))) (node (node (node (lf 630789) (lf 16107044871) (lf 630789) (lf 630789)) (lf 16040468655) (lf 101553310987325458780586000) (lf 139104060407996)) (node (node (lf 83417800140907063963435012) (lf 12080185396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953526425) (lf 51133398278219) (lf 3522841)) (node (node (lf 2214830107) (lf 136354475212896) (lf 2214830107) (lf 2214830107)) (lf 7084401006900703232156) (lf 123710025195727) (lf 3178833)) (node (lf 11611218085) (lf 98530627489893313900199942) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 385041) (lf 1187912) (lf 385041) (lf 385041)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 141303956250817)) (node (node (lf 7822230220957885309060) (lf 12483084346) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1531963) (lf 68725987057755) (lf 3227943)) (node (lf 14832378013) (lf 12953575599) (lf 12986944728738600452128) (lf 3440987)) (node (lf 3288670217) (lf 120410416455883) (lf 7584211047) (lf 11274616837)))) (node (node (node (node (lf 1204359) (lf 1089642) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 15906611405) (lf 1153054011731837136)) (node (node (lf 139273) (lf 98966247473176) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 1540282755446358086) (lf 3383707)) (node (node (lf 10330428896601853558792) (lf 868424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311931) (lf 121510733455517) (lf 3277113)) (node (lf 35736342749209) (lf 7121298999747529801888) (lf 9445746396616225063072) (lf 3391851))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 13893198023) (lf 2072701)) (node (node (lf 10134659219) (lf 11274879016) (lf 10134659219) (lf 10134659219)) (lf 66524279119913) (lf 136903762043033) (lf 3195157)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665325) (lf 6510338139) (lf 3178821)) (node (lf 8265006124671624773776) (lf 11953868503918561476612) (lf 8120770601) (lf 3506547))) (node (node (node (lf 9887797121271134814212) (lf 16912449543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 1008921229322190992) (lf 901182)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 16711622809) (lf 12765570287955625001034) (lf 3277083)) (node (node (lf 2214830101) (lf 16643981414) (lf 2214830101) (lf 2214830101)) (lf 9298010295745849426076) (lf 122610245099727) (lf 3391829)) (node (lf 1368103) (lf 5436416069) (lf 13429788193594314162220) (lf 3506557))) (node (node (node (lf 647175) (lf 14362484822) (lf 647175) (lf 647175)) (lf 132504104607917) (lf 1531274456545771588) (lf 1157563658807279808)) (node (node (lf 10256524826167014998022) (lf 138550948364346) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064487963) (lf 68725718605901) (lf 3457321)) (node (lf 2214846487) (lf 864796144299262110) (lf 123710025212113) (lf 3277149)) (node (lf 792726454291169416) (lf 5167996997) (lf 61030076833871) (lf 12482723845)))) (node (node (node (node (lf 172037) (lf 16644087928) (lf 172037) (lf 172037)) (lf 7315267629) (lf 5436465223) (lf 1153054011731607728)) (node (node (lf 1187977) (lf 116558433779736) (lf 1187977) (lf 1187977)) (lf 101167217803412) (lf 12617996332616565440534) (lf 3195149)) (node (node (lf 101715094462613) (lf 117661971955796) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860077) (lf 139103322218709) (lf 3506491)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 7449927751) (lf 3195245))) (node (node (node (lf 79791760533807327459983364) (lf 14362001415) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154468903) (lf 16040714439) (lf 208915598639164)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 136904298930329) (lf 3211543)) (node (node (lf 102814874558611) (lf 14630568026) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 6510338079) (lf 3342663)) (node (lf 3422871587) (lf 43435608825923) (lf 1630363545496281162) (lf 3424633))) (node (node (node (lf 1286277) (lf 11274616849) (lf 1286277) (lf 1286277)) (lf 35737416622121) (lf 6107603027) (lf 7382745150)) (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 122060556427466) (lf 3277089)) (node (node (lf 6241361941) (lf 16912449642) (lf 6241361941) (lf 6241361941)) (lf 4362592303) (lf 1004422578034032798) (lf 3539285)) (node (lf 11745435815) (lf 50032947060803) (lf 139104396091597) (lf 1105925))) (node (node (node (lf 9961593105864873607174) (lf 15033573472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 1531274456545656852) (lf 3195139)) (node (node (lf 10671562903) (lf 119859653066816) (lf 10671562903) (lf 10671562903)) (lf 11584834534455804051482) (lf 53332555767837) (lf 3260715)) (node (lf 4228112411) (lf 35738356228129) (lf 123710025179297) (lf 3342687)) (node (lf 1400875) (lf 7315529805) (lf 7449927727) (lf 589829))))))
set_option maxRecDepth 524288 in
private def p2464016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x208429b84ef0ad928e617787fb070e0c5c410866306ee20340c88537131e15b42758802946f0b2c3184a35945e1ca2519c53d0ae228c621186548d9b046c36686930f8a18a2517c7d10e1528b62a684a4945717840354a298f8a289e3c486cc944b17d42d14a238d1e1efa368c7c90da128863df87c10e55285632c842d0cad168603f813b0d560bc63e586d2800705f407881110b42000c0ca8a15101a0bc44fbc35b0e4714e432c42f18ff60bc44fb881c85e31fec40682f10096000451081390da61a0439185390cb2195412483669443208431487bd0d1a1c2c01089930dda1fca178c13105e228643f989dd04fe1fdc50fc33506112776010801f13b90bc602587e30042007c00087dd0cd218a440c87bd0a721a3438586590caa09242f8807f0d561bb434087f30da60a4c14b82f10271285602587e3000215840d486db0cfa1b4409c813b142a150450ec35b0cb1286e2f88654942b119450a87fa94330d14162839a942f09e41cf4a158042007c37687f304fe0a4c4d7c709134f1a5c3d786248007000c08880f1134e0e041be89ae940f0b54500c1f10fdd279e19d8308935f0d6c010801f003a26bc314881d13fe1fcc14b870b0d1a1bd40f887ef05aa0a924d7c35b0042007c00e89e6934f281c0d1880d0b4204440be81310042007c4d3881d140220844d78a0b0fe628541928296942b1c44349875d141e271c40149af901a19b440c860d135e1fca509c5410cb11836010801f064a0a5c385860d0e1926be336881900961f8c00087dd0596283418b87f7027226bc369841b0d021aac03f8a118be6195a506c66d103228345078803097218ca507c023003e280a506c7570eb21836346868f0e521f4c32b83850c1a18f2500c021003e198c5008a0d0fe60a4c14b827f06221fdc4c4c7e500362622506c66314170b2c3174a09877201aa503c5a101e204c408881a3101a05f4027804b0fc6008c010801f0fba269c40e89ff0fe6281c4108325052e1c2c38687110d1a1a3c34987290fa61d7432b8659070a18fc24985470a8208f423d807f0a121aa43e48772940f03c44ff87f30042007c500829706220c4c502c3090fed280e22e847a94031c44349875d0cc6008c00f86590c5a124c25c847b100527fe16582a4934f168408881310046007c31487bd0d1a1d5c32c849308f6269c40149fd862e18fa4fdc6910ded27a62f2806a8b4316841ad80f113d227bc4fcc7fb13ef0b4415249f585ce18ba4f9c4fd08fd27c62fe853d0ca927be0be804b00021f741ae813901f21b4c3e586be93d316841ad811102fa03c40258021003e00043ee881d13d21fec07c86ed0d7e1fcc34086d302720be44ee49e98006044407889e893db149c32449eb8fa21f3a4f4c35b0042007c00e838106fa18a44f3c7bd0f861a34348870b0dee0a5c0f887f30fde0b1c15249e58966278e338862c93c312bc31949df895e18c24dec4b305aa267415281df06ee155425249b383b6263a4d2c2dd0c5d16860be80010fba03e436086850d5a168440847138a6e1962376c2c5054916863f187dd0cb2195c216871285f712940edc5330cb1000e088817d01e20bec0ed87ef03ae012c00180010fba0d6c12281d90dda1a04369813905f20bd415482d5103a00844e987f313b60a3a0edc0f102fa0bec3f781db03ae012c3f180010fba274c3f9827f0fee04e44d986d308361a044de41db82220bec0ed87ef03ae03c4010801f13a61fcc14987090d2e1ebc40885a11349269e0d1880d0cb214cc2a088090a161382389c5ff00fd1bc634a871283b70bec0be800300021f7407c86c30d121bc40ec81db048a269a4ecc9d90ead277614989db8e16276634689d78f7a18a24eac34700d5274e16382a693a31a4c3ae49cf852627363ae89cb8f121c424dfc7d10ead26ee1708632936319b440c899f8bde195a17dc1d7022205f407882fb03ca267c40e89b10836075c02587e300021f744dd81390da626fc15549898c9a0c343258525082e26224ddc99d0fe626ec13f87090d2e1c644e587fb06260d7417e49cb933a1fcc13f82d105520d6c31782fd0cca0c7441049b1933a1fcc4d889b30ff61fdc18989bb0e161a3439489c986ba0e124e3c4b90c5907763f180030fba01fc0ee86ad138b1ee437749c38cca2706168862e937f1a041ad89bd8d5601fc1238656937726744dcc9ab0fe526de17e89b58d2e1c624d9c9af055526c63f287df05a20aa41b8836f012526be3f287df06ea0dcc04949ad892e10ac32a49ab84fe26a6010801f0525265e168863085f705f411f899705f620444d3c5a10cad269632f84930c49268e16e89a18cde18ba4cfc5b70ffd261e4c3870a933b0b2c153499b89662666336862c932f01340258003000204e410489958dae1bfe3d286fe932709fc18e828e8f171f6c3c549918ba2174c02b440b8812102a4c7c4af094926361d283f707d60ed439bc7490f921cda4c5c7db0f292626114806a8817102c32449878fa21ef24c2c8a50196235a3c8c7ad0f2125be4b78012930702fc23c498182ea0c224bfc14909c125f624c847912f71d8434b875492f3146403549778d5625d602b86810d3d19ee33d801292e7004c02b867b0f921a724b8c3250c7925be03f867f0f961aaa4b6c6ab00fd25ae31d89698d1e1f4a4b3c027017205940a5808100d5) (q (ReplayFast.packedGroup 6 0x1b2e36586f580021fac17180f1136618cc027c4bf009d1b2e40380010fd61b1617186b3896e18ca348c07f06ce1abc3d2872480030004521881c8d171084518462b88860f6a1c0c023003e27ca0eec77f000701fc34586b2800303c40008003055a04440ee862e86f70c7417f41dd855a008400f81dd0fe60ac43fd86710cca19bc523880d104220643fb853904fe0c7414a870b0d1a1ffc3c1844d0ae107764ff835b102227dc4d8880c803714e44f74003800203c400180f503ba18b400d89c10ff5006e010801f06f6068c40684b91006282c3f98a0f0eba1a4c388829706220c9418988210fee1f9400d89890c9619340b4841713d10dee011801f003a046c36286c70d2e1a343b5875714161fcc4de837b0622208432684e908fe200c25c8515101a2024232853509b10776010801d03ba203433886630cda1fec41088190c560e043f989ff133a0b2c529835b03ae12e44018a0d141e0c441c1875705361a3437a81f103a21fba1c0c021003e007419282970c1a1c2c1ad83810d1a1bd415282ab05aa075c500462b8cc6208433887fb003e007408d86c70d1a1d5c1bd87f30fbe294a1bdc325137907760ee862b13ee0a920eec1dd03461fec33282d11042291c29c87f70d220dec3f94691804209fc18e89930e121a5c38c868505fd0dee50e86ec83bb007400f811b0d921a3c3c281dd0ff619bc40c85391495077600e801f02361b2c34886f70d921a3c3c2802114a61fcc4de83251042198440c85390cb215c432a835b06be0dec22385ef054a077450341f38292139a000c80701e200040888a4d05f612cc257880d10061ffc3ee87fb056207cc3f989b386b627fa3eec023003e199433787dc83e70bec259880d095e200c15682b105761fcc3f7899d03e620423eec821103213f42268a3f08fd1b363ab87d10f0507ce011801f133e2064330882109fa11fc3ab87590d1a1a3c3c187d30cae15cc31f863b0bd2110c18885c50c3607cc14d42fb855a18ca000c807000603c400086cd096612bc406880305f60d6c4d987dd0ff526ce4d9875d0d261c441688a4713fe26e43fb49b38fca008c00f801b08fe13a427e88210c9a19241a483470bc601aa3eec35b0046008400f801d0346046c36389ff0d1a1fcc3a0c70b0eae0a4c2b3c62308f50bee259880d095e200c3ff82fb0ff6008c00f801d0fba26cc23f87570d1a1d0432c85330ace29541ed49b38042007c27484fd104219341888345066a1fcc3fb829704fe1f8e38682ff0d1e1c723eec023003e007408d86c70d1a1d5c23f84e909fa20843268311068a274a366c0010c590bee011801f003a068c08d86c70d921a3434787570e5611fc1c384e909fa0c443268820800303c417d80010c561a161ad82a4800300043fd84a985a218ca000c2fb0306201c07887e300021f741af80f90d821a14356807f0d9a292440842fb900e03c4011801f003a0bec3fd86710cca19bc4068821103212a425788030ffe13f4226847f0eae1a343a0878307b6295c2b444a98046007c00e87ff089a26cc40184fd08fe1d5c34687410f060f6c2b483bd0a6612a217dc80701e2008c00f801d05f612cc257880d10061ffc0d1811b0d8e1b24365868d0d1e1a443ab87850e8a11fc27e88210cc22064226857107b6295e2998a55877a12aa17dc80701e20bea529c2cb0c6529462ed806a949f0d143264a498bfa1952366c53309491a0614b800592d218fa001c00301e2001440e8a4906b61a043664a4394862042524c8110cae28ae2fa8814940b176c31049f98bbe28aa002c00301e200141ad89ff0fe628144fc496992d21c32502c35b02620ac44de831105ea281251dc4fd1476283a025c9690eb10016078817d000600140258a49149b0ab43174a4b8ae211343ff4a49902219644d8853910191f7e25c82f7941e200a025c01d003e046c364868f0e561f7c50587f3137a1b1c346870b0042012c3fd82d1148e1fdc17b8292948f0da4152404b803a007c08d86c90d1e1cac02549d3937a1fca3efc04b0ff619c4027c7231019012e1c4804b0fc600043ee86590cae151c2a0823d0b410016001817d01e200043ee80f90d821a143568005009e1f943ef87e30fba1b3416082b9057e1fbc3f987fb13a6077c376881106e2024c20d807f148b17fc32b404f86b6013c340c2ad0549013e000804b02fa1f7407c86bf0d021b4c09c82f506b6000c07889bd0fe61bb40274a438b561ffa366c01f003a1b32002c04b02fa00043ee80f90d7e1a04369813b0272000c078881d000a0d6c17a89ff0fe626f415682b10ff6204431786710cde203440c8a398a6e27be2f78654937b008400f801d02360a5c2b5ca2f0d8d013e4f787fa800b2074025817d00021f7407c86bf0d021b4c09d81390d821a14356874b100e000c0788023003e28e415689bd0c6212cc257880d100613ac22f847f0eaa1d5c34b868d0ed61e0c02787e3000a1f7429b84d70ad6107403f83ed0bf6197a520c257012528fe3ac8573147b1a3c3c249bd94721f8c3ee89bd0ce219bc40688190a6e196c2f885f300fd26f617787fb05620aec3f989bd0fdd28ee3ae863f0d261f5a4dec9bd0e26203251cc023003e007408d86c70d921a34347870b0eae1cac3c289ab0fe626744ff8257147228dc25984af101a200c275847e947328e43388665101a) (ReplayFast.packedGroup 6 0x2aac2c2887b09d22ad428f887310de0ab423280a301422adc3e0876f09b21964098835b073e21ac159897d10c92ade3ac876508ee0f4c24b4ab5855a2aac2c2805900ba14bc25d855b10ba0afc4354aab90f6016402e852b155614b2557c07f0d5e1e9436180f6955721fc555888f095e21dc29a8ab50a6a2ab6556888a955721fc43785370caa17a45598a9f8b62222a50ec5f50ca9219e2ec861c8f0f1e142b947258b56220a34bc5730d1b1e243c346898b8e18ea2afc3670ad9137618e863e86cf1c2c3c0408186ce1a5c04280810aba142c2af4367955e224c34b853309d2029405180850106219c4478aab111613741568ab710d6156c2bc887f06ce18ec2e286050c350d9e43588250146028404a882700b601643f487cf0d1a1e0c32a86590ad215b4124835b0d1605e41cb807f0d5e1a24392836705de0d5c37681050031156e05180a1143a0e7a26ec4dd10ce18a444744dd9556222c557889310ce14cc27480a50146028404280810f7a1a343e786550cb218fc31d85e906b60c442e2861d0af219d42ad839709ba0b14432831d153d2aae4338aab111d219e34b84af0c661a5c2578aaf0a660214040805b00b20b44165886b06b219641ad835d10ce2ab4445862d0cda156c26e8308957b15b431f8abb93d61e0a55cc2d702592ade050809f055a0afc42e8103096204b237ac1030de91a5e34b8aaf8a662abc55a888a8d271a4c30e437d896e0df255ac6550bd22ace05280a30c3e190c30d4ab1814a028c330861e955f14cc556ca81110d2aae2d8886e9553068c2b64aa7889a15a2552c9ef11152a8e3e0878e9543032c4ecc9d908f12a6644585ef110529be1ae865894330afc314497d81422864435865906ba279c43346978d2e017402c85310a9a14ba34bc53309d20214040855d0abe15d428784dd0d2e25f45378893111e21ac54c86290f7a1a343e786590c7e0d6c1ae8311153f0c244334a9d85ae130254dc7630fa21ec254cc0a1013e0ab415f812d10b929be537887310ee25f4447869709d22a6442e8a9b0146027c31482ad05720b04432886103a207f254dc0a301421ef434687570f9e2a240658865058a0e8418883450c7e224a54cc0a1013e04b41728a9c94df02140408a6e947b0afc0d186290ada1efe51e87be94df15e42ae4a37862218fa4bec97d0af218b238cc719151125f604280810ab91a5e04280810aba03c4439887708ba14cc27480a1013e15e451b886512fa223c24c8a990ec202fc065869710ba1eec537812e92fb21cc27485330af228dc43280f110ee117454d885d019625f254dc0a1013e01643f480fb05ae03b40974a3795362a7c51b888e953f2a7c437829f03a216dc4304a9f858e2a7643085b710dd2a6e0788877017e2a6622e897c952f1c2c3dd4a93814a028c5494a9588ba11da549c6930c3d2a4628a84de951f0b541534a8d85c218ba545c5390ad12a2622e8478950f143c3264a858bda2a0e1ae8656950317b432a4a7f87e2139a53ec35d0e2529ee4ed82968e5f0e1c34ac6950e5d29e6302861e94ef17b453ac5390ca929ce025864094e30b2c14d4a6f855a18a2536c4670cf529ae27e863a94d31184231897294cf029405186610c4119fe3e5867e92ef25dc03f43eb8b8617041fd83ea94cb031c1484a038196280a531c2b304fe0c4c1474a618a66138234ec69d00ad297e1ad8656948714cc29b8a4294bb0c941598a5b947618fa52cc45d14af032c23c4a4b857218a2521c4df10f519f61ad83068cf719f433d4a3f8792125a4b5c96b0eb128ee3e9868f8d1e1efc3144a31864a18fa506c0cb0521281e05a813a8e93080c10384d909ae04cc09b83e907c625ca32dc35d0cb50d4e3e4874886a30d4c032835093db19a450389d50bbe27b2503c64d0c9614a44fc4a0588aa28124eac34913a9280616682a293a7274c4fbc5230bc619224e9c9e913a527ce0d785250b21274e324864b0a4a27524dcc5b5123526ce20983ba9363244c259890e93130284052887710fe12cc2ca47df8f2a178c2f287de92f720042d7881292f31e542f085df0fbf1bdc03587af869219323cac6490c960d1c37b4745856a00f408d47418a6e251237bc51b12f1134e32087cd0d2e1e543d785bf09a6189237ac4b1094d1b2e2a9858c8d2717a432a46858f5a1d12340c9bf0f790df61718630809f20741be804f14990bde34b8761092d013e1be881d0d0a0ab400087eb009e1fec33886650cde2034410881905ee1a0440342f7855a1a4a027c2ad00021fac34988070c6612f425f82f710061ffc40687570d1a1e0c36588210cc22064226804f0a720dfc2b846cb864a28ea349c0010d661faa342c7f306fa0ab440e80010fd618cc25b86f5100d0df640e837d00021fac306c2d70c5d0bde25e82f686fb207436587f301e226243ef837d101a19c4331866d0ff6208440c86850c190df63ef80010fd60df43fd86650cde208440c86818a721bdc319437d8d961fcc00087eb0042007c4bd84bd10061ffc50787410d021d7434688210d261e0c330871110320a5c226804f0a720df42b8499d86ba1c8a4c4c81d00021fac40384b712f71f7c31947418046008400f87408d030c9427e8021003e1a023efc00105ae1faa3eec7c10ec91c664bd84968e171f6c3b046f7897a200c3ff8a0f09fa11343ac8a3d0ad1))) (q (q (ReplayFast.packedGroup 6 0xc7446b84ef11a91ede4b4863c8f6b00dc01c82a88f5b1eb431d47b3844a07523d6c8ed09de23aa3d2c66b13a5006640d80188f3f1ff43cf478990461e223bec80f0ef91dd640f87748ee3205c3b8476d90021db23b5c7f50ed51d4e40987528e971fc43a547278ff21c9a049c369143d00d6012803480830094020403f812e00b401f4017802e024a00cc85100311e7e41b80188f13216400c477d908a00623bac85500311dc642680188edb20ec00c476b906200623a9c84900311d2e41680188e4f20cc00c408981120062043c087003100ee01d8018807300e400c408b8116006201bc0370031015e393805680ff1df403f46a38f4a1a8a343c7a50d0d004e3d2801288df1ee423746838f721a0a373c7b90dcd1b063dc86c08d731ee435c469b8f721a6a39ac7cb0f3d1cce3e587748e631f2c3a546fb8f961bea372c7cb0dc91ade3e586b68df31f2437c46eb8f921baa35ec7c90d791ac63e086b08d4f1f04353471b8fa21db2383c7d10e35070e3ed81c28dc31f6c3b546cf8e621b3a36cc7890ee10eae3d683aa8c4b1edc31246b18f661892357c7b50c4911be3a9846e87571cd41d546a78e660eaa144c7070511070e37081c282c31b640b0407f8d6201fa351c6af00fd015e35380568d431a8402b46878d46015a009c68700251a0e3418012960716942d5891893e718a44a749798cd225e24dcc5b3137126ce33589f284d7026c1354269813609a20d2c099034906a604c81a8834f02640d340d1803e0342069c01f01a5099e04d8266839700840e540f9805e03e207bc02f01ed076601881d8879f00cc1e743b580460ed24c6c02313190ede01183b6889f0274227403f803a00fa228c09d08a1033e00f80ce87a300ac4d9404380760f4201ac0350085116e052845a88af029422b4459814a1162074c02701d103ae01380ea81db009c076427b814609ea0d9c0a10365010601a8040836b02840da4109806e04221ddc02b077503be01380ee84fb028c13e41b7814206da0f0c03903c1075601481d4830f02840c34b01880e0fc257fc1a305620e1a57ec1750a6201a41ac4afb8bda195a57ccaa712192bde2c9858d0362130a3d8c7d10f6110ce22084330c3d10d630c84350c412bd6391891e8f371eb43cd47cf8f9e18a2579c1cf03f91c363e0870c95d7150449047978fa21e5a355c16307351a7e57785f900fe1aac3e5869f15d6173c2e680568f9f1f3c3de4af181820452354c6a900fd08a6114820e95df140c576c32d0c7d2bae31e863b065a0cac280805695d314fc32c4ae7818e0cb41484ae582be0a42352c0570efa1a92571c465092d2b862e3863c95bf13bc4904add877a128a33fc67f00251ce63dc873895b70cd432547658f821d9424c4ad989de18ea3e7c7d10f9e18f256bca7512452b56128830e95a714dc50e4187830e058c0da4ad1859a2b2c4958925121a169c4d08928959f27bc4944acd88ca2482565c925159316ac4864a518bba294239ec7c90e792b1e28a864d158b138426f823302ce102c0354a978c522a5c24e497d8fa61e14281897d0c7d27262a486588a5322fc4a688ed04ca2722293c5290a4e01aa561c5230a4a01aa1bbc06700d20d3a0c8c19106ed2b0614f829b02e203aa55fc8f1062e24123d8c7b10c49290601c8a40956f08b41a74ab58ad60a42559c4af090d2ac642a80928d531f243544a9b8c4a2a6c24b4aab804e00ac2454aa584fe0a3a549c7e911062a4c301850f10fe2aac29c8aa495572624549c6030fd22a4c285887f1106221c54fc5f514e92a7629c855b85a2156a549c88300b201742988a9310de222c05280a30106021453c4a938cda21bc441888b8b4e222a4b5c62d153a18ba3acc7c10eb1209e4b584768fd321dc0408603104e12ac042805d10f61fa2413c827010a0f42364c7c10d9129fe31184788e871f043a149cb947618ea4bec1590ad91fa63f48827003121ee05d8a7e8f1f0da41ce47258fa2272a369c0bb06111ab62f48ab08c071b4c301805900ba14b443d88930e4a020427486ad0ddf223c4be88828d5b029405085950cda19c443584a3077a222c3568689110d1ab64458825012a220c2f786570caa06141af854300fe1ab43dc86ef110e17bc3ea87ad0f361f4c3e0878f0b8e28942e081bd0b520762392c87b0102029436980a100b20174301852d0b2a21dc2a0886f0e4a223c3368aac93971f3c31d4761841e0c1a301c60313961d82533c465147d272e43789cb0b62223a433c0a50146219a3d5c7ad0f55272e443898911161b4c43d862d0cc621fc4c8c537150121762a08a808c07217404180850c051a06340847690bb17a4369887b01020294050885d0cce16524c4c5d914cd25f62d5886e90bb21fc3f2c5370ca91b4e040805900ba2aac2b085850da621dc4c484ad111e14bc3f2886e8ebb1d744e582908fcb2a7c05280a30bb218823b0cab311151b4e369888f155612e443784bf10ba21cc43d84650b0a13a42a08761141621923b0c0cb15121d543ed8761092e0f2444146d390f6150436947578d5a01fa369caab10f611942c28825012a1f94274897d0c521ef43dd87d10fb61d5c3e7876d0f621d8426c86550cb2125c24c82490856060c057807f0d561f2c369869f156a21cc28f8893152618ec31f888b02a6264255aca8902a204e417c862492fb) (ReplayFast.packedGroup 6 0x2a40a88b9d848616825cdc29105fe0e1457f83870152053c12f80d10d721d5a5c1c2ad056a18c425b889e96530b441cc4b25900a21cc325831113aa08b447d835d070a2bfc32b8265113e17a449484b70c3a2ca42514ac58c9a2b143244a9b81522a6a2cfc80510e629bc47d89791685156e17785150c9a19241198a9d00ba167c559855b12ce298254ec5150c9a19241198aab158e178c035887782ce05c4272848b10cf10e4580459f8a2a1934324823305de016443b8a9d069d156e1198aab095e2acc2428171082a0d3c2ad806a87ef0fdc458859f11be21262db88ce8b3f235c46a853716690fde42488bf0b3e2dd209ac45f0c521ef44df871b08ee136426b86590caa04d41fb84271649167e4338849124624f422f88bf04fe167c5c18b8d114a032c4d7827f05220c4c50f4b938bf6195a5c7cb8d11492e0e15682b50c6212dc4524b31929217bc4a6484984fe219c2cf8b8310920adc59885370a7e14f442088790c521ef43e28a2f0d1a2e3c4b687570d521b6c5c987b0973313fc27d8974972f0adc5a9c27f16a52e4e49088791082202415b827f08c2118c34181c714c60a4c55280cd019611cc18c81a512ea15cc224891096632e0c15b8b930c521ef432a8b3104fe117c3d84b9397062e462db890c909309fc42485370a7e14f44908809108221e44a28b8f12da1d5c35486c1171a228c5c88b9314ae2e564d387549727032c15a827f09fe13ec34e8319039226bc14b4b918a7e14dc23084631082202433f81c704fe123c15a80cb05261c445138911007a03e408b4b8f86c6195c2fd894094d3071c0e48a68971b12dc31648498cb20d74424884d1289212632c835d06c60d9413f88491256214c446883b88be0bd43afc75f1075212632c835d06c60d9413f8b8d08be0bd458f84b710921d7e358878485eb13ac22f827f056a032c52b87550ebe1b8437884d905ea0a424e7c2b50196273c52b4b8d8cb20d745c5c9c111f52e2623084630cf52e1e25b8858970b2a9c4554af995f224a25c1c8bd0a6e230c50e88c097030d744e088b496ff29bc466446d88da1a0a5bec8cf089a23725bdca6f11692de61b28658969f2204423897690cf2d3c4338b77917e2dd65b4894e96e712c45b8c1030949219e4338b4f0a6e22f44a285b712212dbe23587b096db06942b94b6b896212125b4c5b71225219e5a7886716cf23245b2c96516b316dc48e486790ce2d625b1c4ed16bd2d862d68b5d8b5622da433c6590caa25ac1ae85e90bea219c5ae890496bf11242b44b5d902e27b25acca6f16b12d6e2db891896b3204c441890313da25aa584c8c7161225825abc26507092d5608182a496a70c645a8c1c9051d2d3e2cf8b4d895e18b25a5c46d08d604d44b74b3f85a223e24b5c655167e2a042fa89548b3f208c2cf896b125a251c4a888e110ae224449d88c908ba13ac32c836506c60d7448589c112ca0adc31487bd0f8a26fc3468479019620ea4b5c82312d62d1e46d86550bea23624b5c82312d62ccc5a38b49929628744a44b47968e287446185ad12b92d1e32a85e912a62a045a342f785ee1eea5a3c957163223044aa82b709d6176430b862908861f145a2c68d0ad12d0e4938b41950224a259dc93713de24ca59acb170cb12c664928a1d124d0d9e1b38aa6933b032c27584788c4b27bc48c459f8b3e18944a8893b1382267448546258c4a235c58c88d28c4b208c3128b04962329bc4804b0984ca0abc1c2462590462cd431289c1133a23fa54dc13b01a21ae436a49898b5e2442312c62513822c42312c99d0c491b662da88f88c4b119413f862708e22a6c3d889a70c4a1d8c3c187090db2126432c8655009e2c240e28b3b13122cfe4a985ef12b526264c48b3d8792245a59dca810bea25544c4c5d91312167401589ed1205167e2cf894711c2259449d88c908ca2ce613f82b7166f18a43d887bc8b3f167c46b88d511a62c4c46d8b371322237259bc7f510ca27b22cfc8230b3e2cd632a89350bea24ca2cfc8230b3d2cbe2d888b68b3f09fc59788bd08ca2a6c32a859f11812cbe13f8b2f0f621194599c655166325042fa893e965f1ef45918655165b2574595c5f512ad2ca62188456964f0d94592c36312ed2c8e15b86289643270447e4b1f8c620b4416b889a963b12f458dc2d70c612c663918b1786ba2c564e088cc962726744664b11933a22d2587c4bd10b12c260c18b0700660d8c32a842b0d461aa435d86df161e13642b6813316112c3e13f84f109da1a7418c8295154a029c15a80d0961b29bc585c9c112152c2617a81a5056a2a92583c09d013215c2582ca6f143f270448049d384fe1ec242cc2e90c6120de41b813890ab0d8c5574851834a1a1c36f484d938223fa424c82910b6229441d88a2908b1b6c0d2483b88be13ac2b4856d0d161a8c36f81a5029e055c26c84790eb21dba41bc2f112d920ce2328498906315b451984fb12ed20b641682bd056622c2416c8b5056e2332411c823127a150449848238a6e14e44974801929e13bc4a247f9903a253c429888d12c222b42b68569033e0664223c44b088e25da2f5c935126e24cc2f585c08fb7039c1a1829c8fa300ec01b84a68f9717ac2df455d811a157204fc08b010e157201ac09f00691ee601a812e8f5b1eb43dc863a8f9312240b984848f83041415247b98c7a)) (q (ReplayFast.packedGroup 6 0x2584135c5ed12b90256447881f0a662b14323879480b31ab413f84c900b20de45d48b29175e18a43de87c5145e1e5c34689a90b3e2d4c55282930622032c04a8825007e0d941b182f3048e14f429c86530d521a7458688170fbe1fa4326424797560694418403f84fe18a43de8a2f0526032c0628b530b3e26a43e2868d0f8627ec38386570cb214fc29e824710d61aa44b686990db61c0c34e82f11732069409d8573060a112422581bd007e09ac0f84247847a090c12381f1060a04ec2db86d50d3600fa5dac24312ed2ca613f84c90042071c0e48baf0c521ef43e28a2f0d1a167c04a88251532004c329836506c621ac3458b290ad121ae31487bd137e21aa412c7e1104a1f7a009c6290cb214f429f86570f7a28bc2cf8707038e008413f8013004209fc594c4fb14d329a43d840958fce02543ef4b0989922c22009c3b1002611843d8401380261a0c36b875702762ca25d7c81f111e1f7a5d4c8610fe21f7a594c24306092a6631487bd145e167c4df86550cae14fc29e836310d71aa43ab896d0d3a2e6402d83b10d05016635684c916522a64299853f0a7a0164484886b10d220d423a865317622c2631487bd145e167c383827f0c96192418884e905fe0bf41d88b9c88eb18a43de8a2f16a6167c3e2868d137e1fec41a886904fe195c1b186a90eae25b436d869d1732016c1d88683038e0a4c06581a50ae6112447c43b188c603144ec405b88c20ec423b40598d5a2ca454c85390a660d7432b847505de2ec402c805b0fd22ef223ac27f06ba0c4c3568b290cae17a454c853d0a7e14cc23a8aa50e121bc451789b50f8e1ca417f82fd070e0e14098814f0486026412e826504c218a44b0881d10a61874354869d09ce0fcc5d444758d5a2ca454c853f0a7a14e41ae86570a660bbc325864906ee146c55b827f06ba0c4c5d38b090de21f1c314847511592c2613f835d06262e9c264859f0522031423a88ad10b620a431487bd0e0e0bfc5ce82fc88eb17a4189835d04fe11d438486f1145e26d43e3872905fe18a40988b090c3a139c5d4c42f08ad11d62f4831306ba09fc264859f052203141de871d0e560bfc17e8387070a04ec121809904ca1b5c3518619109d0ef63a18a230c52214c4468939020612ac1de891b0d6200845348475089207ac1ed4a9984fe19641b2836306ba24244358869106a1fec31487bd0f8a28bc346859f16a620c45d581a501962a641488ba9062219325d5c6db0dba1aa45cc8ba58d1615a254cc7fb106a21a40658293038e2a62594c27f0992217c41588c7116a0d7418986290cae19643de853f0a7a28bc383859f05220bfc17e80c517391ab652686ac8c8f191c37b822f07311ab64e08b2917561ab41778bbf176a14cc29c865317620bbc2f4864b0c920c441bb851b154a0d3c517822d0e5218645d78aff070a09945d24bb596521ab45db865906ba2ed25dbc5e905de192c324831109d2146c552834f0e22084c116868d0cb20d941b1835d176e2ee6306889a976f1fec41a88690ada15a40cf8443088e187448346ad838a2edc356864b0c920d1c54986f7005616725dbc1c9038e00841778bb70a662efc29f8bb117712efe02c805b15262ef61a7864c97632ec42f286f715892ee62f482ef0c9619241bb851b069e08b45dc8619175d2eee2f789029773192c11686490a360c4432985390a6617a41778bb9145e1ca457f838504ca18645d24bb98c9608b4324851b062207240e385e904fe1324177859f052203140658619174a09942f685f3070a1ca438382ff05fa265609d899504152e964558ba5126d2ede13f865906ba21a441a862f05ae226c54c8bb58bb22ece4828a81120d2a663258649062213a406582910e2227443468a5708fe15b42b48b89033e0ff434e46ad97621f7c3568a989763176440b85ed10352ebe48285ed120d2eae59486550a6614fc29e8539175e270432b835d06c609fc3fe886b10d220d447e86a317561b0c56280cb09d20a4c4e7871108c6289c07c8117007a23e25d7c6550a7214f429f8533165200840e381c91382195c1ae836304fe1ff44358869106a23f43ab896d17322b1437b85e50c960c445d580cb05221c444e88a5708c2118c3414bad83ce18425d5c89b096e2c7a5d4c7fd1747179437b4ba188c21ac2594ca4d10c21fc45d185330a7222ec562851b0a3209fc1778b290ca62e8445a8313174a22545d3c0cb15fe28d41484ba5896e1294251810101fa052c273843707e12ca643087f1174614cc56286f70a322a0c45a89d50c9608bc32b835b16512e8e32a8b7b17431fc44308979118a17b44614b9f88ba12625cdcaa7116d2d9e22e86b08b3f09fc18d80cd0521156e1fb855b0b3e2d9a5c1c01700712c96148815105fd2c362e083fb0b852b1e17886fb04160c0c054813a90ef1ef43e38a2f0e0e1a5443b459f8b3e259c4954aad834a15ba4b3cb91117121de13f835d06262e6a2cfc5150c9a19241198aab05de167c2998ac709c2137c02e808512ce2c04245459f8a2a192455582ef0cb20d742cf87df0bb22ab22cfc5150c9a19241198aab10d60d3c43b8ac48ab70fdc2ad892d161a14e45a6893a8ab709fc264855b10e6201445c8871107a167c299853f0a7a14e448f8ac50a321bdc5c187df0bca23ec1ae8313164a195c39587290e1a1c1c14882ff05fa) (ReplayFast.packedGroup 6 0x1c2c09d8469015e1262503c4dd0a022bbc1ae836306ca281c49c8807107e2f4631487bd145e2d4c4ba896d0a7a287a503c35d06b62f445038bcb10692f463fd8bcb859e2d52503c4c9140e2f2a5e7c5f10ba92f3613f8b5305221a1c05486d702752f2e1b2836306ba2bbc26e850104fe2f2c50f8975135e2d4a503c4dd0a020c7431e8aef0e3a0d741b1836504fe2e9c5e58a1f12ea086c5038302943f1e1436e8a1f12d92f2e1b183650a6614f45b9896d125625d45cbc9db172d2e9e3c286d70da21a8c36d853d143f1a2c0d2857087b301641ec8ba7117e2ddc50f8bcb055e0ad448088a5170e27244984bcb8cb209fc18e81810a920bfc498871d0e1a0a440658b8e943f287c32b8bc98bf6252a50fcb77117e1324421880d10fa2f0c1578a1e978f09fc5e2c6b10fa52f0e50a8bb984fe0c7435186a90dae2ee426e863d0a0a141c34e89b796a6086c4db8708977309fc3e987cd0e1a26d45de82fe974f09fc18e84fd09ba1f344da82ff05fa195c32c8243174e1b8a5d4c79511f92e9e27e84dd0f9a196429e853f0cae0c7413f89b505fa090c17f87d70d1a1f4c386875909920e045d78ba710be20ac351896d0dae04ec066829508f206ec4124ba78eb22ebc32c853d0a7e14cc32b82430e461c34264827f174e0abc15a8ba910b620a45dc4bc1819a0a525d4cbaf09922ea43ca887517731a8c4b686d717712ea641a8b87107d2e9e3ac8baf0cb214fc299865704861c8c386827f154a167c5a98291038e032c5d3879517511b8e29e853f09fa13743e9870d0eb2132413f831d16fa217c41586a912da1b8c1788baf027601440668295177f06ec0e54b7d89922df25dec27f0b3e0a44062813a96fb13f426e87d30e1a1d6413f831d07022df415b8853111a25b41788baf177304ec0668bb7852a11e45d8c1c710492ebe23180c508f12df627e84dd0fa61d641c087d70d1a288c386827f063a18a4552859f16a60a44429888d038e031439643d980b20d745be83d9143d26b62a389ac975710ac24b4b818a8e29221eccbab1701044e41587ef10be189c13f83f70d5225b43ab871505e21b0416180cb14ae0a5423f8a8908c6209407c81bb060604ec0cf88b70ae60f640894bab86ba2eac15a89c117712eae27e84dd0fae1a343e987dd0e1a1d641ae836306ca09fc18e89a9154a167c5a98291038e03140658baf175621a441a872c975f14e422e8499160e00bc3964bab974e2e1c5d4c83f10ea1cb25d3c85b10521cb25bec35d06c60d941ad863705de2df445f885f1056231c45a84fd09ba1f4c3eb8a230d1a18a452582ad112a108c5d2c53916aa22ea5becb7d129e0adc3148ba3856e09fc18e87bd0f7627ac51784dd052211cc4d34b7d86ba0d8c1b2835b0c6e0bbc27e84dd0fae1a3439782ad056e0ad4429888d121222b458484238ada19542b4819508460e6c1cf86a9045a1b6c1ab814d03492c261ad853916aa24e254cc5af12ad1cbe27e84dd0fae1a343e98a230e1a1d641b1836504fe0c74552859f16a626a414881c7018a18a4429888d0e5b016c1fbc53d1749016e354805b12d901661fb805911c2235c458872f11be2c5c3968b0915322332396c72d0cb11fd622385688e5b21943fa85330a72234c56284e90dee2c244668b8d112e068c32b85e91746192c188822d070e1cb43468573088618745be4ba38bc22ca646d85ed11b92c2643287f512f2237457d88da953b032408d4a998576225c5c6872311a527ce21a8456901f19345d1864a8e5f238439788650fea22c43ef88cd105a18a43e386950cae19642f485331762192c32483110dee0e1411682650c322372397c8e110ca1fd41ae87df11991a6e354896d17321a6c41289d88d370324061805b8d3a016c33f452984360c0a0e1c539173d01661fb805912a221fc0e18a9d1245070e45f887d101a210c13f84c90386240418982af0a52098414880cb0c1a22922adc9490bea252a130c2af06260d7413f87090e2228bc4da89d10e520bfc17e86570cb20e1c1c28181048610b40a782610d5225b400186db0d3a0bc43bf81a70276152c06584691512100423d4529917e070c480894f06ba0abc189887d10860bbc32b865913e6156c3e385d90d2a14a22adc42d062618a458487c702f61cba0e1c87f101e1f7a02cc27f07ee156c02c88c9038622bc15a869b12160d7404a486b9732295c412c46108c619fa34dc8250d3521563a2891c906302bc07c482581960ad4410889110ae09fc2648a4b0f7a28bc2cf8b530526071c0098a9906ca0d8c329886b14922562356c36510a9070e46481c3056e25941578b0a8387232426481c312ca1ab4485835d171a1c8c49d47e98a661e5625b8b708d5b132446481c30d3727044b241c39122215c31487bd145e070c485835d0d33004c53141c38c521ef4517810b1042224442b837905e62a9441088910c521ef41bc885702160bcc13f81c30f610bce31487bd145e2d4c2cf87c50d1a071c0098a9906ca0d8c32982468387117449d83790c521ef45178b530b3e1f1434687bb02162084448885704fe00fc1ad836506c60bcc123853d059e040c43582a903ae070a02cc55b00b20fda04ac313174d01663568059012a21843f888c70fbe20b204ac059055a1ab415b82af1212025434c8656812b0d6c04a86550d33223c40f89790c8f)))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c32c84dd063a14cc29c856517fe30064de880716e61faa5ffc42b17ea18a44294af596be2ffc15782b511f6227c5c38af4964b2bbc3e987cd0e1a26d45924bff907a21c440184c904fe076c5fd8bfd97f219625fdcaef12d22b9a5fcc53d0a7e09fc18e8bf50fa61f3438689b505220bfc17e865717ef03045ce4bf58a7a14fc18e84dd0c7a14044db89750d4a25b43d086570bf617cc2ea49b784fe26da0edc72303b62fb25afc8711006132449582b70c5210ae13f831d0f7a27ac517870709ba2bbc17f86590a0214fc5e6410f87b201641ae810f116a10ac4e088c694671f5c346856c8c1f14045af442b89921e4c15682b9117222544fd835d116a20ac42f836306ca0d6c31b82ef17ce1f4c3eb87dd0d1a195421185010a062d5445d80f78c1e28cc21581a5093a125c36d84690d7a03da307c35d06c60d9435180030dbe1d440d285710c1e11441ea849d092e02cc3564be7917222544fd865510561fbc42f869f1185287e35f8a1f12da1f742158a4d893a125c05980f693f714cc29c8b7311751e4e41587ef10be0d741b18365063a1e4c31487bd0f8a27ac5178707144e1374577863d154a14041108af112ea1a9432a896d0f4227ea3c9c82b0fde217c18e86290f7a1f144f58a2f0d1a1374577863d154a14041108b20821f0f6402c810f149a1e4a590c975164225b23c9c05905de0f6408782b712560ad445681f106ba24244468853103a0ab41b1836506b609fc18e86370b721c343ee87930fae1a3421184e90a02140c5f34793856e0ad449588ad03e21e4c32a4be797b6246c5f386b712ea2f945f5c1c905292f9e36e896d034a2f76222857097b70adc5f380bf179f07a414a4793911a214c40e836306ca2f6a2dcc8ad03e22234429881d06c60d943e98bdc83e314cc29c8b731271043e1df835d021e2704434410f86ba132408781f10892270441a4449863a09fc386829101822b9c55281c716a626a4313836306ca2f3c3ea87cd0fae1e6c4da868d07c219542248bcd0d3a0c0c37c8beb0d51112632a836306ca09fc18e850107ee15a403f896d088e11243c985b9158d0f861b1836504fe0c7429e86530eae25b43418975158e0f842e685be979f0c7413f870d15ce2d4c4d4836306ca137431e85010d3a1a9435487a10a7a19544fdc69f179d07c6386831d04fe0a441ae89fb0fae1a345e881f10a06055c2b685330a722fb45e9cb1f174f12bc25e88a083e327ec3eb868d0e1a2d4c13f89a906ba0d8c1b281f1164314f41fb868b0a0221442b841f1863a1c3413f82910d4607c24fdc31d0e1a09fc1488b531352137457785010d0e07c635d80d1015a1ac2087c4c90e3a1e143e984dd09d2277438787090e2227ec3858a27174e043c019802f005a20f408b8119017e1594559849d107d043e00084dd0a020c7431e8aef09922bc40874001803e00740008116821f1954385831d0c7a13742808aef06c60d94264869f17a61a2c21585f10ae2249c1ae835b17e6072410f8b4d16421274078810f03e2075c1554bf38d4a2fc63d085d497a70d8c1b286a312da1b5c5f84af186c60d9413f853d0a721594351896d137a1b5c361897504360c0c09d883115e12e9e1ae8ba717a320d441e8b0f10512e9e26489dd0e121f4c26e850109d20c7431e8aef0e3a0d741b18365174e2f4450f8bd317e21fac58787fa97e31374280831d0c7a2bbc1b2827f12ea086c5f7c303027602d44d34bd386ba132440188fb113e2f4c5c3891e97a30d741b1836504fe0c74299853d0a7225b45e887eb0ff62e1c4034bed913e1e5448f49dd8fa6137428084e9063a18f4577871d06c60d9413f89a9154a2d4c1488a07179a071c34e80bf107a0c0c37c8ab3041620fc2de8a74877f27743e98a23077e18a444643bf93ba1f4c38687d70d1a1f344da87d50f36288c3ee8743077d2fae2fc820a877f0c7413f829106ba18a448483bf0a062b9c0ab88ad0ada2fa61678b08877f18a4495831d154a071c13f829116a626a42648be909d214041df4be990a60d8c1b2827f063a0fdc03f875712da1e4c4ba8ac70b9a2fa42b48655150211242dcc5f50b712fa642985330a72194c49c8b73115a030434183e10b7d277626e8aef09d214045f189dd0e1a1d0c3ee8a23077d2f9e243892a877f2f8c13f89a916a61a1c35d831d052202fc4ba836306ca18a4495885312da14f4243848b075a246c2228be5018200f45eb83bf07b52f9649580d1115a02b405384b1093224e25f1c88d17b316dc43649dd84fe27745ec801f003a00044d48be18e22289c08b4bd993ba1c7426e8501063a18f4577836306ca132413f8bd9005e002401688530c521ef43e28a2f144e2d4c5e681190d4a0c0c2b287010caa16f41054bdf807a246a5ecc4c9140e1bc43e3871d063a18f426e850109d22bbc1b183650c522f645eec65517b71a7c4ae4bd986c60d9413f831d0a6614f44b68bd192ea086c181813109c1281e38e84dd0a022bbc1b1836504fe0c745528b53179a071c4ba86a5060625b4380853d04161a7c32a49dd89ba140457789dd140e22b441487eb152f0d741b1836517a1277613f8539152e2f644ee881c952f00cc0178a9710a52f6626e8501063a18f457784c917a52f5e5528b5317ab071c4b94bd38a721c741ae836306ca09fc5d38a1f12ea2d4c10d87090606) (ReplayFast.packedGroup 6 0xd745b6886500992db65118b2312122fa445648658a722cd4456886512712cd615b8629130e167a432c35b16aa0ab41678474809b1e14432835d162a214c48488ad059e013258ac2b7172d01363c2835d06c614f429f86a90db606942b9804d056e259448d844d12c219a4484404d80aa013454b8b0890cb0d741b185390a7a14fc432893b100e20fc47e86690d522c5449b4b17888e2db2432c8650046007c40e847f056e27344d5486586ba0d8c29e853f10ca0ab423a82cf105220cc3548b15888e2c1636d8b6c88eb194c1ae853d0a7e11d4484486586ba21944298857106a19a42d9884e90cb0d741b1835b0a7a14fc35486db034a15cc2238b55106722bc44d866911550f7e18f863d04360bf202cc36506c625b2005c00b00b20f7c468883311ae2cd429c8b4d11a521261ae846e9067002c3d347e98cb20d8c1b2863f0c7615a41fb831f07fe25da180c2fd06020a1c09d47a78846237a1efc42311be22c41ef87a705762c523d3c8d70846225c46f8b170e4619643f488d28847212445843df91ae22c421188df162e0f7c3ec86950e46196446985330f2a225c58a846f862e068c1c343df9162108c46f8b1707be1962224c865002e1daa1efc8d71162108c46f84fd0c7e0c8418f863b162e195c46b853d0a7e218c41787f308de0f7a211c8d709fa218c41787f30c521ef43e289eb0d1a18fc31d83f7063e0c8421186570cb214fc224846f8bfe2362224c96d00fe25d43d385d10b9a16b4300442390c620bc3f9836506c60f7e4b689750b9a236a088c3df09ad002e00582ef00b218dc22482ad08de22fc42f882b117a13bc29b871309ba0d6c1b2836306ba1f4c3eb88b50eb21f743468b051172108c4638b1d112a18c4257856d117604444194423916a22fc45e85371056217c15682b908452c1629b82ad08be295c211446f8892002c15b82b508de2e3c4a78b0511492ed64f584dc971f1c4c4a288a3160b2e3c32c446f88920ad415b800b08de253c4528b8f160911be22482ad0c5e112415682af056e0ad402c800b176a11bc1b1836506b60bbc31b880110a6223448484dd0fae1a342114bb586c60d941ad82ef0c6e2dd456f84dd0fa61f5c3468bb50a6e2f24438883d084623ea5e4c27f18052ed6420887911fe228c2118b8f971a208a56fc4fd15bd2dd613f892b128a200422f8a07978a1372224c00b04fe016418e8449117e22f427785370e2613741ae87d30fae22d438687dd14461a341488629118e0b4460188b9163a18c444a84af0ada22ec08688328893002c02c8449176a2dd450389230cb22d344114a07927a09fc18e84f309ba1f4c38682910cb2032c5c78822909b1ef438382ff099a1962224c00b00b21124389880910f210ac31489450e2621e44208809164a21345fe88a2909b1c4c3918b8d125d11261ae8a0708921bc43ec84dd09de2132224cbc9140e0d741b1836504fe0c744d48aa516a60a440e3844909de14dc26e87d30f9a1f5c3ee86e10d1a2f445fd80c10a6e2c1c2b68c05021a00cc24e8b4d107d2f4626e87d70d1a11c45e88845960e0fdc2b686a902ae2112224c471108221e44ee8b1d0892228a503c35d06c60d941ad827f063a18dc177868f09de13743e987cd0fae1c3451186e10d1a26a45528b530522071c3148853111a281c603cbfb0182301629b83f70ad225b44ba867f07ea11ac26b4a07921222344298537115a0b3c211468f928a28ec43c88411012276c3478a06979309fc18e8bc90e2620244208879124213f426e87cd136a0bf432b8659142a090c29f8bb88e8313f426e87d3144618a43a0865897930d745878b8b04fe0c7427e84dd0fa61c344d48aa50b3e2d4c14881c71792300e22f86b09793031427e84dd0fae1a343e9875906c60d9442088790e592c3e397892112561686277817d94761372057c17d015e04ea1ecc17f1799002e1ec84c900b2002c45f8923176a168415b82af056a253c58789008b4321f4406884304fe0c7460087d30f9a1c344da829105fe195c32c8a1502a202a45e481810b41300613f831d09ba18f420289b713be05540af82ff17ff0a445f7c70d0e392c3e58788a4976b0d744808b691382253a4efc5090d0e1dda087c40504fe0c7428487730ef21b4402b8b5304362fbc384400b87b2132402c810f001622e45da8659055a14e445d8bd313be231a5e9c2b913f727ec44a4bb58cb22c94415885f04fe0c7429f853d176a1f4c3e6870d136a0a4417f82fd0cae02a45ce4bb58a7222ec29e853f164a20ac3f7885f063a137431e850115ea18a45a688c695eb09fc3de8a2f0e0e2a9417e865704422ed2005caf500160adc15782b508de1962558c88f16e62d542ac855706de2ac2237c53917a607c60f888ac80172bd4264827f063a2c945f18bf50fa61f3438689b513520a4417f87230cb202a429f813b0daa1ae406886b108de002c5fc8b4d10e92fd632c8ab589ba159429c853309d209fc18e8c0117ea025c43a8b731566263c42d80bf01e22ad408c4bf589ba159429c853f0a660c7431e89b70a022c9413f8bf50d0e001c017802d107e1b5c5b9813b10520bfc08c86c90e392c9613f831d16492f8e264827f063a2f8c3e987cd0d921c344da89a905220bfc3918659015214fc09d86d50d721b0406880f90d6211bc0058bf90132025c08c4be38992)) (q (ReplayFast.packedGroup 6 0x14cc2d98833002619a401f421984fe0862133c82316e6228a123c8af16e624ea03ac82916e620fa026c89b007f2dcc47e401390662dcc49b40078016001c4a888bf129e004c01f86588027248c0058013127a117c59c88be802722fc15b892310fa210c2648b3516461ef45178707009a195c50a80750626004a03ac27f05220bfc17e80c503022e72026c8bf007f0d74009c9010cd216cc4a6400784fe002c00380130cb20d941b1835d007e217c41588bd118e22e422f84eb009a0ae4550403f8cb20d741b183650caa00fc15a8075125a200c438883d1256248447d8a4b0cd22c543de87c5125228bc34685f102c201644ba844709da15a203ac65905ea099c4a284ff09f609aa01fc65906ba091c32c803f09d613fc27d8809108221e44a282b71646288c54b403f8cb20d741b1836504fe00fc4a28853111a013622f875e807f2c8c22587c50d1a2c1a009c5370a7e14f4404884110f222f44a38921128a004c58a8b23166a00fc3e2836306ba016434686a311fe2e6436f8669034a250c2238572800f002c02680070cb20d7403a8b6d119101d632c835d00ea091c32c835d09fe13ec3c3826b81960ad432c836306ca09fc52587bd0f8a28bc34689ab05262c1c34d807714d101d632c835d00ea091e496826b1255086618d8ae480eb19641ae84ff0f0e19641ae836306ca195415b8b1516461ef43e28a2f0d1a26ac583824710ae20d4334884f0bde211a003c4e904fe14cc29f853d000e217c3f7882b118e22e426f84e10262086444a82b91496032c3de8a2f0e0e0a4418c8b9900b201d432b42198a7222ec299869880eb0c1417f821904862e644b640078a7a14fc00382b500ea24b4438883d125620c45914475880a25d203ac2b50aca032c03a8097111a046c5148b2280eb0ad429e853f0a6613a4264827f0026259440e885309c204c403a8657012a242433489610be625b45cc83190fc62d4a03ac01310a6207427d84ff056a158c29e865300b211d45cc866906322d4c4b0870f0e121c4413187ab136a289c5788610800f14e429984e9000e227c03a891e8feb1bec105469982062c12003c5390a6613a434c8bd9000d1a66456893900eb040c58284de800f13ec27f85390a7a14fc264827f056e2c5459187bd145e1c1c4d58b990d3a1b4403a803f000e04ec17f831310c901d61ad835d00b220d44148bcb107d004e29e853f0d360d8c009403f856e2c8c3de8a2f13561a6401f404d899209fc005804d00ea19641b2836306ba1fd4464885f0fde20ac46388b9116a0ae452580cb0cd21ef43e288c5145e1a342cf82910ad20c6422347f58cb20d741b18365056a099c496880310e220f449588fb14962c5433487bd0f8a24a4517868d02c21fd2133c2b50cb20d741b183650caa09fc065872d04ce259440e8853121219a44b085f100b20bc43fc831903922d4c4e7870908c620944da82010606014409d47f990a6207415a80cb0e5a042c3fc87850eb21c344358ba5838e0a4a133c2b501961cb4525869b0f8a1a341fb407584fe01d4464885f0fde20ac46388b90572292c06587bd0f8626fc51787ab08fe167c1488313063222d433488c504ce29964cf88c084cf14f429f83630ca60164354844712ea1c0c20182670c2101d629e853f056a01d44968871107a24ac525883190ee09ae47d86690b6624a20b0c27f0636299203ac2b50992032c39681610cae004c4b28095121219a403a8960812b09fc04a407589920ad4065872d04d6004e06582b50a7a14fc13f8a4b0d361ef403a8a2f00260a4a396c09d0132025c2b9811b0d921e120b0c36301960ad429e853f04fe1a6c40e885300b205843ac870d14ae2ec414941618a7a14fc1b1869b10a61d5c36080cb056a14e4396831b033e167c0b087111062289c08a472d8a6614fc29e83630d362074429853912721e1406582b50e5a1b1c06582b502161efc0788bdf022d1efe26384a48e5b09fc4df8a2f175e2d4c14981c70e591a6e06582b504fe292c58a87bd0f8a26fc5178a2713560a4c0e3869b005e00b408b404d8016013446488c711721efc32c835d16db22d43348a63918a2a0446147bf912a20ac3f7885f04fe14fc29e88b7077a195c2d888c50cd222d44168313076218a43de89bf145e1c1c531859f05fa06ec10b824300b50ef61ad835d116a0b3c5d2404d8016013432c835d077a24b449588fb0cd224a42d8890c877b1efc44683bd160d1efe32c835d08961e1e4b289090cd22584540895c889719641ae836306ca0adc58a8b3516461ef43e28a2f0d1a26ac123856d0ad2215c41a81a50cd21b74427844b12e9013602681e7972224aa026c00b009a195c0f3809d013222342b983bd8f7e2c8a026c35d009a2db404e80990f0d079e13f81e70e1a0ef418d80cd179e167a1dec1e714462c8c456870d0a7214cc13f8bbd06260abc55283bd05212ef60f38a23164625945cbc9090cd226e44b041e78a7214cc13f871d03ce0c6c59a82ff115a24e40988103171f139c582c4ab04bf10dc02141e78f0a1cac38e853d0a7e132413f8b0506260abc1c282ff04be079c429896d05e204ec5de89cd175d079e59187bd145e079c5524b058a7a14fc264886512ca214c484891b0cd225842f9844d0d522c12432c2b716461ef451789ab007e0bce2db8838807f0adc179803e809b) (ReplayFast.packedGroup 6 0xad432c865508e203dc54085f104ce1b243868001077a16d443643bd856a264c0e38b53063a09fc148836306ca2fec02c844705ea2b1c2808b450e3d099e1b1836504fe0ad45fd831d0f0a1f4c58384dd0c7a1aa44ee85010ba61c4434e8a27000103de48c85af12a9038e003800b01ee232433288b506ba038c45c82670a6614e445d80950f2a225204ac2b10129038e00380f711920bbc1de85330a6e14e445e88bb0a2a12bc4c784e1090e063405d801301c6052a1dec0f70016001c46482678cca2dea07bc007001603dc133892d077a242c1ae82af012a22bc2d08a6e89db117424b426784fe199433082670b7213b41ae8313055e09941c2872b0e521c343838291154a2d4c17f86590cae28540a881c7030214dc2f985ed108221e4563896c89db23ec47f8537106a21a413f865906ca0d8c41d426784ce13b2347c103096e2ae2225c96d0d462e6436f844a89db132413f868f09da14cc29f85390d7a0d7418982af04ca195c1c285f30bda1cac394870d0e0e2d4c1488aa505fe0bf40548151038e265235ecba9113513b632c865506ba2eea0d2c44d0ae213b40d2468f920e22ac1ae86590e4614cc323c795126d099e15a8267056a191c32b85ef0db20254492464786ba1b62133c929120e0d7404a40f781ee099c4a385370c8e29bc4854647800e03dc13383bd001510ae3708780877b19bc21542f5856a05845a9897484cf0bd41de835d0cb214cc29b8266877b002c00386650cc216e447f8537077916e64a18a7d120d0bd60058007056a198433285b904fe196432b8a150a6e14fc420887911fe250c189864705ea17cc39586a30e1a1b5c0b08291018204ea2dcc6610cca0d7436c890681ef001c00580f70b721964391853312761a3c5b988ae8d1f196429f8a150cae224442b84c904fe0ad434789630cde242c189864705ea1cac394870d0e0e05841488bf705f91a3e2f6895e8b7303dc00382ef0b72145455586590e4614cc5d384e1090e004c07180d9010e052a2dcc5150016001c332810b0b7219643918533077e23f22dcc51505ea19640988a6081ef001c07b800a8b4314cc29c85a0863309fc18c8bea8857258c2da891c81ef0d7421580f70a6614e40268665115e16863ca893a88570d7408580f70a6614e4215890b11fa14541df442b8cca0b444f0893a877f2acc00984e081ef03dc485866117650ef6540890481ef19bc33289631502257a003c00b000e18dc33a837901ee231c1de82ad056a0efc4958b75129e13f426e87d70d1a1f344da87d30e1a1d6418e827f0856196432b82ff05fa285429f824316f910ae456888d10a620744a7827f06ca0d8c584884507ee0a5423c8bb100b10efe07b88c7000e002c31b8675077a0ad44a78379063a07c41df880108550efe07b88c7000e002c31b8675077a253c15a81f106f20c741df842b89ba1f4c3e687d70e1a26d4346865906c60d9432a888d10a609fc42283f70ada0a5402c86a9038e072437d86db034a053c1818b2b04150efe07b800b000e18dc33a88c7077a0ad445682ad09d22ac449c894f0a0614040f8865906c60d9432a8471111a214c40e8379063a09fc2dc8a1f0e1a1f7435b897503920a545f28bda877b253c463831d04fe0ef41df892b0e8213f426e87cd136a0bfc17e86570b4219621dec88d10a620744a788c706f20c7413f875f128a200429b871309ba0d941b187d30f9a1f5c38686e10d1a264c1488b53038e301c422417d8cfe016207bcb770016001c31b867506f20c7413f817d056e0ae442f882b112a03dc45c84fd09ba1f4c3e687d70e1a26d4346842b0a6e22f41de865705fe0bf42d0c2430dc503de0be800b000e18dc33a8379056e2f4c15c882b10be0ab418e80f709ba1f4c3e687d70e1a26d4346842b8cb20d8c1b2827f07ee15b442280590d520a5437286db034a01440a78bbf060503de32c836306ca0d6c32a8471112a20ac42f85010a062d5445d8be70fa61f5c3ee868d01ed05f6003817d0856168445e442b90561fbc42f84c90f26196450a853f0c522c9418e87bd13d6137431e850115e905f6003817d08560efc3898b5f124105f627e817c877f2c3c39783be8857001c35e85370ebe1a3c314880910f210aa3afc471077e2c9423883bf17c51af62388659077e1684347469b88ba125c1e4891a8d330334544403f89e200fa323c35d0b670c4c57f44ed889a2a9c0ad8570800f001c5bb40758232030407c403f82661362003c00b000e19641ae8787007e001c32c835d001601d445a8669165e2312225c44715590c165e5882884d7069435186de80eb001c03a86588027059405c80e8800f001c00585330a6e004c4638965128a1454270813104d6195c0f882f5121219a432342f584fe0c4c57f82ff0e0e1ca2135c35d172d004e009803f96b22322009c013057218a43de87070a6e14cc003827f001600fc45e851509c204c445b82f505fe0c4c13542f586ba09ae45a86690b62231201fc013057218a43de853d0a7e14dc0038471001601d401f884110f221dc135403f8e0e14cc13f851509c204c417f83130b6600fa03ac075001509ae47f86690b66250a123c6bd01f101d62d9835d007f16dc47c86691231004e29c8533000e091c00585390a6627ec009885b16e621d2009c5390a6601d415b8b230a7214f429f847110ee))) (q (q (ReplayFast.packedGroup 6 0x19bc46687a70a6614dc29c88d511a6047c4fe87d90d2a1ce435e411f89d213f446884af1566263c1df811f0c651e9e3378b7e8e730aec42443218a060c8431f43b7876e1ce43504793800e1e1e45888dd0b6a233a3afc78512fa183c34e472f863e1cb62e9863c8e3f173c31e46ff800e002c4708563119e198446e86e38b6a22c235ec795112d191e14382fe87130aec0d183888b73004c2454563800e1e9a1f0ca3309b9044e098830281c70f041f040078016001c07181130cde24041ae855b0cad0c1613f84e9099a2acc17f80bf17fd098e386829084030d941b186a90e9e14142838b270ba6098c2da844f0c21076e3528701063a09fc1824157863a1bc43ec865509ba18f42f885050a0e174c593411381c6253445f85b5122503de50a8657038e0604121896d0bda1fd2071c00704fe002c0718637063a03dc42f882b02ae22e427e84dd0fa61f343eb87590d921c344da868d02261c4c17f82fd0cb2285432b8181048614cc4b682f1117a04c445c84e109ce1024298814d175e04ea089c27f06ca0d8c1ae88b50cde23145cd85330a6e14e445d8795112a032c089829082af03dc07180070016055c38988bd14ca231433788b50cb21c8c29988bb13f6042c158846f077e1ca42748bb482af03dc003800b06ba22d433782d114c614e44f088ba81ef038c003800b01ee055c389831d04021964299853f0a7a14e40ed84fd09ba195c2dc8563089709fc3e689b505fa090c17f87d30e1a099c351896d0dae2f1c23188250276071c5e041db83b6080618e827f0cb2080427e81a505eb25a426e4201856a0bd413f8bfb0e26200c41e8bf882af0c7413f836506c60d740ab88fb0ff621a441a84fd09ba1f4c3eb87590e1a1a340d2889b07ee01645db88450a6614e45d441a5856a28320abc66f02ae14cc29c81a508962fb42b182010b7320a43ca883e8ac7216c3ca8874840314cc29b85390b7209fc18e84dd0fa61c3413387cd136a1d6429e836500b20bc42b180c5019a04ec181864704022094358464784fe137418e8365019a14f41b186a30dbe1f4c38682670fae1a341ae8b168b73191c455456384ce2eda225c4fd17d9069618e827f056a0bd40d2883d09fa032c26e83d992d20a4217ac87109fa032c39641a584fe0ad45fd8537063a0bd426e87d30faa1f34386879b136a099c4c9829116a6069217ac27f056a2fec329853d0a0213f42b1880305ea24a20abc5b902ae0f643eb868d0e3e0f643eb868d0caa1f4c386835d06c60d942258319108a13f449485ef1249112e1ec87d70d1a1bfc32a827f063a1f4c38682670d7a2be422580cd179d112e32a827f063a1c34133835d06c60d9439786e308962462397c60f16411af628186bc82af0f643eb868d0dfe1f4c3868b5302ae1c7e41e884f09fa2a9c41c46ff90e213f43c34157863a09fc38682910dfe140c066815712522434226856e8dff195413f831d0e1a099c1ae836306ca1af442246e38be2246235ec50109fa2c9c2f8892887b30c7426e8aef07b116e61b18365063a09fc15a8bfb0b721f4c3e687d70e1a26d4370868d04ce264c1488b530caa071c06580c110e220f44948a810be201645938ac709ee30122dcc27f056a2fec18e84dd07b318f428084fd100621c441e89290ba6286c593430593260f6439740f781c60c74003827f08e203dc18285330a6e14fc29c85b90d7a1b8c5928bf50fa61f3438689b505222a6c17f46e3855e013235ec537056a2fd413f82b517f614dc18e87d30fb21c3434a826708de21a441a8bf88b730d7447e898f020a1e7a2d0c4bd09530b5c3194305860a19621f0c467092d0c161ae8903029f287448240f7800e038c00580f7029e16e4411414f829e14e45d384a884cf007c0108294829f14fc29b866f063a09fc15a8bfb029e099c55a87d30f9a1c344da829113262d4c17f82fd0182071c09d86d70dfe195c2f985ed0415099e15a827f17f60c74168826709ba1f4c3ea87cd0e1a1e6c4da89a90522264c5a980c1038e168429c85370dc60f82133c65304fe0ad45fd810b0a7214f4299831d09d214042b28563137a099c17a83bf107d0bd602c8b2705ea098c2e9870f0f561842133c3bf10e9069606081c707c1053e29c86bc81ef002c00380e301ee099c32c835b029e00cc0178841060a13bc41f84dd08ca1f4c3ee849e829f1c7c32a85f10cb20d8c1b28a81000e038c07b800b04ce0de418e875f0fa61f343eb870d136a1a340d2878700b21bec2b6814f04d51e1e04e80990add06963af87d70d1a0d8c1b284ef10f21a8c48886df03491d7e17784dd15de1eb428084ef0ba6202443c8b268e3f002c00380e301ee099c33788ab097a111e174863284cf19bc38f84710cb2195454085f104ce210441c84ef077b2a9c55d84dc84cf0d8c1b2827f056a2fec13386c90e1a00045a98447077a13bc3a0c4dd157615a21dec8790779099e3e9826709de137238fc27f056a2fec18e884f103222244a184ef0e2613741b283630fa61f343eb870d0dc21a34148899316a603040e38c0481ef001c00580f70e3d111e04e8446829f014413f8157029e0a54397c303038e082a38fc2d10cde1c7c5408633097a22a238fc8ab0dcb12f431940f7800e038c005866f099203da371c9e110e91af649b85b985a2278207bc0f7109e16862da883881ef) (ReplayFast.packedGroup 6 0xbfc358871c80ef01ec03b807d0a862f0a026c11f03da013208fc27f135228bc4358729023d07b64cf8880809b0c7413f8561142a01340f5c7d30f9a1f6438689b50d2a264c5a982fd05fe1f8c32b811f038e06042f6820b0e02219403f404d863a137460085410fe220f4182883e805b055c0888561009a12fc25c802d056a16d444e402d84fe0c740278627003a076c0f481eb0e221bc451387d9069e00bc01688290196045a0f5c36306ca0c7413f81a50b3e264c1488b531052071c062811d069e012c02d41e98a8e16d44d841db8b6a2432026c11102ae01342b081db03d61f4c3ea87ab06ba219443b81ed0ba6174413f831d0e1a099c15a85330402151c0f4420186ba1fe43048b7111f907b613f831d0e1a099c3ac865306c60d940f6868b04021aa43a7849308be113c1fe847689270d941b180030efe09fc5b3854a889f16d422741db8ca60d741b1831d04fe21ac432887703d61f4c3ea87cd0e1a1eac4da859f13260a445a981c7018a124c26a8bad0ba2171c593854303b513563ac836306ca1a2c02d449384fe0c743868291018a167c2828ba117ad07ae18e863d0b8e278c03ac35d1209013617d811106ba0d8c1b281570a660c7413f856110ca21dc2f884930fa61c344c98291017e20ec26a85430a821aa435186db0d86013457381a903d601d2026c609009901d6364807489ab278c47f449386ba17c443b886510d614cc18e827f0ac2137431e872f09d217442e38319029a08640af815b0e121c4451384d5134e124c24381150ff203642b5879e8ff3226c304c671163d17c64f188fa89ab24d4559898f016e2dcc074431993be150c59341578222213c40c888902ae0c6425f84b9115624a415a85f08633222440c884f09aa0c642f8c31d04fe17c43e987cd0e1a26d44c9829105fa0bfc32b8a15038e03140c082430eae2e8434145f1863a137431e85050a0e26dc35287a10baa09fc1bb870d17420a440628bd686ef1c741bb44d59252135415782b5120e22ac2b5c67116391356494831d04fe15842b587d30f9a1c344da829105fe02fc41d894309aa1ac22b5c9291112206418e84dd18021504182893682af22244278111063a09fc2b0836506c60d743fc84bf097212cc4558929126e24640d280cb0a8e212438886a90fa6289c36d84dd0e8a141c0d44111822212fc25c84b30be2196413f831d009e15ac15a88290fd6055c44f456b84fe0c740278a6f0c4e007430487d30e1a15ac0d2882902af055c450456b906623ea027c09910b621c42b5886c803b007c00e804f13522f843f5476982321b3c3b445f1863a09fc4558929126e24640d280cb08ba1c24388870b13a2125c1e9847a8223196443082fb06c60d94537831d04fe219443588770c121f4c3e6870d136a1b844c9829116a6195454081c70be225b437d820b060605440548975158e19fc27b8b4b022121de4f188688c130c74304863c90d7278c3fd486593c620d2304c6090ca921863fc865886330abc18c47f986ba0c664f18906821f03dc005810f06311d963b2844b0cad1d9626e872f0a0e14143b2456b819606942b587448fe315142a184dd0e5e13dc27c876592ea1fe235ec7e3178516f618e827f136a0bfc3f18a1503022ee20f4cb2703d21bfa0f6c1ed0c21043e4dc831d04fe15844b0884f1032222415b8b23162a1ef44f58a2f0e0e137431e8219080a1a943d085d5021e0dde17e85bd0cad043e3de89eb09ba0c7431e8405145e0adc10c870706ca2c9c2a18ba3021d0c6607b89b906ed055e0ab845d0caa17c418c834f018a1f4c356876486ef0c744b0884f1032222415b8b23162a1ef44f58a2f09ba18f432c86550432101459386a50bf22fc21a7c4dd0e5e047218cc27f0632281c08ec5070a0a2c9a07bc00b05de1af407b88c910c21fc43318a630a66047425988bb0a8222f43ef834e823b14cc331827f05de21ac45a886506ee22f42a088bb023a22e422f89af11760c4c13f829101962e3444a486b8cc6265a2b1c2b114190dde156863084c3117445c40f78d7a09fc00585631066098442b889112c6242c1ae8313055e03da130c53304fe0bbc331826110d612fc25c84b3069e21dc47e891f11420c4c157811f146a06921a7c50f0c9219341bb8233069e059c0b684e30b2610bc22c411d8cc6147c3d6898f135604742c8411f86ba047a4d5c6630a3e1eb44c78591016e05ac074499586ba267a43bc27f0a92151c2a088ff108221e41ae8313055e047c39587290e1a1c1c552829116a60bfc3f18657038e05444b685ed158d098613f8561109e20644448907062621ac25f84b9096622ac4948937034a1504130486b8cc618b2432c50f0b221924326816d04660d3a41dc50b090d07760ee854a8db317d432b45639076158c53786d89093117413f86b0908b1494326483b8d7a002c419c67113811af635e8831918a2cbc46340f781ee047a3fcc96d00b228423fac0cb0e891f8e1b18a108bc7178c4f447a7913e12360d882cf0735020604087a68143009c01588050a3e1232040c0a1014a02042cb47ad8a3e121a3d3c0a1014a16523c9c51f0c991ce6019802f09351bfe13f831b17811af64dc8b5b12c1158e5378906877f0adc157890881ef1cac394870d0e0e2d4c55282ff01ee0bf208fc31316ad002e00580071162235c37f85630f26)) (q (ReplayFast.packedGroup 6 0x3041418290810319bc4e0407b890e12240ba8a0880ef01dc016800b00f60204177863706a219cc1ad80a1103e02bc45681b1059e00d41cf822d06ae05c409480fb006d02be446881d063a0d741b2827f0ac20ad40ab80cb034a1c2438886f1136a289c3ec84dd0c7a13cc2828507123600f43a2811703521b6c36e86d112ea02bc2944157856a2234429881d063a09fc2b0892b095a246c49c803d02ae1f4c3e6870d0e86264c5a9829102c2071c05f80c1068e2514285848b075a05f41ed868b00b22c9c33f83f508ce1a9a0bec3c1078a05f20abc03d056a2234429881d063a0d741b1836504fe137431e840502ae1c2438889b50e16289c0f687450232031c1a384050a12277c3b9821b0da202bc18141ed82b606a436d86dd0d521ccc2a383c515c614220abc31d0c7a137415a816104cd028659180a117460c6c25d8b9081430c7413f82b70ac2013c0ab4081805a002c17780770c6e01ec1a8867301020d6c0f680a1042e22b2050c5b7014107b6016800b05de01dc31b807b06a219cc18e835d06c60d9413f8561056a07b402780cb034a214c44687090e221bc43858a270fb2137427484f30a0e246c4a28745032a06a42c886db0a6615343548939078a13b20f6c1ed06090d262a18a48868f11944d341ed801601dc2b0815683d712942538553008502ce1d6859c80f70d741ad802d001601ec05989090ce607b2059c35d06b600b400585b711f219cc059407b80f601dc18e827f056a013c0d281eb12350c661dd859c80f701dc016800b00f60d742b08319121223ec25d815711350c661ad867306321e9c0f684bb063716dc44e43198ac2055c182ca991235099e5a9888d10a620742028b271702255a0abc2b5063a09fc5918b150f7a27ac51784dd0c7a099c0b084050b6e21b441c8915164e0c64524407b86ba01ec0ab890880f700b4005867306b601ec05985b703db123445640b3891a227203dc97b056a01ec37887c7016618a449540b3801600b4339807b0e1209fc05989a683d71bc43e38b23153102ce03b86f10fb213742748487090a0eb405f80770de21f6426e84e90f8e1c44513870f0d0a0ad41ae8365001615840f581ed091e02ca123c4530d9502ce01e82b50e8a045c0ad81a90166091c36d41ed807a0ad45918745022e24e40ca84950c56165a0f5c629123507a625381e7887a010a050c91b0b5a245203dc00b005a0ad403b831d06b609fc14880bf03ce19cc04084870a42147452880a100d501de1ae802d001601dc336807b161504be25c899680f70d7413f812f062201ec4cc84bf096607a444d88fd034a11744d741e98cda270203dc66d06ba01ea097c66d03d101ee4cc84b9171501de016800b00ee01ec5b2835d025e24241a4888f103e1e9209ac4410c2d04be15b827f06222c8c3de8a2f052204bc06280cb0f761c2c1ae813510d220d4481889b096a23e447e845d07922e04356849a826b176415b827f06222c8c3de8a2f0522031459a828f038e26a44df8b150cce0d8c1b283470c9213a4287860315861f843f3880b026a150c02d412f86ba04bc0f641db8a861952097c51f0a46143c301880513aa23ea03dc1eb16c901de1ae802d001601ec03b881f111e2594484866703b607aa03bc35d06b609fc17782b700ee0c44027812f1126242c4578673042f06c4167839f045a0d5c0b887b8840311542cb412f8cce020413f82b70622013c1ae81ed0a46055c4ea8025004e1fb40d882cf025d07b62ec810f8cce192203bc2b706ba0d6c13f8077009e07ac0874077856e0d741b2835b04fe158418d81eb10ae208408780cb16461ef43e289bf145e289c14981c700ee13a40f6407781960ec452c89d9104a01da0f6c35b06ba043c065890b0ce625640f686550a6616440ca885483db17d44af41eb8cce07a62ec864a823f117c26c407b86ba00b403d881f111e259449589ed121103a605b80e880f70d74016800b023e14cc03d892d10e6201447d89b30f49028613b839d0b12188203dc53306ba01ec5ac86670a3e0284040858d08aa27540abc5b711f1047e1ae835b005a002c08f892d10e6201447d86670bb2055c0edc34713aa2b0c22a8597072628120abc6670ca22b0c13b839d0b121a4a08fc02d00162d6408ec6670a3e04462ec8648821f242c4578673091901ee03d8b5881ef09dc30e407b8cce1e4a03bc6bf0dba03e40d48114805b002c07b801d118a00b4532404f8196292c4c38290809b06ec10b820a805b231441587ef10be0c7413f835d116a20c44f184bf097212cc44a88b9117622dc065845d005a194c2a3834f0fa61f543ac870d0f56296423d8295023a174c10e83d70c2100b622e827f14362f141a7401d81ee09fc0058561021e189c0888157005a013425f84b90966013c3f582b50039013e13f831d009e01dc15a8829113e22840f485490a821d9203bc27f063a013c0ed81e900ee1f4c3e6870d136a069417f8657105222840c08541089501de18e827f09ba08042798709034a20a445085490d79013617d81ed009a047c18e827f00ee07ac026811f04021c2403d420189ba141c39785050d4a1c0418e863d0b8e13cc13f89b50b7a0bf43f18009041501ee02684dd0a0e1cbc08f85050d0e1dec18e84f300ee09fc2b0829108e601ec5e686bd0a960bfc019802f0e3a1f7424d407b8302) (ReplayFast.packedGroup 6 0x17602e846c8fe301743f847e780ba1f9a222c05d0889005602e80148637017418d45e380ba178a03dc05d00f51ed602e87b48f5701743d5401780ba005a293c05d0a4d1dfe02e877e8ef701743bd476580ba1d923aec05d0eb91d0e02e87428e5f0174397472d80ba1cb237bc05d0ded010602e804080d70174035432f84460cba51ac45d166d28ce02e85170a2601aa169c2d316a928b615880a08d0b19fc4ba82810d091fbe02e87ee8c2b05d41aa46138c261852514c1690319288602e851d0a4201aa4fcc173053918d6173866f0c6906360c689f8943f05ac0d94a1b83621652508c00b119528060ef8a00941b12cc2514a098bea236a0c1c5490cb2060c24f49fb978a18ea032c0650a6127e605d814a93db017400b803693d32b7c49184f312790ec60d183b114ad27760ef82a284af032c158825693ab05c41ac49cf85aa07824e6c2590f4d272e08384a48f4f01743d34077851601da00ec1e3003904a622f8128800f0a2c003407783c601da1a3c033068d04a613f8128805b0a2c016452984fe14a2135c09904d5270e4088b4e8c130ac43044685855e1a12227c2cd089d1eb625687ac937b017400b87529373017400b879e821302ec08449b780ba29024dac92d038624ea4d9c3350c9926b60e280b2935714dc2778568933f0a3c14b828301a1261e27e89ca87eb0c741fa42df85be0a7a4bdc2c7053525e618e863c92e712f4449c2eb0c65223e19d864e84770e1c1c5823b04d11c9629c845d09fa1c9424b488b843e088c1c54887880a0ffc2b948838a7a2f7243fc53f10ef0d8432c48738eb21a4a0bdc2b102f521be0ad838690d71964432c18309311c96392876290c30ca442ac5070c7d0ece28283b308ed21260658296906f10b45d548318e1626b2413c35f1489207e518881b80961a4a3b9c3170c79159e14f80b70ee5013e15c804f0196159a0ccc1990ad9205e3348a4e8ddf087c1c2412782920c32052c12701dd028e27b863a810b0b34152405d8dde017443740838b8e209a02ec883111602940518083010a017443f866d14f1204e279863a80bb017404283f1110e220c54985f514861952012c025070d203e0a484e490170a045d24805858a0a723fec2790c311fe616a862e80330a9c00c82a48fe30a6c3f7c337067201aa3f6c9550b622452236c41702ea01aa235c46b08d91f9e22285250ef61d94307c33d0c95136e26d84d702fe055441b44458c9a192419f876482b3183c2b4856d088a05644bb47e18cd209e431047df8a160d3a3e8ca3b0c7e15962b286108f73195c50a805f047a25b23dbc7eb10b61a921a8c35109c10c160d084ff0ad9005600a83048637005418d45e3802a178a03dc01500f51ed600a8ac48f57005440747a7802a2e0a044c0150111027e00a809e810f00540434037802a00da3d2c0150f69022e00a808a8073005401c4793802a1f4201dc0150075149e00a85268eff0054528477b802a2b0a3b9c01515811d9600a89f88ebb00543ef4743802a1e92397c01513a91cb600a89788def005437b406b802a01aa13ec22d04f91c9e28f810e8e43150432a41b582de06d2378c54906c21972097c671025d0bd617a89928213063408446158c2a164a36ec3c90d9b119429a84968d9711942a08a3e8be3151432c45e7904619522dec24d073d018623280608a9710c4021444b8886097430d4257834604520bdc4fd0c12188c52b406386c225da030c5410931017e0bc817b0cb100ae065869280530b3c0818a46804f040c25a8a2c802b00ac0148027002a206c2ec859c8033095c0f0401580be181c00c881f002a0b542254015802a1d4c2d4874a80bf009c00c89c3103d009e03180150f12006440f80270ed6018402f802b005202042ce87fd06b217144b888170ea61f542fa879b1506170432b85e70e4d009e013802905960a7a031c0610056018c01485bc804b27ac3944019802a00642f8874a803300542a5879f00320b34012454b802a1b2c3b582b30a951b2e01380290b4b0b1c14f454b802a009c014854b06220a843b583250f1200642ec85a48a9700ac014854b0b8a167211cc24504711afe0df81b9051d08e611c83848a97005435f80198a96006235fc0150b4a17643e78788884315cc21084508d7b0ebc4b946ad86760a82353c4f30c7d1a4e22f84f308f11a161918b50843b0c8c147821d070919f627e84dc8ca713f451846318dce072a315c325070907260e48bd48c2318a45108386878b151c1e284968c130c9406584fd05221c343e98a308c0717e435445f18b5a204a2f3c1ff0cf9174e195872c8b7b179c2ce45a5805600a42ce45978a0a18ea294c45f0a510cbe3438721065d15ae02184aa8a9716944094529819604a226ac36515d1125615c804e8927151c50d448d8a6a2a9a227c1df06de0aa2012c025005209e40fe444b80c2009401481f903fa093413e441585d618c21fac7b705210f3625f863286cf11741b38a3e8783068c52c83b18d9a15b21a8c43909c90d3e256848681cb039414e434787960f344b7431b86960d340354305867a0cfc293806b082a1922133c35b061108a622f899c844f1174065875d08f5085e1848227061d07b611f81bd041105f6184830d04a608a20abc2cb054502be0198975015d04a618e84f3022f0a444e68478815f10a40c2896c8143))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c46c8609114d098e55c8c3b0ca9025604a82eb115d059615880cb04c6087a075c0b9053a0a7c5788c28817302e40b280ea989b12dc4494c4b8c46260e4c1829c8c1309fc3044b139626234a624c04b02f5311e20b840f0c4131160b384e09887041400c4b95972a11da620c8e9003623b261fc8fd0036240257dcafb129530f63308a970dee177a1b3c53906cd30ee2f7896298732544457890b11c22d9404a4c378a1612e42424b1b897e2c6a130c261117528a651484a496a32db42fa8b50981b303432a4c35985e2a0a514c4a304be28a2619c5f5126930c62fa8916985f17d44934a2989be28a42734b6796ce24e2616c43b07e130ae4a581a3115116960e885a4985308c4613c16700d51f2e47788f311e2171c3e54c2591de21ee2d588e4817702ec43d84e70812138212ec25d1821308e0d7859281fb03f401b4c2182d605b414e4c1f815a034260ec463019d2d2e27381731695094e1298308983709fc4d34c19949e0dac1ce4c178df207b260ac1311629304e1668b9b8f822e6a608c31305660e12607c8ed04fe235a606c90f0a72244a605c09d013215ca5bfcb7f119530260de81d8831b06345824c0785ca06c41d04c05842e2fc2031c35f00c5300e1ba83730ee91d2e00b874a8e9f0c6c32744518e9e114208ac0f10229300629e853f12da25d428183290c7d21be3e386950f7a27ac194886f0c7d2156201863a89230cb442a406390c2018a1d4c42909220ea41e7416382c606ca15ec2bd057e22525dfcbbf11952ffe29c88fc81f703ec01b4bfd97e228cc2dc4bfb863a09fc17e4bf98a92197a5fbc35b16bd2fd65278a6297e328cc2704bed867a1bda5f5c53314392fa61ad8be78cb22d5e55a86d916ad2f9644781d30ded2f8e0a4897f042e0c242738a3313da05d45a5c4090a611dd600b877493db14345a54845896a21122b5c9ed0ad52f86009830e8e3f0cac38f4a6194c22f82032c06900c92f8601b84aa81ef03dc0354bdf84be139c0a4803697bb242419288de97b725644af8b650db12f0e5e188f497b3248c226890c97ab16241ce4bd391b628c4482436791ca23b4473836711dd2f0647a8aad17812afe4af8905129622a446d8abf00ea2bfa1cbc279059a0e5a5e8c45d147d2f3e1928ae0979b0ee45924b01828e1544271455d838624ca0c7c0910ab902de05b80188297063c1a88b01011e052a5c5cb8b12492e465c8893a97172e2c4ac4bcb8a6625aa4cac8f712b2258c4ca890a97930b341cc4bc78c7e2cac4658a3111c52e765958b9d11952f0e5418908976729bc5d94bc194de24225dfca8311992ef6472835d11f12eee2998bb98caa19645dbcbb700e90aa63d389ed05512ede2fa8b7c976b23cc01688dc976302ec01b4bad91ee23b427e88e696fb23bc1ae890296a32df45418b50975723b429c88e8975308b41ab4ba585fa05fc09d420b86060bfc120820a974723a45c884dc973b0c944714b9b859a1e92355c1670d552e5e492891f147e24325c8c93109fa247a05bc0b7006d2e2e27e8948828b05140434b83863a0c0a5bec8fd16f729d4480418f89be063c2724b7791de2ad45baca6f12052db649a894b00ea1c8a0c7c18f02952d9647b835d121501d603a88f096bf195c5adcb5b0bde17b44a94b5b92aa17d44ad4b5985ba0a725abc9350a72252a5a9c6d915692d464768a7511d12d3e47a84dd11bd1d76332875c969714440354b45921e24cc2d38936967324b422e893a966f249c36c8924966b239c01688d0965f0b2414f4b2b863a0c5c4664b258fde0a82591c7710db21d4a584c97f1612137a21cc0170872203a534c8f512ba25944b08a6911bd2c8647785ef11e52c7e00087ea963b23e458bc9030b4e241a58ac27f06260bfa587c8e511de169c479412b82562372585c9050db2240a584c08b16012be6256803a9413282446c403b894a128c082803a95eb257c2fa8958829702e40a54af180ce01a41aa4ae98cb2195c55985ef15692b9646388f5003a237a571c6730c39052e0b2814a95bf23a447788ed003623ca563c00b11ed0dee13f837a825723642d388ce81db04ac096816b01d92b164a488ef120623642d988a695870d0c162829a85b723a422e88e681cb0b6c0724ac192ba1b644ab4ab19562258a55dc2e105352ae649d853912a12ad64a4853912652ace49b853912992ac649d895100362562556c9390a72253a555c64f0c920cd433c4aa192e218ec47d84fd12010eee20683ba953b26f436c877095372564279893e9437019c0348356908b19cc50d47438cd621143a141e7894e079c25242018ce60802136c26d15330dbc1cf4a9786961784325435186a22c0427249db891602fc4ed8290952700e41554a79861e09441554a69863a2b822bcc57d0af21212094c0cb11c604a44854a65864a0e1a531c369061106760ce8a9c94c3041425549b786e226dc162836f13da0a9a117c61f0c2e08bc13d462b814e03e2301c06b0772121223ac5fb0c050d0e1a1834100d5087e192872b0fa618ac1c389711462087c3dc815b08e9294616a8632871322a415f890484cb09941c445df8c9a19242ef831a909b1ef44f5831d04fe213426e4a4f86660cc40354a498c9e291619f833d00d5290e3268649067e178a520c3e312ed1f9e33387e6947716ac48746ef86d20a8a236c2230ddd) (ReplayFast.packedGroup 6 0x28240e1c53909fa117451883c10fa61f5c3ac87dd0d1a2ebc39c81c305d62c1c55747cb89362bd4378c36716b5126e5bd849b0fa61cb453a88d710fa210c40686f10cae2e041af896d0f962544518897110c210144ba85cf12951f2e31381210cae0d6c1b3894d0f96202e16a82a501f60b5415181df054a042438ac30f042e083a24dc49b14ea22fc2d1c5af1225126e3968aa30fba117453a89130792126c07887150b451cb64928c2f15ad067e0cf856c8e2b075c54745bd8c922fb432544458cc2111428c851b148a1d94325457f854a273c15542a985ba19c44f189b7054615fc2de82a88d3700ec299869b1652195234dc08105b700ec29982db11de232c44089ae85b70b6c01d853311022eca16dca2900750486090893912ae202c46f82db155a253c34d872d146d1a6e495845d12ae259427e82c50e2a1a6a16dcbc10243048416d8949126602040c842db810200ec29989f9007614cc503819196b629d2090c03b0a6604845ba88ee824300ec299880b0242232c4d782cb11d2239c47682db187a23dc5d6818f032227fc07881c30e2a1d8a090c80b024128a62998b7e8e2b26fc4f587150f61048601d818f032228a44ff8157059618cc260812103c207445974a299626235a405c80b116e24ac51488f4946f27bc4b04a299272255c299845d13a61a6e3b1869a940f27bc4a649f792a629dc4aa48b7901627dc45b49f993de24da4fbc081179527ce33787f9001526be4f788f28edb005c3b648b79776202e45b880b0e8600ec4d78964935b032c50189ad052926be01d892b11ea09fc49c845d134e1f344ab8853111a20744ae831d0c7a124436c8b810b9e1734593495b8f361aba45bc03b121200ec47a835d1581202e01d892b11ea22dc40544ff819a13fc23c48b792ae22dc55689ee918b033423c48b7929e24e422e840912ca1cb44b0480b80762f0234fc5fb0d3d1fa62b080068f73199c54b877b0bbd1d0e335874313ee1cba241cb070fd1056658381588137026c3dc4395858a0e5200ec28b0039052e241814a87eb09fc1fa47b584fe2e0a21cc43912fd09b6166826c8a770adc405405d84660172204c27f09fa281a175c53b033615b204ac0a9041500ee04a803b096e28a201dc2eb081200ec3328b5b0f6a23bc54189028f6b00ec204866305d619945ad8643187e2a0c620464392b62acc50e4095812a190c27084df17622c12321c03b0812198c17587b50c862b7a3dac2cb0775190e204803b0cc6002c16a83bb898218ca04ac095081200ec32186f70a32074c18c4095881200ec32186f70cc60bac1dd81cf001623bc04a88f28f572404482879591fa14e450e8902881300ec3da851b0dee1eac2f1823107770f442ce42eb80761984175850f150e1924622876485d700ec33082eb0f690d9e33087ab0bb2192437b8231045a16741dd862085d7146428d86f70eca192c116806593e6188201dc36700ca12cc01d412b820a00da04ac5a91165019603282d100ca0b2c032812b11ee24b44a8890b11c22b1c5b28094825701941b384c90f2a0b54508800705d6239a032c3670c5e0194337812b0c6612dc020840912aa24542da8395118110261b3862f00ca19bc0958633096e0104075839583a225ec1ca81fc81d703ac2d785a7118903ae48c85a9116d01961b38633096e04ac075806482570d9c31784090cde2c3c0958b5b005a195c1ad8b9a88130d9c31984b709920ef41758c3911ed0bae17589af11da102445249af89fa2f1c3e987d50f9a1f5c3ec87590f361a3434a838107ee2ee455f853f0bea2efc4d788e302f622624d7c6571506306c1b18869106a11844b68731104a185610383ea877b239c4928c3511f50d9e30a8367077a19c44d243bd877a2d141de899596b629d44a4894d0b4e244a3e5c5a9117d1c5651b8c4a8b3f07444bd446988d229b21dec61513460d9e30a8081138219c4558861513820b44319867101020de43138367123e2e44474893710ea20fc49888d317461f4c3eb801d0e1a1a3426a87e307ee1aa438a84c102160b0c487859f089a09ac2b943678c2a27043388081132a18544e0867101020ef44768bad06ce23ca1dec7cb171625244aa8ab5077a24523e5cb5b0f96169c606499591ae2ca453a47cb94ea253230ac9f90f9623dc4ac890b132a220430a49958f9626543e5890b11ee2384189827f125a24ec22e89f90cda1fe461488c9115e26bc0d24415897e10523e5c9f90f960b2c5058c290c6603ac2c284e0931b0f2c51248818cda282a3e5c9f9099222046148c0f1876226447382db11c6232c19288f311de23c457087d30faa1f343ac879b1062280c2d3898d0f9530ee4408b1d11022bc2614c4bf09512bc65ad8a8282c7164c0b184e2910327e4336860d0ff218bc1568c0f15e223bc40888471102249448188d902ca229a607c91f11d2201c43a883f11fa234c0b288a095e32bc45bbc8f90b5e22d2578caf111ca16bc4594af196a211745958af116ee28245414b7784fe26bc2b14af1912e09fc1ae8af096a324342d788b882cb0d740b24af1912e1fac414885b0d62087a4fccb5116ed216633b8a0a80cb01942704409981e2cac406884310fa240420488d68c2b30ec54146098ce212fc42c4165862e09fc0b2440986ba0592032c4e700ca102430a89f90a610bae47789251292)) (q (ReplayFast.packedGroup 6 0x248c29b892081bb037412944a19246248425089aa9037206c40946bd917e168e2d189488193117c34984770766032406186bc90b317fc1b18656904b19cc6114815984a23d2301ca210c05203e29b891290171a4c2798a728fe30db400b47ed928e150449d47cb8cca26923d3ca4f06da0e723d2c92b09e625123cfc4c30b211e4e52f82a48f1301645fc896c8efb12b4251477585922d520acc77102b119fe22f89fa88f719fc41283a308f51dc632a82490cb10b961728a168a4b0cf42f18525067e19323b6c2cb05391cee28286ed8b9a18ea34dc3fd08ed136e1b482aa892f1bb4005446788ca150426d8497074e0fb216dc2b3043d005e4de876d002e16ac3ba40398cda271a00bc01705aa0b6a00bc01700710c6623387b085c70b8c3478b5503120c622fbc93f0b4e24422cac8bd036716d4488416f8b1a16540b781b282bb0f9c2fb85be815727ac4df845f0d4e18ec23b822302ba100c34e868700ae1aec39d80ab0d36033c14687b08d37003c1da40ab937e117c23b83af0d36033c05587b08d3726fc5d7869b0cf51dae2a089ee8ebb12e441d47538a6e251a3a5c93108ba248a39cca5f0e290a4e39c8293123d1ce61498acc8e5b242c27988fa84f7024413d4719842e275418446f7895e29420f4c4af03d2263a1e3c1d300d50f0e1e183c712dd067e278819e8de30e8c1e746d393d2251c4a884eb12590cf63258649067a1dea34dc2810f610a4e22f845d125d030615c828301820a4a1fac8f507ea237a2f5cb310ca916f62d588f88b2f17342e786a0858322d4160889a8aff17442cb44ed8bba186a20fc13b03760c0a112c1d10b39083e112820e82ef00bc557410d89fa11743de87bb0f8a288c4df870b0d1a25f454484ed173e1ce42b4856d083e04320b6c399073e293c1a1823302da0d5a086c177021a09aa2bac4fd178d15ae4a485ab122512865ec892888932c0c3f644459292248c4898bd11261048e1ce81230731100622288ee87fb10041fe856884e709cc57941cd84ea07340fe444591b20c744ac443987362ea41cf41b7855e22520b5c1b702d605bc24344159466122a18ccc21036d0aa633289f4854f293c1cd422f9862245204fc66d082900ee04480370a9a00ec2a68a0d09662f7c25240378112189c154809f010200da115c109061d058e1168620814b19b458d40878cda1fe2033c275086900de04f80890fce19b43fc8a0b0c5a18bc043854f0aa215d416d8373006e019c36980a480cf00dc0a48067101d021e044809f0cda1fe458d87e7010e0a9c0488453045e10ec0b1850d0a2227b43bf862104560c62153c089013e1f9c04382a708230d6c1b9801715390b6e3b689bd0b5e1d2a04fc0890c4e027c154c8b700760b6c2a7855105521a6a04fcbcb013d019e1f8821700cd0d9e02081fc813f2fdc044809f054f2f8c01b4253806e0d6c5914037806e2a4a075c05f070d021e1ba8be3010d019e0338358813f198c2878a870b7a26cc19f8a450822102c2c9858d160212fc0d940898112020404f80ea849f30bc49240a58292005c05e812102e202920f9c815109622144bb41df85ce268204fc08906d20b4404f87c1006e291a0c8c26f03be07ea044c089177600ea090c253061903be3108617049e09ea044c09f01de02241658105988600e2044c12101121114077810516a22492082c0ef013e06443cf836702090646077809f054e07cc3b58191020b05240828b8e83e7027c21c894912962fac530825f03e61df221cc127114e22742d78894854f027c57a8789020a0a9c52f857e824f13f409343678ab2155c4dc82a70f3d06462ac855708920a9c3b54121813e03bc0904127989228c2077c09f01120d9c16a81270072052408287c1017a0dd40c884390aae2d2a044c08901d72f2c01d40bb81d6255446085b51229022604f856b096e02ec33b80890292041405e87f900320b2c250817301dd15ae04f817d83ce04143c9412786e6277205dc0bb02fa027c25b80890942146428d86f707a229142f18127044a1672250c14912fe203c2ab84a107e202f403380ee8117073c2ce40898ee21d4c0458089010e2fac2b540bb82fa027c3c981490176155c2ac801714a20a9e0a48121020a0dcc05e830902e203ba05dc4a3094a02ec21b84e6832304141b983750f4e0a9a090c10305ae006201cc03700720a9a04fc191013e1d745c88627024202042f543d987b218fa2f5c9310eba24ec41f887506f20bbc49b89350b8e1a243ea879b0bd62a0457482410a7e14f434845fd87522892260ca9f122d064604f8081032227dc4a441918322027c3ae894b0c4e04841b482d1148e28742998be3006d126e0e88aba878328744af42eb95f625320bdc45d0e31027e0bd83c10c4e0484165863309820b2c04f81d101f6006204fc2eb0bb62cbc2ce80d70826027c58443c18c4e04840bd817d10b10bae17180e18fde1fc414e81d301c201aa0bec33b05960a6c5f285e3028605f20bdc2eb11a623f4499862702420f04619893b123e24c45c88a310fa61d640bd88a10caa195c299835b17c60b5c3d243c185d6189c0908933126a0d9c49b86d906b6202c2d488ba85d71cb417588d91292240c22e83c10de225645c58a310f9a20c4391824903850f0653a894885d7126c2ad849b05d617d448242eb8e5a126c3e585fd0bfe) (ReplayFast.packedGroup 6 0x2e9c2ea820706ee11a435840a5856227ac31b84710cfa029426680871149133604f803b0da502961578379051606dc05288be80f327ac518870706ba0dec0aa8971080a2fec13f83df004e28bc18e857f003e02a435286a10d3a1ba438086b90da201e455282b105e6034203cc1bb039628c40aa828b05de078c5da8bcf009a01e42f9813b099a196a2bfc291052a0abc01081bb07db1a941f64027804e21a41ae807100de01b40248045008e07cc36c89c28ac718d41738279097a0d9a013c02710e20f3444689eb0ac6222418e8ae11109158e337812f0ff2001a0a5c0bf052a07140a5859c879b21b4038806f00da012402280470b56270a013c9eb09ba28bc27e887d004e22341e680cb10b612fc4cc889300590f3618e827f05220ab42b183cd10b5158e18e827f056a158c42f82d710d1009e279887909fa21f418e827f092a216c4e9845d004e21d2179c4730f61058615a831d014205841798bd6883b0b2405c44119612219c272428d851a29fa073c0e70bc50fb637481ca876f036424443b595d6247a08cc1a3057604621d2c67100150dd6183837508210b5e33889f4832f03d4079896e82b312e4529415386c2065c53240898ed20182041c8ff09de242a007c595116a022425784b3096e003c50684af096e12cc04488b5001e1cdc04189290a6e054c3ac869315da02fc3b683110d4e1f5c34682d682a71e143e98158810712bc25b84b3011222d40078737089a14dc4d587850f061d644f5871b0c7e18ec11185d1010616d44ee40838622008c26c84d702a60e940418871076d020e1148693017e1db4371400f9232203c4f1890d113a003c1da87850f061d644f582290d2618fc46780bf1605003e48689e31232020c00743b587da1d641148693119e02fc3b683110d4e1f343708a8107690fb63b787d30d120ed2007c7371072246440787ff10da278c486889d08ee1d544df87590dc21e0c3e9897d023e135c2b481990c7e18ec2bf841d0c16088c34e865d0da20d4c59383ed001e04e239bc737125226c62da88b88e6f117c23b89bf0eb21e0c3e98a3702b318fc31d8223033214dc553884f103205621fec1b312850ed629b84d713562a9c1fe83a5083a0ed439b83ec916b12cc4a6848f116a26c2044c4b3095e02244f44b058b6a24a2581c3110ed92c061af8b9283b721dc354847503b51c66009871880f70a7c0e9807b05390256068800d01292bee293834b15f52bce5798afb8a4e074c06f82a095e7179444785d90cf12bb64a18a4104522372574c4f90d41032627980c895bf00b446648c391862a7c45d4ad789e602aa4e5c555139503ae1b080ea804b009431f481f89e6207a566c4f915d91d160ad8744958f154c2aa80169583186421a8604957f16ec26b4abb80162262559c2771441291e1688a4690d715244354ab186de0dc400b4a178ce60d0c1cd8399035e281e13b806a90ef151443b48eb836219cc17248e9864a1a9a44cc899161d03b625b80ec91cb281c23c4899942e238c472803b11d6239c0ba88f709e62ac4476866d133630a450588e91132232c025ca59009628c2558c8e5007623ac42ac53710a9285e50b808111e5285e4778a1711d2239401d8ab0942f285c4f288ec942f23bc4728a1695631dac47548e5956222cc47785af11c907a609581e89563294425c88ed095e23a429c8854955f037c2d2455f8a6a157c36e4a9d8a721d7c4e486a890e7032c4394a178076285a54dc1b1059e0e7a216c42d047a1aa242ac8ef143a23c2254c6290f7a27ac282885509512a66430873b0d3a018c23a865693930d844e44a958a7e017c2b641998a7e0662055c9bf01561a4a549c4bb01b2121a22cc4590862154c2514a8f896a2dc2424c62700ed094e158884881bf037c129413f827e094a06ac0d504a5036606c825281af035c12941498292094a543c89f11461a9c4574a77917a13cc45c4a7389662942536c4b914a1297e32a8bb31641290617188aa946f22744528b85114a14dc45145958b2a250a519ca9b12491b3627e8a568283050412942f788ba0bdc314468188ba20c2254c45d0d0218a2086c77102190f5e48c82e312c216ac4aa42e392aa24642d089290076250c25484b7097e24dc4a683c90d9a13ac29a87630fba26fc3c28a9505af0f5c2b440ed82060b5c01a8c4305c603b2002c005051d183e25789ba836b12bc5a6863305ce19da0c4c3a1073206240da45e59486149c2f2860e9453198c2924a17947223aa506c8ab0b6a225245ac5b5117d225e4f4881e836f22d444d81b7112d22d650682b5056222d2506c8cd057622c2094c8fb1136233409488fe940f02fc2d247c185aa094c3e0835b02ea2d7a4cec8a7127e25244ce88d893f70f9c52049f9916e29ba4fbc1e1054527b6291872e93c7244422f890c93bb22f422f88b88cc3023c0468604817b02f412941f585c20a720bac6610bb2277431786490c9605d4116839100d6104c207859d03ea03ba4eec5d90cc2188431686490b06311c03249d584b2093430c49cf84b60aaa4e3cb5d118126f61388a9885d70d7417549b98b3a0f44327466b8cd619424dbc53911a526ce325864d0bca1dea06dc0db04a526be29b896a81a712cc3b5891e814f046408d80a701a521261928848934b0b34523498f954e233a4bfc82312d525de2d3890c916f))) (q (q (ReplayFast.packedGroup 6 0x11cc60f407380f201344b08707145e0c7431b827f05160bbc0a6850302aa08644a782ff055a19cc0d8835b0871002600e870713d60c7413f863f04160024281815506ee0bfc4e3835b04f202b42b5400993d625e418e863f080a02541108021004e1c1c13f86870d421b5c3738073000e078c00480a5016a00340dd82fd06060d9409d40b5812a27ac4bc8221063a18fc202802700420fb2004c009039501ce04a802113d625e418e863f080a088401386870dae1a74105801d0e0e09fc2b0867303620ddc3d889c705ca0d6c5fd837b037602d426889df027601cc5c4414b8976052c41d420b809a0f5c00ec0950042013403c80270e0e28bc4f5831d04fe082c4b0884f115600744bc863f014a0ae424a8ae70142088420286870d42277c36b86e705e5082e1058007012a071423442f38396135420f420b812a01e4013831d04fe082c17988ad13d628bc0d282b5052202fc0508ae70f2e0c641b3864107f225744ab85f50b7d0d9e2e6895c863324ac429802103922dbc4a287df063224e2179c07904160d9c4638673059a0bca105c3670ac228bc4f5831d0c7e0ddc105816184320582105c673055a0bcc4e3416184fe009c04a802113d60c7431f8979080a1ec411086a50e0215843838a2f052211cc4ef80a509a2002441e816104150dde04a89eb12f2088418e863f080a00840138707145e09fc42482b706f60a4410c89d308e60dda052c09513d625e4110831d0c7e10140108027014a2ba21b3c4530ce6158404a81c500f227ac18e836712f218fc2e284e9086a185c13c8441087610fc1ef8af70926138c5d884aa892702544f5897904420c7431f84050042009c517863704fe2a1c53b82b9092a292c4248ae7109a277a1b3c095038a01e4517831d04fe22b4249892b0196069414888c7055a09e41b3449380f2025413f81c507be153c2a98945127211943d843df88a619cc1ef84350b3a09dc1dc8a21104a01aa234c279059a0d9a1efc5dd0efe2884412437789a2277a179c27915620e7c0d68017052b01040c8405d88a610d430f843300ba184a04ac27f012a1ec2056c67315350256517827f063a0a544f5863f02be25e404a8aa500f2009c3838473015a0bcc2e7821b07be0c0c0bf84d102761b5435c80d105722572179c0ad08e6057c27484050b8a02fc00f82ad0d0e1aec068810b05720ac415a892b1212231c13c848b090e0ee4020819103fa2b040e7867300d620042628141025602f204ac04d063a28bc552807912c20ae41eb88aa809b01e40138707145e27ac18e827f12f218fc57085d3080a0bcc2388469099213e40268aa5052a007c05f89750d0e1a9435d8701012a0ae4429880106ee24e4249805914250136234870713d60c7457085d30c7e25e4202802709f200843528701009a13444e9446985e611c44f5831d0c7e25e420285d3004e28bc1458469099a008426e81e3056e002c10c85638ac2277a26ec469099a27ac18e863f0ba62b84383856288d30bbc145863713d601e43038a6885e727ac03c857f0c0e24ac2488469063a18fc517827f003a137417982948aff11a44f586070ba60c74570863f0e0e133400e856389ba05543da804d037618c437e44dd804227ac4bc831d0c7e10142e98ae1004e1c1c13f86870d4a1b5c37487010f62072c02680b503762e92266c9eb063a18fc4bc84050ba62b840138707145e09fc55282950572007c0af86870d4a1aec38082f3012911a64f5831d00f218fc4bc84050ba62b840138707145e09fc26486a709f21e94401883d0d0e1a9435086bb0e020294552829505720252052c9eb063a029431f404d863a09fc17f87b5048201321bbc4e9069e1e921a8c02713d60c744bc863f09f202942cb416193d625e423885cf063a18fc27484050ac2009c517827f1352264c148821913be02fc2cb8b6f090e1b9c25d80a5001220a40b081ca814b1c1c13f80a50f6106d6429881d12dd044e13c82cd03f90296268846b03761ed2041c2e70c6501e604180a500f212e4528802c8107029401c8079836a01e404180811201020e0da80a500f2009c38389eb063a18dc13f8aef12f218fc2e2840509d20ddc0e280210442167435286e9000e078c2b181cb010606ec089835086ef06d44f5831d0c7e13a44bc85c5014a01e4517827f154a0a5405f8377055a278424583b90f2a19bc0328279000d0dde0da8079010224120dac9eb063a06d44a68ae1129506d6052863705de0a2c1bb8955176a06d43214377863a27ac0528ae112a618dc00381b5003624d2052c03b00f228bc4f5831d04fe029449088ff06ee19c430488a3034a1fe445e43778c6e1b4c26e40a580f227ac18e828b05de029447d80810c6e18fc59a82d70da502964f5831d0d4d01e603c860713d628c4383835d06f605544b8840504fe0f7c0138a2f0c6e02944d486a50f4217541bb847100761b64519437793d625c413f870706ba0f7c5188405004e0dec0aa8a2f014a26a4352899317f61ba40dd81cb03c6015c3bc82af93d628c4383835d06f605544b8840504fe001c3d8856109a21422052c07913d628c41bc828b055a0abc052837711721b940db437793d628c44b88079014a0ac415686070e0e0d741bd8155080a2fec13f83df004e0c7431b8377013e1acc37280370da50dde3db8829113e1fac52887a10d3a) (ReplayFast.packedGroup 6 0x12fc4978293127e24f441183c9147e1c8c5c087250fba0d7c4a085cf07ad067605089210092251c0ce8893189a12fc4978293127a1b4c4118a310f9a20c43b881c2833b028449089110092251c01388a3024e24f433689430b4e24fa050c2d514a2278425c88231665012605087c1117a189c0d98048814324fc31380490bde009c33185e6804f24fc01389471222189c2d38048804f1fe445e83fd069a23fc3fc88bd101218bc3068a0b055a228c46a832508d224f401c899b12222484149892f007a272401387d30eb21b243868a03076606740508253075e0722013c92111aa0d3447f880912e221844a08b01084211ac013818a88d7108418c865488d30d3447f812712422d34497893f153e25021a6c627138225120b9c173069a0a72233c1bb138a076222bc72f0cd504660d182bb023218ac08d43df840a080c1ef422b845627fa045c5270902022a0c4c7650ca2149c13b818884f7253c299853715222512077c0ef00ca09ec22b4439877210e2220c97300820e544fa443d8b6a25321e3c3c7158510661dc84188823052420844398bb61672216ca2b102110862e785cd0295107e0fa814a836b062c0a54045808a06d21fcc04517e50fb60228850805f00bc0228ad6832f00bc022819683b700bc02281da87bf011401789fa87b70114017842c87af01140178a9c879b00bc0228690815700bc02280aa878700bc0228a9886f700bc23d4377808a00bc3c441c9808a00bc0e44367805e01141e140c9805e011406442db808a00bc16d4351808a00bc2334347808a165a0bbc04502ed0596017804502c90776022802f03b9018e017804500c50cbe022802f1801087e022802f043d0c66017804508e90c0e022832e85ff0114017868485f700bc235409b805e026a179c0450ebd0b960228346815f011405742c3805e2e22157c04517310166017804500b10a86022802f164d09ae02289de843300bc135405b805e011402d420b805e120a100c02f0d0507d6017867a839700bc022896c837700bc02287568317011401786a8800700bc022800282f700bc02286a280ff00bc022807e82d701143434161808a1a9202bc04500ad055e02286a082ab01144ba414b808a1a7204fc045005e1a7a04ec02f008a1d2204ccbff1201025e1e4817a806f142c01b4079928613cc494407188be13ac4ec402f908e026401788390b5e1fe441540338b3a1dfc06d82a080630b640e8827903fa0a7c06b8040805f026404b8071013e00bc337809c805f20ac01880330b52213c03c802f107e266c421882f106a215c3c689eb146213f40f4883c813f01c44158175013d025e038882b012e210c336809f8b52213a04bc097108200ec017883f095e294a04bc537143a212a038c02f107e01c441789bb155e12cc01d884310962b4c4204071805e20fc37b803b108201c441a89e50cde210c51c884e80e31bdc41e87c110ae3134414812714e6210a017c033006201c44208465005e150404b849e80e301c404cc8530b5620e2038c0710132027642785a71071026601c803a80e300c40198071012f1d9c3c88079944a212a038c8430a7200bc019849c80df26dc46b406d8e36047a026c3450c9501264a181751289011e48081df12990116436804d10f20f34446803b00f230dc1d6875d017e12e404f815510ea01b4037804700e2011402489c3012e026404e83c907b61d1c36782fb023501e60aa887500da01bc0238071008a01244e1807910f901360a5889102aa21d4036806f008e01c4022804913860264026887d09de062a026c3cd111a013442f8157010e222204fc3cd111a013442f885b02d600ec43c81bb10fa027c0b041bb82aa21d41e6888d10b605ac01d887910e2052c44884f300da01bc0238071008a01244e180990317157c436416b879a2234026897310bd0586444815782aa21d4036806f008e01c402280490ed6270a0a5c3cd111a05d40a5888882ab0f34446804d10be0b541e6888d13c2055c43e815510d20f34446804d10be21c401d887909d6302c3c287830f821d644f588910d261a9c51880bf062207d44314157879a2234259863282ab013442f83cd111a052c0ef8888829701b4037804700e2011402489c30b4e21b205ac51d040102b657d848b07720c6c15040a581be122a04ac43d156101e654f888480ef12f45b9868f031605aa039c15703c202441288374809b01b4037804700e2011402489c30b5e21b2013c5470a8624ba00ec4210ad900264f5800903c601342488026801300744f5831d001218fc517828b105a0584003404d803a27ac18e80090c7e25e42e28a2f04fe0bbc0f180270a06086427c82b9056623fc44d88fb02962402013c9eb001225e418e863f080a02541108021004e1c1c13f86870dae01341b2835d106a029405a800d083d013604a870717f606ec05a401d93d601e40048979063a18fc202809504420084013870704fe214c484835d17f60dec0dd81550d0e1a743bb87b1171202d40f182ae801301e4026800910a6007404a8021004e1c1c4f5831d12f218fc110840500e601dc5fd81bb016a078c5f98095004227ac4bc831d0c7e101411080270d3a09fc14583510f62002c5c4856280ef025401089eb12f20c7431f84050442009c00e800900e61a1c38b86bb00f2042c1bc8a2f04fe01dc16182910f62)) (q (ReplayFast.packedGroup 6 0x19540a8842702710b063c287d312fa15a431d863f04160ffc18142bd857a0b0214fc0d7053d0b8e011832685af14d42b6422991d6130a113c7c50d1a2a520d5c2c508aa114c5588a16829f09e4603400d8cb219541bc8bb706b60a2c31b80230ab6003427484ef004e00ec0d587190822122a006c65506f2008c2ad8a6f029e0034013414f86f2008c0a781ab8b4200ea0a7c6550ab60c940a785f5114e068c55e414f8caa156c1928c2b1579034601186370516294400588990cb20d6c0a7400d8caa0c94007842d02fe00340d08abc801b0b9c35b8a310fae1a343e9870d064a04e4006828105222aa4068417f93e217e44a9413994621f34370865906c21dc419282e703760bc417d84d905d204e20a7c719090e053c244413987b20a0c09c414f882614b40b48980825b140437640398046240c00788fb007212bc092814e82531dc41e6403994a22ddc4814023804612e4528803881a70d8436c40cf864a1f4c518863d015613e42104039804600e405d40798a16104461b4023801e00ec492802300f2021e0078b5080f3003c490808700f2034c52840ab90ee0d240c54023801e23ec51887d30fba003c01d8921124a24340118929133212cc365891e804725dc007c00f004602ac05d82d7014102ae0078881004501ce0d580ff0259012e00b84530aa62112011c2f9004e003c01184b3133629443c3800f133620cc2598a511852012c44a889d0b6a2902025c0cb103e241c48285c71035008e007883318520be401384f300461fe4336804b015601cc47e876b120502ae279800f0ff219b402588d30ed62362011c2f9036e008c46788b10b5e2362011c02709e6117c0118073113623f42a08a5902fe1d52039c4f308be23a43e987590fba21dc52b84f308be228444e8a13078a01845d7835f02ed008e01384710c6e0bbc595812906ba008c50988a0804709fc0b282b10046089c403404b926e237417188ab0096241a007c00f010202ac11482f9004e0bcc14584fd0a6e29bc44c86590ee221dc1ad807306221a9c3eb80cf0d1a1ad41fb818a80e7126c03940cf88be1f4c3e687d70eb21b84346847909b22aa418280a9019d0bce05584fd04520be4013853714de117c23882f30a6e2d1a17cc471007508a623882290076009a114c0ab09fa117c29b822905de0d04370865909b20be44d34341815613f43aa87cd0c7e2f1c1888340845302ac29b845f09fa05fc3aa87cd0c7e0c4411488cd06830b2c4c14229815613f43e6863b0c7e088c3c087550a6e117c3fd822915de23e41d9856d00be0fb20bfc6e10cb205fc32a42f394621f3432a86e10ee221dc26b84d9084e072c17882e9112d05fe3b884d709b205fc21383cc801f003c06dc12512d5003e23882f3001e1fe406d80a0801f00ec0078a5285e70bcc3e98759072a02ac238803b004e2bb422f8537078218dc1a042f3872a18dc1798341971a0d5433b42f3815613f431f863b04460d041798918872b02ac23884fd072a18ec31f8223189a00ec013853705e6189448a42f3815611c401d80270a6e117c27e83d7103225545208aed137e1d643c182f313e21dc40cc818a87af2a9c3c28759078327bc4ce4395989a1f5c34687d30eb211c401d802715da28dc29b8229131d0ba60548151027104ee09d82f1039503b6065802e815702ac07682e913420e5409285ea872b03b425b844701550d3606d8a8c81db02ac040894d069a02ae23889010156235c0768985007611c444b802681db042c2388395096e294407643958156235c4808471126204943a5803b101a11c40138897142600bc32a80c506c20d7c3b1883702ee0182055c0ab08e21af416581d10ab6159c3c940ab88e200ec4f48027101a042c362839501561d8a1cac12508890d56005802911310d36238803b127a117c27989490992181c3b5893106aa1d641a68479130a0b7406d800f0c650d5627987d30d12252a1a6cb8709e6117c3ac8479141626121a0c60701750c9e1a08327006e22640ba8af0868328a401b4327806e0c9c33189c0864f23e40ba8b1685cf21dc3b881ca83fb07f40d342df8632052a131c68b031611420fec17b0dbd07e601d8a13004d00de0fe8bdb03f2098c01b87ed05bd00de01d8c37006e104216fc3c112b109f609f80bc84c707e449d895112b22a7c4af41fd83f22564419808104c507e648e81f9119216bc4ac41f983f2266c4a88c4d03be22bc48582d513c224b401d80270da61d4c22f8aa907621e14470875911c907e64b181e903f225444ac803b0ea627ba0fcc963123a12cc52885b5119107262d28018824b072409241cd93ea002a0e4c1c90366208c16e80df16b20a7c1a085990829072641181b303920b9c4b9804104e614cc5fe8bf10772050403541c9801622640d982d106d21bbc0f0825102920c3a0e1c6fb039506ce4118099036622641ae8b56836700ec299814917e22fa410b419d82923012092c03b10450126193888b0f9d009e02488ff004e19bc2fb894281b731340208394814307444dd81c30082049416f4077896e294401a807701d9012602488bd131224fa024c04906f202840ce88d505c207440d9804103f207f412681c3039a24fc4a085a512f617d405c80db0e720d520e1c1d105c207e40fe824d04fa29c20d9c19d11aa26ec0508921122201244a38809189a) (ReplayFast.packedGroup 6 0x18600384c6808f001c495403f800e237a01dc007115900e60038956806f113c1b78496805b0a0c12b402381aa02f200dc0030f51003e003881d11ea257409b813304ad003647188cb11ee297418040078046001c006800f088202ea007c081004500360118007001a226400d802d070605d4337803706fa00ec0078125004e1b4c149880312462e5c3b187dd13d61c6c3c2803f041500b601180070072008c00389a3005a24a40118007008e0d344d840478036008c00382dd0775006e4198022800f006c011866f0c5a008c003803b0036077c00688990972002a00dc0070076006c04180da8037018401d4007804e011c29b80770036021c03b801b11a200dc0038046810f24940ba8ace800f003444c80090f06158401184a103be001a00dc01b008e05d44d780268037008c0f480470ac2003444c803713e6011c01384ef0a6e00b40068899010e0344226801b0e82234a068c02d001a226446e893700120342043c027008e13bc016800d11322364499895500121e0c246404780ee011c0438923010712bc011800d1132265c04183a4810f12cc03b8061010e26644944087804619c4006860713ea2cd2023c0770046011c043812f11a1011e4a4802d00460de42d185a7008e22fa043c0770046021c0978924810f009c03b8087001a226419380090ec61b2c0164087804604bc48f40778046003c01b8665064e00340e68898805b003444c8077005a24340078327006e008c154800a80ef008c016890d0073003c3e58036805b00b448789e100460de459f402d804600b40978912805b008c040891900362452011c179010e05e416a815902ea00b403b8023032e003401b8a51095e04945bf800d113229bc01c402d82ea00dc007802d001a226401d810911f5065e03b82e102f2065c0acc9e102b1065e0bc80770046003444c81750c1e00dc01d800f13f223ea0bcc00d1772008c0d94077804602ec03b8125001a2ee20acc02d0076009c29b800d14bd042653e802681eb17041ef85be805b03d41658023021200b207ac02301ea008c08488bf12262784491800f006e05d421e41098046042448082d513c2248c007803702ea003417588988213008c07ac125001a2c4444c4087817601de0068175006e021c5be800f124a12bc011800d113201dc52988d9158a0024394408782ea00dc043800d1132278401182cb001500b60068aba80470c9c007800d113200b447d835d01ea0b8c4688327001e00ec0138023137503d60168327001e22e44868b05133600b4193800f11f6247c006889906ba07e2016c4b9133229b4006889901ea00b40ac8bb5150a236a07ac4b9001a22645298ade81e7070c10440d18ec61b7203ccc171449008e2598a13123d0036006802300f207a45f481490e2a063c0ce4089845e195a006c02303d2003401b8175064e25fa006c00d05a2008c4d0808916b6009c31984af0e42049459d400d8c6e022400686770ff202ea006c089004600344a5894901a212bc0d98a1c81a3294435e400d804e14dc27780890046034455782d513c22d1c01c8325157a2f9c1bf800c81a3008c07984af14a6009c29b80230b4203445a340f3804e14dc01185a101e60b2c00c80df02120a7419c87ef0efe0ee4245840f0caa19642f4835b0c3608ac125871481e7009c29b80230b4206dc5a3800d007102260118061897229444cc80ba8047008c1ca8037001e22e401d806107fa12cc4cc800f160a2432030c03b072a0ff401b800f076a249c03088d111022d02030c03b004e008c1ca80370526003c1da83fd032e247c493806110ba24a2030c03b004e0e5401b84f90046003c45c880305de19b458d890d113e00f415a80f301121c8450980610bf617e40bc8763079a27ac235897081e700ec013803709f213dc011800f1172200c07880f301ea071c523872c838f11ac4b887d30f9a1c343ee883101c60bfc1734197801e247c49388b910062d0c1f6866d1636243444f82bb110223445808a310fa61f343ee86e11062038c24c8005038e065a1fec037001e249c013892315a624921f6c00f010223ea1f1c9490aba24921cac175070702ec011c02300760e0a050c34905cd008e01b800f15a2008c01d88b70729008e3fc8037001e19b401180a111a10e5601b800f16310e0e31b8175064e1f044bf4021803e008414b4301913223d212bc3e907c6107a11ac275046902b624580ad0772166c3a7421f864a0acc52e86290f9e140c2808a230b9e087c0aa887f06be0e52008c1d9037a00441f540f984ae0abc07c83231459085619d897a81370d7404d838305e2055410a830087af0d742b28a6e87830c5c3e886588393037c2cc8bcc814b2bec1dc80a481af035c07d82c9039108061418200872b0dac29e81ca86d71ef44f5809f0ca90d5612283cc86831dc4179431f8b9e0c7c3e74305858a0a8a181c0d901be0bb217ec6bf08cd0bee16489e701721ab217cc27914090b0e29d82c285b300244eb429f86d61fc2121c27905b20e620c3c1d1053d00763a8801c8303061c1cb4151848a119a013c02705f2251209dc0d70b4902a6189827f0e561ca4386870705220bf458a8243030202a40a8813a85f324fc2d5891085eb24b44958a5d11f50bce3e2868d044e0fdc1e6413981be02b2002ca3112d20c9400282f5052e188c14084d909ae)))) (q (q (q (ReplayFast.packedGroup 6 0x184238805b0076024c084808b02660aec09780d5024a1014069830106ba03c40a680a681e30aec0d1888b04ca11bc1c383150925029e0d1872b0d92046c1ef815f0d6a029a069c40503920184049812f01aa04940f880870b9e140c0a5803902121b64069835f01e10726049805b011604dc0038655020a08aa0bec5c507e60ffc20283fb0b9a021c522864f07de14dc2b7842b09ad053601e808281e3062c29e8a1c80c3016c097800700c229d40be408b80b600ec04981090c4604bc06a81250b8a022c2e785cd01e2011c09384fd007e074401c859d075a11dc4df87590f061f4c1fb813980c61b62078c5c5027203c409fc1d103921672078c08b046a04e404986370176078c084805b0076188c06a85c5007e06cc1588179039e03c41ac80390db20d6c184848d029103c62e685cf0b8e04bc01d81a3024a05340b087050476037409f872b017a1f74078812b00ee08ac24c417981aa10e401c80650db209d4137835b00d604fc38a4139860209fc557803e8117016c04985c5010e05e4045830104fe00fc0e8813881170424097803b034617940f880db041210e40418039148a193c27483ef0116157c0bec17d00ed082609780d5039e149c3278a4500722b4c1054179810e024c084812f00b600ec0d18623024a17140238209007e09fc15880cb060208540e281cf074e05e432786070622291414b83f30e2228bc4e8872909fe222c24943a789d20ec429b830d87ea11d210ac03f008e00ec0848215148a26e214ec149017908560978215076214cc29b83ed04a3052420a421589d213ac2ce84070292009a104c087012604240e88007042a2a0c18041e783e20cec14e829b01720c3202dc05b008e11440eac4b10206079a02dc093021204bc06a845100b613ac01c86d906b60d74169830102060aac0f0825102920c3a02dc05b010e1144049812f01aa171424d82090426086c22c81090c4603541ad835f06c20b4c0818775055600fc0eb81d505020a0c01c8007074e1d540598476874f1e2c4c589f1144a170c1d380448937024c084862301aa0fcc1fd840308ee1d544c58039000e1b6454185c306b60c041f2c1ff148a0c1a104c459010e042409781250b8a0d6c1ae835f06c20c043ba803f0412181c06d81790c96291423d83ec84130a0c14086230bae124c3ce84ff0df207d418c818b0eaa08241f2898b0b85016e22880930212188c09780d5024a173c27e849b05020a0c51887d30fae1d6434684ff10fe11641fb835f00b5126e06a849b007d125e00381e88927015c3d185d68127024c24b849289371dd41ad8458892f024c014845089270c0413f80d7007d12360978129800e1f92049c093010e08d42408128890708ac50e407b858a2abc08282c501be020403d41998266066401c4481807200c4209c133033316bc04141298126021c09780d5007e09fc1808199025213bc0a484150a661132094c199012600fc13f830100760de409780d50252052420a83c78a6611a2107c3dd083d0666049803f04fe0c041b480870076188c09780d5024a171427483c7008e1b344df87590f061f4c1fb81990c7e1244188842114c60c1c0c58169046e14c410784130b390f1e274803f04fe0c0401d8379025e04a412bc41102922fd2094c283050209fc04385cf0c46049429b83c704ae135c38d878303320fdc094865888f72b4c01c43c7810e188c56687cd0caa0cd63708abe81271714049830104fe00fc1628345025e01343278b5b02e60f1c3f283ec812704bc19a864b0cd22d6c3f28149012511d61f6806a861b0c34090820e88e72b4c09742df85be19521efc87f0632195a1bec3df06fa005a235c64b0c920fb43974469889a0352233ca8302110136334804c88b70d7406a84598db200e2105c3ef01aa00e41058a1c88a304bc06a8077153e00e2105c5330416105420385b8889b287401c419b8342066c0da423581aa171c068421184ea186410881cf0469084612a82108897117c5e286a6888f23e4222c5ab120511065638a8e821b14e4086443d899214ba213c4c90a55009e2728026883f137c013441589c2009a0a2c145004d05260a480268283050401344118a26009a1fec517004d0fd628d8026827b04f401341438286009a0a3c147004d0fbe28a802687db146401343df8ab2009a1dfc551004d0eee2a78026876b153401343a58a22009a1cac50f004d0e2628680268707142c013437d8aae009a1a6c3ef004d054e1588152864f116422d40ad95f602b20f8c33b03e10c0e5638af885ff0dbc50042f58ad604ba176c38901a90bae4e3813285bb0b8c159890305ba0b8e46785ab11b10b86273802685bb0acc2de42d5887e27344e7860485a3152c25542cb81a20aa601c82938b4e020a07ec1a3057e15c4225838a804703f40114007800e2cb2114c007045109ee00383028497001c17a422b800e2ab2105c00704f507e600387be808b001c02241f1800e2bca0f4c0071785077e003879e839b001c40a41c7800e0fd20e1c007180506de0038b668367001c5ee419d800e2d3a0cbc00715c905e60038aaa82eb001c1df4159800e07c209bc00705d904ce00388c6825f001c4a74125800e2072084c0071211036e003867881ab001c4ae40d1800e258205dc0070ce9021e00389648107001c48d4081800e131203bc0071271) (ReplayFast.packedGroup 6 0x28920d2c3110ec101a62748a8f007601a44e585850b06198430b406980d2021c0238109002e001c0f481c3041a0c1c18882310fde18fc01f87d301960ac43ac870d0522188c059847c82f300941c18af9027b001c09ac72100ed037e0128135027a011c0bc80df01ff010c3be40df82f2009409e804701be288413b85c501fe07220bcc025027a011c06f8a2104ee19cc2e2843481bf04f40238135004a17140d580df06de2ac41c6838f08a62b8c21d84190371037e01281ab0ce6171406f845703ee194206fc0250ce604f4023813501be12b4251858d08a6010a06fc077036a04f402381790602069401f80df100906d62e28025035619cc1c98621004a06ac09a84530b1603fc02184a2835704f40238135004a19cc2e285930b22114c25680ff0ce6164c2298ab108aa0e7413881b8827b04d401286730b8a11c40f8820b0ca2021c0da859303561154229803f15620e741cd827704e20ab4167806b002e00ec0bc81df0602041c294813d032506d60f885c5004a19cc105813502f20c040da836f071e2b020dac673041200fc12181b4841306c401d81af032a19cc328808708e2002436382150b1a082409987f5010508261048228842b06c401d81af032a19cc22a808300d61fd413b8bc9026507263398621086a16240e4420b83e200942e2808300720854105423587120e94035421588a61624558839703dd082e01c86730c4209e40f74209951e0b340cd81fb808209cc03541f183e204d401286730b8a066454782cd04f207860208191158106d6339803f03560c140da81e083ef11541c9862083e3171401280ff007219cc21a8279082503fe03b81f108ba03fa0f8c481008e05e4180802500ee2ac401f81f10a3e06920f8c03f008e05e418085c5004a01dc55881f108ae06920f8c7271435069601c802501aa021c00480830f1a0f242d78a250266075c166827911d601040fd40ff804a171407f803f03560d0c3398a050c2e09c430240ff81fe05e418040ff851601dc1888ab1026a009433985c505de09fc60d87550e1206944d6803b03620b3c54d89bd04ee005c1ab80ff0d56064a0d2c471062219cc39784550a46164c2c681b1045200ec0d2813283932ac41ce41358b8a009433981350072072400b82710c421604041826d03df16bc099413588a604d20e4c0390ce619843fe8412837319cc0dc8ab108a6164c1c7843481ef19cc229843b104a03da0dcc6730372005c229882500d609dc1cc82cd033106e60d683970331066e33982f882f3171401281790ce6066c13c82ff158106d613882590c39066e5278673033609c4502419b949e0da43398a05072227da0bec27104aa18720bcc0250b8a0da40bc827704e21d820bcc3690ce60e740d681790c3202444e6825505562ec418541798ce610d400b40f387120e945038673086a188414f8bd4816f114c1dd859280b719cc13c81ad140a1e9a02cc673029e09e43fe8041158209640fb403d84f602da012c05b008e00f409780d5024a171401c80070332123402c80f30212053404380bb046a173c2e684fd004a08dc137862102a6110c18886550c7e14f43eb819b0d2d00960978047000e035401c8483091a053404384fd0cae0d6c1698715007602e42d2802482a72b0430c825b04aa0c1a0a6c07b01b62fac08dc1490233105417083f507da0fc4616806b085e09d427640f38332035401c848300b203c61b48c1280b30c040038467060200f402d8199091a03540038047025e0164043823509fa00c401f819d08121f5423184610caa195c3cd853f0a7a02f61b180f080b3011c01c85c50906123c0f1812f024a11ac33480d10b96172405e846308c2016450e40f1800601143a6861480b31b6429e853f024a0d6c1b180590542000c02287310e7e081c1f587990e1a2a8c2d383cf144a075c0dc83050dfe00fa05ec6b10f6228743cc878d0a7e14f436c87e300b2000c03f8731055e1cfc37980110b4e28941e783a3172901860a4812b017a03bc14c806115f903be0a4812106fa298412f82e080f7290c325806187da291202dc0d500b60184180803900f6287436c822b018f0d6c609407b8016035c03d406180b6035400380610072052432a86d90a660d6c20a83090822293a049c24101e50186239803880b70354097806100b6021c06a80c7007e07c4049830081a70fcc1f28b0c818f029c180805b010e0a2c08585c5025e035401c8ad307de082c52440a781aa024e084808b86ba116202dc03d025e035409285c5046a171c2e785cd00b613a431c84ef0a06052c0b087050116024c01f8039155e104a049c109025e18dc05d80d50562024c05f848b0772020c053828f038a00e436c835b06ba0c040a48179042e03ba053c1a30e2228bc34687291106054c57f835f0315024e08482b1025e068c1488711145e289c394811b047607bc1c5408b81aa0184097405b81aa04bc02d806182b2113202dc0d50b9a173c01e812f0b8a009401c800703d2020c2d7813f0265009608481a3024a00fc0d982b1157a00941ec853f0a7a0d7c06381b4807b0354049805b0076022c09980610392029c084812f0346188c092845906ba0d7c1b0830103e205f404385c70b9e00f43c189eb0c7e0cbc19482de807b068c2b9856d07ee098c29c832f037600f43e986c10d920462053c1c90516)) (q (ReplayFast.packedGroup 6 0x1f9c0a6817f05ba18a20bfc7c70d2a30941ae8a830bd2282412e861882f3117c27a88c482cf1b64499414d8f7200620a3c09b070904de0a383bf082904761da8a8e821f249446c8495114d03f616983730881039e19d859e81c70ed425140d9834e222a052c45d0cae21ac1aa4099837e076200dc01b0c0101be1d7818e80331124165401380de0424009845b0601004e03780d5002604bc2f280db0bb200e4569801300de00e404c80d5014a0fbc0a6864f148a0cfc1dc848b16d603a409b80188133120c06a406f80de23e4222806f813201bc009816280df0294009809907de03642ec864f00de2eec20a841f02ce0632037c2dd0c521ef4383806f14de309204cc099023a043c29b86550b5608ba04cc11d021e14dc052801305ba036407380990bb2245431487c50f8e1a3434a887f0caa1dc45b185e902fe0754453819f01fa0c8c4e140998bb218a43dd870b0a6e0264569893514ce245a04cc6290f8a1a343dd870b0a6e20444a98915126621fc0bc85f916c602640718771138606ec10983230a4e193c52283b913b6063e1408200823b004c17a410f81ce03642ec80a505ba0fbc3278311148a0ee424580bf14f6071421c40e7814a0b8a06cc01301b6179457888ed11e223cc2f687e50caa0fbc299810e8133068427882d680df14cc0378099175610541ae8c14808b05240c7871480270474009804501b21eb2022c0130f5a147c25684851396287c0738bcb0b1d004e05280450212004c5788300802701dc068851f00722a4c3b58012808b01140d28b5e808b147c54980a500262d6c390890f0b6224da009c5e50a3e004c3278045002905c61598446804f05c40b3816f0915005620a816f0af1004e28f8a450026102c00a85b9004d06d61ae81ab97562ee2056cb531771029605280ac834b2c741ae81cc82f31c8432a8537126105be0138867082902b657d80ac82c70bd429b8bb881cf103419340ad8c9e039c05640a5814a0c6a09cc89d057e23e207ac1b1097602d204ec18510c9004e04e8013004e10542038578813b121c245857d080e107a033c04708be009409286af0d62197c3cd876f06ca170407a84f50139003e01c8067021217d41ca851f008e117c3bd8213004a04e4358871d0f3216fc2e083e90fce0c041ae865b040e151400741398ef61784333833d0ef60c0413f803f0696192a033c6670072020c09c877b13da17843f380668273020c2ec8457033607ba09ac29301a102565b98b55012a1bd2087c6490c9a08cc20f84150816309a022c1430bc5003e18080d5004a170410285bf024a03d41f3800f062a191c022410789e619fa064c3310666180a047c2b705d500ce1e581f4804b0b2c01280df0066023c1e380e10192011a070ca8f095a0d3c4e584a3143e010c229858e8193035406f8109006600e42e28025021e023c1e380070192038203ec07d0852109451285c303da06f418b835d03b20aec0f2838481c32a0c12883008193021c2e685cf02120494064834902610326547803b09e604940838082812309bc30c408f878e037c019800702122a0c18080770e420942034c6cb00ed00ce01280330ef6199c03484530b8a058c2e28025006600e43bd86670fce020c033c21103dd00ce0128069000e00cc1dd8553026900ce0348091004a001c0198383060604d2019c02501aa037c0348039000e019c2c28083010e17342e7841b01220424092804702621d643ee8aa30066117c358808f00ee03840648441007503860df8add1449023e2a08bd08067049406a80df021201a420d80870b9e173401c804702621d64274800703d200942b08389046a00cc0438109024a00fc32a865706be0d840ee818b0d321082019c4e903a60cdc0778033164a01dc1d680bf08ba11f2046c2c901c1019e04385cd0b9e114c20d808f021204942e2808d008e04c43ee813900ee020c2d786cb0266019c11a4139811e114c04681e9010604e45308149086e0b8209cc41b024a042404385cf0b9a011c09884e910ee1b641ad835f031610843ac8125020e1a4c01d80cd0eea00fa098c7d30271041e22f875915461ac40648477037e0f4c512408d870604d45b984ad02dd01a61e3817900d202340438077008e13a406f8109004a03540838389046a04c4518863f13fa00fc188830103a6070c592829b083a085a098c0df02120354043810708d2151c2a487d30eb2125c09281c3042e051c00b8237041a062c1ba84210fde1a6401f410788ba04942a08107065210843b881da820f1504390863f066a1f32046c04700ee117427480df0212009406a8667072a1dec29283010a821ee401f827f0d621dbc26c84d7026216ec32f835b06ba085c180406982f200942e28069011a005c3bd86670c0a041c30e85831395041e11689b2811b009406f8007007208dc3bd839509d20424333852506020d74109804708be18dc30381250106197c2a1854500061e8c2eb83fb08062e5423b8287050a1d6c1b383ab008901a60bc804701be042401280d50b8a021c0348235011a005c11b8039000e07a40e18107020600ec0d282a3024a020c0d5803f058e07ba0d5c873019d069612c824d13aa161c30d41078556096412684a50b0a160c30e408d804a171406f817900d213a404681070072021c06a800703d2070c15581d7034a18fc3e98aa314aa) (ReplayFast.packedGroup 6 0x2c1808045018e04a401e4045800a00fc060800b007204bc0638007060204bc3f28044818304bc060810902b20c040848039025e021c06a8025000e25c43f287d50f3616fc50e83dd0a660524170408595de04b404240c1807204bc06080c7836a01da060c039013f0354040c0c70db100160408005013e036c3d580650182204446c821f12a5027e00280db000a002c04080d70c52027c08c817315a600f204fc03d0f7a27ac29b84ef0caa2f4c504842d044e027a01ec12b007a0a72040c0050102036c06080f1922a16dc46040c18b5a230a040c0050016020405dc1190b5a0302040c2f501ae0de431480450a6e13bc082404586d2095c09582510292136c56a837c800b001402288d711a6282453a4045800a019400286290f7a27ac040800903562f9c3d582f506b628c427484ef008a0942032c119032e28740b94005800a0b8a009c8cd11ae05144658b9d07ae2f1a002c1bd010202ec31487bd13d60b640df82f5000a0ee400985c50efe2b64089401380ca04ac13a806b01ba09f2002c0f10c521ef44f582d9000a17143bf89710f9e2b640a18b0b0622099a002c6290f8a289c58f87bd0e3616740e281cf00261c4c29b84ef0ee2001417941bf91c61fdc476821f11e102061718081037b046404dc5ab0135044e0a183fd02dd004e0a4801307fa104403540138916094405f837d002629ea078c4b1076d021638f814a8103038c07d80f106d2010404081130b3212243e480e9010903ee1b480fb0109038e16c8c24811712b41c183b50116038a07ac369036203d416782a683730da41834159810e00241ae8a6f0e5216cc0ac41b5953e0352007c00f08790036007800c834b003c12541a1801e2ce20cfc00f080105b6007816c832f003c55c4189801e2bd20c0c00f175905fe00789b482f3003c57e4177801e20820b9c00f12bd02ee00780ba810f003c0434167801e242a0a2c00f11c1047e00788ae8237003c4964119801e256208bc00f12a10446007893a81cb003c1ac40c1801e2322054c00f11ed01464f58a3112e21014004871b145e1eec3e38a230e161a5416d8b811392209c0e5818b0e621ccc39a86db0baa014444582210a12069c06083508137003c48e4055801e242c41088f716ca09fc1898a8314de28540548c1101d60e1c11e83db0e0609a40288055043a2fbc04d401b8e1611942a08721106221ac3b8801a813b1c2c23280e5013a284a082c3410e25039e0d7801881cb039418c872080e719cc16781b1097626f405b8073002d0396385846514261c8443583c50492006a066c0ed0f7902c60c08a62815b229401488ec80f719cc0d889bd088101d61968507019a0f62026c32d0a0e033408b4019866602b2007c00f0e86003c03a8019058a01ec007866902fe205c0268173082e109a03dc00f068a19a407287db0311006603d80190331019e06a800700cd01ee00780750cd2176403d80191422039c03a800f0cd2176403d80b100321fa442a40e78032036e5b488be80f72b6c00740758892035403a800f058a00640828483007101d6224812f01a203544ca80771322112400c807b032d0066007801904f217643f08075001e19a42ec8065081e0442069c1ad06e20e7a058c00f0cd211ac2f08765061a1eba056c29f0739014e1fb85690ada098c02982188143056c10c408d8a7e0f32045c25f083d01d63a1800e80c3256c2e0401386220482007c01301aa003c097847b00260354084806101160c02036c4fb0d35018600980d5001e00e403d84828027003c009816300c1004e1778061002601d4036890512a601c627585370e26028443b82f100e21e0c3de856d06fe18a2038c45f137e047a036c4eb0a6e2b4c32a8771120617e443b819f039618a403882f10f7a0ba4036407580260184007894b0ab625240078901101a117c36c88770692209c1ad81bb039601d416e88d70c521ef44df87970f6205e4069818f02aa0fa42df821b0b8501d600780e70341004e030800f0026248c12787e480c3003c030808d11e201d45b68659015a14cc058800a811b01ec00780611296004c493890501b6176449a853912a6023416e8b3d05ed023644784e907da28f404688a880c3003c03080ad00f62ee429980b101df002c06bc8b30b5a23ba058c0db0bb2046403d812b14c20b440a0814505aa186c13a8ab700d60fb4327407b8256052403d825106fa0dcc53c407b80f6191407740ad801e004c0568bbb01ad02b619d80ee80c3018406d800f0026059c16e811b016202b208dc795120102c631487bd137e05343dd870b02362d243b88a1d0caa21fc49983e311b217e451a82f7016205dc0e5828101960dea08dc533156a046c0d285ad1175069629c81a18b5a22fa0b3c44702ce003c056c1b50159059e03080db0bb2003c00980e7111e13a41fa83ed011a01ac0f382bd03a618a435682fb0f7a02fc1ad89bf1512059a030c013001e248c49283bd166e287454f835b0a66247c09582a500c2094206bc0d7025607e20cfc4eb08be195432c887714de17e41bf82e70ada0bc43c287830eb2047e38d847905d2047a0c6c87f0f62098c0588571034605da0bfc5df152e0c320a6ca0f100d036e00780db0892042406a8b5b007211cc541830100f7290c03d83f50bc5003e0a680190cce03540078110829b111c00c86670bb2))) (q (q (ReplayFast.packedGroup 6 0x1fc2d68a250de60262019c5610c0e01440198629064a1ef43e187bb0f8e288c4df89eb145e1e5c3c88695029a12444b88a31104e03ac20280490bea1c7c50e8347084204c40b0816b0b5a271437c87050dbe01f40d3823a809324d41fc804d0d02012408581fc80671fec47e8905095218a42fa8b810f7a1f0c3dd8a3513d61e4438582810506124438f80a5029600cc51240518ac2181c40188fb123e249c31483250f7a1f1c4f5869512e228c438f8b81104e2724202807f04d61c140ad85ad0475013e01a801300060ed402888110232254c4818925064a245431487bd14ba1f3c4df8507068e2a3c453810f00de013a028c09b000600d401382ef0026181c5648629076a1ef43e187c5144627ac51787970f22289c5478491163e16f452e8971104e0b6c2748505083e0f7402685f50e3e287421085c3015e01e2026c8a907f20884129404580a21ef201ac027000600640788003004e2d8400cc19b0032293c1d2877f01e5009e00980030ac200540438125007e00e4023830104fe00243b1878d004e020c01a807708ba0f241e2804d01aa037c0038a2500c2269c11f82030eaa0ddc1d98154807b10940ee4035808e0ed401f8087151e00ec06580df038d009e04380090e520c7413f8125021201d40b2835d150603ac1c38a150bfe07f200ac0550379004e0018013002a021c01f8039010604240d9808b00ee035401283c90c7a1f4c3ec870d15461a5451285af01d62e0411c82fc802b004c0018035037a0b8c00a86290f8a289c3de89eb070611c42b08a93163e2d8448a8953114e2304481871f146225c4202826b02be1d1200ac383026e00543bf8143004e10541dd8121002d00561c1813704a214cc1dd81490caa005c00a85e9012100d600980350c521ef43e389eb0e0e1a5401e87f3028a233446588d3173a2f1c31e89c906ba1844202886f028d00f601e81bc806b004c0018383076a0382009c003006a00e4041801303dd00d60de8003008a00d402ac0e305c500d601a867300aa0e0c09b801704e2039c03983690ce61dfc02b8455077205f45f0848a80af293c035820d06e901561c184530776209420f877f069a03da022c0130005006613c819b0ce6293c0a9877f035e02dc00c403d8f7a0024612401384f2066c1c182cd002606c40d781fa802719cc05b8ab1073d00362798a5c80171084051814a800b13cc22f8629019a2762001c0050006002c0068087007e04bc023830109fa004c0848a3101aa009400387d50cae1f9432a879b06b614cc2e085bf03fe0f741838179083d004e023812f010e00e41bc8012801b000c06d8607000a000c02a803d001602ec27e8045001900f601e892280ab000c06d80030176001400189670c52261c07784230f7a27ac1bc810d137e0e045178aef00aa24cc4a988c10052108445380cb05861b3202ac7bd13d613f431f8311137e06e43d9805508ee11fc00e80290b5a098202ac5c50165007606585ad112900462d688b8800700140018087007e04bc02380110212049c003803b0cae19541ad82d304550046023812f010e00e41bc801105de004e06a80df000e29ac32b87d50f3617044f88a1d04820232008c12f010e13f401c803f0602067413f831d0fa61f541ec879b018a13544f880d5000e2b4c36c8ba10179000e0f18005003a000c4a488d71246045c4068901064a18a452e87cf0f7a1f0c3e38a230a0a141c4f587970f221a5416d882701d6156c4a58b490e3e10841e180af0dd610945128c090b85000e3038005003a004c17781e30c521ef43e187bb0f8a26fc51787970f221c2c513868d007a01140bb81450232059c4f88071104e21fc0e5807f000605ec39886f30e7e1b0c02a848f02e6062436c8a1d00220d6c51285ab0de20b4c1d4847701f2047a02ac9f1137e04440cb81a102fe2f44036818c808b18a43e2868d0f7a27ac4df860709fa261c1c082270c7e0fdc111804511b2233443088270786062c1fc86b50806221c23b847f03463072022c7bd13d613f431f87c50d1a0fdc11389bf07021e5c1778653051a240c5e98b0b0bea2b4c042403d8c521f1c34a87bd145e27ac468811b1006249447d81a515422bbc4f88325043e209c43f850103160fe435a80490442068c4cf40138026235c08b82d911d9004e0f186290f7a27ac0098163007a15d402a403d82360024473401d800a0de401e82ef15a2011431487bd0f861eec4df89eb0f221c2c0a6801d1292235c08b89310e96124425486810ab6252c38f87b1014a055c4c6818e805f26fc2798a59005d0076002803d15a2011431487bd137e05343e2868d13d60de4303836900ca13f44c3810d0c7e088c4698933126a0c44196812d072e015c2d581950039011601e800515a201144a5855b101a045c46b83791692195c0c286290f7a1f144f58a2709221cec38f816b0dbe06a41778029134a02b44c28114808b18a40228119010205ca022c7bd13d613f431f8311008902163d88085079a11841a9824107d501161b48029016100f617a8379000a00f43f988d1028a236446588db0c5213f44c387bd14460b0418f85cd13d614f419082a10db100f601e82d9037900f6473818101521fdc47788f10c52089c3de87c306d626fc4f587910a7a021431f86d90e7a062c14685ab048a17f43d84005800a00fc09780390182) (ReplayFast.packedGroup 6 0x2e00282ad030e0002004c8a7057e240a002c005002202a40b38189150500160028011001223bc4818317003224942798a5a8013001400885bd00160024314400b8002001400988e701ae13cc2cf831114b500261ae87bd0f8e002c4f586950ee627f41a486d900122164236840503e5001600a80190022005c40888ef12062df44928317003624cc31484a90c221ef43e3800b0e0e1a54002814680370c5c408811d114e254c50c87cf0f8e002c34a84210cae03ac18c4017802216ac612822f150623e200ac011002a16ac5de801680330004557800c802f004400a85ab01110056477890316fa0f044a4401380022abc5b040118892003e0008031001b2d84078400b86ba21ba001c28b0003000c01c8001026900261b285f0800b15245bc40038892000600082ad0012003401f800300760ad41588133021209e4339819b03c219cc3bf816d035e2ac402e83a08007000c0068077007200fc04380090002002c0ba81090366020c1e48005008e11745c080d5004a25c43e987dd154606dc0c18a250502054436c4005800a0e0c549400b801a00240058198801b0b8c00480010572023c0b8800b114e000415c808f02e20034005c67304f223ac0a781b100ba2ac2004c00308a20b8c00082b90022000404782b900060b741bc80fb037a0bd461280090ec61e0c26a800b1266245455a895314ea1dc42fc81bb0d8229341ea8a8b014215c2005c5ab0982243a001c0010006004c043803f001604240d982b1000a047401d400b807e0004156867300f600ec15a813304f2034c0cd800f0082011c0c8827301962b1c00b806b0016114c11a882480270b8c00082ad00060b7403d82b900230034453400f852a0c0a001c0030072003c000803f00760ad409982b1013e0422007c00300020ab4003865706b62d52001c2e30002000c15c88a700020ae4006c5ab1139000e171800105ba00a40818003001a042c047800f05ea06f400082dd06f2181c00888ef033e249413f844a802313bc43d85ab10b2203c004878307c2017c029400f84f2040c1be84ab18262ac421f84310c361dfc0a08022801b000416e82ad0129000e16e844f006e023c465400180260004043803f000604240d980058072049404380d5004a001c4b887d50f3617040ae85bf10ee287436c824107d2132c0dd818f09a5000e0008039007e021c00a80130006001403b8541001a011c2798083012e032c01d801903dd00360008039002a000c041800d010600e401981ee800b000401f80150026001402380290076032c005400d80b607ba005c0870d261d544c5845f024a035401280071016269c2df832b065a0a040164005800600543398027095a032400e80348003004c00185610c0e002c00681bd05c6003c002862914ba1ef427980010079003e3038447064a003c4088933122a18a452e87cf0f7613e400d809d0841003e22384710ac2181c000c6290f8a288c0078a270002209c06780451475003e19287bd0f8e27ac5178695159a28c44b8802110ee209c05584f70db603640a540058ff6001447d400d85c600340788b61001b002c00980030022003c0064011802a004c001809b01fa003c31487bd0f8a289c58f802b1591003e256812b03d5003608c8925001a240a005c2e3002a004c001800f037a004431487bd0f761c2c005803d003e1b2c3ff802f1219007e403802b123d002e0de805b00150046009800f037a004431487bd003e00f64088925005e24ca00fc1bd003e2d82008c013001e06f400a80030066002e00886070c521ef43dd87c513d6289c5668b1f16c224cc48a8953013a1c7c00540338ce6066c13c8a4f007a14840d78c19006500f60cd877f00d6073c02c403384f219cc00b803308a610cc41240118ce603d2007c0150026000c008836d003a003c0de805b0c521ef43e28a27163e259c015c9bf01da1a4a007c555035a19cc25a8101108a16440c9845502d2003a00ec555035a19cc25680b50b222acc3d34011837a00540098003007a010c31487bd137e0044453802b1249004600f86290f7a26fc008801d0d25010e33981b1009609c45028c18803f2b44279845f0c5227643de801f01d900f60018673095a032401e852114421dfc13b878f0af6162457180ff087e1df201ec4ad019200d63398247090e005c14f804304e2048c07380e9094d0046568801080671dfc5604015802a0c040538013007e021c18e827f006a011c2798032806b004c01f8083010e00243b1803900d2000c3398013007e009c043831d04fe0d3c05f82910e1e1c2438680d5004a001c3cd87d3183616fc267864080670354012800709a6019a013ca2104ee14843bf8621086a15dc07f40198ce6066c527814e8027004c01382ef0066021c01f8039008e0064084803500ee0354012800712e21f4c3ea81b70f360a042e089c91702195c04981ff06b6084c183830f0286039201ac033010e00640d98109007e000c2b0848f076a0354012800712e200d43ea87290f3603ac32b86550b7e0d7c01e4019806600e401380030032104a01ac9eb0f2e18ec2df84e9041d00ce171802705de004c0018035009e00cc408811912a6240c4928933064a12a431487cf0f7a1eec51185cf13d61a0403182da806700cc0bb8167023604440b9862917021f0c51a879105020a0c41389c905ca)) (q (ReplayFast.packedGroup 3 0xd6c1af87590f36007c0bd85c10076070400180c30d25002e0028039001e000404181ef00160052000c005001e00e40008412801f001418080a7001b001401081988013021c002c1bd0892003400b8019159613cc22f800f00820044002801d0026064405f80b90e2a27641ad80090db20bb200bc019001e001400ac01d0172008c00b877f004e0f440b74001802a000421c877f01ba006a000c13f0001009e11280008047167c00040218062000200fc775000100762d2800080372c94000400380060a2200bc339000100560e8800080270b1c000400f801a002e09d8000800b1124006800f000a002c00485ab0271) (ReplayFast.packedGroup 1 0x800505510006000800501a10006002800b027a0014004800d0212002c0008047001e0bbc06a8025000e19544098657020e15142a187d30faa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464016 : (runProg 6 (evenMask 217) (s2464016,get4 s2464016 0) p2464016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h63 h64 h91 h100 h113 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2464016 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3916 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1009,(R u6 Z1923 6),Z2829⟩,⟨⟨(R u71 Z301 71),(R Z4003 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1225 57),Z2154,Z3320⟩,⟨⟨Z507,Z4094,Z507,Z507⟩,(R Z1452 u61 61),Z2343,Z3524⟩,⟨(R u7 Z701 7),Z1595,Z2470,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3935,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1967 7),(R Z2911 u116 116)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4022,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1320 u89 89) u122 122),Z2203,Z3375⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,Z1491,Z2368,Z3602⟩,⟨Z755,Z1639,(R u52 Z2601 52),Z3816⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3961,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z424,(R Z4042 u115 115),Z424,Z424⟩,Z1395,(R Z2271 u100 100),Z3425⟩,⟨⟨Z613,(R Z4135 u117 117),Z613,Z613⟩,Z1518,(R u63 Z2394 63),Z3653⟩,⟨(R u1 Z809 1),Z1748,(R (R Z2722 u49 49) u61 61),Z3861⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3982,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1174,(R u57 Z2072 57),Z3301⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,Z1416,(R (R Z2325 u105 105) u125 125),Z3477⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,(R u63 Z1544 63),Z2435,Z3716⟩,⟨(R (R Z947 u81 81) u115 115),Z1858,Z2794,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3921,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1025 u5 5),(R u70 Z1940 70),(R u52 Z2860 52)⟩,⟨⟨(R u71 Z309 71),Z4007,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1237 u27 27),(R (R Z2167 u105 105) u122 122),Z3324⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,(R (R Z1477 u89 89) u125 125),Z2351,Z3563⟩,⟨(R u71 Z720 71),(R Z1612 u64 64),Z2476,Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3943,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z373 1),(R Z4027 u117 117),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u91 Z1373 91) u123 123),(R Z2221 u123 123),Z3382⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,Z1497,Z2374,Z3615⟩,⟨Z763,(R u1 Z1655 1),(R u52 Z2654 52),Z3825⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3968 u115 115),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),Z2022,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z434,Z4046,Z434,Z434⟩,(R u91 Z1404 91),Z2276,Z3434⟩,⟨⟨Z625,(R Z4141 u115 115),Z625,Z625⟩,Z1523,(R u63 Z2401 63),Z3661⟩,⟨Z856,Z1754,Z2756,Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3989,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1186,(R u57 Z2080 57),Z3305⟩,⟨⟨Z468,Z4080,Z468,Z468⟩,Z1420,Z2329,Z3495⟩,⟨(R u70 Z668 70),(R u91 Z1561 91),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R u52 Z966 52),Z1869,Z2806,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3927 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1056 u69 69) u81 81) u117 117),(R u70 Z1947 70),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z313 71),Z4011,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1292 u58 58),Z2181,Z3335⟩,⟨⟨Z533,(R Z4104 u100 100),Z533,Z533⟩,Z1481,Z2359,Z3569⟩,⟨(R u71 Z732 71),Z1624,Z2484,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z382 1),Z4032,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1387,Z2253,Z3388⟩,⟨⟨Z580,Z4124,Z580,Z580⟩,Z1509,Z2381,Z3620⟩,⟨Z784,Z1698,(R u52 Z2664 52),Z3835⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3972,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),Z2034,(R Z3210 u122 122)⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,(R u91 Z1408 91),Z2283,Z3441⟩,⟨⟨(R u6 Z638 6),Z4145,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1529,Z2412,Z3696⟩,⟨(R u114 Z886 114),(R (R (R Z1795 u97 97) u100 100) u115 115),Z2767,Z3875⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3993,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1198,Z2117,Z3309⟩,⟨⟨Z474,(R Z4085 u117 117),Z474,Z474⟩,Z1429,Z2333,Z3503⟩,⟨(R u70 Z676 70),(R u91 Z1566 91),(R (R Z2460 u44 44) u64 64),Z3739⟩,⟨Z972,(R (R (R Z1901 u69 69) u97 97) u117 117),(R u63 Z2814 63),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3931,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u6 Z1065 6),Z1952,(R Z2907 u116 116)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4018,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1307,(R (R Z2193 u44 44) u59 59),Z3351⟩,⟨⟨(R Z552 u44 44),(R Z4109 u100 100),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1486,Z2363,Z3589⟩,⟨Z746,Z1635,(R u114 (R u113 Z2577 113) 114),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3955 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z3178⟩,⟨⟨(R u65 Z399 65),Z4037,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1391,Z2261,Z3415⟩,⟨⟨(R Z601 u5 5),Z4129,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1513,(R u63 Z2388 63),Z3635⟩,⟨(R u1 Z795 1),(R u114 Z1736 114),(R u52 (R Z2668 u50 50) 52),Z3854⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3976,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R Z2060 u100 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z451,(R Z4057 u115 115),Z451,Z451⟩,Z1412,(R Z2299 u61 61),Z3454⟩,⟨⟨(R u6 Z647 6),(R Z4156 u115 115),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1533,Z2421,Z3710⟩,⟨(R Z919 u27 27),Z1812,(R u114 Z2790 114),Z3879⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3997,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1207,(R (R Z2140 u44 44) u58 58),(R Z3315 u127 127)⟩,⟨⟨(R Z500 u27 27),(R Z4090 u100 100),(R Z500 u27 27),(R Z500 u27 27)⟩,Z1440,Z2339,Z3517⟩,⟨(R u7 Z694 7),Z1587,Z2464,Z3749⟩,⟨(R Z1001 u116 116),(R u6 Z1914 6),(R u63 Z2820 63),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3917,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1013,(R u6 Z1924 6),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨(R u71 Z302 71),(R Z4004 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1226 57),Z2161,Z3321⟩,⟨⟨(R u91 Z510 91),(R Z4096 u115 115),(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1453 u61 61),Z2345,Z3545⟩,⟨(R u7 Z703 7),Z1601,Z2472,Z3759⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3936,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1968 7),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4023,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2217 u105 105) u123 123),Z3376⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,Z1492,Z2369,Z3608⟩,⟨Z758,(R u1 Z1644 1),(R (R Z2620 u49 49) u59 59),Z3817⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3963,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1126 7),Z2011,Z3198⟩,⟨⟨Z425,(R Z4043 u117 117),Z425,Z425⟩,(R Z1400 u27 27),(R Z2273 u100 100),Z3427⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,Z1519,(R u63 Z2396 63),Z3654⟩,⟨(R Z814 u49 49),Z1749,(R (R Z2726 u49 49) u61 61),Z3862⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3983,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1176,(R u57 Z2074 57),Z3302⟩,⟨⟨Z460,Z4077,Z460,Z460⟩,Z1417,(R Z2326 u125 125),Z3488⟩,⟨⟨(R u70 Z661 70),Z4163,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u63 Z1549 63),Z2437,Z3718⟩,⟨Z951,Z1860,(R u114 Z2796 114),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1027 u5 5),(R u70 Z1941 70),Z2862⟩,⟨⟨(R u71 Z310 71),Z4008,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,(R (R Z2168 u105 105) u122 122),Z3328⟩,⟨⟨Z527,Z4100,Z527,Z527⟩,(R Z1478 u125 125),Z2356,Z3564⟩,⟨(R u71 Z721 71),(R Z1613 u64 64),Z2479,Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u7 Z1977 7),Z3097⟩,⟨⟨(R u1 Z376 1),Z4028,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,Z1499,Z2377,Z3616⟩,⟨Z772,(R Z1661 u49 49),(R u52 Z2655 52),Z3829⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3969 u117 117),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1139 71),Z2025,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z437,Z4049,Z437,Z437⟩,(R u91 Z1405 91),Z2278,Z3436⟩,⟨⟨(R Z627 u69 69),(R Z4142 u117 117),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1525,Z2404,Z3663⟩,⟨(R Z868 u50 50),Z1760,Z2757,Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3990,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1187,(R u57 Z2081 57),Z3306⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,Z1421,Z2330,Z3498⟩,⟨(R u70 Z670 70),Z1562,(R Z2457 u44 44),Z3733⟩,⟨(R u52 Z967 52),(R Z1874 u5 5),Z2807,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3928 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,(R u70 Z1949 70),Z2887⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4012,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1293 u58 58),Z2183,Z3337⟩,⟨⟨(R Z549 u44 44),(R Z4105 u100 100),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1482,Z2360,Z3570⟩,⟨Z735,Z1627,Z2485,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z383 1),Z4034,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1388,Z2255,Z3390⟩,⟨⟨Z590,(R Z4126 u115 115),Z590,Z590⟩,Z1510,Z2382,Z3625⟩,⟨Z786,Z1704,(R u52 Z2665 52),Z3837⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3973,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1150 71),Z2045,(R u63 Z3231 63)⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,(R u91 Z1409 91),Z2287,Z3443⟩,⟨⟨(R u6 Z641 6),(R (R Z4153 u115 115) u117 117),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1530,Z2413,Z3701⟩,⟨(R u114 Z889 114),(R u52 Z1802 52),Z2768,Z3876⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3994,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1200,Z2124,Z3310⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,Z1430,Z2335,Z3505⟩,⟨(R u70 Z677 70),(R u91 Z1571 91),(R (R Z2461 u44 44) u64 64),Z3742⟩,⟨Z978,Z1905,(R u63 Z2815 63),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,(R u6 Z1067 6),Z1958,(R Z2908 u116 116)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4019,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨⟨(R Z553 u44 44),(R Z4110 u100 100),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1487,Z2365,Z3591⟩,⟨Z749,Z1636,(R u114 Z2586 114),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3956 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R u71 Z2000 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1392,Z2262,Z3417⟩,⟨⟨(R Z602 u5 5),Z4130,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1514,Z2389,Z3641⟩,⟨(R u1 Z798 1),(R (R Z1741 u97 97) u100 100),Z2703,Z3858⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3979,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R Z2063 u100 100),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z453,(R Z4058 u117 117),Z453,Z453⟩,Z1413,(R Z2302 u61 61),Z3469⟩,⟨⟨(R u6 Z648 6),(R Z4158 u117 117),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,(R Z2432 u127 127),Z3712⟩,⟨(R Z922 u27 27),(R Z1821 u44 44),(R u114 Z2791 114),Z3881⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3998,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1210,(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨⟨(R u91 Z503 91),Z4091,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1442,Z2340,Z3519⟩,⟨(R u7 Z695 7),Z1589,Z2465,Z3754⟩,⟨(R Z1002 u116 116),(R u6 Z1915 6),(R u63 Z2821 63),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1019,(R u6 Z1925 6),(R (R (R Z2858 u115 115) u117 117) u127 127)⟩,⟨⟨(R u71 Z303 71),(R Z4005 u117 117),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R (R Z2164 u105 105) u122 122),Z3322⟩,⟨⟨(R u91 Z516 91),(R Z4097 u117 117),(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1454 u61 61),Z2346,Z3550⟩,⟨(R u7 Z706 7),(R Z1609 u64 64),Z2473,Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3940,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1973 7),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4024,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2219 u105 105) u123 123),Z3378⟩,⟨⟨Z568,(R Z4117 u115 115),Z568,Z568⟩,Z1494,Z2371,Z3610⟩,⟨Z760,(R u1 Z1647 1),(R u52 Z2652 52),Z3823⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3964,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),Z2016,Z3200⟩,⟨⟨Z431,Z4044,Z431,Z431⟩,(R u91 Z1402 91),(R Z2274 u100 100),Z3432⟩,⟨⟨Z619,Z4137,Z619,Z619⟩,Z1520,(R u63 Z2398 63),Z3656⟩,⟨Z845,Z1751,Z2753,Z3863⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3984,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,(R u57 Z2076 57),Z3303⟩,⟨⟨Z463,(R Z4078 u100 100),Z463,Z463⟩,Z1418,(R (R Z2327 u105 105) u125 125),Z3489⟩,⟨⟨(R u70 Z664 70),Z4165,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1550 63),Z2439,Z3719⟩,⟨(R u52 Z958 52),Z1864,(R u114 Z2797 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R u70 Z1944 70),Z2863⟩,⟨⟨(R u71 Z311 71),Z4009,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1275,(R Z2169 u122 122),Z3331⟩,⟨⟨Z528,(R Z4102 u100 100),Z528,Z528⟩,(R (R Z1479 u89 89) u125 125),Z2357,Z3566⟩,⟨(R u71 Z723 71),Z1616,Z2482,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z377 1),Z4029,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1375,Z2250,Z3385⟩,⟨⟨Z578,Z4121,Z578,Z578⟩,Z1500,Z2379,Z3618⟩,⟨Z775,Z1693,(R u52 Z2656 52),Z3830⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3970 u117 117),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1142 71),Z2028,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z440,Z4050,Z440,Z440⟩,(R u91 Z1406 91),Z2280,Z3437⟩,⟨⟨Z633,Z4143,Z633,Z633⟩,Z1526,Z2409,Z3670⟩,⟨Z882,Z1763,Z2761,Z3873⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3991 u100 100),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1194,(R u57 Z2083 57),Z3307⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,Z1427,Z2331,Z3500⟩,⟨(R u70 Z673 70),Z1563,(R (R Z2458 u44 44) u64 64),Z3735⟩,⟨(R u52 Z969 52),(R Z1875 u5 5),(R u63 Z2808 63),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3929 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1060 6),(R u70 Z1950 70),Z2888⟩,⟨⟨Z315,Z4015,Z315,Z315⟩,(R Z1294 u58 58),Z2185,Z3339⟩,⟨⟨(R Z550 u44 44),(R (R Z4107 u100 100) u115 115),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1484,Z2361,Z3581⟩,⟨Z739,Z1628,Z2486,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R u71 Z1994 71),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z386 1),Z4035,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1389,Z2256,Z3412⟩,⟨⟨Z596,(R Z4127 u117 117),Z596,Z596⟩,Z1511,Z2383,Z3627⟩,⟨Z787,(R Z1716 u50 50),(R u52 Z2666 52),Z3839⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3974,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z2051,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z448,Z4054,Z448,Z448⟩,(R u91 Z1410 91),Z2289,Z3445⟩,⟨⟨(R u6 Z642 6),(R Z4154 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1531,Z2415,Z3707⟩,⟨(R Z892 u81 81),(R u52 Z1805 52),(R Z2776 u50 50),Z3877⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3995,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1202,Z2126,(R Z3313 u127 127)⟩,⟨⟨Z481,Z4087,Z481,Z481⟩,Z1431,Z2336,Z3509⟩,⟨(R u70 Z679 70),(R u91 Z1572 91),Z2462,Z3743⟩,⟨Z988,(R u6 Z1909 6),(R u63 Z2817 63),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3933,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2909⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4020 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2195 u44 44) u59 59),Z3372⟩,⟨⟨Z554,(R Z4111 u100 100),Z554,Z554⟩,Z1488,Z2366,Z3593⟩,⟨Z751,Z1637,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3810⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,(R u7 Z1120 7),(R u71 Z2002 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4039,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1393,Z2265,Z3422⟩,⟨⟨Z610,Z4132,Z610,Z610⟩,Z1516,(R u63 Z2390 63),Z3642⟩,⟨(R u1 Z804 1),Z1746,Z2704,Z3859⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3980,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u57 Z2067 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,Z1414,Z2306,Z3470⟩,⟨⟨(R u6 Z650 6),(R Z4159 u117 117),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u63 Z1538 63),(R Z2433 u127 127),Z3713⟩,⟨(R Z924 u27 27),Z1852,(R u114 Z2792 114),Z3895⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3999,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1213,(R Z2142 u58 58),Z3318⟩,⟨⟨Z504,Z4092,Z504,Z504⟩,(R Z1450 u61 61),Z2341,Z3521⟩,⟨(R u7 Z697 7),Z1590,Z2467,Z3756⟩,⟨(R Z1003 u116 116),(R u6 Z1918 6),(R u63 Z2823 63),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3919,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u70 Z1938 70),Z2859⟩,⟨⟨(R u71 Z308 71),(R Z4006 u117 117),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R (R Z2166 u105 105) u122 122),Z3323⟩,⟨⟨(R u91 Z519 91),Z4098,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1476 u89 89) u125 125),Z2348,Z3559⟩,⟨(R u71 Z714 71),(R Z1610 u64 64),Z2475,Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3942,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z3052⟩,⟨⟨(R u1 Z370 1),(R Z4026 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨⟨Z569,(R Z4118 u117 117),Z569,Z569⟩,Z1496,Z2372,Z3613⟩,⟨Z761,(R u1 Z1653 1),(R u52 Z2653 52),Z3824⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3967 u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),Z2019,Z3204⟩,⟨⟨Z433,Z4045,Z433,Z433⟩,(R u91 Z1403 91),(R Z2275 u100 100),Z3433⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1522,(R u63 Z2399 63),Z3660⟩,⟨Z847,Z1752,Z2755,Z3864⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3988,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1184,(R u57 Z2078 57),Z3304⟩,⟨⟨Z466,Z4079,Z466,Z466⟩,Z1419,(R (R Z2328 u105 105) u125 125),Z3491⟩,⟨(R u70 Z667 70),(R Z1555 u27 27),Z2444,Z3721⟩,⟨(R u52 Z964 52),Z1866,(R Z2803 u117 117),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3924,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1053 u69 69) u81 81) u117 117),(R u70 Z1946 70),(R u52 Z2865 52)⟩,⟨⟨(R u71 Z312 71),Z4010,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1291 u58 58),Z2170,Z3333⟩,⟨⟨Z532,(R Z4103 u100 100),Z532,Z532⟩,(R (R Z1480 u89 89) u125 125),Z2358,Z3568⟩,⟨(R u71 Z727 71),Z1621,Z2483,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u71 Z1988 71),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),Z4030,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1386,Z2252,Z3386⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,Z1502,Z2380,Z3619⟩,⟨Z781,Z1695,(R u52 Z2657 52),Z3833⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3971,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1146 71),Z2033,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z442,(R Z4051 u100 100),Z442,Z442⟩,(R u91 Z1407 91),Z2281,Z3439⟩,⟨⟨(R u6 Z635 6),Z4144,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1528,Z2410,Z3689⟩,⟨(R u114 Z884 114),Z1768,Z2762,Z3874⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3992 u100 100),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1196,Z2086,Z3308⟩,⟨⟨Z473,(R Z4084 u115 115),Z473,Z473⟩,Z1428,Z2332,Z3501⟩,⟨(R u70 Z674 70),(R u91 Z1565 91),(R Z2459 u64 64),Z3737⟩,⟨(R u52 Z970 52),Z1880,(R u63 Z2811 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3930 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),(R u70 Z1951 70),(R Z2906 u116 116)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4016,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨⟨(R Z551 u44 44),(R (R Z4108 u100 100) u117 117),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1485,Z2362,Z3585⟩,⟨Z745,Z1634,Z2487,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R u71 Z1997 71),Z3158⟩,⟨⟨(R u65 Z396 65),(R Z4036 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1390,Z2259,Z3413⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1512,(R u63 Z2385 63),Z3632⟩,⟨Z789,(R Z1718 u50 50),(R u52 Z2667 52),Z3840⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3975,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R Z2059 u100 100),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,(R u91 Z1411 91),(R Z2297 u61 61),Z3446⟩,⟨⟨(R u6 Z644 6),(R Z4155 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1532,Z2419,Z3708⟩,⟨Z898,(R u52 Z1811 52),(R Z2779 u50 50),Z3878⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3996,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1204,(R (R Z2138 u44 44) u58 58),(R Z3314 u127 127)⟩,⟨⟨(R Z495 u27 27),Z4088,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1434,Z2337,Z3512⟩,⟨(R u7 Z691 7),(R Z1584 u127 127),Z2463,Z3746⟩,⟨(R Z1000 u116 116),(R u6 Z1912 6),Z2818,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3934,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),(R u7 Z1965 7),(R Z2910 u116 116)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4021,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u89 89) u122 122),(R Z2196 u59 59),Z3373⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,Z1490,Z2367,Z3595⟩,⟨Z752,Z1638,(R u52 Z2600 52),Z3811⟩⟩,⟨⟨⟨Z163,Z3959,Z163,Z163⟩,(R u7 Z1122 7),(R u71 Z2003 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z421,Z4040,Z421,Z421⟩,Z1394,Z2268,Z3424⟩,⟨⟨Z612,(R Z4134 u115 115),Z612,Z612⟩,Z1517,(R u63 Z2392 63),Z3651⟩,⟨(R u1 Z806 1),Z1747,(R (R Z2721 u49 49) u61 61),Z3860⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3981,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1168,(R u57 Z2070 57),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z457,Z4060,Z457,Z457⟩,Z1415,(R (R Z2323 u105 105) u125 125),Z3472⟩,⟨⟨(R u6 Z651 6),(R Z4160 u117 117),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u63 Z1543 63),(R Z2434 u127 127),Z3715⟩,⟨(R u91 Z929 91),Z1857,Z2793,Z3896⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4000,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨⟨(R u91 Z506 91),Z4093,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1451 u61 61),Z2342,Z3522⟩,⟨(R u7 Z700 7),Z1593,Z2468,Z3757⟩,⟨Z1004,(R u6 Z1921 6),(R u63 Z2824 63),(R Z3915 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464016 ok2464016)
