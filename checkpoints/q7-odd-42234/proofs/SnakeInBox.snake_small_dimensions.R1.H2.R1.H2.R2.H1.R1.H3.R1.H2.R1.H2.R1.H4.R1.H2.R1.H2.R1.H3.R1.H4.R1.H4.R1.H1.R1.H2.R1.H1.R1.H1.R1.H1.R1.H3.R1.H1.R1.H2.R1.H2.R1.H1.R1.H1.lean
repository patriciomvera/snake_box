import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 10200743943) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 121510733455565)) (node (node (lf 9961593105864873607174) (lf 3522847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 125354526933016) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 9445746396616225063072)) (node (node (lf 7822230218758660702340) (lf 3457353) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3539315) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 14698569875) (lf 16040943791))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608580) (lf 15033171975) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 175925887369248) (lf 53332690001951)) (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 15504007363)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 8117540287063797563540) (lf 16040960177))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 12080021521) (lf 2751782947) (lf 2751782947)) (lf 14161600707) (lf 140202833862863)) (node (node (lf 12013707411) (lf 3473717) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 123157785346106) (lf 3288703013) (lf 3288703013)) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 123709622493337) (lf 679987))) (node (node (node (lf 1286289) (lf 3178773) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 15435874321) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926681079912863791333380) (lf 141302345490653)) (node (node (lf 46732801187861) (lf 3440961) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3359083) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 8265082710607389065360) (lf 15906676941)) (node (node (lf 1008894837687255184) (lf 15033171973) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103916332548252) (lf 1558297154224275482) (lf 16711876792)))) (node (node (node (node (lf 548883) (lf 140754603065534) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 12080021511) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015844126878) (lf 1008927827197329612)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 828755251310133384) (lf 139648178307096) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 47830433718291) (lf 3195211) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3424633) (lf 12684894365) (lf 12684894365)) (lf 136351858360472) (lf 186922681647124) (lf 17114718415))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (lf 5570601027) (lf 69825364451415)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 12080300084) (lf 129204361715875) (lf 129204361715875)) (lf 44535120437257) (lf 8634112179769926238370)) (node (node (lf 1261025489527685128) (lf 3359063) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3557187603) (lf 5302214727) (lf 131407546245347)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 990910679573102740) (lf 17248919761))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912548903) (lf 13422362641) (lf 6912548903) (lf 6912548903)) (lf 8338874188302428700867) (lf 1144037465621479630)) (node (node (lf 14161207443) (lf 3408183) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 136351925076026) (lf 7315234853) (lf 7315234853)) (lf 7969930299079227113608) (lf 125909316706469)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (lf 33538661720085) (lf 8781650092566125297862) (lf 7315742821)) (node (node (lf 6509830175) (lf 12080021509) (lf 6509830175) (lf 6509830175)) (lf 4094124061) (lf 136904298930377) (lf 1728691))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 16643981329) (lf 57727649128487) (lf 57727649128487)) (lf 125907840311491) (lf 141302345490641)) (node (node (lf 83418980840616371656237060) (lf 3547567) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719399) (lf 128657088397396) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 13208364209916567142438)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 4228276263) (lf 5704933443) (lf 69826438324327)) (node (node (lf 3422855203) (lf 15435874309) (lf 3422855203) (lf 3422855203)) (lf 516155) (lf 122610379350171) (lf 3113020)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 13422362631) (lf 29140078338083) (lf 29140078338083)) (lf 4228358193) (lf 1008927826794610844)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 58827026571307) (lf 116559507521576) (lf 58827026571307) (lf 58827026571307)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 5838659603) (lf 3178833) (lf 5838659603) (lf 5838659603)) (node (lf 3288719405) (lf 139653010145376) (lf 3288719405) (lf 3288719405)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3539321) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 119311307530437) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 5570207763) (lf 3440941) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077023240) (lf 59930162520101)) (node (node (lf 119307280490633) (lf 3490135) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 7449731143) (lf 130307900334251)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 1540282755446358086) (lf 140753462198480))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 704529) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 972891882211803272) (lf 125909249589412)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 12396576851988690042896) (lf 7315693645)) (node (node (lf 87046200935750735069642768) (lf 13422362629) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 499757) (lf 1117015867454554312) (lf 25233924200))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 10920940892388331929608) (lf 92369177608216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125908377215173) (lf 141302345474257)) (node (node (lf 117108525670547) (lf 3195205) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 15033172054) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 131407143297191)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 170428463464486) (lf 5839151123) (lf 69826438324271)) (node (node (lf 6644097059) (lf 16643981317) (lf 6644097059) (lf 6644097059)) (lf 1040447) (lf 999920078253867210) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 141304291852512) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 704519) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685296) (lf 69825498701915)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 927851487757353094) (lf 15772459235)) (node (node (lf 83573018345606) (lf 3342673) (lf 83573018345606) (lf 83573018345606)) (node (lf 11879702701) (lf 139653278580836) (lf 11879702701) (lf 11879702701)) (lf 15906480325) (lf 61030211084331)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 121510599237781) (lf 140203773452463))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624713411) (lf 105785658223678075989245982)) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 119309428007049) (lf 3440987) (lf 119309428007049) (lf 119309428007049)) (lf 12148170899) (lf 14966989007) (lf 131407411765419)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1540282755446259734) (lf 140753461969072))) (node (node (node (lf 368657) (lf 3391763) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 15033171985) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3522875) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 128656283091016) (lf 12685025453) (lf 12685025453)) (lf 58829174300739) (lf 61029942616135)) (node (node (lf 87421711769747) (lf 3424615) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 15101206735) (lf 15906726093)) (node (node (lf 123705863938201) (lf 704517) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 1117015867454455960) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 116558433779736) (lf 92919941079177) (lf 92919941079177)) (lf 8412670170696942895236) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (lf 1053955576194228418) (lf 127008761233574)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 1396149972701069334) (lf 14698586323) (lf 13503584176538449985582)) (node (node (lf 11476967587) (lf 139271) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 999919527894007962) (lf 210015244501054))))) (node (node (node (node (node (lf 286727) (lf 141304358756543) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 10201653272) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 121510733455517)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 126454038577176) (lf 101716705222793) (lf 101716705222793)) (lf 56629748359235) (lf 1859683)) (node (node (lf 7822230220957683957892) (lf 3490121) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3252619) (lf 12684861595) (lf 12684861595)) (lf 101716906541208) (lf 981901281160872082) (lf 17114718439))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 15033491552) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 69825498701903)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 15504007331)) (node (node (lf 18143619768329) (lf 3473749) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 139653681234026) (lf 434227) (lf 434227)) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 990910679573217428) (lf 17248936145))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 15235342531) (lf 140202833862815)) (node (node (lf 14161191059) (lf 3506485) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (lf 119310502109321) (lf 13134568226422339960868)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 136903762026697) (lf 203416228479026))) (node (node (node (lf 1417361) (lf 3195157) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 123710025179345)) (node (node (lf 83417800140907063963435012) (lf 3473729) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 123159530176596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 13208364209916567371846)) (node (node (lf 120409073885339) (lf 3391851) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 1728595) (lf 15906676909)) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (lf 103916332482716) (lf 1558295504352788506) (lf 140754200232120)))) (node (node (node (node (lf 548899) (lf 140754602934462) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 139650796044462) (lf 1008927827197329564)) (node (node (lf 1433735) (lf 3457315) (lf 1433735) (lf 1433735)) (node (lf 828759099802173576) (lf 98967321215016) (lf 828759099802173576) (lf 828759099802173576)) (lf 47834057990211) (lf 6778806307)) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 14832378013) (lf 3449251) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 1531270608053633044) (lf 17114718383))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (lf 12101532530700077023300) (lf 1876069)) (node (node (lf 1261025489527668744) (lf 3408215) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 483379) (lf 6375989323) (lf 131407546245323)) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 52232641470487) (lf 17248919729))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 1613893) (lf 1008928926708908190)) (node (node (lf 12013756563) (lf 3424567) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 936859236700815496) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125476) (lf 1712209) (lf 59930565189677)) (node (node (lf 2214830105) (lf 12080685108) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 123709622395033) (lf 15168323762))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 16644186232) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182403) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 3391811) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 120409073868947) (lf 3162479) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 5704933395) (lf 61030076833871)) (node (node (lf 6644080675) (lf 15436128358) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 121510733373595) (lf 25502253116)))) (node (node (node (node (lf 1597573) (lf 141304358969569) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 4228358177) (lf 1826911)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 11274993704) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 5838725143) (lf 3211601) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 126459138850916) (lf 3288719401) (lf 3288719401)) (lf 14832771277) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 119311307530389) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 6644392003) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077006856) (lf 55531981545509)) (node (node (lf 119309428007061) (lf 3539287) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 7449862223) (lf 130307900137643)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 140753462198448))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 1187926) (lf 96218610196643) (lf 96218610196643)) (lf 55530505150531) (lf 1843297)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 3506533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136010772) (lf 12396644407632502292496) (lf 7315693613)) (node (node (lf 88521357631641) (lf 13422862408) (lf 88521357631641) (lf 88521357631641)) (lf 499741) (lf 1008925627771322520) (lf 3080313))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331913224) (lf 98966247473176) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125908377247941) (lf 141302345474209)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 15301640278) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 130857387704518)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 170428463464470) (lf 6107586627) (lf 69826438291535)) (node (node (lf 3422904355) (lf 16644087928) (lf 3422904355) (lf 3422904355)) (lf 8523341871) (lf 999920078253867162) (lf 69826438225983)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1106006) (lf 55528894341157) (lf 55528894341157)) (lf 175926021685280) (lf 53332690034719)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 126455112319016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035937878814244998) (lf 15369789635)) (node (node (lf 86871620378758) (lf 3227987) (lf 86871620378758) (lf 86871620378758)) (node (lf 11879702697) (lf 128658296356966) (lf 11879702697) (lf 11879702697)) (lf 15906611405) (lf 59930565173323)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 119311307415701) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161584323) (lf 123710025195727)) (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 119311039013063) (lf 13134568226422340206660)) (node (node (lf 6789122479188201341064) (lf 3490139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 16040730831) (lf 129207851638955)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 12617996332616565440534) (lf 140753327751344))) (node (node (node (lf 630801) (lf 3424531) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 15033573472) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042054213) (lf 1585320401457250336)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 61029942616103)) (node (node (lf 102815008792731) (lf 3457383) (lf 102815008792731) (lf 102815008792731)) (lf 101716973625493) (lf 14027432137) (lf 15906726061)) (node (node (lf 725166411895472272) (lf 1089622) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 1794139) (lf 17181909208))) (node (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 101716705222823) (lf 10201251864) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172895966150788) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 17046683734) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 130857387475110)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 14295916739) (lf 16040943847)) (node (node (lf 12013838499) (lf 1187847) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 123709890978005) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548871) (lf 140203773386943) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 123709890928845)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 828759099802173604) (lf 128653061865496) (lf 828759099802173604) (lf 828759099802173604)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 1237015) (lf 3539273) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3375481) (lf 14832345243) (lf 14832345243)) (lf 136351858458792) (lf 1744981) (lf 16040911055))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 15301640199) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 1261025489527685140) (lf 3490133) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 972894631594852500) (lf 17248936113))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 12482723857) (lf 3154452519) (lf 3154452519)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 119311039013001) (lf 130307497681093)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 2214846489) (lf 11274616837) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 119311307448473) (lf 1859795))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 141302345490649)) (node (node (lf 83418980732527781374738436) (lf 3506497) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 102815008776339) (lf 3457387) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 5839167571) (lf 1067481769849749676)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 103915929829532) (lf 12765570287405265141786) (lf 3113068)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044446) (lf 1008927827197264028)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 828759099802157192) (lf 102265856147496) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687883331) (lf 7181492323)) (node (node (lf 47830836387863) (lf 3260747) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 128657893703776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3473785) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 1531270608053633044) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (lf 12101424440460528091144) (lf 57731139264549)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (lf 417827) (lf 7449731147) (lf 131407546245291)) (node (node (lf 10805829787) (lf 3473791) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 47834326425623) (lf 15906513073))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912532515) (lf 14227767313) (lf 6912532515) (lf 6912532515)) (lf 46734143692867) (lf 1144037465621479582)) (node (node (lf 14161240211) (lf 3473719) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 116561655005256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 972888033719779464) (lf 129757741859012)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136125460) (lf 53331750412361) (lf 7315742797)) (node (node (lf 6509830173) (lf 12482723845) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 136904298930329) (lf 2039929))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331929636) (lf 17046683665) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 117111747322053) (lf 141302345474265)) (node (node (lf 117108257235091) (lf 3490115) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 837756402579759250) (lf 3244399) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 6107619411) (lf 61030076833839)) (node (node (lf 2886000675) (lf 15704342533) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 122610245001371) (lf 25502253116)))) (node (node (node (node (lf 1204359) (lf 17249067233) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 53332690034775)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 119858042454056) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 84023517438318590189256710) (lf 3244369) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 128658162139236) (lf 3288703017) (lf 3288703017)) (lf 15906513101) (lf 61030211084387)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 117112149942421) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 97322144410151951708749891) (lf 105784551419033653416149022)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614661) (lf 59930430971973)) (node (node (lf 101715631349897) (lf 3359067) (lf 101715631349897) (lf 101715631349897)) (lf 12550840499) (lf 14027448523) (lf 131407411962059)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 1540282755446358038) (lf 130857723101360))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 193520556818512)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 50032947060803) (lf 129757741613220)) (node (node (lf 10404369013426501156891) (lf 3359079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973740197) (lf 123709085573321) (lf 13429720636300764741676)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 4094074925) (lf 1117015867454554264) (lf 25233924200))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 123709622460577)) (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 15435874390) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 130857387704486)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 170427658059798) (lf 6107586579) (lf 69826438291503)) (node (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341855) (lf 999920078253801626) (lf 210015244632158)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 53332690001999)) (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 1035941177416278150) (lf 15369789603)) (node (node (lf 86871553228934) (lf 3375445) (lf 86871553228934) (lf 86871553228934)) (node (lf 11879686313) (lf 136354877866086) (lf 11879686313) (lf 11879686313)) (lf 8707854109071898132676) (lf 59930565173291)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 121510330671253) (lf 17248936173))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 11274616849) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235326147) (lf 140202833862875)) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12482953274) (lf 4094009387) (lf 4094009387)) (lf 119310502125705) (lf 13134568226422340206628)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 123709622493385) (lf 811091))) (node (node (node (lf 368669) (lf 3490067) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 15301640209) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042086981) (lf 193520556703776)) (node (node (lf 46731190542357) (lf 3375425) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 139651399532616) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 61029808365607)) (node (node (lf 120407194837147) (lf 3506535) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 15101206733) (lf 130307900350669)) (node (node (lf 1008894837821505680) (lf 14630469637) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 52232909905947) (lf 17181909176))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 119856968712216) (lf 97318121824393) (lf 97318121824393)) (lf 8412670172896167501956) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 14295916691) (lf 17114718443)) (node (node (lf 15235063971) (lf 1105937) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 123709890977997) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286739) (lf 140754603065566) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 11275395112) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 123709890928797)) (node (node (lf 1695889) (lf 3244321) (lf 1695889) (lf 1695889)) (node (lf 792726454291169416) (lf 136349643374616) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 1677910035) (lf 3162443) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3408249) (lf 10805813397) (lf 10805813397)) (lf 136351858458776) (lf 186922681647172) (lf 16040911023))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 116560312827956) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453641) (lf 15772442787)) (node (node (lf 1261021641035644936) (lf 3539285) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187619) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 990909030104334484) (lf 16040730801))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 12483436602) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 12013723795) (lf 3359031) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 128655343566906) (lf 4094009381) (lf 4094009381)) (lf 972891882211819716) (lf 130307497681061)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 16040845519) (lf 1941613)) (node (node (lf 53328528793625) (lf 11275378728) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 136903762026649) (lf 1859763))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 15704662122) (lf 57727112241189) (lf 57727112241189)) (lf 117111747289283) (lf 123710025179297)) (node (node (lf 83418980840616371454885892) (lf 3522881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 13208337187768711561254)) (node (node (lf 120407194820755) (lf 3309933) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 6107603027) (lf 1957999)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 122610379350219) (lf 25502253116)))) (node (node (node (node (lf 1204357) (lf 140203706269886) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 12483354682) (lf 55528088969251) (lf 55528088969251)) (lf 139650795946142) (lf 995415378645057692)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 5838675991) (lf 3342667) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 14832345237) (lf 3506553) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 186922681532436) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532526851584983048) (lf 59930162520133)) (node (node (lf 119309428007063) (lf 3473751) (lf 119309428007063) (lf 119309428007063)) (lf 417811) (lf 6375989319) (lf 130307900334283)) (node (node (lf 10805829783) (lf 3506559) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 52232641372183) (lf 17248690353))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 14228267092) (lf 6912598055) (lf 6912598055)) (lf 55530236715075) (lf 1144037465621381278)) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 13422477384) (lf 11879686315) (lf 11879686315)) (lf 972891882211819656) (lf 129757741858980)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 1387137825643986964) (lf 53331750395977) (lf 7315742765)) (node (node (lf 6509830169) (lf 12483338298) (lf 6509830169) (lf 6509830169)) (lf 499765) (lf 136903761928345) (lf 25233924200))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 10920940888539839889416) (lf 17046839422) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907840344261) (lf 123709890961569)) (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 14630469718) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 131407143526567)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 5839151171) (lf 69826438324303)) (node (node (lf 3422871587) (lf 15704563818) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 120410684874907) (lf 25502253116)))) (node (node (node (node (lf 1335431) (lf 17249018081) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 14228185172) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 53332690034767)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 123156577386536) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 87421443301523) (lf 3260753) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832738501) (lf 61030211084363)) (node (node (lf 2214846491) (lf 3375485) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 121510599237829) (lf 140203773452495))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13356277955) (lf 105785658228184424664121374)) (node (node (lf 5570224147) (lf 3244337) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 59930430971941)) (node (node (lf 119309428072601) (lf 3391835) (lf 119309428072601) (lf 119309428072601)) (lf 12148170915) (lf 14027448519) (lf 131407411962027)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 1540278906820018198) (lf 1153052362329948336))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 193520556818464)) (node (node (lf 46731190509587) (lf 3440955) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 58829979623499) (lf 1892455)) (node (node (lf 10404369013426366930962) (lf 3408231) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916265447589) (lf 14027448521) (lf 15906726117)) (node (node (lf 123705863954585) (lf 14228168788) (lf 123705863954585) (lf 123705863954585)) (lf 4094074909) (lf 1117012018828214424) (lf 25233924200))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 109961363914776) (lf 101716168335525) (lf 101716168335525)) (lf 8412634141899923931268) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 15704342614) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (lf 170428463366166) (lf 102157552558725185994768402) (lf 13503516619794991923246)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 990912328639266970) (lf 210015244632126)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175926021586976) (lf 69825498701911)) (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 139653412798566) (lf 797232803100295312) (lf 797232803100295312)) (lf 1695823) (lf 61030076801067)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 990910679573217476) (lf 16040960209))) (node (node (node (lf 1122439) (lf 3260681) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 119311039013061) (lf 13134550210374361710628)) (node (node (lf 7969822190145161576596) (lf 3342687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 499771) (lf 136904298930389) (lf 811059))) (node (node (node (lf 9887797121271134814212) (lf 3522835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 15302008932) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 97926090784102505085681668) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3408193) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 14227783764) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 56631493189671)) (node (node (lf 102814874558611) (lf 3539303) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 15101206729) (lf 130307900350637)) (node (node (lf 1008894837821472912) (lf 14630821978) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916332548268) (lf 1558297154224275530) (lf 140754200232120))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 123155503644696) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 3408201) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3506547) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 14698569923) (lf 16040943823)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 123709890977949) (lf 141304358887647))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a466787c50f9215f42bd8363004232dc0fb89f519af1e0c37a4ccf999e0c843e38335139a33444fa878319ab1bd41f48cd3847e0dc2668c3fb18cd333e1b083b90fce1f2c5b38697199b27b43a489e4979300ac012870517913326176841e998b2fd44c34c1b924a2cb63e88833131d253660c8b5f1912270408289bb136a008c3e98987105a247c4cc89d9186e275407c8141027e253402a8b2d0b4a168c28b818b00e608bc1b389c587721fa24a6cc19191227040828b5f0fa6261c416891f130a20dc4d289d9186e275407c8141129a013c4e28c1b13d233246624c1996be32244e0802b004a0dec4e28ccd18361f4c4f48985130e263441b882d1062269448f89011992276461b89d50b8a3062666cb5f191227041bd89c50056009460d87d313d226144c3898d106e20b441889a5123e253448089d9186e275407c8cc9198a30664e88711095e3064665c47f047e1bea664c7670f0627d4663c3f10fed33160158029198a279438686bf18321a0c11f86f4998b26d4011869708e21bcc36885a5092608b42be802099870dfc3ef4cc186fe1f7265fc837125216c265ec7e519772fb44cb4cb98efa2e3a65bc61f19592d7e4f88b5f196b2724014802706460d3c659c8bf105e32c64ce8caf879e1fa2656c3f10ff132ae30f8c6719532f342d84ca7931624b2652cb6b0b612f464d3892896bf32244e0837f0fba27645e88c8913820dfc1f887e10b8e17344ea89e1186e2d7c6334ca3975e252a650c9e917c2279264fc2330d9d327624486e2993715e43e54c998d321f2a64bc16b019d32560148027181f0c8c6074c938466324634c8c8f8eae1b3a62ac52518a93236369859d06c9322e01580270b1d306e1248c1a90af24fc415c0811056215a644c10f13b1321e1e28392990b15b430a85e099071f1c39f4c81923e266c4a14c7f8ee61fd263ec16b076d31ee3b0807298f31d5c3da48a19316228263bcc6f0fd131d65fd8bac97c300ac0148be098e711c43664c718ec21eea637cb35117d31b659a892098d71a143714c698d0a1b9a633c61f0ff131963cb880690eb21d4419898f0fa5318e32b87f518c32fb44a04c5f860e025262ec9210cba316e417894498b324943f4883313412d7e5af89a498af22f446f4c558a4e1fd245ec99b1179314e4cd894c98a3252443a4c45988a1f42627c4710da131363b486ea989711b42cf4c49918e269c46e4c47905e262243cc99310f131164c4898b11c1310e0df840e98831fe429987f6987f0cd41d8484f8102054c427887b932a21ea61ec7d317de1fe261dc5b10a621fd261cc837134a1fe261bc02b004e30ca61ac47300e530ce2b2858a98630efc3f448c1918209bc451c831114530be27985f8985b119c2cf4c2b8f062022614c7e9184f261c612c99b1331308e41689990fd130865f688ba978700ac0138bc2983f2d2445d4c1d8c321fe260dc707183300a40128bc104dd2f7e5ef88a2982f0dc460acbd9118d304e3b386f4981315e46044c11934a1fda607c34f181b300445e4c0b89ea17e2604c5fb0be5301e42787750101231641a88c4980b1e0c4034c03923e30064168bff930e1f4a5fec83312492fee2c5895192a225d44914bf9924a2fde4a488c297eb266c48f4bf386fa1f825f8cb7311812fbe4c28bed934e26925f5c6e317d32ebc4c24be78d7e2f965c287d497c7121c3714be18d0a1afa5efc97513192f763fb8bdb934a2f6641b8bd7930a1f4a44cc9831131234e41b88d297832f044514bd588e21342481c83312052f4e2e187da97a320444fa4bcf891e16c429986e2979b24b44c589aa91f3260c47c4bcb8d1a1f0a5e4c489095d2f1e2b68627178b123c2d84bc38ace162a5e0c831131a1f525dfc837130a1f525dec6970df12eee3c187b897731f545c1cb8311792ede2b389d4976b205c3ed4bb390fe22b64b788ac97630c941e2834a975f269c4aa4bad88b61afa5d5c6850d792ea60c8860d0a1a146c3a14ba7902617343ef4ba5864626944d58837105e22ec46e88cb069a106c090837297470b9c14c4ba1884e13fc26f8461120e264c4774b9f8da21b3c28c876300e52e7636886cf0a3211d25c8c54517212e6e3cc854501292e661568744972f1dec3a24b958d0e1d243904b938d0e1d245a0872112c3265c4d3896097230c2c04a4b8f9022201a5c6c6a300412e2e0878a7e87431f241d085f297130a741d94b878f12201a5c2c94d1707266c4c34b81822604445bd4b7f86e21b945bec8cd12b725d44ad4b7b849a093c59dcb3b00192de6068858896ef0ec40df85f296eb05ac2f94b73906225425b8c10f06e52dbe22d858696db09241b84b6b96be24a25b4c82d117a0d325b3c69f0f952d9640f800c96c71df439e4b61905a247c2c44b5f906e24725a7c00d04362d3a5aec33b067a00825adc73f0e8a0b84287807296b31df439f4b57909e210e02f88211085206e40d800c96ab1a9427a874296a71a94353802096a300345a7c05f1036264c4204b4d86e22d2e4c28b49934e231a5a3c84d132624425a2c4f30c8a17c25a1c3fb0fed2d061e787e6967f116c5694b3d89de112259dc081103e26544274b39909e020259bc7e5166b20bc4ce4b3392ee269c4c24b31887a10e439e4b2f84aa1be2596c7c90af615f407c8021165708941b14b2981f21692593c2330da1) (ReplayFast.packedGroup 6 0x38d605380a10e1a13442388a5e9c6703e40a24e3199761fa2717c7d314d538b63b38e2b8fca38a665d87f49c4f029c050870b1bb538960e78e23879e388632b8e1f8fd2387661289429c371a343714e1986460d2a6e6c47f1b99385e07983649c2b104c32b4e13870a03e41c44deb9bd61f2a708c2191755383e10c86be9c1b1cdc1db4e0b97b61fd2704c1cf0cad381e06f834e9c0b1a14701c2490dc9380641b897706461f0a6ffc9ab1bfb262c4654dfb935637e64c589589bef08641a58bf1175937d64d78df397fa161a6f8cd270fa9377e34f873c9b67184c6d8465f8c26021c0418df114de193c32f8ddf1b6537c603280610c2218f43074cbf88fe32fa6f7c063137e07ec11b4ded926225244674deb803600743544de99256266c4bc4de78aca12245b5c45b0b622dac2c34de5814e028404389ff00ca26fc24f847b09952e364ff89bf0d422e326f1cda7147537860e787d30cae316e62d89889bbf377c33087da994b32946e04ddf80ca01843084dd581be37526eec5650b6a2f665ec89289bb713445254dd997a226126ebcda7106724c408783e9065620cc46783729bab37146e04dd38aca369a596cb2d126137166e2891c9b97372c1a64d7194ce1a1c60087490d7a252c41b897712aa35ac35580a7014a028403289bf1022358c3dc8a630ece1b8c23f84891496170c2658a4f08f610ec2b2843d1ae21f2a6b5cc0114ce1a1c6b58a5b0b9216fc5258a4f0aca345e22d8d17175935ae5378a6718021a1c355861f0e921af44a58837134a029c052806500c635ac3fa4dd18ece1ed26e7c5650b0d37363b386e29b972f4445d4dc5906e37126e4c92d105e371e4d58cb69b8b24a46d3c10f0b69318e6008a6701a2318c6d38a3a9b871c2c5f28bac9b4f1a1c3a48da7149e171c2e28a6b14961c2c6d44da78fca267441789211b82294a631c0d10d56029c052806500c6369c3b28db714d6318c3dd4d5186fa1f72631ca670d0e30045298d5114b6029c05287b510221d9c53781cf18c537062b2858898c7187c6314dbf934a20dc6dec9410cad36ee0e3865a9b7332745314db79a6e1f4a6bbc82d1aed2cce3e18b330fa936d605380a10e1e346a6a8cd5114a536ce5358db18fa636be4c28dad906e26946564dab89f217e26d4cbe50d79369e3a48a669b4b26c4473c41b106b20d44734da189f217da6cec7690dc5363e5378d7b8c3e1fd26a8c5c90b7e292c527856508b62fec3604c0194ce082c6a8882d10de23246008a6b1af6367451f82191486363c19a836306be03441dc8a530e9236946d08a3a9b4b171c2e78a4f1496159422d858b1b4731b43f64d8f8d0e082c6ce8a3f0432290c5238d8f01a2294c6d18a3b0b8e173c5278a4b0aca116c2c5891d106e25dc6b94da3947e291c6c780d114a636860878da09b1f082c05180a106c60c841f48373020a04ec51d8d8f14a5368609381250092073c52585c914b535ee6008d7b14d5367e19583729b3b0294050828c966b2cd44a74c01980235426cdc6ff0f9d366624486e69b2f1da4372445988b21aea6cac44f090212ba6c9c56f1035364608781269b1f0c846c6c10f1b170fa41b94d898896169a6c3c7490fcd361612486e69b072d2c1b94c1187e230426c0c337067200826bfc8c7134e21b26bec7490d7535ee3ec86ab19f535e64fd89bb012e035406e8b509aef26643f24d7587721f9a6b9c32b0f8535c619087c29adf0dc44658d6d905e26ac3fb4d6b8ece35825b2c5b7094a049a44bc00d112e207e4ca881e9043208422a8b649ad307345abcb570101359e23f85b69acb043c2db4d63814e029403280630f0635863b287b49abf0b1c16084209abb043c1ba4d5b86460dca6acc7270e46140426f4d578e922d026a8cd5114cd35563b48cc69aa707241f7841e9aa326646a7c7490fc935361be828c9a97036c1a64c3381be30ca6a4c1cf0cb5351e1dd841a9a8b073c0944d43850e1d9c11f86e49083210402f4d41814e02943dd4d3f8f361ed269ec3cf1a7134ee49585b69a7334943f44d37966e262269ac5651a67037c2c44d318e16116c35d4d2f902a29ba696cbfb0d7520763828bbb14c5206e40e881a9a5712242d84d279a4e263a67dc0a519f534a606f89a11a4f2ff42c44d25933a348e41789890fa5348606f834c9a3f116c35d8d1d966e253a68dc4cb1495346622d86bb1a2f25442c34d1581021ddc42a893d12e10a4e14982970bc2177c0a5814f09ba135c5a849079326241a1f0c4390a1611ea1efc3e100da0f7a689c5790be534463f48d0f932e20dc4d28b4298e315746384d0d8a2a14443664d0b8f0e342612c86f49a0f146c3b24d058a2e11d2681cacf0b922bc2680c51708f533fe3c387b899fb1e0c5314cfb80c6019405387650f7533e656e870f163133de018803313a61c243878cf593d6279c679c6970da133c66778ad70e1e2a6a677c7010e062a3a676c5cb0cfd33ae24a86f299d31f142d24ce78f061bca672c6131959338e23286d099c3157c2674cdf8f76337617f87b099b7261c3e74cd99356325662387ce920325d4480483196be20c464a89c8999f1d1c3664c19983630da5e4c6150cad253623f86fc9063253460c8b5f191227044da802313b21f4c4c28987131a20dc4168831118e269448f8999120230dc4ea80f90b8217144f089d11792)) (q (ReplayFast.packedGroup 6 0x23c2054f1b8e0a12243e78dd90b713c664ce89451d721fa278bc4030c661fe278ac7bf1d5e1fda6b6cd6d12b13c4e24c85370a8a1ed2788c6191bc13c3e30e865b0a4616c2786c6ff0fa22fa43734f0b86c60d7c0c680fe9e130efc5634b9d973a3c1e01986d09e0b14542b04d198d0a3462781c32b1e030fa41b84eff92f21f0a77ec4a30ca93bee1248b7f8d1a2dfa77cc2270d9d317e0218c5e9def1e2c77ac40510113bce18d878b0f713bc601780330b492dbe2b38b6e9ddf0d041c14bf184322fc47084eed94660252775c01d003e3a62774c5f30bea111427c4de98d0a1a1c58d4d739ae637a46d3484d932621325f8cbf106953b9e21c84f89dcb2c142e18ad099471b8c65186ba9dc71f0c6f485b09dc300bc01985a69d9f298c15e8a6b14be3a446db4bbf8f9e261c4cd89991d221f924b5c99312d52cde192834a91970e9c0b6466d820a04ec51d42bd8c1e0af42fd8a5b14a619b4531865f177e171c2e18a3b14963b3c05380a510222e3c40587dd0f760f9c3a38b37119625646dc8709147e0df45218edf86462dc276ec8110fb53b6e3a387e49cc7265c4d2c9a7134a32da4aac23f0dcd247e05380a108fe122473142bd94a619b432f80a7014601840328a4f0c22205c33f85cd0b9228ec5258a630aca12244aa8a5f014e02943dd87b90e8e1d5c3b38a670d1a0af44cd892b1ac90af648f899912c625e42c385890fda1c8c3e18457089a07cc15e8d7892ab029c052868508b61c042c3891d134e255437187670f713b664d389290b6d36064df89ff1b013b5e3bd86f29dab029c052877b18f13b4e2e18bd49da331b42c349219316248275dc78d100d19b63368bbf94a6018403287db102e204452d861114de187c75d89a9134a266c4d38999128232bc5218e33177d3aee40b8a5b102232dc537466d94a601840328ebb0cda296c30885c714762044767ca6f1d9b187c0e78657128f251c4a489af1959253e4c5894e9d77029c0528ebb0f721d9c3c18a6f1d971f94764c9971823269c6084ec7926225244d787f490e3262c4384eaf9d5e26b2762c3e91d7d3b0e1f88ebe9d831cec2fc4ebf86463ad46574e0f8d0a1c0c7074ebd8ece331a75dc0a7014a1d1c3dd4eb982f6195a75bc68d0ed2380a75ac99d1bfa0dca468c8e911a13ace3b38eb187e22f72757c95b0dc53ab600e80c51b553aae6188801148d3aa639d83b69d4f020c0308ea5819605b2751c9bf13fe36043e54ea1839e197274fc5b10dc63a764ad892e9d37029c05089ff010e133c2688463093d3a6619f87ca99b333643fa4e97935632b274aca630ed2299a749cdfb0fe924b63f2899d131624b42d84e91814e02943a387490f6a1dec5334e8f84aa1bd2746ce4f0fa13a263828e88999f333c3f24e8b8ece1fda71cc3351931183e32f80a70c1e028c03080650c1a19fc71c8d2e9d132f545254e3994a6295c31487f10ada32b44d4899b126e17840a38e389d0f205c5354e859b5e1f5a741c23314852f5605380a117a93a0623f85b09cff0ce43e5460f8c1e294a5fbc697164d24964928bf7069939a6385845b1cb7306c2c3460f9cb601840328e6914d616fc3074e7d821e369c1f88e7b9bda0dca73cc01b003e160a734c06100ca39a43074e778d0e1af273ac36f0dd139ce1b98b8106e1214642880809cd3295c734862914de396c33685bd17d536e63b387831c8636e25f5ca4b014e02945f587b89ce334dc3e74e6f821e39b624485b697d71d9c3c18e4314c61c142448beb0f9d39ae61387ce9cd31f4c52b856d130a269c4948e5b00c2019430785c11bc5396e03080650c1939662b686151b4d32363b387b698b7073c32b8c5b0fad2efe7048a3a96bb24a43828bbe96a71974417c949128d20060328061100220543064801902a2002416ce5b14c5200672c83e70cbe27fc0328061137e296c308857910021f2c1908b5d066a0e9c52185f9079e10e43f48999133a20b441788df130e22fc20d834d039e034451d85a50b8e38ba400ce591002197c5c78a6b0fa61f1c03080650c2227fc4df8987105a26645a98a670fca1fa43a483b914be323434e869b076a05ac0104b53930e20b44cc87c70af2197c4ff89bf16a605ac2fc873b138a0ed2733c01d02d636aa731c4c9149539664088e590cbe01940308a6b102a18447318e658efa203a731cc8d075e0cd469e8a42991b299c04280630562081c10281f90fa6261c41689990fca32bc3a387491486323452f496192c21c8a730c36106ca08cc1c44e5f8f9213d45aa83ab0bf1397623586cc9cb71a5c52f4e5990220ee469c8a6a9c67028c050837f0b8e38ca72bc56d1b4d39562b187ca9ca7073c6d38e419c96195a71bc7470d9d197e72080870106197c33088031022192c53585e90fa6261c41689991c6d393e4c38e49905a2664657465f8cbe294c72086131c92393c5354e518e8e34da727c0a7014a1eec726c7471b6d3926724878314c61f6c2e385c30b7e28ec5258a5b021e073c24486570b72392e5e88940906f25543a488369c93029c05287b89c8f255441bc837132e1f92722ca670efa1eda721c7830efa298c3468a669c83197c04380830c9e17ec3284d858d0a361271fc3cf1c6138f63f482191c77268c462834a9c7329bc0428083081e32b44d28837132e38de3f483b9079e0efc5218c3f148d) (ReplayFast.packedGroup 6 0x13dc3a24a37946618342cf4a338b4a063c2cf4a2f867215f43e54a2b810e020c3254a0f8cbe18045074a27859e1cfa511c0f9027d282e00d83391415287e018802f06cd286e02280430df9285e47686e70b5b16b41ba49b583f226d2509c2191761283e2f38603137e01ca505c0f3140f0d8c1b082dd0471280e10c834a93ff0fa420c49fd8d3215e423589ef89ea11224efc5c30fc126fe39e82d50e8926e60e78420936b0b4411b49a786560fa412483711337312420c4995842e2eaa4c9c70317e100864ed80209307275c4c1498193c626024bfc9f312fd25f64fb897c92f727bc4bd497793a625da4bac9cb12e925be4e1896e929327ac4a4493d93ce24f249dc9c7127524de4e78936926b277c49a4095937e0252498c9bf1261246e4de891a807f00b401f4035936e00d246dc02311b5262e0188f0480ab00b402a4051805a0142029c02d00a5013604c804c80970264025404d806e0132025c037009502564dc80948033006404a4017802e025200ac0150129008650d80209307285c0104981944600824bfca33004125f651b802092f728bc0104977942600824baca0b004125be5018020929328ac010493d944e008249dca07004124de5078020926b287c010493193fe008248dc9fd0041022e0458020811302240104045808a0082021c043004100fe01f8020806b00d401048db936a0082046c08d00410106020802080bf236c02f400d91b60032040c93d0101209e49e8826908f25bc423482992de20a2412c96f1049245e4b78916921b25bc486483f92de20fa2bbc9830aed208e4c188229123260c448486b930621aa432c98310c920f64c1883c9213265448448a9932a22a2447c995111d218e4ca8862914f264c45348959326225242fc98b10bd21564c5885491db266c77f4435933610d205dc99b017523ae4cd893691ab266c46a485d934e2172474c9a7126906ae47481aa90a723a442948d991d2236243bc8e910ed21664a488589097252442548b1929224ea445c949126107d64ba81f48f8726043e1488192fe1f0a42fc97b0f8521764bb87c290b725f43e14577923615da21ac8eb086921664768434859b22c416641f5911607d20d5c881035502ee42c80ba90ab216c05d485390be02ea425c85d0175020642a8080908f214c040405f9096017a422c84500bd20a6423805e801b20a40064827904e0032412c8250019208e411800c97331a9c5cc4df78e1e37da789c6a11cb9328e3428ca29a331c0468c4b8180722e025bdc03b16f537ae0228f128197032c6f54ead8b023ab2733c5811ccd3c363428f0c9f071a647c14fa58b863a6a626c68d18993d4e1c08f529e8f0e047a34e118e063842685c6a31a152e6e0228b9a822b00e408a4b978d3e2e5a18bc09d062d074604d81d081cb009c07240e7804e039a10ec029043908860148220843f00a410f425180760942248c03d092111860158460974300ac5d0445f8056117a7a8c6a3165d0136012804c8097009402540e9804e03a22a9c09f0aa5154604f855081c7009c0714f0585a23d42773c0a71e0934160198d049a0300cc680449f808a127a24cc0450931126e022849a893b011424e4479806611e202ac03f00a91586053856081fb00bc07e4101805e040207fc02f01fd0c7e052831e83b7028c0ed41df8146077a028c03f00a1078605181e080a700fc0294ba385722e8a5c8c0451721046e020811a8233010408c425f8086097a12dc04304b50476020811c88eb00cc23a423d806208f20eec0a303b90976021825c84c3010c130447b806611ea23bc03308ed11f6019847c847700c411d4239806208e211bc031046d040e01781029253142c77343e180660f82463c10f0fa626144d388c712523e8e1bb8373047e1f047d0cd670df53e7e112822f05613e760e7841a9f3706443088f9980e20f925e5c4f30be125e64cd897917953e5e3d9853b0f753e565ed8c669313262c4c48d9a9f2710dc37c496592ea25927c0cf810fa509e613c84ca9f2334946c34f8f809e05127c6c9910fa53e2e5ed8d7a9f130d2c45fc98b117d3e1e3148ae092c7266c4b14f8588de1b527c1c75d0e7a142c3664f819332261a7bfc1b907613df62b68ade9ef71d643ad8072909b21340404f7989ce1cf27bbc2d505613ca62448f289c37122470d4f7587ae1fa27b9c2f705ea0dc27b8c4031edf18943fc484980be24f44244f6d8c523dae2b685b09ed31f241d84f678f6614543dc4f658646043c1ba8ded0b713d8e3f48f61984a24aa7afc68515c9207e40f800c9907320c1d748f3930623ca7aec2eb05d20dc27adc2ab075d3d661dc83ae9eaf1f046d34f55922623c64ca88f09ea7173c3f14103817e06040814f5183f208ea7a7c04f02753d3610081ff075d3d2e15883ae9e931d9c23f86f29e8f013c2e781429e8b043c53c4f43979a369a7a0c04f09a126664cd89990fcd3cfe2e787e09e7b1d9c4074f3b8df208fc1ba4f39849a1a443724f378ed21fd279ac551168f2d1c0404f33855a0eba798c20b06953cbe43681289e5b05a40e04f299e521b8a795c56d15c13ca63de85b69e4f157c3dc4f2593561fd2791c46f0d993c861db83af03062d6a63dc76318f537ae0668dea9e3f020442688b291ef264c47b4959931625643724f1d86560fec1c9440d8d2e125437c440b881a))) (q (q (ReplayFast.packedGroup 6 0x267445f8b11166e0f041a6820d1fca38245368a3513ea0394430886715f6206c414856d09aa177a86ac29b07d632bc4cb8bed1fca1fe2850c69718e527e60c58144801b1384487805f13f20032832c4fd0ca90a6e850829b1622176c1f48cb320c942f6414887f06e641c60cf80b302a541968388325078a0d34657899d132e268c6fe88d3106a0e4c7ce80ad01ca218443c8373033e054a256c54d090a12b2606c1a90c3a2ce2427c6850e061afa14dc5db05362a5c1f58a5914420c941e28caf133a265c45f88d317da0d341c987f70ff231040ba80ad217a068c427487d981a0d3214dd0a10bb60fac14d887c915b005c49d487da18641c45028a3d064a0f143128623195e26744cb88bf11a62fb41a6839307221fdc05690648aef005c4bf429b8bb60c941e29071195e26744cb88bf11a62fb459b83c1069a0e4c1c88c670fee1fe410680ad05e218940a9887d10fe219445680e505361c7c42f8577000a294486a50db91aa0e4a838c325078a41c286cc7d3146141c67ba899d132e22fc4699070a1af187c56f50d58c46189419283c5195e26744cb88bf11a62fb41a6839307221fdc0699064a1a702ac2b885b4a1a31da458e50cf8a9a196a644c5c714f5009601380251912049a866c4710da9432e238859ea19308345a850c78ae202cc2da50c588d6167a850d0a1215e2a82860c19b0cad42be657899d117e248419283c5166e284c1058b1915f615946e7885f08961a0c36850a187d6428485790c1218738fc3fc50c18c662bc2857ca97215e42f485fce3f0fed42f619283c50ee21dd41788b0d16160e4434f88d711b222fc4d18b3714261f9c1058e37161142be52c8a210bb642bc71f8c40a17721e442050af878a211c43f8caf064a26744cb88bf11a642ec1c950a1995e265c5f687f90c4618943fb83c5064a234c1c882f107262684417899d117e24842ed8c8b217242bc51e8a05108e2ce443f815301c20d442c481e7214142be49090b90ff218943fb82f118ce22fc59b90770782083485750bb864a41dc1a680d902a542e62b580d90b1142de4ad885aa16b1a146fb4c3b8c6230ea859c5310b6142c63188ca918fd42be50c8a51213a422e311908aa15b1a1c55950ab81ba04aa854c68b0d12207a853c61f20f9429634b86991616428e3b48b0ca14315a42b5881ea13f112c368509d909a214441184511081426e0ff82aea1030eec84050998aca2bea84bc9251b81425604c809d04e5424e22d870f2123161c3de8baca11f0bb417a826ca11b1f4c4c38bf5109a21444208451104615ac06c8d2688a315a422885869ffb0dcc7b98ffd0229422e62a86549767054c5d9829aa1131a1c57b508788b6163a842c5cf0fb5420e2b4869310bd420606f8f9d18af315c1a6507f8d4e0a8c39f507d8aca16d283dc10f14e141e62b2885ea0ef0c941e1907581c20d32839c019002a010a838c34d02ea0e4a81fc6d10d9a07dc81f48a991522ce2837c697191d41b634c875f0da541ae02484b2a0d31a5c367506784321b0a832c2f1109d418e29f8928a0c324442a84d279a4e1f4a82fc68f0d222cea82ec7710fed0f0619283c0a0b7116c4908586a0b315a42b5881aa0af04541b950558aea208a829ca6114522d5a828c71115a9413e349904d8ae623b2825c24704862cea824c3bb0699411e2a58654a08b073432b50438a9e1952820c6d10d9a40fe16f8236a07b34342b043c1878240ee10a834aa01315944d589af1242329c804885e8527235c49c8293072140e61f58fe2a06f096c81ac01f03ee2e72819c835136140c62a68b56a05f09247f1502d90ca21f2815c3fb06e540a6346876911da26a43fa50278a8a1262812c6970de5408e2bd846b0891408634b86cca03f14dc2b043fd87fe0ff45ab501d981a284a80dc0e520332094433501793560cac42f501581ca0d32809c865108940464b88776a01f027c04d865aa01b0c8c476491790fe245c2a8500b96122bcc30a8afe94af295c00c8015002e24d2804c82f0b6210c432a500790ba2f5a47bc461001a23d2218c4310a4616242c380d90946140c47b5005864a23b2801c7d3160940060cc80b302e605427ffc6850d163fe247bc46111de23dc40d869109213ff643588509ff723b44d448fb8d161a24342803d0b0e370422d80d911f53fe601e852911f7124400688fa9fef11742c34ff58d0a23b27f9c70d19b53fc630a8abc9fdf2aac30a8aa89fdb2b8c570861515bd3fae59c886301c53fa62b685b49fcf1f4c4c28bed1f613f967f28fe715fa18a45784fe78c32187c5774fe596222bec30a8b069fc70cac1b84fe1853e1d027efc5390a86133a7eec3e91fb70efc20c4fd9855a3c827ebc4bf0f693f564bf893d1f2225ea7e9c10f0b713f460dc816e9f9f2c643868aa09f9b31ec03984730da53f2e12c86fc9f930ab47bd873e9f8f3dec39e4fc58e8a26fc1574fc38e1a316a7e0c1bd02353efe2a1849e9b2f1a346cb4fb99f723ef6591874916313eee0dc816c9f732c8c7d98b189f6f318c52f4d7d9bd235f27dac3bf1b0d3ece34386ba9e0f00c47834fb187f61fe26c2cb191542361458f4faf811e193a326c6a7066e1f2a324c64d012219227d6c57b0d4a1f2a7d5c46d09913ea60de811c9f4f1a843794f0586c20d9c19b823880ab028402a4eff821e29f25f8c01f040a) (ReplayFast.packedGroup 6 0x12ce34282491fc623244668c53114624044ad86bb04e212cc3728747061e152c6465167984a47f2783c6890d16206a50fc45b175a0d3c3de9166939f0e043ef48cb8642004c008800f13b6232c78389d7139e25d450f896f23de279c40b87db0b92274c22d83cf2391287e46585cd0fb6205c46549cf939e287c4e149cf91963c1c4eb8817139d3c1e3e485bf1de1273e19089db021e0cd44e787dd07d20dcc467888b11a20df42b287c30b6e11fc3ed80130022003c49d88cb13b61f1c2e48f0713a6279c20a868713d625ec37986f90f22096a908c881241f222c6b24dcb8aca037c6e58da6a41b17243ed520b86fe270a904c145028206bc0ee5205839e34d48fccc810cad3b863c4809491973b844f189db00ce01ac30688cb0c26187c4fb881123f1232e4ed89e31dc2019c035860d0f92184477885c30026003c00885c712de274c8f789e7119625242448701240a481e4d0882f1c114816342802d0026004400780311fa624bc4ad86e7047e09244e3828906fa47ea465c9e713b6004c008800f119627dc90287671af626a461287e50e921dec4bd520593b61f243e380670026004400786f50de608fc23f84990122150c29e85f902da0cd47b2897491971f243e380670026003c3c186f309320244322853d101e232c2fc52018dce043482551f98f92004c0358b8f1972202c3c5878909f202540db85f8a3df1f1c7834ee18f923b844eb800f0022004c4f189db0aca1f1c019803123f247bc4e18a1f12ea0f3c90092038da2279a900c3210026004400787dd0fb60e042e7893b13a6086422d8df30695287e0348067066a0dfc1f18a1ea3ff03848f8c45d08aa2d428f7c56500260044007810f039e47c449389a31a6630c48f751f993c6276c8fe899717da32dc8fc51fd802600440078c31126e0cd48fdccaf12e947e640889f6a3ef21744cb51f58386195a8f9c53f0bed47c619080130022003c43b88d1024a0dcc06f83e923df272c19a8936a3db06c440551eb836607728f4c75307a21fba73bc21b1ced1d7e3af875d00e5479e124868f06ea47960888822a3c703e41b051e180de01b43b251df87720d928eec5b71d3b3a7437344158492043c2448709009235944978933114621dc4688271025210541bb51db888214dc24f51d9891a123c59d51d78b6e23b449551d58ace34ca8e9c1630bed47466e78aeca39f0f3c4cc51cd90be472e4ce87e69be737cc46151c98aca037c492858aa38f10dc24f51c5960e15b442f51c38c3a3f4a8e0c8ed119146fe18b8420a37b1d9c3d951bb821e2a228dcc18507692da65b488c8a36f0fa456551b5864646ce1e7834ca3630ec416983b685df0bbc0f68298a35f30fc1da83031eed46b61e7821923513ad61f883231d6a2d028d5c37323260fbc42651a9929e22fc35e91a78f7e0d2a8b2d1650d75469652d8017002a26028d1c68b064e217a5a7c213169d3b5e34f8ed6a3430f543a987e6a33f1a2c19388eca32f00f44219196a33b2d2442e837306e21a3c083810b16f5466e1e28bf9869a2fe42c451998d421a8c4bd51978a5e46560d48b38a3270dcc1798374a32315bc24085b6a31f034c194834c986b168c2d281911869463602784cc9f8b1f1c7e2518b8e1a1f428c4c017003201028c3c62d18fd46163bd86f4a30700bc01985a8a30311cc366517f8c5a1fd28bec62915e545ee2b385e097072e0c1a65179994e16da71bc20b1c6d45d646b89ab22e945de43b8932a2eb0e4438c87f6a2e7265c47485dea2e323644d1516f97fa22028b6c565152145ae8b58b3890af15e42fd85a28c6b215c31a516ba15221728b4c43f0a7a12628aacdf9194e45528b3cbf90b1545965b9885a8d03459405180a70cbe1a028b2c0a3014e19fa8b1c03d007216da8b0c8390099457e02f8918a2bb115c2c3515b81be162a8acc5bd0bf615e486550d5a1aa455e1f590e70ff1455624491538dc61ef42d85151847e3f8a8a7c3c90fd145364a28f19208621028a5c44b1b9d452617682f504e1451e16487e6a28b073c20f51438d22090c37251418872142c23b513fa1f6169a89ec3eb1f3944ee6598a1299d3170c2388ce90da144e688d84aaa26f159c2c351358902447a899c0ab022944c61758270a1ff43fc0e8512f87d6430a896c3c5064a44ae6598d20a2533094464512798de0d32892c5791fc9448e41a90e2a24311c42d2511f8ade16c288eccaf1c3a195288dcbd111f944662b285b0a22f23a44a051158a7a13e2880d1010be1444e3ab86cca2232194072510f936a1d0a886cb210d0e2c5a885c3eb22130eec7ce51078d4e1f2a4a6c23f1299441602484aea20706e40675101837217da87fc847111143f6269873ca1f7060405f80fca1e743cc3e950f98302169a87bc8d511bd43d65a58fe2a1e7263c417900e9a971f4c06f8987117a41221e1c3250786352a840c3eb064a4202878c28f0e7d0a6e873829a857f0f1c3f382bf072143762a6848509610a6e14d90dd156d43be61889a3106a43aa876c753132940ae195902aa1d70fac87150dda1ba3ec2874c0f10325439e1e089a8a1cb14242b050e3877e3e72870c4570965437e52180150032005c4ba50dd955a435630f8aa8a15f1f4c26ac98707833094618429b8536435455083c5195e265c469832507d22c1c1c9814b029e42bc4d0882f11d2)) (q (ReplayFast.packedGroup 6 0x2d241b9811106e243244c88835131a24044c388bd1a6a26f44db834d04d210621eec9db0422278c69a89c3064626f44db80130022003c1f483bb07ba260c77885c70b8a25fc4e987d32426261c4c68985132207340e488bd12022d2441a8b37069a3f8c1b9841901560994134c2691eba03944308867109a20fc02590dc9de3003c009801107ba260c22bc21124b90f761f489db1a6a270c191802f005a004c008800f0aca115c93683dd13e60e0449d8ebf1de2041493c8d4687bb0d04034806707160f741dd83e91a6a270c017802d0fa6484c4c281c3169249ac09e4457a4f634d44e189db1c9e1f4c4f985cf13a60fa41918fe306e604442b283bb137a26dc0118caf133a265c4d18921117e217c4698835245e373c59b81f10722115c22682bb16a13f46465806900223f441db52039196004c008800f0836351c1dc9202a50b1a0c42f52838a5e1b8a914c79724514a0672488de8423003c00880130422008244cc89904a149fe185840ea4fb0c1404a49c7855610141db42118422271c4fb88131a6a270c93bc5cd0fb53bc61e7803111c2237c45f885f184a0d2c3418b4104321d1c36789e6938f271c69a89c30422173477889d706460d04034806707e20f9493d927706e149ee1e78c23119149de0098011001e34d44e1926d070224ec1248241137a26dc1f8918318823c5c040897116721fdc1e78323005e00b4011837324d6044409e881f0386106c47090830eed460e1e783f1064626ac4d890c3917e37f441a834b06e209944434cf58c52430a4e3c0130022003c69a89c304221734936838112760c8c1f68313048a0dc46fe88e1110f0f3c20c42119de2275c3298d3513860c8c0098011001e25fc8c185cb13a633d43ea8987130a264445e8b49106a41d4864821107da3d7420f81d1110a221c41e89c6a1930c8c1f7811306e508461918ef113ae004c008800f12fe34d44e191830b9633d43ea8987117a41d44c28bd1131a24044e98565137a26dc108883b167212142d885b70a4a044425584b108ae113402590c924eb0f3c1a550c9937a26dc0118839842a4322108c3231de2275c0098011001e25fc69a89c32306172c67a87d5130e22f483a898517a2263448089d30aca26f44db8023138e20e441e884d090a16c42db8525022212ac22b844d108a207c1e58211069541d61e69074938f1f544c38bf5079e271a67ac9d3006600c4385870519e9438640a8806938f1f544c3898d117a24041a6834b01b226f44db8023138e207c1068211009643824e3c44d1b9d09a6187823f005a00c41348287138d49c631884850b614386421923121c1460e77880130022003c4bf8d3513860c8c017802d2306160c93889f707e249d2938c341119601a403380130022003c31e927707ce0fa4407893707ca0ec41d7816924e149e60e1813ca4ef34d44e18323005e00b493ac7d3130a26445a4883506e6041409e81c324e70f3c20d518380260044007918312fd351e1f48d46a4e30c1404a87930561460e3e98991106a26145a48d3513860d040348067005e00b41f283cf24d6460c09e526f909a22cc18b526b8646232c0098011001e041408e81b506e606ec1f49203876224da8c1cd351386232c03480670026004400781c303ae106c1f383e907e224dc4fb83b1075e05bc31e880f10160c1433982b117960252778cd351386004c008800f0b82460c2fd89350ada3bc469a89c324da0f3c19180330026004400780310f8a49ac4f98c7706960e0449d8219240549b6017802d001e05040a281af835e0472935c7c5079e00cc0188caf133a22fc623885f06961f443569202a4d31154411521d8ff2310431a4d35801e004c0088d35243949961f283b09a6b0c8c0098011001e498c69a8982a4c70f3c8954d35a4c60fbc1f683cf1a6a278c92e85c313b6274c9328cb0a4cf18748675265821e0c8c4de89b7004622fc6fe8ca7231e0d2c1ba919103ca207c6068b39090a3f4a931c3cf1a6a278c0e78323083623846fe8b7113b53f463be82b09a6b276c0878323079e34d42df85c913ae274c5b2c0df0aca47241a688bb11862f446288b649a6b003c0088013079e01a4033834107ca276c0878323119600bc492898310ae3afc1f383e907e224dc4fb83b110263f44405492581be249469a5261879e0c8c895525f99660d3292ec067006600bc03585a5230615e4306525b824e35fc1ba4a1f84321c3c50f5259a24e1f9a92bc78706021bd292ac76f1099100e201837324a7069c3fc52518ea21f92927c0ad02a14936201810b06e5492e3e98dd99bb216da924c5790b4d491e30c87f90bc20f9c0a383b0a48b1a147715243884e137a920c9c5076148fe46883749cf7043c73d8da6a47b1bec4f5520fa41e233a91dc567233548e66958948a18318848605237822616d291acdd91b4d466e06f919aa46727141b24f6f8c26203a1ffc3ff1edd48c62818dcea45f48b420d81791b8148b60be8dc0a45718f440552298f320252913c4011ee61fda8b3c2ab0e7d232e4659167130d48961f88370a44730444c25221984a1f9490fcbf511da1abc2c348cb8026004400788cb0fa625fa90ecd3d12fd2ee65dc834aa4371e1437a52198e1a08646d45217837e06e41d95215820a070c09d5213883647f669188e09dc31e2c77051ef8de6323637c878704b5) (ReplayFast.packedGroup 6 0x27dc1f8802d00ce115c4d8883502a9019e4ed821113c601741e689f6805b276c10889e300ba27dc30f83f11a6a270c19189bd136e00bc016802307ba02543e989f30b8e173c4eb89d30aca019c46488cf1bfa2fd445e888b105e23844d5922f20fa49c482184910ff60414089884302762ce40e18cc880cf0c8c1088d3513860f7402e89f700d60fc4033802f005a0dcc082813b038607740d68457136220d490144578422276c02e89f7196e278a04ac05d13ee08444f1809513b50f764ed821113c601744fb80130022003c1ee845713b608444f1805d13ee187c1f88d3513860c8c01980130022003c01885c70b9e0e044eb89d3127615944298371049227ac67989e708b6218c3b387fb112f26ac4908dce90c71bec37a847f0d063b8a429c8cf1bfa222c4d58d2b0b621fec4f5847f0ece1bea22bc9db0422278c02e89f707e20c8c11f8371079b37f46e3406b80ba27dc1f88d3513860c8c017802d0026004400783cd011e06ec0d8813b00d608fc12d8371070223447c6897e80d70f340d88d35138600b401781bb0276023c10889db00ba27dc4f1806900260044007806b063e0e041eec97f04d31f4c04ac9a5130901ae1e681b11a6a270c016802f037604f409d8195012208444ed805d13ee0fc44f1861f064626f44db80130022008c007826913a602542e383810fb2275c49d806b0aca1d9c3fd89ab135e22fc6fe8ca7105e0f2c83a837124e2410c1228b56879b084402e8d351386019c017802d001e077408e840f24fe04f409d809305fa0c1c13480950fb201ae134806b13a502564e9805d13ee0fc4108809484d334d44e18341005a00c42e78287070901ae108806b094215843dc409584d2174202ec9db042234d44e18341005e00b40098011001e0f7449b805d10a60f34467888b08ae275c4318565080a101c04a811d027a04ec2e783810fb2274c12d8ee1100e184c2a18d2b2479115e02e8d351386171c22b486390c60d04108800f002600441ee893700ba214c69a89c3005e00b444c813d112e04ea44cc863011e003c009801107ba24dc7d481b51fa2203a44bc8cb00d2019c3ec880b03724992431c3cd119e222c1a08211001e004c00883dd126e017442989db1a6a270c017802d023a04f409d85c70b9e1f644eb89d31012202c2b292290c2648e21e6c3410422003c009801107ba24dc02e885313b634d44e188cb005e00b486483cd027a04ec2e385cf0fb20e044eb89d31276225c1e788631012202c1d883af0a8e06e493e4863864626f44db8033004600c44314897868201a403383e490c70f9c202840706e60dc404a81110492091428f89eb167233cc4f390a91bed214e465806900ce07740d890dc80bb003c009801107ba24dc1088d3513860d04465806900ce00bc016897f0fa626144c88b49106a01740aa83e710a6497409e4853801e004c008897f0fa626145a483cd868201a403383e524d505561088d3513860c8c033802f005a0dcc0828b37027901764ed821113c6004c008800f12fe1f4c4c7882f130a2f445a48d3513860c8c1a0805d13ae0554131838510a60f341f6824506e10f3619189db0422278c3e98987117a0f2c83a8985169243244c7882f17ea003c009801107ba24dc4de89b700462ce48468843000e0904918837106ea0f3432a48538aca00bc016861d1e1e485483e43cb879640ea0aac0130022003c4bf87d3132220d44c28b49064605541f68f5d110d055619189db0422278c0098011001e25fc3e98987117a01744eb9075130a2d248648991106a05541b983710222124442981e524e9214e2b287d3130a2f444de89b70046423430e85b123b2122c44b825089230f2c1a5842b858210620aac21100ba174425089db13c6004c008800f12fe1f4c4eb8565130a263c4178bd107ba24dc0aa811106de0f342d8847f13c600cc016904709950f361f387d3131a256c4c38bf5119626f44db80690026004400786130c2a16bc60689351b9e0f344f5880f24521e643c6816905620eda1e6c9b700460f34348842b103d0f3679e86ea82ab0c8c4ed821113c61f4c4c388bd20ea15944c28b49219226445e88bf5137a26dc011837520fa16dc30a8c0d0c3a21ec428815511f20f346e7842516f612421e6c0d910a501764ed821113c6004c008800f12fe1f4c4c28b4921922f4469a89c3064626f44db85c513a609a41f68ef100ba001c2b8811106ea16d42db861d09122264428405d8fa6264441a898f105e261c45e89bd136e01746068b390a9a195202ec585137a26dc43183cd24ce3c7c02e43cd839a104c80a405d90c6161402e80e52365017602e83cd237d3bc60078013002209a41f689db0422278c4bf87d3130a2d24864898f105e2f4469a89c3068226f44db802f005a098c1c28ef1181a2ce42429267242a16e2778c34104c60e14007801300220f7449b826907ce084469a89c3119601a4033802f005a3bc4082813b24bb077486ec1ad24c93bc60078013002209a41f389db12fe1f4c4c28bd116920c8c4db802306ea4644124824113d6207c2b885b50c2620fe3c1880e84d308444f180130022003c4bf87d3132220d44c28b491a6a270c191834100ce00bc0168373020a20fc1348263070a04ec59bc1c303ba06c40d69202907f0f340e6921284d316141e789db064608444f187d3130a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a8877521822d5a969c0f90b454b4612a8286a42b1bfc3e780a7014626145f6921519ca19e290ac987184a2fd437f86d7014e028404b89bb010e183c3f285fb0e8e1d245278a670aca16242c392150896116c3b38a4b25a213228e3c4cf238e1342968c49f08864b3e21f873ca59b0cd41d745ad8f8216b2965cacb1d6e2b1a964c01d01fd27fe1f4832b13fe43dc1c852c7855a1d0a95fc36306be063495f52c5866a0d7c961c3d907b601ca960c3370d3a0d8c1af86cf0da2063428c92bf85c201ca900cbaf17a2454c2d885b90ee61ef42b785712401454e5d78bd122a54af61be837f00a11ac6164834700be210447689690d6207ac3aa869310354aee2e9805109954ae645889aea56f1a7436952b58a36064403950558ae64152959c33523c54ac60bf816ea55f23ac2ef917b0ff214b40d080ad02ea0bdc4238851167221fc41190a902a20cc447652ad929e22fc955d1a70d7d4aa62af85bd0ced4a9e12b86f488b31d4422c417ba086195432b854d02f62d5a952c7f71882066c1768b38a5470ce434f833714360cd47e2843f0de51b0e01580290d854a86018832d10454a7e02f89690ea94a7607980fb02dd47ce2bc91f31a253206070904519023702486c4e1121a21fa94dca3b002e006400a896ea48b0c8c922529986460dc28edc4d123b6133294bc18d01f94a56817837106e609240878a82a05f2bd48178abca5270d8c0618f0aa52302940508286a23f109488f5189810a020c04385630af216c430a8a56801f003c8c4475f801e1d7a61ac00f186941ce00790729f9b003c7e64fc9801e3f227ecc00f1fb1022e007808a9f8f003c7e34a0f801e283a044c00f011101060078040811b003c0464043801e010a022c00f0089286e0078a1a98f7003c63d4f21801e3c827bdc00f1ef53c2e0078f0a973f003c5cf4073801e01ca5adc00f16b54a3e0c8818507654a3628c8476a51718a43fa52898b8a03f2943c5c5027949f628584f6a4f3060c0b6526d8d1a217a935c2d1055d49960c2816e97730c8c5dc51958a4a465292ec69f0df948f61b0836506fa08e291cc5651cf948a630f8654969f117422a8b4ea42b261c4c6898517ea30944ad8bed0fca1fa43fb817d0596161c283884912ce1d5491087bf06d21b928dfc00f0086011437f91bea417076c33e51bf92921bde34f877b0ded412e3428217132a480c8254bab8b6e14bc2da4995975626548df504ba0962ce413682c51085480e123908f0dc9085e10b91bf841e2d428d9c10f02493316662858aa237159450fc0df143d43766598bb0a11b1a7c3c89166a0eb1e34404402f809241ac01784aea08f1e7c33e4bfb933a2d0250fc70f08b62fec50f503b891240562b686150b613f46086862b20f93e8e18a821704d93e361dd832513253d761e987e89e7b477c7c04f1f87ae036c1a94f0f8c6231fa614c56d1851287e10c8a1f0f7e2eb2778c7690fed3b862a5830f0f6934d622786890d7d33de2a584ca985318a42da49f78ece1cfa4f5cdcf124232c24f3d2630f8234ca4f1c8151015276e1fa8b5693af18a43fc49d38ada18542da49cb90221f724dec5650b6d26de2f885470e7906763c98645101d066e0cd819d0ff1232e6928b4088af1f9c1e6cc2511bd01a6179806885d307bc0f2834a80d30ba420c40339bda16da018c32f0ad623b2017c5230aa500b60e78de1004719742928550802711345a8400f805a272c465802f0062477c00740118e8e3e02007c0130022003c0118d3912fd008e03489f70026003c008802108ae0fc4009800f002200b44e588cb005e00c41b1837f12de0df449d83cd137a26dc0198023021e187c318863313c616fc2e489d713a633dc2b28049082a27ac67989e708b627cc1bb83730482091419788511046365488d919088af0fc4009800f002200b44e588cb005e00c41b1837f12de0d941dc83cd195a26ac4d88ca7106a106c0e789e30b7e276c6e989d680d30f34465802f006200b44e583630fb201a40098011001e115c1f383e9126e202477b880b1dc21df415881b9076d115e009800f0022115c0104899812a106a22bc013001e004422b8949005a272c465802f00620d8c1bf896f06fa24ec1e6889913c616fc2e489d713a623e62b284149133004c007801108ae252401689cb119600bc018836306fa24ec124837f12de043c1bb8dfd1131115e009800f002200b44e588cb005e00c41b1837f12de0f343ec803319e61e0c4f389db021e115c47c89e30b7e17244eb89d308b627cc1bb823f0df6126459bc641100d27ce46489c397ea373a47cc3cd119600bc018802d13960d8c3c189db0026003c008837f12de043c3ec845710c62266470836507723e72431cdfd194e3e8a22bc3e718550f3601689cb119600bc01883cd13ee0fc422b89e306c60d941dc87e9133a268c62388350fa6106c4f981cf2415115e01689cb119600bc01883650772115c3f44853821e0dda1e6c02d1396232c0178031079a48cc4f18457933a311c3e98bb513e50f360078013002200b44e588cb005e00c422b899d1342268c623882f106a1f4c4f9836306ca0dfc1dc896f039e106c32b83e70799115e01689cb119600bc018923287bb11542c343cd8c26204440542118772055661487d4812b308c46f406b88ba019e80980e280bb159c2c4402d80ba) (ReplayFast.packedGroup 6 0x34fc6da8d410cca193a69fc14314d61bbc537882d1a7e297c30980a7014a298c6cd8987130a30945f687f50ece3b6c3db8665103134fe0a18a6b14de184c05380a5010a021c34b86991d2a298c3cd87f51356311c3e7870514963a7c3da482d828629ac69f8a4b1d0a1c14385882c9d2b1a5c34c8e949d5f029c052806525d21b143da4d3f9d5e1bbc05380a5010a021c9488a5f0d2e3a7c69f52919d5e299c0a18a6b00c6019435587490eca39c48afc14314d6029c05280a10dfe1ed426786ed14c53ede2b38987130a30944758bed0fca3e962ef87170fe93abe0a18a6b0d3e1a645318a5f0dfe3a163778a6f028629ac3098e849ae31bfc73846ef8dde36d45318d7114963a7c0a18a6b14be1bfc3a38e709d3f029c050869b0d8a37967df84ca9b6b018c032869f0d2e1d926b8c14314d61c143e78987184a3b6c3774d6b81da17626b0c69f0d2e358a3ffcc31148d1cbe8af85508e53244c2a846ef814e02943da87ff0f75050e05380a1010e1bbc52f86970d321a6c0a18a4b093e132c362872882871bbc52f86990d2e298c0a182bd014e028c39487470e5e296c2df88170cfa293c52986130aca34ac5c6cd7712551cbe52986530dde297c34b86990e521b1c5338a6302861a0c05380a50142122439787b90fb220441468a6f147e1da46bd87091d5d1cbe3778a5f0d2e298c24486990e521b14363874709421a7434d893102860af434180850106021c3b3879d0e5e437c5a0899d1bf21b8c3758709047e2e32397c7c51982174c07985a68e53029c0528085010e1ed43dd88110f351bbe0a182bd0d06019435586ef1ad6298c39485c30b7e3e945298a4b14b63edc2448d61010e0214041872900ca0af40a186ab1f4a3edc35386a5126203cc86f80bf1ad6298c2e18a4b14a612242df8a5b0f8a1cbc94885f71296295c5e890149ac3029c05287b50ece1df43718a6f12b626b46bd47299ad61aac05380a100ca293c9798d611ad6298c37781430d06029c0528a531ae215942448db50ece1df43948e9f14de1eec30f881714b536d605380a50f6a1d1c68c4d6b8dde1aac0a1869f1ac635ac52946ef8d56050c0328db50b86292c97487010dde298a6dac6ab014e028403292f30dde298c3808d619bca292a377c6ab02860294050869f0d46358437786ed1b6a28fc96e87d90515358605380a500c601946b04de59bca110c265529194c61a9c03183410d5608ec04287471c2228fc13092909f4b1f142e192e90b4d2e369488a3e82871f1415e8143149e167c3ed80a7014a02140438811171a297c34b86990d8a34fa5c6c7db102e296c4088a6f0f8a0af40a18a4f0b463e945c68e9125e13e9603287c5057a050c527859f087a1aac7d28476a5e30214041808701da03cc51d90df039e0f3c5a083f11c5b0f3420d41438fb60af405380a100ca16149788a5f25e620442688a6f1496050c7168a631bce294a97ac1cf1b7d38b652f80a7014a018c032869f14ce1d943a48e2d0f694bce21e847a8287050c52952f18d32299c34b8a630fb6029c0528085010e204440b8a6f0f361ed452d87690e8e1f944cb8bed1af6294a977c16b0bed4bb613082869c8b029c05287470e923912975c77d14cd4ba621e8476a5cf314c49552e3887a4a3296ec0631aa208ec94852db91da23245b852158ada3fec4eb4e358192031c3e54bd597aa34e2698c91f242a29ba5eac7cd1a622f541c28a3f123e29bc05380a501420ee496d87110e1a292c52f84cf09a2124c71a87830f6a1b2c6c08a4f06ca15940688d26a5b7247c53787cd1a622f541c292db14b61f5c4c28bd1077e291c19a92dd25ca4b8c52752e5814602840428083010e159469380d1027a041408e85b513a6032406286130be6295a971c0a30142020c07c92e1827a168c064811ca5bb1b5c03080651d9e183c308869719354b6e1dc80a701461a041df8a4725b6200433c52db866a1a0405180a101060184401863d076205bc07580c502792f565ea8d30a42b20543404d318146028404180bc97ab247c53780850106021c1bd90df014e02943c187b50e8e232a48fcbd51496247c53180a7014a01943e98987130a314c5f692db0d061f1434b86a114be3b3c23b81430b3e1fd45278767242a34c296dc91f0fa626145f692db1d9e050c65652db8fa626145f68987184a4b6c0a187f50ece3b6c96e52df96720f4442150c58af6431296ec0a7014a1ed296dc7d3130a2fb44c38c25014e02943f2874725b637443fa52db8fa6261c61287e50e8e183c30f8a5b0bf6293c63c92d988961b32667c44b199d2f5648f8bd51d9e050c6d852158e8e1ed20a1c0a70146184c30f867914b502f60a18145017a04725eac0a701422f542688a4f089631e62b28c030b0d247e05380a125ae247c96c898517a2485463c8a4b25b6293c2b285b108fe133a63cc0a7014a12248a987670ed231e4533521594be48548608a5aa5b71b5c74d52d9a5ae1f3a48fd2d70f9e247c4c252d78dae029c05080870e0a471c525491f975e2fb430f8a5b01060214043862914ae028c30980a70cf217ec52785650c6218cc4fd809713761f3c72d898708962fd4612891f0b121f943f4817d0a0e0b2c4218b390eea1ba417987f6a5ab17c452b50c18c3e27ec04b89bb1b36261c4c2898f188e30945f6882f1e321f946bd8f0f18ce)) (q (ReplayFast.packedGroup 6 0xfcc52f8a670fee3b543ba8a629107055c74f8a6b1bc6047c32980971376220c42081d107a21f4c7c08991058a20d421047ff97d629bc74f87ff14d5378e5f58a6f07ea3a7c5358de318793a7e0ab85cd102e1a026f1cbeb14de18cc5294beb902a2faa6bcc5df0fca134c3a3873c97d7294c0ab86810b9a29ac2e58bea97432fd44b185870e4214ac5d04bbb814e02945dd41579af238bc0ab868114a6159451d80a701460af42e4867d1496184c6f1892b1b4d378e2b2806717ea30942c387e50896116c3a38e9e9af3055c05380a31bc6184c33e82bd02ae261c6128a530aca2fd451d8587130a2f4408785b7084a162406e86810b0a025c4dd85d709421fa43f285070596017c6bc88f5065a3ede91084609bc726145e88a530aca378a767c489240223f2757c57f0f953aae06f83cf06462da464a4637905624fc31b4ea7821a18cc2da4e9b8a6642ca61dcbd117da30ea5bac58116e9376e4fd809707e60fd459c41ab845a0d920abcddb14a6159451d8067012e26ec40b881514d629bc3e98d27130e26144c880d501ba2fd46128bed0b0e1fa43f28c310896141c16587471052210c43f815703563a6c5318e911d3f1b3452f4e9b93f6025c7878b391d2b0fcc742c7750fed06ae086863303360fd40d54ddb9a5e294c31485651d0a297c74389fb012e26ec6ed4e8594a618a42b28067102e29ac3e989871f6e2fd453385870eae4b62713c9ab135224846128ccf0b0d37c6636805c9bb71f4c6938987130a2fd45f685870fea11549574dcd80ce17cc3e583351d4d36d61dc8d389b1f0ee47c04d618772004269fc3bf0fcd346e1e88418992b0fc45b84be989ea17c2416c88303a11ffe48f8a528ccb0cac6c541c7838e195a221c443093d050e162841882070f9c7ce4067828629ac05380a1010e019c529866514c6040c527882d0d36127c3ff899d1242311c6e787cf08961c1468d47ff905a1a7434d893100ce197c3078065010e1a6473387fe905b050c535806714a619940818a4f0aca298c52f86ff00ca396c9798d9b130e30943f286b91ac1199636b86971d9d040e033860f0bf6296c0a18a6b0cbe021c0328a630206297c34c869b0d3a24c47338a470cca292c38286ef89aa1f3a332c067010e183c2fd8a5b14c6040c52f869b093e029c05084710995040e0a18a6b14a643046cd8a6f130e309408187e4899305ac1da410380ce3aac722406780ce050c53587c500ca040c527859f0992297c97486650dfe298c6da915e8ccb050c5358be500ca1f140338103149e167c26492e914be112c34186bb0e92299c34f8e9a89931f142cf814314d61a5c5318e890f9e294c4c6895b1059040e26480d100ce19940a18a6b0f8a0214041808700ca040c34b86990d36298c27c85f114ae4b5c60d805c8207019c2c284c901a2050c535806514be4bcc7138df1028629ac264866500ce01942c292f314be389c64a899d0f8a021404180870ace1f9452b87490be6299c6e681028d631d2435e44c98d6228ec33280670f8a168c527814314d60214041808700ca294c2b287d3130e2fd42c384c917d21a6437784f925a92fa60338a4f0896029c0508a5f08b6376a264c44b014e028434d844314be132422d8a4a8d63019c3e285a3149e199405180a700ce19e452d814314d6294c5ec92e480cf19940a18a6b0f8a0214041808700ca1ac434c869b0d3a13e449885f114ae294c69f8a3b00ce293c07685a7105a2fa43e940678ada1a6c34e893101521a64533814314d61a5c531809713761f4c693898717ea30944bc8dcf0fd21f94283922d068a1d3c0334d4390ca038a69fc083010a021c3e2866500ca1ac434c869b09f217c452b8a530ada050c535869714c61a7449880630562299c3e380610fa61bbc4c3898d149e25e44ad882d0b4e02fc07990df064a291c1f283b4905b050c535869714c61a0c2388a4b0e0a122437187671d5d1bbe2b3814314d61a5c53187c70d06029c05287d31a4e261c4c680d101be2fd4612895b1486161c3f487e50a0e0ee4165874706ca08cc3da8a3f0ece1c1c8a186e3084a35e2358c14314d602140418063010e297c377882d0d3e1a9c3528a631262366c0548987184a34fc86f823b1a86363c527925114a6050c5358d9b130e2fd46e080e10aca27ec04b89bb0d622d3c6b046b181c2314c34189fb012e26ec35d86b10d7d363e0438085010634fc86f8063105a1a9c11d8d43028629ac52f869f14c6366c4c386a5126219943e285a7017e344c52b8a530d0615b48064d4394be050c535882d0d3e298c6cd898d12b6261c62986ef0d06029c05280a108961aec35f8747043228fc6a187b49a7f297c0a18a6b105a1a7c5318d9b130a2fb44c38bf518a61a9435389310dde1f1434180a7014a019469f8dcd0b4e112c97486bb0b7a1d1c52d8a530f6a1d9c3be8d8e9b9b1a94353893114be1a7c5318065149e4bcc0a18a6b1b36261c5fa8d3f184a1f1c6b0820b246535860a18a6b1b3626344ad898718a61a0c05380a5014236a45d687471496132c6e687b49a7f19943e280850106021c06880bf01e617cc527805d14ad30066128f74905b1bbc52f814314d61a0c5338c010e9236a2377ca5f028629ac05380a50142019438586ff1496298c34f8d611b6a33ec3da86ed09964bcc2de88188ccb020c04386ef105a) (ReplayFast.packedGroup 6 0x228c4d5826f1af608fc609529182ae296c30f88fd17a23f4a721ce4314a548fe91f895e9c8700b452f8ed3149612243078a3b0092055c52d80a7014a073c9488a6f10221ee43b38e430dc625746288cc8a523055c52d81cf091227ec04b89bb0c3e48046de51ad8fc2183c777cedd14de055c52d8a3f005a297c7698a4b1476012415e80850106021c0e78eef148633244368bed1a5e32b452b8613224a3732664d2910251183e15e80850106021c71985c721be2d041e7899d117e46b41918cc8805b183c53792d50059347e3428d1ea5c3080413051cb83f208e28d6c0a30142020c9704e918b8a168a6b1c0d106cd2f565a090de80d70ab439f402d805a183c53780a7014a1d1c3a492eb0f6900b65358e7114d600b451d860f14de1aac033809713761bfc385870d14c6292c51f8e911ac63b5c66b849304aa294c8df87d317aa02a44c385c517ea309452787ef23d22d046e08dcf07a601aa7b7c0f906c939161e791ad239533ee1bd85c501f23e3a5dfc0671c5a1f2a515c32b252900b65df8a630c1e29bc0ab8a5b19f6204453586ff0f9e264441a802d148e018e1f490e2805b00b43078a6f00c62efc531868519f6204453586ff1b521d2453380671c8a290c5158ea3866a1f2a722c3cf177135c624791c280c7183c537802d1ae228ac0ab8a5b039e1df403380850106021c03187cb1c5a437c1e7815714b62d044d089a3105e20d420d83e71ede195a515c15714b6021404180870af2294c5158a570c2a32e46f08a6a9c5b055c52d81cf066a291c1df83e91c5a1f9a031c60f14de35c43be802d00ce0214031808700ca1d1c39f873d1c8a290c75184f7003e3eb419a82ae9d47019c2bc84f51d4539163078a6f1c8a2044535815714b61adc3e78991106a261c61287510ea6073c04b89bb04320f3c7ba92e4a5e3106c21082eb062d4b9620d842110860bac45a83169ae3299c67d8749177e298c3078a6f102235c453552d7984a353a016c60f14de00b496ac81119f7183c53786ab014e02943dc877d19f500b6527815714b62efc5318097137629ac6cd8987131e2fd4612882f25aa1d4c3a88f5d1086244c016845b1b9e294a96acbbf1ae2298a5dfd2d725aa2efc525860f14de047c355878302ae019c05380a100ca1bcc24985d508f6134296ac15714b64b5c53592d500ce0214041808725221f4c4c28b4917a20dd419087cb0af2294c4e98a56a5bb0c8c1ba52d78c1e2eec5374bbfa5ae183c5378bbb177e29aa96bc60f14de1c2c5358bbb90222eea96ac0670c1e29bc11f8cd6a59b3f4c5295291821e294a91ac7750fee0bcc74352338b52168c2bd847692ab37e44aa515f803a03f2867ce310fed43062e387e0925b187c2b2892c858b0b141658420a167141432e4fbb85860c5a74fc623219d3a1e34286e49c171d243438d870d7a0ee4105835e9ba307dc11c491f87e21a1438182491ada1b92340c9ab194e41f2307c60f147e0fc405380a50d0237443a4891f14cd3746340860f147e0fc404287f10106103c7058a431d0e299c3438dd10fee26a461289630fce1c8c1dc83bf051e4b345234dd1814e02946e84e878c1e28fc34083f1014e029448fc91f0f691a06355806300ca1d1c3b286811c7736dc53546818c1e28fc3a38e0b14860fc448f8083010a1fc420780a7014a1a043dc4e0b84320c8c4acc3cf1c762d02340c083010a021c0ab8a5b0e8e36cc52b8681066e25643f3899717da34c665b8a5292b30ee41df8f33148d247e3b3877b0fee298c4d586850e0609244ac46819bc61e7434082bd00ce018400e84f50be21d142fb8fbb07561f2a340c0671d45183e355815714b6019c05380a5014202140418063010e019430787670d0229ac3da87470eca247c521837d051634c413092a31b66295c3e58de38b0215fc4984db3997a34ba48fc3f1123e2fea698c0a501420a340fb828a8d03183c3b387cd0fe21a02697c61919591a060ab80a7014a20643dc460f8c1e3ac4535460f87e21fdc1f880a5014202144d58dfd194e318c48f8a4306fa0a34145822504c2294c340860f149d247e6fe891f14a5318e0ab8a5b0c3e294a48fc0a501420c8c94c8b71047e28ec1c0828a8d0338cc51d8f5716e1183e65380a3014215943078da70b6216d45218a3b08fe04145f9837d1dae318c09d460f9bfa22fc05280a106464a6411f82870516082c1c08e071475055e3078e8702ae293c3408a4b0b7a247a664c0d1069a03e452146818c1e34bc30786811d0d2fae3098e0a8d031a04758491f9a62294a340ca530c1e2054537881714d6055c52789fb012e247c2e08a3b0fa626145f68b4917a20fc478b810f18821a041bb82f5167120762b686291a551a064fd89bb021e46441b9832d065e207a307c0a70146183c33e881d0c7a29bc0ab8a4f0d0216fc6d98a6a903b055c527868114a6020c042808714ae15b405380a30c1e19f432885bf14d616f452585c11476184c40e92350f9d183e0ab8a4f0bf6183a40ec0a7014a2072441c7f9034a16d23ffc5651cb5055e0ab87ff0b96294c52585651d3e261c6128f5d17ea457474f8991106a055c529856517d629bc4c28c3b17da378c08f865313f6025c4dd8883216620a4421884d1112376c0e88cc90fed3a7e74f8e2ea1670f444fd8097130e26146128bed18761f9c42687530e9e))) (q (q (ReplayFast.packedGroup 6 0x1b1636292e2947f07e49354a3b8d3e46624ddc02d002e005400c8948810f33ac042c02d002a006400b8a1a810703b40674067805a317a032c01720e5018643b8926805b021c042808300ca437c0168a5f00ce01841e787470d9e082c336cc771c310cfe4ce87e8857b112c36a41578c3a16c2053c32b12f1019652980a714d61f4c4c38bf500c21d1c0328a4b005a297c03386cd137611c452740a7805a297c0328a4b057a3b4c5278a530aca029c79f8a3b067e08b43368dc51375029e529815714b60dfc51d81cf005a297c0328a4b1da6293c15e806700c226ec3a38bf50d9e250c11680a6937700b452f806700c21d1c460d2d91b9d0cfe0168d3114bd029e0ab8a5b0cda195a032c33f00ce00b452f86cf041602140418087148626ac45f806521be02961e78e1880cb291c5278cfd14d6303c51f833f148626ac6fc8921135226ec05280a70f6a1d9c460844b0b0e01943de8e0314c5291e67e8a6b181e28fc52189ab10e2055c52d8e331476073c0248cc89377290c4dd89a8948733f4535833f1a82204453780a5014e3af43da49bb99fa29ac6128caf1486303c51f870900ca298a04bc49904b61be2032c061005a297c76a8a670e9e1d3467e8a6b067e35044088a6f02ae296c6128caf014a029c3da8767012e26ec3f483d31086291c51d81cf00ca21b44388bed128a1fdc74f8dda948f33f45358c25195e290c6188a47066a1fa41dc8bf51182112c719837f149e0d846dcc0d10b1d019604b89bb00c200b452f8ed514ce1d3c3a6882910ce33f45358a43181e28fc19f80670d9e08b446084a1010a0194024812b025202ac073858504b63e4c23a4cfd94a61f340ab833f014e029467e88190f7533f619f80a7014a33f43e7898d12b636e43da4cfd867e029c052870519fa1ed26c0c33b0f9535a60e48d6898c331849144d3180ce0cfc3674ce78c321952637c74d16ad2efe024827293f733042e9493183ee1be2460c02d14be019c19f86cc8cdb055c52d80850106021c309861514ae378c6e6460f8b722f34633433f8e8e0182051c0491182381a050ce271af501863f2899d188e38bc529802d14be24c419f815714b6293c30787e5133a248465389a1105e268c41a8061045a021404180870aca162406880a106c20dfc51d810f13a6295c6f18bbe814300b452f822d02ae296c03380a301420214041808706ae1f2c6f18a570c2a274c6d3866c80c3303c51f8a4f02ae296c03389fb012e26ec03083b90f96158c637836306fe28ec0e789b90b12161c32e865708360c4c18a80dd0a06210c8ca4c6f8ac62de4527406180ce01841af836506fe03fc06187ca926324c404380850106437c4908bfa9263021c042808321be2fec19f8a4f117e294c6e7844b010e021404190df005a297c03383cf06460d2c10586d08c1f38ec307815714b61f944cb8bed1c5a28ec66088111a6229ba307c087010a020c86f8b41133a248419f860f1bde293c0168a5f00ce294c32fd14b0da1183e04380850106303c86f8321067e293c1e78b41133a22fc307838124c628ea307c321014a0284798828c867f00b452f865f14d60af4673860f14a60cfc5318ed3149612246c085a708d6021c0428083181e437c03380a501421f2c741893104c20cf41438a4704162ec46378b409d0700b452f80a50142089c10082869b03055c52d8087010a020c60790df23123536724892a99cf197c535860f235a303c033806101fa15f49684c63879e0fc45d28cac981f00b452f80a5014235325eac62318fd197e6928087010a020c32f8bd4977703e4400c37b06c5197e0168a5f0cbe0cfc5318e891ce1197e32f8d81005a297c30782331002166c79e4801805a297c307823300ce1b4232fc02d14be11ac30780670da2232c741433f8c1e00b452f80671776318c9668ce7003a11ac2bd8bf725ca303c32f87cb067e1e0c4008806981f29ac0438085010600b452f8bf721be019c368820b0b4e03446074ce798c62eec03380870932339a968c0c10f954b360168a5f014a028411392d0965f12645974c639776183c0438c630af615f49794c6394de4b3430792fb25fa318c6d652fd810e02140418bd49b5b36b44cb52fb805a297c6c0846b17ed35361198d4ca5f30f143f352f7877e3e02972c02d14be021c15e92e50b4e11ac979c93109323d42972c02d14be018497285c70b362fdc07e52e580c21f845f9838101f94b3603387caa35b171c777c3810fc12eee307802d14be021404180871da611c45358bf71196437a307ce3b147e183c9728a63177629bc0338c631dde08fc37a86f90ece11fc3fa89ab194e46b42e392cd14753bbe3078a3f25ca298c0168a5f1da62eec5378c6300ce02140438eef0ece409437a825b003e1262777ca3f0c1e4b945318bbb14de1fd44d58dfd194e3bbc2e38a3b14a64b547e94eef947e183c9728a63177629bc0428083010e1f84777837f21be4bae1f89298a5cb00b452f87070e1229ac7698a4a85870b1c161826c9c87309469f460f8c1e39c45354c138402096a307ca3f02ae296c033860f1476294c7218a63182611fc37c86f3047e1d9c5dd8a6f0c3e35ec4d58dfd194e4b562d68da6a52307dc12d4c13947e390c531802d14be294c0ab8a5b1da6292c3078a3b0092019c5dd8a6f0c3e4a44257844b0da2082c7e9892f194e) (ReplayFast.packedGroup 6 0x365a9acd0f10721409e37a90270df14d5611686d2a4cb30c455e43438686491e8578abc85530aa400b45918f3220221a1c7d3130e22f4475898517da0d0c57992650b220ee4611459195f615f42bd80210af21f243e28591248e0ebc0fc82a11f99491e1f387f70ece4d541da81b702dd164657d857d0af600843e487c500da491c1f387f70ff21d9c3099125263e4d541da81b702fe4d6c3e487c504120c1c2c88016a6ab0ab40ff8af71de24d72923c57915de15f42bd80210f921f141d783b11e9a0a9c15681f9030a056c0bf8af7002e491c57885910a8e4d522c8c5590b214d5630985430fea1bf43b48af48b231f1433c85910da1491e3e48563248d49961a18af30fa6261c475857d0af600842bc8aef0f92158c9ac8db524ca01cc9aa83af07620a9c0a3815b002e1e2440786130bc14d561a18af326b21f242bc857d0af600846da926500e61f4c4c388bd130a0f9c2038405002e1e249aa935b841608b40528aa8a6ab2d242be857b00421f242b187c526aa0ab40ff8af726b62aa4191885d0d1a4d7637a8af4a6b71f2407d8364a6ab0ed41048181047e4d529acc7c5181d4d561b292991551499603682a1075e0ed4203816e9eb322240e84c4f89ae2d5a1a1cf5915f615e49aa87d3130a2fb44c38c250afa1f243f483b924ca0ed41d781b707ce05bc95887f70ff201bc3b38613224a313c2be857b004215e43e28b990e7e4c3498185bd159e1c2c379834315e93d669aa87d3130e30942be857b00421f249ac87890f1635f400b87e7080e3d629acc7c51a9e2bdc9abcedb0e7d384e1af8e1306c94d563e98987184a15f42bd8021055a313e6a78af692c31a1c6c3874912c10da61138c4e868715f42bd8021055a164c3e485630f8a0d0c34287cf130e26344c288ed12b62fb474383690fed0d0e34287670e7e1d1c3e78da9130e082c61288ed0fce0ee41a18365155134563fb8c411a29050e165814288570b1c2155353865a090491253518efe1e0400a534f81da3a4295ad2b515321c1c58952b58dfe1c3454d402d805a4ad295ec02d25794afe01692bea58b00b496252bb805a4aea960c02d25811d7e016875e986b00b461a4fcd805a3f327e4c02d1f913f660168fd89f8f00b47e34017805a005a00ac02d00290066016801898f700b463d4f21805a3c827bdc02d1ef52e6e0168b9a973f00b45cf4051805a0142029c02d00a52e460168b9080e700b40394b5b805a2d6a932c3b5075e06dc93250078aca401a9a6c5690ad62dea5a6c70704922d343e8534b8f0a125437d5349805a019400a8019002e4d1e02286faa68b1e0c66b86f3092a019a9a1c6850dfe1aea9a0c02d0c061804039533f8f9215ec2be8363044a010299ec0f90312062c8f187c90b454cb607c932c829321140a488508d631a1c358533b8d361a744bf533985be0d922bbc02d003215da776c02d0c8a191c77653378f8a146428d85a6a66b00b41198c9f0da2146495f5333975e2d2498787bf06e94cc61248b0aa65f2f6c4eb52c3805a4b0a996d1e306c60b740c883e2a6570f3469f53298caa411439750478f3a411a456c02d003222b2993c23306c54c960c28e3a9eff06fc7bf53238f8e1be47d3830904b544e689c85b6a643168c2d385bd08ed4c7e01686050c0e01ca98ecdfb1d0d4c6e30085f6855f1d0c39e8305055d4c660168017002a006449b531787d239ca98ac02d0efa3f1c3a088090d4e0c0c1575313831e0d82988c02d08e2432c36686d11466146c16f8072a61f092438486e6a2071f1c3e281bd22054c3629e843f09ed4c2e00f84f105614c2601684ed00e617fc0ae85f2a60f0cf419d8974a60b1e644074e3b836a38ea981c67b0f5219e2980c16307694bfe37f8ab0a0331da45594895a032038a446c89511194bf6124824d0439493e2f185df0346493a97dc1bb019d4bce3a3854b0f614b9630f8de70aca26ac4d489af1242329c612882f1b9e37042d887e50fd248a422e817d091e1d4c39752e3a38e0a0e016828300a14b3629a90e4a58f045c04452a185362a8a935cdad0fc949763d9923b859e0c7a8fcc0b902a147662b28aa8a3332d0c8caccbb1a7d462612a82889947116c6514e299c52353a8c0cd3f19763ec2876c769123d426e5f688e90ff21fd42ef82f70a5a3452839c45b20a71224651c7011945408e2e484c69fff0cac76a4ff986562a8a7e5c50d09f13e4e30a86549e63159476ad1f70fc93b4e561821915193a260dd84089d0717e42f8818502d939de03686109c7703140b64e3394e6018c551400f805a00540074e2f95ce38b655889e715050f861f085f90be2061428b86109a67073c8fc8d329bdf06341f24de38aca3b8c3e1848f091a23447394ddb8646043c06f81cf16e235fc0924b6996d22dc26e6ccfd0b6111ee26684cf0a2211ea6e5c44b0999371618480649b3b498c53d4065805a01926bec7490efa2bda218c7bd086123ee2b288fa9a3f1c0468f4d418646372a698c7131af91d2e3a58e768c1700b40c080728c131824037860a842f1efc95040298052085a5a7c029169d33f601e91d899930c9491d4bf18f8e2fc262fc9e920a5303e3b0918094df10b47fc4a6b88663ffa533c68d1b39298e38190ec94bf1e1c9534a5b813e4652529c6a31f95293e35392c694971e3492e4a478d36408a521c3012135)) (q (ReplayFast.packedGroup 6 0x441615683b69d9f5394a738a65145a2b6458d89ed150a2a747679104a7eb0fc49fa54e988e650baa73cd31166a361aa72caf5152643b457b54e395ce2a448768ae8a9c305a431f85f4a7f34fe400b53dd8c7a4f72965c9ab1bf24b2a7d7c0931f5d537e2bc946d0b4553768a0946ca9b715e4a3693b3125202449f554d996262a6c5098ab0a9af44a461854d586ca0d7c1bf80fea457204c91554d3986226746fe94cca9a3261ca67cc252995343e6878c30a99b092478154cb8fd20efca64ccaf1545531e1df83cf154553161f88f9ca987043c81554c1958e2c348758a84a97f1bbc56554bd8b824b4aa5dcaf71b9e2ba2a5cc7f928c61da4a3354b781a20d929e6d3cd1649426684c8aeca89b2d0ca268ac0a96b18fc2fa81ad0cf952ce07b9374936f13cc4db54b19582187c55e54afa6323ec49c154ada6ea0e22a55c397072206840a954a99616327456954a795ea369c54154a595ee369c54254a3802a0584a50d48900e5527e244930ea93b2af41f4902ea9372b9c56f8d2b159952668078a58a6ff4dfc10e5497810a294c50d4b8397061f4273ec32b1cf952561c48a06a9271cf41828742a9232d0c561548f84a60822a46c34d155d522e0ee9286a9131e5414f873ea90f059c0445485901e51fc2f85483845e0d7aa40d2f9155951fe2a08928a8fb0b4c1b2547b8d4e0aa439f547582ba059ca3a8072a8db17c4a3685f6a8f31dec6ef5477a03a24f2a3ad07f011151ce0e783bf07d2484aa38d3eb06c93fe61918ff8a8df2bdc586946318cd51b60dc93ea8b5b16b437341af828a282c0d78140a8d72c645918fb9166a353aa34c3eb1585519e1f58ac4a8cb450423b85170be1518e1f58ac6a8c30e241b0545f802a05b2a2ec5fb1a01516e7848154a8b350ec3f48d4f1e1138ce7198aaca8af0c0c17e82e2a87b10f421c857f0e864fbc59883a90bf206fca1e5455995e2abaa29c2a50e85514657b861f161950de0df9436a1134224579542f866a50baa27c1bb001d51366bd8abca2e30efc8b88caea89732bc55a54318afe007427a9430a8930a6c56554478bfe01caa22cae915da3bc45735443831e06441b25441957a043c53a543f9d4a17e2a1ec547003145c68b88390a87730c4561538786164e1a5f2c019002e00544bd893d0e922f947d954398d061bf49e75437812206dc49485f8a86b0cac8b254338656401aa18c5f9030a06dc0b6542fa5860d92a16c98d0fa52f2e2c08bcb002950ae0db80890b0217caa14cdfb1de1509e5ba9425a82617c2a11c0150a7e4bbe2c092eea8430ba44464e178672385a882cad9153a2c6c57b91051509507e38c8390a72f0c949cb52cb958a4b2c546541d8a1610e423a502fa05e2a4aa0dcac9156a0c941c9510589124412012c025138150669f18abd15722b14546841514e9505e9f18abd1b4e29d27fdc68d1ff63bc2a0ac68d200d30866108d20a82724a421c808c9da73b4c5515019a0322ac29ffd3ff1f61504649485f0a81f10dc24c540d86f60d82a05cdfd1ab5502632285f1280f15fc2c0808ca7d702fc9f554058afe160404543e380de01c41f15403879e2abaa00c22905c54ffe81990eaa7fb267c69f53fb86760c1c9fcc2a704114fde2028407002d4fd654c8b13162a3bc46fd8eb6a7e7462c54953f1a3162a829f7c30b06061cfa9f6c1bf036e17d29f5c18102d90ace03682b29b332bec58f8d9915b94fa604980910811321e1928c8684031bf410087ca998b33143e753e78d1a1b929f2cae90d1a2b9a998d331152d4f8e55e856515754f869e786bf1a622acc10c8a9ca1a3434459053df962a1da458953dd902a19da9edc09327b3024420753d784923a4a9eac37d06bd4f2e9e58af2a7a72c2c30f8af4a7a31a8c3e553cf9bd22c543468b12a3a3474457d53cd95f2187c58753cb8c3e2c229e4c3231699467625f905f8a2211d2200d19d10ba100482f53c796f60dc29e2c06f27814f0e28d873ca78301cc2768fc6a77f0cd439f87591ef64c069619300a77b0c1c20741b5836a031408e53bb8d0e4592481c4890aca12ac4818880a7730cf41db4be98afe2fa29dbc3f707f22ce29dac2470eda1b929c1c01727054b5649588c925a94ece2bc91f3276324a42fb487d8b4e034443e53af9b9e161c2b38aeea31308948c44ced8abe33b29d6c5bd27314eae199885ca7531e3440753a78f960cdc19c8044a74b1f1c1b153a3844e2e729d0c22f06cd4e7e34b86f4a73b116c768539b8d2e021a9ccc69726214e5e1e292f9272b45c41c9539390824e4643c815081fb169451980fca71f082c86e538d89ea1cf29c5c0df24b14e168559384a713371437c538785fa1eda9c2c1bf0a8e0c2c9c1c015003225f2855c547037e0c2c00b41cb839642aa9c0c7b90f620b6c18f537f912221129bec4f5055d4dee00c8015002e008204ac3bf012a438a9bccad51b0e2b629bbc53709314dd62e0931f0b454dce1168362a6e301542e88140a61318fc984536f8f024db618d87b4a6d708040fd8286a6d30ce419b897ca6cf159477152558ee249526ecc5651bb21f3a9b2c0f506c1385670a8c66a6c34d842f953638af2344c9b0c5f102c613b4039488d879e01a420c834b09220994128888d043d42fe1f886dd217d4d7e6fe885f0d1e39ca9aec7c50e8a26fc521535b8b863b72749c7691d26) (ReplayFast.packedGroup 6 0x59566188a74a1cb1edc8728740aca715ac0715651877e0cfab27ce49156d4b4e2e292d2ac9b21049d5d0592756206aabcc7592af157464208843109a244c0e495d0ac971d1c3f75649800e0cc40f394aaac8f3decb05564586760ed2b21c30307615906192885cac7f0b7c95f563d91a20ddab1dc29d075d58e64648370ac6f43ec92451a5803246927f0cf7b0f023f826acc2ef1ab158d69778982ac67073c0715631957a0c94554562f95820c94556562d959e187c569562b94b218d2b14c09f01361972b13c2c70fcd4e367ec8579271a25fc3ad8f7b09ea4d048e9562597021b9ab11cfb11545588604f809914a21224258561f89123f4ab0ec37b150d586e22c87bd22b958666578aa687fb58441fe474b8e962cd48d05617878a1fa2b0ac7671a2157de3ad95f6ac270f64117833506bd58463a983c70fcd583e612953eac1b023427c560b8d4e55bcb0580169ac7082c6b1537d803e1a949be560b8f0251ea151c22305460b8ab04c6a509ea26fab03cc31158958166188abaac0730c455c5601986224daaffc163288e563c0c4867caaf313b452752fb867a55e497d8014abfb1a9427a956f22ce5542afdc0732586063c1b35313a62601caafcc1630bf14c0619a930100e5571e2ae95c6abef0f6418e82a5045e0b8aaf2cb1d2bca2a7aafac6551086148c32cc9130cb157ce59a8b40a71b3f644bf86a527193f66353833b1fb157c619e9578abdf2a7c58b8ab50432552c33649db87e6276a6ddc05f108624646dd55ed8ee6123c3714dbb967215446dd55eb9c122a1aaf4c5510ca9196659c85510392196268ec7511a3a56f2af3ca63166a47a2af2d4d315914d8e9a09362a8030a8ca0055e39546486454655e1866a4b0caea55dfa15e2b12aeec75909da156c23686010a39576e04d809d083d576600a88ac87fb453c1fe55d785f21d02aeac3b1075e058cae455d3931e20bc4c38c53039e42cc32e8503268557462a8865c93df1a944f755cf813e026c32e8a58ab9b188c3128b391eba210a123c2470eea3a1aae5c24904e157261528072ab8f1d6427685fd0a3957164c38c251eb9570e6129250ab8300f401d86e69a370fcc3fb4315862a346aadfc5070fc9472e16891ca93b73d744ed522da45a1fa2adec45d0ea21aeaaddc52b248556e696b89869c17314c6128e0aab6f06b4adac17f03b556ce2fd92a8ab63086435855af9c062a626abcab11aae2c4aad6c7e91a9e500aad5cac50ed22b1aad4c0f32491362e5a18aba81670cac6438d8b033e02cc5bd55a7812218fc77455a592ca26b2ad1c5f9030a1d7aad0c5c51651567e07a8366ab3b1a3c3714b298af22ca2acdc1850bf13ca63a389f69ceb122473a8f28ab33562c9a0913eab2f16043e5557d8af203ecabe4553905624642a949f791ae26ac1c887f7051e27daacac3c5064a0e42ac9c3cf1705564642891e78d22479a898c2472261154e25784b10a06154aac7d3610bea1f2439983b4ab1b0fc4592558ba682344a2bbc407080a00542bb5585ab0a32baac4c4f925dd50561919414a847508c5ba558786462a94a4f8a8aaac3058caab457787ce10142038576a7935584a044577937615dc9e488acab0b09244ce8dfd2531560e3228b86a7934f2486f545197da30e49e98ef128a1560619d83b7061a05a400b44c9867a1322abfccbd0fed55f69a085a6aab70cd40b5955b16e955ee2bf85f30be2058c2748072aaf305ac5ba91b1076217e49a09447032214343085577802a15daabac5651cd955ce3e483b6a2cf1e048b34f5ba7de3d6aa23c5fd288d55c67cd83b2aadf13cc3bf873caadb1d3c3f2556b87aa1fa2ab4c59f0b4e03e42ec5567866a15e400d816b16ea03ccaad8601046a50baab2c601285d558e8d89340aac313bc046555f89de006273bc0711ced557654b8eb71619556e2fc850d2586556661f83b506060ac2aabc2dd07c955564ba894912fe4f2449d5553995e2adaaa8c57f003205a42fc554fa79632b2707cb1d153e2c5c7078ab4aa9b1e2c406554b879e2ad2aa4c3eb236d551e5498af515ee09249f35545964a343c564553daa7a2bdaa75d09929d5550e961833529a955061248a90aa7f32bc559553d96421ffc574553ba85e0cd4168950eaa732a6c58f83f1252954de3428c9caa6b1df459855338d1a1b9aa98c3bf15950b4e1698742aa472044a91552f95722a3ca668ad6aa5b04f41c4552b9cd6532aa94d5171351549e8578acaaa4b0cec15083b6a96b205ca5a5067a0ce3ecc55950679f66419c54e511b95b22a7457b8ab315d2446c54255238c8a191c404878b0031548632295090031547e5498eb715e954761918992a8e349e4a38551b8f9e54664c39517984a5162a8ac3e9158552e6a5c87f4aa1b543456c551398da373aa88c3cf1bed543e96183aeaa1b2ba458d8af72a17159469549b78afe44044db9493003154264088ef6aa0f2bdc6a08a84840f081c3e555059022540e3be88089d531f1c2f68ea89e670cec7995501831a033a882c33b220953fe323833d02d6271ca1154fd84a60c32a7dc565205153e659094e7162d53de0b183e4a9eb17c42f9850b02c601caa79c169076d53c63518d80a9df2c8458a8ab3153a08645dc54ed86761a8c9fc8259002d53ae58f8aa115ba2bec20a8a88983330644ea5223a4461f3aa72c9630e45))))) (q (q (q (q (ReplayFast.packedGroup 6 0x448e1c09122ae8f0dfc891574594fe5d0e19588ed11923252979d2f313c2288452c8b0915c62b045858b1115e215943428c311a1e455c4ce87730eea18cc490885f10a2161c198833324d15ceeba08ab6a00b15947d8900513515cbe657868523ed4bce9798b1f28ce581c4cb8bed18ce2bd2b7bc565202f405c7d852f38fc24bcc8914915922a1542979c5cf25e65cbc56552f3ae765bda42dc5650d0a216c5b9845b0e0254dc48186bb0ece4bcab99c0bf030203fab81c7030d61079e38081e696f30c843e08b7906c13736b9f89cd148a2af456593e31586187c97294cb0fea319c4ce877507ea248465391a321723732891d73f2e66448cb975701ae022a248968ab6ae0343541928d9cadff5c04b8187012dfd5d069318a88ae7f5ce455d4d9da996267442f85651b395cf67fc92631545448e1f591571862187c4d1912314f55ceeb9c832b07d65c04b81868508b61c048b783bf0aca27645288a1903cd5ce65769737ae562b7ab99c9cd148a5ccc55e573596122c4454b90ed16195cce5658ac32e634b9465b572f9632426461886852e5b0cac8fb572b8c3e455ab7bd6f715855ca655d8ae515be1a14b6557278e122a62b92c01d0b025b842fc508195862abc58c8ae516124204540516fa2de161a5bed54716fa40ba4cdc99b25314d7e2d5935e81670fa4059572395762a9c7c68a90ae43005449e56e59bf25b94aa3571f811202340458daaa923524458c571d8af217ec2df859eae37116c56e571985ae0b641b256a386563cc2a6cc0152d4532ce5588ac519665362b8bcdcf18da581ab8acb1f158a4f4c8ab571395e22a4c53d90eb2e233124a6653ff8c3e4ffa0d7c0f906fe171c0d7570f9bfe0ddab1ecd65021e58f4499570d9ff25c2e42f9709933a532a6fbca9315520c946fb521186564842b83c5cd1985358e4e188fe98eb116c2594bad88b631d4190885d129624745d68d630b1531d622d836106be03441058c74ae0b07dc0215703a796455ab80d62d22ad5bfe1df83eb195627645288a1903ce2b7a655c48919555bde55e8abb15725bdc560516da2da2a4ab7ed46f0ed25132b7dcd4f2df32cd47d944b380920fec25956f78c3e379ab7ac3bb1bed5bce55d8ae915ca2bb4b7396f18e924662b77cafb0ed22bda4d6d3cf193a255c4ad8c53135a1fdca22845b1f715bb680c8ab6add72b643b48adcadd34f7c58c56e795d21da457656e59bfa37e464e952ead972b34b658a90adc712243a48ca29837306c6e05309a6122032992c5f1264a17e25a7c0e1169d4e5619583bf1a7e0fa49ca5079a0f22be2b70c54109f15b7e58d94cd15395b7657b8b7115095b6e58681cf15095b6600f869b1d315b5e5608abd2d0229d2b6ac091003a13bc0b685f8ab47437c5d893189767106420d82e7032e2ecaa51caaf0d0a2ac2984c5fb2d753ab6a2393090be103160628ead0bf214342f9537d97d239dc27a8be92b464df2a3dd47b2946022a836c60326821d7c83682d10e7d5b4e27989bea62f0cac98b53c389da4f0ab68c3c112555b3e34696caad9b533458e56cb89125b26a668b7d261d5b1e20380892be31604af856778ec631ec0b1958aaadf1a64ab753158efa1d5c98a96770f61517e0d6817f28bd5b1611a93412ad15b0e56283bf2d0918de0d38636ad8314342fc56bf957655047f156bda1be0f1498c54ff8efa1d5ca7f56bb9a2649240db93eaa9ff1a649f7873f147e1b4a9c6ceed0f1610149c694ff2d730cf4ab156b78e923b52acdc4f32d62566c5a2565b89e6596ab5ac32b1bc55ace2b8862116f55ac67bd956ead5f0cacb26c85f2ca1079e34287e9133a253cade899711a6248422d8bad1a3e161c2c787530f8215a41c9839102ea079cb2650f1877e309446a8d3f07221d1c87856ad865623b250bc985169226344ad898704920cac50b4b81865623b42b7857117022dec3108f1aad572984b108a48ad53044c67e56a785be50bab52d1410be15a8e00b8019127954f622d953cad1b5a3456a55638bd2558ab12c76b2c495a865bd86e6ad3f007427c569d96ea39dcaad569ba492281c1b1822926815156b4d87d7130e309496b9454ad372acca77c3cf29dd5a66373836d10b95a5e3b6884cad2b09341b85693ad264b5cb0756939c922abab48cb0915e65a045405683ad062bdab47c987184a54fcadc9454ad1b2c4c572950b15e55a2e5628abd15724f8c69556898ece1e2c4dd8017002a00649bd89772a6e24f2b43c01d003e111c74c4daba8be00646d5568586560e4ab41cb0d150a5a060e791b290fb0eec192887cacff10147ec808aabc734fc5618ac50d0a578ab3ec987184a34fc4c38c2528ef2d0455148ad802a4c6486f9477115959ee2bc96798be64fac2d34a03879e280ab3bd6770c8a158298ac06f00e24c52b3bc77d100d26de35284f5136d3b063e2816b1d821322501c323140559d600c9674aafb01b4abe5675802a5802b39c98516920ddab38c6572cd54c5698a807293df15fc4f7566f880e4fdc00c8015130559b657890e315794c562769314acd730c456056698efa599e31e88069d2303dc7484b4f81b22d3a6d2cda51de1599615284c8acc705ac04656618b8a167ab2fc7c10b113a462bc8e909f1f172c1bd80f503b23e3ab2ed24b091a2dec1ba565b937e4d8ab2cc2ad0411595e0c3818906c1) (ReplayFast.packedGroup 6 0x29dcb678a70a6bf48ac409880706160acc204512b84163862887c67d2b6a17d25fec9f717fa02ca794c6990eae1b34367941d221d2ff65fe8ca3102e3fe49af8f29158a2b9c55883bf225649dc541535f9ff22b7c55e8aa9077e0fa48958cb114f637f42e689cf205d49b63b186cc9e53205c3ee87db0b9a0e0cba58ff91e522aec5658aa31d5629d2794c3bf1e52159490784b3119222f44bc8d211565483e53993ff15093ca65538a79021e3b12651c81724192ff640b922b19722e3c76e87dd2b061e2c2e485cd08120e0c0db8ca30f8a16042bf93a3011127de4fb8ae72c0e265cb8a8af50aca2b140598bfd156259043418f2893ef49b49af89f701660abc9078ac1157a2b2c30f96fd179a5a2a907c0b324da4d7c9075739ae7e2b8a907c8c1241d0abe34c87570d9a1b3ca0e8235045a0aba460d745118230c44ce97391bfa1d5ca668c9f15255d1634c9744918330c44ce973912421d5c460526d93ee4d7c059926d15822af49f18acb15725d361f88caaa4db0a6c936974b8d321d5c36686cf283a08c411382aeae275074366535f93ee4d7c4fdcedd102227ea5fec81119822ff29afcff926be4f8c5518cb92e032b1c9ffccaf0d1a47da9afc9f701662ff41df8ff919722e3c408878b0f12202c3ee8409070206dc65187c50ac616042bf903d01122e74115831f0f761d1c3f6899d1bfa217c34696dea5c708b45ce4ebf82c2033a659c3252996447475f899d0c3a4d7a4fbc4a119664b8cb8089f715822b2c9becabd0c3e4f8c52289cd195a26ac4d489af1242329c612882f1b9e16c43f492290a06123c1e8932893ef4b8c84f89f6a5e74bcc61849f7816632cc971970122ca4df45788b110aca0efc1f4974309660cac341868d1bfa2c343ab89f6a6fb4594ba286990eae1b343678c9f08ca08b49be85630b02389c4be8cb700414df634c937d0f964da49ff9712ae8b30c4b9cc32b24215c0684f9510adb30dfc3f0551199da2aea971ccb325c651765608abd1596398ca6552e3996602cc14d8d03239149b67fc94cb242326744cb8bed2dfa42649368b22a41f5ce457151c9a21645948e4962f241d47268e497010d321d5c3de86cd08963b42907c3bf22562ab28e4d4cb2e02265c3468bed28de2c8a8b2ca7f14f65cac544510b95c62b7c5768aa714f20fac885903318cd427e1bf8f3e9e534374768820b213d3b4676894ca9b9b4fa44074d8d832606c40ef4d7d8f9607ec3674d0387023cfa676c3e918e932ce0598b8f1dba20443c587890b9e202c1f38bfd15762b0455e931914ea0acc6ed8aa297fb204440583e701661f745c787890f1632e420481b718ea2ff4159c81110161f745c787890f1632e46a8825f19661f143e485810afe02241168b9f05660822659c1b7286e17cc2fc850d09f21a6c3e583550da12ff61df838319461f142c0857f0112089c36786d10e8e112c3f689a117fa158c2c34ca38be617e428684f92e4a5b6263acae315be29e48718c33989212ca42dc32b078a4722259c32b1b1904d623f854b098d02ce6e697452e9a02cc5628ac327c61a1425985cd06fe0e0409a8aa31ff22a34a888ab889672af4562881714ea12cc55c85c90abe31d433f922b171e560c0d8878b263112ce22d8489082a3594546892b06fa2fd46198aa281673734ba2974d01662c4c57a83e9065615942598b7115060dfc1c08cb289670efc4648dfd184a23b43418de919722c7c79487e681673734ba2974d01660fa419584b306fe0e045578a9924f65332259caf30aca10bc540810f16e2232446788ed11164f3c2db8cb9091231d456a442f8b92173456a8a810912483c5b840b39b9a5d14ba68685085e216c1df80b306fe0e0409a8df7159d02ce19583bf102e29ec6518acf08b61c040598afb225612cc554837d1525328e40b855f18ea19fc9158b8f2b0606c43c5937a90b71a14ba688170aca328c1bf83811ff223b44648957026a216ca974135902e157c6768677026a1344267843728b9328e34288171dba31d4ba8974a98eb205c2af867f0cee062ca2381db0122023c97187bb0f721d6c3cd442f8d0a3734ba2974d102e194c2e485cd2e965d4c68183bf0e020cac059921118ea44ac1be8aa881670fa4195870108b629444ec868519722e3c57b87671afa34c45be8ca322ca252c1be842f090e2ebc5a488d3155202cc3725753902e17242e6974b0d0a5d4cba8d21107d65d42ba9d22b07ce5d46195974f8aca1a1496d574d9576205c3ed85cd2d7d31d66818c7515255d2e19590b6ae931a1446488cd1bfa23b44ad89ab0ade15c4af68c691e2e2dea908d09915ba2bec5448489242142de3428a7714f6159485b885aae8b5d146e6574795521594ba15745902e1f72b5fca7907d22b7c19594d716e14bce4d1883500c5448e9318a749b9b3734408880b171e1f741f387671972448c1be92f2ad470cac8e094cca5e74f3c9798ac515ce2c4c58d8af50e925a8a979d3cf28b226744cb8dfd1bf25274b5f856510ba0cac5468e030e062b0a891cdcd1022202c5c7878b0ece32e49e79459133a3fe4204912310be06dc26985630bf1448e4ce899f10be2594891856515e62e5457b512395ca2e545744dcda5e65c546e68b0915c62b045888af10d0a15948918aad2c5e4a8642f8cb0a2470dfcba24dcdae8e448c14d8dcd2541)) (q (ReplayFast.packedGroup 6 0xccc19890450cae206c0e7886101c54016bb48cfc9da3018c53d4d9d816636746f186131da2427cb91832b22d93b468b297230aca35ca6f1cab721aa2ab26cecd9d0166191432388111aa21fc43098de32f2a548c00a801707d2246c01a88db2d6a4dea6f1d38508120bf43d987471a7e2674b968dfd0aca52726ced1d92e1933b621a8aa72e722b7c4088d5119da4814b65443583ce5d6421a863d1592184c8ab8b24886b079c58e84350d0a2bac57c97590c262ff67688b0e886b079c5758af915925d6458e8325146229a44f8861307d2378a0f3d7590c26079c31f863b0c7a10d46ce8ac526321a143468ac3158e2aec1a084e389c62ff26cec63d0c2636748ab8b1e9b3b184c31e8d9d06821a14346900517fb46f49b38bfd28c62bdc9088ad8a6cf51a45798ad524231fe48e4cbcd2a1546f658c8bfd1645401631e863b0c7e1a343428817200a1efc8de8dfd217f42fc9125005a7062c6459184e38eae337a21ad75903ce18f4309843515ce2bd45629005163d10d6bac81e70c7a18ec31f861323922af49f1931915962aec2ed82e5148a2734506921115721224a859367216224ac653832706522fd44d5915d0ff23cdc1fa882b1672243c40f84e3089a10d2908c34119be1d1cbae8b40a2db159444088ed111626a4a85916ca3935d640f3863d0c7618fc3098d9d2e461594192888110ba23b444589971352542c69f94af0e8e45b466fc8170abe337a8b6cfb115b923ee18d87b283cf5d640f3916d15ea2b9c3098b0b13d21ef4657899d223a3b444908ca70b62148c47d516da2da0d04a2e916d0d0a1efc3de834105364724bc9950717fa4842a83cb192dfe2c228e4c34123924202768c7bd0682532c768911d133a00ac4908ca7086216c28b6d7850c8e19143de86132a0e45b455e550790221a3434287bf0d06541cbc4979f8f165e5417e979da10a3b9e3dc8ee70f655e2640880150032005c4bd97891279541ebcd83bf2a0e5df49318a80af37498c94d57858c8e1914342868327ca2b94bc6977daf0a5e520f3c1e715ea2b14bbe8ae6af3331b43f2579789125e42bc6c01500325e32bcac8110f162022bc9c5cf009e3f7c32781bd03663d1abc8c0150032005c4bb578f87021f72bc6c0171305406e70c834d0426406a0f3c1e72eb15e2e34c97858eae4fba6fbcacf077637dab80c2d90f6d48162e78edc83cf0d040f38abd27c62aeca2e916d9582184c9028a75079e1914323881126321e2c40482fd06465c048b69789158545b66f38ab91ea61ecc54687471325079e30981e722da5df4b91d15715f545b63098d9da2ae2bb20f3d7850c8a191c1a0972310221df44048d9d2f1236741f383bf2eda15945288caf13b22864579899d03ce22fc5678a131ea645b26cec32506823672b91c8110efa2024676840905fa5c8cbc4d08526295c8e57287b30f721d1c7738f532e455e16bc2832524234844bc3c34129955e1640887dd064a0d04bc2977d195e26746ce8dfd07025272bc2c7dd15be33b484283812d955e0e2b7848d1dc55e06420881b01b20d32bbfc87f20e15df62b2976caef3265c618575981662c74bbc868d16422b241a09758aef703842c4577981662be457585652eda2b22957c567255d265601389948d871c0c3614e758e0a39d2a45c04f29155dde3ab87b096d30c8c5b455378e0254dabbac5670bc54f1e3c68813100e18f434f8641101206fc03386fd010a0c0c3a293ef0a1e4c32994c373022604449e3504b8e06412a957c027255d36ee8078dba932b403c994417ba01e05ea361c6c31329285e3838a16ad8b15e4b6252fb82d64beabb9c70d1c894a9604e92a4886300f421855878f7e561aaffc06d2bfd45c61929170a7c31aac9f050b1891e42c2b15ca212c55556619a955884031a8c100533384924ccabb8c6ff246946be19a91aea0db1a64836559b8c8a566a123c703048d54ee038953aa9b71674a6d542b837e50aa9fcc33b27f14ed634693b4a647007c9914e918c063a427f0c06d1fc159fe3ca967ea86350c45f4534f8afa4d3a041c57d01054c6e2bc931aa047157c8114fc98d4e3f22aa4c38b2a9156ee27f95baaedf150c24c5373866e4dca985c0932615490e27f9242981f1a5c6075385900a4e12983c335260d4ac60d692b0a4fb10e493e402d85c200b2bb6c32525415dae04d809d08415da631097678392195a42cc88b10b216c430e84e2aecb0fcc3ba87faaec71db412793e6aec3187c79b4317862e1072bacc0b32eb25d82ab7c7572add5d66bac8d3d064a2c7457c8565195e3b444ce844b20f21a0c3429113162d5d86575975f9a7a2a9abaec99d1ff2217abadc0df1a4d5d6655a94d1a9a21f4ababd3cf11d95d5656f84b314f15d4e57d8acb15124264ba8c32b238212caba5c53d099d5d163dd8f970ac15cfe1a6964111753d167a28adea83350645765539a99a2a5a965cac715962b14b7e8a8d07e21c249658ef0a8332adc565912d15114d7e6e2828aa583143c3664d938ae2364a794c22d25812da606f8b6897fb5d2c79449f78b9a273a059c9f701662ff49af881719460abcb8380532dfa50649ffc0532dfa53ac8de8dfd293a4ffc1959538adfb08cc1be96cfa58256d61468289063609829ffd3ff237a37f425951bd87d60efc470899d1356106469f87f7061e1d1c8de53ff950a) (ReplayFast.packedGroup 6 0x55bc6f1875722ce1b3c11682351e5a57849618073287a103c7bf80890b0203bc97d4f2d88de13b4234851725de260c4c0897d12ee25242b2974c90430dfc4104e2d86fa4cd2410c33525864b141b0823501ea01ca09bc7cd086a04dc4108c97aa122044ac1972326f5208609b8aa915ea208457d8caf079e267445f8c9722565bba64bcec9195d04de3e684352de6325c5589285079e1fa44ce89211c5a3b74a8488110fba560c09781371376191c2038f2ca50b2c2c71f8b1e992f20843e68435192e1d9c9429501162254244088b8f2b06191c8d255018ece1da48528b0d0eae55bc36791670e7a1cfc8d282d102d248c49e08581067a4b2c7bf81bd2a014a163e68435192e1d9cb7992852e525e143098b8eaf0b0c8c1e787670aca0cfc6fe8ca70b621b841b8977d87ce5ce64088808a50b5bcc4108c970aca5ce455b83cf064632bc4ce8921117e373c70c844b04164a1436857398aca187c71f90190d325c567138cac992f325c4d597150f9a10d4663977d16215cb68d882b0ae2b5c543e684352e525c5464b89ab1af62adab8acc9719615676246959cae1b20bc9144c97994e2484b79856510421f3421a97152e1a2ab455b90a7020a35ec6e08e2701a21f143e3869b0d3a325c4ba570dae2a5bcc4108dfd0aca5cb41e789210aca373c2258de30fd2265c5f68d7b2e1a2c8ab8ad6f310421f3421a97292e2a5ce2bbed5091022560cb9191a4ae732484b9485651b9e112c40895832e721a0ca2e575d95b21c2454e5759aa122044ac1972325355d4e1f68cfcae731b443669041136a31ec9fb833b02c60edab96cb11217f0c8c85f9462ae535424408958321be5c8e323840710155c56b8a972190225e3ab8bc3231a415c56490856513ce373c2258de3150a5c36346945cade720843e684352de62b9ab7fd54125d55bce5538ae32dee2bb46e396f7079e22fcb7996e722571a643ab912b0d9d5bce57196f72de62bb2b7bd5091022560cafc978d0c8e202ab79ccaf197635eab67c4072d9559feb5b96cb29b2271eb3f833d02d6271ab65c169220a5ad2b5bc40527ee101c00c9720ad6b023c32396c72d6313d4aa8567f8f2a0aacb3f86a52cdf13d43a255f9880a59baa91cb4f1c3152be279877f1d5e2e640465469867a3dfc8d88def019d337e45f901a9043337c4108a4113922ac45548aa7155a2abcb988ab69043337ca3494af1042294450c8af515e22bcc6578685133a265c4908dfd17da279c19183f128c63dc41b987f7188202dc7fe4821a95e337ca34856510422c249e58d33195e2a044ce89a11242329c4178dcf2d1a16c432a844b0b9e04d2410c5652a462c2c657899d132e24848d18bed1876373c85c8c6708b60fcc41055238aca54863429462aa0f1fe43fa83e70ece3f62a57ccdf23793abe3528eaea8d32c7c58c868528d1425e5768afb212e29b451a8921117e47445a7834aa8d34264a31ccaf133a5176191885e99bf1f3421a95091022560c66f86130c8e548486f801513765e3400b937b127a0c8c6f3979b240a5e4266fc8112a12202c2038cdf21bd4ffe27995f92d614e1684c8fbd26fb0c8c76a48218c3e1594657899d13422484653882f1fee373c61b9163201e208432c49ad95be2b9c57296e7159a0fc438089aca6cf00544dd978d0032005c8d2937b127a236c48d9730a597023c0b485f30bf214347cd8e770c220ed40c792fb246213e400f82b0a46313d41568088a37b2b7c5718aed1c7f38fc65b4cdf902254244058cb927ee101c9e780152f1a00649bd8323127a25ec2b296b689c7044c0888b3a855f138c55180b30c7a337c31d8817237a5c1c55c82af00a64b2a66fc0b3157618ec3098ac515862af48de8de71571138e2718cdf016618f431d88172e0e46f415793fea37b205c2e4855f0fc64af48e351138b921f8266fccdf016618f458f861322ad337e27180b30c7a18ec31f861319be2bec579937b23023ec43a387491356205c57b8dfd0f0223eca668a9299bf02cc31e861319be1a148de4cdf99be02cc31e86132dee205cb83975299bf02cc31f863b2f1a18f457686132de6460440b87810e8e23ec66f972889c702cc31e863b0c7e184c5588aa721be444c342868d2946138c5595113816618f455b8aa90c265bdc5534ccf97ea30946678dce918308ccb674435918210d455a8af922262c743428b170d062b245758c31133a24846fe8dcf2d9a112c5938a9ea2cb073c2598d7f2365444e4608aeb159230c44ce832b20f1378e34c911299db255c98748c1886a33b43de88c115622bd45738b0b158a02cc309971518622044b8b899d1342268c6a88921194e20bc41a8a9b07d237042d88655062a3bf49188d9d8a462652460cd9d19da10d4059861322ca378cb9c8685118246f68ab8b18a2cb1a3405986130c8a191c8b2916d90223544346868322da46f457b977d26f546f64088cc10f7a1a0c8de977d1bae2a128decdd7253545b634287bf0d064f3c54c95150efa533487888c8a2cb1a0ca518ab32efa437a676c43519da2b1457a8ae7161602cc30990d499db33b46cecabd15762b049f180b30c26394c53a8d9d15960fc4655937c9b3b191432388112f3e4c62676c4351b3a33b288fcdd715012de65fa8c2511da27145bc50d58aca30c44ce89a11242329c42f882f186e373c6e09163223e))) (q (q (ReplayFast.packedGroup 6 0xc8cb9d534da852299a989c2df047949a617083e498b3146423e4681821e0af63408f36822f1f3421a82bd192e045a09bd12b2d6a4dea08bc2bd15ea2bec08b8af72dde04dc5798bc59d92353a09bc2bd15be2bec08b8af715ea1a3450c8a5113b21f3421a8137066a0fc477889ab135224846fe8df9184a00c43f287e91eba1d343a783b9108a210418b8a9304924d4c626882320b210942c3431784664f5208bc2bd15f62bc457a8adf143229444ec81370f9a10d408b8af30d0a3b0418b8a930e06579c48f82491a3a1dcc3ba88e7135626a46fe8c25244a3d743e086c71089239e1f88f71195a2ce4ae68843134607341e988e6862f0fc457a8af30d0a2b7c5788a1914a2276419a82632bee0c5c3f2926b133a265c31286231bfa2fb43fb877510a21b1c3e0934d24491b1e490885f0b0e0cbc1969268862f1a143a88753062e26ac4d48921184a00c43f48f5d0772211491e80d10d8e163442f8455042d1b1e6fe87c10ad2208c1269224862f0fc43fb8c411ee232b43ba95cd167202044d18843117220d40e683d3062d045e15e87cd086a04dc19a86992ade378c3ab8ec126ce5404367937b02d22f1401085810d8e045c1ad96ca978b11a4a1e95e0857b1f3421a82bd18b24efc5e28ae52dee538c5764bc5a77e0af462c93cf0f9a10d45e295091022560cb918015002e26ec00c94d92bb246944bd891b11b61d2438182492626353a5e2d3bf057a04dc62c87cd086a0cd42ed95790aca4f3cb9a8bc506fe5d34b988f310fca26744cb894f1242329c5f68dcf1fee37048b18455015e32dc5368aa11512037436157318e923ef44f68a652e615d3658c93cb2de62a029dfc2bd026e3164acb93bf15ce2b8c5728aed2dce2ba4addc61f1c51565e4088d50a77f0af462c93bf2af32c4c58f8b1b27a6515e3a4926aa77f04dc62c837d057a1f3421a83350bb62f145848b11161a0fc43b493518e9255fa5e2c565279e4d44a2b8f3116f21f944958943135226744cf9163129e24844b28c371fee373c6e0845501a202bc1b1820b0d7a4efc5368b232ed20cb4411890b178a2e543b5876d10a12f1626f95bb1789515e2b293cf2f0a3ef29dfc92d0db235ea9a8c565279e2c2458c96e92e9a35ea989c99d13423cc46fc882f065e0cb49da90050dcd3c56197882298b30af43e68435026e0cd47608c59138e5bdc4088cb90efa3abc2b295831012184c32396b7002a46944dd8de71ca625dc90297589d830cd435382ad26ce4efc3bf801702d20ed4abc92c298b304dc15e87cd086a0cd4a2b93131d823ebc3e68435026e0cd415e945718b24c4c78a93511d8205ac2078015284646c41d88539005a440e18f87b49e2b3b0419a8f7f2f12440a760c16b0f8a3b0478a85f898b3515c3e28137057a1f3421a83352bee4c4c0b58c591f5e0aac2fc84ed260131663e68435026e0cd415e9457262605ac1be9597081e57c41d8861307725ddcbc993a501a23162bcdc11320f95e4e3e2868306ba033c082856520fa2de449555978f9a10d409b8335057a515c989816b06fa57dc3e28091022e1b1cb6593d52b6a4b1406883b9008e13b42fc861318b22bb47a28a7907e230e44368126a8af04dc3e68435066a565ca2b4ca58aca3292bc4c0d107723164bbbcae315da38c465b4c5998b23702363c16b0b020cd404881172d960d742648f7f0d8d5b2e0b58581019e3f0497d411781d6045c06754578f9a10d409b8335057a4c4a9b3c78105564efa989ceaf295e25f4045808926cd44ae4e3801727ee5b2a852d1cb04720b742644f1589da4b0a363c16b0b020cd49b095f10bf20e6c2769312857b1f3421a8137066a176c78a96f72a1220444fd9583198235442509759214a44ac34d869d0d8e2e8400a82bc9743191cb6342bd8d3a1a6c341856510221aac4bd8981129224ec08796f30492184c5c7880b0ece0f9c1bb88c917ea2e846e7874705791b1e34e82350d8e0c7c95d855b0f7544ae19a87cb2a0215fc79192bb00e613e411680172886058c32385f49e471d8479150a590223b747578de30efa4674bbb4f2d8d320cd411696589e2b1f3421a8137066a3cb478a912b214a1f1434d869d2f1205acb1a91b10ec608d473b83d92856515ca1157898d3a1a6c4be896f1302187c4c196f38aca394ab1ac3352ab605ac7e0955906b2033a852c3352a02429400f822d173e01bca2183db02c64c0461f82a7081e024427c93eca14b540485292baaa0301b411a8b9ea5774b0c03981632ab144ae78a81371e5a1f3421a8f292de601c485287c50d361f842e9912b08de156c11992bb1f7e556c02250a58ec21b3485295012c695bce19a92c3258a0d8411a97332ab154063b095009e2b04dc79687cd086a0dfc4108f290ec23c545738ae315da2ba465b89ab1bf258d436a8233213e55045668489189958d628584690a2e58d278ac7cd086a04dc410876106fe3ca479685651e2a2c7c591868d16f2255c85286d50466427c550949f15b9429628584690a2e4bbc4be4f158aca1f3421a813710421d841bf8f291e5a0cd4a8086830fc2427cb79978916162c348528a9715a60fc424487091e2a3feabc4c5652f0b32dcba6cb7913515bce11996fd02622002a80c5650d9a142c234851725de26047138cb6a50b156c265512ba58a1d847c24f2d8f9a10d409b83350d32) (ReplayFast.packedGroup 6 0x19d423e82fd06063b3a7b4c5cd2b6d0e76961839d005a143c2fa4ecf9ece1ecc9619301099201b47b4447d822e31c4961855d066a205cb83847c98e30cd461f83af02c605ac8e594d488fb53ac049849d022e205c63887b90f62184c17c847d075e0ee44d6d7a1135a3b3c6789211ae4e2c4a767d3f508b63b3a5c9c8171725483e3fc8cbb99761f9a23ec7591ef611f40b193b91fb227bc0454c71811e205c3dc82fd0632511c66e46758202045c63886749ed30b7caa14cdd9ed2173433b4c718c2618ec31f94d926f65e44bc68de7137519d61d08101022e205c3408675081e02440b48c710f365ac4760847928560224ae3944725865992638c3352702157496183b524ba0b54a23958f0ec919d608b88170d025c1c19a83a1020257c44818c710cea23e42ac8f970efe3da48f0944701fe54ea638c3351ece1ecc96195e10eca478416f94d48d030e8408b88170d025f22481c31f059e0b641d7467581225edc3cd43a1822e205c4fb80530742184c31d863f0cea0c6c481837d0fc60a2c33183090f71240e08b881713ee0e84309863b0c7e19d418d80530202240c93f8b93af521ee2481c31b0c7e18ec40b87db0cc61ee43dd8dc519ba0a1c19d88fb85be08ea33ad37b2f225e344dd938307e248421d0c117102e27dc0298675011e0c6c1d0837d05160a349de8253045e57c4045842fa88e55ea1d0c6750636023c08b881713ee014c08083a107ce49fc9de88fb0f723d9c143854b05be511c3b293610ac631c43ed43a18cea0c6c0478093022e205c4fb805302021f6c1d081632b6e10bc7bd926912063714823828705be511a481c7b90a9619acbe883af061a1f24190823f0be2134c4818ae715d25b9c5c94903a79e483c58f8afb15ba2c6422d87011205483e9e7920f15ea5bbc5c4520f8aca23b44649224885f0c6c08b881713ee014c47d87bb0ece1e0466e866b0f920c842f884d3085e2bb47de97bc885f2e242178ae917272b945c98aa697132bdc5548b9315e510be2b283f1085d0e861d0920f288e00b45c4520fafa255cc2f943a18636205c47d87bb060a337433583a1076533760478093060a37141db83af2ac20a1a33ac117102e354408b881713ee014c33a840f2bfa15647b485ff288e0c747cb82d505be49a414392e1075d19d608b8817012205a433a81b119ba1e6c5da90b70cfa1ec43dc82db288d42de2ae866b2b4d3ab616a92690769337608b867503620f9c40b89f7020233743ad8f7b288e3ab4aff867b0ac6152c6384cdd822e337433a4d059e8a3b0a66ed6b1022e205c4fb81010fb61f7466e831d050209eca238ead16ea5384a1587c50f9248c41044cdd822e0f9c0b488170f76152c33585f30ac631c66388ae715ca54845534c7198e22aa49308a7a98e310bc1918a73154a2ac4557810f0912116c3809138885f10bc5589263150510be40b842f2e9e42da33ac1690122205c4fb95f12f6e04643cd81c10fb619bc33a94b52b4e143c3d84101822e205c682863b0c7e040434088f92f96337493f82fd060631c43d987632601337690781632e6631eca9d80730aba3374638520f866a30fc1db92c305f231c26a0c2fd0f711a0693b81168ccf007c8204101822e341431f863b102e27dc02996fd2bfa0c6c63897c50bfe058c34083b92c860cf43ed81010cce064a340c1171a0a184c40b89f700a65bf431f863b2bfa482c6a097b30e8e483c3df87c10d02518c5534681864629cc5588aa90d022aca6a0caed15f62adc6a08a88a41f55e49078aa9271629ea907c5652472483c54157b38636205c3dd97a98cc61f6a905c7570d32459a682c117102e5ecc68280930ab2103caf8920b24ee3da42fe85ff288e5f04be4520b8ab2205c4fb8f690bfe511c63d831d1f2d3da633e95b703b617cc0c48f689a0b045cbd98d052f8e49dcbe688f9241617f42ff94471cce5f02905c81716ea482cbd4822d046a5f3abe8cb75054e0a74be7d57b0115482e96183db0aba482a47cd37b2f225e344dd929b11f25762be6d2772f97205cbe4c3830fb949de40b9276af8f045c682881713ee014cb7e95fd063631c4be285ff02c63ba2be2c31b18f601cc47d82311b8a0a1aafed37b2f1a4e0c94d8eab21bd341640b8de30eae5074afe8d0508ea157433b85cd221d5ece08b88170122023c3ed97c52f661e6c2ff866b18f61ec2be2cde32d625edca0e8d0527d95f0e93686cd0a1e01cabe0c2352a855efea239360af7b2c7c57d8add20e62c62bddc19b08355ee6191925eaf6f5ac40b495f1220a0222b58c08f01225ac2bdac23506c95ece0b494e10be6569ca0e87c525815ec6b738ae6a7af25f44bb893b12f6252438493d6af5f27b45168a6516ad5eb64f28a2514ba2d5abd5cdff195959c6b389654aa7354e45605671839e59c2a67ccad299e26a2bd4c33529aa058cb2157a786b2590a6c0c69d1b015e9649486d4ac87590c1da57a38f761ec417f831eaf435e8456a555d96162a5c384955caf432b5cb75891f151d5e7e34d869d130555e665683f12af15e4e3a48ab2af1336b43f4578586360a2ab49d6931351441e19d9106aeef08ecada573b95024984557573192321542b65c7e52d6b32bca9f8749155d4d9e9b38ab6aaf329e45538ba5879e2e92a1ec301060e0ebaa14c3f106e54efe15883b29f9717e47e585f2a6cf)) (q (ReplayFast.packedGroup 6 0x2e4ca15801524ae079a5c9ce670032193c3c386631725399e2a185470de534ee0de81bf28d133c6b9683b698271e44155874503ce13d4022466385fe0bec37a439d8cc619a43ed410181660e7408088170fb6172434f86970d461a843e28c131156126451d804312fa24f437d8767178931c64d48cc698270244049808d081e57c2080c39d0166040440b87850ab233743dc87b105b6511c33e86771ed217d2605caaf17f72bcc76f8a8097132bec55b8edf151110be4a786c1068e217a080c39d0166205c5c4842f0036007c19d8d0b002e05a43ee87db0b92173485b810109321be40ff83b5076e06c41c1867d0bfa4b0a217c39d01662e24a7988ab285610bc9dc8bfb2aa210fc6054bfb902e0c645fd8cfe981702cca79839d171222ac9dc8ea3102e1bcc88786f90ece1e1c0b4823f0f960c8460987db24ba19bc08c81c107ce35bc6784bfb8cd61f6a5c4c8170ef63b5c5d1842f17112e8e152875b0e7d2e263ed85c9093123e61dc8c70873b02cc1ce87c50d461a7ca5a816b16ea22ac2fc8e7701261394a9048ab82d6399c5ba439d8166302c5c48d0b27b22fec0598b891a160cec00f8c0b07ce2e440b492cb0ac623e4455847f09322e8c6ed8f0b07364b0c1ec839d0ab60c7c69d86f10f6934ee1dc86f50ece08241ab90cf1e7e2bb457d8b2316322a24343810f16f234ea785c33b00360ed40fc94d500de510c7744ddb9e4614ec1168611031e50ba5d1c01b06fa089478548ab8676078c1c586f30df21d9c0fb81ff076a0ee41ed8b9f219e2bb44fa8a3516462c647de87e70d0e25844ce89a30d8e20d44558ba3083123e65c48c0b067602cc5c892cb0ac606c40dd816917f6342c00f83e71f320ed414782a103f207fc37c86f509321d9c6ed831f11f24024b4987f691f31b3c3ce88f89bb71bd43b386f908fe3d1c84b900919521fdc6ed89a90e921a1ca7250978dea1be467986cf09721e841434f999f363ba47a8c06f1f312fee5c4833b0166302c1f38ec10ef60ab47e494f70dea1cfc0b1823f04aa1d1c3ab83b51ea20ee42b191bd156e2c64191909717f546f68de87e5241e26749e58921117e37f42c485872646187c5288a192a462aa2991d299155932a66548b08971302cca798b890f0a337437985f9092e598a5c4cc0b01662e440b493ff07ce3a8c96594370bf20c8419e84d3011210fc37993230df21d9c8de94eb1712402655b8b2316321a1c9c24b898fee2e2480489a90aca4882a75ccf30d9a09dc3ce87dca7ff53aca0393fea9d702cca758b90aa4318441588191099153de279878f17314c4e15083b49ccf5b047334f51867602cc75192cb002e53b4989908c91f31f743ed801f003623e484283831ea2095411384bd050d4b2e75192caa9e715fc2c0942aa9d705a4b5880890b0253aa5c8d10f00ce2e4437a54eb81663a8c2f985f91f36143427a86112856063c19e964325f5538639095a50fed302eaf880b3296a302c04880930f0a486c04386f3092e0234b82833b1fb209540ff8f4d076e058c1dc847f120637ac3a38c7b24d21f2c2b194e115da2b745508b1908b633e4a3554e18fd226744cb8921194e2fb491594e10b1203441b1837f29d62bc46b28a7ea9d724b42c3845b159d538656f8cb715c552d635086a30d2e28ec4be898100860084022893d0c3e1bec3b38e28981757c40598c0b003e0cec6858d7b002e1dec0b491b107620edc0fc81ff0df21264a5a806f03223ba2a5ac3e51e160dfca4bc11903c20702785cf3f1e15302eaf880b3181650ac2bf93b9271610fcaa885f90f0e058c37a861105f6146c28987b4a857010c02286f8a77317c42f98169221e4b8621f8044981757c4bdb92e10ef63dec0428a1b02c65014605538b9cee02cc37c86f300861e1c6e2857f056205a47519570967b125c59e500995ca2bcc58493cb13ca289455790092a9d376e5748b0d15ee0fc45598ddb15094e26572974d16114c061918aae943f2bb456e8ab715422a2450f8b18a5c357c4bdb908d0032005c02292e0a37b46f455352e1a712525a960c493264535ee37a825903fe53cc9a44ca995e62c6430f8ca91af548ae5728af316324f2c88c510f8df23714379410189323d4408048f98d2e126447c8b9c99bb150429e86f291f35c1437c453b8bea3ba428592c08203126402186f88167040408b8813241a045c080863d0166204c40387672456101c202853b2dee560c65c8c972f224fdc00c94d9002a26ecb71897a8a77045c080863d016648ac409853b2b0633742e68edc8a77040408b863d016648ac20384051026201c5d380532dfa23e42a0853b221e4b842fe85ff288e1604be04ba786fe2e9a970c5f902d60e9c15787ca99bb101c20283e721be57e49bd8cdd253549162449244a4c75bac56b525d902e27da91cc53d098d484619d9581075e0edc16c94f68203045c65181009a8349fc6a0840ea2370b5426447238d1a1c8a767c4e90a3933c65768afb156e2a2466ec3cf16d131f6b2184c90676022a4d6c69b0d3a022a157c69b0d3a02320f3c33d18f9040608b87cd0202079c157468199e2484456a4675851e0c3223ecaf315aa2c4ca4f8a988743446c58a4101822e205c08083a10cea023c340833508fa1e04182830b075e0ee4961855d0bfa337430988172e0e26b4a75447d822e205c08083a10d02) (ReplayFast.packedGroup 6 0x425caa84d7b8af235ec85b8783101e101c9a490972f7a17c45ba8ef4af7b4d242bc934129e2446aa77cd4f29dd5d3e56d8b21162e2a7c83386871a9e1c3cba7899ca23702340b585f90a6a14f437d825b063a1ed4170911aa12f1a8484b57b7867a50aa77accdd0d464f226bdc2b30c261914323863d1af62e6c3c18ef52692200c6a084a8af5315843da44a98af255a4924859f01a21764076808b0d421f2c37a866314be0c8411f84a90e8e1ed42a590670fa6261c45e97a92919419e5908749162d12a6bce87d3130e26344c28c53184a22f44518b49291a5ea4bd990672b262a945598a8b09520dc46c3841104e15236a01948caf535ea4bd9c70b0e1a2a3abd4c7d7131e20bcac98aad0cb626145a48987184a2acc1b884131b0d5e7655a954b24b135069a086010bd20a7418c85611a820eca5cdc63d0c8e1914159869724da1b44a7b910f2d8a08dcb608b9b2eb3095c9cf4fd5a1be0f3c7ea574f929e311c35e87d704322ad2159d35b05655d3624984c69c774c9427c8fcb00de38eaa7bc6450c8e5392159c2b32e9a20443c194f6adc7095c37d54f7a9ee201c404864708120c1cb718b90ae9b0acc40895830f065c8c77acef526915cb619a942f07b20b441da5729901e06dc7e585f92e4f10fc7d356f789321bcab75c7971b995b963508498adc71bec350976eadb31e0c5c756c78af2007419e816b2d8e046c5ba8599019d5b562038169292d0ace40882b2ab3315e4acc56c18c8a191c00c5693879e5ee2893c3cf16820c8c89356879b262102b32c10f2322043c8e18b7b25b9598e2bc86450f2613ccb2d85f90d4a598ab09c015003200fa617c1dd030e062c2d14ba1938e2e844ba90df02d630baaffc8410426364aafec68516f9571e1f49318ab4f165c93652f981da169266fc3bf25f249649ca899d02ea337aad2c5c72db14b564ce8c25194e4b547e9558f95e22b0453f84b32b130efc4cc88c8ab03170c5f94c339866018a93acff9133a268c45f883524ea38caaa7c5c70705548e8a095890e81325e4f795a901150ace159958326b61df465c88090c8e18f41f38c972b2e3b7477385c706364a6c9bd91a521be4c560e7810f21cb0c8ca914c9785661df440483e7197218f4323861326b6560c2bc805521ca542464b9791137657642448249262a437c1e78f6513364a6c187979ca62b576419a87cb19321a0c0d78b7d253543961598cb90c7a4d6c98a877d10120f9cac185792b020c0c17e90e50e8e1d6c7bd93412b1255f42cf85a701a2171cab095710d0a553c69f8abd151a2ae45be8a74aa9f2674aa7894f14e2384453954779a7e51daac4d1410d8a1d12159d583056555e62e389cea8230df4b0942b38566171c76e42b3a6b655e4a0882b32e46325cbac89bb0032005400b91a52f22043c4bd88db1236073c244868d16fa5764acb97290646548c1f383ef1016184c2dc8f652f063b8c6538571128a499c5bd552386e631249394b7da47e1f0420a42b3aaf250442bc95810566565c7fc8b7d1016191c94d91a526f64c641f4916d96e231248714b7d881220140db85f92d0e3f2a159d5792b024d6c5be87dd07060acc40586130c8e26ec98c916d2b110ace204880505652df6abc95810ece4d6ca0893cf0d025624323880b07ce2df4a919458ab1326ec94d979126f64c64aec832b247d56065c788090c8e1022abcd41126b61e2cbca957385fa3b9aab8cb0915022b0c8b28af2aac32a0c5858af522ca2b12aa7c99d134621c46fe88352dae438ca9c5523933a268c6fc96e5106a52a45418063158950462bc85fb2e3a18f4a085521a52e0ecaa7bc64518c930be3228c2ea9d748fc24487bd1ac948fe2448249021e48fc98752a79cce33742fc47918f224a9aa72c499221d51a65ce9041046e01c423a545799ba10fc88753ff8f221d129ecc5f90be20614b6a53bf91f24f6440897229f3305a42038647011e02445d08cf10afe0cd42f98f991cee4efa9ecc8f901662044a84958327731e0c9a4538b803e005c24c879914a535ee351833b002e4fdc3cc8d7aa70b10142c852cb8f32022c2498fa6a37b595c0ee50b7880a4c1284bc797092e1bca47cc0b30202258435086a30d3e23e40b481bf1825350601687b491f323e405989610d3e1a8c3e381010c2635040b58faf19510d661ac87e09ed33d447cd95889a831a5c35186a1147625f4a2b893c91f302cc080839d102e18ec6a088f9002a079c17c8cfe91f302cc0808961073a205c6a087db0b9a1f7431d86970d461a843098a3b12fa022c49e83f12bfa1d24907837d11f13d1ead287269953103c6784c13811e022419e8cf09727342c00b4a1fa132287a4b0c1010c2602cc7338b93003e0cec68580170c7e05a40df8f7f076e44146bd83b9051e07fc3b386f908fe126460985631e8e4b0c7918d3b195225845914f479a762bb457d9009199e368649585b09a7738c43fa4c139d463e6c7a88da0972702cc0808e670c2653cc7518b930ef63b5c5d1847f2782058c6098d3b285613d439e874724d62bec84c8ab71e1716c47b08b4098272e446099348972702cca798ea302022e4c047863f02d234eca158f0b087e440473b8f9b0562485a785c0b302022e4c0478169037e53cc7518d3b0c7e399c30986f30df24e2c3b3825b0bee418ca7590092d261fd25c9ce671722)))) (q (q (q (ReplayFast.packedGroup 6 0x2b6458a8489293e414c78654558fd2353c3f283d315e62b5458494d90e9a5da470d851f0eda5eb2976cb1b1a9e2c4a829c23f063a520c117828706f6014a7eac085056604cc6be967724da1b5434d955704620b44264869d2aa92e0604282b3026615e4af88b81066a4b0ca9d83af01f20a7416882cf0542014c9768e1297032e043e94d7dad1e1f4a5c0c987184a203c3b38b8124da360434d91fa970326344ad8987184a355cad6895595ee2b64a9b8b148fd7015409d4131826215e409985f10fd624a49f494848fd70acc098847d2f8904c62bc81330be617c40b181310d5315e48a0942729ea31ec111c69d04561b3a098c579026617c435485f302d2557c0b18b75010a0accab4813124925f0c068869d2b2504c615985792ad204cc2f886a90be605a4aaf816316ea02143f58955074e25d427293c900e62e0418e82230261350637f870515a904c62bc92490b3e1f2c87d820302620a1a5c0c68128a925d600b8fd48fd71e24b44801729b21fac4ab49558266203a3f5d2d712f51aa62bc81330be2024c494808f2cf6113e3c58405101d0e5e18c97a8826718f432281330c0215849a0860305660214323844f2aee2b6c57c8b21163a1e2c18c839709121a3477387b515920efc401874718f60b543f58b17061a26743808954889f021431e8645026618042b09341056e180c227878b06320e5c3da8c7b2f89113e31e86470c8a184cb6089bb26f60054bc88017234a1c14244897b11b600d448d86a8872f18f4322878b080a3502099c1330c7a191c3228613010a0acc2bc83972aee2b241df844f12924ecc2358473028e15844ba87472729113e58e8af915b62c5c22787012ad2112ca7c4397810a0acc099863d0af20e5c23e94db276611ac239863d0c8e19143098d7d13764dec00a9791002e4c648d284890e0a25ec46d891b0f9e1a344c3898d130a256c8a986e70ed62e026bec63d0c8a15844ba874718f61b2c0b0808b145a060c19b8364945b59f43e949758f161ed418c807302c226b46be808a88fb15e4ab492490b3e51b42ec80f701da5f0c34d869d126e21f44ba439782660acc31e8613010a15e423e844b2766051c5168b1315e62b5458a8ac309121c141df87cf130e261461288d517a2454c69f8d2b0e321f041cb4a2da0a62c6c4f68a2d14ca2bdc56c8ac71b361bfc244898d130a24045a48bd122a612ac89a8527262d414e3a490531b362e165c29342a0a72b5c56283bf0e16539a23ed56929a104ce31e8613010a0acc2bc813308fa191c1598645026655dc31e85791b022524831846b25de022a4a4c5792492167c2ec80f701da31ec362d33b0d9911f65908af915b62c5c833844f15b62c743808af909121a3453489f12ad24b5c225892b12ae414c89a847c889f2c7458b870120ce1224590868d14d227c455a954b168253e44ce8997089e329c6fc915308fb58942dc41338c7a184c04285790266418c9d992ef02c611f423584731b02246c039897b130200844bb88db006a252415b870509121aa678d87d3022626146239153229a1dacb4b447d810a15e4b9483350f961aa497486c50f1614443da831b0d021f3c4c6895b130e4f3c23e92d7293d5ca60b1844b010a18f432386450fa6261c4c68c53184a256cb4497290ac201cc23b96c106321ed43a38d5726862d045574d579aae2c6ab94c44b08ce3d44bb9893d12f625dc3858d3082670214159863d0af255a40998d812492167c06885d901ee03b463d86cd0d36564e4bb894912ea1c141919592ad131e2cb4494d90dfe26ea9afc64502c606342fb96432d8213e2099c63d056615e4ab480850c8e1914924859f0bb203dc09981312eee15840399729256a0c749af97c6ae535ddc2b087d3131a256c4c38c252d125ca4be3c31d051a0b7c3da57778fa626344ad8987184a01c47a897732eee1a04b94549f96362bdc56c949f15395dce19d8017054e4fdc1d75729a79e53bc23e56eb86f64cd2a7bc3c515611aa632386452d82005c3545457859e1ed2254c1671f9502162bc84a9010a17ec31e8c09168a2fa49d481b70932019c525408589521e3434f80850af2515c9d494312b365bdaa2bc4a90f1a1a7c04282b30c8e5f045078a5f28ae53da254c783095202142bc9729101e5bacbb986a117215f16a8b8bfeaee7203c20496eb060e126437d572981225ca2597d031165e0222818c6a10d4602225cdc5790be2024c04789292cf512a65cd8783056618f432386450c2602149a4965b09524d0415b90312a321f4c56d8b170e1e2a7a254c6470c8a1e0c9a482b30c7a596c9c58613010a515c24c86fb05f612a423b928d0a221ed2a2bc0550af2007435094571f4e51b42fb84370b4205b40da9569070a17640bf813aa0630b94a8c87cf13e228c45348adb15f22c845878b170d0e51644ce89a1129e20bc22c86570caa5da40e69030adcb34fc5618a8d2ee62a8ab2dc7992903095c37a96e50df52e6e322864727161a5c5cd846b29ed35eea408ac0810b35ec34f878d138e5f04b2d93a9080e0212be0c6450c8e0212bded40329df53bc6a78ab2967b1a8459e8018ad731014b5c808aad0f364c8a655519e325a1a6b5cd6b0b3d35ee2bc8d7b2f6e4504aa886450c8e2e4ca078783221e4d247d392e9011605ac98d57b78d2e11ac6c097b70f95554685b94652282) (ReplayFast.packedGroup 6 0x1ed43e382d905ae0c744078e130aed11f634c926c85931e4c2798b992cc509062bc96370be502de15980b10c8a18f43be8085016e3bb458e84ab271a2b245cd86470c2615e4120956908960b244db960b12fe11f434c8a2e88fb450423b87410a222552120cb1d09562b6c57c84891592127455a847d048112ae56d87090e022a7c58b831b0d321d5c81e87b488fb112c5648b1d15b60b2423e899f289511f65b989010956152c3da936f05f2383c34c873e85931d1c3ab93fd162e2dcc34286ba84830c9456d8af9091229a451889f113de252458b86850e023b8c447874704824ff45b9845884831d1c7bd93fd02e22dcc35e821b2bfd02de04280b10c8a11f422582c90c8e184c4fe824102661f3c4c680b712020054bc8801726f65aac29341339a821c1438386990eae327c54740b7848204cc38280b6826726145a48987184a15e405886450c8e0acc042863d08fa112c16489fd0efa2e6c5168ab91a7e1d1cb058977067203cc2d185d9026654ba05bc63d0566184c4c7882f293226145a4898d1202261c612857901621914323808508fa112c164824113fa1df45cd8a2d016e1d1cb05808b067203cc2d185d90266527430984891e3612ac082854b019e1ed42f695d6816f34fc4e680b71579090616480b1010a2b5c12087cf0e221c2c54d8c931625090604280b1056618f4322877d173611f42258a2d158a191c4dd8b0b13fa0b2430987130af2176c4c389851322311c61288d5169220d478c8d3f0e8e582c04580a9067203cc2d185d902662a6c56283bf07d20cac7f182412d860afc5d9839093fb0214058863d0c8a1df45cd847d089628b424e857909ea26dc4fe85f70e8e051c6048d410f9e261c6299343272a2b0a604d395158928b632386450c26271c89594232d825e444dd937b1236149e46d80b6859302c4322863d0efa02145cd86470c26149c6048a2d059135ae00b8cb38fa6261c6129674945b28b43e98987184a580a516c7052a550b262ed89e91452298456b8af516162ac456294f7137628b43e98747130e26144c78c471e32582c45e88d517a220bc0458bb1226a410c05482c9108221e4b24881a981326dc3a38a2c8a4f18f432386450c26271cb60852688fb02c4322863d0efa02141598b9b093a191c309857913de55a4293847c9737180c9a086010bce3dec2b08801a8ae1d0223ec49d13de11f44008d410f9e2e6cbc8967d0e8e223eb05888e973711f44008d410f9e263448096ab131e20bc4c28bd1130e22f4612849d13de59f43a3960b111e469498c801526f6437ca6c95a3229e410c46d80351a564684aff488f911e022a4aac2f90f69223e2bc8d6b249120062bc86a9956221f45624527938e44ac8d280152f2226ec9bd90df0646246c46d80350e0a12243e983cf130e26344c28c47117a256c5e8834b1a561ef47c086e705920794b43413381f2503440083e3046611da05bc7050f9e26145e8898d12b624042448f1b226a34ac2559153016e044c3de85272d4102c62bc8133016217ec2f88c09028e0acc4aa8af9102a1aa44478559159224a41df832b07d24c241c9878b11ae517c6fe867b0966170454349558af204cc05885fb0be2134c0428b9b19662054354855d0ab224a427c957d2612111c03987672a024f3c3e98987131a258c4ad8d7d172a255458d4d7d96262b545798705193932ce5cd8579026602c42fd85f118122054354855912524c243c5945f0cf6170489f4b9b8266223c0584b8187de2dea447cc0902d215e42fd85f1102a1aa42ae855909f2557c358c4052a991aa640a8c090bf64f7433e85c12b6d078e11a87630da904c6a0d90f71f3902c604282b302622b6c58e8af909122c843468b0f01622b240f186b10c064d0415b86a918f6540411a86d50f8e536c1b18b8111c25b24031888e97032b246fe88a9ad9a12cc447d61d153d1aa61a08adb163a2be45908b0f14d228c43548b168d6304cc15985790be255a45cd892901221536204948483c70acc09880b11592021457c8b21163a1a3456d8ab5064a512cb85899d0ade37f45648ab5064a2c3c5348a3113e20fa4659854d265102c609882b3010a2be458e8b0f16422b6c5348a310266078c30193410c020adc05883410d522c5ca80956726751aa624487011a9e26744d0894f1bf220bc358953718d25da43b6876b25fa223c59c40b196421a3453489f10af22ad4aa58caf06465ee44ce885f016222fc6fe8df90ade3864864820b0d522c5cb3b8b9f1faa4cea354c4890e0254dc634876b16f5078e1c581310566021457c8b21163a1a3456d8a69146204cc2bc85f10be62dd4269816302d21aa44a49569162e419c55a844f0e022d04abb874b133a267c28f93c91bfa37e44b281e3193a1c943b68299219222a2098cd7d02662e040988d2520a547ee18e822f0519414e30093410c0615e4a2c87e92a0208d434e869b0772385cb8f4d7da9a22e0609886012682180c1598b810b2e16746be8335258654ecb96942f06c2101c0da822f03ba0154a964d7d82622e043009341026615e46be87d32cee11ac4c38223184a47ec7eac16b11565c942fc85350f6a0b3c16c84c897030acc09886012682180c099808517020f9c20284071faa4b0c82996772d8a1b52829c3350fa60adc4c3898d131e30944ad882f25da3504a2a93cf15ee)) (q (ReplayFast.packedGroup 6 0x223c4c340b7816202dc2f483392b5203cc9a092f9283517a615980b1016e191432380150f16007400d86130bd2180c9a096b918f60c643da854b29a22f922f4c0850f16007400d857903c64924078946d18f613e436a80710ab64db411b40b7816202142bc80b7067256a407995a10bd23f067e080ce97cb2c3c88e8ab4816f191432380b1002a02dc00d801d2d720214159857925123a6205bc6450162191c00a81e3056615e404280b1016e49240688fb483c700740b592ef067a10141d88f5109f102c63238645010a0acc0f1844b08e2118c0588eed00ca005c5f294d9008a1bfc93cd3d9137502c604281e308da118c23880b10c8e1914159878b01160cdc68494db24f2180c9a0831925f21ed48f58fa909824a1c74c52798c8a191c042846d08c6022c68494db066e0acc2bc93b325a649e4a3893c906c1078e05886470c8a0214abe935f2d82019400b80452c2625ec9ec84cb0ab601cc0f193fca83708d436a53fd8c8a191c4dd82b31dda53649eed5b91b354f663c186faa6bf02c4abe808526be26b463d8c72a6bf02c404295a105664d7c5fd8e989c3b152ca8c87d3161e195470e945897f710145fd535f8162484692480852b420acc1534fb5aae245c43e98987131e309462896831f6a5b5a153c0d1054e27f65908b0f162e2be4543968125ae21ba153c7d3130e263c628969125ae5a0a058c6470c8a021415980b1089611c41538eed17ca536437f93b913750a9e04280b108c611c4159808b054e180c9a085e90b3a48448f589fd1d33545c46489870fa62b2474c8af8a4231014a9242a781624ecc0a3808508c6022c23882b3054e484494bd7c51592419c9ca5211a76643ec3c580850c8e19142bc977302c649a41f2831919bf3f5c2d142a781624ecc04284630116418c2e282a729bd27f62e28fa90b4304fc943804f07090a9e04285c50f16191c32282b3080a5dcc0b182a724d20f948f592110632094c3da8385098202f2058c6470c8a184c04282b301623bb4b6091a5002e0114b0984cb0a961f4c4c7882f0ca90d3e3a488ca816319140428579016226b49888c730da23c8c93685c50e8e31ec9a0924921f64a5c2fb84f9003e08dc9a0924901a20acc1a78ff92f3a1f4c7c0898f077e3144b6b434f863643ec06882b30af210149af83b3070e0c84180834f2f3902c62bc80850162179c2d093cf056616144fe97c513e228c45908ab515922c5c57c90671a9e0c94b85856f0ae226746fe83250966337a87bd2b52a352e6ea458385027d16861cb85a093fb02c49a083190bce17a43c58085056615e4202829d2ac62e6c1d9830d0f8e0c844fe8449077200b411f847f0f6a12ec2d280d127b243dc55a906724b14f6692f8aaea1ef3c347c88b1a9d3312cc54344c58f160c6c1458a2d098a200c7794a2d850a262c1864955a60252322d0c95519ae096404540b18c8a02142bc859f0162168492485c5252e06042fb84f9003e111c21f8a2d1d311aa635490f70dfe55c2516c5790bee134c92480d1010a167c2e2878b05661014b218a2d06420a3c180943927b2419cbce53d98fa6261c4c788bd12c63144a4696830e921c929e4c22507114ce617082df1c2d4c261c382889293252455752fd8c8e191435380170f2a283a5c2cb850f9d286e34f878d2f82284c50d52f9805a4ce295bc2c92d9e0052944c5c525f143861c38284a0933fe487090492dad43de87b9171961e2b2457c9165150d43de3e7898f18a25b5c43e90e1955a29ccb408aa89f8b1a5c9364fbf8a7a10fc7e54f8380de13a4044816c848315e4b3082409e3708b495b4e8d880a58ea707c0850b8a006cb634d91880e05a48d84d7d8d2e1f2a1a7c7d3131e31444c388bd050a0a2c1058047069e2aa46c88a72945b079c5164d09a5865dca5fdc3352ac52e6e2f493412a4a5ae2516c5790b3e49242e290fb2a41284e1cb8d0893fb0e5c4aa49ef887e3efa4c4c5030ca925562498448929354545fd488f984a5b922d0c06f08da02c21cbc6a10d46022a05bc0ed0b8a1682058c5790b3e4a249244085810a02c43be80b721c10216058877d1312021434c87572ade40f439f86cf0f6a0be451f40858566021405880b70efa26245648579162e0e5c048897712aa180c9a08601156a512c7bd8561133a1ed445f831d14262a7a1cbc2b3010a02c405b877d13122b244a48603268218047bd839709e6223c3a08ab5051e06741f39170872f0e5cabb4949816202dc4a48989810a02c415989c70592149eb679576810b02dc05880850efa4382255cba326c5021605b80b10efa12ac2938955010a1a643ab956f1bc654047c186cf0e7e54d4ac5947b147d25562bc809112ee180c9a086011ef641fc2b087b5059e0b6416b8b551c2e0222042c527095602c43be80b71292180c9a08f7b010a223e83f8579012613cc9ec808d0e823f140798a3f28f90216255808512aa223c4ce94d9131226ea4bbcbe90be217cc276815d1ef651d2293c0b10efa12ac29386990eae55bc81e86cf0e7e1ed451f831b1369149e25585271a8254aa4aac4ab016202dc3be89490c064d047bd907f2cea223e058877d016e223c40749498af22fa4a32967a911f15e4a1882fd28ca5aec30186011ef65ea2293c08515ae2ac4589870b1d1912ae04282b3016202dc3be9363059201c43ad8ba30ac2) (ReplayFast.packedGroup 6 0x2c415986470c8a15e406586a99dda437c43e9318819702c404280432bba0acc2bc816d01963dec03994890d3e1a641a3c5a701a21aa48b840cb8c8e010c04295dd0196200c1a34875870e0f7c3e98987131e309445e8c51209203440c985ed0e8a524c1808747145a578a2a6c16121d10d1e021816d0162191c32282b30efa15e46f185a701a251b407884f50116582c1548a1329fa1d1c120c6a903c505b604285792cc1032e2bc87ab0632582c4db8073011602de07885a68163191c322861305660214021938d138e44ac95b96c1234a584c02287d3099613344c7854b0b8a20bc6a4929a8087010c05b86032682180404280cb08c6167402082b308e23a640588043016e180c9a08601010a032c231859d00820acc23885970af205b43c1947f0f161e242fc932528be288c67d9053133a37f4623949d04820a9e95a87d0848322a4564416d8162010c05b86032682180404280cb08c616740208dcd0162010c05b86032682180404280cb08c61674020857902da50dc407416d8af2118c71d8fcb0b3a18049a0860303ba3a946d5928725f20c6426087b4808302141598335258650bcb968d9106c208bc114816b03ba0e2401f8041250d032e05b93410c06010c0658c7b2835032e15980cb010a010cad08e988197021402195a1016e18049a080b105660cd49618d911d1a05b415380cb0f120902153d6772835090619a92c31d1a032c2ab8241285e4be4150c2d70f690906068859909a2014418e87b50e8e34dc3e989fc8197342400c957729b225ecadc87d2816f02c42bc85f1016e24a404880930a9a0acc2bc8043010a4b4c05880b708e211b419a942729ea4b0c11482a706c902de2bc8043010a4b4c05885f30be20accad4957d2492034405b878b0f1203147da97c30d3a1a6c7c1960c818b0acc0b4929b2aee46949bd88752d0102de05880b72d76203a05bc043010a55f4ad48579016217cc2f8833502d202dcbe182af1afa1a7434d89ad0886584c942960c816f4844021c085008611c405882b30af20314a6d80cb0f0651fc3c587890bf24c94a2f80b71c1e013c94340cb818a021402184711c1e010c0658603018a536c042846301620acc2bc880f286e15e49f48e3b173504c60988b0e81970acc04280b10af2010c2f98147018a11c494b40c5810a010c231847101620acc2bc80c528fe1e2c3c485f9115605a44ba40c5810a010c236846308e2112c15980b1018a180c9a0859d1f56032c5cd880f07ce101412080850af2021c9a486a32235032e2bc81b5023a0cf47568fd4818b02c4042804308e2112c15985790be217cc5ba89290a7a3bd40b481630aae06d406290fb01960f9c120c241161e2ad457c9315150d09069e787d3130e26144c78c53184a2d246288c0b1aae1bfc6988be715665a0c1a396dc819715e4a7a942705420cec04283af05c20b6466f40c58b8a2e6c26780d1009e2f9495a87d1130e314c45e93e112a9010e02180c5016202142bc80cb0c064d04300824118f6088c93686d50d360b5cb8f8f8d0f12155c3da4f8d895236aa120c2410086383a70ecb0f156a2b24543944b079a4422707c2b31d31090606586012682180c02180b1010a15e41208c7b044649b4944869b2e3d090604285c504812fee7df85f884830acc02185790b4a0344be28be48263552c0988a86808702c402182b3010a15e4b3b824121421b5463993410c020b4411882dd04561f1c34d8fd5075e0f9caaa4043818a02c41598bfb0196180c0b680430f125b5470e40438566021405880cb02da2fec0628fab008505b604285791c1e05b2021c3872682180c2bc8e1d0aae3e3402180fc9f1b014426584951f1a2ad458b90672a962c74a8e8a9e9f1b1f4c4c38c25256a5ef469c40438aae0c74be387b5097a49a416f82d50a920a142f5955f2c8a010a5fdc0b1010a15e42e2816d17f605a42038fab0bf2202c7df87a3098d05b6455816b02da17e25fdc0b1010a0acc06285c517f6180c7c64fab880e203a7c6c5c503ba38742ab84d1098e013c24a8f8d070a034408e813e9f1b2f943e98987184a22f44aa92b529dd387600c897497f715e42f885f316ea05a4aaf816d002e13e402296130ab63eaa0b6c5572471031615980b1010a15e4049808f0196180c5fd816d003a03147e5814727d62e6c94b8c7b0daa082c93a94ca973707742e28b9a82db2fec06586010c06023c04980b10af23a0c27c84472f860acc042878b0126032c300808f016215e45fd8e8309f2180c0b68fbf1f4e02dc74c85c5231902de87b80b697f702c42274be5956a419c89340cb8162090404240b7a0ce078a058c2b3010a02c43228647002a02dc3c59063019638745fd847117ca3a6270ec46d27664bbca6f816100e60c6499c8fd697cb02c406580f306720acc04280b708e2191432380150f16184c2bc92d326822fec18c92f91c3a1ed2065c2b3010a02c43228647002a02dc065801b003a5ae42388be51d313b1616a87b497cb032c30191eb0162006c3228647002a0074b5c80b70b3a165c04282b317360414a688ab51d8a2b22447c257097f013c14341e3956a2b2458b8b1d1f1a2a7a065c6450c8e02c400a8085016e11b49d9816100e60c640a381e3056611c4831878b29be12fc7eb87b90e8e0b54401830d0196095c2f48ab515920fa49cb45e98fa6))) (q (q (ReplayFast.packedGroup 6 0x41f488c810508fe0e840b580cf187e03441dc8cc508b64de21d0d405072e022c37e8449060217b41db42b395d627545268a1515c62b7c5748ae5159a2a443e986872f661d244c38985131e311c7c08da918a62f4478c83b9058e083c22c9135187e453401481471b26434c088832f109504c63228613008204c468592cb05920e84159878b1ff210f423c8b17095734f4557447988f212ac5908ab3203a2a72255c68704a511e657c8aa9203a2a4a129c56504a510f67fc82b315922b1c55e8ac30d0e401a1d0cd0b0636095c1d0888f21c10e863c5898b04760c3416f88030f650d3e56493e3157a2f642d842c9803a01040b5833d1ed2590a098c0410c8e19149c594052cb604c402082b30592184c7fc838503ba0e841a78b17155e352c540434f8d0e0d3c6fb8aa8869f15948038d73150d077602a80410ba2191c32280bd03ba05fc0c3806f03164dc42fb969f1f510b265648ac715862ae476986871b850ace5758abb15ca2a9c80e8a9082631014159838502620e84b9d87491b6e5d3a098c0550ba202f40ee817f030e06249b8813107610ace5758ae915ca0d3c553429f8aca37f4653885f06e24464341894c84a70fa477187c308fe234466986fa848315c43e08b812651078e7818ac08263031c7d440cb8d2e4e7c12c910f280a124c9d340c5861e19d2058c47f0df5021621e847881072c2c5718ad32a162bc2021cae31b822bc2020c085008218f440a95b2808303149a080430efa180c7bd907f2c1202c404295dd0af2032c020808928ea0ce407980cf0376203a020c041010a010c3be82b3018a4d043018f7b0262020c6b595768083032c04280430efa03149a086031ef604c483f960901065774b6792b70082584c022859d0b321332065c0c52682010c3be86031ef641fcb04808301620acc04280cb03c60224a68880f07ce06c47448e1d0b8a03b42d041e380860acc04280b101060314065877d2682180c7bd813120fe32ccabb41318aae13cc40040878d3e021a065d3410efa180c7bd907f05660b2425596cf054a4d243e380652c261d0440785eb0aee0ed418e9557050d03162bc804301621df44bb8083168a005c15995770fa6261c61296750af2021406592d3008602c40418b4517d217ccaee936302c603140688040819715e40218b45010602c43be897721be0accabb85f3028e1f4c4c388d501964c64ae38c86819715e40218b450566020c058877d12ee55dc86f83cf17962fa400b8323001e1f4c4c388bd069a03441a5820b007e019404293490be6058c5cd880f261215da041c0b10566021402195dd0efa15e404789c702da032c30193411ef6077426296091fc20a7c18c960b0d061f1c34c85eb0116203c1f3808301e6033c08d95a119f64cb4225813115922be4a6b88a882631f4c95a898718a63094a1d86bf0416271470b408387be0b8c1058131010604140f187d3156a437456441e39ff2360a098ce1d02361f4c0678987131e034445e8c512091032e05880430efa271c04780852bba15e45f485f327d6032cb3d85a303c60584326808a8197032c2bc80b10be6051c0218be9138e023c04282b315920fa41208130819702140658579016217cc0218be90efa05b44e384710896023c9f581472bba15e412085a30fa6078c4c3898502c2314c5a4808b1292582c3a39343181105b6047809327521a7c5c840cb8086271c04785792cf202c632386450c260acc04285790162032c776800f234a005cb098de1253603e42e28c2f0279032e021816d0af202c404292d3008657743be864d0196118c045833901e6168c0f181611f81078e7bd807306323f5a065c5790c9a271c04285a72b52325ca3692cb13dd02c602180b1019605b69a085e71fc102c604280b108c611c422582b30c8e191430980430efa3bb486f9349002a469400b937b1376536419191bf11b600d448d87d30d0a2e145f38987188e1d443a982132aa223b2065c085008657743be816d0d523a44021877d010a5774159816d0d52032c1ef80b108c611c432381df070e153450d808b2c161d1c0f18ef30636094c260828a83c717a40f146a99ef601cc18c87b2898b3deca5043478f560aa617c873e82db200c06583df010a02c423184710c8e1914021877d056605b412081df068e2c3c5648af9098a15344bf8a1b2c160aa4a7e874703c51316042846304820acc543877d0af23dec7eb85a301a245921a3c647010a010c05884630482077c06583df02da200c23882b30efa0d1c2a68a1b01161a9c43a4347810a010c32380b108c6090406583df08e2112caee877d0af23dec0398fd7053e52242d182e30d061a7c068820b2ae2558437f8be684834d3c7489647011505b6aee87ab0632582c039808b1d22077c2a640cb810a02c423184710896191c32286130566010c3be87130af2176c9c689c722564adcb3f8ba1269246949bd89bb11b600d448d8d9b237e1a1419183cf130a263c5c28b8317722f4441787510ea6411486982131082241c40d8d93091a2162058c6470c8a0acc021877d0162032c301934125fa41b42f38f7b2c123f843a08eed00ca584c51f82cf050e22b2065c0b10566191c32285790d52032c05882b3010a010c3be857902da0d1c18382fd0f721ecc3a38757070e169c2cf80d1098a12ec5258240868f41d46f183468197) (ReplayFast.packedGroup 6 0x256c6128c3123d22914ae8882b10a2035c487838f842e0e3cb2e467595822c2434296ac8c8f17440208645a15e2aea31bc9292f8511463e9898f105e261c6128bf501ca401c30e8621065e0cb459c881f0fd23d7422883d12ba117b669292ec8bd34b5c58445d1810a113a2bbcb9f046201ca120c7d3130a2f445a4898d12b6261c6128a4d13aa15dc553824111da0cb419785a119fa492c2d6c36d0dcd16863109236848329344ea856f0b5a550412096eb091e470c53c4577879e2d0471b8bb882db01040429305216e1e64183939f02da54643e98aeb15922c8458b90670aca1a1c7ff454d95760efc3e9832b0566261c34f90f0871f188434285650b5e04443738b7b08aa2162199c5650f9e26145e89163130e2fd461b8b49131a256c5858a5915822c2419986850b6237645e7863685730ef420c82b9071d11e62bf843f1d05021602086450c8e021423c93b90165131634b910e88f3191c32280852d8246949bd86131dda11e4020978d1376005c00a8045007e1f4c4c38985131e2fd45e8882f1b9e542c32a844b19ee5e4223cc0850c8a191c9dc40e58aca378469e87d31a4e261c4c2898f188e2fd46128bd1105e3c646e787e921a61954071850307a2404a042c08501ca11e4bca44c18d3e1e4223cc04101661a7c32386451721039602080e50c2602144e384350bb6079a1a6c82312d9079e389834d03ce491a21ecac1141a291456287d3130e263c2628bf5105e123c2448dcf2ed2195441589892e610d3656f8abb077e0fa43e9832b2b8a261c4c28991184a23545a48bd1106a0afc1c883931fc607b48638bb2866700f4585848f091a4c5a072c041010a271c309833315f22bac5648565186203944cb4333810a3b5c23f89c70c260ccc26287d286671a7c3ca89c700822aec1df8f810e8e1cfc1808cd681cb2f445a48af90b620fa423f91511495032e11f8f02810b1914020878b010a02ccbca8811060e0bf43ed86fb1dce12ec67f4085808202140658435248e021402080cb086a184c2ed80e503cf1f4c4c3898f098a309441796072932123c5fa8c37007a3094172966b1b9e1fa44c490452ed24b7a072c9d5149a28545718ae927ca2b9c55d87d3077e261c4c28c47184a23545e88f191a7e1d3c3a6884101ca23b42d883330662094a072c8790f8215c46c982972955032e06584a1010a0104172861301ca28c45348b21161e2be458e8aeb0d1a15941a68ab503ce2c5c6a7899d13422484653882f1fee446432a9769091e3cd21a6cb1d15f229a44f88caf133a26846539079105e0d3488c40e5819602140728af515ee34f455481e727ba2bca072c04101961284042861301ca079c3e982c90aca4f3c1728987130a263c6298bf5184a2f444178c372232458ca4c92ed091e10f45868b15208a1bfcade91e92be910f66128bf525ae2c247ae8dcf0fd25da44c483d12f590b265748ae727ba2b920f3c1e70c8e19144d68f232a02342495d40e58fa60104309808501ca159406584a105ca261c4c2898f17ea2f444178c37223241f48b194990592373c32a86571312148c2a88199168d0d36194832720090b26612856516162c34556848d168225e47ba874f0e9a0ca41938b5081cb27545268a1515c62ba49f28ae7154e0f3c3e98f81130e26144c88c470e9e1d3445e8bd1106a3c6441488491082219c45c80e510ba16c4194832704a7123440d40e58f8215c46c9834b069a083407281cf25e105ee34690d48197021417286130196094c4f88a31161e2be458e8adb2a1624ac6538c25128a1fa4bb483d102f5094e04282e50c26094c57a89d914322bc456787050f9e261c4c78c25105e1fa432b83d1039205ea129c0cb0082021430987d3130e26144c78bf5184a2f44417950d010644646e787e50caa37044c48efd0e9e36720eecd4115ae04c63858b1281970104042861315d627545268adf15d24f945738acd0e0a12243e9898d130a256c5a48bd122a61b9c69591350ed60902042c0410f16191c3228613010a1aac34b8d0b221e1bd423f823f0262032c96582c9069e3fe40ee84c50fa62be455a8bfd04a507765758aa707d21f4c5a592988263021434b80410c8a191c887847f1a16501452f8613281e04c43e58cf3066a0d540ee9511098a1f4c5878af92de62a1a098c6450c8e021434b910f281e342c52f9040810b01043098131010a342c96581e7087a5f1458b443d88f20d0421e8b21161e2be4564868721a910f61a0878b098210f2262c987130a30945e8911924c910f621e847f0de61a0ca2c899d188e1f3c3868a9727e6435454644c1adc611fc21ec3a115ee10f455e43a197b244620f3c78b080a05ac0f38c3f05f24b0c2ad87b5005a143c977408580821914b2d808507422c5c54c8ad50e22546a1d0c47909822b6c54f870f07411306bd9951a88f32bac5748abb15ca10f61df8f9087432b6c833845b2df62c82159caeb15d23e445724085880a1914b2d81310082184c1598085162e2bcc5848a9915aa159438887d51cb626144c78bd1105e3bf488c40858082184c09886452cb61014159808516422b64bd9953c810b1914b2d808515f256e49f940858082184c09886452cb61014159864727161e2c04283a115b6116ca898d4e87435ecc1d04085a81e021488743a18aca0cd4a0286130f9e261c4c28c2517a2)) (q (ReplayFast.packedGroup 6 0x259448588511b9e48bc7fb9243108a0a44392429f8082035c5758b0f156a32bc4ce892121722be42b2977b117e552c042816d04a6250cbb488df119229a451889f10f06203c1f3832325320a7c24882e900d2187484e425380822bac5fa8c251b82373c65787e90fca30c4068844b156a0ee43a3906715920cd41b28253045a08d4abb94072ab61b12072c6a3140d035e02085db10b2035c07282afa15e2b1a072d247022a5f144b687d301ca261c1e08a0c822b2aec1f4864681af2164020816d0fe2176c06b89d914a2286456f8af115ee2bd43e9868d130e26144c789911a7a30940188b49105e20d455487e91eba1f9419a83b907a21d1c3a6884500be2104435893f04a64dec28f8789055e213431c83ed049e378408a8376855f07246a98ee10cb9094e0b484070761090634e969c81af216412080d70aca1fc42ed87d3130e26144c78bf517a220bc45482af1b9e1684693844b01a258a40728b1b091e094c3838a9d1c922acc11986d50ec250ba129c5651a4e03443e9898717ea30dc4c88835130a2f445a4898d12b6392455982c907da093c917837706e2043c08887bf065a038c373825310c10b263558b3910a220ac47889730ef2567479c8217104639cc0888e7506ea118412484fb153a08cca1740e58fa6263c41796290aca349c4c28bd10b42261c5fa8dcf186e264441a8c250fd23d7469e87e507a21d34072884500be210c30e8865121e2ce492183ed12aa0b9c3418cce855f1f4c4c38c2517ea2c344a682c9066a021402080431b9e1fa43f280d108960ee43a383650d9a08b411a87c52ab60aba164c16d010a01048d28f9902d2007c34e822d1bb62e7206bc5ed279e176c3e98987131a26145fa8c2512b62d245e88c371152035c38286ff162a2c2452e87e908a23d743f283d11379035e3e9898717ea30dc4c88835131e20bc4c28bd1169226344ad8c250aca2f3c16485a11b9e349c29d8a65162a39247fb91e908b6265406b838fa45e286a06bc7d3130e2fd46e78455184a47a42b28ff714ca349c4c28bd10b422d244c6895b131e0fb460697af10a2242406b838e8a7730945fa89792ec6353c3f480311eba0cb452e83d121390b262f48b0c848301040428ae70fa6261c61282c904821c1c3828a91159a14ec2ab8789008234f43f28aa70e8e327c3da87c5055e1a7418e955a8a7705b404280412bf25e34af88f9902d25e7c19d83b11bb63e6c29d424180822b9c9f282410a3e2ba43e9898d12b65d8c4c7882f130e30945718a15149a2754ae289c78fd21f94bb483d118dd09060208ae90fa626344ad976315c605b404295f92f1a57c47cc979f06760902164c041059126f63a68845049e0fb43b6887c90b3010404285db10b2491c3c1880f07ce191c3e989871426546242cc16d010a1e0c407840710b22bdc9bd87d3130e34f46128aa91a9e2bcc463d39b138d21664de8859118e1a5c3e98ccf130d231e0b68783010a203c203934907ce27f458a87d3118e1c343858987150a2a7456c8bf5009e12542ab914b099527f63c1816d010a203c20393490a3e15941f387d3118e57144c3898513222fd46128b4917a220d461b95db13de353c2d087e91b8234f43f283d10e9a20a4bd6886701c60444197919290b301044de80850f06203c20383e702da1f3c42c8987130a26445fa8b49106a30dc4fe8a6529763704724922f1566286c58a939b2692271e84b89c6943730945fa85651fee47a422a8829108a219c10b837316e2044407149fd8f9e261c4de89fd14271a5c66749c78d2e01044e349fd8f9e261c5fa8c37132220d44c7882f130a2d2461280850f06203c1f385db0bd2373c7ae8d4f0fd23704bb487e51a7a5adc52e83d10e9a147c02f8829108a5eb448788672486255417387bf0d261a548f2919285cf264441a898712c600c439380e305ce45124aac95505da0cbcb19841e93df353c58449bd810a1e0c407840707ce01040b695f90fa6261c4c28c25169226f43c180410d2e4e6c9cf9097047e4a6455389c79d462e7411694f2937b01044d6cae91a9e2b924bac2d1056125b65858ac10d1a50ca43ec6eb06e2123410b448f891e21f24aac715200d25365859415155922b61919006915300f401c89bd1431223e426881b02222eaa43ec61d223121d61f48ac690b300f401c8dd91431212e351825524352006b408a788d7f2b6c22d8b168ba32b8c59f8b0882db0214020816d01661e645c7444f889e2b020b6c5d102da2be2323c9d5149a2aec57483bf0fa60cac4c389852b8a3e0446a8b490e9a1d3c85e83928ba305b42e89246889f2c3458487492729079e1f48ac082db0214020816d03ce113c21a443d845a4aea0abcb210d1a15945348a3113e22c5c8338d4f1e622674197832d194e1b1c2d0885119fa055a0f3c16d008217440f386450f16577c32390af087918866e787570d324b6221ed5df05ca27345068a45087a1f4c30e8621130e21445fa8dcf08961afc6f18ac68d7f1f4c4c38bf51b9e1594346845112f2113410b46478aca2b0419587d307d2261c80389790d0643c458642b9a0e20ae20f3c16d0ba2010417285db0c8e5f1438981e72bbe19d633a86ff0d5342bc56146758aca1f3c4c38c250cea50ec3e7898717ea373c22a845d08b637042b2898517a2458c310861d186e263c4178b49131a) (q (ReplayFast.packedGroup 6 0x15f44be49fd828a2a2447e80fb00da01bc1dc92c3186a2b2c8db87c50af615f41958afb12fa2dc411688c90d9e3094b2548fd945a05145448afb021e16fc58881cf14462b74036806f0af223f41be8aa1009204a44368b4909662b2c64c8d81257523f6511957d0b7e2c4457d8145151203ec1b186cb13fa23f2516c5bf16222bec0a28a2794362a22511c145151203ec03687c926d211acabe85a7160e4c7c57d856d10c22c4247eca2300da051447e8a88944731cc2e184710f8a28ca47ec11f163e2b7447e80530d065bf45be8aa093fb1a5c4fe86cd0d9e11ac1168a2f12f927f64fe86cb2afa286e583856d10c127f607d806f285e271e6198aca828b46b402a814491fb2b7424486cd193e1b3c225847308d62a8402a822d00e64da44be870901f615f40a28a89039e012425788fd120a2f4443b903b02522c1c0828ebe828b03ec1bf85c7267a05124dec7bd16f925fe18f82f905fa0eba4bdc567160d25ce4aa87e092db23e4a0c495597e60e0455b894d86465d04576493f879e497a463c7c1065e0cb42db85a119f9225619a8361258a03ec16f807290c3194c430488f8ca64efc84c88619fca394a42cc0d1107e04948bb89d2907f2c1c47c857901e63a8ca7886a112f91e665c48a891bfa23847ce46c5840a1f1c5f8873f0a1e1d1235fc3cf07e232bc65890c3134519d60208abe8c7b0f3c4924451a4f632521e0c32d14dd0a6614c8724822b2bb4b8d8b18810b1afc57540418082021431e83c1022a114433a46b18eb6289c3d94675acd202122f4c2350d9d15562aa8f40822b1144ac18114892325e4b1c42af832e05cc87f4115822a1244abb84512e462b24195804115d62be42b28b210bd22c74346964c822b19d408a82ae8c8f29d4b8b8aa28c7308c45cf41158cea11442f49247010a18f440580410bb60454358876707ce15943e98987131a26144c88bf5184a256c5a48bd1106a30dc8b195db0c8e1b14346863912f11b1661296068d63599c04245e988a217a233ac67508a21244b9195830c4119d624884510bd25c8cac1804113764decbc68019002a005c34685651236236c01a87d3200e261c191832f17ea30947ae864710ca085c246924b021e038c6e046479eba1f94322c74d0e9e211231cc565042e21f4246836d2495188600c8015002e25ea30ec71d072117b60e8841e8bd3021431e8c048b5b08b4367453b84162efa248c0850c7a11442938041092214ec5758b2115f22c7456485650d1a5aba29dc491010a18f422885ad0f16203478482fd0a7516b62ed8041010a18f422884910a4e04542f4878b101a0bf43d987b90e8e157c2d692f7157916b63e985650d1a261c4c6898512f2256c5e8832b15721c1424485ad2ae917a6562878b101a153617e83bf0a7700443d945278f32201a248c451010a18f43584451902a021221ec697274d10d68918aa281af5444bcc8586810b021406b804107835b64059433381220464a4b81c100de062c77442e7887e1262164c0151f963a0c00a8f8309f10ae65788b0d14fe2c2419584b30d0e4702019cadf15763d140199754853f40b4071425382d23f2a0f3c7630f69067619a836082db095466b4137aa722c2a06bc0d7026e0214020816d086a4ea41f3878d0d3e2b2419590f1119233520b6c16d01ae04dc9f4819c82db035c0b68041026e491c32287d3130e2fd4310416d808204dc06b871302da1fc42ed8253248e577c32281e70c8a0a7c2b287d3130e26144c88bf511aa2d245e88835186e22a424785a106560fa478095db245e0dcc127824d1672044443d82b92139079e58486ff03cd0a7e56089cd141a291498c8ac30fa6065437f8987130a263c3ff8c2517a220bc22e91e9091e392414f83ed1672210c33a904484a7010409b80d7010a4ea43c6869f07ce153492386f5047e094c1a0829f21ea1f4a14fc565139a28345228ac30fa6261c4c289911a4e2fd45a48835071e373a129cff9182d09060ff825a83cf1f3c4c28b4916162b040f383330656093c1b8413781ae05b40428041026e149c3c984f31732501ca0485f91cee058c0b5807304a625fa09bc0d702da02140208241026e1e4c2798b99280e50242fc8e7702c605ac039802104a71a949e1424181ae0214120879309e62e64a03959b0bf21f1c0b594ae848309040b680d7080e0104afc87d3130e2fd46e7844b07ce264441a922f130a2d242b28d27002a005c00c891b006a236c7248a1b1bc659fa120c0851cca035a0abc8451082208c44781112325035e020829f01ae2bac042816d161e2be4129892b163a123c590868d086a255c4a188c914d228c44f885db05922ad40ab82e7133a24846e7844b0482540436686d10ec210f2120c0410f8a090499d42e78d1a1fa43f28f5d138e0f443a683ed049e1db442186eb122612242a886550b5e0dda0abcb210d1a159451889f1162e055c6a7876d133a267c49086c712ca373c485924317290b26657832320f2267214fc08502da010406b8af904a623245908aeb107e0f9c14f834105922b241df8c31133a265c49088d31b822be451889f109660cac1c98391210605d4056829711290b2614f8085107e0f9c02080d715f22c3c575816d04a6250cbb488df0bb6101cabb851f05921e0c46342c9964215945348a3113e22c5c8338d4f0d0e26744cf86c71242) (ReplayFast.packedGroup 6 0x4066c18d53047e1bec37c87670d0603fc56e8115154242645658b191f7a1c3ca1a40ff98e2309446a8f1d1a95035e76b88170fb616fcb83809700360cdc35181190de61be43c187851b8a08fc06b863f0202102c07f836507720f8c5d0866f028e354c6c1c3f1236d354e69688c9184a2354b428d4b9586361c563466f8c7e17d433781c09a5b3f8ca20837681ff5ccc07f81870381035e40b87db0b7e006c19b80d699772bfc3a48b0294473bfc57749619e8a0dda2c1caef1b862bfc5708a951606160c568488f86ca50bc1ec88018aba5e8a2c1c687023b116c3878d2c81af160c9e840978d2e025c00f822d20d20474812879d0fb6035c2e485bf1739035e08e90250f06025c7948697045a41a43ce87db0ece2e7c3a3837f066e1b444008ecb01ad20062cd814506ca331c1dc8cba823b11fc40088170239200634b8097045a1b4419b8e2d1a16007c3ed84b726ee126423cc7852701047604b822d20d21d843a38f2906fe1a5c5cf83371a16007c40887d90f3a4e7c11f81ff2886047407d81450b460d9489283b9075b32ec656411d8d2e1b442258b9d2736035c3768d4b12c250bc0ad8fe501a20eb41f387f9135626bc4908871105e163c4008d9081af112c5888afb21322a2444780d6812f025c23c843717ee360c34b86cd0f3a4e7c12d823f0e8e204423f8d9d102e04743f0837f1f5e288c0808d4b8fca3236430899c9447288c6468af11b662bba23cc697204a354c064411d9b06205c04b8da91b3a174c3ec8811003a1a5c5fb86cd019201543a38c7b0ec21e7407a8821273e096c0478faf023a04ec0e184791fca352c32b8943128230945f68cad1a7e2b2a6e1cb3f1e5536a6232849317ee03226cecd83102e204404b86972a02303c235857b00e61b34519957d028a1e742e38fe5204a11fc65689ab135e329c4178d910b6216e42b68efe9b2329ec7048af09b071a5c04b8d51019211043ee843719e635261aa87ca991b32345708a7d167e0fc4b1e4c8d8c5215b42d88ca71d2d288e57d909915122e346b249ef94ea2af49f1963c90c337f465387eb14ea2af49f18d648fd755247f140978d2e50ac19c8e2d012e1f6c06488610b8617243f54861a6ee1264066825b24351fae34b942b067238b404b80c90fba1f6c66095010ba63c8c03984b7092a12ec6f18cf306ae033400a825b02b2335c73f85630b0255647f28860819b198c67f40c98d2e033204bc69728560ce47169501019231ec03986cd08de14446a487850f0e025a064c69728560ce471680c9019b323481240c9902e1a5ca158a2f06721f2c2c086091022033406480c30ac638b44f787eb03be064c1ed8a228fd70dfc84f91bd0fd5288e7f2869710c35444b8a8b1115f6218454449ef8d2e50ac51783390f96160406680c31c5a0244047849904b6205c84f860910223f9434b95010dea1dec3ce90690d9a112c25b89ef0fc20d5c0c995590386544432b8a23128935ae049831e9acf40943c284c4875b0f6c1d64d5780c204aa6a9cd510f3a327a6a5c23f0d2e2bc400f84370926125c5fb86cd207a2a5c12d8c7b0ec20b943318cff10222c441f88d4b06ee078c087882114fd352e58883f102e22b4c5788a59144227844648dfd17ea23844d58315195a310478b8fe5167255f44218ae30aca4572133c9ef0fb6205c3f0837f14fe2bc40878edd16220fc45f98a9704ce1a847d386ed0dea11fc21b8493088208fc56985a5009258f406887c124b527be3ed88170fc20dfc53f8af1021e3b7458883f10ece1dec3fb8b0d135626a46fe8ca7184a2dc41bb87c1047e27bc34b8d670df1099e3ed88171dba2c441f88b0904ce1d9c3bd93511619099e3ed88170fc22fcc76e92bd06fe1bb46a987c50d46260407985a30b4a145c23b82671a951bb653f8af1021e2c441f88863133a26ac6568fe5277e59aa133ca9716220fc453f8af1021e2c242258267096a11b46a9869f0d461bb402287470eca03ccb53958e9aa729fc578810f16220fc437a823f06ee37f44d58cad224a39fc3e583371301099e3b3877b0fee2c344d587490d0e253c6fe8fb30d82099c1bb46ed96121f1c34f86a30dda2c3402287b50e9203ccb8c958f047250ba6a5cb091dae11ec26784cd161a11b43d187490de61becac787c70d46096c961943c9a931bd43da866304b5315e19183bb18ad34c61e792589a1346c46f783b099ef32b41f8940b1355337e8da8ab698af315c6a34cd5ac86103a669caad07e2356a659c33b2625280e58c8c471406321c5924a038fc22c6445f838114062a8264bc92115da128408a90990b0d321e38587d0982f08d40394c0d83ee409a605c8bf2e2e2bb2604c5c723762bea602c483090e2cea5fecf070d261d525f8d19f064e1d545f2c69511d92f2e23f8dca977f4e5455e4bb3887e2e8666e84f8973706f432547fb930e26a43fd87d316492e16249846509952e0e5a28aea968f1f1c3e484488c9f1a146d4464b8c9601043274b458b122cfe2b3856515dd288e49093ae93fb007408e48fd9632426457681151a590c5e057817d16a1051607d81450b8611c46748a33045a28b20a2c0fb00da2b740a28a89144623f44fe8365062e08b45508049167e4c7c9a081851622073c5168a3308d625f40678105025221c44a28fe50cad28b62bd8a2c967f16a42d1846b145b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fe516883f160e53d49244bc5978a32da646c335191927be0878b1118522bf42598c9513de2b041908c8d96ea4efca0891252af64f444c04c71821e0fc44998ca711a226ac259837713ae1fdc6568ac1047e2bf43b3861316ea1bd437d86a10d460112636c04115fa15b45e88da71873184cb6c4bc5935637f465389ee977f2bdc3a48bbe93e71bcc3d184ce912f1a8444b4855866e4f42074c3f1196e187c4d589af136221c46fe8ca7105e20d4012900f13de29c45008a7726a60c5489a8845108221944118d9301d20cbc08890c710a927be7ab8c9492632a248b28aca912f10dc8f7488f960e0fc47728b0715de29f454a8eff009230e40e78f2e90c32504376cbed1a5d160e0e786191b7e34ba1f1ced70d3e193473f8044871f0cac15c91571a1e26742998dfd249a3dccb1542b9acd61f946a78747161a1a7c3bd908d0dea090439f42af995a49ac4d487470e9223ac58685df0d3e1dec87e41e3819a025c0f193bf1fca0abc15c8af1162229fc571909f195a174444b42b9855e078c9df8097019a36a47f282b915e62b7c53d8afb213e32b4567905b13550ae60f193bf019a3f941578da90572025c5768aa11512427c67c81151b9e51ac48e8cbf1dad0ae604b8da9068232dc1f889ab135226c44908dfd106a0ae45008a39138229e45408dcf071e162215cc9af105e26a461289ab194e248404b8da906fe427c02a85b50b62195c082847f03863b5c09d80d10b0601744d642af83c64efc0668da91fca0abc0e7865712822fb47298cad15f50abe06681e3277e36a47f28af116222bf41f88da7194e26ac4eb41e3812e033415781e3213e0ae41f18a8914ea5cac53d42b9812e033415781e3213e2b0415c877b0dd90f8ea888d8307c64e244308acb00c60cac91088de90c3187c7a18c66855f360c08093e306ae43bc157435795e2159457142afa7c60404b9b93e302021f042b2856b14a228649328d0f22ae267431186251bfa3ff20f1c0cd012e0d5c08f80ff0cde360c4308a2114b22a5c5698ae31612174456083bf0656078c46b88e113560e441c9841b289a310417882ae83c72b041958a59144227844908dfd194e217c2c581e326a640ac938868901560914411811310a121866c1861f18ce26ac4d48ca7184a16c423f8ed728b119be5798adf159e4e749324357819a025c2e9826706ae11e653d83e395f643bc55e43579b064e241ab847f1dae0f8c30f8c671356329ca0b94a50d0e354a1abd5111b0603fc1aac61f18ce2f3488c40ff822a2b2c8e88c6d1861035e3149118819b205c6a880d7003e1a848f7843f019a1dec37a825b24ae1d12066c8171aa2035c00f86a1019a47bc22087db0b7e172404b80ff1d460f8a066c8170f061bd412d8307019a0e744064101a13201046d440ff812e205c3ed85bf01ae1a8400f8d512e0e04049df80ff27c60efc1aa8ae915ca5d548948d8686ab4f8c1aa85650ece2bccb788af681ff205c3ed85bf1aa2035c00f86a123de11fc08093bf2e0e00cc04b85c90fe2102c23c8497087e007408c83550ece1e1c00c866f028e057407f83b9077e53545618a7515722af41908c9508b627ca1aac7f11b0647bc23f86f5047e096c43089ef0cc626741df964b0f65040640b87f1012e1f6c2df84791aa2035c00f86a123de11fc00e85c92e0e36a41ab83550ece1bd411f825b0cc603347b387b30a961d1c8f095430066040464687e686af025c40b97071aa21f6c2e485bf01ae007c35091ef08fe36a43f88479003a0d5c3b386f5047e096c3318f670f661d948f082e12a8653546c18321238234b21abcda90fe20d5c4988af31a2e0fc4447493192622f1456c4931926231c268bcd65223218a453e493188b619ae5fa93ae88f3035c40b8d51003e1a848f784411a921f721abc3f11b850d5684487bf07e21fdc4d58dfd2dba32543438a8082030efc5618ab9157a2a349f194410e1e116c89c40d7902e1f6c2e48d51023a035c08086a31261040604b88171aa21f6c2e4811d01ae11e43c187670fba0d6c1aa83572396082c76b85bf2e0e08e48f780712e320b7c34187c52dc21eec1ce866b0be236a432888fd0202370c1df8ac315722a343878d1691fb0ed41d781b724fd19461f383af1b0511e637986fb0d46096c6e882fb05be1eca08ec49926ee024c23c40d7902e1f6c2df85c91aa25c1c04b8ed701ae47bc34187c50f8e04749df8d4b1b3a1d9c3c287870ca233c465483e70376022406780d11b86160c02e891d17da1fdc56e8aa116323ef438788fc8b0732ec2c14dc395be2bb47a28ae11852223e5e687f68ca35cccadb8365111e00b482381b90ca1367637d825b05f60c1c1808f672a1d352e3c1950904b61bea08ec817023a1e0c5c788090df6190c1838408823b205c6a880d723de1f1c3418ed70fb616fc2e4809702020ee41b280d1077e2b0c55c8abb151a2b1c9f187490239040604b88170fb616fc76b85c91aa204045618ab915762a345638d4b0e921c3c22d96f88203025c40b8d510fb617242df8ed707c65c1c080814723de1f143418d531b3a1bec12d809305f633fc1ce8fcb1b53370c59f8ade9b3b1d9c3c287871b3a2ba4b788ae49b3b159459f937b0c7e3f2a6a9cd8306561f0c42f88d1135634b411f8ebd0df50f8e56e8115154242645918acb16323ef4387832b2775) (ReplayFast.packedGroup 6 0x20443c18a7d0ada0e5c4ce89a1194e20bc2d8865508fe152c37d938105f61ee21cbc0e906fe008454487831dba204404b8a811a9e1f94b2a8a850e8e0cd465c8ed716ce1ec425d84412edd0e3e0108097039e195c4a18c25128a329c7e98e5908fe1f9476b82679f7a010465d402181d20dfc1be80cd012e1fc40f1826700420e3c5798bc5150100863f8837f06fa449430c861f15de29ec8778abd066a3a8c9e8869f0d4200841cb83d92c690e3e3f880e904ce0df40f1838f06fe03346d687e91a9e0ee465689ab135e21c46fe882f0b061a7c3bd86f5047e0f8c6c18d2c87c7170c3ed80e9257a0dfc1be80cd012e0f8c19a801b01e615f41cb85a50b4648f428b854f80da18321f1c33514761bd44f984932e0a0d9406880fb107e5a0a133c0e906fa1fc40f1838f0b86025c133438f81d20df43f881e3019a025c0ce838f07c62c2415c899717da3f9465643e3812e03a41be87f103c606741c7837f019a153c1f18d0b0d46007c19a87f11d46449481381ff0cde024424c86f30ece23f41dc8d3a8cdf07fc19a840f1e9a0edc1ed816e8a9f15f42a785d18d3e3a8a2a7c54f0fe2174465d8fe524d5174630c8d2f135226bc612882f1a9e160eb6d86568a9f2a042c18afe87c7025c074837d0fe2078c0ce838f07c650ac2bd809701d20df43f881e3033a0e3c75183e38d4228ec49a893d0e9236ca1c7c3350af23a8c9e886a1071e26a461287e907720e5c51d8d4f12790e5e8528e16871f15e4751833527a20fc435085790ff21fdc309876728ca0e5c07990a52aca56a20cec0e906fa1fc40f1837f019a025c6c1819d0bb615e41c783e3132e26844d185d117da20bc41a8a751572291450689cd151a073c8a283150cba3a7c3fb82ed0a9e239a1f1c0970fca51643a38ed70d3e1dec96783e28ba31fc46c1899713462fb441a8c6714f61fc46c190e2871f2c24b358ac114fe26741c784799bfa179a0cec0e906fe033404b819c866718648ab419d8fe2360c7f28cad135626a44d88c25106a5164b2a966d0ef6043c43140ff852a0e42074c097019a272c074819d0666174407f90d715d903fe4e58333019a067404b80e90ba20d0423c811f213e03fc9e586250c46187cb168a511432499455e866f08b626744cb83eb077e1f042b5892117da234c5a183930722163c0ba82f11fd511e64e580cd033a025c07483330ba211e430f8acb1862309446486ae88f3033407489cb012e0ccc23c85d08d5f025c06689cb01d2067419985d10c3e2a242598aca8ba32b8cb35899d124237f45788dcf0ba2427c2f34333833a03a44e580cd277e3f920cec0e9033a2b7c4e5819d15f606741998921133a499404b80cd13960674490899d0fd20ee419a86af06c1218676b877b261a1cf2357c921133a2fd44a18af31b22353c07a80eb15ee52d441f4333812e0334074819d15e60ccc19a93bf275e2d1422d80d1159e0d8484f83b91c3e3642199d157157906760ce909f012e03a44e5833315da045408080ff1b9e4efc48e8921160e23a44ce85df0fca134c3a394791f790cce04b80cd139603a40ce909f0666398c04b80e9033a427c35794591dae11fc8ab8860911f270c495486195862ae455d93e316d51abe04b80e90fd20ee406689cb033a427c199833506c2034407a80eb296a20fc35789ac907f3b5c3bd8fc925c23f1a357cdc1134a2472199c9e1144229645848b1115c60d5c2e891571b9e2b0448e8921277e2fb44748c3b133a2bf43fc85df0fca47a428089da833b025c07489cb019a4e240ce833315125bcc57643339b8e2f149358cb7124229e44d48dcf0aca1abc5bc419d962229fc1ab8f43195903a64e580cd012e43044ef805301d247ec0ce8b09162229fc57883f1021e0ccc9358cad0e9226ac586877b10c50cce5788a7f1622184c7f2934118e232344f791292cd5067686089df00a603a48c491fb0fc2272c066819d0c263f942ed934106662bec64490ef1a2e2af2199c6130c3e2a2465f89c6833b43044e580cd066620fc54481cf0cae25144a188711bfa3094b4084b30fd2034456583b9033920fe06690c113be014c0749189012e251c32b8cad135230943f483b91862073c53a8a81066a353c1b096db01e63eb44b7433395f6251c6c840e98fc2277c86089cb019a025c1a087cd066603a4157cb11144e2bea074cfe501d22c245788afd0ada0aba074cfe50b0a223c07488611b2103a67f2856d196e26a44d788eb105e177c2f086570caa13f40b980e88bcf29fc2598ac0866743044e580cd012e0ccc2f387670ef620fc3508c9b06420cd46c188552a521fda498cd4f15e521566c18b1115f62a248b68aca907f282c41f86a3147625f4010893d2b76260241fc579141620fa2f3c5791416179c1cb883f90aa50aa2f3c579003e1a847d386f5086e125cabe85e70c96326c19a943e8bcf023c12d4333812e282c4ef83332e4e0e5c66e96f6872f1a8c8188397011a4d22199c09713be4504abe84d30af2282c86089cb019a1d9c3c287870ef620fc205893101a249242f586010bce0ccc6d5483f93be45042698a0b066a20fcb4d4931972a2c444988afa907f15e42ed8335107e4f4475183f10d061a8451d94e10e9224f25cad44d135226c44b1883529822e545848a8121d62b0a6a4c7c50afe1604a158255204d345eabd8b750041)) (q (ReplayFast.packedGroup 6 0x11448d88db006a01943a881430e9221144208621149626044dd8935065a5a5249ac68512d62244475821d20aa2f9c476832f1036109421386e70dc6177c12785330ef120869bd95c7004255dc3e98987184a138c9c1804107ce0fb41f78821195e006400b801521be4c1c678816f00da0f6c7a54821804255dc27193830fa626145e8898711d630940208a570ada005c00c8015008a246c46d803500ca292c4dd8bc7109a32bc86f882107720f441e98c3f1082051c493c5e30a021f92410c0211a7255da271c3f10fe2103c4938987184a006400b80152c02249c6238019002e005465890df09c626145f687f90c261d9c49d862110424694afb937b13ae24d4bdf95e10f8a4f124e1cbd116922dc408787c1065e0cb467e85b69277249c4c28bed07e23bc44dd8927130a2fb400b8019002a01140328e8b0df5249e01087d32aed208601095770fa636bc30f937a89c700845ee957688f70dd41bb832f065a5d4a164cc290c523b1a010c01700320054022803f00425e444e391a526f6192c16485c326b613349c1840f08da11ec49a8579185e208427194249043006400b8015007e003c2ce92871d9a4a6a271c5791a26168c06893eb2bc2270a23dc019002e005416480212f2200fc02285c3138e46949ad9383099e152c69789af105e339a164d37b002e006400a8045007e0084bc889c7234a260c2b282c90b9e4a6c0ce93830082078c52b42c9802e006400a8045007e0084bc889c7234a11ec2678d670a9602cc76e8a5727063184697419d821e372485340218032005c00a819d124e4a6c01091ad127500860ce89272536171c00a801700324dec022802129b2359c4dd848905924e0c1f8824909c65b24987893712ba257c44588d1103a4a6449a90df165211cc41044e384921c242448019002e005448d88db006a1a0c3de87bf0d221a3434792250c42233446787571146256c44586cf0dd216dc938820b211e138a493c01700320054022802129b2359c4dd937b124e57640d7cb7d0f7a1052010c015002e00649bd81af2536249caec95fd1376043c16480451dae18849c180210e923ad486f492785924e0c0ce8ecd234a205c2df87e306fa437c491c32308a106be35582c9270606742e3937b1246205c8d28cb71dde005400b8019033a0b249c1803f2bb206bc8c190de92470674462c5c70fb511d618e97448593010452b819d26f615b476e85bf0b8e469494d81e38c2a394a0cec017003200544c18475127a116c250804500ca078c40b8811234a4e0c1648935016623e437d819d126e5af4b0a42c98ace37d469741e383c60b246a890de8593078c1648a570032005c00a8475127a260c22d88c513761a142b3832322dd23162b380170032005402280650df2354434190df0fba0c8c1c0885d253624748ad42c9802e006400a8983008a019402080b311f24e0c37d8ed70df224dcae38d510ece1f1419590df0fba0b241dd83810c264a6c61087fc83c7006400b801508ea24f44c180452bb2231449a8041016623e40f191ef126e437c7fc86832de9231600c8017002a11d449e95d90e1e260c22d84a10ace23148d283e30ece161c48e8bed175e34bc9c193b91c0a26ea462c017003200544c1856708ea24f4aec870f08b6161c491892716e623144f990df04320f3c95549f39246240448e8baf0032005c00a8475127a5764387898308b60334b8389bb25360924743906b0ece152c9c04475802e006400a89830942011401f8d67137602cc52b856713e6437cb7e95d908ea378c310868d1416289cb83929b16fa4dea513c68d2bb21c242508019002e005448d88db006a0f8c3b38e0312ae2fd4612803111da161c7ae87e5065a113441186449417006400b8015102e20448d293830c324f5a23ac017003200544c180451ace02cc52b89f321be00fcb7e8567089611d428885190b0e01c448e97a317da205c40891a51a5e4e0a4f9c017003200544c180451ace02cc52b856713760f3ca3186830d1a2e74310820b1bc638642258df293df0924191810f29d637b496e49c78b9233824e1d69321bd26b607b81d90279260600c8017002a46fa4bec56f0d2623b24b7c1e312d30df407443e39dce0f8c9c04947a55e1fd2498d32b1fb9239e02884d090c72af46968dfd1356319a42cd1c701223f7c0edc6770cfe062c0ed4855908246ac1f68323065a0ddc122937e907f0d0c2d146af89b61dac39042d3805a0644352851708720b4c039466f8af611ac2d3802d0da50d1652a804114d900266128bf50ace1fa43f28587059605f428388411052017c43388f512d21abc00480e3068a19bc5fe88ec801300240578fb68d5f2fd42b385870a0e23ac22d844d0eaa19bc07180af015a23b438d97748cdf2fd42c3850721722fc440d452b801202b4bba917b072f14ac270438f8b7e215a15cc0e906fe0df4066809700420e3c5848b1114fe0ae4b6c89971342184c4178c6d1b210e3e01080e906fe0df40668097071e184cb6c81e315120e5c89281cf021e3f942c1833510b23a8c9e8869f0d4225f4852955b00e250ba2c1cacb065621521f1c56100e20c7a1cbc02115f50e3e010838f15f6025c1c78397240e1e0c40887e50e8e1ecc1f18cb90d3e41d47338663037e4dea1f1c93115ed0e5e074837f14f50e3e01080e906fe0df41c78a890082) (ReplayFast.packedGroup 6 0x1d0a6e5c73f0e8a143c27b4dbf8a7a1d126d7c80710123bdc0df80149b5b145c2d24dab876a0ebc0db840e921b5da432a81510a4224326d1d0bb2001367697a8d2e9b0f2ab45788dd514fd354e203840500291296252858e9a970a1c3d086f49a2f18647154ce18c0602ca078c0f1011132fe1918e0696eb2fa45ba8088991b37c43f240138ace01742c3915d01ba03540094c89855a5912638c6992ade1d5c9058ba30e7a1cfc00a93c1246216045ba818f25f531b68b987e498c31a3c8264c498afa15ec04487c506d130be2498463098d308636786cd046a11cc0394bfd81f6181c2d14bf185be08e25f3c7c925251ebe34f850f261a1eba5e2c61915c52e5658c8b090c322bfa5becd3b15f52dce6d1805c96d70954104408b8b0215fc044c089011502365e88bed13ae3bfc2db408b811a022c00a4a3b964a2a1c5828ac915f218a42b68e7c8f5f1cac37941d583aa1d1c6db8b2483ab28ec3bd869f0f621ecc18787af0f5607523d7cacb1b060cac7ee90f111bd07563bd8a3b0f660c740398b2506360c3c3d881d516221a7c39e8535259a00540ad87d3130e264441a8b6b0f5e0ec41ed964e8f5f1a7c3bd873d0e7e0cf491887ae96d70f9c0dd81b10832107c1e781cf156e2a241bd80f51e9d2ca61958c151e0128ee0ea881892ef04548e847eb8ef61a7c3ac87b50f57142439e41d58ef62c940ea87ab0fd61d642ae87b48fd72c940ea89f30f561a7c52f82551c9a1faa430c15d0bed1fae3bd869f0f6a19c43348559002a1ebca7989768f5f1a7c43047ab8f5e1eac18d831d0ef61a7c3f5807314763de400a4a3b8ef61a7c37a831d0ef61a7c3f593c1160e01cc13e873d0a1613ac379809108fe2bec24c856d09a2172c8dd924a8fd701bc3f58a3b13e51fae1878acb0fd6295e11f89f2947709ec13a92c50f5b34f455b41d58ef62c9451d831b03aa00542ac8e4d0f6107563bd869f03aa1bd233ec7590aba1ec20eaca3b06360c7413d8275164a0c3c11f877b0fd62b2c3e98987184a295c3a387591ef61eb40ea8b41156d07560ea83db254657ec7bf867c94af30943bd869f0e7a1ec428492c52aa51fae7ee8c490fd528ee3bd8b250f661ee43a3855f0eae2c6456e870b1ce1262e4c58286944f1e1c513467b8cfa19ec2af85d6944f1e1400a493d95463fe449e885c94172ce4ae1884293e71a7c8c249c78d0e1a1454293c71505270e56284b3150526ee34f8fc6897f12fc870498386562af24c0c5bd2195259e4c28bed130e23ac7d2493d97da2d247d885ab205524ee2e5804f19c124de00e80fc926b08fc9cf491b8ace3b5246dc9d7179a30a2410c8e9132d1d561bd804f04665bac79488c119e60ce4232942a8dd31ef461288eb0fca1b9638d85de8c431f2423580fc8b5f00e401d92dc85ef1fd417b87f88a5f28e451e8a691ea62922271caf3223e2b0a212d3e91012151c405421788b629da032c56d1ca501165418b1f15ea2b9c0ce8b0a8033024c27b4017a04e110437c401580ca10949c1801700320054022821724f1109601095770fa626145f6801500ca005c00c82171376331c3b3934687f31d343f2434d9312161a161c0490aa5085e010957709c65764383800f27061f5c4c28b4917da26344ad824907e20ddc91287bf195a1b9c2d7937a807f092481c403598fe1dcc29786e8801f010452b80212aee138caec87070faa261c007856d26f5003e0109577285a006400b8015004255dc007893d0d0a23b462987f109c6576446d80351146256c01f9703109e1a1438382491c060cbc196920318d214c4212834d0ef100fe00c8017002a0084abb800f127a1a140208a5711da0c8c86f832118a6138caec8a63184a2fd4383891b11b600d4105820f007e260c4e28e12807f0174ade858708aa1ae418b87ec801f0084abb84e32bb21c1c00b8019002a1f3c4c38c252c02005c00c8015001e260c0208a57004255dc27195d90e0e1f3c4c38c250fd22fd402e817d0fca0b2c46d891b0ace396c283884912ce210443c884511d61aac01a838b249e109c10b89790ea9003e01f800f007e138c010801907f20ee416183cf0416437c9838e1285870f4c27195d904920084abb87d3131a228c38382c3131e20bc4ad8987184a006400b80151236236c01a826d04de0c4c2088417169a20543df91a51c061b9c3f2865d0a6242cc25395d087f3138caec80212aee0fde3838154807f006400a8017126e0084abb87d30082295c27195d91236236c01a937b130a2d241248fe307ee0fe41958bd1178e564450b400f807e003a0d2c985169209244c6895b0e0e1b943df837506e2069434786e922862f444518e75021e044467e881b22c244c201fc699008200643ab877d0e7a13dc28487b0801f138caec8249004255dc3e9898d12b6010438386210d1a1b9c41083b909c6008400c8017002a00fc00783cf21be4c1c70982352ab24ac494e836107124a1cbcb937a904300840aa957689c70084abb87d31c9e019400b8019002a011427194d9177a26ec01095770fa6264441a89851692138ca6c90df0466005c00c80151042246c01f88db00ca0a24143837b061e4a6c20f81c526f6043c4e1824f06ed138e01095770fa6261c61287e510420084abb87d309c64e0c0208a572b8a005400b80191a7a264441a8985169226344ad898704c6))) (q (q (ReplayFast.packedGroup 6 0x15e43c28a27061a03f437c8451204d03f6020823f01fa184c254837889732adc7de8b408953265c5f687f515124b5457d43798fca1fa4a9f8fbd1c52500a07ec25506f215e425485f9282603f21bcc16910b50c360b387db0fc21e8c186827f0de2133a186c0cf02ce1f6c3d18c2f0f4a289c8d68bf30df20c342bc87cb0952022407e84b926d50c3606781670fb601043d18c2f144e46b43b38bf30af2184c0df81b9061a53c4609430d9b061ff4a654167819e1f845f991ad0af20de418684e5002a113c37a86f3047e095413d84930112059c26485fb0c7e37b2264c089008222ac25a87b50e8e47849348f770992360c47c8d7b1a7e218c56548f99b0638b44ce48ab811215e496885a49097102c0e044e5892a1bec13f84978aae133a227c49700290c361bc80cf17e646b42bc80410126095cb7186f50f8e33dc2278faf063622ac20584e5061a12e44c5444f8af20e3cb8e85fb21f64ec21bcc379019e1f845f991ad0af20104217844f0f8e1a8467b8497081e13948a084770c024bbca6f44e58b4a034487d8d0929963fe44ce8997134622fc6fe8bed106a337c4a4946f1c661d24698449799ee1a8c3e3868300822fcc0b384a90c2606fc6788ff9299e5c2c6f78aca889f15e437a86f304aa09ec227809109321146a078936889f01042bc8015277a399c24b80891bd657c43a3928d1ff2169406894cb1a62265c55b8e7d127a2aa2217c38f2e3a17ec1f0d0fb2765033e21783811e7e02cc22880cf06f3024ca4040cf8166010447c8969019e184c6909008819f010447c80b3085e352400a925d12d23fe442594071b0611441f08b3d01122cbc3e3844f028e17e42f98bfb09ca1bec308823f031e2efc06789ab020a37f41bc444fa012360c2279517135225b47454b2f80821bcc953847f028e2cba6a4c041016623e44b4900910b6184c690d52919592efe8048ff91b0651bc7458cad0d0e5164b85899d06ae37f494c8e16965f40246c1844f2a2e24ac4d4922b12db319c5df485b9a9202442548cf71dd62cba228c0b3008223e43b38969201254a4663442f9e82010447c896d1ff210bc5768adf14f21144553442f885e2adc5518a731cfa5d1a217cd83085e2b2c544811510b62bea217cff9085e2b7c2288a78885f3fe46908a8514ee2a0453d8cb1127e1a1c3a4845b0aca10ba690c3cf01be34847558d31117e2bdc8ba8abc92db3d042c0804111f2328c4b649e78dea09ec3dc496da10251644ce899717da51bc343874912da279c8858aba93cf279c9308aa893cf2fb4490856510be58bc4f3861f2c4525b653c8a7514e629ec1928f308b0301044b644a98b02007404884a89e8325a40594cf78d421a8c0444b2b86fa2caa632c10f19ed149e4058c650a4e392e20380148cb7196c7258da69e6b0ed4b2182b09e5f0c1c12f4f2b86461afa6f8cdf1195d3c7665780df1be134a65448d29195d2d869308a7c8397072c5b0886e9e031e4c3ca80149ddb3bb45744eff8d3a4e8a77ac6191e6d3bb65428b0323aa2aca5d8ca73176229d2774c6170bbd313e26d8c4e9d3b122474e8d2a9dc32a543148aa09da70fa46ed4bc5978a2b82765caff0ace2b9275fca790ace29f2756c86f02513a4e57a8e9315ed3a963e087bd0ada2b4454a8a7d247e2c0274ccafb0ada2c1a741cabd0ada3a0a271caf309c615b457f4e919556159c5534e8d8122023c3cd4e8b9612319c5794e8993ae2aa2743c0cf01113a0e5518abd15862b145608abf157218549224e7f95522ab47f78dd714e539f68568aae9ceb0054325878b171d398e0df880892f725ec5764e3b95ea18a45804e37a2fa2bfa716cdfd1a5935ce55d8adf27ca35ca17dc30905f61eca70fca9d0e922a6210bc21714f138761bd959e9c2f2aa47f7861f00822ada4fcc0f513f1383e00f869d25c5381e95c85de9c0b11a40394df7837e192a19cc33706720222077c0ef011137d668697a28c8712d482f46418c82190a064c69720821f741c19085019251a424b940e8a8f151c3254df386fe4d92321c643002931f663e9643040a0cf619e80889bdf0404aa48969156e28b41dd91ad0f322c426f6c59f125217d2647c543037a00525bec01f0d46409a516c5bf17690f361e6842094072b2c34c8757271e1b3a310cb190c420d045018579145a1d5c15686990d9a373493e8a4e8c430d0458c8699235a2a245be910719320cf4044846b0c421b342df8afb0ebe2c4450d860309ea474a5bec699145a089c6474a038d32441c64c9041067a11ac0444993825204ac05580e68ccf486c37c9027281e199a261c77f0f02005225fcaab156e2aa4314926a88a7207c2298842850b0cd41da41398efa130c20587570f021cb43bd879d0f421df43bf8015036e3dec3958b7d050a2c7c58c874719120ed41308321066a0cf447d8ab701120f3c4c98aa1027212f43ed4139850e2adc1c384bf168204e456e8a0313390a1658f8b190d0a1d1c2058c89076a098419a87dd11f62adc592828524322a82261c7670e8e0f9cabf44bd87020a1c02984bd09862d1a6edc32b23823f8a6ecd1cf135137568ca87f696fb06c40df87670e8e00b49f69047077237545be47fd933a265c6fe8bed0ffa2e226eac3db0815246e191891a96fb0f9c7f290cf0fde2df458c8ab7163e26743428323238937363e2873f0a82) (ReplayFast.packedGroup 6 0x29d41248d4b128a26746a496709a97248445086c71fee16247d180dd1089265656180b3157e2aec55c845b0ace2b1468c85870e9224745638bd11972184cb45472f8702430405946df8f7e1b7c1ba46758abe3bca299c675159514ae29982ed1099002e2c282b90166002c55f41978b0a159c2c489cd148a0ae40058ab922ba5a2c2b3892b194e309447589451e321fa43f285e10cae0b2c05681972725002e329856709422b044e68a4505722b14005891d17ea24844748943133a3c642ef86550fd21f94280852105961cba005c5671582161c250852b0016265c4d088e9105e177c32a8989084e14840bec4611eaa1542005cac30ace2b042c3844b00ba12844e68a45141a1fa43f282cb02fa1d1c283805f0d9a23d434e869b08c2427c054800b2ce2445c305452b8ace2b042c3805d0b0a12844e68a451fee115448b8d4f1eba47a44208879120e01fc4758943135259c44ca9205230e2b2a03fc5670bc2177c295815100fe138248bcabb0ace26744cb89a11242329c474882f00ba161c225845b08ba2ae46a485e10bbe02b40ba8d4b15825d9c32a81510a42245a6a5d0231d022af26a4cff11582172455e8edd0c522b2a698c0dd1a4d34860688e8699ef1f4c4c38c252b7e31e2676cf5d07f221044ed92550fed31de55f86132b6531d6ae1977116ad304e312819b0cad302631281c680132fd4004805c91371904405463d957a3b7490685bf0b9a2ae455d8a750c7a565c0668a8d035e2b1231ecaa31ff218f2128c89b04a1114e85486bd0d76084c2294bbf8ebe308207fc32b1046207c42893b701fd2e462e085a3218a03b25c0c0f30f952d463428e9c967b355c2c4460b804e182a0e5c0dd03952cbe3f897a0862f009c18b460f8c3e183a50dcecd1435225e00f889692e7007c77f46af8d1a1aba1a3c04112e5021e3c6808685ff0bfc1a34b2b82ca304a47dc33711f51e8e2bc87a294cb0cdc59549bb8ef626ea2bfc57f167915f672f833c82df1e346ef40f38af605ba044c0f30111057e0af808882b30564044416582ca0222076c0ed011103ae075808882d705ac04440c181820222063c0c70111030e061808882df15f404440bf817e0222054c0a90111007600e816e8233007408c401b803605ba517c7571b99280e07b860708e216a2455c62b2f35188619e8c9883131884455417f831205fc644498b81a201724b6ce350231252607b85c7027924f6a5385b51a56043c53b4937958229fc6eb8af091f708b410447959026202c40487950c8123e663a8aba918f28bc7d6808882c3058404448b79e5203bc1b048ab94062ada42dc565187516762ce97b526810cf619d833c906f1194ba647fd931a26140d2895b16922f44999930f02261ef43df91e71d363dcc42847a78c5247244eb47a58d1a25e467647a381ee180c2d1476d916e4bc2378d27b2531194634289d7242a26ac196832f1bfa37e41bb96a918d10d4e8ff83528c1717842ef8175084e2d42064c7db2f1e1a5c84285c71982032481a86668ae3171c3ef450f879e0c8c71e434b98ee0d2a272ccb1079e3e22264c1bf172112e62bc93410b3e168c9d9846d0c15113e07c9208885f010456e8b23163e1a3405995a500a612e458c8701085e0f3457d844f106e3272217c04115ba2c7c05995a5085e2a2225cc0410166569454484b9163d113e05995a500a601045448add163e113c25cd6fd085d113e0208b1115ba02ccad28a89163e059c217caa1050306bc57d41678dae0104b7480b3089e171c2e196ef24c61c041408a8902ce010459185db068a1b5cb7493cf085e02ca0b3c6d70166010422785c32dde5ba493187010502171c54489f50bb60d1424496ed09720f3c4ce8167117e37f465383ef231e5992227c0410dae098cb7485db0fc20e041be96ed089e0d145918a351f7a12e4544876d0ed6268c0e78323079e20d44ac8f9d0842086c228c3ef24dd113e36b96ed0ed25b6c1f892732c1e237a217cd4f021e2c8c3b5876d13ea1b5c4ce8dfd194e5604463926310be2dc41ba91910ae22e021d6c3ad16150f3606785bf102e1f8c067838106fa10ba1d6d0a316210a2e05b80cf0ed20a2c58585bf071e205c06887e306fa5a4c80c428b816e1da457a80b70ed20104b7480cf0c3e1d24144c289156256947668a8285130f3c1d64281808202dc931861f2dd24f3c3b48773091229944f6828120320fc419197832e924ca2140c769019e569407ececd150902de4b480cf235a03f42e180530b7e01041458b7d05121f641408287061e02dc5448ab7162212e41e781cf079902de029828706362df418e82b1268201042bc84510e8e02dc7a8844f0f8e36ac26491412b32184ca6744c98d4217c4880976f0953289c37d40b7a68215e405b445180a60a1c18e93410af2114405bc073016e1bd481386f9144e10fc88040b799ee4ba405b445180a60a1c18e9341063611446a5850f266e43ec98d44519ea2010422787c70d4236ac32884510ece1bec9bb87b088a33754a208eb51545113e37a90270f4e119c7674281850223ec11d80712e890a2e07e80cf235a08fc2df804105160c3455b428b808249ec19192dd244a3022144c28b05122df418e823a86f30fc455b430d94e62aa47668aac82cf2adc58883cf0f3103f60b380fd0f0e1e1422740fd82ce1d9c0678bf3235a)) (q (ReplayFast.packedGroup 6 0x20543a387b30f620c3c2ac8fdd1b5e37ba03ec07d05db57143e9407d97b60fc46ea8c4100fa01d403b8e3c80fb0fc43e9807d132220d40a1407d9baa20c46668843110a0fc43fb87d3130a26445a488351c6601f417a82ed06ee107c0e8810f1bed38ce1f88c411baa38f478b8df690631f4c4c28bed10623ef46d1ccb71bed20c6be2838b0fa6263c417898517a2261c4758c251baa010465d87e92c520b2c1e98df70c2a15b44e986570bc220c46d14def958e1d245614dd58ea21d3458a4d4d8a8614f42f84b958fa62fbc945499b8ada35342d841319a8204c23cdc7b31f2e1e6a43acb130e922c6a38dc71b1f7a2e546fb471b90220f14192838b1bee010465d87e9132e23a44ce87470ada185442f85df0d064f3c38d878319ae1ecc11f830f10ea266a5cac6531c66455a3efcedd053518f61c189ca8c172c543a6874f14ba279451283232d2634f406f90671b8e17347168df71cbe15946578c81133a37f4653908310be432434a815683df1f3408f8a5d13ca28940f7860b24ba0e044e78e2d218220446f680b31f7a32ec31e8d2e8c17387c8338b130fbe09241bf860b1b9a21f49028fbc90fb0fc4378460ba0ce07bc30583810d024fd476e8fbc8c17182c83381ef16262c5486080b31d9625e43ef8bf32601182e833860b1352419c0f78b13162a430405987df24ba273c4088fbd172a3cda305c95711922c4c9e7838106fe1a04ad78dcd0ece5ba4bbe929883df2c4c9e78b150e9a1d3c52e8a250b9a171c2e78e2d1bee37b40598ddf1cbe15942448cbb1baa37bc652892b125e02bc5fa88eb12b6373c2ef860b0e2e07bc37547dfa0ce43040598ecb16264f3c70f824910fa3ef440887df0b9a173c8058df71bbe1a0474e487da7be2c4c70f824920ce43046f693cf14ba27945128b1507e23bc486789ab13520f4c6fe8df90c8a21f46fb4e8b808202cc4b793bf019e3a0e14d800a9cbf187c80580411f792f961968be49c83289c3da4e2d9c5a2c2271ece35162a1d4cbd74e358e9e1d24bd64e338c3e4f2c716c7491619220e31988829bef2bdc3a48af29bdf36a48b7888108b6222c6ea4ded95d21d245724ddf95b21d2456a4dd5a0165a326e6d793155d371e5428749150135ee320880c85f74e7c17d92909ad30c743dd4d578ec631ca282c6550cae14146b44d4b8a2e11da63fcc7f0ee64a0a613c7cf184e3dd26a4c323080534ce3b98be299d318bc1fa87f8974f11fc80a4a0d84160d2a299c53f1bed002e0058533174e025c5518edd141a2b2c53a8eef1e562a325d3c00b174e0ae45514ba7941a29d456185330a1e3bbc54645338a66173c5d34533801614cc55d8ab9174e17345608abd27c633a45618697019220447138cb7159533a62998abb08b6373c490899d19d12e9e53a8a0d8a662aec00582b92e7914ce5d38a75141a2a8c5168ac1039e5e1c4d0882f0cae2af430f86150a6533a650694c8998703441a58c77841633a25d3d1ad151a283455185c71e563b745654a0d8572002a4f7c64d0111218e2e3915e8e5f07dc11b464787721072084c10901aa01862c58061024d065e5b687bf1c05002e0cb872f01662afc55d89cd148a28346a4800b023e48145658cad0c7b00244d4400b8e5e02cc55f8abb032e35242b38a750c7a2b04699800b154518f665181978e5e2aec0598abf0ace18f4562819715463fe4a63970b10c60d2a0cbc197159620446608646832f27bc560872f157602cc55f86191a5e065c4d549efa4ee191e53a8ab90e5e2aec0298ac501662afc2b3863d157a510424481af0b6e2a3449589332dfa22f443b88d11546191c76f80df082646ca431c68d04163244563472f8e5e2a34562886310224d6c76e8c771572171c55e8aa313de29d2431c72f151a2e9c5518c77102e2b046c18acb158a0924ad2886298ef2b143978a8d17a62af455c95a5035e29d25d3cac50e5e2a341248d830de11cbe55e872f06fa2a8c1c08ac514ea248c5658a2d00824d6c5608abf122e2ae2397cac513be2ae43ee8abd1022205c5658d8315823b346558a750ada1cbc55f4917839e265242bc69b011118f65d3885700822afc48b88112b2e4d6c31e8e82974f2e9c53a8857151a245c5628abd26b606bc55c4ba790ae31dc5608ac3151a2e9c6a54c77951a215c48b8ac3102231dc2e38cc31a97143c5514c7790ae010455f891726b62ae45628a75039e2af44cac6151c8240ea42bcabd1596245c4ca8ac10b7e205c42b925d0fc629d41be89231545215e4ca8ac1102e245c2df8ac515962a34124885718ee1f8c6c189ab230637f4551837f1a59215e5628ac3122e16fc55e8acb0d0a2ae4244930f12ba222c40e8abf0af2215cb8e85fb29b931de4ca8ac1102e245c55e8acb1b0632b44eb8c76932b2b0c56589171aae2a346a58ac504921c0c55e8acb0c3e27345228dfd1bf2091c4ca93530226044467e8c689aaf2af48d68ecd14e9352e5658dc71579301e30f89ab229a3c5c4264995958a09245658d832e1e32b20cbc921032d245e56280b3157e26545658ac31576159c34289cd148a283448b87e51eba47a43a8884510861b1c4d59187195a331c3178c06932b272c4ca8d4b1582204c9064d4b932a02cc55f8abb15862b146ab837d1a962a326abc0b3157e245ca654d4b95861c0c32985670d0a27345228a0d06fe) (ReplayFast.packedGroup 6 0x1a143f881010656149c418975680971fc408088c911fe24ac4ab893d0c2632e430e804b096629da025d163127a1a1424487010b6e3ae4b558bcf034e21442a9883d09120cac3d28d65009519ae00587f10202010456b8ae708b60cac8b7866b279e24ac418ccb90c2624f2335c66b15cd149e49584c500161fc42df81012d59131615d8813080a101c3208b8700290aee29382ba84b3199c3ca8093011e0964a7284c5086e41023cad0370ccd1d2e5688aa5159a332453b461d95b239bc54245918f86475c468847f1e75114e22d8749275e25447d942bb801616443ca85c90b9a16fc020845305762c6c5818ad915d22a146648ab32b2e06bc54e42bb80160aec19584530b7e17342c8800b0fe204041df89c307d2232461288d511da18743f642bb8b2216fc2e485cd10260aea38dca7d01be2b8215dc68d0dae1fc408080410e361d2c42e88810f86247445d886d1116234446c893d004a184c406878b0f1200540ca82bb14e239bc54742bba2c6002c6a897551da60fa42598665049e09345398a3914fa2ec4088959520ee2f1c15d909c8e970cac005471b80161fc4080868d2d4516463ca87f10b7e04042e6881300822bbc56f8a7b15ee114c57a868d0a4e002c6648aa91aa25a8c54945279026542444d445390260f362c8889a87870f0c00585cd14f616fc56f804115de33240668aa88787204c29393850c810bb61dc8daa85331e24141ce4b1015099e1e78687039e1d2c5a0899d133e268c4a788bf2352259441a86bb231e084c7ce92f1084222cc45a82eb114e206c229842707860a620f7c8170b7e1f8a0f4cad5151e3914552407d80fa0676833860b033a371c0f783cd1bbe07a46e6850f1a06387a0f4c07d20ce06746e383cd213e377a0cec07d20ce06746f681e9102e38b41e68ddf26b63b3c7de41e980fa419c1e68ddf26b63ef408f860b0e8e099c6fb8ecd1c5906760f48fbd00fa419c6fb8283102e0672141cdf703d23ef403e90670c16047c1e68ddf0e8e099c0cec19d1c59099e2af85c90f761f8c141885883d301f483388110c1616140598cbb0ace0f346ef920d1bee38b41338e5280fb0f3438d860b279e33346ea807d1f7a010465d82ed1ad2387c95a82a7130e263461288eb1146256cae08eff106237b42b387e91862396c69388ed0596210402f887912d623d49278427062e11840f491430e92480c2968778906320c403e8fbd0c1635a4153898517a226344ad88a3130e309495a8e1f05da010465d87cd0e364f3c6ea8155195e51641dc8dcd066a37dc5e385b51c7a480c1058e128b6b15b4315810d0b6920c61768eff0c164f3c38d8d69256a0a9c4c6895b2b82261c03e8fbd008232ec6668dc7001220c46f64eff9baa01d403b80791c7920c63058d69054e261c61296b501f201f47de88311c5a20541e68ddf0abe182c6b482a7131a256c4518987184a4ad470f871b279e1d1c0aa945907720cd41b2820b1c0609243b3826d061e1eda6b4c07d1f7a010465d8d691c5a182c9e78ccd1baa1f4c0cc8df69ad30f346ef807d1f7a010465d860b279e1d1c2af88151de635a43d886410f1221d400a8ded0ace34f46e68df70fa6349c803898701a20c8461287e928b20ee420383af1f3e0d92227c37b089d3bae1e98154879b0f34250860b02ce419c098871b279e37dc76fc7cf091226344c2895b17a25a647364eb98dce0bd43714a6787ea5eea1e6c4a10c16059c83381310e364f3c6668df70f9e15b44c3898d130a32ec612890112b62fb402096212b8232747de96e91a663c5c3a98f5d18e9059e6fb84a10e36182c9e7848914ce32ec0208fbd07e23ae44d58df9261e387c1e68e2d1d9a059c6e3953703dd3ae60208fbd0c1602cc2bc8cb70ff238b4309971d0bf65a92533c71b0912182c9e7856d14ce38b440b8eb91c3e4c3c0d789571b8e23b419197071b993ae65338e2d0ada1c6c244860b279e49746e38d651256329c4d58def1f7a565c8068dcc9bdf0fc44eb4a678e36122430593cf04ce40544cd892f194e37344ad89ab261e32b470f95971f79099e30f861504cd066630a8987130a263c6128bd1105e1fa416588eb0ada16d475c86572c5223b42f08199016a21041c69390924b1d3c79b8ef1232e299a43ad31f25511c6e43a860b8c161e0c7de876707e21fdc4d48c252d6a37bc15c90668c1737bc833860b102e38b44928fbd0e36371c767cecd1bed368e0b58e868e3737bc833871b0c16205c71689251f7a46b48608e1f06fe37348c18da29d9705ac5fd471b9bde419c30588171c5a24947de896f1d165b2c65d86ed8dda265a305c9250e8e1ec42a5871b1d9637bc83388c51bda33046e687db2f1e387c287860a9d973ef46f790671d96371c7168def20ce0d047678cbb016e5f22767cce7128a329c72c8df68e3737bc833871b001628b40668ded277e373465d8ecf1e3a371a767cdef24ee419a38dcdef20ce24947de83fb0e3638b476792771b8d3b3e6f79067019a37341e28a2d1bda2da46fb471b9bde419c38d8ecb85723732492cdef20ce1d1c40887b1124a38b474d800b0e36373466092f31b8d3a6e40885270a7236ba492cdef20ce28b40668e5f1bda37347fc8df700160f1493b89251b8d37be4188e2d00fa3ef43c18e5f1bde545c46f4def9bde38b272fc8151dee38ce32088069bdf)))) (q (q (q (ReplayFast.packedGroup 6 0x37ac6b38f75032a2d041898c6e89632c8c0248afb0e12122470d84b1095e1d9c2a5844b0f6a1b54187853a913b21dc5508add03122a240248a1f16220cfc57d45b18b621a64550818915120d0456e8757192226d439f877b050116c6550818915122b740248a6d13ea28d458c8cf9043216c44a988a5118634d41378f1f047e227470889f3163d22763a88753108a0f3c8c782e9104516c64458add15f6287c1e5889d1fca3a642d8489d95ba2a8467c818915122c642bc889d137b26f458f489d954208640c48a8915ba012434f87cb13e60c8411f826f113a2d244e343cb88fe122476b8b1e867f043c6a2418995420cfcad28ab70a1e287c19f95a5156e2a8419185c715ba2c641e7818916460f2c5068add0d061a5c58f870904923664724895687970c8c5888afb14da27d451a874718f62d040b887a3133a26847f28e99117e37f4653945d105e44d41e590c90d2a410c0ab4a0d941a1b3a115c22b00e5062619f95a5031133362358620867f047c56e8a1f16221a3c4b78ab7079e0cfc56e8921192e474434b844b207e199a347caed15f629b44fa8a35163e02cc583903b001224aa2c8c0f90b210856b498caf079e0c8c1a580e1133a083410a8921117e217c8ae868f2f0119b655b820b079e19b25d6c99d0fd20ee45d64cc380fa35da50fca2d176a328c56e8aa10b9a2a2450f828185022c7a50fcaa119462b742e68a890092040457d8aed12de2adc50f80df0d2e199c81f844b021e01820c4cab703122c6264dc0ed0b4526f657d89bd15f6043c24482491aca477449987bf11a2271a638c335118e0ab45ad8c88986b1cfc3a1854109ed2ec61d788fd1b560c1c37a4b8780e2146cbd14b778b9e3b745bb909f156d2dde76e83cf16d21fa41a5899d0416248442f86830da22dc622591d096d30f3c661969294c323c42304a0b94164e7a515c093011e192c85b488f911e4462505c5c3273211c407981f719e5229e5788afd155a229c53f49e381120d824e3cd5d15f503963e386a30d42022407240658c2a01924bec1471d0d254678b8bcd1d4d23d60909272916b1a84351808891670fd40e29272914f15b419192da90b3043c46d485792d2045a419c77b0e7d20c60778e869027204cb2185f30bee14fc00a481382d22dda3a5c3d5228e469a392cce9109a49548bf459186ce08d461a85a506c211ac19c436786c616441b346918c4e18ac428466f99364efa335c20b109d19962bc95e11d8213b43ac86010bee26dc0b5461da0821b4436681f70f3a1bd22c8c7c70cde0ce2293c69d10ad11ee3b38934889b0cf43e543c397b634ba177ca8b03c62ad41778ab10e0e09245398a41139228243ea8987131a26144c8895b17da2d2441a94cd154611345558041156e0de41e180351d2a4064ae2831506ee1d9c656810b0c26282c6388aae889b26145e88b49156a092452089c91552043c2b6924b0b6a11ea177c1e3156a29cc545844d0a4e1f4c554898517a2043c2b6924b1cae39642da8bab185211fc3098aad156e0bbc1f389e285df12cc0878991106a261c4b18a41139228245b883772b8a0c543df823f048a292c0408b39156622bc4218c4f05de1d3439242838c820a0a293c1e3182a2ad2226c1e3156a2aac5548c1514e6043c55a8041156e0f0c3b38379192a0ddc3e0823f0fa626145e88fa083c70e0c0f1844d1551131614d93bf00151136539844d154e272c5398ab71d9a28b4556444d821e16142b289cb156e0de446d8aab277e002c3329743119e37f4341888b135616dc7a487f683c70e0c53984c501662aac748844d154a2aa488981e3155911365588a73089a2a2a262c38313be2a2c5588a73154a11360d78aa887871fc41bc8bdc858306341d942bb8f1619020d3c30b289d03fe2b692da80272ed400980cd034e13147fc82bb07ce1fc42df810105821a0c1e18ff900164b6c07f8ade87871fc42df81010b92173453c8a81042e45ba160c1a70026131400582bb07ce1fc42df81010b9a1e0c37a823f05822a044e38dda85830aec00987830de611fc0d384c51ff24f1c00583e70fe216fc08085cd00660b041dd8b6907850b065548e7d021e16420d3c013098a0aec2e485cd10261f749f4838300971a5c3c18cd7204a09dca078cf28027131400585bf0b9a01040258aef15be29ec0098cc91551004e02584c50b9a29ec2df8adf00822bbc2e48acf05760f9c3f881011026002c57a8a1913b229446a88a9300921c24124902f1bb62324466869117ea228c009826f058209c207fcaa92c62466a025c4c500160aec1f387f10b7e04042e485cd10260104025886f119224ac49e832b01fe35444e19755096600943a58a3914fa189c994868f089a45ba07fc7f1020203fc5478a711cde2a6a07fca2b0015012e46a84c500160aec1f387f10b7e04042e485cd10260cac2938ad715ce2a0c476804b163625f434a80ff1536354455883bb16d103fe0878041160229844f48a29065601245b888cf18a2222c0938fd1175603541df80fe809716fc262800b06561fc408088ed0d06012c15d8757034d149e02584c500160aec3f885bf020217242e68527065623b4346861d10662a12293c7570d32069e9f786411971012e262800b0fe216fc08085c90b9a012c56a8b13150212244198d648097194c2df85cd0b921314005866b0096) (ReplayFast.packedGroup 6 0x13d445e844d11be040c75441f59622043419485c70b862bec5448add0692108455b81f51866286c56580470af202dca788b7513e60f2c309823f1ec91086086896906930ca42e3842106922ada210c10d0652170c2e3805306fa47ec5888afb15ba2a240e78b1f132a2c1c2bc8047085e30cc56593610cca3ebc621432995da10842e781011a522adc4b78328884310846588add0cbe325a210cab715ba2c44210811f12de1a3a210cab715ba04340298857021a2adc1be8aed160e25ec4b78b1f11822c645b787010d0a24845d64349963e2a2458889f514da170c57d8add0f22250446e88bb10da02945448b11068204341318a3514da073cb408d5f24ce0d243cc842107da11423c8c489021e2d245e892dd1aca4644b0f8d712d6507d632f85c715f61e4456e8b1106820f3c3cc83ef1512286c2bc81f518662b2c1e78323068227d453687e3163e204c66f8e1901a2082c2d38c9108d64ecc0b1816b0d3a2e7a409c4891176230c5a48bd118a2599406996808fc71a5cbdb90210da21d1c10589588cbf1e4456e8b1115da0c8c57d85d3023e0f3c657868f133a0d2c34b89210416197a3c8c5c30b9e2532336c3cf16c9184663d8763296517ae3428af28b3b28c44f88b3a8b031a645ac44c988e231242d3446592aa1f8a208ce6709910f261058c90851b1a7c4194221984a585a101c0411439031e23286cc808f010408681f5008e02cc4b793bf068e16042e7897712425c22023c041021a07d42bc93410c0617ec02380b70ef646b43ad907f0d3e26fcb698a0f2c1207843c887cb174617ac01080c71095011e0208afb0af2180c11085c3008204349a085fb13be0e041be828d156e0f3c5888a89039e0c740fa8b19021e30cc3cc8acb07ce0cf43e591b102d61a9c0fe820316460a1c96b80471d590a36231915f0b49088602081f516322c7c56e87010441099ead2805323f5088602085fb021a07d457d8b11268215e413185db068a0a341c0837d15122adc619810f039e439456583e704ce1d6c88382a516aa0cf41104267963227d451a8b231f7a099a146c041021a0c74860805323f619b4146426d82d60ed2110c16b236107d644e804104da1a740fa810d19c202cc63d93410c0217ec8d68231063a1b542388053050e098404983090ac2079a0fac041164a1f4c4c28b49131a256c4c38c250082227458f826d0d322c8c59287c70d061aac4fa8a350bb60d143f287e90e9e1d341dc8411288e4d045888aed10c2204c565832b079223b43228841108615a444893ab052e09340fa837104424edc383876b1c051046612804104da1fa41dc8edb0f8e01c403684110c22554c11a859d0da910466128bf5008217ec5768411046a1b541b28639889636e2208c0412aa509b6020889d163e18e459288a5156e54049a08aed0fa6261c4c68bf5184a228c76d8c9f0d9e1b34550820b08961c1c124826d02aa161c3e08411169918e6020810d0c7202ca452c041068222741e788a501661eb459249058e0e2a82452c041113a2c7c9a086031aae18e45cf8add021a2a841058b250e122ee244ec041113a2c9445287ac913b01040868697012e2adc1e78323120a18e4576834726ce0d2c2e7889d04162e743ce8cf3086e3e9a482c041012e043434b87db2f1e4d9c57695a7268122960208b250d2e54049a087d3130e2fd46128edb16e21b3231cd3410c0618e2430c04110c1227602086cd0896554c4ce892123a1204e0208653113a2adc61287e50e8e3ef4409869d0b59204e9df80411032022c452869b02d6204c73b9558914b327ca8097a31a1a4aea44ec041277e218669e8b248b63440432585f08b0720a4422887f1046109c927453b811606440c6886109ea3a1a267c5fb02d218fc68944b981da1692258c01f0d4e30d2256c74d12490b7616e818d00e50d4e71b8a811ba62bca19fc2470eea0fcc6b642eb9f0e2b7a140ca3f012649f209acdcf0896195409a9118828b361c571410d821a0a041758ab7067e170c23889df028a4af463d84d10daa156c60b433f85d62adc086909f143e0a041758ab7012e0ca605982ae85d70a0408683cf05d632bc4ce8c0b15120c8c0808b7685d70c8c5b442b784320f3c6578e45069626743a98329064e22fc1a992ac85030a0455b8b190a1e2a82140c2b905010a7696083388503043450f8281066a427c2c14281821a427c57d8aa1163e09240868a1f1622014454481cf021e0abc05985c30b060a042a5855b0aae4b0c14e83e706ee2d4c467429dabaa0ebc1d884b9053a05a400a4281816615e42e184d1238e133c236809327b635342a292c3120636ac76293408313250c704410d821a2adc0c48a8915ba2a8415b809705010ade0868ab705722a8467c8189151226f456e410d95422b740c48a890092287c588810d15da040406f81cf167904360c48a8915ba287c57d85b1021a01f4175410d83122a2456e8a1f15f6043415b874705d72a840248b1116822674438833e821b16c45918aa103122a2456e8049143e2c4457d8a6d13ea28d444f88a511463094628882f11c6073c1e78b411a8a3dd4933927313721d343a7810d05d62d5a15bc5b116462a840c48a8906822b740248a1f16222bec53689f5146a22744d1895f120a12c458f86972042199c834844b08d608fc0fb820b095a08dc13582b705ae)) (q (ReplayFast.packedGroup 6 0x2424230874909c10bf667f82fd185508f602b8bd120fa04445f6885b0ff20bdc1b5916a8257385c55640e9855a0a940b2815b09d601ca04fc08f1b55027648784e080f35c8403c409b8da210dc5ce40798136004c3c6869f0de611fc37a823f008201e457e8aef144602744b48aaa813b073c7b290e50c260f9c9d4407980260274578856d0f1a1a7c37a825500262bc404d810f0de611fc11f85b7125624cc46885e706ea4b7403c87bf155a2e041be8b7915c5027604d801300ca027461c8d90813b01944a18c25195e25a4554409b80261e3434f86f308fe010453d8a7f14fa18544b48099933629ca03cc69f09820cd419e8aad00f2011c020878d212e2bf4379801508fe10fc578840702de15b49d487470c263c2a03ccaf10d3e01e404c8afd07e232b44d58dfd194e236c5c587f1235a3db423f86f9047e25bc9914099a77e19bc8d6833514fe319455640798d3e1fc47f293bf0cde46b419a8a7f12462ab203bc80b100e101c3c48e7480eb043c1ba83770f8206a46d34057813a29a4074807514aa02cc03b8075068a015c5288ecd14b101d602b8a510136027c2b6807514b208f432d4077813a29a40098a6d013228f40f7837d025501d602b8a51013a29a40098a6d00b7043c02cc3f111b5015e04e8a69013228f451c805724ba296202bca51013a29a40748a39079602cc52a842114da18a4526807500ee016403c805700b6317c04c8a3d0136027c7c98995128a29244908ca70b9e013c6e78bcb2231108651c83cb013a29a407480b314aa026403a807700b201e402b805b18be294404d801314b22654408852e879702745348099235a28f2095c12b148103a604c8a3d013a29a40748969148104ae04d83f1079e226200bc7c5002d02763e9809d0256296204ed1fd01390a0e40a8e5f1dee1e24141409d813a026c20f8fdd07ce0fc45228a6d102a3bdc44d436f9892432a1a4c5270b4d0a86119835f0f8e338c19c426b82be01ca11ec6150c3e0d12050c0a102532eec11280f2814303e45dd822f26e9026603a807700b201e402b805b0142317c0948a690e0e2f0403a807700b201e402b805b0142317c04e8099025229a438395ca8257263c4179628825303a452081292ed6576c1dc83bf07ce291419a83f114da004c408880b10123dfc2a3412980ea01dc02c807900ae016c0508c5f11c2239441781290e12292465195ce8253228403a807700b201e402b805b0142317c04e80992b9503a61e792812ed5028603c807700ea016c02b8059047a5ebc050832101d229041e784212ed60f2c470820b1f1103a609480e901420cd4522812b013a026c1f48c45083d04a615c8129147108de231859e825329a409587d1131e314404c809b02522942095c0a104c61c4414e8a488143028411b8a690256082c02c805b00ea01dc03c8057085e5eb211bc23d00b2016c03a807700f2015c05097af1c6a0ae42108a40814308dc534812b0416025c52080a10542025c34b8263013a0264135823f0ccd0a86724889e846f028452487110256082c1a440a18142098c09586970df21bcc3c3929081432944249812b0d2e098c1b78a691946025c52c8451149a028437a903f03ee1b2c32182a1046d02862b286970ece1e0c0508a6c88a32f4c505879d21410dbe1b790a118f61a5c2388a51092611fc095826308a229b41a28cd70ada07dc82080ef01e6169c0c2924b020a3a1a228c4510b7a296430f90f288a34e642bc80f314aa07dc9cf876717290dbe5268a510aca11fc34b812b0416027404c87d3131a26144518bed17a209ac2db823f273e335c3b38a6d06de1fda217c70d212a228c4c6918a825708f40958a4100b201e402d807700ae01d4bd783cb08430f3c22b976a879701e403b807500b6015c3a390691c6904ae09582b914d103a6534837f01d104ae02c805b00ea01dc03c8057085e5eb4210918b130e263c4c88bf518a220d40688099013604ac51c95db01f2293402e83ca885f1084068809901361a5c3e9898f18a22e7c09580f5147110863e98991106a477cbb543cb87e20d12094c10f025108f634f823d14d20f2c52e87571bc641a4225820b06921c445248c7314a231e4526434986921f421e5c09d047a29a404c870d231626344518a5704e108f615c823d079641bc52e43cb948227cc11f83cb079e228c471976a8797086404e809904d508f634f8263136a0f2c11e82df10650f863ab828c8797098c4da8de30d960a321a4cbdf21290be639f87b30d620be418f43478c6218b457743298d3217a2011c0230cad0abe15283b485474d042d841f58fd21f941e9875110910436039931f1895011e08681f5008e1724151410d808e205c3ee810d008e27dc54481f515f6043c5768add06fa2adc191866c8547011c086881708c907d65168046826b252c4cb86bd0fce082c1dc93d482073f9409a404783ea04340238aed068e25ec1518d2917e62ada023c10d03ea3bbc08681f517e607d408182af008e15e42cf83e10b45040e08182af054704340fa8eee820704340fa8b11008e15e42d180d102062b2ca6f84ed09ea0a8c54481cf18ae2adc07d807306fa277c13342a3ab4a1e8c07683df1ef601cc18e82a2820707d408681031dde2a22081c04703ea15e42d1810d03ea047c068804716222fcc8838ab721f62dd41e785f719be) (ReplayFast.packedGroup 6 0x15e423e846b067a1884a1b91b088fb05a423e91b10f8e49b223ec579037e0244936847d0d36094a50cc08b02d617da50acec125860a940b58284942300f442e4a0f8e9e1d343474a0d961e2be49e6861500822c1247dc01500ce0c0c47d4a0ba3d23d743474a09ad3216da502c05b1403286c57e49fd801224aa04ec05f013927de5808d2b15a1277e2f38af09387270c57a49db8cb62b3a219c4330bd7209443f44159ebe2b9a200c5eb15e90d1e12482631b520d1c20a89d915de2b3c5548a7b0c5e0c8c06f804924b616240838401123910563148ee115a2105453e4197975e2d240cb49c7996237f485f49bd90361a3a4dccf4511b526ce1f8810f1d56236c555499587e2275c00489a892f720a4347495d86fa07ba1b5c68504923a94244930f12ae2574629888b17c2359453e83f1067e194211ed69315510006000836a83eb000411e405780ae07d23c8c0570f21167602b859c92ef015c94f45838002015c2c146918002015c34844ad80ae12b24afc00100ae4872282c00100ae1412392c00100ae1c9215bc05700020ada10ac00100ae08524acc0570002313a295c057000214aa4aac0570002301a4a9c057000231d23fec00100ae1ff2004c00100ae0022328c0570ca12536000805719d920e602b80011071251e000805718090696000805703490c5e0008057062d24960008057128d2156000805710a923de000805723e10b0e00080570585055e000805702ad191602b864491e300046c948e58002015cbc048e38002406a470c00111ed1b1e00086c691bb00049d543fd80ae00041fe48c380ae00045a748c18002015c73946598002015c32c48b7800236ea31ac057000218d2454c00100ae276a452c057000257322a9c0570002154a450c0570002345244ec0011e0d226e000805724a9100600080570801052602b8001029121de02b92e490c3000402b909a90af000482a485180ae0004900484d80024a92014c00100ae00a2425c0570002412a424c00114b51b0e02b80010d85211e02b80012355211602b8cfc9087015c8cb484180024162413c001104d20960008824903f000440f429380ae000414948238002208a40dc001103520ce0008057167120ae000805710a120a602b80011099204e000805710551e8e0008057108d0206000805701011e6602b88288da3015c424405f80ae017a365c05710891afe02b88428d1f015c420466d80ae2dea332cecd14e5197e6fd95368cb73b3453b460b9bf2329cb0f9537150117a663d8c208b671c2464e45b1849235ba2d7caa91e562a4a297caaf26021afc54c44c19562143c54d44af929e213a22bd7b320a22a62210c60b1b6d0e3e527850d0961080e3db9387063d01860308b1c81df015c00084890ffa1f5203dc809076e06e42a3406195925a8c54f403d86562b2201dcb2515922c7458b8685202d00e63a2853f1b9500de3a384d30e81000e19c88b68003000c01d803906ee0fc451a8041143a000450c400391a2264401b40018ada0004001403780024362006c7471ae900060068a2100022f4401e8a18801b28b40008bd111522852000c86d001a284450c803b0072000451080371402427c504832306ea233c445803d807200f42dc89d30c3e018201bc03700723512000c001145201ec0668a0880f7265c657400d801a286401b8039007a28b4510807b146a01044088a1d118a15b422b8a010b6624cc43b8d4480f728640068a2d144200e401e861f1b9216e2006c037007a28540068a0100f6289422d80ef144222a44978901095e1c3c92e8a0481df285403d8a2508b628642b28039007a373c48e8bd10b66429c22b806080f701ec504800d140228640008a290192204440b8a351c7e2882030c2031469003650c8a15000228a40308a25001a159401b803901be049c4368bd122c5018650c8a150aca000451480370072116c03080df141203bc4b48a0481df285422d8a19006e00f43878d63095d01ee00080971451003604b8a088003000450c40058da21b543e3869d0d3631ec07783648003000451a800510220e3c50e856d007200f400284570b7624cc4688877000228d40098a21084200dc0068a050e1228449028d45140100366a885af141100161c78a1d0ada000e8b1888b131e4362000c03d00760e3c50e856d007218a42dd892f12b6313449588eb184a01ec0028003000226cc2ef85e109821f943f487530ea205dc00644c1871e28742b68039007a18a42dd892f12b600ec626892b11d630944d984648973205c34c87571bc61ec42ac927d0e7910861c78a1d0ada00ec01c89b3007a108451884570b7624ac4978c2511d6256c63486e70d1a119602b87e50fd2177c2f082cb0a0205dc94f44578c5218540238013144110861c78a1d0ada10821c7c38f1462115c5108041146a00f401c861f17b216e222bc38f146200e401e84651422115c50a85652495119601d8039007a1c143e7898d130a256c5e886e70f7a39b222bc38f146200ec01e91591e1a28921c7c6d708ae02cc1c780d10bf615e423294bd141216bc60f91b488cb02cc1c780d1007600dc01c803d1402496c09387c11db221b222bc041146a28846e48041146a288430f8039007a16e2217c0f919f60284027837b03ae0ce44fe814088432cb48b143cb8d3a1a6c25c436b865a3c521a2c42711e2))) (q (q (ReplayFast.packedGroup 6 0x5c1a0c0c33506c20d7c8e58285013e5ccc0c0801b003a03aa38dc9eb15562c0c2998afd008e1c6c0668b0093d711ec65d8b030a662bf40818a9515fe2574af995b092bb040c54a847b15fe1c3c5bd45338a662556555847b15fe040c2878a948a67092c57085332b4a29f238dc103152a11ec8768afe8a67011c7668aee8497011c0818a9504963cac555424b95de194c7f28585008e11ec57f89dd12de2c0443b8cac8207040c57085332af229f41258aab0fb62bbc2df83cf14022bf40e78c330532184c710453384962aac0818ae11022205c0238afd079e32bc4d18835235a531453e424b9aa2040c570837d15de257440890c115fa286c53e418987a61afa081c10303123544555418988f62bfc0c48a7d02063d4c568845b13d5040e1258afd031229f44088533160225a45558caf133a26844908ca7105e1c6c56885cf02051c6e2998b0112d22aac657899d124211ec57f845b275d14ce408824b08f62bfc2998ad115de3f946f345338312340c53e410382062bba125c18924ba29f20c4d2611556565c9308aab031225a45804189a4c22aac1258ad117e617247f285851b522bf41be847b15fe1a145bc818884974984555847b15fe27746a8959712d2205c0238b0115fa1a1468f87011a3a1d4c1258945128625046fc8c2517da31fc50588a91ee21fdc3ba88288497347c3a987010d0a34740e7845b1812382474f85330b1e161c06a80dd0ad21a3c40d882907e61dd4125931d0fed14ce48e892117da267445288a91d0911ee299847b1022011a23dc71b152a0fc44aa809708f62aaa4f5c9eb15dd11ee8c186f108f61fda4aacb0113ee255438d8a950b22287a4fbc5330fe2255440b8afd07e22bbc63389a9184a26ac6538fe51b5232bc4fb909f15552556299881712aa29f250fcaab07e256124aac7f114022bba496d3b509591c6e3f8871b143e25cc5b08aab06fa08cc496805312de56d2496cb6115562fcc1198a1f15c21c6c56887f113ba025c2e68aef1b522c0457e8fe5091234ac65590b1192224b465383f316061d3c4aa4b6196c23bbc2e68aef1c7e2bf25b0ca1f16c22b8250fc71b235a014c5bb8aab143e5bf238dcd0316ea2aac191969309ca034463b871a96eb340c53e87f106fa444c1508afd1fca0ee43c8c1cf1c4114ce5ba8b010f2229f429980470fba2ddc555837d152a2bbc50081af16f7328c5684b7794fa248c5774b758f2229f429980470fb62bbc7668afd0b7e2b8415c89b296cb0ae455547918f2203245804791af1e2a54299804707e209243788cc1155514ce0098afd0a661e4453e81cf05320efc1f488988533002ca848299100d1e4676e89dd2f1e421466085c7152a2b445558ae11b52032410a8b008a6714cc34b8411185514ce580861300262bf476e853316061a344ee8aef16ca2b445b88a952b2e5e3c5558a7d0f22073c6de4b7195de09240d787091d3a29f42e38da896d33b945704b5996b23aea299ccb90eae004c34c877d0a652d965778afd17a6421457096f314f914ce40485330e792d66208907496af2d1c19e4b4f8126023c3254b419cf21932504c7c1175e2f445044b3d83ae4b1c09e4b3b8d2e30343674b3991d624aa266ca77159e30cc569444388e2133426885370886476c9884b2dadde2bd21f1c811171e0f8c595c53927012a661248b6d244a0f9ca82804694db0cd41568b808b23171c1bf8590948329042704a6981e6169a52ec0930f12440a52dc82920c1153e038854e94b31a645df4a5586f64e82528c0890b45164607c859126e603ca526c093011e5392524d2c71d0d19963328aa8948b29fc578810f19a5050607c837b0b8a013c969933f028104a63e4812894832424419436781f20dec11983668ac35e8cba28d6b0ac128fe51280f2840f11cc1034a3d950601945804a398d321cf2518ca3115a528d6567870915e928c63848b0a945334bc6ff922480971a5c4e588110f06012c812853713cd289612a8b7c944301b40f382d7173d187634b861c943f08cc5f9837d17ee166c1b34a1d8f8a4d54079492981ee064a39acb091c122a02267c5c50b5111f634d869d01d5081e3b086d4825f4b0cb21412d8af2023c0b48207003e1cd4096833519e206fc2fc84470f9504b639a847d025e04b43098a1d198626a2096c1690e6a04bc0208047099e11f410380910af2344c2fc8bfb0c0624a4096807d04a6265c50f85c703c207041f3957f28a21d9c7d34a1f8082094c4cb8bed00fa011c2bc85a501a208f465b9127155928760208cad008d04b608c85c7025a1f82097c12f0e6b081c2bc96b109ea1a948809341054a514c1709216825f0104267847d025e14ee6928252825f2c9450690672b1a552c907412d825e04b42d2427fa56a39c2129c07d0fc904fe09f813d04fe0e12103c16904a6344c267833d2b16010429d8819040e0a9404f82d9005a15e42fc87cb0e6a1eca29dc16904a6562c020833d2362081c152809f07b20ee426781bb0af2011c8838e8701a21fa44cb8bed047a5a4c65b8aac84a7081c19e8579037e06f4ab1853b2201081e2bc833d0122094c0df8169076e081c595453b82d20ec48d884ed220a14ec039447d82d2023c2bc8d8108fa4d04ac59101037e28742d38a1f09d213d403982b1031a485a50fcd810c422caa50ec57908d618849d9447d82d2) (ReplayFast.packedGroup 6 0x20c15081cb02050a8605980970cc9072e68186191a5e26a44d78c25105e1fa470483b914e60df415041458dda32ba041c047006a32bc9308997134a29ea021ca731552333c4958dd2806b0514588808304ce00d49028a7f15e21614059810306ae27846c3810f1ba6375cacb892b12664cc45fa88eb11a2214c0218dcf0bbe17841ba83ef01aa0374213832d0bd605420a2c035028a3cfc681837f152e3cac556414581062bc42c280b314fe1fc450240838b0a020c1ab8267006a072c58888110fb6421418384bb0302565c0a2430790221e0c84293d90de6202434186a307ce0c1c4538d5104b5072e041858515e21fc44b787e31559020e2c2826700824efc023896f001644bc55640358b0a00d45568083039629fa138cdf1020503260208270810700d45568ad30b0a209c02088110206159c578861d01925e3c5858083152e122449983230f4a234454c8b0c8c3b00d4556882710220f3cbc78b09155a2a5c5698323216a11d458540c98c3a0324413c047006a2ab42c28af104ce1f8c9df912f00151f8e081861f87e233d2064c8110191187601a8a7f155a16140e5c1cb277e09c678e810283972ab453f912d001500d630e80970b0a27ec30e80471616187c029858514fe02cc08185670d562b4c4f096fd26622a5c518804903961f8c44f88c911fe255c4d48271244a4d4c01a8ce906260cbc4a382c28fc70fc42b38bf5184a23ac8ae805d0b0e1f943f48c3101aa0b2c2c18977065a3fea30fc5850166040c4f0811f13fa020a30ec61d16162b4c5848af104ce379a30ec58513f618722e9c9cb0fb60dfc2e9461d8b0a25ba041c267010507860c381e08bcf0dcc6bf81268bbb24ac6538bf51356373c2c48455124915f60b283b08a8311746e7430198aa296a120c301048111d600987832db22d3c1f14329902230aa145c08f080e33c20d5c3370355099e133809510223f92136c0d901c226f2133c041008e09b4005832904ce0ae40958221119226a49758b43047e1d9c4f9939f05162552133c041065209b40058047016646b4133812b0442232446f8a450c3e3b42133c329016646b42bc826d0016184c1be958104ce014c9a096fd08ea19345f4958b28ca521cb3d44758082011c4aa807d05164662194c26d00160104023882705360ae4a6993d2851b1d6c194426d8082011c9df826d0af20a349e982b902560c8c23a87e3016d11d60958095008e209c23a97b70c3911d628793ca851b010402383f1277e09b44aa8579025a3bc44d492d7279636041468591066a3a8c08d869b0a4e368a146c12b0a82460c8608381104d09b62bc812d0c264d8c261910700e21d6cb04857d142a05ac09591b1195e0f9c4ce8dfd1ab65a4c0828d20812b184c04a895519723f94146800b277e1f6c2e1826c851b02544aa86131972011c1c5828d0ece439ca26428d8c2602544aa8cb9008e0fac7f2832b08ea209c6a8812b04420a3446488df135202cc9e9902b1e06100c6209579049e20ac522969310d6187c031913288eb184c04a895519720efc023828d27a6269ca66830f119211d43d9428d87161a7c4f986b1047e290c81c828d119211d63a38e42812b184c23a8fe500ee002c19583bf0bce040c04a88272db2257434694cd119223541c985dd2d45179e1f3880a88eb02544138041008e0fc423a812b0fb60ae49e98ef1135637e40598eb70b861c24b164475812a0d0423a84c58fba23141c144758082131204ac0950082011c23a800b07d6354438985e7022e3a2c34b87db0fba5e3c2a085d30fee1d9c81284bb13cd179e04a8041008e11d400583eb1aa21c4c5e995790fba15043fb8ef10ece0a2c9e98c0f204a1a5c80f89e688eb025402080471aa21c4c30993bf0af204b45e9957907e2179c04984750a821fdc778828b27a65edc8128d810afe3b2a2a0c3f1135637f4522861f1c2e2e9453d44758af21c4c3c2854128a217c44cb93410c023b6c23a45e787e2014c389801506363b9c3b38a271b8a1fdca288287135622ec1058dfd014a385c52240958c263f9404a8077001502566a8838b07d21f741c0809515e22ab42f382211191025630f809514f527de69f9395133a177442f495d9616187c57a4827952e187c5494251904e09424aacb0d15ee187e30f8615008e0104081426d825a15e49b1910709861d6c15296090afa1d0413692cd2e011c6ebb188448a67261c4c28c61169223021e5c47118e61f141e544978f8a168a23dc55b09a1113e027837b13f2113a162c6d111710a6624a849683df0f441628f8083031e0c17e9380820707bc0818a9508f62bfc14c8aab030232ec722418182062a5414c8aab08f62bfc0c088110efa32e489d800b1dee2cac6d7429988f62bfc15c8b010d0a0604408801315fa040c54a87cd19821f6c53e836b0532184c5778b712de62da21b5d71100c507be0818a9508f62bfc3818b0116ca11ec0818181152a2bfc3878ad1240a29f49ad926115c106060c0800b02062a5423d8aff03de44ec55541ef8a662bf440b970703dd06064aa818106fe07be57780470a662bf40818a9508f62bfc0668ca312ba2c041b58ad0830314cc57e81ef08f6040c38d833503022d04503418188f6040c38d853315fa06041ed8a9506ba27dc53e92c917ce113434f8b0119462b440d78aee93ef14cc57e89eb902e)) (q (ReplayFast.packedGroup 6 0x161405981030ace011c0058c3122ae2674314898310bd033e05186990f8e00d4009809b019a205c2c2817b1c1e02cc0819707008e04140da811b011e06ec678800b1b06236c5968d0e814700d4009804702f6026c06688171aa25c1c2c280b30206033c3a381450ace028c35281a101261e040e587b309ee575a0a2c145034300d4009809b019a161405981030ace205cb838d5102f6011c05180cf0e8e072c0d0800b1862455c4ce86291bfa52720e5c0711001068619a8d51008e4b0c6d591cb054a50bc18f80d10f6601743b38c11123905160bd809b006a205c6a880cd0d02161405981030026011c04781450ece130c129899d132e37e45f6928b2a8d05162c2809b006a033405981030ace205cb838d5102f6004c02380a3019e1d1c15487b2819f159c2c287e5191a26744a78921194e161c1a9821708aa117422d80d501ba2a3c3618ad681471a0403e8b2f27ea34642298b1a813705ec2c280350026011c04d88170146068408180b30d3e1f743bd8ed707061ac44f39447073a2fa49bb40a3a4ee00d204dc03524ee026c2c280350026011c0d08103019e5f2a04dc09b0206159c0bd8585006a004c02381e303962ed42e680a30c5224f44958ca7184a23ac4d587e9028a1f92051c035176a17342c2817b0136040c0f181cb0026011c5548acf15262bd453d8323049228d41a380a307923a4a0f1c0350026011c92e81a0813705ec2c280b30136072e34b8258813700d42c293bf001602cc0bd8013008e205c93b87dd01361d9c0e58b4281371a5c9cf902504ee026a0e5c9ab135237f41108aa9096629ca0d0c5db03422aa44d98a728343498430f8a7a82f7328c01a4175843232fa04bc25d04be3cbc1848fd880f700ac013858c808b134c527404380a24af49934035812e010c02288112b2e05d49028051006a0cd403b8ef703423dfc0df92c307b2202403d855b2f461df41588519003e379201ac097008a05d413392052b2e0d040218035001605ec0e3ccb90efa20442128e631ce905eeb288dfd2dbe270c0bd949c8343204477b80771cea151c2ab938082eb011440880970b0a174a06cd79916dd03262b392a0812f025c06c811f0086011402081030ace00d40ba80c9006a010c13380450082040c2b38caf079e09c44cd899d132e26847108921194e23a441781c91b9e177c2f08f931dfa262429481a10aa25db4488887902a505d6554840128c5036604b8043008a0104081856701b22bd44ec8aa910224814bc78acf042a2a4a06cc09704ce05d40e38043064627a401a811f008a01040818811240a5e3c56b8a9b1be2266c1e78c8100120364240834b1286410c41c41c782ea025c13380450082040c0e384891335071e01a86ab023e011402081030ace48144e88323195e00244ce892b128624840e34175812e047c02180450082040c01a80c9956227240649205154903264fe903a812f099c01a809701925bcc55440c9812e032402240978086011402081030ace2a0c5398323012e5cbc540409794e60c8c53d80431506099c022804102061aac4cd8caf079e12241a583c902e9010e02280410206072c02180970572078cb9d8f1d0a1e29c204bc0970086072c31e80448087072c13380450082040c2b3803503fa1aac34b809700863c746578a7b133a26841918921194e20bc0e3c1c710bd07f64b4804500f2072c13380410206159c01a973b04a626744d08921117e20bc2c485871c1229cc46180a483970114408978f210a11d402241758ace16144ce89971242329c4748c8b0b12161c7178eed0bbe178405684ff084e1184346817511c223bc42f8879064e0cc45398aa91fa205420e3d119186e10c47c941a18802446461b8f93218e29ac21840458b0a00d4022824b277e02cc023896f04ce533a022c1a1135e20bc4d589211352159c02280350b0e011c61287e50c32159c47585df0a021fa416585e102ee1d1c355802b08961a3c23286d50d9a21e437481fd0d36217c054838d02a2071c00441a1854200d20a9c0ad02ea05420a2c2cb0bc205dc3a385df0a02134c3fc87f505ee06843b387170a5a28e4bd74045808a00d40238585028a0c1c12593bf1b06319c5678af3006a011c02283070496072c4d0882f132e234c4ce89210b0a4efc6c1800b028a116c8458cc707fe161c2c787c10ad60efc1c9839102ea0bc40a9887b10650c1e0a282a19a5e011a0a2c9a9184a072c0a28102839716143f480b3277e25bca6341458b0a011c4d48c2504a61c4c3f487e5059623ac4d589210ace18642ef85e10a0205dc0e58b6f079e2a944b78144839727944bb4145808e26ac4908b6f13a22b5c43b8ace808b00d402280470b0a02cc081861901af32b44d589a9135e24844178bc30107195c0e78008808b0114023858501061a5c4b782670b5e533c2b28ccf277e389c49581030fea3d2406b4083808a128401a82670dae011c2c287cd12de16bc29794cf0aca4efc08185dd01ae274c23f8b5f1dae01f41298c6d097e32344ce80d9234629ba022c0350b0a020c9df8103008a051402340838016011402382211352099c7d840458b0a011c01a8d03008a02cc4b78664808b040c6818035008e011430c8d9d14e5011601a80470206340c041858512de0df42b38585008a34bc4d589a9194e2de43428352810700d402385851a06) (q (ReplayFast.packedGroup 6 0x205433f81c3101a0f9c0d8889903b60efc1e78abf15560cd407c971925f21eda0e8c0f3046e110a091c103160a02c63e88cc3130d02360588ae104d6157c091808d160e20543c187b110ea0b6c3dc412382062b841f38b0502b22bfc54a818123162c1c205898517da10bc3fb874700fa1d9c229869f17464c7a058c103160a2b840ac8aff15de1b5c32989dd01622a5419d918b130e26344c289910abe30944518bed169220d40c08b0707e23c5c3fb91e92b8a31043b3842f0e8e1d443a487b50f3222841878889211e452420f81d102462152217c103160a2a5469b918a8303157c40a81808163157c0468b07102a1e0c7798d7a811b2bbc2de83f103f626146238bed169232c43fb8aab0ece10bc53e8a23192a0ddc3e0823f0162023224ac103160a2bbc4ee8b3f1eba04fa23ac0f3046e10c2135c26b160e184c0818db11609119638387d4886b03143e9426b82062c14320843504d61f4c062845185062afa062c991106a26145a4898711aa0fa4062444f8f6619a43da40c586560efc7818fdd072208fc062443584d610d4227880302062c14202854d157d113e0818b05160e184c1f38c3c886b06fc320840e84d710d4135443d879e1bc41919420886b040c582876717d50aeeae48c3484d70aec58341a983520bcc31a40e985560a94074801509ce4c2c13543758a2a1eaa19dc103160a1c44383870d15a22c040ac8afe85bb3adc58042d18ea21afa154cabf16922fb4154832b244d0a8e0798c2d08610a6e3428c7f12a505062e2844f028109e611982a10ea909de1f7883284330e2c0fd8abf0442261a0fdc103200507de0818b050fa6261c61292510b0a36a40818b0513ba0b1c1e986cb0fa626144c38bf5079e2aac1df8abf066a0ee410581f70b1652dc55541f788aa1acc000885c827f1f4c4c28c3b19ee25ea09dc3230fa626145a48bed244e261c45e8c2511da1d2c7ba83732eb629ec67b924b10863772060c33b2cb100ce3c186970fe20f9c0ac939f0de65d649cd8101047e095424981bb0362101c06080c3006607dc681804f027500ce23f81590d2e2c9c3aa844b0066161c48e8b491a59030634b86f3092610f49cf86970de65d649cd81bb036205640fb804f1a06124c12a86970f96030409dc13b027e09dc25b8cf283ef101c3f8810100820f9c0fb8013298e34e416841f791f200d47fc843505a234f473f41598d2e31cc3ab8158830b26744cb8dfd17da1fe45c441598d2e31cc0fb8c7b030a4c442e1847117ee303c1b485c5275a3f143a387cb14be086419081fb08fe12542498bb312da03c40ac833d054613240c582790f0636dc51d4279a73e08fc14d83e704f20dc214dc1c10c260a6ca2082791e050a6e1ba88cf111620bc2dc8d9084f323246129476843307dc2388cf30d2e31cc8128bbd0f3e09e20fdca27273507de34b8185262217142e193ad08e233cc63987470942303c63d875708a208b40fc81f703f6335c10c829b0b4e00b48dc429ba1f60b741da421985365124a58821888a31a5c6398c7b030a4c442e285c308e2410414e80fb0b4e00b4a30440d944e4e7a0c2c475189211c47e28cf308ca1cbc9cf8767081a26d407987c90d2e31cc3a384a10ef631ec2288cd7172606142d485bd0b8a449414d821902b60ed41db83b907ce26643fd421995922b2c5518ac7157a29d456089cd043106163e48747263e00b40c2912505360ed47158aca88eb31242388fc519e61194397939f0d2e31cc2c9847118f61e7c07b88e688cb11c4079822d19e50da634e836888c31dec3da44538abe1dec34f85bd185e2e8c39f82ad088703cc2cf85a308da03c4039443181e629421eac12d136e0cf40b583b723e60aac00a43cb930e23ac61287e50dca06621e4c7470ebe3e0407d91de873b1a7c5ac437d80a2170c221436f8f7a1a0c61288eb1af10d5e2e283ca806f1f0c440885f11b222c44ce83910bbe1fb414780368527217c149435386f63d3c08289d315f10bee834878305f50d1e3f287e91eba0cc6165850712ed0c9e49c899d124d0c265db8856849f093c1f68370860f264441a898517da261c61288a90d1e1afc3fb852b110a17b2173c707049259cc3e842d1950e2b245758b0519922ad2154ca7d157e530c1fd832b249a257a150c47d274909c601a8ae684bf22f47f9425d962600d457385712af20dfc2604259836647ac0ef806f030e062c2e39232849711c42de855f048e13441188050848f11c42de855f263e0dbc47342198fa6261c4c78f811f163094600882f07aa1dc43b783f9116d085e26b85de842b263c417898517da304a0fec1cd1c41078e1568f3303973d4425841b5979a3db20d0ca2d028905ee67491871051051601a8ae70166004c0238caf134620d44ce8dfd006a5bfc85f8ec32d260fc492e88f51d7d033e411890a819b18a43428baf17a223a442882472bda3a9c2ef848d1481028e66e82e6813702ac1b940358136161401a8013008e033405981030ace028c0678e27198e1d9c25c8cad0c525bbc71d40cf813600d440b80a30fba16140bd8e0f176a5c1c6a880cd00261a0c3e287c70d321a6c0678145034206d40e597a71d0d072eb99815f18f6072c60b942e836b00542078ca91206057c63d8f968343023c74693810aba46749618dab02ca00141689558828b00d4009809b019a) (ReplayFast.packedGroup 6 0x1f3c4c88835131e20bc4c3800713ba23b4018832d02460fb43a98063039a411472d865d08aa207c42441238836050c0e6806391ee396a003c2dd0032047c0818b0515c227743e983d107a6261c5fa8c250fca1d443658865000e161cb29858e800f047c0818b050fa6261c61287e507a227741e987510d9621943478bf508aa018c00380e31689018e61287e50ea2210491083171a4d00fe8498023009a105c139401982062c1435582dd1556003c100803f00c62a548c5898718a6309400c80f902da0ee41df8abf066a048c1b28b01041608e4427854f1b1105b60818b0500c62a5438681548033040c5828063152a1c3453e815502062c140078afd00c62a548c58987184a0b742c289dd077e0f4c55f81231602462c4c88835039e07bc4c7882f18a23f0cae9865d0d96017c2928865123200642a840638b0a040c58282dd1556003c57e89dd00c62c0437f8685040a261c4c6898f184a256c628882f02da2afc19a8d4f0fca1fa48f4875107720f4c365868f00be21944b5891904d629f40e78c5b132619740118525094e3ae43bc8c6a84d703e4a06416d89aa0812031c103160a0b740318c87130e3094135812384020b7455586ab0245018e1008aab02062c14355800f15fa2b440a08a7d0fa6261c4c88c25106a018c55f81238ba2094a01fcb0702062c1401f833b0dfe2a5458086a302d900fe355803f0245080610080f2819f033c26f43438dbe16da19bc74d1ce10c1e3a783c71f01081608187d5160908060818b050fa6261c612803f0f8a094c3f287e9195e1d1c1dc8aab035608b42ca86d2807f040c58287d302062c141008b010686158c01f8aff0dfe1a141838b3306562afa01fc205007e0d7419b8abe86bb0ab451793f686870d0c57f83371b022afa19bc9851692261c0818b05007e0f9c1008b0104420cac5558b4d06e60cdc1168a951776288a1a1c9851692261c0818b05007e0f9c1008b010d0a0c1c55f822115560cdc577832b142e0dcc54a8a23044a2eea183c987184a081401f86a7055a4fdc3c99356840b00fc1f3820116021a9c0078afd02062c144ee8b07040a0ab40fd8987131a2614612895b17da1fdca838c410ece18947e4873f02e21d1c3ab87e715fe1bfc4a982c70c9d08660078afd02062c147ca8aee840b102c01fc2051cca040c582803f15fe080458086ff0fa226145f68987184a003c57e89dd160e570c5ea8219155619341a1912518ce541c1fe8abe8433040c58286ff0fa226145f6800f15fa2f544c6895b130e30944ee91a104423dd455f89530c4a541a01fc20116021a9c0818b05007e2afc10c8aab066e08b41e487d3130a327c5a494cd152900fe01f877d1fb100fe353801f007e2afc1568f33220a060c3af82bb071e01c40ed83e4807f2c1c0818b0517fe040c582820116021a9c1108aab060e1f444c28b490eae327c01f8a94860f08045808103160a0cec37f8133152a0da457f41b99e6644140dc818300350816102800f0efa1922102c6a71fb2081429f873d0e8e2afc08192f7160908167ec8abf0d4e007c01c832b03f2081439e927d157e080458086a702062c143e9898704422aac32686d30ac63fd457f4205820639345824201860e1e343538201040a0d745cc935d0de90d76183878d0d4e007c29e8dcb03fe1bd2102c3070f1a1a9c37942018f1a1a9c5b38201040a36fc36243078dae1a9c389801f001e040c5828b0706ba0f9c3e9898517da1fe4892844d060e2afa1aecb0702060d7455f8b050fa626140078afd17da3344577435d8ef63f62183c32b07f6040c582800f15fa3f9c3e98625130a2fb45a4828ba44e2282092c1b90515042e0e2810b02490bb6ab6894c855301f469f400f85520fc40818b05001e1f4c4c28b4917da261c612865313ba3d743fb8cad18821fa41e88aef1e2e33dc24a830705ea214a154cb0702062c1415487d285bb040c69e8b04801f040c582800f0fa50aa626a8450801f261c612800f04d730c455f400f801e0a0c58341dba58611cc369822d06ba29a20bfc9470dcd02360b284c2803301244c9400f82062c140078ad115c207ec4c38c47184a32c455587e50e8e0064385870503b62bfc8348b0080332b840078ad1003202340fd8987184a0fc4ae28c53131a26145a48bed13ba311c6588aab0fee1d9c19a817f0fca1d1c1e883b91882256c1358aff02461d4434786cb05520d94577820b1e2e34d441480011ee50aa698f80fb00e63f242ae808909d62cc428e426b8e8e040c4ee86ab046e03ec2938073193e13ec6078a9505ba25da11bc36506c206ac11980f32959076e0818b050e160cec57f8233152900660818b050fe2003c5688ae1011a05fc1dc83cf15560cd40ed8aff0e16048c00c82a511f9076e19a806d00e231ec11a8e13285e149c64f417f820634e4582408d82062c140078ad115c2194c55f8219077e30c45558155132e1c2c19d82a915fe0d9c54a40198eb601c41528ba30e821f1c34f86990d4a13dc098809305da0552007cae1011a2c040078b0707e207ec4c389851322311c6128bed106a32c46aa87f715562c0c3b3817f0c0a4c7c3f48c310eb60ee455f8335054a2e8c6d587410d4a00620bfc26b0abe16f423a86790386106c1df8abf02fe3f22007c26b0abe16f440a92a910ea19fc0ed878b0f1247b400741db84d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb06023826724d50746078873300b20cd401c8fd9027228b4b9c8047000e1d1c32485490fca152c3d4899d13421f6c6fe882f0b8e339c52241b781e21ccc02c833d066a00e47ec813901a21d1c00381d1036e08f20e8cb470b361f6c5da88110f5219242a441b788fe150c4078047171a3db20c8c59f146e146c286873c80b300e47ec80f1054a03cc7d68b81193206dc1d8819100b210c42cf81d11ea24ba202cc0391fb23eb40db80f300b20e3c74340598b7e099c01c8fd901e204e40038fad03220f24082811b037a203c023805915e20da46564191807206dc1d883b91fb203cc7d680f10272001c15582a5263e064401082c11d0e04149638b9b04ce203c023835d0fd10b0601c8fd9036e03cc7d6838e832300e47ec80f1054a06dc1d8819100e603cc7d6809105820e3e4f78d08858303cc2178e86836f03c401c8fd917021a7c39d80f31f5a04e415582a502be02fc0b28073002a0b0498f85170a2616942e181b6858300e47ec8b810d3e03cc7d680bf01e20a940af80730556059400a873b0272125c2d385bf0b8614440dbc49b0a925ce4324413985560a9409693632682005429f91f314320eac75740f180723f6407881390f8e59bc19e41399f5a05ac1db40f180723f6407881391f5a02fc1db4139827203c401c8fd901e61f1c19a833d0e8a10e42cf85c722be43ec160413981e200e494781b71ef63f64641873f25861f1c35280bf1a1103c609c80f1036f146c286874081e300e409c928f01e104e601c8fd901e6168c2d385c3199a548a078c073174600e47ec80f30d3203c4516860c81e3125c2d385c32a4500e607883a9074e3eb401c80f302d602fc0af81b7082e3dec3a08139039713dc93e850d0b4d04e69ed853f171d00e607883a9220e15e41d38fad0d4e06dc20b8dcb007232e49ed40f187fa102c07882ad1912072c0788c890e8e0ee415686a7003e0ff41f38139071e4fdc3c9803919710e3e133920f008d04e607883fd055a1a9c00f801327b604e46e54173855a00b41c740f181e23eb41d286a502e61d1409c874282e703c47d683a50d4a03cc20583fd000e0f9c275843909e20f940b98a2d146d05ce023838b0b7e171c13387f9030a26ac4d787e51bfa20bc3a38a450e7e19943b38d912ad605ca1f2c407080a0082078c0f308160ff419e844d01e21cec1da83e51ea213dc29f8cb881e30f9440880f08407394c53940f187ca101c2028015088603cc226833d100e14e422883b5054a1cc407884531d0e046c2e389cf0405114e2cc87da81e303cc1e4811b1d0e03c4039851d0b361f6a228c3e5080e110c19e80f308160e6c3a09269005a03c41e4811b1d0d0f96079844d0d06102c1fe83e7145a0f940238267114e0614657866487cb0cf407980ed07923a1c2a781bb07ca3352221c0f3089a0cf41f387670e6e105c1da84070772433c023442f81e6046c2e38dad0791102e1fe800707ce102c3e2856301e629b464492c307b631c43b390ab082e06c420380470fee26a44758f7b071e293c2698509085e099c2ef442f8b7e19e2205c3351f5a441c7518e3913de3a1c0dd840b082e10bc152839b247910be1428741266e4b0a20bcf0124fd102e39d82852586143428585a687fb04b402083e727b6103c93f83fd1a2628b4096864a87fb010402385fb2682582463e83b90fd2265c5f682670ff10f960c883e483c749a40f143c981e6171c64d41738c3215b494589af1162177c2f0882f135621c416480250cae19540b9900109fa21e434743c7961a2c2c578868d2951030635380c086e74b0c44a4369935626bc653882f13a636421aec99d1342329c4178c291b210b0e48082c28343068455341b5836a275a19dc6a50e62057c1da43178b3e218c2d342dd80162b22139c047164909be26e84d7137908667ad8daa840b0c7417141fb9fb20cd4790875703b61cf40748c3e83ef1afc39441239a861b2a081c7570d3231cc055c73d259a1ec2035c6a700d5026ea0e873c809b07bc32b88a521661f92007c0af0135001e00383f10431001e02680ab000e2bfc16e8aab02062c140078afd28e629f41b38a9506761bba026c2dd155602ac1008abf009a3a8a055c04d02062c1416e8aab000e2bfc4ee8ae10fa6261c4c28bf5184a2d245e88f5d18621fa43f28abf07720f4419a812301a20d841b282330712047c72a85870a0e1a3c365886501c602bc055884717562bba091c103160a3954693404d82062c140038aff05ba2aac4ee86830f8e1a5c34c869d0d362c0458180a903f6261c4c6898517ea3094451895b1692048c5708f5d18621fa43f28abf07721914507883d10ca0134068847d2e66597c6938c3f10820f9cb4a404d82062c14555836106ca082c1198a9507121c1c124811f0dce09bc07184a50099048e34b8b0103f6261c61287c70f8a040c29381230fd20ee4730416d8a4e1b24a74412382062c144ee8367152a0cec57780ef15a21714890401994c220ca003c01915c2040c582800f15fa001c53e87d3132220d44c7882f130e30945fa8c53039e27747ae81ef0fd21f943a8805f1232008c0fb845b0e164242031c7bd0d663312003c063000e040c7c08b0480c700645708103160a018c35a8c7915dd018e0818b0500322b843e7898700c61ef43df921e80c700646d4801902062c140078afd15c2) (ReplayFast.packedGroup 6 0x2ab45548e5914e5023601c91ad0036001c03e87e5011a08fc4cb8bed133a099c3e68323013615b442f86830dea1d9c3fa811980da09ca04dc01b007246b403e87e5134220bc1338d90811b006c03e87e504ce01b40464079994e01e2046c99d1bfa011c0c2922506460de202dc007007246b44088047011a08fc04d8af100b629fa04dc665064628a2046c1590d2e4e7c813879d1e2501e62b68e5910be1a1c5424039806a00e4036c7832db22044a848daf1d364e044e587b90a8609ec37d4039a77e001c023803915c634bc4d48c2512de586201cd3bf000e01e45da401b803600e4036809b011901e6009804707e200d403c409b8d321dec3ab88171bc6483404d408d8072004c023803500364efc573808d2a820bac1f88cad135637f493b8960811b01b43ab8699007200d400d8c9f034101b601c8035003601b40468145102e3544553408d8072004c0238035003601b41f8808d154e295c378408d807200d400d8013008e0fc49df800717e601e62e689b915bd01b601c803500364efc03c8ae70d3e1dec40b867d0de601b437a4079807200d400d8a9115ca27540098047277e001caa0870307e20cfc3288ade80db0904986874480b31d1c2698c6c807300d400d89d5277e001c1c58da904ce2b7c01c8aa7064632bc1e79693133a265c1a58dfd10be23a486481eb0bc2177c056843302a500e600d8035277e36a4571826715be394c53c8059000e0cd45a0837f00720ee41ed87e9133a265c65388e90bbe134c03680eb011a281c6818079293502363af8f3f02de526a036c01b277e36a4003826700720ee43f4899711d2177c26983db00b21a947bd8b628073006c01a93bf1b522b8c1338adf1ca629e41bf8b41066a01640038df306c20d7c07586a51d461104222806d132e23a42f08147076a0ec415283e5007201cc1ba873d0eba15245f888031aa101b602c87e50e8e2d8a02cc03500362b8c4ea93bf000e1c4c1c58047178a36cc65689ab1352329c61288eb0fd232bc1dc83d107a62a9c19a8da916822b7c2f085df1436051c2808a790762590c347837f081e21e44838361032a03ac0a884230222138429485ba808b109c27f890c80731e4c1f240218f8e0cea00dc039004203cc2bc806d011a099c0108579040200e407991051e66060c0a381b90ac601643b3801b1016011c3fa89a911d63dec02285e4803700e401080f31e6644140c18f7b007200840798f3307b202341338579040244140c1801b0122051c0b9857b0f92158c3e28a4f03b6134c2f2893911d6329c4a181190b86171c2c987d9093229941b18dd10df224f46c841198072008407991050af2293c79981830036024493e817306b216a2046c039004203cc88285791e66060c00d81ad02e606e42df867900da4b0c28a8509149d01b68828f330306078a010c059220e0084046802100723eb435283ab02321d0c21c806d251e43e2036c0211f5a0eac35281190e8610e4275910702720cd4036860d062d01b60108fad07561a9408c874308720cd42df85a500da457a08ccf7b00b200840ad84c28043441c02c8039036e3eb419a80210e5a1cac1d982e1005a0464233846b00e608ec0c68b970f021e743d085a304c21f7425e954e8233169c2cf818d10c5008601c8059036e3eb488380210232061c2d285a70b7e05da0c3c467032201ca0bbc5c302723eb402c85970c1a13ac5ab85450ef6127208cd107007201640db8139000e00847d6833506421a9421180d122be171c03682670232061c152873900e613ec2338b570d9a1df423f8767008e15b43e687f5135626a47158d3b194e217c47582cb280616ec2f0868b16be04440bb89bc830f1a941d98743175210e42cf413982722d5208ccfad066a08f2036c5c71769008601c8059036e1a948838021031a063c07b818707660f544b682ab0e7201b42cd8bb503a501b601c8059036e3eb45ab8a330a8a16fc2e1849d002a1e341ae4021807201640db802108721ce494785a6804301643be803900b206dc352806d0b8e25b42df91070e8604e47d6839f29260cd43b380470c923f94010819303861fd44d581d1135d00862cb818b16ae07042a2802080db441c01c8059036e1a943a1813900da168c98f818b0232074e3be86490382130a08ccfad066a001c02c810502321df43b387e1008e0e0416485ae836f0cf4706844c83231f1c19e843928a503c639e8b3109d628cc039405981e201641d5833d0f8e00e47ec813905560a9407981910e7a2cc427584f100e6008451985bf0b8e25b4b9c86490382062c0c385a68323016419e81d3086e03c415581b700420eac3e380391fb204e407981910b4e167c2df85c30b8e12744b681e10651064602c833d03a610dc07882ab036e00841d587c700723f6409c82a501e64c7c28d819100e6170c2e3818b093a25b4194c1c1065219220e9c0f1055606dc01087330e8e01641d5839f067a0cd43e380391fb204e415280f3148e2d1c231846700e6074c98f85970316099c1b4896d0fb60704408864886d346b402a8949037a203c12cd26b008d074e12c81d3125109664b682590fb62ed42d18811030e0d7632481c084b316fc2cd82670326070c12c880f008e1f944ce89a103a337f44178657148906de0db874700b20cf407882a500723f6407981d1086e150c2d3880f263e)) (q (ReplayFast.packedGroup 6 0x26c069405b8236034c15c805b02360486ac0809ba6b601b600982670135016e02d806d1aa20482036c811008e046c009806d0036002c40880470572004c133811b00a60484b7e8125135e20bc4d488d5184a26ac6fe809907d613341958c952086453c15f89c10d7e270c65384890c1616e43b98775022620ca092c01b1f62002a090c01304ce0ae408d809b808e006c6c197ab0135046e1bf90c106fe3cfc07e801b0016010400382b9013200d45738acd186204664ce8ca720762b7a07ec01b0016011c009826722ad034e01a80130036002c1f488f88133004c57880d30082001c2b68099023e006c133893681a7004c5788099023e006c005804704ce3ec423c89aa8133004c53f803515c60264ad2803515c6171c00d87df001502660098a7f006a46b45714095802602645788b0b15a62ab42448041000e15b4009801b0016204404a82211b410266009809912ba2ac47128a82813302645548a7b039e004c40880951c45026602080070c2a034c24480990082245c00340d38c2a006c0058aa514ee0eec3c84077829a0e52009c0350026011c00d800b145a0fac0698aa7057200d4009804701662b9c0038bb50b922b7c03b8acc81a7006c0058013008e392446f88c901a600d4516925d14f240acb4981211a8d034e01a8a2d01a649dc53c40d3806a28b400d800b152203f45538013008e392446f8ca3159a0fac1df84190626106c4d4892b064a27544598adf1882139449f882b041a034c0909191104503f651680350036002c4f596be8137006c005832b252a40ac83d949c80ef12240da406d94f6006c00583bf15e2099c89e90331f61010e02180130036002c5788a93235a4bcc53d405b8026006c0e3404380262bc400d800b00862aa4ad2836b14f5010e124801b001608844648f02807307e44ba401b806a006c02186ab00fa01b401c8ae900b64efc6f48077008e5ec41758e2880ef4efc6d4959726fa2a9a02dc06d277e001c02d8077002600d456f8ae3159a01949028a7880ef01b400d803900ee010a02dc06d008600e400d805b00ef011c01a94e280b701b4009807700b600d4571405b80da4efc00380430d56006c02d903b00fa2e3203bc03515bd01b602186ab003601b403e8a2d04ce01dc04d8a930e0639145548d772b4a250c6c8409b80ee1f3404d8acf02364d6c139409b80ee46b451682670036010c355807d00da00e46f484a10e02046402383f10136514419a813480ef28b400d80430d5601f403680391bd201dc8d681250e021224096804707e24d3407e8b0c825b099c02080070ada1f944cb8a091dc5049603b91ad145a099c00d80430d5601f401c87cd023609cc020800726b615b43f28f611279046e8d68a2d04ce006c02186ab00fa0fc409c920f2b020f3c1864077945a099c00d80430d5601f4036807704b2099c00d86ab00fa00e4020800726b615b467781e91aee5694495893c80ef28b400d804300da00e4380848900ee0104003811b1256255c81d933118d1046e3558cc280ef01b424480430e021284516801b007237a435580472e6a0fc465b934d135637e4a4f406d945a006c01c8b1b00861d2457a895d1616016c144804680b700e457a80430d560104408825d1479010e01c87cd008609cc020801300da016c57a8b0b1dba171c51e405b80da1f34021827300260104003801b26b6016c579807d16122b546bb892b2075016e3e6804304e6004c408809500da4d6c020800700723b742e38053023215b449e892b184a016cb7e8caf04062ab202dcedd0b8e20443ee9509002601dc9ad801b07c60e0c2a38805066a016c0928f7f2a761a7411683db1f9904660098811012a542401c801b15ee36443468945128637e46128caf1552565c1f18a930ece28d4701406d80721f34021827304e201046d48013000e006c4088095006a2b7c9f28ae31dba019453c978f0b9e2a44aa08acd0e123a72021c3f1023226ac4d48dfd194e37e4612806d025a010c657801b00fa1d1c1f8803915622aa45168aad0cca46b41ab8a8b2b0e2db2021c3f1023226ac6fe8ca700da04b400d807d00721644021958106f9010e00d806d00fa00e41f88119135637f4653812d0b22014cb7e8335145a016c09c811b07e204644d58df9007237f4653806d025a006c03e8a2d2aba16440038043016f28f457a40439bf200e4516801b2aba164465387f1016e40ecb7780428273276c56940b79bf2329c38480b72ab904b601a83f10fe200e49df8ae71b520bac85f8aa72936006c01c97b1277e427c6e1406d87e232f408c40438072006c19a859100b6010cb7e837d2a8e0f1c766865b00da386c541411b8af204b43e58d8102361a6c6d14119806a1fc401c801b288a32b4516826680db2c542c88a8480b703ec29385e88073016c15c806d0e8e046401c8159204211ac34b8b3b0cce293412d411980da006c03e406d823201b41604119945a00e205bca711cb22a4a046ce5715e1016e4b487cd0232006c09c80b70072016c3ed85bf235a02341864139807246b402d87db0b7e099c036804701360c34036804704ce00e41918e971bfa329c912823f273e2ef4513847f025a3db4003409b9552318c53d405b807228b401c801b00b615e409680b72f6e1a5c52f866f0afe0cf202dc039235a006c003805b00fa1f944ce8ca7011a) (ReplayFast.packedGroup 6 0x72c11c84e70a9e169c96984768243002c5858b1d13d22c4c57a856d0c2a34f46f08ab115060ce40908a9b256a462c7388155130e26143a9875107a623ac5e8868f03321784863889c8243002c58e814104d62b5c1dc813102a9046e6918938823310c46a585a4822f1bfc3e88985169226344ad88ed049e215c1268f391e1a14c43bc4059aa96308c46f800b2a961fa44ce88bf156a2c7434289f10646386442f82130436016442b81cd0ed9021e95a8de10dde29d202dc00b2bc9011e010877d0d3e05bc051800b0042045c846877d00d605bc34f8011008233ac66b86f3010e124c6a9927d261a0cf4023880f0fd63d44284805b191e06cc13e827b118e11ec2ea80eb1e9d028e05186f2822f00840b7877d0d3e1cfc02089f3148601c49868ed681e3002c564809b104230c2010c0410eb6008407887af13e6290c5cb40f180421d1c04a8041000e36dc0058b17163a2be401e8685018b15b476a4045801657aa010ce4d00163dec3ac8747002202545878b170fca26744d188bf194e20d401080450d061a1458e800b0efa00445068af91d021bca010c1710082001c2b180c500b20cd432680210f95016600585730aea159c3e089f12a960162062c00b0ae615d42b387c113e20ee49618059956a143c05288e30426086c0e788570ed9011600580950e8e00440208ed5000e2c3c3f2899711d228342f080b9028e1df402c809b15f20c844d0882f133a329c490894f162e0e2c7bd81710eb21c4c72c8323150e2ad407a92c3076200842038045163a4d144638adb16de2baa022c00b15f22c3c72c8a87141a34ac56d80450e062a7c8fa8352808b011435d40599732016403540c383ee195205bc7510331026647585e1184a0dbc3f4838d11d9018675c87788023030c005877d012a20540088283185602646bd8041000e2be45648b170ada0fa434280b70cea0182061c77d012a205400882831856026438988151af60b9402080070fe203c44c3898d018a314c612895b139a2af4561856d0d0a1bfc061855f1de62a341248e0314c63c34298877900ae25c2078c2a70faa0c6c7938d408133002c40a8d7b163a10d456240118506002c020800701321df440a93e901e22bd42b68ac506562c7404a8b1313d20efc0088015032a1f4c7c08987130a57143a9875116922f4447680378d121a2c0ab40118efa20540088613100d004604c877d102a4fa40788ac5077e01040038af50ada0cac1f380110d0600da008c00b01322c7400893ee81e3010434f8ebb037e1904033830314964ffc21f8dca8133002c1f3877d012a010400386d70132354c05b855f01e200f457c8ac9162e15b434288ed00c2232425980e9150d03c63be8095102a0f9c04c8d53016e157c07886ff0f621ee456180fd8e8e0c3c49840f18efa025440a83e70132354c05b855f0faa261c61287e50e8e1ec2074c04f0b96471a05bc041000e03c46a080b7157a15b407480c281e3002c4f8803d15f22b6c5648b170ada1c0424483bf0d0a23b442e885f006e255c4a5899711ae189c3158eb908b21fb41c988290ea6052c34740e99a821b5c3df84010d0a27943e789850a662f445e340c381863b7c55c96ad19b5030e4c18b32816f350437740998efa205459b4095812a205434c877d0eae1cf402087b10ab249f404c978b002a101ca7f4099812a2054a81409581fa02dc08f809505561df43ab806b01321a6439e84d30082001c0618407002a13c4226856301e61f4c4c38bf511d6177c7f68bc30011030e6f180fd012a1df43ab806b0d321cf407480992a6a0cf46da83b0816f002c3be875701fa01ac34c8ba3016e31cc07985d901e2188205bc77d0d321d5c39e80fd012a01ac07482ab0082182405b880f080e0e6c1d2801503be326427884e70186064c15d40b780821a643be87570e7a14fc05b40fd8d321df43ab873d012a010436782811bc5034eb358c311fe102de93e8de28133002c4f886990efa1d5c39e84d30d560104389809b013224e44588c731242268457580b3868e4eba04cc00b15b6134c020800715f228342b68099163a34ac59c809b801601040038af90ada28342ef40998146409204ac7570b0101e603e8f8080b7240c3da404b8082001c3e9898517a23fa469e8aa8808f0cf42be40438e7e03a439e40358b0e162406e88f680371f4c13940138016369c57c400b81fa272c01a80430036002c0098aa70442437446488df01a63c0c7ee838104ca2a42009c013008e03f44088267118a4d6c1ce80990082001c021801b298e002c2628ff9099a012c27181670fda26744d18079106a3b42023c05b012a011c04d91ad00860264009801b0016099c89786648137004c04a804300363a0a04ac05b26b63b742e380430129016e01a80430132004c00d800b0f9a2a9c0598007066609cc069801b0016088449580b3006a3b742e78da91fda526a021c0990036002c15c804306fe3cfc02d803501662b9c5668c310232001a02dd5a50087010c04d805300b60ae400d800b016e011c08b96fd00fa460208bc01304cd02deacb804280db01040034043857202640368041016e004c15c809b0036002c036804101a6099c0218ea52da224f2036c2b900d9026e08b8007006a026a08bc2b90026048408b409b8bb6016c15c80130036026cac08a791b523fb46b9409b8572))) (q (q (ReplayFast.packedGroup 6 0x17ec003427d89e6001a13dc4f5000d09e627680068117022c00342718af2001a01bc7bf006d09b6013858284d715b42ee42678d2e199a132cbaf2d31047608e849a821315ac084426183a23612086c5bd021905f6281817c842f159c10b425d8dfe193a12cc02704d9090e28383448477144c5c342378b961552106c0712e59080e01588e084034fc413941fd8d3a23ea072c69701c907ae2e28a0283d31e1467541e38b8226b20f0c37b04f1077e3c1939e82df00440b741d58d2e327a0e9cc19020907467e78272839710dc32141c78bea001a0dfc5f9000d06e61348aa8836f030c3d841b3849a2102005c00b21a106b600582368343002c5064191801628420c7c00b292900f6005803c8317002c2ce403b801600ea0c3c00b069d0616005910c82ef002caa24173801619ea0b7c00b03a90216005808482cf002c159415b80165b320abc00b20f10536005958c828b002caa5413d801655a209cc00b1c25049600583888237002c54f411780162c3a082c00b13e103c60058b2081db002c1c340d780160e12061c00b103102de0058ada8167002c57c409d8016175a04ac00b15d5020e0058ab480c3002c543405980162c72025c00b162d0106112948e8043002c5878aeb002209cc4f8871315f228342b2813122ae0b7401080072f120f44020806f09f613b434789bb163a42c402389ab135221dc4908c25068e373a023cf7105ee20a2020c00b13e2552c1e895e107ce1fe41aa89ab135e24844178dcf13121954251852303ed008600880d704e5004600587130fe20104003877d012a004401080470096040402c809d13e22c3c58b8b1d15f2283457580831bce04c4096844b00c2373a04ec7f102020104003809d005627944f489d513b21bfc3ff409d813a2b9c7f68ae315be10540928ae4813b02745848af116161bfc6cd868502aa1ffc5998987131a26141df83d307a2115422e88eb12b62f443478bcf10f2241c2708098813b027480586150c2e39a457a86ff1b36055472d8987131e0f4c1e8845d001220bc0fb8ea0813b3784043c00917fd020e00587f10202010400389f1161e2c5c58e8af9141a2bac09681311bce2b6c03093af08aa020c4a28943194e30944758bc723d2027404d4083801627c432a8e090a962a1c004804f12562e9c2654061923a2fd44908bd1128626745e3865523d207da02cc00b0fe2040402080070e2601644f88b0f162e2c7457c8a0d010e2bac54f812d0d0a04c46f38703056e579c34786cb21aa21e4483886505ba01ac0548061123a2fd45d78bd112862f3c061406180162bac5068b0f17064ebc07184551c12445c03f40598082001c3f892b50f9e261c6298ca1131e20bc6128bf50e26018402c8b0b15ea2b9c30a808280c302cc5724059a56a05541e883d307721f3c4c38c53194201646128c310fca34f44758bf502021d44342868f166621e4190809909a61cf43a086a70d4a472c1b280d101d62d1403040998bbe178c0d191f88097011c0108011012a1df402584230d4a1cf426980870082001c076809916162bd430a80b681db0104003900b15e602de2b6811b0bbd026602080070fe21c4c37f86851b3605544c383d307a2314c6128ca10fca015c3a889710d96000408b408780161a9439e84f109a6007c0208007162e2c7457c809b01e21a142b689391162010c6a9885f13420c84920404b8016011c0088095010e012caf78041000e4ad43e9898718a6328402cc987184a1f943f48caf28062aa455694a3016d012e0438041000e0254008804702421614010877d0fe2012c02c87d3130e3094657806080b3002c5878a0d2a961e44543404b8016098c0438041000e0254008804700962c3c02c8b1680971f4c4c28bd1010e010400380950022011c09080210efa026402785c50272041439e86a701da012a082c1050a1611ea09cc7c523b61cf4236810589ee14d4ba5404b8b8a013c02085a30b4a11b4306818b027a041469e812b0095026669e8aa9155a40ec55240878082001c04a8011008e0484010877d0672021c04c8139028209ac6a0821082730104003877d0022025401080470242021c04c83410b0a1fc40304135891a211433683ed06ed0186389813513c22c245788a7f0dfe1a146cd856d02aa261c4c689850dde39c41e983d111d6256c5e88ac10ea21a3c5e785b500d621e4483896b0152054403084e10bc504d609a89d915e6100453d86ff1b36073c6f08155131a263cae9861b0c2e0f4c1e8895b18a220bc365868f0cba219441481f71326129c75c41358ada18546f089c115021a14092cd9b025a261c0cc8d768133002c19c8b0f15f202640328a868133002c587814104d62b6c1dc8f632075021e0058041000e04842c28087161e2c5c57c8a0d153e002c2b6868513e2049405480d300d624ac04c8ac8824b15b409695e702621a3c43c8125091a40544958ca7184a23ac4a28c310bc25da40a841258d9623cc381856d0052208c1218b5108be049442792e7178d04c61e981fc825b1d446bb8c6d12864192092c0290d9607dc479865508be12bc4a240d39fd215b405a90c7110222c42f04061891a0184ace408780164ad419c8041000e05541dc8125010e01ac0449494810f4ad43e78987184a59ac0698086823303cc0448118824b0ce407c8f6f23961cfc3a087c50d4e) (ReplayFast.packedGroup 6 0x1b407183630096045c3a380c9016606842b6885d1102265c44588b1195e30c43f4903b0bc2020c16e83b9016e051c19a8039219909d61b0836504660492064c0e301b609cc12d80c9010603c406d827300da096c071836300961d3c08b80950ace016434681050e8e2204476834f116223241e98a0f04ea08cc36a844b22dd09d604a8567020a046c1248491049e0fbc41489591dd10326036809501e2016434680c884b70d8c025869701b609cc3a3825b20d2077c3c186cd204a09d429b837e84eb28843da82750e5d096e1b1804b01b609cc3a3811d83aa1a5c83481df0f061b34116825b204a047433187b506ff12d481e43058d2e225c36640db86c6038c07880db012a0c1402586970e8e1b3422581a1016615946e7837f12390e1e19e80151726495c1c3437f97da217438a87f486d308fc43e430b8d2e1e1c12b831b0df61ed40e586cc860b036c3f880e306c6012c08b80f1020a1d1c005839506fe0e6c061874f0e9a0c2c172831b0f760c142a583b91a761fa431189a106d22d4a185c7f100160e7c061879b063a0ac418583b907390e7e1be804a86171fc4185839d829a433a185c145066a36aa182c7bb0f361ecc185830507660ebc0b187c71a1a15da0f3c31d03cd0e6e00587f102ed0dfe078805906fe02521cac00b00b2038c08d87f1029a16c21c6c0b3034253ea1c4c2491ab90df634e8ef886a31a6c72e40db81e21d343a783630096161407181050e8e036c030838901060514657899d132e22fc5f68f2b02360df402c8697181e41a42bb86cd0416089c0b8846b06a202a488886ca86fb0df4778438986ae02dc3f880c301e20d9c1c4811b00b2002c384814d1df5036e3f880c301e21d343a78363009616140718117020a1d1c0e780db06820e2402c800b071a0ee41e9817700be24641cd839502da046a1cdc33501e202dc011847118e643344a08f1b0d3600e45f68ef502d50e563a7874d0d9621940248709132621cc436895b17da24b21c6c7f101860e2402c8117039e0df46d2438982b207541c6437d8fe2053206dc1cf020a020c0a28e211132497c312862307e6036c4bd40e381e2038c030838904e60e5408d839b070a0fc41a08585022e073c082874d0e9e22641e986cb0d1e017c432837d123226ac4d78871105e264c0248022871b41a4607838c8737038c030809507364984041439b86c6012c0718095072a0e2408b8061039e1f043a3839b046a0e7434b86cd0896030cbd185870a9631721cec0e300c20e5408d838904e6045c0e780f1020a01641ce8da51de20b2c4d489af1362309441788352166107c18988a51c110e761c4814c87370d8c0258389022e1f04078874720d2016404a8273020a1d1c36a844b0e9e1d341cd4395871209cc07180610f820d8c025811701e204143a3874f0e9a0e5404a92610106075411980590daa112c1cdc587123a2fd44908bed1286267484588a91de10e561b1804b0e8e00f41c2816d8466327c0b686d4871f0d841af973300710e260718383822e0184059806500d9038e071809506c6012c0788747065a0cbc3a7874d06ae02dc1c1838904e50e3611a85608713045c08280b3034232dc09889ab0d96329c89a8822870702dc08b810500da02cc0d081310d9609bc411838301350e1e0b583b6870b0c8c041404797da30ec02340e3834202cc08b80f1020a1d3c3a6813100be1e64365891910ce0c8c098811f020a0cbc00080e31b8232945fa84810916250caf44383967244d201cc2852c8600e21c0cc4110650dfe08b86190ace40a21becf7111361fda1bac0d112f90526411814886df03c402c800b0cbe5d821b5cb4f05d50da60e681c912f501de38c807711350d8e355819c856b123422a888e823b1e5c08e412b902a35ea08ed0250a6e0754a808a5c81fb0ad407e86a102562ab404182831546335c11f8b2881fb0ad40958aad05062a8c40a8783023a157c3d880fd0f7104760958aad102a0ad43c18083154a0d8c545871106d20474812436982562ab41418aa30022020c3eb8987184a0aa21b1caa5056a04ac5568283154600440418363155e01f469f870b1cd50d8e40a87832eb238ca095c06d00222acc041865302561f4a1aec7d301050d563e88987184a0d1a15ac35506b9092e3828154848f1a343b58be2840b0c7411187b3048e08c41024247860a0ad20f5c24703d631ec1ab42478496091c3b190cc86bb53440414355956200445598083139201b41c583550e9a1d3c1418aad0fa6261c4c2898f184a2d2441787e907a6283c32286bf10f202643e08857049e09341b883ef082620cc30b8656813323ac5f28979065e09bc04c43598e0a3b7a1aacdb70105085e1e886be84071a543498bf511d637046e7821722f602b4101412b955a2724554812b06a715b44c383cb0e9a35da1a7c56723ee1fa2033c06708190d2e192973e868f0044129434583b20aac33c40378f7a00da135c62904d507ee34c81fa867718544cd40998f820262194c7bf14110c5e24487fc808701ac021401d8bb60072186c5db09ed001e2fb8006860717c400342eb8be6001a0b5c16b000d05860b08006859313bc00342c18c02001a15fc603000d05760ae800682c7058c003416982d2001a15dc5ef000d0ae62748006856f18fc00342b38c76001a155c5ff000d0a262fe80068503)) (q (ReplayFast.packedGroup 6 0x54e475858902a645ea1b8c14d0fed0c2638f8390849b2fb45a4828b198e31046748e9528520dc4415824d0dc21b7436d830904c90a2e5f68b4919d20a2a211c7d31b06261c4c28bed288a331c2b396ad2b55107e97f8aae882f05a415b82ea882718b429485de881b107c7dd841a859f37f401e885f28521a2c34482ce8817141c6e741f58aca07d2203c2b70029101631981131bb9069e04581a684a323243b388d526b101a60348250880307345e443fd810240421f6cb090e162b4a1f2cce506050f8e13c800706eb0dd40b484c287bf1f4c1d1c98517da0e8c1d987f319590f561f894508797095437d43c98b4e4504003418d86f23a220c1c271031a060c1d485a6878f29ec4eb8a8887772a2456584b315f50ede53a8e5915790e7e3e4839f01e50ece94587f50c322bc21d5c6ff16310ea6003906305d50e9e1648654874b101c00e42c98c2a186457d41ff859207fa1d1cc1d13ae2bc21cec0f907390a8e1518072873f0d941b0822502490e7623684ce85c718c4171439b8a0a186c419427787da09da13ec27d060501be00f8fc9173201bc18643958f8e1a9c35289e286ff09e43a1437582c60d8c7e4816a86c709ec352873c8697494459a845886931a8c74742e98d2e0ba414a97130605089e113825501810a4e34f878f05250c1639e8ba304f201ca174c27106a20df40d340c5818a02ca171c4850b710b3e089811103150a5e0ae82ea852b25cc045429384fa1cf210fc0a3144a26fc04580a90605081613e81ff85660c0a0fcc163000d06ce14082711301069e0b582ea833b02cc9458dfb0b6505e6314950a81c319c43d940c98c5234ea054c289055601ca052d41d2f850266052809900da03c413980a9012a020c19181050e9e1d340a28cb110fa5a4c45f908305d2038447240a5813201b40a680f104e602940548095019204143a38335033a05e414482ab258601cc11a906906ca016400580d1219e069c1e987c1141e06cc6b74179815202540bc8565016505e63a380c9014a02640ce833503fe05e40688365035608d40fc803883ff1d1c06480a501320674036814d04e602a41dc92c303fe0814810800b219d0816237850b08d20814707816a840b0cd403683b7000e071c3e2808b188608b49fd41ffa58615740368273051e0e8c102850b000e071c3e2808b056e0acc11681ff27f1081607890210a3a016400584d30d1a3d1c77841798e8e03240528099033a0cd403681a702f20ebc04f83b527b607f40fcc16302d601cc15c855d08d214720bcc1a70e8e029404c819d066a0a3c0bc9069204207e401c81e582c606be702816a82f30264036814d01e209cc0548095020a05e20d3c747014a0264036819d066a05340788273015202540828177046a0b8c834828f02f30164005868d1ff63bc4867832d065e26ac4d483d31242258c507858d0e4e241c40d84d9248505de16783191b55052e0708bf88133052c13980a9012a03c403e8567014a0e2c0828747029a026400587172042112c0bb8a0f1eba0f4c4ce8899124205e42c641778ee2226c392862f1c0d02660a682730e9e159c08287470132433c3fb805907a626ac4d49021141e24846fe88eb17ca112c43c858d001e09bc927409984e61d3c082814d219e1fdc1e989a9141e21e404c414b814a0a0c06440e7815a1632071c43f2229036e30982ea814b036c04182dd07d202a404a80f1033a1aac11088df1352039c0368567044223243a786ab07760fa40829299047e077c02c815b0d1a0934b20834b1176038407180a481cf09cc6588ef1117e10f206dc19d05ba0fa401e80a9012a032407881050e8e036c834805901ce1a3408d8c9f06fa1b543e287c70d36112c1df814900da205421285670526064442f8613123a235c40588070b1a0e4c0d3837482930efc139800b1a21036e119811b045a08d401e82dd0152025406480f10e8e039c34b902101b60ce41df8d7d011647bc0e597a3102a0d3c38a817681cf0fa402c815b0d1a5a8c6fe8567135601b4778827281b71d1c18240a9819203c408287470b0a036c05b819d02960d040a48697181e41a40ea835118425404116811b067202240b880f3015206b49ba864501664b0c0308865021e0b7401e804901ce0fa42f341498296067406d80b701921d1c02c8149064200f40b6811b03ca08d4116931f01e652f403081af016507960b6813925860f641ed860508e63f3450e8348829303c402c868d02961d1c064819d0e9a1d3c06d80b7020a081416e83bf07d2087c1b3823306a2081c1be806100a607940548149047e0a1c18e807302e202cc50788f125b505261f4868d1e06232446688d512b60e4c1c88719052a1bac24384830291087e1f480590236056c384824911922dfc46a941e840b016405b816d02361c24124828300b203c4139814d00162dfa0f2c3e9049a0a5c1c888d71bfa3c0a0a5c0f10e8e03240ce874d0e9e1aac0828083028a0c8c0f2827300da205414182dd07be0fa411088c902960294105906900b2056c781811b049a081410f820700e6224c0b886d082970b7408288bb11a60e4c1c8814b0e3a0a5c32288570321096e225902083cb0c8c3a786ab020a1d1c1f8887d2d261394658820b03ca37f483480591b4a2db40bc80e3843e224432240db833a07ac064c0f104b6016434680db04e6) (ReplayFast.packedGroup 6 0x1a5c033838681ef303c13882810b8218442d19069172203dc115413f84fa04fc041827300b202540598565138d04fe3d6827d1a7a27245538ab115520e343e98987130a26445fa8c2517da2f4441a922d11063a5409f83d11f020de40a140e98abe03a21e7cac508ca2a3213ec167006e09f41398145079e0e1404c800b1d921f9a1e7c03701060b74192822109ca26a41058b431922002a13ec167006e07ac13e8b1f156e2b741e7824a84fb059c01b94d10fa626145f6828104e232b46c0861317220bac13e81a6887f1c1c3828a8e870b0a0413884170d321d5c2618363089906e6308837d1721059e1c281670f5a34f40dc4439941e1f92214c3e1136a41ba1b4c2730042084e04c800b029a55fa0b3cd3d155901a615f82c100e500de01b814500d2004404c808300da02cc2b68167132e1fba034c069006e020c0a28273029a0c8c1b48cb10132061442f8eb5241e16ac0594069806e016403482730106012c191814d10fa139436d86b71bb21fda034c037028a09cc041804b020a10e436b814d0a1e0c8c43e9693196213944a78dfd0426003c1b4809901e2061435d92d728c6237c2148068887b02cc4918060887300dc13980830096041402c86850166053419189c7196215bc6fe8df92bda230221ac6a5061910c640e80b686d30da44f940ab8ef61a7c055442f9136346c41442d18ea60b421f1c27105020c0a01bc03709550b163a88e7081bf0b043ac83e2806f00dc07e801101bd00de217803708621bfc3e8898718a63094650955304c6066e37f87d1130a2fb44c6895b246a261cae1868518a630941638991106a10cc0cd83f52b8a0b1420644338dfe3bac14d443197fe00dc7248ab0858f1d4c3f382c70d7910be21780371c9e0a9a217c037256a528c558842f155105ee3e8898517da05ec775868e885f2adc3e8898d12b626145f68c7f1516261c6298a6313923c5cae28952883f0cbc1968844806f00dc1a3cd25068d0e3ea588cac86bb0c6c227425d850209c412e42ff87e6417217bc74700fa1a7c172c77b05f10a5e34f877b0e7e157c1eb87b505fe48ea01bc7d31c9e00da149cbd117da15b4314928b1876220c17b83fc829f33a444d8d1b0e49033e2af838e806f0b9455b8aaf083e0de40a7870b154a36dc01b874700fa0a4c0678bef06b90a4e34f877b0e7a09e414982710502157c230936f063a005403982b7052d053e55789c90fa2261c4c295c5184a2fb48f48cad0fee31040a7441f956e2f6c0c642e5955e2a2c8c5898517da261c612870d156e272420f837923d232b43fb8c412b8a053e3098e710ece00dc1388b4917da1b5c3a3807d0e921d4434f868f12d61ddc17292271ff20c1415f814e883f2abc545918b130a2fb40c68ab687af157c3d84167830a380201bc03702ce020c04a8021013206141eb891b00d90f5e0b38037070b051410dc27303425e220b3c0370fa6261c6128caf01fa2ab40dc8ab6806f086c0b380370096025404180590d0a055c658421b82ce0e120a5c3d70295059e10d8ae5006e2b9c20a8aa7083e2bb40088166883f1bfc4ea87cf130e26344c28c2512b62fb45a491a118fe309c6a489528437018c10d437582c63dec1ba425d8cf256dc175421b9a7a00dc5578ab7083e086c558425982ea1f3a10dc9c915520e343e790b1130e26344c28bf5184a256c5f68bd1245a220c4a987532c4e097201bc037012a02cc2b2808300960c8c49f8cb128c6139449091a30d12086c7fb8258806f018c01b43c5902a1e0c00885cb0abe0bf43dc87b10c820b6c6838676806f5d7c69e803683eb1f4c4c28bd117da220c09f4037955e14ec01b87d3130e26145e88b4917da272408f8ab700122aa41c6888303ea184c1e28e6915490f1655b877b0d3e1c4c36b85cb0abe0d141bc8f7b060a1fdc4508ff91ee508f63e98cb502eb00244c340df80fa232a01bc03700da03f4008828302ea0254030809905ba037c1e28b7282eb018c01b413b8e162b32031cd3d01f900de01b8083012a01841398eab016500de218842f086200dc4f2813b163100de218853b006e2a240b78175154100de2188cb50fa6261c4c28c25117a2d245e88f75234200dc06f8323197e08f40319006806f29ec67b8405006e22b2218c53b14e62aa41c6810f24961f4c23f898516920de437b823f06ed10be6828aec82772a045798565021e04ea215c6cb1a6a208a0b3c3cf02cd109642d894c87bb2b2c12fca75157a043c614417584be05d21dec6230ede33621c7c5bd09a109f6235913e81c7038c0fc408d811a29fa0a7c27d05d605a400a410797a22fb47d8941681770cac2b3814f020e035405d438da3b22a9a188c5671ef904460888ae8859b1c1456640638d5a018a148c335024a0e3a088c7d3132220d44c7882f130a2f444c388eb188e27540808adf17ca18542d0901513a6100464286550bbe044429184dd04de207c412883304ee050c215829110fe0c4416683bd02a10d363468424842b18642b38987130a263c10a8bf511d62fb4430882f069a161c2ef82f7230e109c52042bd8ef64e7a000c7c107ba00020a9c56717ea054a0f9cd2f15c5033e5568e17195902d608b8105016606841c682bd2ec242c405a89ab1352248465389631fee44643918721091a07cc0674425930e23b44c6895b130a0ca40188be50e35)))) (q (q (q (ReplayFast.packedGroup 6 0x39c6498ac70d1a108a049d0af0266024c00c89cd1b0604cc0a586990eae324c63983cf151a071c55c8985169a0b9c0cb8bed0f7e1f04196832f04ca1dd4674894681cf04cc4e68abb079e2a342b38987130a311c38381551ce22fd45f683d107a6461c6748e9502f61e8c193850710fe039c0a841338032052c09981a9163e27d45658aed1b060cac5a68aa119262c8c3e9868d06560efc4c389852b8a309446a8979169234fc1c885691fc6283c0f688dc835304cc0d48ac515ce089c58d8af51d621f4c67b84050ede1dc4ae2830718bd06a61138221044e06cc329813303c6074c0d4422782963acc111c0190eae1a641b183390f9616b4045422197ae07c65f68b49198e1b6c78195aa83df1e8c7ac81ee83c71f444c28bed131a256c4c38963184a2fd40d98653026606a4a2d94b91e1e1da43468d971de218cc6c5959d05e6204c1fc922d121e12b426f872083531f444c6898512b62fb4a5c945b0d1a365c7788c7f035106cea9380c3029606ccaef41b98d320be20d9c0190fa6261c4c28c2517da1f94a2687470ece1da4a37869919260be2099c01904e204cc14094bd0fa626145a483bb003204cc1388281297a052c0d987d3130a2d245f681e31926360c4e18cc71de25bbcad581b91509078e3e98987184a071cb0387d3130a2fb44c689010dde194c5468a7515722af478b8e95009212247878552826700640a58133163e2b2c5888d83065651cc5a68a8906ce2a82099c14b2bbe360c0f1813308e2378c3e9898517da3bc4a3741338032577c382813324c62f720f1cd830186052c3e8898517da1fdc3b381030dde56aa0ebcc8b13a9071e21f8ad70e222a6a0ded73305d5060600c827105020f8c13d827913de4c820a5c14b163e2b2c0c08b1882971aa40a589e9158a519c1df87d324263e044c289912b8a0b445f68835109a10620dcc7d31696530a0c6c0190b7a11d20a5c14b03031bfc377414b9b062b144e686ff02961f44af382e7130e26344c295c512b62fb4929829a82d300641178225263e0a8a0b3c3ab163d052e56289cd1596066c56141458682006207ed1551e4901fe1cb807e81c31d9c7c54063854a02a201bc417040a005200cc01901fa01b401b806301c21e0c34b902508fe035c059833b022d038603181450032004404c80f101fa0c8c03680590d1a02cc2b691cc81af20543c183cd0822201a019c783102a06042af803305fa35ea052c68d069e0fdc548408398f63e14039406380c60062033cb1b13da2bdc56c975d01de2a7202ac61506a500660a580670032020c059814d19e9006602a801900ce035c0528d3d06f24cba06bc11f0dae00dc355823d06222a9c56f8cb1064618a443e946307e222fc65681f120662232052c31101662aa453d975b15bd015601b801900ce059c0b480d700aa0bbc0708d3d04e501560ac8055014905a601b801902b2303c34b806702ce28fc2bb8607037203840a5c7ad04e50386070843d010503863e98985188e2fb4658818c814b03840eb80a481c3303c34b8a270b8202f40ec8c7b173e01cc11182d7144203cc0708b9082874a2c5a18abc814b023c0ac8055014a4a4413340a58b821a5c5cf80a5037a078a076c8590165029634b906901da4c0a00cc067003201640418273016615b44e3401980ce006469e80a48033019c0b380370d5612840f583111a7a2adc5588aa7155218a467b932f18f20e841f983f5003104fe1e8897681ef092c56e40ed8c0e2e7a071cac50e0a2ae200cd0b1091a0062052cab715622a945548b5d1039024e55e95ab1729019e0b38037027e024c0418273014a019c21e40a58126020c16e8221119209cc0528061298602ca052c093006e059c09f8083014a065416e82211352237c19282730ca6047c07b80b3012a15940a583eb110e3ec40718b42814b024c05282dc81c749cc295882c814b04fc5138093010608844648273006e24d481c4093806e04fc34b816729a2019c04982b702d2038c0768417037e0a0405240e382d20adc04880370abe1f4c4c38c2501460a2415580a90fd231ec1dc8cb3011606fc0718051052e2e1427c40e3863a08c423097a4814705a415b8697082e071c04584451e462e843ab8227052d024e0338a2701c603b40518281055602a40f38c7b01260c6400a40ed811609c4685827c8147038c0298a270d2e050c00a80ed045610a405182eb0606058c31b422b84ae5e120a1c6970ab20acc11582eb181e058c510807281c7289c34b855f02860ba4071414383d20e32071c55f144e1a5c0718051170a3c8c2148a2100e6058c0fc814305d5038e0ac8a27052a005418596e30eae31ec3b080e2852b4d2c15981ff04aa069a033c69701ee019c04782b702d20cf413e8417037e029615580a484fb0a5413e433d83ae05a415b80910abe172c41b83450cf20cf463d8289015205dc23084f9037e088c045406781ee289c03381e7012600541c68387055602a463d831986321ecc33887b4871b2e4c0454387944e1a5c00a822b01470e1c05181f8870f1a5c63d8663089d024e049827c85d32884054417785b205da13ec6970f2908ae34b82eb0606058c05241e7944e0a540f3801504ae0c2c2548c7b22d20aac0fc41e78ab20acc11581e7015108ae17482eb02c631ea033c55f0b9620dc0334143856613e2033c69703d2) (ReplayFast.packedGroup 6 0x27405d96570c264c0a0aec0190f920aac0ec80f503260d9415d91cb172d007e00c806d0066036c22b87d1130e039c0498c25020e04ac3a38f7b0fce360c1dc82ab0eb626145a488d5003e0eec09280bb1e0a184c0de401f80323dec155820518b21a7c0ec80f50326051c0ae801f04f62fc45cb844906060d94147847f0c260c841cc818682bb3dec0ae80150ef6126452981608257024c06d80330ef61a7c39e873f22d2090437e410780da03de06182f70fc9039e00c803301b6115c3e8898516922fb4036827101ce0a040c094bd0c2632b41dd40db81261dec036869f006605bc07b87d3130a2fb46568613043d033e3bd869f043d02ee3ea81071309029e19583fb244e100c45040338126029c2af80bb00221e0c40a803305fa0f5c3dc83c50c8204ac16d8875081206c468381728177393400c809303320a7406780a7052e074c09287d3130e036c05d8133a042112c0f140bb984a01f469f80ba81b7006404980cf03a61f4c4c28b4917da06640928051014e0a5c2af813307761a5c79181e9170a3ca465680730152022c0b080da83a7024c0538199052e033c0e9813303d3006434b950083a7006405385cb0126066414b80cf0abe04cc34b8f23204241a441b8073089608b40e981e386221f4c4c38bf5184a161cb0241d38152022c0dbc161075104ce03e8f811e1204cca9841999c9a06620d4c0190abe172c0f0837b009e47ec26885190ec9066600c809303aa0664be2417b8032157c2e5837b009e24ec8c48299092605ec0758b3c8333029c2af809301cb118418e877b0d3e1cfc52189f2819f0064053855f012605642de8c2f067206640d480e523c206dc0288125019e11b4b1f8764836f00640db82df05c23dba0dbc019263e0e7403940e58032024c05381990352056403e855f0b7a30bc19c8d8301c6014409280cf01ca1f2c2ca8d8f073d038e2af815903661ed43b380e28367006407c855f0b7a30bc19c9719263e0c7c685818c821b00642af85bd185e0ce4138828117fa0634a5e859f021a08a4092825d08da04e495f82b705b239020d4c1a9052e00643bd869f0abe16f461787591ef62ff44f981e9061a4d720d4c0190b7a09c45fe8f7b052d066600c8093014e157c2de8c2f067205646c180a1029605a45ed83c703321d9c0d4931f045e0c743da82d525f222d45b5808883530d240c6419980fa360c663949115962bec591832b0d0e15b44fb8e7a82f7289c9b6801482d300642af85bd185e0ce40508271050209742d18bfd031a0adc45a8169021a09545138209063a0b54227414b8032157c2de8c2f06721dec1a4818d01124c7cb8c92f908c104ce3e9898717ea075c4c28c251a7e2fb455d8abd15863c5c8f4842481c739c4abf81d0817700645638a8d15861c3470540a78032024c05380111b6e1d1c08e807c814f00640498d83014e1f4c4c3898513222fd46128bed106a075c3f280e30e8e03dc34b81d52042540479180bb089601cc8e894bb02e231041df8a0f14ce10ba07bc7d3130e30943f28747130a2fb40718991106a360c061809328b21dec3d9830f1fb5029e04981590fa6261c4c28c2517da038c15480190fa626145f680e3131e31445a4809302b2360c073814102de277c0128c67014d039e3e9898517da038c4c38c250186024c17b8d3e81c70e3c56540bb8ef60f843ab8de304821bec25a81b6814f1f4c4c28b4917da261c6128afb15e22bcc4c1961107fe49448a783fb244e1afc1c040a58faa261c4c288ed16922f441a1402d803211c407c85c5224216a40798a1d005a06aa049c093002201b405380a50176038c0738c151385039e3828a7715b22b3c346856d2ea102ee049806d014a039c07b81eb062212843558011026627a45628b1b15062b9c57a80bb0fa504ce03687d3130e309461887d3130e23ac6128bf506222b1c55e8abb0d1a2f947ae8c790b121fa401887e50a0e04ca073c0a5012601b43e98987130a30945e88c3102f5029605380f70126004403687d3130e3094b0387e50e8e029461880e2814b00640f083570e0e2a3454e83bf06560292053c093002201b405380e70faa26145a489c30dde2b1c346814a81cf024c00880a7033203dc03681eb0faa26145a489c30dde039a0ccc09300da1f444c3898f184a3144b0380250dde1f444c38c25158e2b0455e87e5066e1a340cc4133859609b2053c0f70126004405381b300ce06a4049806d0d1a1f544c28b49293a04cca9741b3803208cc1bd82a1173e327c6b08e1c826f4cd400c40a7803203dc049801103c204dc0f580a703531bbc56240a7812601b418887d501ce261c4c28b49014e5b7a09bc01901ee0784049801100da1f444c3898d130a3094475895b16922f44b038137293a1fa43f2856d0c2a274c78489790bbe0db438b93e68177043c1958987130a2f9447680bb209e2d24101882323261a42073c98717ea075c18880e71579065e542805514f505ee1db8ac081ef024c00880f682972af455c81338ada0d6207bc07d016203dc37f92f7158903de97b8ac281cf26145e88ac7157622ac1a64093803204cc0a58093163e2b2c1df8d8306562d345508c9316461a341a78aed06ce2a249798b1103d603da049d5df1b0604cc04980e702f613543e881f12ef105ee1df871306561fa4126899681cf00640a581330126)) (q (ReplayFast.packedGroup 6 0xa94a008dab043204642238fe081c7006404f85c101f206c204fc019050209c4a5e401f800e006c08f8193013e007c4fa81d10379007e00f813d1b6d027e00c801b0326001c2e5800d01f2038c95a82a7013e261c4c689f516322a8458f8c53184a228c4ad868514c6380c13080570a6225c40b286051a9e50bc3bc820b2405059600c80f9073a16a4a17844b0cd5038e00c80f90036001c2af85cb001a0cd40d98c2f037e4c7c30292f9285e0a5c3da87bb045201f451386730cc2038c0b292c707ce07020dfc01901f2172c19a839d092e4b0ca1791cb1761027e00c800d066a0a9c4c38985184a2fb40d8931f0c0e181412983d9054a0ebc6d5809f076a4f6c7f0801d061906c66f7883e803f4ad400f41938032001c00687d3130e330c1ba8037051202a496182a5050900fe0aa825307720dd401f803780320cd401b413d8e8e0a5c03e406395221c34572403786ea061c01b403f80c60a12003c01b023e030c0df8457000e00fc738812f0e8e01f40c98aec807f006400d81bf0186003419a8d3907723dbc8e583af1b5623f49ed9572800f006c0df8457000e1f3c4c3898d131e314c5fa8c25114620bc01f81750362108201fc11f163200fc55040078032003400d81bf08ae03e413887cf130e26146298c2517da074c09e844b22820c0c003861306ea32b47dc41d380320afc160825300e60dd410641bf8036047c00684a1037e27d458c81d1154208045888987131a263c1628c5317ea309447588a3105e00fc0118afb059247a41d3856d0802177c29081f6807f2c4416289f515da1f948f481551eba0b44347883b122600fc35c820f1082396a0dfc3df037d07261e9829a837f030c00d817505ee36da0bad2b50a7604ce006818702b904760998a928047006407c82710b8a4b4c2d282bf0582118c039942f045205ac106401b8032008c08f800d066a006c0508175023a27d458c8add15da1c2c12c411d8032003419a80a1023e06fc08e85670fa6349c4c38027001106fe08f87cf130a2fb40978019001a0cd4050819987e2275c56f41758032003419a801b0142008c08f819902ea27d40dec25915d9066600c855f0b96013c268844b02c2003419a80a102e6300c89b41758032003419a80a102c2007e08f87cf130e26344c28c53184a256c5f68ca100122b945738ce923d210ca00dc01900460dec08f800d066a006c00f8b1915ba1c2c0aa812f0772478c576401f8036008c0ba819907da047400f8db68333006c01181750186047c73880b1025e1d1c0c9c0ab033105d600c837b001a0cd46da91e280370064011811f0282064c4fa8aed02ea006a0c9c11f03260f0c4f0899515e105a61e18b0882771bfc1e18b0a825f159c0b440238046003403c853a823b04ec572407980320cd4afb8375030e02a401bc08b000e00dc13c812e8047047c01180790376045458c8add00361c2c4c3946b02aa05bc1e9811c837714ec0d8c0c3001a061c0ae81dd0fa63944055418780320dd40c3415d80321f3c4c28bed001a0dd419a808b04220a14b218c3f07ce310c20787f7037e06ec3b3815c80f300641bd800d066a04a48f183b92586037c03c419983ba1f3c4c38c53194226145f6898d12b630945728acd15c6105457391e924a234cc7b8923512a6229409840238032003408f84a1028206644fa8b1915da2c4400d8987130a263c5fa8c25169220bc3f28f5d23d21fa4129875105a21b2c1dc837510d2244c0008c3f004648841f381c90aca15ac82b4199818614ec0bdc019001a0dd40c38019001a0dd419a808b02f60a14b218c3f1886103c0df81bb0e72057639d827b0e66057418241938032050457190d71b61061e1568c890d4e4b0c3ac837e82f7006400683b92586156c00683750eb209e43d881bf0ece184c69d403188b6314c1248685109e3c340188483005105ce57386ff15c905a672d802b04b1058600c8f8f02f63dec0d4415d906200620a1c613068904ce1348a9682470acc203411d828a314c6508c2517ea2c7c58c811515da1a1416380310b1e56f4091410d8aae1dfc3da409382d2043200fc5670c321f4c4b38214801b024c00f800d020f36dc019c0190e8e075408e881505f500363e98987184a1f94049801f001a00cc3a38132806736dc00c801f006600340498e0f014e07a434b874703aa4084a0e809d01521f4c4c3898511aa2fb45a48d83020e27d45658b23060e0efc3a6832b1b3e0e4c0958c25229d04ae3cc977e820f022c1f2409d818637d42b0407780322fdc1198a5908d603ec083400d9b6e0064049801f181e07a403980fb02e20034019874703aa41a41a8822d067203cc6c187d3130e26144c788d517da2d245e88c5102564dd40d683bb013a00941ee83b9028601dc61284388257030c2b0410786723cf2006c01904e2024c00f81e9014e303c03980fb057e169c23587d3130e30940db822d0356003483440e78aca07d206dcacd0e222a4205dcaa10e222b72053c1e907c2290c15e401faf8a004400f80330176115ca5f80110066007c05d84570fa226143898d83014d02ee0088713012605bc6c18bd7014f024c36b8bed1692275c0538abc813b2f445a48bed01261b5c053825e803f006403680330126036c22b87d1130e26146128b4901ce041c09587471ef61f9c15583b9003e1f240ae83bb024a) (ReplayFast.packedGroup 6 0x78c0c98072807f080403482710791007e0d982710f95001e00680070506001c008806d0fe2047c3e9898717ea007c0eb800902222b8a00fc00d0366007c01f800701f201540ef8a2b181e4a440f14055803e00b40068007002206cc01f87d300da019c0718af513d2015458540e3803e00b400681b3007e071c07189e1152e2bc40778ad281c7001c036800d002206cc00f803f0fa600b4033868d038e263c417898d12b6261c4758c250fca0cdc3f4874f077208b401c8147190a2a4c4ec818901c500661488018807300e400c416d82da0062118c395003108be13a80188083010400c422d9ede00620fdc1fb003108a6649801883b7076c00c41e183c200620d6c1ad0031089e71c801883fb07f400c422594aa00620c7c18f003106ae0d580188283050400c400380060062050c0a100310016002801884430a3400c41298252006210fc5270031087652c80188113022400c40eb81d6006210cc339003108566108018841f383c00c420d850a00620eac1d5003108261b98018840b2eec00c4203a5f20062100c20d003107e67c7801883eb382c00c41f3abee00620f8d559003107bea9d801883db503400c41e5a97a00620f1d42f003104e609c801883b34b0c00c41d3a56600620e4d2c50031070661f801881f703ec00c40f981f200620dfc35f003105160a2821c837b0d9400c41b986c200620d9c335003106c61ec8018835f0f6c00c41a586b600620c9c235003105fe116801882cb08cc00c4137844a006208cc37b0031038e9da8e030ed60e6a021c07d04fd007e1a380078032003419a8007007e047c00f804313ea02ec5508add0fa20464071825915da2bec18b8177163d038e00c81190086007c003800d013e038c58f81e91c1e03d2071c019001a0cd4003803f003e010c05d87d115ba2a844fa80e2823300640068335000e00fc00f804301761f444c38c25023204be34b81e91db6027208cc019003e010c56e800d066a001c01f80bb0fa22a844fa8b1f01c70c5c57d40438032007c0068335000e00fc08f8043038e07a408c81771c1e1f4c4c3898517ea2fb40eb80e301eb03d4054808b204200dc0f283a882330064003800d066a00fc00f8043038e1a5c0f4813680870034003811f008604640b287d1130a2fb40bb812f033105de00c86972a020cd407c8c0f258606b20b2c019000e046434b9501003e003419a803f026f393404e41198032010c00f800d066a001c01f87d1131a26144ad8bed0232025c0338cad0c52547a04bc019066a1a6404b8f2d118d04663e8898516922fb44c6895b023227545488acd15ce0fc46748e9504924d4c5b687bf065e05fa08cc11f025d010e00c801f001a0cd4003803f00861a5ca8080f520d2408404e822d013e02a4045941d006e0ea40fc81ae81eb00643ab8c7b07b6058c07a81ab235d010e00c801f001a0cd4003803f023e0464329809f0f9e261c4c28bf5184a2fb40eb811300ce010c778944515ea101409b4113822600620afcaf5026e159444140438f9e261c5fa81d7184a26141fa8043026f2fb457a8ae71636159461d82ec80870fd41f987cf130e2fd40eb8991106a26344ad8c25130a04dc7ae8043159e5bbc57b8cd9048e18d209bcacd15be5b9c9f28c9c82330064003800d0f9e26141ea8113830e022c71c407b8eae06e201fc01906f608cc1508136803f0064003811f001a0784016801f0b96157c01f811900f62a845768b1f0e0e04ba03dc019001a001c00f85cb0abe046401f802d03c21aac03d8112823300640f0869703d220dc79192c300e603d40d5815f02321decaac411980321a5c79192c303d202b4aac407b823e04541f8807b0fa502b600c87570d32459c146910280f705142b3800d0716261c4c28c4717ea30944758bed00f61f943f48f5d19d20b2c056411595221c1c5734113807e001c016811f0fa2261c4c28bf517da075c071c009033102b6620894d12ee0c9c28385010b1a493c056829e807f006400f800d000e00b40f0801b007e2bec0808b1f13ea2a84576870708ca06943b3822316460d341f7811305cd00fe00c8007003e157c2e581e1007e1f4a00dc69703d2006c043c0a9006d010e42d81ef01cd00fe00c8991106a26145f6800d000e0cd41f88cad0fee184c3b3834518f61ed4187817708320ee44bf401f800e0034016811f003e00fc4fa808715d900fe0068007003e00b408f87d3130e26145fa8bed03ae00240f94031952e1c1c585401f8032030c0f08335003e1d5c34c818706ea031c17c808b01d62924261401f8032030c0f0833500361f1434d869d08fa05ac1068e872ab24b1c9618ca904760daa00dc0191e465404961807302c603d40d59558800f006c08f800d000e007c22b87d1130e314c5fa8c2501c600fc4fa8b1915422b7408a8aed1f723d7412c961b006e00c41558b1f1ef61a7c3bd8304807f0064071801b003e115c3e8898517da26344ad8987184a001c08f800d007e0554738825307721d1c16581190d3e1dec0218c3f07ce275c0978ade8233047c0b28c53194204620b2c12f15c9046608f812f15ce33a40e4403f8032115c3e88987184a00fc00640e38032006c00f84570fa226145f68987184a314c003800d01f2170408c94bd0b52038c079844b228210ec9468a4f1f71046600c8335263e094c1ec92f92e32))) (q (q (ReplayFast.packedGroup 6 0x20a421c401d80560034000808704220034000801f000e0494038806d036608bc09c80fb02fe007401c83a5017d007603681b3075e0ec415880bf011e0072015c011003f01dc0158035000e1f444c78c510002007c012898517da261c6128bf50d563bac03f8aed1ce244dc3a3825a80ff01fc0408ae880ff053c21c402b80561f444c3807715da007c0008a1315f501de0008077003d00ae00f8001006a01dc00080070fa2263c62880250dae264441a898517a22d245f68987184a00ac329807d05fe025c78b80af1eba216c03f40af800e29e41f88f45192a488c1bb87c10ece08fc7d04097800e29ec03d83f112bd01f60038a8515ee0fc4087807b0fee0ddc17a88a08057001c3e8898f18a200944c28bed130e309401582ff00fa2bc465686330c623d7403f407d8fa226145f682ff000e263c6288001004a261c612800d1ee20ef419b883300fa084400c407d8d2e05940ea8b9f0e8e05c410b87e680ef001c00681b3010e01a660781e9024a076403980fb037100d600387d1131e3144000801f004a26145e88987184a2fd4355871300fa2bec04b8eeb006a2bb43f48e7107a2102c4bb403595f6001c5448697001a06cc0ac807715ba049455080491cb2043c0388127006a034411780690eba076204bc001012e007a03ec001003e003403e83e104521dec1208de3015a072c37d407d80021f4400f8007130a2fb40068077024a01c434b800d0eae01f410e80fb00d1025e046800c80ef01dc3a381d4811b1a5c114875700d6030c17240818fd21f94198913680eb0b0415c8302803f1f444c88835131e31444c38bf50002001c00f85851916020403a8b1f15122c8c57d810100f60d3203ac7d1130e2fd46458585130a2f445f68c2500ea057c3e8898717ea322c4c28b4917da023457b83f1192a043c3fb83290dc20dda046c7d1130a2fb417f8987184a3d744c6895b0d1a3bc463f83f500fd020600f80070fa2261c6128bf5000200340d9804d022501fe4148a0f1ce101ee003800d036607141f7810b08360ee4068822e80eb001c5418d55150901363f483b9131608ba00fc7d1130a2fb403d808900f61f444c28bd1169226344ad8001000e0034043812500e201fc00f89f5163e2a245508b23276a09241c4953300ea107a00fc7d1130a2fb4000800d195a184c0268629263e007a03fcaf52dde551a00fc271003e360434d81a6809b1f444c28bed00fe01349e9407f800e0ecc03f8f11075901363e8898517da0234003898f18a200940068991106a20bc4c6895b130e258c612838b1d2a01345788b0d075a3c5c787868d1b2e56746bb808110261d3c457890f1ab102360038a83150a29ecbb08a7e80e301c40c981c881132bb41f89444809b3a540e7804c810f05940b6820718f603ec0f1407f95062a1477a8a7e80f71f444c388eb0002003411480970d321d5c114800d15da2b7c03f806b01862b8c070807a80ff2e542b686290ece43f42ef407d81863af4081405580aa169a03cc5671a6101ae04381b103660dd4157808680030d540004037a4861c82000c001016100ae5868cb715ed000600086d70e2600dc3e7898500d600ac576829315bd01ae03580010f9e261c612800d0d3e1dec5d1808701ed01ae00080370f9e26145f6871302de01ac015819880d70004099816e806f0034000869f0ef62e8c0038037024a01fc0038125001a06cc39e806b031e08e404484eb0391015e34f877b17464c7c2de818d053201ba021c69f001a001c172812500fd00de01480010e261b5c003826302de1f544c38985131e314c6128bed18a2019c1d1814b0526009456791e907e2015cae2828b11261efc196832f08b205142154029801a038c03c4001805200040088042805302c43898001000e01f401b831100521f3c0158987130a275453c8ae515ce2a4456f95c3019900a6003800115da2a8458c89f5163e2a2457d87ff1836462c342845d08aa037406a8987131a26140148c531146256c5e886bd24063f445e382d1106500de0068375011a00dc06f80a8811b000400382a7130e314c650898f105e26145e8898d12b6228c6128bf500fa02345768aa116322c7c5448b1115f6474460d8f5d0d0a123cbb495d3200e1154057884a81bf06c4152820c811b00040ba407f8eb2082203cc1b304e2037c1ba81d900f2083203ec001000e049400681b304fe05543a383b904623d6c6d58079a39604e201ac007011a2bc43148b10800314ec00880008057159c006838b0f9e055472d898707a60f440158bf5184a23ac02e87e50a0e017c3cc890f10fe493c213807e800302c4389807d04c600043ea898718a62fd46128ca100f2159c3f487e50596002402e91371eba03542838977006a0cb4910407995da2b940cd8ae68003003403e8263000e06cc1ba8079030e1f3c4c389851322314c5fa8c25169220d4650815d15da2c6458f8a89162247a434295bd1eba05540e786cb0da20ee400088b90762093c1f3840c814b0ee40df407d9ce201f400880ef00fa1c4c13180070fa2261c4c28c5317da2d245e88ca10222047c57d8a891cae043c2b686270c560294925832d065e04d208fc19b00cd044657a8293163d03be03e80e384e2003400381b300f207cc06f837503b201cc1d880fb057e3632034c1b3035a4c7c0ed40679bde2bca02ac2c1057e) (ReplayFast.packedGroup 6 0x40598273004618a402c804b005602546f380b7000e008400681b3023203a449d804f03f2172c0a68091046e10dc7bd8fc9195a02f408680eb1362070c18781ed106a191a015c001016609cc0118629001a01640258007000209cc02580370236247c000804b006e00ac05982730c5215b43b3803b007e4c7c0d8875b054a0834641814707ce178495c89d6807706cc07c8047263e18141018ba3054a00ec0f7404783ca03cc7ec93db00dd00ae000804b04e6046c19f80b3022e18a4098802a806f000405981b304e607cc01b80a1263e018401f928b135637f46fc9537016e063409b80c1029a08fc429403f8002011c059856d0ee61dd43f287e907a600fa023c001016618a44ce8997194e2fb4a83818d086100fe000800500c202cc1688951106500de0008005016618a42b68117025a42c4098802b07e61dd4bb290cf195626bc1e881f72e1900ae2b690b10c5204b40158d771256250c4d4903b2ed20c04914402b800a1d4c282868f008e2502011c0010166003402c804b04e6008c018800b0056046c19f80070c6618c401b88328057000402c82730046003401880f10132002c05980950aca00fc0308951216200dc0158832806f000404a856521620264078804b0d0a2424129899d133e24844b280371b9d00ae1f9802a807f000402c800d004600c404c80b300960254139800b20e602dc078803f0abe06cc08c80e91276013c2e58237035205341b880910566151421b8d010f6a26c405e81a7061e20d40e18137014a107201fc001016602542b28685016900c6000806b0041008e000800d04e600c40008273001a02cc01180611d9a045a011c0010096027c07c8023022e00fc05b837506dd01368c38773135626a46fc88eb08261b8a021c00507ea159c4548833133a265c168892111d203742c685df210e090a018c14d006100ee3a093db086900c6000805900d603c404c802b997a3bc2014c62922ad00360008005001a025413982dd07d60efc02c804b0d0a02cc2b2803d032200ec0ab89970c6618c446b89ab1a7e3d741c88cc705a20bc4419400d800209cc00680b30ada18a401d400d80020b7400f800d04e6455c3098180804f03e409480a10b8207949ba82190b4a0b4c112400d80020b7400f805900420034000805a804b26ac6fe815a803f00040a4400d800209cc08b800d0002018487782dc801b000400282dd04e6045c19983eb077e012c3428141016e1c041a580b30342319c2448cab230204c44d4860f0f821d4c09590da800f000413980f1001638a2002c0010209000e3b38cca8003009c0028107000600c40038027001a06cc3e9898717ea309402680030002007c05d80070062001401380430056194c3e9898f18a200944c88835130a2d245f68987184a00a436b800d00320ee403e8f5d0fce0bfc3a780e7012d010e00f8005004e1f4c4c38c25000604ba018c029003e036c00040038006009c00286971e4600340ec8029003e001c00c4003804e007c0014029804e007c0028007001a06cc0344027868e14ec00f800103a2001c013806300561f4c08e898f0e1a20bc9e58734804f007c0008457000a001c028800d0052015c0618042803f007c0028e4d03a9007e1a3853b004e001400f816f0e26001436b80070fa626141498bed033229ec788802b0061009e013853a80733c5c44d4027800a00340b7806b0376030c0bd401f803e009c01c853a804f007c013853a8073001436b80010e2605bc3e9898517da0a4c033870b159d00c61ef8b10804f00140b7814b07bd007e014853a803b06ccb2181c118860baa002c00d000a001c00f8011003a36d400c401d800e003400e81b3006a36d4117401f800a01b400f8567003a003400381b300f5007e006800500220074043800702ca06cc03c80770fa606f44c39733184a07046a987890aae1f943a3837d0f6a0c7479a4005803e0074355800100e2071c08a80050ace000c01887d31a4e34e44c38985004e0f4c5fa8c2517da01fa018c05d0001000e003800d0d3208843ab8f23018e0764039812500050016038801f003a02040068001022a071c00e81b30fa6261c5fa8c250fd21f941dc874700620154003800d03660344b99858f0072112c00240818226003203dc7d31a4e261c0688c25138a08ba03cc001059a2b9a03bc00d036206bc0414071803e00741148165001a06cc3e98987130a2fd46128bed01121fa41dc81bd0c72001202ec905163d01560d581bd02d6064c0f840318d36031a00fc01f003a0004003800d010e071c23881eb00621f4c4c78c51004a00d402082c91bc2065a020c27100a900d607d821f18f6085200fc01d000e00340d9821d035e03ec117401d868e000400e81730fa6261c612801f04a600ae00387d3131e31440128987184a2fd4000800d0e2601ac00491370fd21f9403c85070d6a04fa00fc7d3130e3094129801f00020774061817b027605a200fc167000100761a3853b0002077495a800d036607cc0148fad003a4c7c2af85bd031a1a9c15680411b5607640d78b5b08da1dfc24f84c6803b00043e98121130a1bfc5f680671631000600f801d000200cc738401d800e003400f802b003a01b400081b30faa261c4c6898f13222fd4612895b18a220d40128211045e0344b99805d03822b9c53c8ae91aa65d8c775807b0a3e)) (q (ReplayFast.packedGroup 6 0xddc2db800306e100b6ac494c28053000400a855f000e1d1c04c813d00d60392013c00523d23d741fc868e802f000400a806d04e6012c0058095000e1b5c0598565002e053401387130d3e1dec035802505ba046c014828f0e7e1d1c9ca91812332068c31882f107f900a600082dd077e00f44ff83910626235c46a82cf13523102013c001029a09cc011c09900450096000806d016609cc00386d70e2601ac16e803d077e00943a393951a7e46048cc81a3132e18c41fe88d305e20e42012c0070ef6033c1ae8122802f000400580b300da0054139800702c204f40a6801700470004002818501e202542b2804b04a655fc935899d0ee21dbc31986c71055007e000827300720dc200ec18505ba00f48fb82a8802f000400381610b96157c036827300d60a5c16e8f7b0286460200ac00100da002c01082530027265c4d08bed105e000408b82730166068470a821a801f0004002800b012a0124084870f0aca0b7401e83fb29864b6c46488cd113a314c5fa89011222586c017400b800e002c34b801501ae0004005800703d20054059800f0ada056401a82730c5237bc4d58dfd194e004c030937502ee005c06582dc801f002c00381e9002a4c7c6078073006a01b4138800f0b4e11ac10c818303590056003800b002a01b43c18033204a11fc00080b303422e347b540158002045c005800703d2056434b8273002a34bc4d48d770e8e075404e4015800e002c60781e900e600d413882bf0b4e11ac00781b7030606aa007c0070016003604680a6801700040068011030a01b40058061001e0a0c16e803d07d203fc059400f8002002c1c1800d8002002c0308273001a0534076400d8002007c00681b304e6002c030804b000e01ac078814d0166043c04980b700a6005408d812500921c3c0fa886f119223fc49589a9024e0ddc9a98d9505c63c5c0078245031500560008007012609c41408417144e01ac04c8015003a04dc1e594ed22d2150c181401d800205341388273004605ac00e4015800e0a0413881ff002a0c6c12b822b050e12a40d284370b4d008e13883b903b2483c3098075034d007e00082730016018408b8ecd01650036000800b00c20b7405994d70965002e0008005001601b400880f10132061400681b30506045c3f28997134623a441a801f0236031404d832f065a136c26e881f04ee0c5413783d3039a226200fc001022e1f944d0882f133a329c4a7804b0282081405b820b016606843608efd1ed50036000800b00da00440c28099007a0312005c00104e6002c04f80b31bde26a46128253001a002c04f80070ef600ea006c0010016027c13982dd005202ca005c0010186002c139800705ee0684935400b8002002c04f8027014202640c283210189002e000811904e6001c0a080c30016074c0a683b90342483c3a380ab0131002e00082dd077e38c4000827305ba0fac08b8c670165001e000800700da02cc2b6800b00b20044078868d01320a0c0c882dd132e34fa005c001000e004404c80f100da016408b800b0d5602cc0d0856d1aee24ac4a1903b016e003401680950fca31b47c9848f133a1374490817d1b9d003600081a1008a045a005c001000a001c036811700b20044078868d0132012c3f2899d133e26844908965105e1abc00580950ace347c05985411f261b1c48a400b800a00040038011013201b402c80f1022e1f944cf89650d5e2684417899711d226746fc8ca700961a3405981a101360314032903b09ae1374196832f00c202dc40f81410cb2046c38193b4800f000402c8273000e007c0068023012a009405986290016000400286530ace08a408d8031016e1c240bc84890f4e42c4495892f07ea0fcc16180088063001411486990e2618a42b386ab0abe3c8c11080ad00e61d9c0b880c9251638ac1e889a912ee23ac28085de804b00040118368801702640058e2a80470004006801f000e09cc02c80870236008c078809900161a3468b811703d6067405b40238002003400380870236007c13980590d321d5c63980b70e1202cc3148489004600943b380fc804b0004059869917464c7c0fd83e70369008e00082730c521a643ab8c73016e045c011903b0ece3b1a00fc00104e6007c0128031042500ae0ec81c102c65ccc0f78072804b000400f80b3000e0164043811b004a00ac07880990d1a00dc05b8e470b6500de2388035008100ae003801f04e2089a012c001000e007c139876700160e14011401f8002001c13982dd003e08a408d802b0ece00945a1402b80020b7400f8223000d008e0618102801b000416e801f000209cc16e83eb077e001c02c86990eae08a408d803d02b609241288d6e800f0004002827300b2012c34280b3004615b4314802b012a001c389800d02361c0caf3833f1a3a013401b89ab1352329c61288eb0fca3d748bd85df05a2017c419890f033e138424685ba806f00046f780b2801b0014000802b009602cc13980230c520254003802100b2379c05b855f001a0e2c342803701924a2c71583b907a20f4c4d589a90e8e1d443cc815711d64dbc43f917b028e02e40e08151032a103a01bc001009602cc13980230c5200ac04a80070e2615b4006838b00b21a143b387730eea00dc030895104d60ad43d188131eda21fc48786d902a634744d484e113ae31b43a98042806f) (q (ReplayFast.packedGroup 4 0x2c04a80b30aca0024002800703d202a4007820f0116003404c801101ea105c03081e7021e00640018d7480230004006809901e2053400580950166159413982dd007a0efc69f9199133a265c42f88d306110036003800d0009003e0008005000e07a400480a90016025405985650d2e3c8c039800f00c2043c008809900061f9c69f83b905ba058c01580a303e24f6c0fe401180120014003875704520a5a007c001000a001c0f486971e4601cc004855f04e6172c00d81e1068a0b7430991810e8e0a5c04c4009800200140058095000e008404c87e5133a329c0048783204a11fc05981a122310026000800b0042026400987e4800b00040058095001e159c00a800500220a0c00e400580020014007800b012a09cc0a680b31bde236c4d4810f00110056000800500160254007804b000e1b5c08b8021013206143f280151b6626744cb8273194e23a405981a1018a026c06983c12231005600080d90129003e000804b001601b41398015002e0184059814d003e02140118001016e02cc329806d04e601ac012800f0235007e00080050166005c030810f00da0534139800b000e02542b28951002a012c014802d05ba01ac078818525b60cbc1968003004e007c44d881b135653842169178800700040a68273133a265c6fe8ca717da) (ReplayFast.packedGroup 1 0x380050d2e002406b8001000a001c34b800b012a09cc0598565000618a4b8a40038002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h107 h116 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z832 65),Z3943,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),Z2360⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3467,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z4025,Z988,Z988⟩,Z1748,Z2487⟩,⟨⟨Z471,Z3656,Z471,Z471⟩,⟨(R u71 Z1148 71),Z4134,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨(R u70 Z664 70),Z3841,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u121 Z2109 121),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z3963,Z871,Z871⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2389⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4047,Z1035,Z1035⟩,Z1799,(R u121 Z2528 121)⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,⟨Z1216,Z4159,Z1216,Z1216⟩,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,Z2165,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),Z3983,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1681 65),Z2416⟩,⟨⟨(R u65 Z402 65),Z3568,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4082,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1838,(R Z2566 u58 58)⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,Z1269,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,Z1486,Z2262,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3412,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),Z4003,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1716,Z2464⟩,⟨⟨Z440,Z3616,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2613⟩,⟨⟨Z613,Z3801,Z613,Z613⟩,(R Z1318 u122 122),Z2059,(R u120 Z2791 120)⟩,⟨⟨(R Z791 u96 96),Z3923,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1530 u96 96) u126 126),(R (R Z2299 u46 46) u61 61),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3947,Z840,Z840⟩,(R (R Z1581 u91 91) u96 96),(R Z2376 u126 126)⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1001 u116 116),Z4031,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨Z478,Z3663,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4140,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨(R u70 Z673 70),Z3860,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3967,Z876,Z876⟩,(R u1 Z1649 1),Z2394⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨Z1043,(R Z4053 u107 107),Z1043,Z1043⟩,Z1812,Z2537⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3716,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1226 57),(R u7 Z1971 7),Z2727⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R Z2169 u122 122),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨(R u27 Z907 27),Z3991,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1687,(R Z2429 u107 107)⟩,⟨⟨(R u65 Z409 65),Z3574,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4087,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1847,Z2577⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,Z1286,Z2005,(R u62 Z2758 62)⟩,⟨⟨(R u32 Z749 32),Z3907,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 Z1491 62),Z2266,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z4009,Z958,Z958⟩,Z1725,Z2469⟩,⟨⟨Z447,Z3620,Z447,Z447⟩,⟨(R u7 Z1116 7),Z4118,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R Z2619 u59 59)⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,(R u27 Z1333 27),(R u57 Z2072 57),Z2817⟩,⟨⟨(R u1 Z800 1),Z3927,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2306,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3295 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3955,Z850,Z850⟩,(R u32 Z1589 32),(R Z2381 u126 126)⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1008,Z4037,Z1008,Z1008⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨(R u27 Z490 27),Z3689,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u32 Z1165 32),Z4146,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨(R u70 Z679 70),Z3864,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),Z2145,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3973,Z884,Z884⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨(R u1 Z377 1),Z3530,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1824 u44 44),Z2548⟩,⟨⟨Z568,Z3722,Z568,Z568⟩,(R u57 Z1234 57),(R u7 Z1977 7),Z2733⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R (R Z2191 u44 44) u59 59),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z921,(R Z3995 u107 107),Z921,Z921⟩,Z1698,(R Z2434 u107 107)⟩,⟨⟨Z421,Z3579,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1294 u58 58),(R Z2034 u56 56),(R u62 Z2770 62)⟩,⟨⟨Z761,Z3915,Z761,Z761⟩,(R u62 (R u32 Z1496 32) 62),(R Z2270 u107 107),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u28 28),Z4015,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1733,Z2475⟩,⟨⟨Z454,Z3633,Z454,Z454⟩,⟨(R u7 Z1126 7),(R Z4124 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,Z2639⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2080 57),Z2821⟩,⟨⟨(R u1 Z808 1),Z3933,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2323 u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3313 u96 96) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,(R Z3959 u107 107),Z860,Z860⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1794 u107 107),(R u121 Z2519 121)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3696,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u120 Z1193 120),Z4152,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1950 70),Z2704⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2156,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3979,Z894,Z894⟩,(R u65 Z1673 65),Z2408⟩,⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1829,Z2560⟩,⟨⟨Z573,Z3737,Z573,Z573⟩,(R u121 Z1252 121),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R (R Z2195 u44 44) u59 59),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3403,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3999,Z937,Z937⟩,Z1705,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z431,Z3596,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4108,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1864,Z2600⟩,⟨⟨Z607,Z3787,Z607,Z607⟩,Z1307,(R u120 Z2045 120),(R u120 Z2782 120)⟩,⟨⟨Z778,(R Z3919 u107 107),Z778,Z778⟩,Z1512,(R Z2274 u107 107),Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4021,Z980,Z980⟩,Z1743,Z2483⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,⟨(R u71 Z1139 71),(R Z4129 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1901 u69 69),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2096 121),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3939,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),(R Z2328 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3247,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z3944,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1553 27),Z2362⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z4026,Z994,Z994⟩,Z1749,Z2488⟩,⟨⟨Z472,Z3658,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R u70 Z667 70),Z3854,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1422 u91 91) u96 96),(R Z2112 u107 107),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z872,Z3964,Z872,Z872⟩,Z1640,Z2390⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4049,Z1037,Z1037⟩,Z1800,(R u121 Z2529 121)⟩,⟨⟨Z532,Z3712,Z532,Z532⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4161,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R Z2166 u122 122),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3984,Z902,Z902⟩,(R u65 Z1682 65),Z2418⟩,⟨⟨(R u65 Z403 65),Z3569,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4083,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1840,(R Z2567 u58 58)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,Z1274,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1487,Z2263,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3413,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1721,Z2466⟩,⟨⟨Z442,Z3617,Z442,Z442⟩,⟨Z1105,Z4115,Z1105,Z1105⟩,(R Z1876 u5 5),(R Z2615 u59 59)⟩,⟨⟨Z616,Z3803,Z616,Z616⟩,(R Z1319 u122 122),Z2064,(R u120 Z2792 120)⟩,⟨⟨Z792,Z3924,Z792,Z792⟩,(R (R Z1531 u96 96) u126 126),(R (R Z2301 u46 46) u61 61),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3260 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3948,Z845,Z845⟩,(R (R Z1582 u91 91) u96 96),(R Z2378 u126 126)⟩,⟨⟨(R u71 Z309 71),Z3483,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1002 u116 116),Z4032,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1757,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z480 27),Z3665,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z4141,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨(R u70 Z674 70),Z3861,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R (R Z2141 u44 44) u58 58),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3968,Z878,Z878⟩,(R u1 Z1650 1),Z2395⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4054,Z1045,Z1045⟩,(R Z1820 u44 44),Z2541⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3718,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1973 7),Z2729⟩,⟨⟨Z709,Z3883,Z709,Z709⟩,Z1471,Z2183,(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z911,Z3992,Z911,Z911⟩,Z1693,(R Z2430 u107 107)⟩,⟨⟨(R u65 Z411 65),Z3575,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1848 u116 116),Z2586⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,(R (R Z1291 u28 28) u58 58),Z2011,Z2760⟩,⟨⟨(R u32 Z751 32),Z3908,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),Z2267,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u28 28),Z4010,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1727,Z2472⟩,⟨⟨Z450,Z3623,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R Z2620 u59 59)⟩,⟨⟨Z625,Z3818,Z625,Z625⟩,(R u27 Z1334 27),(R u57 Z2074 57),Z2818⟩,⟨⟨(R u1 Z802 1),Z3928,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1538 32),Z2311,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3956,Z854,Z854⟩,(R u32 Z1590 32),Z2382⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,(R Z4038 u107 107),Z1013,Z1013⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨(R u27 Z493 27),Z3690,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1168 32),Z4147,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z682,Z3866,Z682,Z682⟩,(R Z1451 u61 61),Z2147,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3974,Z886,Z886⟩,(R u1 Z1659 1),Z2401⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1825 u44 44),Z2551⟩,⟨⟨Z569,Z3724,Z569,Z569⟩,(R u57 Z1235 57),(R u7 Z1978 7),Z2736⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R Z2192 u44 44),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨Z925,(R Z3996 u107 107),Z925,Z925⟩,Z1699,Z2435⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3782,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1295 u28 28) u58 58),(R Z2035 u56 56),(R u62 Z2771 62)⟩,⟨⟨Z766,Z3916,Z766,Z766⟩,(R u62 (R u32 Z1497 32) 62),(R Z2271 u107 107),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u28 28),Z4016,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1736,Z2477⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u7 Z1127 7),(R Z4125 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2081 57),Z2823⟩,⟨⟨(R u1 Z809 1),Z3934,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1543 32),(R Z2325 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,(R Z3960 u107 107),Z863,Z863⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4042,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1796 u107 107),(R u121 Z2522 121)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3701,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u120 Z1196 120),Z4153,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1951 70),Z2706⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,Z2158,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3980,Z896,Z896⟩,(R u65 Z1675 65),Z2410⟩,⟨⟨Z391,Z3563,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1830,(R Z2562 u58 58)⟩,⟨⟨Z574,Z3739,Z574,Z574⟩,(R u121 Z1260 121),(R u71 Z1994 71),Z2745⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),(R Z2196 u59 59),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3405,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u91 91),Z4000,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1707,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4110,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2601⟩,⟨⟨Z609,Z3789,Z609,Z609⟩,Z1309,(R u120 Z2049 120),(R u120 Z2783 120)⟩,⟨⟨(R Z786 u96 96),(R Z3920 u107 107),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2276,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z982,(R Z4022 u107 107),Z982,Z982⟩,Z1744,Z2484⟩,⟨⟨Z466,Z3651,Z466,Z466⟩,⟨(R u71 Z1142 71),(R Z4131 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R u121 Z2098 121),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z826 65),Z3940,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1547 27),Z2356,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3257,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2366⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z999 u116 116),Z4027,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3660,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2655⟩,⟨⟨(R u70 Z668 70),Z3858,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1423 u91 91) u96 96),Z2117,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3965,Z873,Z873⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4051,Z1039,Z1039⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3713,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1223 57),Z4166,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R Z2167 u122 122),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z903 27),Z3987,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1843,Z2573⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,Z1275,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3905,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 Z1488 62),Z2264,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z4005,Z952,Z952⟩,Z1722,Z2467⟩,⟨⟨Z443,Z3618,Z443,Z443⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨Z618,Z3806,Z618,Z618⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1533 u96 96) u126 126),(R Z2302 u61 61),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3261 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3951,Z847,Z847⟩,(R (R Z1583 u91 91) u96 96),(R Z2379 u126 126)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1003 u116 116),Z4034,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1760,(R u57 Z2499 57)⟩,⟨⟨Z481,Z3666,Z481,Z481⟩,⟨Z1158,Z4142,Z1158,Z1158⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨(R u70 Z676 70),Z3862,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R (R Z2142 u46 46) u58 58),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3969,Z880,Z880⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4055,Z1048,Z1048⟩,(R Z1821 u44 44),Z2545⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1974 7),Z2730⟩,⟨⟨(R u71 Z714 71),Z3884,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1475,Z2185,(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨(R u27 Z913 27),Z3993,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1695,(R Z2431 u107 107)⟩,⟨⟨(R u65 Z412 65),Z3577,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1079,Z4102,Z1079,Z1079⟩,(R Z1849 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,(R (R Z1292 u28 28) u58 58),Z2016,(R u62 Z2761 62)⟩,⟨⟨(R u32 Z755 32),Z3911,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2268,Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u28 28),Z4013,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1730,Z2473⟩,⟨⟨Z451,Z3629,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,Z2632⟩,⟨⟨(R Z627 u69 69),Z3821,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u57 Z2076 57),Z2819⟩,⟨⟨(R u1 Z804 1),Z3929,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2317,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3298 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3957,Z856,Z856⟩,(R u32 Z1595 32),Z2383⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4039,Z1019,Z1019⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z496,Z3691,Z496,Z496⟩,⟨(R u32 Z1174 32),Z4148,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1947 70),Z2701⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,(R Z1452 u61 61),Z2152,Z2847⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z889,Z3977,Z889,Z889⟩,Z1661,Z2404⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1826,Z2553⟩,⟨⟨Z570,Z3733,Z570,Z570⟩,(R u121 Z1249 121),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z928,Z3997,Z928,Z928⟩,Z1701,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1857,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3784,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1297,Z2042,(R Z2776 u56 56)⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,(R u62 Z1499 62),(R Z2272 u107 107),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z4018,Z978,Z978⟩,Z1741,Z2479⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4126 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2083 57),Z2824⟩,⟨⟨Z814,Z3937,Z814,Z814⟩,(R u32 Z1544 32),(R Z2326 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3961,Z866,Z866⟩,(R (R u32 Z1611 32) u64 64),Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,(R Z1797 u107 107),(R u121 Z2523 121)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3707,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u120 Z1202 120),Z4155,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1952,Z2707⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2161,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3981,Z897,Z897⟩,(R u65 Z1676 65),Z2411⟩,⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),(R Z4080 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1834,(R Z2563 u58 58)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R u121 Z1261 121),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),Z2260,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3408,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z4001,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1710,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z434,Z3614,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4112,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2607⟩,⟨⟨Z610,Z3791,Z610,Z610⟩,Z1312,(R u120 Z2051 120),Z2785⟩,⟨⟨(R Z789 u96 96),Z3921,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),Z2289,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,Z4023,Z983,Z983⟩,Z1745,Z2485⟩,⟨⟨Z468,Z3652,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4132,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u121 Z2100 121),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z828 65),Z3941,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,Z2357,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3258 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3946,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2368⟩,⟨⟨(R u71 Z303 71),Z3471,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1000 u116 116),Z4029,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z477 27),Z3661,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨(R u70 Z670 70),Z3859,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3966,Z875,Z875⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4052,Z1041,Z1041⟩,Z1806,(R u121 Z2532 121)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3715,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R Z2168 u122 122),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z905,Z3988,Z905,Z905⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨(R u65 Z408 65),Z3572,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4085,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1846 u116 116),Z2574⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,Z1277,(R u71 Z2004 71),Z2753⟩,⟨⟨Z746,Z3906,Z746,Z746⟩,(R u62 Z1490 62),Z2265,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z4006,Z955,Z955⟩,Z1724,Z2468⟩,⟨⟨Z446,Z3619,Z446,Z446⟩,⟨(R u7 Z1113 7),Z4117,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,(R Z2618 u59 59)⟩,⟨⟨Z619,Z3816,Z619,Z619⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2304,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3263 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3952,Z849,Z849⟩,(R (R Z1585 u91 91) u96 96),(R Z2380 u126 126)⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨(R u27 Z484 27),Z3670,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨(R u70 Z677 70),Z3863,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3970,Z882,Z882⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1823 u44 44),Z2547⟩,⟨⟨Z563,Z3721,Z563,Z563⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1976 7),Z2732⟩,⟨⟨(R u71 Z717 71),Z3885,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2188,(R u120 Z2905 120)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨(R u27 Z916 27),Z3994,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1696,(R Z2433 u107 107)⟩,⟨⟨Z417,Z3578,Z417,Z417⟩,⟨(R u70 Z1086 70),(R Z4103 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R (R Z1293 u28 28) u58 58),Z2022,(R u62 Z2762 62)⟩,⟨⟨(R u32 Z758 32),Z3912,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u62 (R u32 Z1494 32) 62),Z2269,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u28 28),Z4014,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1731,Z2474⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,⟨(R u7 Z1122 7),(R Z4123 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,Z2633⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R u57 Z2078 57),Z2820⟩,⟨⟨(R u1 Z806 1),Z3930,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2320,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3307 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3958,Z858,Z858⟩,(R u32 Z1601 32),Z2384⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨Z1022,Z4040,Z1022,Z1022⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨Z501,Z3692,Z501,Z501⟩,⟨(R Z1186 u56 56),Z4150,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1949 70),Z2703⟩,⟨⟨(R u7 Z688 7),Z3873,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2154,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3978,Z892,Z892⟩,(R u65 Z1670 65),Z2406⟩,⟨⟨(R u1 Z383 1),Z3547,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4062,Z1057,Z1057⟩,Z1827,Z2554⟩,⟨⟨Z572,Z3735,Z572,Z572⟩,(R u121 Z1251 121),(R u71 Z1991 71),Z2739⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1704,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z428,Z3593,Z428,Z428⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1860,Z2594⟩,⟨⟨(R Z605 u5 5),Z3786,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1306,(R u120 Z2043 120),(R u120 Z2780 120)⟩,⟨⟨Z772,Z3918,Z772,Z772⟩,(R u62 Z1500 62),(R Z2273 u107 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4020,Z979,Z979⟩,Z1742,Z2482⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,⟨(R u7 Z1130 7),(R Z4127 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),(R Z2643 u116 116)⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2086,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),(R Z2327 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3962,Z868,Z868⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2388⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,(R Z1798 u107 107),(R u121 Z2525 121)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨(R Z1210 u96 96),Z4157,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1958,Z2713⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R Z2164 u122 122),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3355,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3982,Z898,Z898⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1836,(R Z2565 u58 58)⟩,⟨⟨Z576,Z3757,Z576,Z576⟩,(R Z1263 u91 91),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 (R u32 Z1485 32) 62),Z2261,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3410,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z4002,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1715,Z2462⟩,⟨⟨Z437,Z3615,Z437,Z437⟩,⟨(R u70 Z1102 70),(R Z4113 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2610⟩,⟨⟨Z612,Z3792,Z612,Z612⟩,(R Z1317 u122 122),(R u120 Z2054 120),Z2786⟩,⟨⟨(R Z790 u96 96),Z3922,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1529 u96 96) u126 126),(R (R Z2297 u46 46) u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z4024,Z985,Z985⟩,Z1746,Z2486⟩,⟨⟨Z469,Z3653,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4133,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2649⟩,⟨⟨(R u70 Z661 70),Z3840,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u121 Z2107 121),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2359,Z3245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
