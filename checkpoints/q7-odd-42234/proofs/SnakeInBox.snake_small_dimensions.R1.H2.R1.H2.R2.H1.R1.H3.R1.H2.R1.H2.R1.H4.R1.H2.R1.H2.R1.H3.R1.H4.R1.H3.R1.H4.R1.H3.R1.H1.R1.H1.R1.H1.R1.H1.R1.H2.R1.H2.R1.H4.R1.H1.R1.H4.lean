import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 125356808634426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1614019) (lf 61030076801067)) (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (lf 3288703013) (lf 5436448837) (lf 8523751535)) (node (node (lf 10671562903) (lf 10200743941) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782372) (lf 188022327394326) (lf 136904768684216)) (node (node (lf 2080595991) (lf 12080021521) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061863) (lf 119860995244116) (lf 31339370061863) (lf 31339370061863)) (lf 954875284410613892) (lf 1941613)) (node (node (lf 663569) (lf 3309933) (lf 663569) (lf 663569)) (lf 15906349229) (lf 7449747535) (lf 140203907735727)) (node (node (lf 119309428007063) (lf 15301640197) (lf 119309428007063) (lf 119309428007063)) (lf 12752191654) (lf 136354006220952) (lf 1720444884026638398)) (node (node (lf 8191210140627843104918) (lf 16107044881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 6778806339) (lf 3490073))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 131956025983066) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (lf 11745452199) (lf 5436465225) (lf 1657386792661942320)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 11511308765289616048152) (lf 8389353557) (lf 141304291852528)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 130307766132933) (lf 3211559))) (node (node (node (lf 630829) (lf 3473751) (lf 630829) (lf 630829)) (node (lf 10994736881380318609451) (lf 138555109113976) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 120410416455883) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 1761475) (lf 9445818463007429755056)) (node (node (lf 4093911069) (lf 15301640199) (lf 4093911069) (lf 4093911069)) (lf 33539064487979) (lf 6376087583) (lf 3547567)) (node (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (lf 4228325425) (lf 196819963920422) (lf 3522861)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 138550948364346) (lf 2751782947) (lf 2751782947)) (lf 46734143692867) (lf 13355938164705535279146)) (node (node (lf 1695889) (lf 3359079) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 7315497029) (lf 69826572574767)) (node (node (lf 14429708439) (lf 12080021509) (lf 14429708439) (lf 14429708439)) (lf 11363464596172608667668) (lf 14564384919) (lf 141304224653501)) (node (node (lf 6375596055) (lf 589841) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 1144036915530088654) (lf 3178773))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 136353669906516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1630279) (lf 62129722712109)) (node (node (lf 1712273) (lf 3408241) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 6375989319) (lf 1144046262788374702)) (node (node (lf 7969822186296669536392) (lf 16107044869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12752044182) (lf 6107521051) (lf 140203773386943)) (node (node (lf 2214846489) (lf 16912449553) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 811043) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 128658162139236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154308) (lf 110016824881924623227781164)) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 7583965261) (lf 141303419363561)) (node (node (lf 120407194820755) (lf 12080021511) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 696397) (lf 3195139)) (node (node (lf 6644129827) (lf 139648178307096) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 129757943210180) (lf 3375401))) (node (node (node (lf 1679505) (lf 3277149) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 129207314784459) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 981902380739608722) (lf 3080313)) (node (node (lf 499741) (lf 16107044871) (lf 499741) (lf 499741)) (lf 11584834534455804051498) (lf 8523604047) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 117659824472116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010416) (lf 136904835899561) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3326271) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 14630469704) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 131407546245291)) (node (node (lf 1433759) (lf 3506535) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 15906480331) (lf 69826438324303)) (node (node (lf 18143619768329) (lf 589829) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524836) (lf 999917878962077846) (lf 16980476092)) (node (node (lf 12819112095) (lf 14362001425) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 1144036915261587614) (lf 3162391))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 125358687682646) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834058006599) (lf 68726792478797)) (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 14966989007) (lf 1974385)) (node (node (lf 50031738724379) (lf 16912449541) (lf 50031738724379) (lf 50031738724379)) (lf 8120639541) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 270361) (lf 92369177608216) (lf 270361) (lf 270361)) (lf 851282596235411612) (lf 59930162520101) (lf 3359011))) (node (node (node (lf 684626317392527492) (lf 3391829) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 132507057873069)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 114912791199888) (lf 141303419347153)) (node (node (lf 981871590655615122) (lf 589831) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 1024029) (lf 3260675)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 1062977070777794724) (lf 3506473))) (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 981897982156300482) (lf 9298240007368015970476)) (node (node (lf 47830433718291) (lf 57349) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 14564368581) (lf 25233924152)) (node (node (lf 12684894365) (lf 16912449543) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 52232909938719) (lf 3244301)) (node (node (lf 125905424130211) (lf 131953475846196) (lf 125905424130211) (lf 125905424130211)) (lf 1441184869865881632) (lf 131957033566376) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 16643981384) (lf 783718705347707014) (lf 783718705347707014)) (lf 97926681079912863791333380) (lf 130857723322538)) (node (node (lf 1187857) (lf 3441003) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 1062963875027697860) (lf 140203907735787)) (node (node (lf 10330428900450345598984) (lf 14362001413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163456660) (lf 136903762026649) (lf 210015244632126)) (node (node (lf 14966579355) (lf 15301640209) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 663585) (lf 3375385))) (node (node (node (lf 188423) (lf 3424585) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 138552827412566) (lf 101716705222823) (lf 101716705222823)) (lf 5839052867) (lf 62129722662957)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 16040845519) (lf 62129722499121)) (node (node (lf 10404224882845128286226) (lf 139271) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 745549) (lf 141304358969585)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 1135011022027194524) (lf 1603340847750594596) (lf 3227941))) (node (node (node (lf 237573) (lf 3539285) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703085) (lf 1794261) (lf 9445818464107210014896)) (node (node (lf 2214830107) (lf 14362001415) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 1826911) (lf 3416479)) (node (node (lf 55528088969251) (lf 128654135607336) (lf 55528088969251) (lf 55528088969251)) (lf 17114325151) (lf 7449665575) (lf 3244331))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (lf 3288703019) (lf 5436448843) (lf 7584211051)) (node (node (lf 10256777027746147745798) (lf 139269) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 29140480991253) (lf 1761367) (lf 136904835801273)) (node (node (lf 2214846491) (lf 10200743953) (lf 2214846491) (lf 2214846491)) (lf 104466222637226) (lf 69825364418591) (lf 3162383)) (node (node (lf 99517413531813) (lf 12482838586) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 61030211084363) (lf 3506485))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 128655343566906) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630403) (lf 13355938164705535475786)) (node (node (lf 9961593105864873607174) (lf 3457381) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094042157) (lf 663629) (lf 7584211023)) (node (node (lf 14429659287) (lf 10201636888) (lf 14429659287) (lf 14429659287)) (lf 11363464596172608782356) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 4228112411) (lf 12080783412) (lf 4228112411) (lf 4228112411)) (lf 4094124085) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1089541) (lf 3424579) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 125358553464916) (lf 26940786663433) (lf 26940786663433)) (lf 1026932878448541828) (lf 62129722712165)) (node (node (lf 1187977) (lf 3342701) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5302214727) (lf 140203773485263)) (node (node (lf 6789122479188201341064) (lf 15301910628) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12752191638) (lf 1794139) (lf 141304358887647)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 6778806307) (lf 3522841))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 136354072559706) (lf 128104447385737) (lf 128104447385737)) (lf 40136939708425) (lf 110016382146554406048989228)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 7583965263) (lf 1657386792527724592)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 12416622761) (lf 6107602973) (lf 141304157634800)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 130307766132901) (lf 3227943))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 139654620758136) (lf 129204361732267) (lf 129204361732267)) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328720) (lf 1761427) (lf 811059)) (node (node (lf 270365) (lf 15301927012) (lf 270365) (lf 270365)) (lf 33539064422427) (lf 6376054863) (lf 3383707)) (node (node (lf 55528357437477) (lf 102266661453876) (lf 55528357437477) (lf 55528357437477)) (lf 4228325409) (lf 1612349146315407398) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 139650460008506) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 13355929156955920744490)) (node (node (lf 1302663) (lf 3408231) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 893005) (lf 8523735147)) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447589) (lf 122610110881943) (lf 17181941996)) (node (node (lf 6375858207) (lf 1187912) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 1004422578034032798) (lf 3195157))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 138552693194836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 43435608825923) (lf 68726792478821)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 7969822190145161576584) (lf 16107217008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 1558297154224209946) (lf 140754603065566)) (node (node (lf 270367) (lf 16912621692) (lf 270367) (lf 270367)) (lf 139100906021021) (lf 7181459523) (lf 3277083))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 131956697071716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 132507057873125)) (node (node (lf 46732801122323) (lf 3473785) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 7583965257) (lf 132507192074449)) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 1024085) (lf 3219847)) (node (node (lf 87650737709102135901454371) (lf 98967321215016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070832476190) (lf 129757943210148) (lf 3408169))) (node (node (node (lf 1286277) (lf 3342685) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 129206509461699) (lf 9298240007368016167116)) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 1744981) (lf 25233924152)) (node (node (lf 10537361557) (lf 16107233392) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 8523603999) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010400) (lf 136905372803241) (lf 3195187)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 15301640264) (lf 11342766243) (lf 11342766243)) (lf 55531042054213) (lf 130307900137643)) (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 14027432133) (lf 69826438324271)) (node (node (lf 18143619751945) (lf 1089608) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 136903762043093) (lf 2089087)) (node (node (lf 14966595743) (lf 14362484822) (lf 14966595743) (lf 14966595743)) (lf 4094074925) (lf 778321) (lf 3211543))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 128657222615126) (lf 101716168335525) (lf 101716168335525)) (lf 5302198343) (lf 68726792478765)) (node (node (lf 3422740499) (lf 3539313) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 16040730831) (lf 62129856946257)) (node (node (lf 32437673615379) (lf 16912523388) (lf 32437673615379) (lf 32437673615379)) (lf 31339638497305) (lf 14698504347) (lf 140203706269886)) (node (node (lf 88521290514576) (lf 98966247473176) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 55531981545509) (lf 3457315))) (node (node (node (lf 756683911430455428) (lf 3424597) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 25841543503907) (lf 131957099724906) (lf 25841543503907) (lf 25841543503907)) (lf 58829979623499) (lf 139104127639781)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 7583703087) (lf 131955422773392) (lf 141303419314385)) (node (node (lf 981886983818403986) (lf 1105992) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 8389304397) (lf 3293443)) (node (node (lf 93469629776035) (lf 117659019165736) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 7449894983) (lf 3522857))) (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 1053955576194228418) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 1105925) (lf 47830836387863) (lf 47830836387863)) (lf 31339638579221) (lf 14564368533) (lf 141303956185305)) (node (node (lf 12684861589) (lf 16912539772) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 69825364451407) (lf 3260685)) (node (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (lf 4765294659) (lf 136355080077480) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16912449608) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 1071986469458493610)) (node (node (lf 139273) (lf 3457387) (lf 139273) (lf 139273)) (lf 15906250925) (lf 1695823) (lf 132507192090831)) (node (node (lf 10330428900450345582600) (lf 14362386518) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819308711) (lf 136354006221012) (lf 210015244501054)) (node (node (lf 12819095703) (lf 15302008932) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 193520355377184) (lf 3408153))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 139652339056726) (lf 128105521160359) (lf 128105521160359)) (lf 5839118407) (lf 68727060930637)) (node (node (lf 1220755) (lf 3473779) (lf 1220755) (lf 1220755)) (lf 11879702695) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 10404368998033204142098) (lf 1187847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 1024091) (lf 141304224751857)) (node (node (lf 2617548835) (lf 117657945423896) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 1603336999258325028) (lf 3309861))) (node (node (node (lf 368645) (lf 3359063) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 136355548954736) (lf 58827831861283) (lf 58827831861283)) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (lf 7583703081) (lf 1745091) (lf 8892402629997261095088)) (node (node (lf 1946378261) (lf 14362402902) (lf 1946378261) (lf 1946378261)) (lf 34638710399027) (lf 6376087639) (lf 3449251)) (node (node (lf 29140078338083) (lf 131952670539816) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 196819964149830) (lf 3260715))) (node (node (node (lf 385041) (lf 3539297) (lf 385041) (lf 385041)) (lf 3020251173) (lf 5167996997) (lf 69826572574827)) (node (node (lf 10256777031044749778950) (lf 1187845) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 33538930286629) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 104466222637210) (lf 122610245099727) (lf 3211535)) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 61030211084331) (lf 3522869))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663171) (lf 13355938164705535475754)) (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 7315529805) (lf 7584210991)) (node (node (lf 10671546515) (lf 11274616837) (lf 10671546515) (lf 10671546515)) (lf 11363446580124630417428) (lf 1540282755446259734) (lf 8389500989)) (node (node (lf 6375596059) (lf 12482723857) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 140202699579599) (lf 3490067))) (node (node (node (lf 73733) (lf 3490115) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 128657088397396) (lf 31338833174537) (lf 31338833174537)) (lf 1026937276495052932) (lf 68727060930667)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 6375989323) (lf 140203773485231)) (node (node (lf 7969714099905612644488) (lf 15704342533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12349390998) (lf 6376087627) (lf 141304358887615)) (node (node (lf 2214846493) (lf 16643981329) (lf 2214846493) (lf 2214846493)) (lf 103916399665309) (lf 876643) (lf 3162395))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 110016824881924623630434348)) (node (node (lf 29138736029715) (lf 3408249) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 5436448841) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 11274616839) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 8389353549) (lf 3162371)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 128108474179749) (lf 3309863))) (node (node (node (lf 1286289) (lf 3539287) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 139654889193596) (lf 102815948431523) (lf 102815948431523)) (lf 120410282221763) (lf 139104396091565)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 1794243) (lf 24831082546)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 8523604055) (lf 3178761)) (node (node (lf 55528894308389) (lf 12080185396) (lf 55528894308389) (lf 55528894308389)) (lf 4228259873) (lf 136905372803301) (lf 3211569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154436131) (lf 14227767368) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 13355938164155175485482)) (node (node (lf 1433735) (lf 3424615) (lf 1433735) (lf 1433735)) (lf 90673421238059478307651620) (lf 14027432139) (lf 7449960527)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 14967038103) (lf 140754468831420)) (node (node (lf 86441664369572614550798358) (lf 14227767313) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 1144036915530088606) (lf 3227925))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 139652204838996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 47833655337027) (lf 59930565189709)) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 7449862223) (lf 1144046262788145326)) (node (node (lf 7969822190145161560200) (lf 16643981317) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639465) (lf 14967070923) (lf 140754603065534)) (node (node (lf 2214830105) (lf 17046683665) (lf 2214830105) (lf 2214830105)) (lf 139100905971885) (lf 7181459491) (lf 3408159))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 139104396091627)) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 12482723847) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 696349) (lf 3227907)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 127558718357668) (lf 3424553))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 129207314800843) (lf 9298240007368016167084)) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 5704818709) (lf 25233924152)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 52232909938767) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 125356405981236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969645944864) (lf 136355549880548) (lf 3227955)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 15704342600) (lf 11745435815) (lf 11745435815)) (lf 55531042086981) (lf 131407411765419)) (node (node (lf 1695919) (lf 3359083) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 15906513101) (lf 8523735119)) (node (node (lf 10330428900450345598996) (lf 14227767301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101167217803412) (lf 119311441764505) (lf 69826438225983)) (node (node (lf 10671579287) (lf 14630469649) (lf 10671579287) (lf 10671579287)) (lf 4094074909) (lf 778273) (lf 3227927))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 131955757547606) (lf 92919941079177) (lf 92919941079177)) (lf 5839069255) (lf 68727060930661)) (node (node (lf 10109040946669330530323) (lf 3359091) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449468967) (lf 14966972619) (lf 62129856946225)) (node (node (lf 50031738740763) (lf 17046683653) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 122060489179290) (lf 141304359002361)) (node (node (lf 88521290481808) (lf 102264782405656) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429913244) (lf 59930162274341) (lf 3178789))) (node (node (node (lf 368657) (lf 3473749) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 136355146301546) (lf 32438747504683) (lf 32438747504683)) (lf 58829174300739) (lf 130307900350669)) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 131955422757008) (lf 141303419314353)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614182553) (lf 8389304349) (lf 3326211)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 7449894951) (lf 3162411))) (node (node (node (lf 1679533) (lf 3473761) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 1053962173263995074) (lf 9298240007367613317292)) (node (node (lf 47830836371475) (lf 1089543) (lf 47830836371475) (lf 47830836371475)) (lf 33538661834789) (lf 14295802005) (lf 141303956185273)) (node (node (lf 846764701413228692) (lf 17046683655) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399583387) (lf 69825364451359) (lf 3293453)) (node (node (lf 125905692565667) (lf 138550545711156) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 136355549880488) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 17046683720) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 129758144315562)) (node (node (lf 270353) (lf 3178861) (lf 270353) (lf 270353)) (lf 12684992677) (lf 5436465223) (lf 132507192090799)) (node (node (lf 119307280507029) (lf 14630469637) (lf 119307280507029) (lf 119307280507029)) (lf 12416508055) (lf 119311374647448) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 827491) (lf 3424537))) (node (node (node (lf 581639) (lf 3490121) (lf 581639) (lf 581639)) (node (lf 128104447402121) (lf 125358956118106) (lf 128104447402121) (lf 128104447402121)) (lf 98530627489893313900199942) (lf 68727060930605)) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 10404369013426501156891) (lf 1105937) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639513) (lf 745501) (lf 141304291885304)) (node (node (lf 2885984291) (lf 119856968712216) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 13134568224772871192612) (lf 3326245))) (node (node (node (lf 368669) (lf 3408215) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 138554572243056) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12175328513094859710530) (lf 139104396091621)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 1745043) (lf 9445818464107209818288)) (node (node (lf 237595) (lf 14630469639) (lf 237595) (lf 237595)) (lf 34638710399019) (lf 6376087631) (lf 3482023)) (node (node (lf 55528357404707) (lf 136350717116456) (lf 55528357404707) (lf 55528357404707)) (lf 4228358193) (lf 196819964149798) (lf 3309867))) (node (node (node (lf 385055) (lf 3375461) (lf 385055) (lf 385055)) (lf 4094009387) (lf 630859) (lf 62129856929871)) (node (node (lf 10256777031044682629126) (lf 1089553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 31339638464533) (lf 188022797295686) (lf 140754200363192)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 140202699612375) (lf 3244303)) (node (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (lf 11880144576919061954627) (lf 59930565173291) (lf 3178809))))) (node (node (node (node (node (lf 286739) (lf 3178813) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 109411845445267746617638954)) (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 630853) (lf 69826572574799)) (node (node (lf 14429642899) (lf 11275378728) (lf 14429642899) (lf 14429642899)) (lf 11363464594523139899412) (lf 14967054551) (lf 208915598770236)) (node (node (lf 4228112407) (lf 12483436602) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 140202699579551) (lf 3522835))) (node (node (node (lf 172037) (lf 3178821) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172895966150788) (lf 62129722712141)) (node (node (lf 1450129) (lf 3375473) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 7449731147) (lf 1144046262788374734)) (node (node (lf 7969822190145161576596) (lf 15704563818) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954029718) (lf 6376087579) (lf 141304358756543)) (node (node (lf 2214846489) (lf 16644186232) (lf 2214846489) (lf 2214846489)) (lf 139100906021045) (lf 811075) (lf 3195163))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120437257) (lf 110016824868412175078228012)) (node (node (lf 46730922074131) (lf 3424633) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 8389353501) (lf 3187075)) (node (node (lf 3422904355) (lf 138548666662936) (lf 3422904355) (lf 3422904355)) (lf 69823216705583) (lf 130307497435301) (lf 3326247))) (node (node (node (lf 1417361) (lf 3391835) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 129206375243971) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 1794195) (lf 2039929)) (node (node (lf 237589) (lf 15704580202) (lf 237589) (lf 237589)) (lf 32439015923739) (lf 6376054815) (lf 3211529)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 11806195463340117327904) (lf 132506789388457) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 14362001480) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 46734412161093) (lf 131407546245323)) (node (node (lf 1695879) (lf 3457383) (lf 1695879) (lf 1695879)) (lf 11879686315) (lf 13758980293) (lf 7449960495)) (node (node (lf 13745439023113) (lf 12483338298) (lf 13745439023113) (lf 13745439023113)) (lf 103915996881045) (lf 14430036119) (lf 17181941948)) (node (node (lf 10805829783) (lf 14228267092) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 1144036915530023070) (lf 3277077))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 119861129461846) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4899528771) (lf 59930565189677)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 14027448523) (lf 1144045712696787118)) (node (node (lf 1269787) (lf 16644087928) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 14967070875) (lf 140754602934462)) (node (node (lf 270365) (lf 17046839422) (lf 270365) (lf 270365)) (lf 139100905971869) (lf 1876069) (lf 3440927))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 132507057873101)) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 1024077) (lf 3252619)) (node (node (lf 11476967587) (lf 11274879016) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 129757741613220) (lf 3457321))) (node (node (node (lf 1679493) (lf 3375457) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 11289668610479358230546) (lf 186922681532436) (lf 25233924152)) (node (node (lf 10805813397) (lf 16644104312) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 69825364451415) (lf 3195149)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969377509408) (lf 1117024664621449384) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 16107044936) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 130857723322570)) (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686309) (lf 15906480325) (lf 8523735087)) (node (node (lf 10330428896601853558792) (lf 14228168788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366241058964) (lf 136903762043033) (lf 210015244632158)) (node (node (lf 12819095707) (lf 14630920282) (lf 12819095707) (lf 12819095707)) (lf 8389107765) (lf 6376005665) (lf 3277079))) (node (node (node (lf 73735) (lf 3408201) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 5302181955) (lf 62129722662989)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 16040714443) (lf 62129856716849)) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 745557) (lf 141304359002353)) (node (node (lf 88521156264080) (lf 10201137176) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429847708) (lf 1603340847750594628) (lf 3195173))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 58829979639883) (lf 130307900350637)) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 1761493) (lf 9445818464107210014928)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 12839492371139302883356) (lf 3350935)) (node (node (lf 29139809902627) (lf 125355600674856) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 6644359207) (lf 3195179))) (node (node (node (lf 918828892453732484) (lf 3490145) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 1679437) (lf 1957999)) (node (node (lf 10256524826167014998022) (lf 1106053) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 118761551593620) (lf 141303956054201)) (node (node (lf 1302559) (lf 17046757502) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 69825364418639) (lf 3326221)) (node (node (lf 125906229436579) (lf 139650057355316) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 1925227) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 130857655943338)) (node (node (lf 401425) (lf 3195245) (lf 401425) (lf 401425)) (lf 15906218149) (lf 6376005711) (lf 140203907735759)) (node (node (lf 119307817394327) (lf 14630821978) (lf 119307817394327) (lf 119307817394327)) (lf 12819161239) (lf 1117012018962530456) (lf 1720444884026638398)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 7181475939) (lf 3473689))) (node (node (node (lf 1122439) (lf 3539273) (lf 1122439) (lf 1122439)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 117661100425350) (lf 68726792429645)) (node (node (lf 1237139) (lf 3539315) (lf 1237139) (lf 1237139)) (lf 16040468655) (lf 62127843434573) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 6107603021) (lf 141304291885296)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 1603340847750348836) (lf 3162407))) (node (node (node (lf 630813) (lf 3424599) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 139654083887216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12175328519692063703115) (lf 132507057823949)) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 1794263) (lf 9445818464106941382832)) (node (node (lf 2214830101) (lf 14630838362) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 8523604059) (lf 3514795)) (node (node (lf 55528894275619) (lf 138549740404776) (lf 55528894275619) (lf 55528894275619)) (lf 4228358177) (lf 196819158614054) (lf 3457325))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (lf 7315234859) (lf 7315497035) (lf 62129856929839)) (node (node (lf 10268893331) (lf 1187973) (lf 10268893331) (lf 10268893331)) (lf 33538661720085) (lf 188022797295638) (lf 140754200232120)) (node (node (lf 6375612447) (lf 11275477032) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 122610245099679) (lf 3260687)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 59930564976683) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c5f789350e6a24c43808519178d2fbe02c890106a603bc5ea8a9f0e012f263b188e317412a7e28c891516a22a7c5d04b1d9232016448083530a2e1bfc58e8bc897cb0b6c1184b1d9232016448083530a2e1bfc38080ef16922b741dd820712222f9439d8b1d12512fb656a887c97cb1c4c014802517ca241411687cb0eb221fc39f8beb8bca2f625f4c5e912422dec34088830e321d744754be7834604aa5f2c71317c717ac39f480d8efe22944064be183fa2e9e2f385ca971f169454dc4350bb51e0e0fe85e70c96172a02cc059125a0cf4013802517122efa250c49f09411d5e04187570f051ffe1f786b70b3501660778059171e2e9c3ff8a9a97bf0e3c1b547ff8ffe2f7a571c4cb0b351ffe5a48add040e0eec3ff89310e761cd44948935163a24423ffc3bb15c624341c48911086a2f843b187ff11120dac37185de97c300ac012883508952b8e1dd802b004a0f4449a8ba111c61d8c41a8ae297bf0cbc48447a7805600943d34bdd9112239441a4ba7971e06c45d3483d805600943e487d10ec61d7c471883d0e3613ec2254bdb8aca2d7a5eccb7b12412f5e19586fe97ab0eec5a44bd38a9624c258ec02b004a2c725e8c759179f21442774bcd8b32113a5e5c3bb06452f2649a87351262135c5e3c54b12292f1648884cb089d2e3e48c8bc1171e24525e1c3470e012e3e29b8b8e9783135c48c4bbf8362046a5dec65f00ed1f4e3b087d28f9b23243e64bbb961e21f25dcc6950e2d2ece5c58308975b2c945694b9b8ad21c7a5c7c4df123901660d88059173624b25bdc02b00522c121afc66316f501660d880ef00b20eec5a4835f12112bbe53787f486bf0eec097832f172e0e041af837b121901665c781b1030203bc5d38bad126a016454dc32b0056009419783391212241456e86fd0f4f24445d9843515de224202ccba711f623cc01187350e7224c4494832f067224244828add1692084c10a83d907a2025c486849b071201643b1885b122210d427e8a9b0ab6247202cc05911f20004478881507da0b4c041877b0e961e9c29d813a975b2eb45c74bb78d022ed62ce85da9767081c2f48911124210d45d8c59d0bbd2eb65d68ba0975f2d4448a4bad91d21d6c42f8565175224425d5c59d0d0217725d4c43509f92e9e013802502361e7c5d2c75d107600ac0128ae297470f441bd4ba18aca1c6a5cdc33d17352e7e38c8b9d94fe238a5cdc027004a2de25cccb0f10dd2e5e0148027004a046c1848b9597061e6a598c72d16621cba5c7c0590302000447880fd0f261d2c3d3813b171e24625c9c2c7012d2e463ad8872953f2a7c4714b8f89ae14dc48a4b8d868e1bfa5c5cb83102d2e263d08b878ebe23343764b858ad2166c250c4a10e2d2e0e46c87f297032cac38b4b7f899624a25bec8d910fd2dee332807696f31bb408d8b77919a2dd643c87a096e72b9c38c4b718d16178a5b7c75b118d1e9646887a496db231c464881896d720643ad88c70dd52da61c0870e96cf020c09d877b16cb234c3d34b638c6a2b425b0cb570fe12d7e340871696bb1bb45adcb110e352d6627e84ab0e2d2d5e3b188e30e352d561d3837a96a7238c3b188a70d792d46015802709dd2d3e3768b4d8b4a2d2e4658aad0bb92d261a383228f9f1d743e74b478fe2239445a4b458cd201da5a1c8c51683236446b4b3f8a261c0259ec5130dfd2cee3ac888a9673157c38d4b0196021f3a59bcadf06012cd63b188e30e312cce3bd869701051fee3b087fa9663161c3508096965f21443ac8b2d918a1bb2595cb110dd92ca61a18324964f1d7c42b4b2589de2c8e44188af10a92c8642b88790ff12c7e46c8850963b132c340844f0e322c3c41a4b1b86a21c0258ccaa30fed2c5e34a8718962b1a043788b138e322c464618b0f91ca238a586c5db16172b544614b09918e23244554b078866176a582c59d0b752c0e41d8b01915e232a57fc8c10f852bf61b48afb8ec61ffa57cc76315ef230c3774af585ca2bce014802706092bc63e7875d11961bba577c44b15db1d7c41e4aeb887613f425685da95d3217c573c8c911d120c6460883095cb16943724ae392222b8621a844a8adb15b421d84fc95bf1bbc557caaf0fe52b761a3832495b710ec2d2868d0bb52b663d587db914a1f6a56bc2e5071e0c0256ac8e511112b4e20985ba95a316742dc4acf854a0972566c5cd0b96125c3308076959717342e5849708412b26138861e958f167c3118604958b167c31586029587235444ac8e511292b0639c872a957f167c3064abd840e074a55dc26b06fd2ae6248870a956f0f541e98096956b1a7c559c7370e552ac643f8aaf91b22312556c8af111d2aae45586ba955307542e74aa787aa161c3994aa58b6e2a8e3ae88829543160c2c08096953f1d8c4274a9d8b9e17242f4820094f31d8c53c4a87801a079c5434a9b89ce13940104a998756196a54bc6190c3e0a842488076952b07540e94a938ef62a46031874b0edd2a3e33c85dc951b1d1c0658a8b8e8a0032544c00d150f018c3a28a8591a21db253dca7b0ef12a0e39a872c9503216c53fc76314fb230c3744a7b91a2212253cc8890bb5196e32d865900ed29de31a8a75872e1c1a539c00d01061d24469877a94e31dec0414a6f8eb6236a536c6e50dd622d447288c294d70ffc30b4a6983de0c52533c0e50629) (q (ReplayFast.packedGroup 6 0x1e8462d4c5d8c421c4262dc0490656260c49d88fb0362046c08c80c3015a0c5c1c083eb030e03f43c887470f12059c06c4c59931630144c74c5790a2315c4bd85151316263c2098c59018613ba62cc0a50146040c0914c57819225fc62089a703ca260c0ea831118ab3124629c381189d31462cf862d082a16da627c33f03621bc446388cd0eb61d7c40c87a107e23136113811a988321fc4cf859f188216dc310862b0c4626ac61e89a2989713bc624c0c306292fee05480a70c42188c5fd4c47886a1402622c62b0e0d3106620898a98870d1c18a4c41819225fc0f2898303aa104c4c7834709e60c5261ec73b0e1530ee0438085074e0f6c61cc7350e1530d6289898b0826263a611c59f0c4616da549c1ad019a0452542c3bb06511d26469874894f32a4c04147f380c62a143df474f850e0a041f840c9933e167c3a789a30c4619e406447c397ba1122064c87f03aa029c05185b70f86269c37488c3118e1d8c3ad88891156177435e820703760a0412280c918691f0e4c58413131e144c4c9874b886a132c35d8a79114d032610d87f3127623ec05380a301321ba446188c70ec61d6c44488ab0bba176c35d86bd040e0fcc2408441048a0cac3e1874b0e921dbc414800d00c6105c17480c902d20c0a3e1c2a712761f04107474f91ae07544cf859f184630e437b89a70dd2230c3b1888911c630ec4c181df187a26bc345821b127602642ee85db131610cc38b87190566062c041877d0e9e1f0c1074c3f8c1a181423f845a987b1cdc4d5862b14e930ee4cf8343187321fc2cf80a70146091412782070de6269c4c586e911861d8c44485dd0d1626bc39b89ab0c5614ec602899709b2263a611c99f184618843158c378e1626aa61ac343130530ce172898707a20ca4285872e986303341814c2b81a213ba611c87f03aa267c2cf85b71316104c4c78c23134e30c46154a7f94fe2222618c32b06620cf44c18a6712f530ae4cf859f03aa262c209898f1846269c05380a30dde230c46387630eb622244398c2b048a081c2ee85df0cee1a2c21a8441135e264c28a897b0e561564616c1b10b3530ae4cf859f03aa262c209898f1846269c37788c70eb6206446187631112102c61586770d1626bc61685df086a264c28a897b0e5a0eec1a183d11306261c0d88c2f87060faa616c68b135e1a3c33b81bb043620043f9893b11f60d0c107872d13061f041dd83d10e96261c3a482e507060dac00680af060530ae2ed8c29886a309e26b8992984b06c408c4c23814e028c2f58c218696093a60fc677183b081c2ee4c1b8662306617283830601305e0ea8c158c422b42609c6231809304635786dc981f1db40314c0d86561bba605c1e515a530265a186ec980f1ba44d34c05882616da601c3370dd92a2e3a38a8a98031ba45ffc8c317fb1d8c42d8ba897f71b844d14bf981a20c0a5fbcbc511ad210658c85b88e3b0f0438e442791a221021dac3ff091e109a1d9c3b500e20eca5fac1cd063a0c525f5c4950926172255ccab908e12fa61998bd78092046a5eaca3b0a2628b25e9c3310dd92f1e55886e895c3084c192400180022b8448a8bc716a12f3e2778bc790a22f163ac8b7f918a1ba259acb6f0dd12b86488800109ae2b8448c483b915e20ea570cae110761d7446586e8965f18842e44ae180560094570484f922a2cbc5a8483d86a61bfa1f1c3530df90006496883d0002016448083e3109e2f5a54fc5df11e3081c192484f8056009428c891512222dfc5a847a78ec6216c27e43e386561bf2000c83d125a00041f1832d120a17a42f58921122224a45bd887f11021d643ad88a911b629dc4988735126a1a0426586c107c22fa21f1c32b00b224043d389190e0214645e28915122221443ac88710a9624c439d8735125224d42658a9f0aca0f8c2cd47fd961e23523d3c059120208ae28b87008003242441e892d00020cac42786f300b2240407788fb11e600a4012802316922b7410387fd12521e9c48282db04561f2c3ac885100a604a40728bae8ffb17ac5e3434197da177a07cc68116690006496883d06562424427805901de000447880f916921e443a387fd0682086c5e3c6f300b2240407788fb11e6008c029812b025205bc0c881b2909f016448087010a2e2f1c48c483d925a20f402c8901109e24641a68bd496ff214442a87590eba20dc4418b7f089d2f1628c8bae90af1a64560484f80b2240428b8bf50dfd20f64968bc5109e242402c89010052009c41e8519122a24445a88bcf0a96215c3ac89310ebe21c439d87350ff224a449a830909962a7c2b283df0b3520f65fa8bd3122a152c498873b0e6a20f43804bd397ea1c045e9873b0e6a20f6494893501de00a40128323064a0eec1038be9120a244441e822c97a724c429d84d912392f16496891909ae24545e984d7122a2f3c3ac88370056009439d8bc512512f3e0158027179d2dfe5f58b7e97eb01641a6890097e715945d08bf195d213f25f7c8c910bd2c76472885a909f2c7402c890106a6213c5eac6ff0a322e9648a8b51174a2152427cb1d00b224041a980ef11f623cc0118bc70de6213c49a8b4915ba0f643d38053025604a40b781b2909f2c745e380ef17aa1bcc02c890106a603bc47d88f300462e844718763109e21f45a88beb122a24a40728be900a604a25e3c0591202) (ReplayFast.packedGroup 6 0x214e464885291032324440479d91921e7266bccd711d5344646488389a1f19e42ed4d0d8d6e0fba685c3970605342633b86189a0f0eec38c4d05955a218257ccaf91111340e67a881a9a0302a405386770dba1934345899e99ff16743408ae78dca1c5c57388b899fb0eec1904cfb820625ea67cc2db0d8133de47586c119eb22bc4564cf3886a33c6265844899df197405480a70e7617943704ced8abe32a2675c3c10e3133a61548ce781061dec46982d90ede018a672c4351769338e3118c7099c31a0421a8bf10e2d337e00d801f09d132d665a83e88efb1df40414b0d961a1ba266ec55b17ff2ffc377485f9192217c5d44cdb886a336627e886119af22bc44785da99ab19746364cd38d1632a243bc87910ed2b0e56186049987029405183530a32330a668cb1d10dd333e4cf86990db9333665185e099972b5446a4cc989961a0438b8cc78d76238e4718cc591ca229a661c0e50259330639e86dc997f1a046544cbd8e7e1bea65dc0a50146040c65cc34d025521fe43f8ad0996f19e42d285da996b0e04310870c99670eec396475d8eba18844568bc499630eec35e8caf8cee1cb2656c1e515a132ae28b883c99532e7438b4ca78cee1c5a3adc88d0eb623a438b48c7918e1ba259dcb3b116d32962ee8ca391d23286464888c993f07941808b1915a522d61c1836a8ec71d8c45a86e4993b217446c88b697230294051832b067a04ac4bd48c79722231a64dc3bb0e3532660f28b04992f0b6c1174c95869a25ea649cb1d11853246042806501820542647c085127e02fc0854c7f89fe2e1e5c3886298c3019447f80bb01d92fee1e883b08eb302a405386990c9a1b72357c99f0b3e03243ac8bfb0b7221f43b188890d5e02a405387390dbe19dc2ed8c4f886a262a5fdc62317f6268a608c2db0d79216e0778b488d5f26bc4cf87590192167c2d780a9014e0224043856518c2268c5fd85b910fa1d8c47186af0152029c03480670e761c5c33986770db51d66064899f0b3e1d644d7856518c2268c6088c4f13151d664c5885b0de6267c2cf80c9135618ac2dc887d0ec6222443f8759115231fa42dc6f30192267c2cf885b0b723236310870a90b721f43b18c8d10b6262a646c6f300ce16bc034866f0e15322e33d8716989f16e443e87631112313a630c59f0c463182608c99f0152029c04480870c422fec3798c1090b710d439c899f0b3e216c44484fd0bb6156433b872a99130d2c1924bfb8c562fec39d89aa990f2f1c5694c858aca31ca641c3810e2132061a886fc98ff267c63f89a3099619e435d41a98352166a63fc06900ce16bc339899f0b3e02a405386dd0cee2a6a63ecbc70b7131ee3788ab10b7131e639a870e98c319ec630871698ef06c45714c7591861d8c4718c738d161c5a638c59f0b7131be1e08b3898db1cdc3864c6b98ca26ba634c3c118cf06c41f54c658e6e1c2a631c33d0ddd207e47783eb0ec31d8440f4c6191c61d8c43e85b88d5f1abc36f4c4f886a310634585da987719ec3afc5650e2d03264cf859f03aa03243ac879b102e222c3af89a7189e31044bf81e5130630ec18a831101860e041d389ab18c625ec19c885101de3182631c51918bf152c4c74c3b8b3e0754620897f03ca260c033806518be030c631897b0a3204744c7898b082613bc42a875d110616dc1888621064630ec1db4c6392fe317c06181d50672214407783110702318619183bb03620ce408d822707cd317e0ea8314989f1d7c4d38c4f18b70d1c4c14c5594de3112627c1e5069625fa625c21d0d79310605380a3048a093c10385eb151e268a537ca6f110130861a38310981b132c35d4bc589961b0a3d0c0a7014630823afcbc501911d1e21a85de8a3f1a2c2ee40c9933e235c064897f1882269c28f87470ebe25ec0f2898307020cac37788c70eb6206446187631112167c62289ab074e261c0d883eb07e20eec1e082db043a26bc4d187370e5a19dc2ee475f83ca0d144c14747819225fc28f81e513061d1c1a2897a8e8f03244bf81e51306075418b8c41134e147c19586ef119a1d7c3d080c30e8e2efa3f4c4110b6d1db6205842d08951d1e064897f03ca147c606899f1882269c19586ef119a1d7c3d080c3189603c4463875b103207640f188b710fe167c1138111189e0fbc372899f11f602641ad82ef0fd21d1c3b6880718aa315e0b483a098ab167c315839b0b6e121c0314c4b865621460d881148a3f03244bf81e51306075418881d5019225fc0f289830a3e299c4bd8c4118aa269a28fcc41181a03244bf81e5130607640f188b710fe21444cf898f18a2263c27c81d50a3e167c49d88fb0132152c2a689ab00c61db43a38745068a312c188840d074e00344c382ed0dc93036064897f03ca260c4c98c57068a264c62b8c41019225fc0f281d518b6263c6068c538a9626aa606c1d510fe03244bf81e503c60764620899318ae316c4c78983133e019447f8c0d061a03ac0558c51127623ec04c8c53081a00343a287470eda15340314c538b3e31742db4c0d933e21fc62089a7019225fc0ea81e503c6264c62b8c5b131e31444bd832b130624ec47d8099181a231c466875b0ebe20643d083170702314c1d380c7019e261c0d8806307d60fc43b683bf044e1d1c08c879101f9316e4bd897f134e13ac4c58c0d118e23343ad875f1032))) (q (ReplayFast.packedGroup 6 0x1674698474580521d1262dc59d18b52a4e1978a929b3f19e45c74b718b4a2dc216ec09f05b9035e01380d681b3009c06c41ed805207b20f4c02903d107ae01481ea81fb00e407e40f7807203da07dc03901f5083e01d820e887b00f421e44198056106220bc02b082d0136012804c8097009402544cd81421332027c025009d035601380d49b37029c6cd48838152220a65dc51719751d6639b875889a702a4269443f808a10fa212c0330849014e01f805289ab02a426a44d181521342074c02f01d103ae01780ea81db00bc07642e1814e0b820dac0a5036906de05281b680a300fc0284acf84f22b3a085c04102151086019842085c7029c17141b3814a06ca10cc0430431108e0198422840b00c410242038062080a100c031040134ce2478d32876b00cc1da4d9d8bd21c023a2c59d0b4e16a400681eb0e8a23443da4d9b851e0b8a6ccc1b1065e0faa572c075077122de46c88b715c9365e23686169b2b12e425886de9b0b1b6425986e091af11b425d489b915e226a44bc8d70dd91fd646487f48ef7236444b476f8aa21a44041877b11a61dbc6c286330c62018a6c9c6550c2e123c2e448d791ae23126c8c19906f5363e327865100ed363613483788ef31de40414d8b8d021b026c4c29504e9361e14483009b0b1c1c1cf839d0a9e018a6c1c56b0e3536060b383028eeb018c43687749aff15bc27e4d7d8c42173a6bdc6250e0d35e629d8a209aef132c663875e9aeb166c456c8ad115e21d26b9c83b089920e646488390899354e6a986ba9ae31a045134d6f8b3a288a406c80d01051d263a4800c90572304415482991a620a26b6c623144935ae0e883789ad3166436148d791b2235c3834d678aca32a26b2c55f18e529ee53d80829ac709c41bc4d618c4a28926afc2cf040e09126aec1a30b35356e5bb81189ab317a437e4cc58d76222666288889aaf16945124d558d7a354e3838d51968222a26a7c37f06f205b454b4d4d81061de43b24bbd8c421b0a336c6530c3119863308bbc8cd719ac03a866c905f23444174d4b999617726a4c07300e219ba6a3c43516e71ba46498502911b2dcc4464d4585b60f041f44d43858a09d26a0c5630b3634fe24e84fc9a7b01cc03a83b09a77067c1ed4d2d899619e431286ba98b71bac58585de96630c54188817301d52b2e56580330b99220e24a84d08193220c064804100862b744a5488f8bd63202064cc5b01921ce459883d7111d2e4e45b86e4911f032462d888e956f07c42e5488f87b2025a441c7391106223c4b18aa58cba1c2a447cc5b01921ce45988c5b01922adc4474aa180862e4a441cc5b0e7203242ce88830a261bec387888f0bd60e0469a8aa1154a34b2441c739191a316c39c80c9111e220c69ac6a107a61cb2441caa1110634b2695c5eb06961bf262dc5851569220e2ce888298671a845cac3d70e59220e4a9888312ad223e39c888f0e1d2a964a98aa5128d2d1e2f285d0911f1ce40648b950d3e1a845508c650cba1b1437e86fb0656145c4474aa185ca34d2447c6e70e06223c34c8381154226fc52480d10b4a1b945a38302972b0e0406487390e561cb42c2858718661bf437d85130a2e0d2c19583d71a56025c1728953128e255c4a180490362034408d8b95060530ce39c80c90e5a1cac2c28587070217942f583d71a56025c172895312c6251c2ce8aa5865a327c26b89569107104c2decaa50dc9032639c806500ce33bc3ac8c650e1e266c1c08c33130e032439583b10a0e2e32064c621133e167c39c86c50dfa1bec1958c35019216f444188af0fee348462d4c338e721c3c1c08c650c4233bc4cd8759133e167c1d389831a761b1437e86fb0656144c28b8c350192263c4bd898b0b7a034461988870ff60c0a69dc7391a5f0f443964c3385ca1b8c33b869f0d4234d461e8cef186618844cd8207082634bc2ee4d359a5634b402080431a3d34b604b8ab71a5934ae4a78d2a9a5b161c3974aa18e6e319436286fd065618842ce83811542104c64f85b7110622bc3fb830301a20d2c4d84aa198ca198c350869f0d32244c4a9835f02da2a84694c5371421223e694888f1a5a34d46328d390d8a1bec289891b06be0eac4fe82e50dfa0cac310838116320d2c4e94b1983ca2c646564d3989ae28da69bc96f012d34d6350869f143e255c695c0971677161c1ec872e911f1a64696859d0d421a7c33b888f144a255c48b898d12aa245404b8c6502ee1884331835f02ae0eac0b689fb05ca2a8469b8a2095432a8454ac535080a11ca447c59d09b219dc34c8c650d42136c26e888f122634ac48f488f854218841af83ab04ee223c4ff8a1105ca10d43728b3b0bb5223e4478d2b1a69223e45d88af1106223c2ee85db040e10d44a98021152a2b4269bc6e5117622dc45788d91136217430186050ada114c12b825914f11de64688778954b2a9445d4d3593f20b943724b1996320c02699c3ff08e534c62ed8d2f97da16da696cd290d3229344918a491446169463286c506be1bec1d58513140228c450982e5086a34b464ec6e5193a13f2696c55b09b228f2695c4350ab63362694c7370e722982693c7430e55349604180f70efe22943cb487f91b221fa691c3bb0e65348617283009a3f0f441944d1d989e13f268dc1d515a1346639a872a9a2f1ce437d4d1585b61b0a689c8a719f1) (q (ReplayFast.packedGroup 6 0x4dc0de81e105a2035c3c48df78faa2a2c2d5825e9bb720045bf43659b7e0d646fb836513da29446ed8a4d1b4623bc3b083c1070636644df8519123e1bfa70ec5a5149137be3458a489bb7275c6e2cdc51c490d966df8ddb06ca27d44ef8b6114c90d966df8def1b7e389c4fb89cb121225244c089f313d638743748ced118a230c3f78801163a2c3c17582ed09fa13fc38d84ab030e0f1c1b2877d0a560fe43a64e279b7e16747134e2987920f1c53c4e2785ca1d8c4618e1b14c638944f04e1b85ca386a712c3350dd5388e4798aaf17a52f2637583c11792230a6edcdbf1bb637be51d89d316c227a26edcddb1bde291a6fcc0d70ea21e3a6f1cdf90fe1376e6f183bb1c4627d453282e51bb5388e1dd8e2313ee272c5d08e1d11d223ac4778bef0f661d8427e82eb05da24244a484390e9a33d44c0853d0a721dc43c28d699ad227ba3c2c1e3070a0b5412b87849ad31c3c38583810c4219344f882db1ad20fb2711c3bb05ca16743b188010fe2239c38d88f313c1388628c8df29bc7378c4fb89cb121225244c083c1174223a447688ef17de21dc3b084ff01de0c8c195893d01e606c42cd8d4107d60fbc1c282d10ef2120c0b48c0e9c3b1b8c2d085a30b3e27bc1e08ba111d2239c4758bef0fda33d470e84fc9c3f04dc5444e1d93022524484870f0e160e04310864d06d60da44f88135026e30443a684ab05621df26f1c2e51bb2378a70dc8011bc1376e6ed8ba09c331d2470bc79301ed38563c687709c27132c2264e11814202742cd4df79bee383e4fd8e0d8a6e27fa705ca310ab628f24cbc9970032005400b88429c1324744ae899513aa290c0f283350dda375c4624e078ec638164618bd29bef37dc701ca230a6e28f2700c4191bff00344164df79bee37f64e88dd913cd37ee29b8a2e9bf316743b14df78a6e37d64ea8dd913d537ce1a686fe9bb30b942ce8dd89be30b944004ddb9bb623a26f7c9d516c227aa6f6cdc9027137ae3a687a88f0b18bc3c24de9869a1bf26f3c62f11a137963f088ed1b45378e4f08dcb1bc3239c6d14ddf9002239a6eecc8d0b7d376e2ce87b29bb31b943fd88f29baf0b945c18801060a34842d085a301a6032c1c58a8b0a92303a6eac2e51ba71bb46e588c49ba327ac2ad89e89b9f371c3754dcd9442156c50f4dcb8b3a20025b0c3c116c223ca6e4cb6514e1371e19d8331139537164618dc3961e368a479c38311e536fe6df8dc18abe15945174dbf9476156c5234dbd8a76290a6ddc5850b0e00626dcc2711a9d36de26484c314f136d60cc81509b6714ec5234db18cc201dc6d7c41f0b9d36b616282c903a536ae1388d8f0c3136a66c786169b4f270c68a89b08a3f169428f4da58a7628fa6d1c3c10e35368652c862b14a1366e52c8a5f172719e43014aef8b3a18ac2db49778b3e16da4a9c95314a618ac525497389960124226496f8972163c4b5c0910d59259e25c86ad12c702442c8458d806200bc18a45898b1a024c2c4495f8d921b3430b495b833a042a4abc0a300a5254e31286351491253e29d8a3c929714ec42148ff803623fa4a3caef0e0d250e30b88e50ce924fe30c85cf11a7073c469493d869a26ca499c1e515ad247e1a689be91ff037c47bc31506260a7410148f385ca0cb40f2830091cb185c14a861e91b306c419c83f091a70a4410048d183c62b42010c92b0041230648d88c0917f245c45f48bd926622f245dc92f117522e649b88b8915f249c45748a59226229244fc90b113d21e6481887890db248c4364867920e219a431c90f10c5210e48f8842812f23fc04b482591fe2092411c8fd104500fe016803e806b23d401a48138046204a464c2b91b35014e016805280a300b4028404d81360132025c09b0095013e04d804e809b00dc026404b806e012a027c037009d025e47b80968033006404b4017802e025a00ac015012d00864b580209183256c01048bf92ae008245ec973004122ee4b78020917325dc01048af92ce0082452c9530041227e4a5802090f3250c010486d92c60082433c9470041218e4a780209087257c0104825927e0082411c93d0041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d4010481391e60082047c08f00410106020802080c7204c031400d90260032408c81310211ef640987bc8f8f204c3e3476b90261daa041c86d01051d4e43687528ee722943b94755914a1d523a8c8a50ea11e1e46087868e9b23043a647b991821ee23cac8c10f291e36460878c8ed323043b447ad91a61eb2410c8d3113d202e46988428faf234c3eb47b791a61eda3c5c8d30f152016468880a8fab23443ea47bf91a21efa3c8c8d10f211ece46487b287fb23241fe480191b22e4a3f7c8d910cd1fb646c88008f0323943c0428d90420a3205ac82101691fae41088048f4720843d147af90f21eba3bbc8790eed1f8643c88628f0b22bc3c241cb915e072a372c8bf0dc91f7e45e86e48f6722e437247b191761b921fec82307f91ebe41283fc85df1fbc17747ad8fd60bba3c3c7ed05dd0a363f0828c8f0b1f7c14641cb8f66072a3c0c7b1039506363d6818c8eff1ebc0c640b58f0e02d23bbc7850169020e3c080828ee71dfc04140638eee018a3b8c77100c51d563b98062801b1d5400647538ea600323a8c75100191d363a6800c9a63) (ReplayFast.packedGroup 6 0x148c17d87171d8323a447387ed11de1d845b0c7f51d6a0b9457983c107062d846cc83e91a420c0c1b5836905b60b4416a81d7019604ec3d487ab0fb6097c75e874d128225844b48ebf869a179437e4ebd8b561eca17dc2fb0aca3aee26f89d29d7303446cc8b8b0605378e133861885f72514482897d05ca0bec1e083830e3623a447388ef17de1fb43b0836b06d2366415889b11d620cac75e86ff0a2e274c3d984fd09fe072425583fb1bc53ac6477876111ce1fb447487f507060f04482897d0a4634841c58eb91d610bee38b88e917de239c3f682fb07923aec75ec32b05ca0e0c197836b1362060437f851709fe274a75dc2fb07921c5c75bc8ef0ec20e2e1c181ab07d50bee38b88eb19ea239c3f682e505f60e2c3858eb70c4209e412b86bd13b219344ed4eb987160b9413d8eb787820da2758c8e90fea3ad447387ed05ca0f041c1836b1d620c0a17dc54d0e2e148c17d88e70fda23a43fa890512fa0b941e0838306d60c1c758c0af0276385e3d585490ea90bee758832b0e2e239c3f688e917de24144be82e505f60f04197836b13621bfc28b89d309fe39a40588e169d631c5c47487f51d6a3ac460c4eb585ca0e34759c0d306053ac647387ed11d21fd44408945120a25f4172852307820e0c6e4830306d60da404080cb037a04ec3d487ab0f721f6c3aa81eb18a2097a6e4c8ef0ec2239c3f688e90fea0b941e0838306d60da418183e9015e04ec1528dc89d5f006400a80429d5b181423f860c9d572d943eb825f06de02bc09d4ea98cae173a753c049089d3a9631b84c90d753a1e0f2859d195a1a5c7434ea38dd63a8646288cf17061fb43b0815985ca0f041c181589d3f07942df4e399c720d9274ac34d138d38de477876111ce1fb447487f505ca0f041c18e3690d721ac2ab4e399c723a4626c8a2c9c7313644e88e390aca397e26f8a1e96cf0ac45b3415986060dac1f48d9907d602bc0ac82d101ae1e343be4e3985ca148c1e08383065a38e438d4e35815e38d21b2ce5f06ca39526e2c6930e3130be2d28762964f1fac47743659cbe0d9472b4481880e26b44ba893503aa075c2e78a8b0e9a1884329865d181e1df452c8a5f090219fc35d43659cbe0d947488b27066a30bc2af856b0ad2288448e895d132a29146e28a3d0dda23144618b83161e3a545388e631cd315342a48a909cc70cd4704c2e51cc537163738e08985f37147484b279cb239a46d1855f0ad615a4510891d12ba26545218c2f147a3a54538877910523a744de80d106660b942ca854d0a92303c1c581e106121fc43fc8763164e2dd42778be907ee106274ec5170df617945208e9b8d0233aa74ac3c70e321a4c74a4de394e202c43a44c2f83ca157c4ca895d123a16546f189bd0a2e1bfc1958dd70782205c6174de383ca0b9419980d11bc60c12734ce691d2f28a4749c537148539a64758cf511d239a42af8a211d2628f474b85e5148228443408e99899633e274bc79d0df6145c4de8a1101a216545f44e9391d21fd44794e699cd22d8451e8e931d2b391c51f4e9385ca2b9a734ce6911de1d8447387ed11d21fd417283c107060cb41b58d2107d60da41f48af30262075c0f0809d05a2097c3ee85390ee939a6477876111d232843fa83c107060cb47344e9193a23a3e29b89d49d1b145c6f94e8b8d161c62744c3c106762d72743c5bb14e212245484e858c8a018c451491f87820e0c6cc891e9d07097c3ed878e9d03132c33d86ba9cff144c37d4e7d91b20d344e44e7b991a2c6273cc679182139d63758e75118939de2d588009ceb0b9445b4e73841608245394e718b4a29b2737c383060539b625e86dc9cd7075460d4e6987d2348410e851e97d72fac2684e6785b60fa2732c1030645398e1c58e6183c20c0272fc4d706c9397616d88d89cb7132c5084de594a6132c50a4bc9884e303a1b2c3651792379472cca2b0a6e291272bca2d1c9714dc5234dfb8f4e230a6f2cdbf1c9637946fd8a1e9bcb39541728e471b7e2b9c50a84351bca13f272ac9e71c9f14dc4f54de195d21c5a5e4c3651b7e2f246f089f51472299472786fb0a320f041c189c71ca72e846cc8e518ec223ba727c5e51c9b29746708a1a9bc336fc6f08e4b947627dc1728e49943a10d464e85a514b2391e329870a9bc336fc6f08e4593d20f04721cba111d22fbc720c4fd086a279271fc5a519b538f62f285ca9c770b6c19683e89bc336fc6f089d31b4623bc3b083c1065a0e0c6cc83e913760b6c28c8a350bca1bea6f0c2e509d637844ea83c1065a0e0c5d08e3991d2239c47787f50fda1d8471bc30306d636641f58159015e05e471ac13b01ae1e343d44de185ca3784482894507820e0c5d088e911ce23bc5f787b30fda1d8427e84ff06d20dac6cc83fb039204d409b8e1895cf16943458ae69c67239c38b4de185ca13ac1e0832d07062e8447488e711de1fd45f787b30fda1d84690830309fa13fc1b58d990052075c056803d07f604c46fc4bc99bc227dc4f989e91b8e2f226f0cdbf1bc2298c4f08a3b066a1bb44618b1d1c6313f421a8a1c9c5f287416d8bc49c5b06042954e2b8d1628ca6f0cdbf1bc22774713cb9d1b4537866df8e1b1b4623a45b78de11c4a290a6f0c8e916de389447787611bc21fb45c182e509d624b44b683c1065a0e0c6cc830306d60da469083e90262)))) (q (q (ReplayFast.packedGroup 6 0x158c5384f0b96ca04ea434c75510d13c260b38f0195be0c0a300cec705f60f0430084d913a1385600b88668c030cb43004bc1815e035a57ec0171175180670a852305ca0e3c2a886010fb71544172838f0e0e153c57e8bc10e3623a447388ed0f3a1fd43f6887715e63484181836b06d2075c0578e1115221dc43ba87da978315945e08f011e0f135c4c84f018aca15447818edb89ae25623edcedb10961e343ee8f008c03236c46a87f515f62c3c6908e0906060dac1b487190e36075c05782b10ad604ec3d587db04be18043d94f0180fa01fc0c0817901ae097c312859b023201242664e15865a25544c689150a4638542a88f011e0b15a42b582e5071e3c0c46d88d50fea2bec587830306d60da438c80c516cd3c0e2b4856b05ca0e3c383854f15fa2a443ba8a7111423c0c38c88e911ce1fd43f68edb06d53c0e172838f0d260ac434483690c86200c3fa893295fb0b9457e4e15931a2454172838f1cbe15945d088e90fea2fbc70483030aa23bdc2a78e1501ad3c0671b871a9dff0b941c788c511862e0c3f68b0f0aa20dac38d854f0ad63b6a77ec4350a053bee2b28ef989ae274a77bc0ad09fd3bd63458a549de713042cd4d398aca34e2778c5130a3226ea777c5fd04bd3bb6013802500b2045a775c6eb13493ba608181289dcf13645144ee5889e2622771cd211c123b7e0eb8a889dbb02c427f4edb85ca38241818755015e1eac09d4ed595be398a763c54b05f52bf6704827f15fa1fc271cc2e51d6a0c0c065813a97e32ab43d84b598aee2d62599c4ab09f90d962bb8bf117710bee1b282fb13ee2ccc65ac4d913cd2cce4fa89cb166627cc1e08ed513da3b6c65a4d6990be23a265acec70e3623a444088eb19ea23bc3b088e70ef632d471c81d903c63b744f8867b1ad13b763858881130225244c1890912161884326835f13de055c2cf8c510b6e1ecc607840d1db938e671c8e48996b220465a89f11c7207640f18edf0e153b8620a8a789dbf22044c089491306242448586210c9a0d7c4f781570b3e31443018c0f0b6e1ecc1fa8edd85da2a2a65ac2db196a304271cc70b0c42193471c4ed59daa3b6e19c89b31d1a27a4721c5651c853b5638783811d8e1c6c477876107d20b6c55289f09d8f159426f89e89c931a044f84b3393ea26044a4890913960f0472486e9118a230c58787190e3612b42b58ec703c62cca769c1b113653b1e76989e49d6f104c2254e499b8e1bb44618b0f0e322e847634e3998e227ba5b0c56509fd0bee17283651c720bec4ef8a6516c2271c19983c10ba92f363fc8b750fee20ec068804908262f345f44e1783a209ca5b0c9df065a2d826eec74d03021ea409d4b6193be148c6ee8a6107823a3451c8565174223a447388ef0fda1d841c58b609bbb26a44b886ed118a2e0c1e08b199d6e306a17dce3905f60d92240c0d30196303c3b88a8b0ed20824026822c85f70bec4f0832d05ca385c24089c90bab0e0c75c44819c2e278458c8a631d1a28ec1c182e5069a1bf450e85d503ca078452885e51c92297c2b3856305b6132c21a83e91bba206440d85a70fea344467a8eb50606112406584809c2f278458c8a63135a25d449a82e51c2e28ec76a89c901a20e0c1de83bf03620c0c3f887f917062c7443b88171a8223642a685490ef23b6616a8c0e9dab278458c8a631c2e28ec4d68975126a0b941de83bf069a1bf450e85d503ca07845288e490ac6375a6eec801106e222c226821f0bbd17561c182e51a421fdc3f88aa319ea1f3c3b185d514a2104c6ee45d58bca297c16d84cb045217543604e1785ca0e0c74689c901a206c418187f916ea2fa450e4b19935a24d41728523066a1bb446288cf17061fb43b08eb51c120e0c18180cb1c2e2c641c5813b06d52c6619a86ed118a2e0c17289ad12ea24d41c183030196306c0eb8e091d6a232c41d83bd077e375c50e85490982303c4008a8b09da0fec22442fb85f62c6476a8dc713b93b5e5ce871a9dab0cb458c4ed396fa16745694ed18136027c1184ec385560ad41144eb78dda230c587871b0ad215ac38c81e100522cce7348b329baf39a45384c1983ca375a58cc2fb18323b0c2b285231d7a0b941e083830e321c2c3108b191d6d3b3e5b788029d9b101c2e74ec38a46368c75ec8e90fea382475a82e515e623bc3b088e70fda2dbc1e0838307160fa41b583691a420c0c16881bd01961ba409d896d1d631ea43d5874d0fb63af412f4c1985ca148c4be894513ba0f041c18eb10dda1c6438d88c50ad615a45c187ed1d6a0c0c1b5836901962d9a17dc2fb065a306265dc97b1976264a60cc2fb1d8630642b2870b1d6e18846e4c2e507062c6260cc2fb1b9230644748da29d97104c2df4dc99b9207946d185651d8f3adc3854ec187621c3a75bceb70ca6197426f8a350cf628ca75bc4df14612b6609d8ad904bd37266e483c91d6d37262918ec10ad23722761cec31d8e33aa764c59f14653b1e4748c198fea3062761cec319d53b16103851e9d870bec76185690ad637261e088e90fea3ad40f285231d8a23bc3b0838307d60fa404e82db1b92258432e89689d8b23a43fa8eb511ce1fb40f081d705ca148c386838106060dac1b480cb02761eac3ed88ef0ec223a465083e905a2087428f825e9d871c5c47787611d860f241c54df78a92303c6fb87b29d87) (q (ReplayFast.packedGroup 6 0xcb418180c30e76297c16d865314b2306440a88d907e239f44e481a30a323ce260cc2e5185d0fee00289e1135a25d449a8a63066a0fec5168e25118a32d460c8a50996b001453283fb19693b3626484890d7537e60ea8ecc8b5b37e42d68762996b00144f08a631c4a23145c188c305f61d04516893505ca0cd41c1830301963b544d68cb512ea306c0eb81d50cba0d643888d3d1dde37e452c4eef8b9e172c3648a6b084137e62a487710ec616ac3a643fb9d560fea3edc0ef06450fee00289e114c613ac4ba89350fb6136426b8a4714760e0c19a82e517a62314461876317062c7460d83030a7a13f40eb8ef707f637e275eca8b085b10b427e47db866a0e0c4d68975126a0b9460181b1118a230c46688cf17062c745ba88770ec2306c181859b07d623640628483077a0efc1138f2302321e4c5388d4101f907260e48eee800b00143ed8ebd1db7152c4e84ebd8fb6001429d8f209c6f132c4e747db800a1f6c1e0854b0a760cb471b8ba11c713a3e21085ce9cbf0ccc5fc4e399cbe288271ac54b1ae11f6e002838f05ca13ac71c855f0ad60f04747832d0aa21f6c46d88d50fea2bec1818e3506d53a3e2af84eb06663a3c3ed4eab89ae13646df4e8f866623843b08f0299af1a542198cd7177138e627583c10a763cdc38d4e1985ae18f435e4df7813e1b02282cbef0a0936de0508db6920b2c7441a40059bee00144e889050abe159475d89d48bab0cbc2ea49059d1e0f0438d88ef0ec23cfc172838311ce1fb41b4836b11d225144828ebb17de0b9427e8edd09fe1ecc1fd818103923862002cdf71df637dc17d800513be0f0439d89db0e3623a447688ef17de21dc3b08f3f136214641a68957139e132c7a58ef89bef001417d8edb1c7228ac6fb855f1d7a29126fbc32d07820e0c49889a912e20b9438d88e911ce23bc3fa87ed0ec2382475a8d2106060dac1b483e903ae02bc1688df69c730b9439d8e391e920f041c1832d05b60fa440c8817102a1fd43f68b0f06063484704836b0e361c6458b815b03ae06142af86890cf625744ca8eab14e13d265138537148138e62918f4d11d2239c47787ed0ec23d2471c4eb18206145c0954cb98206145c65c4e398fea0b94513896912520f041c1832d07160fa41818d2106d60da470482d1015e075c7588e389e9b148c1728f4d16be15ac1e08383065a0b6c38c83e90d1219ec40c88170fea1fb470483031a420dac1b480af02b6075c56c4f4d87822e8426f8a349e8b132c3604edb85ca13ac26c8edb12e224c4522855f07820e0c196871b11d2239c47787f50fda1d8469083031c120da41b58f3f07d2075c098813705a23d127a5c4ff0b3603bc5f34f47886a28e2791c333186238245484edb89d6001417d873b1e463b6c47488e711de1fd43b08f471e930f0471dc3831c753d1e3f682e512d224a41e08383065a0fac1f483031a420dac1b48e09035e0b4405781d71e8b035c3c487d5151639dc12f4edb87823b6c38d4f2385f600147a083330e760f04172871b0e322c5c2af856b12ba265452083831e7e3c8c34488190ee61fd43d58c310606031409d4f3b89ae28e275ec5651d793ce64ab812c9d7b137c51c40818c961722002c005173a277419680809d07173c0acc8d30c3902060408005173a28a4749800501022e744ee8a290a463af2040c0051e723cec4ee8a431e820cb44d2896d09d623bc3b088e70fda23a465087f505ca38241e08383071605641b5836907d234841818081026204dc0eb821d01ae147c7414f4394aa167c5264f4191de1d8479fc3c11e7b0e0c6cc4f3b973a001279cc005173a13ac29189dd1e6f0cb471b4f3589963cce0b1859a9e63131c31386ba9e5f0e0462e4005800a368a796c7ef0a553cae3458a569e5301242254f278906166a750c21706410016002855f1d423c9626c8a429e470b941c18d9906d61fb440b4f2189b22752709c03d006e384c4a84ea1800a159477d8f071d410e36172838c9db7135c6df4ea18aca3b6c19a8e250ad215ac2758ea096cf168c2d0848b15112c66172830306d60da4065818516cd00160028da30abe25744ca89d51442290c1e08b18800b00146d14d818ca61c421c6c38d1b0100162b280051d753a8e2458a90800b15a42b58ea30aca3c7c00284df13213c7e26f8a36800b15242a6856b0a460b9419a8cb51c4a23145c187ed15ea303c3d283c11632001409d88b496330cd471288c517062c62737c337180603444628b831cdd3c7632985ce98630b941c68c308bab0b942ea4f1b8446178278cc04b08993a8e4c6895514520cd47514ed5866a1bb45578eb4996b0cd476a460191962ab42f042fb85f6180465a853b13d532d630082fb0a9632d278bc3910e0e09fc1b44f0587823c0a246c48d09a13c0e1c48c669dff260c00a8019002e227a74ec1e30c822b42300c2fb0c0236cc30082fb1d3a3bfa6e1cdc311a93a76196860105f63a7477fc53b13a93a7630082fb0782154429d891d12ba265477f86eb14863a743f887fb161e2384781871a9d3b14ec4ca895d123a154478a84eb126628f474e89bd1e0a1c6c4738b410fb53a7629d8f1711aa2c3c5d08e9d145d3c5e29d84eb0fb53c5629d8ec78a962882748c45d108e018c49c800c8c033b1c3008e909e270604058813a9e2310d42264f0f898210c42264f0d8316) (ReplayFast.packedGroup 6 0x3ace1ca8eb2a0531bb45b683ea96cf23f447a80230b7e2d9c2dd50278ab21caa779c5631de54096162837ea04716742098fea979b03445e6502189da112280fc6910ef140764138765009a034420b4efd873a3bf2263c4c714f1406e6498500a02f004c008800f202e252a80cc0330062179c2e844478236111c26648098eaa202280bc0130022003c2a584d9117d40563158896894f129c809c3f508b52d2e5a586eaa0231634485500f89962292806c5590e650e2e1df838a9b070f246c14aaf866e2aba5cdc687173505861f7816107d1402e0b4900982c60faa803c6870ad21c5a802c3890e0d400e5fb87069f9f00cc0188fcea003079c1c983009fff0ad41448a789ffb09bc30c4ffb8e0e22f27fcc6e911753fde0f28c7a9feb06c41f5881916de318a7f9c6a10d3e025a7f8caed10393f760f288fd11ea008c7a98fdd15a53fbe2d085a315152f360f28bcd06093fb6036802d0062092c12782bb05c52c860f2841316420c1264cc0130022003c2f58c9910cd3fae64685b69fd3145c7f3c3550dfd3f9616d82289fc70e5c16d8fe18d023552774c02f005a3ba27efc32f10f13f762d085a31511251e4a383029fb704b4094818f03653f6632686169faf2ea46e5885c9fab0f740104fd38a96245a7e8c415081a2a227e7c6210c6a173c4914fcd9c7e249a7e5c5a519b1064e0c981b29f9306cc0914c7183ce31c27e3c6570caa01da7e2c0e5062519ce03980710ce53f0e1c083169f8314047dfcd050bbd2f765ee844c9f7b10e421d8a729f770eb41d780769f6f0dfc1bc829d1f6d3ee646d87069f6f05b41dc4fb586f60a4c1bf4fb38d763ec658486ea9f5f0ab40e1825c9f5b0dec1be82c31b113eae0fe85ca9f530e5c1968fa783ca3e827d2cc111f472df44544fa191021fd47cfc5b91f3b1b8c1804f9b87a20de27ccc47b082d3e5e0fe86570caa0c4418a817300ed3e562d182e70f652a1e0ef8a869f230e747c6c6410e0d312e2d182e710010f7631a859d0d02312c38c8f8d0bb6222c6508b4111561c1c1ee86bc9f1b1a0462587191f1a0eec38b859d0c6a3e4445588a9110232845b78b4115a216dc5bd8bab0e0e081c2438169050e3e3c37487b3134a0bd44c08f93868e0c827c7c03d1f1d3e463408c4b0e2e18d42c986ba98971a042ce863511d2239c475888119422d0467a8ad10b6e2dec5d58c4b0e0e37dc14381bb090e05a43ba87bb14ea07a27c7ca911f153e36340863505660aa45d588890d793e2e254818b14e13e260628f8785d20c0a547c5a5151d3e1600b801900813e0e2b98bb89f0300bc01984f69eff15bc5d44f7d8aee2ee2772c0a101363b92557c0d118062abc1814f7b837a09ec12f4f79838207aa7b9c80311d23dca7bbc1191eeb1e8c4324f7386d217ec38c4f7184be0a8c3564f6f9bf61baa7b6c6eb160208ba7b5c1370262035a7b4c2d307d12fe61978bf881f30cb41e08f4b01f220527b3c2a10761338e0f28ce296432c842774f65886a28325ddcc231776322a6fbc0a11bed3d8e3448718968b199c5a24f618826308a7afced103ca2662207c40f08913d7632980310066173a7adc2e5019604dc3bb4f59807a00e42804f578cf61c627aaca8d181d3d4e20a86371d3d3d462438a88965b0cd45964f4f8dd6230c7a6cb0f1d353d2e1c18e6685f723cc51e405380a60bec2a5853b13ce13644f54f3986723c1279bcf211e4715442a78c0e9e430e4477ec63d0e0d312e5d5863518962b4267bc2890e0d0bee02989f713960bec4fa8efd0e7627c41e082db13ca132c7908cf70e313c8639d89f10d0227da781c33903620fba77ec05313ee272c4f986e911862c3c1e08e891742157c4f484df13d53be631c86bc9d6316a410485dc8b5b157c7444053800a16b40294e7d83622fa272fc54b145916b62a58a2d07f713646d94053800a27844d68975126a0bec53283fb0e76297c1c1832d05b6014c2d68a5103ca23cc3fb8b8319ea1f3c40b8231045223641f88e7d07d2011c15989c9034606bc2cb8eb10d8628ec31b863915223c322d6c05313c21cec52f82db065a0e0c2d68b83102e3af22d6c9e1065a0e0c69081d505ca0c0c0618e0900a61cec52f8eab145a3ad472f80cb13923be440c88151a2216b460c8a590ca6172c37a89570206145c09445ad926a26b44ba8a3b0b5a296432985cf080e33cc50e4efb886a112277cc9e105b63af62ca83f080a7278439d8a5f05b60cb41c1805314a2079447987f717061f3c40b82291cfa0fa46aec20719f930be3b4877080a7278439d8a5f05b60cb41c180530fe22e0c58e881711b20fc473e89c90346255c50e8eb103af2ea451d405393c20cb41c18d2103aa0b9418180c3185e28b472f89c90e76297c16d81d714b2194c2e586f30dea014c4ab8a1d103a04b426588771ab9075e4f082db13c20cb41c18d2103ae0b9418180cb0186397c4e48eb51c1226b44ba89350a9216b46078ee3102a16ac02988010a2e217450e8ebd14753bbe1de83bf14e5014e4f089af11b20fc473e89c90346014c0964ed58362035a617c9e10e76297c16d832d070630bc3f88b83163a205c46c83f11cfa27240d1851912ae287409580ef02063bf451d4c2f93c21cec52f832d070634840ea8c2f09ae28ec2e78407143a132c712c435196b13f4482c905089130be1c182e513c2))) (q (q (ReplayFast.packedGroup 6 0x15948338021099641a62cd885f10e5419e26b891b086a00cc491859d0aca004c008800f202e22f466c870b0d16193445750638026003c0088fc91eba21e426b891b012e06c480b88bd0e6a136437e88430ab6244c42f881910e6166c265870b0e1e24ac83186c50e5941962ce85dca0c30f1453c50578ade1c6a7e4c013001e004445d8fc909ae14847c04fdf8e6e1cba7e7c55b09fd047e035811f036606441914fc980d600bc0168fdb0066248c008800f0026025c017802d0a2a244c48d843518b6081c7e4812301de351c2ad84d910853f26035811f03660644193409780260044007832b012e22fc7e488bb0b1a0cc444f4fc98656004c008800f0b1a227c7ef8f5d80d600bc01685191fb5025e19580130022003c2c6889f1fbe3f2449b905710ba3d7449780971f9d3ba628b8ee8812f004400780130656163444f806b005e00b4196890720c2025a7e7c32b064603bc0818b6112353f26008800f00260cac7ae892f0b1a227c196832f120e240c7e48fcf11493f26035802f005a0f6404b831f1f91025e036802d0062091412585eb012d3f3e01989230b3a0c8c19080ef0206081c7e75061863e048c0c881b2a0b7152c45e50578066248c009800f0022167458f8b7d0656244c2098ad30b1a227c17e84ee9ebb0cac017803106623d2e18a890a9887169c2d4874c924f1a8c2c0873288f305f40bf871a812f0af4171406f8e661b243974033806600c423c892f00de025c495865d168d025e009800f002201bc7ae8927006600c43588679188617443108f4b1fda025a7a5c0310066310c2e8862100de3d744938013001e004423c892f0cf20d2c04bc86705b6025c35e4c43802211e449785e91226004c007886700de3d74493867909960b6c36080978022003c0098479125e310c44f832d012e0eec0378f5d124e19e445388b3161e1d847a5886307a2416a612c2c70431025e358806f1eba249c23c892f006600c433c80970ba21884612905706963fb282bc2070026003c008867910ce086416d82c90d7a22ac650851f150624da612c011001e004c190832906560d341a580ef10f2219c16d86bd11561e740098011001e309402488a4812f01bc7ae89270026003c00886790b4a11e44978c43113e17a4433891305b60cb404b821906420ca41a688790092415c084891b086a132c5ee8d0ea0af004c007801110f203bc82b810a812f004400780131886227c19682db122619e4048809706420ca41a680ef10f2042c024905789ae245c06881170f3e33d47a240978022003c0098c43113e0cb416d85a5040e0b2482b8097069a21e4024822f0f922b5428f872d126d025e04b8322a0af19e439a89370996147c44486c0812f03bc04b8fcf923610d47e040978022003c0098c43113e0cb474684d710f2245c02480d1036208bc5f48b750fa101be008800f002611e44978c43113e22f40378937012e00848328fcf0bd23f8c433409788f224bc01980310bca1732037c479125e01b4037892b0e72179437e834b20c20f5c1ec82e1012e3fcc6ca8ac080df01bc1dd905680df11e449786b1006600c403785cea02319e47fdc2db072e3552621c02f0062310a037d065202201b4037800f0ce23fec1908329069a1bd4397850d12b53fee009801100de086404a82c905821ccc7fd861ea0cb00cc01885cca0af003c0088013117a3f3c3588479125e01b4035802f00620f441db890f062e227c53a88e10ec238ec4839011869617a47f64ffb8a5a11c223cc4790dce00cc01890651ff618842fa85d09ff7004c008800f08f2219c80886eb119633d44628b4120ca008416d90570d7a19e44578f5d1ff5415e0098011001e11e4433906500420b6c808802f00620e0418b889f072e1bac45e88cb1eba33d482b506580260044007847910ce4044019802f0062173c310865d117a1bac4628b410e0e29d41c083171215418e1c083bb18cd4186008872d0e5e3fcc350819d20bf0864194505d82060d5a82dc719126d404619583352021416659a88aaa0af249c33c86bc88f30044007801320ae227c1988478a0af00bc018901986860c5223cc013001e004401780310dda231446588c30ef62ab423c8381062e227c1cb8393072a0e0c45e8f5d124e169480c80210cf2415c2ee50198cba406282bc013001e004449385a510c62c3c82c9057038a1d8a82bc21b20ae1f04107505980da004415182b304ea1c647cd8936a0af23f401187d715223ebc7564479806600c46be8478a0a70acc8295055838a06ec18047f38fe6083a829c2a707d141461a1832088f31bb44658aad19ea23143bd8b830026003c008821b11fa00b4011803120a2008444b88bd1eba249c33c85a51f661af430186050bba0b3c16982d90386081c107824515fe11e41a483430fb21dc443c889f18623eba828c0130022003c80c865d112e22f2827c59d0b6d4136485802f00623f0a825c41309dd412621a84cca08f1ae41f85045805e00c4821c3a7062d3f36396872f0cee12e42ac9043012e1a947e6504380da0044048819906fe1c2c30882749cc30e4c730504187a60de281fc393060240f614083e8816b032c05a503b8d321d0a81cc26f06fd40de617804aa06b1ee40f550338952176a818c2c10c3140be13783d306fd1c8634b8720a05b0e5c1f4502b84ea0df276fc1e11dbd) (ReplayFast.packedGroup 6 0x2b4446888fc922f39cc5388229050a2a42489c20b1d861772487c0f309fe05fc08a490783c623f60ec8a8891eb13bc0f28033081a0c1418486e305d205a42dc874d05161dc223fc56f16bd025e007804300820b9468f88628067077c1738304805f3094191401181a20042016c7370e59008e16a88d880270654085401188262c94590400f801e004c008802d005e0d0c44f834b11760d2443c847f122e00cc491809704361ba44628b1f119a2dd45c180d1108623d47598bd10066248c47e8023082a104c5488767009e2efa47ac0d10066248c47e802309de1054209840d120e1d94607804f035a046a421c39303ce0c2223fc0130022003c016802f069622ec37488c3163a1364421891309ae246c036c43500d7156c27e402f801e004c008806d117e1364421806b1236156c485800f0026004403688bf09b2210c016802f068e227c4338033124621745be8cad0c4214ec7c088bd0dee1c2a036c013001e0044016802f069a21e41a3889f00d6246c019892310ce025c068890f106e24aa018c0ef065100be01989230026004400788670b3a01ac48d88bb0dd2232c55688c3163a2bac4678761119a2dd43e788c516fa00b404b802f006224bc2ad85671086136448b806d10f20d5c0d8847f062e13ec1c081150232236406780c711e924be0098011001e01ac48d88bb0dd2230c58e890a9257047c452480d901a0f2a485cba9114901b601989230026004400788670b3a00b404b834d068a22ec44f86e91fee07944628b0515a62e0c03648f58066248c47e88f500460b5416882271dc22d9a23fc06b123600cc49180130022003c433859d0dd2232c55688c3163a2bac4628b7d119a025c47e88f50046140462d85db01e603c41058e7314e210343d7880b0b6e11fc2fc845e823f10d42098f2880d7242c0098011001e219c01680971256227c035892f069a135c43c891703620344487879b17d22292035c0331246004c008800f10ce242c495889f03ca167404b86e91fee231446584d716fa2c7c5c187cf122e2c14035806d921e1224206811f120e01b2495c0130022003c822900e921f00cc49181e516fa2e0c6568b0506120c1414583951e95242e0098011001e219c0168097121e3dd44858347068a22ec43c86e9119e1d84774892b126d3ba67ae8c689257025c4878f5d00260044007802d10ce3d547ba890b068e22ec1a288790dd2233c3b0857d002600440078867036223641f582db077624ac7748ff30e653dd648780970066248c009800f00220b942ce8f5d09ae245c64f88a49ebb0e0c8264f5580260044007884309ae14dc48b4f4b8066248c47e8023091210344838c0e9dd30044048810920bd3b06084832899330e7c06683089737086416490309643079459086e315a52da620585a10b75241e47a802305d20b9c5454903879a1cca2c6c0ef11e1142e37688c3161e1d7a240c56f09fd00b601780311e96025c0098011001e00b445d86f1119620ec3e788c517062c7c5be803312463d7448b84811226104c2ce85b715a60a240ef8bd101960344069848b11fa23d40118a91181e1d9c545804b085e112a240c033124623f447a802303ca01ac6568b05082a103403682e905ce2a2c3a6811f06120e4c1ca8770823f00cc491840d082a079447e88f50046034480e8481050a08c2036c0331246079447e88f500460c1473080d1090101ae019892303ca23f447a802308262b4c74f86e30b46168424584ef1d6639847aa402d8022003c0098f5d122e00b449b811f12063ba448d891320b61634036806b0e6a3b0439a83d11f99047e01689370022003c009858d113e3d7448b810d023e0c8c2a588bd0e6a1bfc397850b0a39047e1dd83d10baa243a016c011001e004c2c6889f1eba245c7e488bd17361bfc37e802d10f2047c19183250776081c452800f0026004401989230362034464c8be9120e17ac0108bab11261d845b44c998f3a20645b4cb691b31047e0d880d1012e004c008800f01de04543cc8b1d16c21424460402d801e00440098fc9117a2e6c37e86ff0b1a227c01989231eba245c47e88f5005e00b40118ee9023e246c48981230aca104c0778b610a92153442e886117de2df467a887319321c2c010862109962f1435d859b05b20b4c34381ab14f12e6e007801100263f2445e858d113e00cc4918f5d122e00bc016873b0042405c48d8b9b12063dd408f86f31226048c7f6841301de219c5b0885d16fa2c7c74f84ef0c72032c0b38fdc9eeb01ac017802d1fb52e6e80b891b0aca3d7448b80130022003c7e488bd0e7600842c6889f012e03440d8854d1736166c83381151eea2d82833c013001e00442c6889f012e00cc49180ef01e60c8c19283bb040e419c40c906b99422eaa833c1b111ea008c6cc83ef07260b4c6db4b9b9eba245c80b891b0022003c009858d113e06c40688fc9117a1cec010809711fa23d4011887310de21ec3ce8b0f0ec2045407780f306460eec6cc83ef17360e4c831c2d31bad405e007801100263d7448b85371fa7137c4214fc99fa63d760098011001e3f24831893720ce3d7439d900fa02e22f27aec0130022003c0108fc920c624dc7ae887909ae246c0d8856509b2210c835900f0b3541ae439886f17de2c3c27f9057179703bc5e550678026003c0088f5d10f2135c48d89130362)) (q (ReplayFast.packedGroup 6 0x2df485f8ad10e9e23345ba8d1d0d2e1a54340893b013223ec223856b0e2a020c3bc83ef07d61f9c60782dd02ca3132223c9a70dd2233c3b0851512f60cf40d888c516fa42fc568874f11862c3c68e86970d2a24ec04c88fb088e423460744478b3a269c37488c516fa42fc2db851512f60cf4466887716ea347434b86950d0224ec04c90f314f606c42cd8167088d43ce4d386e911862c3c87850bf934e1ba428a897b03620cf4467876111862c3c68e868113461a5c34a868b0cee1c4c49d80a9014e0264310848b0dba1cf43818b910c8a2274846d0f10ef12e46142828b07e1145668e868b0d02269c08185151722423228ac103134e1ba44628b7d1a3a1a5c34a859d013223ec28a898b131e321c60290f3051239a485f508d8dd223145c18b7d0b3a02940518099010e021447d8089024a04ac84680c306923bfc421897f03ca3fdc582830909120e541cb8e84a1eb0a0c16e50f38dd2231458f904b08261ba44618b0f118a2df449d80a501460264043808511f602240618123068a0d2477f897f03ca032c5588b690b461c6c58b874d0ad61df2878c56b21df0f1438d4d678ece013268ecd1d134e1ba44618b0f010e02140448d6721dd347668e83c1130e0eec49d8099010e021447d80891922263c87988e91102214c3fa8bef21e22d840778b4906463bfc195834d069625ec4bf80d10a9223d2879c087010a02243af90ef9326137c87750f1a1d2264a648c4d7192143be4cb90ed8abe1c5a648c08509b2137426d8c91104a0dfc0e8832106520d3408550eb89b2265a68ed0e91326159468e871ea1d3021c042808909be135c873c9970a6e263a872c62b0b3e31142dc838103aa0c42871c1cd0405438631c8c0ea1bf23ac38c50dd91d22fbc27f4d018d02268c39d8d00a1b7139c2728824a1b319343854aa98c422aa286bc2b514e14356044806909b2137426d847115922092869c71b21a3061c27f4ce785a6339a867c63d05b21af2866c5c90b9e09042fa50cb86761bba864c11f218f10d43d38834a18b07441bf50c381e615e427f50c18c7a1c1c14186bc966712b45994b59963a2c3c5ac50bf927602641e183c514e142f60fb8316a1770f0c34b871897cb012419c8be4965f101c597449f893e12b435d50b98cf633aa85bc59d180942d616d8cb199620fa2859c2db07e142c62d2860499f71a045cf4b9197220cf467d5047a08e166a857c315016e2cc2856c537132d42ae14283e8a153188435a871107020fa2853c32904760c8a558c6e9156216ea852c62b0b71428e31a89a2a14319dc66d509f9096133284ec7611cb9426e29d89969a3b23a45f78d1ca1331d342a88770976f1a045db90978aca1d6a84acc5f13553e8e26584130d763e8c2db4ccf8152029c310862b199d424e46e8a74a1232df442e508f9bbe415a846c0a501460d1409542ef8ea20bba845cc4f1ea1422637488c3163a3472843c1e5108223ca842c3a706f1420e3118602805f00bc192508184e2187283cc315062205cc83c507f862241f61d183a500ed41ee18a83110b9617340b9849720f30a8403b4f6385523d8a83bc2e9151141d616d86eb16121af26f6c52b030605746f650738e1e1c2c1d5835ea0e3196c1d7870ea0df18fc3f4506d8b2a40a2833c719162e11e41558a70a0bf00ac01485bea0b724044bc8774a09b018c4518642a08b1bac5588c22a063037c0738150a03b02fc4ad501792f6005c00c801510f1403e19083250336042a7f9c9e513e227a421a8cd917f719e44f744e9840e17a44cd898b0bd6268c7f986f30bd6019c03485e90cde19d438782370df2346439684e90a5b019c0328bfa89d3021c03383a7042609cc18a861f080a02ec279852d0a0e13a27f9c6210b3a19dc7f94ff9862a02ec5984ff38bba3fb665088ab18193f7605380a304921be41224fcd867a06c437888cf0ec2320c1f54fc99276026447d871118ca0e044d18ce987d633a41f84f51810e021404484d909fa156c4cb44438de2233c3b081b10e9e230c58e84eb12760264043808511f602241f9844309ba136c26c8825132e06e42ad8ef702ce3d42221c3f30de223345ba81b1127623ec08a811b01e2110c2438417104e20b4545876b03b2013a7e3c6210d6a3eee388838107e1003e0078fba9f0b003c7c24b45801e2d127cbc00f1f8d3e060078f969d5f003c7574db1801e36c26d5c00f1b5536e60078db8811b003c0464da9801e36a2045c00f011501060078040811f003c0474043801e010a022c00f0089198600786609a9f003c6a74d8f801e363a598c00f16610d7e007835e959b003c5664a9d801e2a7203bc00f00ed2a5e0078a968cb7003c32d4a99801e2a627bac0d10362210c08d8e690ece013a53fca7f1b3d3d7624b84229eab19e471f4d0f8b4a10d43e18d0e9e971ba445b88c49e5315bc38b4ee9918a2df48274ee1891e11c214cc29905c53b0e19e8ff497a305b40a74bbf8abe3b5a5b3c8e916de3fe2592c29104e52c862af8ae6950f003c49b88bb104a196c1d78a870de2233c3b0864d0042003c021804116520ca4192886707760d1416d8f0310f12a1e195833d0626038443c4937801e010c0208adc925f0c4c18b8351040524ae2bc83c50e3d248e20a840d150d245e575843908be1eba47ec59d120e23f448989169237140425484fe91fb) (ReplayFast.packedGroup 6 0x1ba44628b831012261c074897b010e0214044834506923bfc479897e90130cac4d380a9135e110c61a86e911862c744658aad0f9e23145c18b1f16fa1cdc4d180e912f624ec04c8087010a23ec044834506920f4477f897f03ca0b6c1148207065203bc08189931f9e265c26c898f1ea613fc47a85010ace032c2ce891304123ef21d0c8090741333e21b85da992335340254c0784e21862221c9a7088626ac6488c0699270e048014c91992225fc19d86f1084632444bf833b118a2df4074897b15a2075444b83810a96263c07283169923108c074897b069e1ba44628b4101d225ec38383810a963f144c74c079356108c043808501123bfc1cb9002978f0e5c7d48fb88887110c4c545bf819624ec04c88fb0a9213b42df85b703ce077c2d08a8894cf084c190479599263f3a221c9a70886268c265870b0c421e544bf833b1f62345243fcb7d17063e7a3cac5af134e110c385862101d225ec05380a3010e021404487951dfe0cc437888c516fa17b456881d50692093a3cac795131e1c2c31080e912f60d3c43f8a668f2b2f1c8114443931602a44d787590dd2230c58e88c516fa267c2cf870b0c4230144c78c291ea103a60748c34884702a44d78635199e268a074c0a9135e301c0748aa31196221c3b086e9134e1c2c38783810f2a06c41f583bb0e5a108c22189a30d8a31661a386fc8847301c05489af01d22a8c46586e9134e221c3b081b10e161c3c3ca838107d60eec3fd8087010a019c03280891dfe0ec462c81e5084625fa62cc30901a232444c74423980e02a421189ae980f03a455188cb015226bc61a8735180d30d64d58c27810e0214044854b0a7643ac4c740e9984e03a44d58087010a022461a4c4f87d60fc415482dc986b136484d40e9984e03a44d1859d015226bc043808501121cdc4c584d709b2264c4cb858b0ab642843954c279316263c07489a3015226bc84a859d180a09263108c6481d309244d5863516c616742db8c270d621d0c61a899303aa043404380850112316477f8cad12fe03a4103859d189e262c2ef841311223f1c4c74c59821a029c0518c5912fe0d441228315040e02ec62785df166222447e3c7e11ea131660d8810d05b60ce41a38311062a0e0405d83f1166220645f7908a986b135c62f4c27986a269c12489ab03620cf44c586e9119a21dc31a80a9135e132c6138fb2986b167412489ab0c6a16dc5b181d5021a021c042808918b23bfc65681e703be25fc074820706961bfc61a898b132641bc20584350bbe222c5c1893b013223ec19783971f12426262cc59d049226ac31a85b716c607540d88c59068e1ac4647c5af0be21bf262cc0a9135e167405380a306a2091437f8207186a262c4c984cb086a177c4488fed10ee309e33b90270b35092605489af0492269c39a870b0886188405489af010e02140448eff195a2b444bf842383aa0d2c60940e98b5e01940348fdd1316104c4c7842309ba03a2609c0a701461bf437f84e90489110e05489af0e6a1c2c35880a9135e04342d78347171a1bf42218add09d217c24c1c01b21191e5639a810d06561bf437f832f0672260c4bf84e915ba110e2848c8e84930cf437488cf0ec2232c556859d182609240d8879520ca176c10384430c421c441c083f107d60b6c1dd905112fd110e2ce8ad1088616da3cacc130dd2233c3b088c3163a16740d88fc715a216dc2218f5084931ba44678761010e02140448eff0f2a09240d88fc68493022404380851dfe304c37488cb155a1ac42ce8cad15a216dc4bf81d50492177c221c443184d092637385af014e028c10385ed04911e5660984eb0dd2232c5568cf50b3a41942ed8ea50f2a32b42db86bb0d7a3c141f984cb054e105c549c8270f7e083a3cac6e9119633d47528aad0b3a176c83288cf0ec2233443b8b75118a2e0c49d809911f6188431c871107023e2482a81b1208e414c6cc84a903163e3c3be8fbd15261e5407e4c138dd2232c67a8c130cee3a94556859d0bb641944c788cf0ec2233443b809911f6316431086390e220e040d8904720a63f342a68f8e98b3167462c4c13931e42fc4c186e9119620ec37385af0d62167405380a3010e019c4c585ed1826301456984cb0826267c31081d51d4e1864388897f074e385c12450bf931e1ba44628b1f01a2412e825898aa11b0734598508989c613844124f8d87321c1a7a8c4d71ea2264a782c5a3037616e2774c6230d7934762cf862318f934062b48bb898a71a5c38c82b320c931361c88f8c90ff07543d0c6e910fe2312223cee90dd1108e27b84db08450d06651871e815302a44c984d7131e111c68e8d0118a502a6626897b131602a44bf8f05131e159486440a99316111c68e86770152029c051834b0d02167421a89a30bd61e8436d824d03aa188410383410b713c16223898b189a25ec2b28d1d0cee25fc19c868b1a0210d44cf89ab0f4e205478290d5130d4126024833903620b6c265859b10e621d43e68d1119ea08c475385b517893136223834d0aca34743408d01134626ac62f80a50146021c04280890a32330c380812d02563bfc4c585eb018603bc1cb843512fe140c19681e510ba2e0c1844447888e264c2b29089134d29ee1e28ba08a2b412427e4447934e1ba44628b7d0b3a42fc2db8487134e1ba446787610a2a25ec19e81b1118a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4009499380ca2a824c7c0171d5d262e5328b611471261e10085ce80cb01944c548fb8ace4342053c6f1070223145c18d208133230c5878c3a8113041c017408786260c841c083bb07d1021600d81f7166101a63ce87cd023216341164065986a019460b8c6b014e266c0328cef134e305c04c80690dd2230c58780850e220e9c4c383c1174223ea042c0a71336019467789a70132021c042808900d23bfc1988bff11f7264c412c40109ae1082074c55f1c4d01966148065135e268c2658099080e135c4c980678aca3892032c0e9131e269c61c89ab18be03a44c789a71872029c4cd88fb133e02640338065011201a420e84d909ba11c44129081076e29f24c7c98f185129f60438085011213644cb87110a7626aa4c7c9a309960264203898e91f7268c2658099080e343c4c984d7185103a64d188fb00d2026453e8d0b00ce01a43388c950e6a267c31089a30996135c0744c95814e266c04c85c10df613c4614c09900d229f6200842081d303a44c9498f8dd2232c41d8c29089125fe2a88e2892f7132c7d9493b86020c2417480d6814b03141824099814e266c04c85c9182e268c05288fb934e132c685899f0c4219e4283d0590d750296053899b0132172460b89a300ce01a46858671133e18842e680a51326021c04484d70d5623ec28389af1d02422445581f7131d141e39a8d190a0e1bea47dc993014e266c0f890888a5b012419c823081d3268c4d7867b198e30ea052c099014e266c2e48621182e342c4d1899f0147132c33c8cc51b3d0266053899b21d2264c53e89a70bca17a44d1897f086a026405185cf03ee029427e84350996021c042808910c220ec226804912f6330c86d90e6814b021c04280890ab6436c4cb40a39346132c3108d0b133e367c65080e8813329f44d390e91326029c4cd85e5134617a44bf8cbb135e021c033808900d202642e78d0b0ce21aac39a872d0a5a1c3a04cc0a7133617944d185e912fe10d449d809900ce23ec2e188d3040207340518ad5163a367c27e8501133e158c2b380ef0c3219dc2ed85e10b4e39cc0788c950649028e053899b086a17944d185e912fe022404380850b86019c100801b11a6132c05280a300ca20d4226804912f6344c44887e109fa14042ad80ef132e136407681230df20492689c435099620d422688a71b3e267c30c86771e361b0265dc435099615943408c278f4e344a53ed0e91326029c4cd8c27134632ec53e8ad51b3e267c2e78d0b814e266c3298c349977309c37385f5014e266c0fe8cbb0112021c04283311dfd32ee8748993184e02240438085014e266c37385f503fa3bfc37488c51706090411b81d517fe26bc6478c1b130d323e1e88320984f305c053899b0bce43a44c98c8f17fe26bc6138c6513552ffe2b28bfe991f0cec4bf4c618a0630de5748ba0985f040c1a28324982f029c4cd865d1869304e3428dd6977b2cc4857801b005d263e3ce898f09f225fc0448087010a3bfc65d80d11cf9251e6b5832092370e3c4a348558bd2110a404c6ed118a2e0c68547598892164c5d446af81ca19d61a783148b7f0d0c18844e9871e1c1a221c51906aa1c02211c5e50e0103a64558d1481532d0453a40a7810e021404480a9135e03a44bd8443084613a439a89ab0eb2330c77f85bf11b61abc2df88dd19ea236c44084430eb202a44d784e90e6a26ac39c89a30b5e019c0348675084603a44bd80a70146021c1aa898b09962b4469686bb03aa267c33b824521aa3d422dfc089010e0214074897b08861d646618eff015226bc2df84e88eb302a44d7844309d21cd484a46af9f5225fa274c4e91356317c22180e91c4225ea274c443015226bc27480c913261d64074897b0d5e37ca274c089010e02144d188091dfe02a44d7870f0702108c274897f03ca21541958fa1103222ac85a4855934620242748c8f088513a605489af08861c2c38780e912f60d5437f86fd09d214b419048098886108c074897b013223ec1a98cc3131e262c20984cb10120c540ea8ecb110a2df457688a9089e34545e285490a9a012c16c8c2e9013110c074897b015226bc4c584cb1986263c20983530e161c3c21180c3061e13bc609885512fe33d468a44238c4220242118c369013110c05489af0e6a1ce485189aa8b7f1cd439c89ab14ee268a221c085010e0224074897b101202940518c61134e02a44d78443186a1ba44618b1d024603bc08189931f9e265c60b8eff0662233c3b087371346136448d84ff131e159c5de80d30b7e188431b85951f9116fe0448087010a305c77f80d3134e1ba44628b7d0b7d2ef6074897b014a20240518c610246040c4c989a7015226bc2218c350dd2230c58e80ef09fe159c042808701123f3c4cb84d9131e246c60b8eff0662233c3b088cb19ea23145c18737134624ec04c88fb1086375c2a4854d0b2a164c1698bbd1f9131864d38089010e021460b88090dd2230c58e80e912f602940518c611f8e136426b812b132e264c0778fce9f8f13cc6304c179012269c37488c5163e03a44bd8c17062a030c072904b131d3d4670b8618982f305c074897b134e202437488c3163a02940518087010a02241878123025a03bc08189931f9e265c26c851a982f30d44d388090dd223145be8711182e0c426a6c1cf040530561d38710922730543884809934e) (q (ReplayFast.packedGroup 6 0xc54072900e9d130eec190834315bf0d144e98e5d1375021e26b8db513fa075404389e912270cc456f8c1a810f135c26e84db118207bc4e981cd014e28c46d78a3506761bac0ea88c5119e2df43b0891305b60c2c18780869b5f135c26c8db513fa137426d88c11b5e198c1af8f4b13d2003c883870f03de1cdc6df89d31d1228ea7a5c4d7014e28c46da89fd1bab0cc46ea4daf89ae13645178db513fa137426d88c118ca28ec1e08b3911d21fd45b790cb13a636bc7a589e90dda447e195833d062a03944dd4f4b96de2f4a6d7c1d503de306c4f440a789ae36d44fe84dd09b623046d781f713d207c44e9833503aa3d2c05387109e9707dc4f482e503e2274c19a86531ce228ca6d7c4d71b6a27f487989e905ca36bc38886531e9628ca6d7c4d71b6a27f487989e91b5e194c519911d8b4a381a6d7c4d71b6a27f487989e91b5e447c51a833102ae0e0417284d9145e137426d88c1037226444ac891909d6173c2e58407141e44740e9825109961bc446288cb119a2e0c3f6883b10ee0c0c1b4836f089e11241de8137085e2a2c3a48789134e035c089859a9d9f0f043758ecf06d1447e32e8c650b9628ec2f380049b5f135c8798db513fa137426d88c1168a36bc2e5829303a644742f38c6500a54476373911b842617d288cc213000943ce87983ad075e36ba879d10721d32d143884db5a1d2230c5878db521e5445e1be819702a1442e1e68016a1f315646394db59b6a135c26c8a2f21fa43e2883c0e7062d43fe35587329b6b136426b8db5219343fc51c4db589ae28d46da8a3121d2233c3b088cb19ea432426e84db118213648859107039a07c44e982db222e1c441c083ab07d223641dd89bb06fe0ca40808150a22f1884329910f0d79441e88391158b9e107c889c71122230eac1d48076a20f135c3108653220e443e33c8a32a21b1c3c38583ab1689442e26b84dd09b6230413881cf04ca28cc6d783ab0e22188433c910789ae441a881c45314f136be03b8b451b5d25ae049896a9b6b36d487488c3161e43ce26b8a3b09b228bc26e84db118236fc59c8717077619dc6dc8e2a9b6b135c8818a3921fa135c8818a3921e643a44658aad09ba136c46084d9146a36d431086231466186484086770d4a1a8c55c801720ca1c94103837f221306541944db589ae28d48799103147243a44658cf509b213741e8837906fe0eac6da87330cee441e35d91058996283a881c4d72203136487fc53b145d43ce26b84d9145e43cc87cc53b147143ce26b90f31476137426d88c104e228cc12890e9118a1dec87e8a3521f22b1a87ec73720e543e626b90f321f228ea87dc3d1191e1ccc194834912b543e626b84dd09b623041388a3307a219dc396873721ef19e451a50f389ae137426d88c104e228cc87488c3161e1a2c3898eab0e2d43ae2cf8c450c562b0a874c6eb2193135c864833113d1432619584d709ba136c46090e9064a403c07290c921cd43a610990e78676274a86dc435193942ae14590aaa07b0a1c81e50d58dd641e65888cea80cb019483c507f80ca41fa839c06520e541ee032907a801f01940074f8580ca3e125a2c06516893e5e0328f969f0301947c04db180ca36c26d5c0651b5536e60328db89b5301946d4401780ca005a00ac0650029006603280188cc301943304d4f80ca353a6c7c0651b1d0d7e032835e959b0194566405180ca014203bc06500ed2a5e0328a968cb7019432d4a9980ca2a62868c1e715a20a2c18050c989b6137418a81ef008142fe0b88fc49c0f0b9470350a58b3e429285ac37f02da0542851c3491cc9426e1978f88a1330a7c18b4afd80ca006457e4d3780ca16042c18d36a12b1d2454882e7135d42363968c6b0651125e03281fd1f56173424b9078a0fb019483e4e1580ca006470a4d91833e3642845c43309821132482c9050a01422638f8ca320c90d0634083411755420e30e8617058a09ca77cc2d91df141c60328017002a0064431506f80ca1a646d45051858609ca825c06520e21c2a813caad11d62f6a811c56519c111ae00f846b04e93fde08383289fdb00740854d13832a344a7eec14506f93f364f889ed07ba27d27e4cc0920093f1e26186ba9f7b2ab467a859d0cf2188c68e90650d7a181478282ad05b233d45568c1120ca3e660f4820f0f7e1ed27c5c3d907ae3bfa7a8cfaf0faa303a78dc69f0e5512be257848c9d5f014c4f14e81835636da73ecceb0ffa4012698c4131a6139ce14e83789cc327dc714c68b13dd370e6e190049c4b34142ee4e17882610d46984dc9940207944e64dbb940a18d45004d13817a053a678c41319e1343e03280151f092fee5fd89f09a17159c5ff4bf197e232da677c21506412146068832f10a1331e1a5837f03a20862661c3d7198533162c286a30e55330e352872c996b10d420984cb196932ee16586aa992b019400b8019002a22f2638c5d5138d31ae164898f80ca263a62fc0650b0e36ec00b80151883010c02083289853086c6144bcd86662f32002c2f1000930d63178c708d5301940b580768d4f1a9c04a86a898531c4c02949078052241a491c0291245305e01e8fbc800b1c4c0024bff807639ca592c3351fed2a862cf908294fb0cb46e449af865a39824d5c5a51881269e01e8f8a93470fd47cc41c984fe07224cfc2c11c2d266e0e78b248027) (ReplayFast.packedGroup 6 0x22e28fdc4e5084947e627284e7011d47de00a91f5992a47ce2a588bea3e3294452c8c2314bd474605c91d0a3df468c53051ed89ca139c04651eb8a9629928f4c3dd14b5479e5ce91dc876f01cc03a83b6a3cb0e5c44b51e39ca23ce28ecc06911d1254e4a991d9149d2d6e26c8b5aa3c309ac0e951df87a60f5400b51d994ae188c52e4b5b96b647628eec71b0e321a048ce42c385960b0c30c51d9803e109421085c5091e47648edc19f032e14d28ecc0171326475e16181d2a3ab0f641eb8016a3a7282c50083dd140947460b5814ea39f27a44fb89f1204e471a8e6c05314111d1e51d874714392d6e26c8b5aa397293c8e58a5c97bf0b945ef51cb9846295a444cd9f111234b28e3c9e913de367c4f24b5b803e2d6c2308420a38b04a4095816f01d946f62d285dca30328144f885d513852d6e5ad8095012646041ed51999d1228928c5c27703a546065ad8093003e006c7fa9123829e01cc21050df8a96288a7fac5810a692d6e26c8b5a9be729245188a13198310d44d54b5b9be6007c5ad85e508492d6e6f9801f00360eec8cc85c50bce10840398075091e124c84091c721be15642bd84b91982305438880ed07020dc40e98207063e0c6c8918ff516b6373c8e24ff594c627246e38ff49983025466050df9be646648e3801f0842123c84085c50776462c26f853523020ddc33b90df03a5460e5318a65230627da86fc2072392437c55691bca393397c53251c78b021a7c26f9180a38b3a2452a4cc185c233028e1c311062e0d140754df389b237ca5e5c351179546ee50d91bb14b947061a88310a37f29942b28a38a34b1594518519d94be159451a4df3a34a0f4400f83bb23321714210919d091e15642bd90811be61c441b881d3040e46dc8d586810e3e23a465091bd8a3e46ce2f08a15235f10d451951aba35628ea6f9c5590bd246bc6f986f9236e46cc50d91bb94ca28e452b91b9a04e367a8dbcfcb146946ce1dd918d2366397c38d88e917de13fc8dac0ef06493f2e52f8a53235a1a2c7e551b38776081c72f871b11d22fbc27e84351d1228528d8ca5f1d12294a8d7d1af1436297451c8f5514ad46be1dd918d23561c6c47488ef17de1d8427e91ad086a273c6d789b6a35b10d450b51ab943a297c7aa8a58a3533a245244e1d8b3a38726f9c73f1be5469626c91a4a34f446c0e951a587a20eec8ce857b096a42048cb91a514ba29945308a3914ae026604c86e8a34b46348d186e911862c3c5d08e5ea347152c51451a18a96289a8cfd0810d4e12ea8cec4df07a2007c2109181091e4204353519b8aca28da8ccc01f0849465e3a0870aa32b0c4418b834f01d5464e2cf8ab0a32328c451a8c231465463e3b08886a31b152c50f518ba312118488951898a6a0dcc388518793ea46162a589e6a307371c37588cf0ec245028c0c01f0842123c249843f097545fe26c8424a2fb0eac03b4fd59faa21b26d4c07708d236a28bdc6190c9e363c7eed07d1fb945e60cd819506fd45de21a844915da1f7a8bac12d1b3a255a8b9c1e5065a08b257ccaf920c945c63bd888aa2df082c89ec68f0bb92fc600b913c857316945f8428f8dba1b5c15c828f0bce0b82604cc0914ed45b604880930d5545ae2f38496a2d30bb43b1516186760b6c8b04b2f99ea20ec35d8b2f0891459e0d781b1206d45963b3804aa2c7203c1e54e819d020fba8b0cfb11789387e0988e1e9ccf0cec733515d8b0e45728afc73715bd45762c2898ea2b704041ab515999c6188c7d25157941e132c3788b0919f145560cc837f1b220a4c13a5153938e25cc52e51518d4200b28a7c38f1af545363f38c4ea29706c41cb8a77189d452610a8328a28f0f5c1ec8018a28b0854193514387b204141944ec187b23b028a0c39707d544fe1a48957024920c64188770a27b005400c88b8a27712e40cf82cb002d0a6e36f86d705360b8289cc7b90ee144de2379082a26b0b6c6aa51338032005400b88c0a2630e1c6db512f8e861cba5b5cb6b1b5d0b8e126824b052e0b8a896c6a30e6544ae1a18ceea2530cfc0248b778de22ddc08b512783ee0c52892c3d70641448e4ab851b025144861e88732a03f1a4c80f440f8906103a71fc68b1c7d406e80d86e8a23f34d4396869f1a1d40b61d38c15062603841af4ea3872e206446d88e9205a0fac53a828520ce058c75151198c3e23944cf51018be20f8a6c6c3a91b193ef61a180649e9f0cf44e04f4ba01e084c0214ecf83a60c4414982769d131a2c3ad851e9b6b188c5194daf85b63c0a5e5c1ef06212b7e387870b0cc7198c007408789ae021c8808a38861b2fdc6bd40a784da005a043c08709ae36d44fe84dd09b623040538a3b061a27a4172833107064464767825103a50c3626b8db513fa029c51d80871b5e28d456f8f4e814f021c26b80a7146236d44fe8dd513d20c3456fc4d7223d0c3626b84db09ba36d44fe80a7146236bc51a80871baa27a446086eb119a233c5ba87611d123d2c1c0830d062a084c56f430d89ae36d44fe80a7146237544f483810186039418689bb03620fac5e581149e9736d426b8daf146a021c4fe80a7146237544f486eb118a1dec5be88cb220e1c4432d8fbd14653a2626b84dd09b6230426c81d31d120e048838711052a196c13b8095012236b4161858b0e653a2626b84dd1d120fa416d89d30686))) (q (q (ReplayFast.packedGroup 6 0x28645318a37256a35a45d052e194724b7e50d92dd971e295a96dca3914ba33cc50d52d587120e5c4f1512389ce470a493c92722464b5453192b989be4ae296ac9272246101c96a92d389be4b4a96cc9f913fa4b5e2b28ba8a5ab2874968c4df0eb31ba44618b1d119620ec51d84350eb1448e8bf892722461c2c96885e70e814b4638585f512be1364911512389be448a79cca0314ae276479c89c0a583025410c5123924e45fc96085e72246101c96892b914c54b4696892d38dd2230c587925d0d1649a2968ca0b14ca278450e8a3b256e10d437483890676232c467883b0ec21124225859904460fc2967c68b16162a6a966c3c113f1053e29a84e7029d4b2e96586e914aa286471f8a36a597230c58787170d164b2652b92c78a962892962c98f1a1e0c9a581cb031d4d4b0e31286bca583137c49391232456493495c86e911862c3c93452bf940a00144f852bd817a010295dcaed11614ae650383c124354ade5318a590dd216944658aad0e8d482e9058a08a51b280c4fc928d14094ac60ce92b0a56b466c531522ba456298a958c1950a69448e26c9122a4e30a3c30c526999d648fa300ca63143a28ec37484350c01448e8bf92b10bce249c2e292230842448c30b801b0cee137c8e4927100a64ab493452b3814e074a958c92709b24a02957c3c1255b15944fe52a3866227da940d2230842448c30b861d24fa01cc00d928101261ab2946cd9f13f946be50a8de5235e1122942c36f24770da40c1813a924f48ec632871106e61364273928d124e2f446998581084217d49428d3ca51f0ca44c7929f008534ce3998d330a69249e26c8373124e4a3a946d23b09b231941b98583251a4a8a955c6c1050a1aea954c9b91cba274291dc3732476160c94c912e84bf0dbc1b582af04bd4a9e4e990b314694a36911928d0c394a9630a82670a6a050403b47c3943228dc52d84cb086a1f0c2f052a38b06024404990fea533160c1b9806ea52f2bcc484523b89b245fc1b9923aa3eb005c8fa523b89be139c2e292970b024a6491d80171b5a4a863a1872ca53f085c19452998b8a179c21080730b02156491d83b725314a7650f929b9752283294cc0172386085c19480ef2532298451c8d4714354a668d18dcf11862c7427f918ca52f1cbc0378742a52b46f452b52939b5a47b2948c0d1179d4a3e911912324fa005a91dc581247622f2946c1490a694a2e89c81e8a513059c5e752878d7a0b6c4eb52858686496a941c0ef214d02de05b8040994b081c6525281829e029c25c8534a4ff288c939d273145549f630b82c50c3949ee51589f51856271a93cc6a504c6186293bcf85240b085419083290692481293ac1f9062149ce1ee8a269a6712dc699527180e60edc8e1526f941629944fb926d871e0dba935c0a70c3105260ca814906520744045526980a6281c50592679b8e2e02932c99f0651498e8e88316a4c328e45d48a1aa4bf0ca4190834520394976519924f1741496e19183210082085c6875259887213f27c2c0151f0a263c19452578e361c5c345924ea4ab0f04500525387822822928cec50641493e1e08a02a49b1a043458a52a0570f34815524b87a6160400c52498aca28ca764cec91461235e2c086a311ad491e1618269248b186430e846d0d5949069208a60a4871d04387524194aa277452d89f320231894808523f8ebe27f291dc08d245d48e65128e8b1459354652a8a611432296c8a78d511a59471e8e389f0a467295c50d8a391b3e2972907c2cb0e5547ee4fd8a2d000a279a5b5c33d16d52d9e1a2831496b702541ed437389b2483c0cf837323f60b0c91d8b5b0776488c30b84b9003248cc5b3520f86e6483c9119238a47b41f418b523b87a2483a91cc53506ee18725b3c01516cd483e26c920ea46f060453c52338bca1ab2917c015003247ca907c37316b6139489151e989ce022a891d223224610828c4ca4d14c647a4530512380ea420a1b9cb5b23f6448c1b9870b0e220ea41d58077091e106c8c485590e4e48ba1b9c4d906e52d9e45c855916cd0dce5ad91fb224647b490783730bca17a427383d1246548d66518e8aa467309427291f9117a22e4457802110ce0104345862515ba3fec77f437396b647ec1b99122a46322ec76b88b896cf2d9c38d43738b8a0f441b9855909ca48be26f84e7245b22e446088af1c7e22921b9d20f0776101c27392070a6a13948f691f906e622f445c8043117622fc4098823006a01043748325179e2dbc19580c31d460c5c77f514f940e29545308a5b229e27ca915ca59143a297c53f8a3aa453152c5128d7b144d487e505921f14c9489e2a58a60a44b281c5318c2913b9488e24783ff084148863408a04a43f296452f914f13ed448e9078b5b224647b41ed521d940e27cc172836aa437298c52a8a19146e3a2c21a9219994626aa776ceed1201485e52c862514bd448e26c91230e4e1c2c5ad921589ca484e2739211a3e622f2907c0931a66476a45ac2e5116948368e69209230a0014905c54b13f548260298a0a9cdf0b947374af595ea2432891cb5b07b213942739207224614d2903cd3307fe023a6e4cdc913c5478e8f18da2a40b02f40854efb910a2a8c57688cb0dde286477d8a36a407280c5008a07208a2812900c34f062547ee26c91faa3ff005401051fd808200ba7eac8bd1faa) (ReplayFast.packedGroup 6 0x4c0c0f892ff261747b413a530994ae32dc52e53059c5200fc0fd85cea5ff0dfc1bc8fb7828a4bfa714c8c11f6e38a49204fb7a606234c7db5303807e173a714c3bb1c51230601f85e711824c0c8c1922d17e24c2c8c1922d260a2fc2981c8c1245a460c2f3803f26062bf4984930b8b9e07dc9835309a30648b457e93058b9e052c469930504020f3c94c5305853a0df257ec01515f94c0e460803f2606173c0fb84df260a4c1e27291e8a60b48b48c18019002a44cc45286e911862c7496b5303918248b48c185e7007e1ba42e788d30c3219dc58983bb2606052c1bf530391a6005c739522d8d3a3ff2739ce730401460e236869b0c2d1d6e3ad8b8e918313644604e8f8d163362460d1c90bce137c62a803f09ce173c27281f7245a15944604c55a502397c8c18e8f14aa4ad43458c549d1f373c4618b0f25ce1d7c38a868b1d1d38a66e38dcf11862dbc5878e28a05740ac1bd53018b9e13940fb88baa307486c5fb8dc71b9e232c46188cf16de2ab45878b1d0ec238a491c89ad126a25d452c89e1256e28745328a3b13ee460c2aa85a515d6082c53a8553175205fc3bc90ab181d38a638c8e291d1626744b289251d46295a97fc29d07714bf64d58a54a5f728747a28a5ea5f30e5c4f952f7811a1aaa97ac4cb14194bce8de85e125e310d450a4b4d8d4e10fc25d8bf1002e44cc9268021114a22bc2d28b4ca5df16942ef403f89ca00fa974cc1113bd48362f4920ca59f33844fc4e9f9d3e25dc4f74e9f92ee3a7c4ec52638b02249c00c4bd197a2498a0ebcb0f163a495c0eb8a1ca597279c0f289d0a40f2bfc1074dad9b5a28528d7c9ef144a21444e0517f91862c74930517599a63a3a87ccdef19513a3e50a8a811b5b2ea45194c55a4ce1c5c52a8a19146e23a42d28ca1153531065188a4b14a2409c6f94b5394b228545198a53249a2d368138a9a924f1ce469a424184260c8412081d28b8b493438b4493969a1ba21b9c8af14fe2292132cc8b0cf62d4a01fd17f09b2139c4938373244600fc8408c40807f00fc26c85c51d1e01cc26f922309ce09941b984930e161bcc37a80ed18aa4ac41914c55836645d40858322892700fc26c85c51d1e124c03a807309be10fc91185e5124e09941b98c551b5a137c26c91c923764b9c926919f0b4a43e40a5837b0a6a0dfc1c0855904a22b0c8db519f942a408c52950f9a1f20e0426c84df2376472492685a525d2156429791b706fe094456150f986f635ac297919f0f5936b62f285c51b5a1bd41dc8d6b191d2b0e3128ac31af536b6397872d0b0236b43554c5589ce310201fc4d9007e109243cca61149a27cc52a839718a900fe01f84d909be146a3e1d2eb144d0ed63bd860483270e5c6bd403f807e139c26c921109be136401f9223124e101c8408193076a472496592b50dd2230c58792c90d161d7c97343b5807e13649034193a3de1ba4465883b25924b6c8c6854b024b289c53f8a0c807f136413284e7084201cc0768407032622ec01f88bf113e01040458bcf01a206cc09288788327137c26c89270e160994273842100e603b424992230b8a0dcc84083b518ca179c36489570f861564297819306fe07448d7812501de43e44618dcf143228dc5318e3f14a943e62ac8b0f163a13fc51990f9147546be1ab83208f87137c21f853509764b3a1dac4d92446249c84084df0e220dcc2039197076a0dfc0e9852f040e1ccc33b87c30dd2232c41d8aad237a46ba974c535233e4b3e0a59228a53309c41bf426589b20992940ca6114ca28e452b8a1b0dd216949675265914a00844608a7f115d084600b82110f590996132842498ab315457751e1a1be293a699cc5314f10996493837304ca179460a840709be47821dac37504d634cc7fa83b4a3c32d24077926514ba28e48f08a1aa4cb46342a58a27141a478626584351209332e6658d7a8f5b478400b43b58b06005a132c5c5124e0dcc1328c15080e0ed42108477240e499426f82f106b2148c8e492cb256a1ba490a88c51196230c0dc877b10762ab458792c91dca147c4d58e8b0d161694103803b0952062c1e1876303a629c4128880b0f5a1834004845aa4cb420490a5229802e09ac10b81d2a40f4a6449384e706e6485403785810a5e2aec8fa51958d3236a21dac927182a17141b9826509ce17d42108073232a0e041da86a909be47bc8e491bb25961ba48ce88c5168235ec96446a9a102023c30b927d0d590ed6493837304ca139c60a85f50b8a108403991950702124c20384df087e0ed48f786e9118a232c5a0883b24524b6a1dac8d724fa420404591f484cb123c1da907d0b8a0de41bd923d029a1aa41348265240d249e26c892692c702544b14927924e1092689c3b70621249e26c9265124e17942e292e906e6101c747922300e601d4940870b0e221bd41d884df062a030c6895199a35a28d2689cb491f26344c10385350ab246ac92691990e2e23a442984eea5db1a042f0526589b24992974d2e91872249a974c4d9084a4996932920aa5cf463451c5265924e171474783730bca488c27392e709be01d420392e9141a289c50f89e7086a132c17282b9120a289407792650c394ba620392e925d7152c52e52e98a96286c51c92db086a132c41b8905163e03bc93d834d06454b9e03983b725cb0c5c188835301d5448e1d69122a5c7)) (q (ReplayFast.packedGroup 6 0x354664983770422281c74d8a5a9997324c1bb8a5b14c2084452a8f81143235440fe834306220e046658d9f1e3d3e061bb8c9314c208447c04fb781e2305a7c0ca0713ba296c52a86250d023dc61c491349ea3281c5308a5b134a24b48a789f31e4217dc2748bdf17ae122c310815d04a2186430e877508da1f747b84ebb83fa3e042e74c9399260ddc75d86e89e3303fc0204ebb89be230c58790791b461c548ee4c9384220ddc3748a050d02230c58784df247d2cde2e1865500c92c4e2d385da9553127c25488ab194226aa49fcb9b1d76085c922486797062d042748aa915ad17ee3b48f1886ef084462a83770c9617ec43385cf03fe07dc841846f25fd219e5328a0b0bce192c62a89f705ca0e3c2e78a6313c227dc19a81d5166d17ee1bb864b042231542fd85cf03fe07dc841846f1c5231542fd83770c96173c0ff821103ee420c23785e7101224fc2738866927f0cec32581f70dd60f0458986770c3247b44cd480989ce218a2fdc2110bce489410883770c96179c62a8808831306242fd48099926202449f86e89d7707445cd4bd7871e0b941b4493f91862c3c5eb4809921a261450489f9139a278c4fe893f066a1bac4618b0f1efa2c744658aad086a2a6c6238b810bc21b8c2d3818917fe02b44044c9380a6324a696c335067e26ca649c4d724152f5e675893f8cee24fa338c33f009203cc37788c3119a2c745ba85030bf705fc08c43778ce208442f38377135a24d44ba8a631416299452c89e1143a137c95b8a3b04161ba446288cb118623345a087ed155a2c745ba8b8f0d1a2f5c1c48707091618cc2fd836d02ba48dc6234bd7968228ec1058207141625d449a89ad07760e24383848b0c66311c0778187064e29c41958345152227240b3816317ad1d6e538855115210dde1bb84df25010dde108875b0dd2179c4658aad06ee27644e7868b171e3aea1bbc37711862c3c4658aad118a324c26f8a330aca45d2649cb410d1626ac28f8e8b0e2e00f425483c909be324c383848b0c6634b45c784391222262445b82ed17fd34b64c8891912fd324e1ad88b698ab170401f46718422179c90484c7a44a1ba4029837791962ab44fc8a030d162e3c26f89fc822f0ccc08b4211859a315410886551f2e137c1bb81570c4219c4496896d134a296c5318a61143227cc51b92f90d0229d47f088dd11aa0b641698cf5161e1aec4958f7d098d19c61bb86211f6e19c450d89f514722f4c21a88c30f4e15646964671828a18846968559192619c2696c1450a6a183c3098d4f0776479a1bbc14520fa0ddc2ac867189ce13941be837b04e23d421bbc5350c260df2108cc55059a170c33884df0d4e18842fa922b1f7a16fc24884950702139c1088d2d24360ddc1dd84e5048222ea108c2110ab2171447488e719422d0438392328423139c29a814b09ca137c21f84bb04224992902d24d0e3134b62ac8a5b14c6295464588eb19ea34b28f2c77b0c05366e5568a8e8ce3315416686211b36137c91592410ce201cc2488495077247941bb85590b8a23a44738ca1168248cc53a91c686ef139c29a814b09ca0ddc9028b4ca4830a5415091e589be0de491583bb249a2e7c90d4d9b8c420d646cd924d2482137c6e38b81233a164c7d94d9b94c629944f092a31b361baa62ac2cd0c96179c32f8661028a136462a907d06f60eec26f921b25021ba44618b0f0a9648e262ac4df09b231527dbca65254647944fb48c180e23ed41d1814d238514ce50d84cf8a962832100c2cd07a200fc2e7820103ee07fc267907d0616230436984990a663eda460c2cd11823ede985837e9183052c8fc8d352589133e9858378840300fc2e785e7059a234c4608201099e234c1e88fb706fd133e01f84cf06fa1b4c0a280770a661262885c5811e353d1e7a38a1a899f0df41bc814507a6477c03b82e10d3e133c36e48c18bce234c166829d1f350b3601f88c1059a173c60a870b1a0e13948858d81075601dc23484e70d51442e14e8d809a0f179c36488d30c310b36166919711812dfe1e7910a8dab399c4ec42cd9182179c01f85cf182a234c6838b7f03ea073438587110da61b2436a83ab00ee126423082cd079e0f345f84e198ace2ea2683cd070eb7295450c868b09be466c3ad8a369a0f179c01f88c10b9e30544698b7f03ea073438587110da61b2436a83ab00ee126423082cd0776137c6e788c3161e2d5c7459248859b0dfc166814b002d2dfe2f388c1007e173c60a8201053a1c42460c8c116fe38649188d0709ca4bfe27388b89c3342041388e1908d211b430c81f500ee1ab40a282c3253148c62728e2989ce22ea683cb7f118200fc71485cf03ee341a7a8c3bb2461341e27284e70d52008437484690a661a04461907d161e341c1bd4e298dd22dfc460803f11862c3c2e784e509ce1aa423685331c5209c494c861905861ab2714c4e509ce1aa4236808d0082008435686810c321c6446983bb214d3866840827103a611b430c82c90d592dfe4608e2914ca0d645318b7f13ee00fc2e781fd13c21ba46cdca5914be19e42d29217126a26b446288cb16821dec67a8aad1af6366c3028e190bba05a423e8f5096ff296452f8b7f1682064a714ce29007e173c46081fd0be938a6460924d1c520eec38c88e916de1ba426f921a9a5b286452d8a611a5a2952714ce29260a) (ReplayFast.packedGroup 6 0x342c6d4868b216e26342098ee49b5323145be8b7b0e0626745128c87189b301414492b88da7137c45c46cb9bde4bfa149c759000a0a4c6268a4d0b3a1b2c5038da911d21b4c4f9906185ca1eca369c64d007e45d482586d3179136a6365914c989b0a4c3ac800520c23134365c64d007e479c039807517921b2c6d4506189b24c1437488c3161e418495b53058dd2230c587864d007e1c6c1dd8d8d08d21264369870aa3370be45e750618dd2230c587871b0e2e1a5c5dc88cd10ee16744658aad1a1623145be8b7b1b4627e46028c87051238444fd85490a9a4182149c29309be466a149c0050eb20a4c26f91a4a5ff495438c522587060cc41f4429389be167437488c50c9a1c2c38888010d92257c30c8469052645d403b83ab0aca43e64fe82e513d122e62b28a0e8eb300142918759244a43e452688b914c143e69128759000a43e400292ff1c3a2e7438b871b17721a2c34b899d12ca249437488c516823c8c3208c7d050e1c1a97fcf2b1951489626c92249e473c8c1e287789e23028404d8f111321489691291eea29b368c503416382c6453297ec2f909dd31367138a0092ff31344bf52b79b4627ea912c005244a286c51592b7149d4ae62a48645114215343ba5225800a437c3ac859d0a66335c37488c51196230c4668b7d1682353458788770e362ab438b82b71c222dec68585511f1a4182773d2271dcd1d6626c875923dd42de46288cb11861dec5568b0f0a3e26ac74582b30952269c217818b0efa202c57f8c3f0386083a3acc4d9000a478491286e9118a232c461875916fa2ab458789311352295c50d8a2b216e147c4d58e8b0826314431792b88eb3152c512898d122a1d6295cc2b325123e3a912c4d9244a00148f0522589b2489495c52d385ca1d8a95cca2b14364ade2ce8c870dd223145be90b70512104c4d489310bee1ac42a492891d09489691286e8a5033e4460752258a9625544c68915244949be8c1926f002d44de00f9136a4df1a749355267949e42de50d90b7145549962349080a4933f74922c4690c393f767ee8076a48748b400b52418082010c59448b994aa1a2c4d2892d11721c5c65192fc958b0f0c56241a980c62a4442681a8a47f1a5421d85da835329c426681a89d3b0f3c1e68afc94df3a745378f8ca46f00142f9522b91b2035a912c8c51196230c5a08d4d155a2c3c7c68c530eb5487e1768c16a437027404f83eea3cf44443268710a2fb014c5004e15802a3852872c49d0bb536368728d8d22f945d60078710a29f21242665135a0fa43961bd8379028a41e27ddc09f1f753e363208f8c8eb715a42b5875aa19b082c34b9064a13b122c2db507984d201da743c8cf0ec20e6c8044d4d96fa18fc243904e9a1700f401d85de9a0f0f0c38c4bc988d2126259ac2911a992b162aa906092f7129480948b98e2e239c3bd8b4111d222048528aef188a2b14243828702d2128c5e490128eb3231446588c316fa2d045568b0f214a2bbc62289ab18a63a2c143848702d23e3a263cb7d168243921bbc6951d0d0b3628f8a5284230cec19e89b083af1a2c50140058422298c0028c5503ae194c16685cf14160754204891313ed075e0eb800506ee465c5a283af248511961d385be86ef084450e8a590b4a075c52f867914c627dc95183771c0e282a1bbc21114c60b34310897a83af0844531800518aa179c32e82cd24120ddc0eb4409966a36020ebc5e713c20cec50e86f11186232c55692090cba24d44d68c5514b2169438587110da6003c24c846509be173c51d874703ee2e3c45c84d90d1a02ac516875903ae10246854211800a131c1088653232d2cd614e865303ee003c2349082898f2cd426392b8966b2e7459a8211249a131c0029257240a156492785a51a0e18845a286670b860ebc0328317065605ac29a86f108a247944624f5199d627ea665ca531bca1aea59acccb042249342638b35113223a49028d070776493c31085a50c0a094427284e7214e09040204ebb96de32845e991c69a0f08448cb8004999708442638005249a371c9218dcf257e499c1c088cb1186233c67a8b0f0ec233ac4e682db19f218062cb83f0898f084400282cd168a0eac921430d98222762108c00518aa19741668211061a0dde2e781ff03ee420c6c08469001d0c3618680050cba0b3495c430d800a197416692d28423001432e82cd0bce3154263865d0b9e341c385400598aa0ddc0028a6314ca297c7a8821103fa0d0c2df8ebb07020c3452c4211800a29941088a0b06ee297c5318975126a26b462a89f719960b9426f86e9118a230c5a087ed1e4213a4310863b219a180433b86850d061864128926f17ae060c0ae8a788c032c7450e8a3b0c0216346234f51800a2994108837714c63d4490489e11416297c83c832b068a1bac4e488cf0712427283ccc55166e13942e781f725fd3d464f08a651416297c52c92171aa319e47b84d45966a2262665cbf7243d324e2aa8553181d001662a8ccb000a324c1a18eba9927324c50c837714b61a041088a0714c231544f98d4509be28dc21a8d5111d2239c5f78ca116821fb454d85e10b52081c7a883bb064e3e060778c469a8b0cac675886711cd00161088c93140e29841bb8a5b13ba35444778761000a0cac1c48d44800b324c1088a07000a27cc6658c55166e13942e781f71c51)))) (q (q (ReplayFast.packedGroup 6 0x365a472ccbb225d098e131820109be136437488cb155a2392131c00504c608042fa86e911862c7498b86a50d46137c8a68a39192a286c62383d92505453662a80050d461a9410085f509b213942468ea90b9e07c48f44ea99f2e183c0a08534972707ec75448e58f8614cc9738d9f25910e8e04a846d0746187c30b82730caa007c26a88d709be10fa2f7c5a517250e8e23688e484c7098c10085ef043600148a68a5d149e1ba446288cb16fa1dec67a8d270cee3a9489a8a4f0b3a2ab433b906514ba148c24d86a312a6295c8e5930f1e0a180c10783a3202544d639782cb22694c5e1008d270009250e2368942a29b098c002872f0e560b2c26c86e9118a4534938c6a32487451c1ec848ca29b2d0418c46cfa58a040485346638322066c09546518c6a4012246c0150d9d0e8e3e3884684c71d0c100c263000a4844100428d9e221cb2100cee704c60014146848d0ab216042c1857d0dd2230c58e83a30402155a1d1c64b229a490c1d14201800a48443668200891b1944146c263000a484414642df8d32192c16f848d24e10a36002828d0afa156433153138652263c10b91eca567081c018428d84c6001414692118cba3192146c00500de0014131828d18aa137c37488cb155a48441ec83d722161cac8998015002e006433b88af171e2292908c6990c964aca146c3bb04c6179c62a80050d9a1b2426c86e91196230c467883b155a2c743b085332566484449889711352282452b8a2b13be169419d916f07b20f5c64a849b09be4b9c5d484352016159c2078a7115220b5412b90ab207a0e141464e638676398c1c58dd6a423136413186cd262631542e784e509ce07dc908531384c61ba446285e718aa371c905886723094ace16192678c32266c2e7514da45a1b3469a44a796fa2d043bd84a684c7098c002914d24ce01bc8a88d36a4cf098c002914d0e6e3c42828c73720a145361318ee6a0df1a843964f1187b20f5c8858afc9bc70cd44994aef9e222622485c54b1471155e1e8911f211914c600b801910d9098e00284d90a62156426f826321fa155a298c0050a62098a253caef188a18ac852802b090e0e040b4828706f2303c12884270c0a129c3054869a29a284a331c4d90aaf1ba44618b1d121614ca131c0051bc6136437488c3163a098c70e852309be41bc2ac8dad2496198c4348557229b2ea451845578dd2230c58e924b0aae21a696989e48aaf1ba446688771c2223145be870324ce351c0008c650c420d7c2db8c0502ae121c4f38557186a21a2331cc650cc64532933c6e9118a37c44f4524b93fa2ea44fc506f800a41bc3628de2a3eb287c6728a0c8d8b1cac3628c64a32b442c8ca4de384c6378a8cac72b00de1a8489ac3d9192941be13180050e6e378e70e84d90dd2231446588c316fa2d045568b1d0632295c26f92e714562bac5278c51135225c44988a1b24ce498421a8a9b082618bc2b385df056a4a2453c4319a416437c802862b258d098e00282630d9a0c6469a86990c9a136439585810b06139c00c91f48d9f005c8f945f387a636e4046431984c6001434c86cd1bc6193431083190e56156437488c3163a49844628b41200a23145a08a7513c5098e26c8262891b41442c084d085bf01cc8374263800a319400286990d9e17cc82885810b0649bc2729211002a0b7c36e848d09a2098c0399194a0a31a6439546cf800a1cdc37488c3163a14cc367806f0ab215f4485cba925cd1b3e00286cf07b249ba367c0050e6e4852328c0050a630f44037431989b20c621d1c0150032242a18cc00526261a641d186cd1bc61ba44618b1d118a2d045be864f0ca2363c36786210be6146c89a853324ce1c1c1c08319003e07bc21f88d70e5a1cac2c1899325650c669258de325ce1cb439590510ab2160c6a380ef063206d40ba85310c3d0c661a783190251492e06e84e524210c661218318a26b1a640a291351fba40bc13883d51bc61cac885855924960054485c90b2265378e2be872a8747001434c83a31bc618642f99319262e006c0f7834316614c66070931703de19d298bc07123da09ca909c7272255378e0029195000a1a646f193130c2e11bc90943a3800a0e8c1d2814517450e8e002931704d20e8c7cd53178d3201dc98ac4690c2d4c4e39b904aa6230f548ef8019002a22fa837c46920dd4c3e5568cf50d0a419415386bc922f245c545530d8196248a40fc81f1d154c162ce9304a6172a64387530595a2248c2db52ff8ed620b2719cdf11c654b463af8a1ea57311a488852b78cb61c42835d06b11d10a4e26f8292a50b1c449008f4b81c2196a149c4e509ce3d2a0b8c27103a5001614980050bd905be0b781710625492651a83dd1471123636e848d0c3548de6079169a2d22a2a8f3c64f24c9080e10181cf249142de50589f725461bac6f888c485270a4c00284d9216d453638786cd0e2142de5288a63145a287420992d09dcb104c50e4da9840e2be2626c14b079e0dfa3acc00705d606f4942403f807e1262369c4510a690a4e14986d3143229543ac8c7311d22fbc5d48f1e8eb3137c95a46d38526001436986e911962ab426f8df28da71d6400282930da636a426c8cd31c3a1c0c358899d124a289464386e9118a2df46264da999a62852369c759000a48dc1498e1d09b2086c35885230da61ba4465883b155a) (q (ReplayFast.packedGroup 6 0x7d4082889f0be1344e825889f09ce13949398a870cb2196c384806506260734070900e913f1cec56f410589b204121d1cd6125b50416689889f09be04145048a5d143628e44fa82e5086a0e8c15c8a568747227c0fa9343241a137c0828a1b0bd2277c51c84351a2627d450483831fe24d141d14ff194ba0b6c4e391531fe223621d1c72b0d4644d2082c89f03ea4d0c2f484df26763b6c0fa889f1a264d0c90684df230a1f0c62a9271268a1bd41d186770d4a1c943518323258a0414272900f008207342e786211ff50e8e39983a307ae490a9a2c1f50de60d349a286a50e4a1a8c191810125894d160fa834d0bd2255c39983a307ae0f646878015238949c6397872b198649c2906c4d91a2607d49069342a5774aec226534389b24d0a5dbc435176d418683088daa68707d444f84df268317c41a591a721be46342a58d5f9abe27ea84bd0971cbd4cfe95f8a5ea67b29743408a64a467292c3408a509aa3493433c8a589a2713640fa889f1aa231542f4933d14364ce426f8a39246610d444887e10a0203bc1a3802f03ee173c6898064a67317a41a39338911328944448a0ca67b07d46a885e9113e0d1c26f933926771f0c96486790c4a4cec4fc8f71139d4cee2a588899112287a99ccc55166e173c27384e5264307dc8fe4bdd97ba176a6bbd1c91f964c846bb84cea66f2b745a48207077648d45474d778c4a49346bb92e6a643467c5194fcb946a46747e5531797de4b5c50f493f8bd231541a38b3709ce13942e7893f03ee010456e40b7816e23da6a8c4df1aa14c066878adc9c572d240778e2aa5b73dc44e85273927e2b747c9819b24330b0c1ed4d51913e35448d3ca4f1456304e51c859d14ba26a44b889311436104c65a92db0ac6159c41b883516fa2b5456985b719ca0a246095195868e47545a48f9324b607340808bbc9aa3482c86f81f51aa20d4444f91a69aa3227c8ca89532342152c5128d5113a1465644f81f5232a482c90c90de8a630054298521986a2469e8c6854b1abf289c50684cb0c6a10d480288db11ba22046888ca119ea2d8c2268bb1178a07540238d5ea32b482c86f889f232a397c4a1c54b09ca139c51389d1117e18d47b886770e660f648ea846d128601cc0a74c4983aa31228cac89f212f437c93983dd25d53f561a3910109ce13945de900f039a3f5244fc4d903ea227c42b91c9212e286c92984df1d9e28e284bc4d9212d327e4e989e9065a0b9464f4bad88260c4c18880c303aa2eb28adc1cd0085425e26f920b099e0f048c68ecf886a2fca365ca130d9610d451846cb94924864365489f89b2227a75dd097153539f6263888b11ce147c745820707763e4a44fc1f50bca227c8e48e7d14ae286c52792531e563a2c4748ca119ca3aa626f92e69cfb07d42f2889f0a9628ac4fd8a25144628b4555862b1cf938ae7e08207064138a67158a3a9a6328543458a1c972737bc5284aab944a1a2c516489f89b207d439c872b0d4219dc88584df0e5e17948ca83d923aa451c8998015114a21b445788bf086a18ac69847bd8cce1c2a0fac1f50f7a4c8462a820114b6227c50c84cb15562e4a704c4cb0cf216944d2896d125a28dc5c784351942336445585670ac61b0495590629557296c52a867909be490451b81f1171e173c650862115552e4e0fa889f1432001410087bd140e295452d84df1d9e28dc4f9843505ca0ae244fc2010be9226e51b86790b4a26944b6892d05ca0cb43f582b90f661d8c1df843b11561fc43bc8c111d6a38243138c0e8fd70b9471d87610dc91ef69908c5503ea08043de85f50ca6173c5c981f1226e38a23ded32118aa08040fa800514c2139427388bb0f7a4c5c33b86a30d4a2bf44ee8a0714b63dc41ec86210b9e4c040e6832122b60ca23dec1f509ca139c45d932118aa00140f885cf262e1a8c3528ea915f91b4e311859d05ca19a496982b9077a0efc43e843b14e230d4734466985ca1b943d887eb113622d42f7812f0da5098e3de81e88483225445341f58402227c9908ebb22da49040fa928303ee4a4c35541f584c60014100889f2642315475d924103ea19dc27286e91196230c67a932b00e64cb429a816d0e1e1c4439286210b864a4c13b8241266d07d633481f50b9d3aee0028201113e3aec2fa8ecf89ce13947674ebb800a0804131889f09be1ba44658aad118a2e0c39983bb2642315475d914d238e4cac0978c1b00e601c454a81d5012a47e413b91a6a66f4cd49978c111833294c60c89f0a66b2814999cc1113994cc660d89eea65f27642d292d313953b4e16d8ed2a65b12dc239532b968a1c442e7829d07614bde0d889c0a03307f480c4ebb8dd23aec465914d10062ab445a91c6a483139c27291f925ed3b3e9949241068607bc1098ecea6530f5c399532787b21cca774c9ed17f63ba44f84ed3a44a3b4c1f7489f8402227c2fa53259dfe306c838489f84c64c8462a86531726173c89b81d503fa07c437488c51706139c4318c1b113d4c8e234814ea54b1a8c952865b0c1e14d40a0816d24ee1c9438752a58d4a1a8c38587110e4a34f48538d0f00824a941204ad987d20fac152817915b14c8610085eca62b4c548ba509d890e427298fc59d13d94c766e98a00a6370e0c4f85319868a042a941c4e7096e47e429a81f717a1453650289f913fa29fc5014d978d46) (ReplayFast.packedGroup 6 0x2a7a365c4df26ca04349ab935103ae0d3464886cb16a640849b481fd005e03fc8d5c4e500812d4e5a98a05146a4d1450b46cba6ca0d340eb935726a2473c0868c9123561b2c9b389fd140646e44fc5367a5f6014a593c3c119d62c9c45a52fb89ce13949b4915b03e2010419246cba39e46ac03386caa35728141729366992328ec4ba89ad14b2297c50e86790b4a10d46cf84cb23562f7465085630ace22ac97d82db05a632429b4c4e515954d9e529919d15cd4d9626f932da6ae075c996936526ce27f45028565259d4d961a39364a6cf4d440eb805306964d9628e8700a6c736bc4e5532da6a24d5c9b0834726594d86516935b14154d7e0338a309ec328141728f60a6bb0f048c0535b947624d44ba89ad139227dc9a98a5e979b2f3452853598c463e8a9abc4df26ad2a9639d8aa4a6af02c439d81d71bd21cec9aac51d0df54d46058873503ae37a437d84df0a394cde99b89e8a6934b4c3f85321a5a61fc45fc4d5f9456357c4fa40b189be02c283dc1fd0b7d40860fb907a9bbb4d243edc64b0b92172c911815884ab188435d40b184aa02c40eb8347264102c63ed8a2b12e224c4504852313ea0b948108a65237e494c6d188e911ce2fbc3d987ed0a9a262c2d385a9116a02c46ee50218fb628244fa838305ca28ac51c825503ae4d4452e8d5f143610d426584e515960754810881909ce22f48ad81f10642277c1dd8e3aa0431fd46889021060d4d4e1c182e503620cbc2ea8bf9077e0ef43f887f917062c7443b88171a820fc453882d91cd14d4656087390d3e44d29a7c73f18b14d3650f8a2d141a4d161e08ecea107192c2e485cb244607fc0fb90828fb71f6c9a253498c964d1e2e485cb244607ec0f89082a643125c27384e526422b2a3edc54b0fb5222668a8888a4fb345c39c8de90a39490e3e988b291130b648b347db84aa075c3ed84e709ca22fc41cc1f715951f6e12a81d70fb637a439c8a271112279c4fd84e5159620e446d8a750c421724859d22320c349f44cd861c907307543fa8ad7065a27440f884e7117d1f6e50f8a0d086a27ec1c481d70fb626e428e8a270e024bd41a589d12552012441c88189d2b0d5437e47db8e721cbc560869f0d42490a008c333002109569a4825514561f6c9a38d5f94ba282474a838305ca0cac0d880d106062e0c1a588172166277a3edc255149e28ac9a481d70e02250c4e387db1827137c99649438a2e304a3edca0913ea0e0c1728a2b0baa034419783bb06061fe45ba87db10a10956830834721be4d342a5825503ae1c0428b934913f6289c50f88891abe250a9a6c54b20c24d244fd8a27071218d438388db11022d8c0ea84e7166141862a5934913f6288c4f38a270b3a418453b534984aa1ce48858ac1226a095439c81d70dfa0d1c12a88571c3a4d2418c534b87b244ca9a4c54b11aa27ec96989e6a68f0d1c4fa425589be09549a28a09149e29948df89f50b3a386a12ac4df0a464d14504893112e226a45158a4f14ca28e48df92530b3a368c47488e717de1ecc3f68549131613f417582ed0a9a03bc21c843b16922b743a8874d058e1eac3b883db1e260e140bb836d04aa1df29a2d20b0a9628b497385652687368c99dc8e917de4a72996c4e709ca403c8ad8b3098e302e40b580ea8f7b305c27e466f94ca494c63841f5a37e49820ebc4d9020b04140fa81d70cde179439a87bd0e1e1cbc68c870b09ca194c5a2932d197605b47fa533793fa287c2ea89ba8d8b28344e88a1f25ea26e421a86c4a2a710d426586c580922f72337d15303ae19bc36252a58ec23cf2337c1f50bd6137c08287351a321c2c38784e709ca34f415092a50cdd1b1636285f0a5b728c44f489d322b228ca962c9ed0c4627ba939cc11139546068c08a268d8b04140fa81d70e6a1b128a9c1d7020a07d439a872f1a32227c8258cbb096e1cd4397870b1a92454a0ebc10503ea075c26f8c278bca17a48ed933f24121a0402989fd139a27e421a85650996309a938c7a7114e1b02906c70f0f7a003a8edc5e918aa0d1c27384e523fa07dc04291270b9e03845a24bcd93ee28744f08bcd13913d86525859d1ec1075e26f81d69c6728044f68a51144626fc620c3c10ba922e64fc89e5259a17544db41d7a4e2075c620859d00ce282c4fb8a3b143a28b41728413099645da033c59d0d023f2c71988b90826132c03389fd204f33ac6f888e69c6727a48ed89e4917327e445c8e329f97287c81391f483af31040fa81d70bd6292c4f8859d140a0b9426f8f61946a46746b0d1ad1939075e26f81f5020a17c439d8c4103ae45f268dc9cf14fa27920ebc59d2412014c4fe89f921b210d42b281d719b131060fa8105113e137c7e58d1b16a7354470e8c4116a6188c6b0933701de483467588e911022fbc65091f51ec222e427f8a0e9ac328747d18a2c9a373f2c6b084df09ca109468d92719426294492a8fbd9d9e28c268dc10503ea0d447de8d1b241b27f44fd89f923b7159465a4fbd8b3a28ec50e8a2d082610d42658905175a03bc00783af169211a48a94d1b8b3a227c3408ceb11d2220465085dd040e2b747c9819b07b602542698bc90c42196468d8fbc97932f248ba4fcb9ac2137c0fa8351020a227c525859d03ea041444f8a27142e28d48d68bad1c56003c1d7915308d23f2a8a9d1db029d3fc65b08a329ac3))) (q (q (ReplayFast.packedGroup 6 0x1cd46f485f1191a4b6c444cba917de21cc430883b19ea10d465a84cb13321524385844d0b3618844448bc4a5b722941eb8215064f0c9c0778e7b9002217427f48a5802a006400b88a4991b292c50b8413175239ec42e4901869a293c9a089430e011fae0fd92590b0616042078b8b262e1cd4387838125b61cd41728e95265a4c8417289411202405c4d88c8d0a9a0a8c16d867925a61fac45387f1077e1b044d78db6a65b0b9417889c317f21fc4385865318314b6e39a82f1265a28d499b913307761cb433b86a51d2a4b6a996c7351d2a29f4996932f92c224844cc9353137d4cb69a4926c991b405c66189c094fb292c4ed8c8d14f94c5e49889a9147229744b89353138d2e2e2ac8a2717164d0c516508ba62e28325c5d2591456287c2ac87351716422c97a8a0d086a4c344e882db1bd2315493886770cf21cb451283d70ca6499a986c3551ab1422e2ac87350b06160450f8a2325ea283421a908b144a139466180152507005c45f508b8cf2188c35d87a7114d2e2e39a83831d2a27449548b8b1036288c67a870b0c42194c6088feb8cf2289274ac34b0a3a1bfa5c5c38313a24aa45c588f2881f07ec92c8559081e28244fd873b154a280492589f910ba104c73dcb7d1fd519be32582c2881f07ec73d92590ab20bc420780530bd619bc68d873b1bd1346e70d8a648cdf0bc43378cb380a6327e39d8d2a881f07ec73d92590b02160c39c840f0bca2a9437e834d1965103e0fd92591cf60b942ac82f1261a4cb474a840f1462283c1c18c9e881f156492c82e51cf64cb417283831a3625844348a13124226644eb854d10ba21844328435065a2e0c41d8aad0ec20c044d7840f0bbe0e2c6079053043e422c3bc4d1b8e720bc438590d92506188443e8d1b08263a7a996ca3921b6286a986c7390b0616042ac8cb30e720b941c1851d1a2e17ac9868869137e21745c18bf8a61b49b43f8928385e21c2c86c862114fa4cba936c38305ca2fe447989b09d731ce46954cb385ca271c64a83831d721a846594e6d859e39b273dd25914562a9439d8a231cf63a544e88c8d210d3a5639d85eb1d2939ee39d838305ca26e41978d2b1cf6274292cc70324161c0c2ac92e705ca1c0c400885d23bb2ea429951b9802e475494f5183887232728b7c3c114c5459e607877115161ee40658303060e0cb40f54a9f877e22d20fdc0b103f6169452a859d145204142a59166876339a417ec63903ce2b420fdc0b11452152c0588a37140e0bc450c84350a4628a44b689a5125a04145308a9f14b607ec2fb9167082633c441b8b7d163e2b4c27780cb02ce0bf41d8516794c23ffc5264a9f8a4602c45038a9f1a251dbe349876ea2af1c4c8ee46cfa2561b3a83ac33b20e9022600d8088a16702748595029833e40a205ac2e9016935463588d509eeb0cbc7ba48f596a223d258cc4ad163106a670881a88f5f02743d74889804a22228a5c32f22953b4e6968ed2a24701c4891515581264a0a89fc33b22ad419e04f90669d730cbc75c46cf869e1b3a1b2c43b06c905260cb8148a16700948b350298122455262fc58518bd30a61788c288da716a4369501d8b4a45ba093d13f024d246e172891a8be71a942f9501385ca49b24bdc4f9010d11ee23d897a88d702542354f6188f6404a770c50d20390ffe1ff8ee09e272a446078a710da62a2a788cc0f1bae2a2c2b392589dbb3b3420c459785020a243a785970d8507766eb877d03ba1d32713c3bf035640a2667d0d1260a077c31b8dd7181e1a0c6678a8a957b027404f83f08fef194c2e547bd97a623146ab8df08f5f06ac2cb87bc8da71a1410685dc87630e0c1d887f70fe22e0c5518aad163a205c9828aeb0a920e2c31c8c0f0ef2117e34290530bb90ec61c182e5060634840f381df261a15241c18c0f1522109c5458439076220641c5845f1122177c2ed90530cd31a0c538445f8fc21ebc27e856308bd0ec621c8bef19420ff4575845e83f702c451489f3146e295436985230162344c4f98abd065a27741958a550b4a296c0fd86210cd20eec6918a67248107ee76e81f103f61c4469e83b102da47e454a46d394b626944b6892d0da6293255ec0b1145228dc4f982e514aa16943d88aad25a61fc443e87b31132206452d86790706148c68989a5125a0e2c1818eb51a42032c0ea8e271dba1884302825104b2096c3348c171a46178c55e92409dbb075c2e54e2794b626944b68a4d0c464c1248bc0cb0a9243440ef930d00c6303c42389168e430f0c3904deb8aca389a689c92d12da28a451b89f314c64ad417283830782368c47488e717de1ecc3f68b610b4e16a490e854d1e263b746f54bc9956a3e2c7ef4a9f81621b2e39b8f111fbd134e3259182884b02bc12f40b189be02c20a7c9e51e7e26da058d35701621b2c9a88a9f03ae3ffc7b0904b265a0d4c68984e5250a1094384800f075e2f24234814f0126134a7b0cf6100cf4d7c03391a519c2284a7b0cf6113e13ffe32985c92166172a54fd3510d964d5c05881d7147628b449a8975135a297c54f8b5314a2167450e854d0a9210d465a841319e2158c2b38837106a2df456a8ad30b6e1d1c7ff8ce496a7194c20485ca953f4d4405886cb03ae482454f8653268d2a7e9a8935714be48249b08a1d099628ec21a8355145a29442ce841319e2241441a80ef15aa) (ReplayFast.packedGroup 6 0x2fbc67a8aad18221b0480e8eb10a9a12143148c0f1b6e2a2c0d583bf02661dfa146d20d03fa0a349098d36851b04149b441dd9c12286208fc0b100ce27cc51481fb14c2457c5268a5b146e226c2ac81dd06560d141a189c513ba164c50c84350826047c0248efb107e2f742db87610cee348c85441dd8162019c4f9915f0ab2281c0ee828d1716103c33787111e96304a5c5d04b062a0c4c59a800f0e1249120eeca4d14b628a452a86230cf228dc2b3856312da269449685930d7622ac454888119421ecc3bd85b70b722a3c1768ac7081a0ab40ee489b8162019c4f98a2903f629848af8a4d14b628dc65a8a188cdf0ebc991800e881f0f64191810118250a36272828d081e474429a84e708da22ec8ea925a881f48c41ec8a66851b0c540f7923083f7468c058c1fb01621564033859d0b4a0a344fe89e31402280c3378a05081e2e2a42dc735209519be2f29082851b07ec2d2859d01621564033828d0cde258c69d8c911136344c6138b531466296442d92569a27258c69d8559146229446d1885b91d22fbc42d8b609137167439f889b0d9e316449f8ca59aee46ea648c9e71bba4c7c81389ee8cdf02c42c085830cde02c42c18581068e139c272925b13260f5c980466f8b4a279c98f89ef1dfe152c4fa873520dd0a362ce80b1051a258c69d866f113e226c36785e5068e3e4c810849704311b3e2a58a4e8cdf279c6ee8aa5263d0a362d280b10b02160c689931f13de19bc77f41fb8162019c0fd89fd13c60a34502840f12c6282c69d86811f262d2410380ef1c4a2d82207c0b10b02160c83883d71f260b24396873524150a3644f920a83f702c42ac8067051a103c0fd89631a761b3c4f48a3b146a3e4c6d1868119491b3e0fd80b112c634ec3678f931692081c077855909fe21845f78aad11d2368c3a346cf93ee0f0472141fb881e02c42c0858303f61b3c39a89e9226632441eb912a8d9f15642c085830e6a38ac90686cf192348341a3910118251b3e39a8c591d2a323436783d7192138ae2ac85810b061cd477f8cc31fe530de311867919b2304421c88ab11021ecc62885b905da153448341fb8162160c2c0854b13ea07ec64a440f8162103c61b8cb3913e32ca61bc9631a7637745a480ef1c5628e45329253186e262a715c347231a14cc21a8e2a9bbb152c4fa440f8162160c2c0840f1a27386c687898f15b9103e77f8f8b081d0a3603389e7051a226e51680b10ab24d0a146c0b10b06160453e81fb868e0f5c0c0cea123d9019e03381810b4a29542ce8a4d140e28a40fd82f10a46344c2c085831a6e1a94913865324d637720c0c067145228dc503854b030216bc0fd852305e2344c530828d14b634dc2c1858105ca15643ef87e109fe03bc44d8a550ca646e46eec4e724f244dc45d489b8ab228a451b8a0705ca1f7c3f084ff01de1d8c3f887b31132460c4d2892d12da4d4c4e2854d0546152c53086791bba1c9c6ff889b13b937fe1a491449bbb0e0c17285490e161884302825704b6459a0c0c0671452281c0fd852305e2344c2a58a61051a296c2ac8d3705462934503838305ca28dc4b689a5125a0bc43d987df0ec6327440187e110fa10ec27f83b114e20efc0c0921c851b34dc35087370519357e528865314b134165fc89c8864f2fe44df406783f6019c19349679c9a299216fc41901e237fa033c2df0b4a16742ac82f100ce27f45058a011406259c9678a0492cf17946ee406785be258c2d2859d05e234144b3805300ce46345188a33147217a43f5c6530fee266c30c406785be0bc468280530b4a16743f580670bd23ffc8cf8a5880cf29440338a4a8fd70bc402987eb0b3a1cfc6af930d23c1357e2a593169a0b0b7c2d2859d05e23414552873b1a5645f2682c2f10fd6014c2f591e11bba220e2a58a568fd74d344fd42df8b0616042d2859d0ab2341416f88830e6a357c3f58a01140641bc8384d5f946228cc83791328fd71fac39a85a50b3a357c90a930d20de28546f289d914a610d416d927107ae32ba90ac735198638726afc0150032005c4368e47115d1fae39a87eb1abe16942ce932f20de27044b28925133a4d4a837c6530d4a0b0c3964d5f802a006400b9017104600d4409935291070b7c68285830b020bc42a58d5f24290b7e2c185810b4a167470d82de8dbf1b7c44186d885bf1ce400a8019002e22bc16f886c9c370f5c2074d058b0616042ce85591aae288c6828a2b1a371cd47234d0594fa19bc51386a5143e0bc497a8a0d253a10d442e8861168220ec53a84490c42101c9359279153919be337840e9923005400c8017114a32d44364a7d802a0064941440f8e7241ba193c1fb0ab24964207832713fa281453e8b8ba59e282a53eca090ab216042c1873520e2330c9258d0525191fae178931b1d2a4cb453e432783f6103c5c592590ab20c9c68d87eb1c3628ea3f5c7eb021a386c52f8a1d192232d45289027984e3ffa3f5c2f126b64d743409026864f07ec2078b8b05ca49642ac85810b061fac1938a35147244cc39a92db261a283c4e984cb05b60f5c39686770d821ecc45552db8e6a44cc5188cc31ac328cc50789018cf24d62193c2e512020d3490a8735261a358419384351752336443286770ec21cb41dd83d71c763852193c8a507ae1cb46358326a42b32541eb8ea124292406172834d1202)) (q (ReplayFast.packedGroup 6 0xa4a303ca2b0c421894303474797de4a6a303ca250be6365c44d8a9314f9103e39a910c851b289c5528a2b03f628b42b2828d11d21d7c55584e50812139c8f9413389ce04ca146ca2703f628b45f78565253507ee49387392216226c53e85830e5d047e08f860703f626044a4890913d2279c4f6931f13e227dc724856519b2103c2a6828c881f24244c08bef19422d845d580ef040e322419289cb127a433475890c31f6d07ee08f860703f61c0c373806715921d1c528892112c2266451891a52466292c20789d705b61ebc45588e90d7a30ec38f862114920eec6c684e524ca2fb23d7c2db065a15343fa8bef194213f475884390e2e23ac4778cf50ec21b0435e8549181642ac5c889af07860ba43d74c0b8eea303c4508a8b0c8e0ba4573440f881e23a438f83bb0696299c2728bed89ce21b23b3c0f50e991d1e564811f0c0e07ec3a389191322256451d8a350b3a1a045f684cb1f46188431b8639189a22046058766989b22ac36082d3111215ac2b48dd6911323a445588731112166a3b3c4130996167444087f51a222b4c678844f03be10bc2a68e690e22303c3b383811516426c0254bed8e8e283a591c1ab0b35222638f83e50d811d1e626859d1592181c5f68c8d16461d1c2b286810a9a32d44448d1390e638441464b2396a22c8c5bd488991021f345bd888912fa0cb47af488999422eac1038bef16c203bc68988891362348e1a683249a270cb416d81e50b3a2fb444088530f9a1fd47a988f5076208c40688d66991b16745648c4d17da181c64688730e8e1594340854d196a3844488828c8e8f16745f68935135a287465a8cc70ac6159c41b883516fa2b541d8874721ae3392646cd1117de32846638a1d16c22eac0778c8c998f10d46784c8d840e3222626cac90c0e07ec08f86e700ce46742ce8c4d13b607946468ba921222b4a646c54d14be32344748c8514a6455c648c3bb1b1a139432c926509ce0082646c1e5065a16744d089691252220442987cd0fea2fbc2dd854911ea2d8420680cb01a203bc84a89c30ece0d340268325040e45ca626c11f0c0e2b248ce854d0b3a2684494821b235a285c27e84130a9221744308b7d163e20ec2db8ad31856112c144903697bb2ea450b4ac9823e181c5118a2d144e1a047e5492b9f4a32b2303c1fb023e1b9c03387350e1618849858607149228c452580a31425181e0fd86e700ce1cd4385930b0c42047c3038bfb13d2279c70b89e48c0f07ec37380670e6a1c2c9858621023e148c5648e1d0c0e358451a48898f3a1fd47ba4607959238741ac892b113222ac5ee88890c0d309e68a86bb0cf22762303c911142a181c33c8b8b85a61af2444c73517162222303c54d0a922fb44c48a150cf21af435d82d90986164c3034bed807a00e401d8fc097bb387439a8c8d142e2e2e2ac8e170cee3462495ce1d1102214c3ce87f5194224ac5a88cad0b6e104c4c48a15139e3dd454789b7040e0d54647492b910224ac2db4ac9944e289433c8ac911562d4e97a86ba9593328450f8a250eff367c50641fba30e047c3bf9097147228ac498897113524cf40fd8a4e8eff047c3bf91a68c0f33643ba806308721f74423845b0c0e09747d780070bba2fb498245f38be605348174a9382964a64983477f823e152c3bf492b8826285a3bfc6e700ce288c3bf8a268be71a9413785f308de187a337c46d0d4619ba45dc59d0bba2a4c3fe489b87a64c423fec59d1536176c7528439082d1dfe31a8a1f14ee236c6508fa913a20d2c64782071eca2ec20fdca5d0b3a29948df854d19b210e40fd428d8b3a336421d88ab11d21524390892b0ef23be460741fb8b3a1c5c47488811f2a1ecc17e854920ed047e3738067023e060639d9072823f461c146811f0302293c5158a39237e15342ce89a912e224c4532849b0dce019c291854909ce1dfc7958a570e2e2b9c47488e705ce0ba45f7877b03f50606973854b03011dfe236869b09ca2b240474181823e397c14686e700ce288c0c0846d0d3619be56491f8891b0c8c6638328851b461c08f828d149e28ac51c91bf0a9a2994373806709ce12344748c8514ae102427288bc891b139c51585490b3a28e44d489711262214c3fa8bef1f2a1ecc4c584fd05d203bc21c8a8b181e139445e8b7f06460cac1a6884309da49ea146c54b0519103e5f7886888131c6c38b83bb0cee36e2146c11f1cbe1b9c0338a1f14460604272828d11ce2d0453a862109ce47cc937827118990a365d0875f077619dc2738db9117d047e3738067124e1ce4885811f0b06498c2468c94823f1ce4493872f07aa047c64a41fb89fa10e43a688450ee2116c317860283032aac51283970ebe1ff4622413388de09c4045411f8e72249c39791df07aa48ba07fd249146102c693f8a2c80cf02c4503806714c60f0497140678162019c4f98a2901fe16742d28a4d14aa489c082c65308124c0c5a940ff8162019c4f98a0712da26944968a371452148c0fd8a6122be296c08f920d051a277407f85591a6e1c9c39182a303020d144e2810514aa194c98a41058cf204cc66c80f301e210ec21c8a71182e202c12d8eb122e230fa07fc0b100ce27cc0fd8a6122be296c08f828d13ba28dc0828b5314aa19e407f8345138a454c50c40ffa04200bc60980ff09ca22ea099c67905b6336427f843910c2) (ReplayFast.packedGroup 6 0x2dc1e88b4901de0d1c6478207092a20f41878219059244842ac87c309fe21846cd92c8892b02dc08f86e700ce0d4424a83d114cd125608f883d016e1b9c03383d12256125413a829111811256373806707a22d241bf917923f249da187c3a718f102de41e847b023e02dc058894323d6254c92685650e2e23ac67a854b03e74ba452e40b7816e047c3738067074e20f4353847b068e0c440f981cf039a3f74842837d15ba305424883bb16fe14bc0778495097610a4280886117de2ab4474830f14be32dc52c430fa49a24fc5da91a4816f11ec08f86e700ce02dc39f8943068e00bc47b9101215e004c59a830f06f9250e39f8942926f2c3c90240b789ce047c41e847b126e02da49fd24d0e3d02de1a3802f09ca02da49bc6e700ce0e9c8e081f9127e40ac60a8491092a1b9c033814b09ca47b42978b4c907b1b9c033811f107a24dc549c271152645ec34d801702960df48f3907c95271a74137917a907b1b9c033883d0cdf17cc3378a93260e17ea549c5f3002e477c549494381620d4437f89430a3920f623d86e700ce047c49b801b04061cfc5648fd501620d44598883d1287152c4a18a4e95931b9c033811f08f624dc101873f03de3f52101c27100360e9c8428bcb06fa051432d92e5248e080a49bc11f09a7139c272893688f7047c23d84d30d53179439c8c5889a7047c373806708f60f445a480ef068e323c10386a907c6139c26984e522b64654810858118aa44842e786770c424bcc4488ca10fc222ac28091ad086a30444e746bf83ee05c2354c34726721aa223dc11f0d7e11ea54ec07103fe2b3249fd07d00ee051481546bf8bca0d1c354d02109a70d1c1f184e7235600ba23dc28d0dce019c08f81f519490a363738067023e07d4146440f86a60b7a1f1c5e906a2125a16fd07d20fe0c4c0ff80e100ed0a361a384e709ca304c14685e50c9640847d591fc851b1cfc49f83e283eb04cc1d3834723b6408460a8b45028a3eb2099c6531829047e3738067023e04cc0fa840f25cd07d609992e70266047c373806705be27a45528a351476287c4ac899112321b9c03385490a9a07d4519828d09a615ac2b485930b2a339c23d8a7107863a2c47588ef19ea1d8435f8f2f07d911ee2ca859310a616944c889190a46202c73483930c521afc45488b30ef61d842f783f10f6611ec17984ee89a724644c88959143e15342a48c7309a61aa44758cf507ee283a354c1ab18e623b443b91050b35134e50785a519ad0a362a68549115623a46398e8b0ad615a42c983c314e2339c73486290d7d07d632984e51b02139c95c86a882671b9c033811f03ea0b7c14681330a96134a2fdc98f1a1e347a269c67709a6297449387391582442c2c18c9489a719dc33c84d314ad14ce41d85fb0ef9134e1e884e709ca36e445e4133851a152c3738067023e07d416f8677267a2994795864b09a648b430b86190266325216fc677154a103c2998a5f249a194c16f4533881e19dc2d786790d0235446af82df8c2e1864911826904e22a72149cfb504e907d63738067023e14cc207829303ea22ac14682df0a96277c74c8a5d0bca49f2299c11f05260a340fa88e911561b9c033853317ba2b24265875f0d820b6c4f04bdd8ebe47aa299c1f50a652d4e3108873103216643888381208d14ce474853295932a9452f919d190a1c7c6488a52951b14743d7c34b1b390fde26583f685bf1b9c033811f03ea23a416f85338ebe28721fbcce70d810b7e207853283eb0b7c0fa89f717de2b220facca1051a07d416f8bef023e16bc1498b530f5e0fdc21a8c470bc203bc1038d2287ef16bc5a98bef1eb2214c5a8854d19422c4c68887cd139e2bbc19682db1d6215241fb8607151a13ba589c4391625181e3b28c0f009a078411843f799421fd42d783f70832181c41682e9135e018a5a9cbef1eb2214c5a88ca10f3a034419781b110a230ac08d854901e20fdc5a98ba917d215944f04b5396a63ac470047af90a6152c5f78f5916a227244bc89b10aca1eba149c293023d2d4e02792ff08310b7e146811f0dce019c16f840f1bb925ce21a897285bf1b9c033811f081e0a345ee85af16a6277c16f8bef07a20d341918f8114350b7e6508eb112e224c43ce8853138e49ec06881b110a215241fb8be905bd2d4e650879d17da0d545a98a1a97db271c42880ef07a20d2c1914bdd8a960a325a9c4350bc2081c6474b2f880e112a303c5af1c023ac44e743f788720fdc2ed41f5851a181c5f781f5023d1f6e2f280808c0f1b9c033811f081e181c650828d0a9629742f287db25bd2b262b28e408c0f181c08f828d17de07d60fa8aa5233a2f720facbef0a9607d2303c28d023e1b9c033840f0c0d226e2c1874787aa1cba303c54b1d722972146c11f0dce019c146874710e622ac474889b0d061a04516840f0c0e28ac2a7855112aa263448a8a0d25ea2f1467381ab0ace166a44dc89b0519181e207860691371d7c516840f0c0e2d4a3a3c6e700ce047c14689e717de1d1c37380670d0228b4207860714560a4c4e882db065a0e5c5068bc511664a743b08ebc852717a4149835525f51d1e08f86e700ce1d1c8458a2c8e8f0a344f3840f1456181c44d8746927b15442a78ce691370e5c49e89d1065a0b6c2ca889a927b17a450692f5086a2cbc849489b8d7a340c1f842938696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c895832113a60cac6088b5319f120c62c185810ab21ba44618b1d09fe03bc1eb93128ffb1ba44618b1d0ffa13fa3f9c4390cf21ba44618b1d1eb2231458f8b51119633d440082ed05d62a2c60b8789104e03cc06a8edd179d141e2be84d90ab2387437488c5119623345be8cf5155a21dc70887f31232287c5198a3521ee28c48c889010a9a32dc2838ea50c46103426186bd087a0b6441847f389b215642be82a30fe51ff607788cb155a2a3c1038fca84c71ba44658aad19ea23145be8a25144e288c3118d1d184619e454787fd18221af4782882d05b2098a3f9c6e9119a21dc70888c3163a232c5568cf5118a2df44348dad16f61dfc27e854d18a246b43118679151e304435e8f0505b21fca3dec9e70f7a27ea417c2a30dd2230c41788bb1832281245dc6e9119a21dc70888cb155a33d44628b7d1186387445d89e713de25244848bfb258a278c4f689e91dd217747528b130a9a0b64782923691771ba446688771c22230c58e88cb155a23145c18b7d1c3a22ec512892512ca28cc5248a0326621534198838305ca23d648b8f0091771ba446688771c22230c4658aad19ea23145be8e1d117623d49698a0091eb1ba44658aad118a2df43118d1d19c630d482f81df1cd21f041078a8e905f1ba446688771c22230c58e88cb155a23145c18b1f16fa387415183d3105e289c4b48929146a294c4f88a4b0a9a152427f8aeb066230d40d480ef11ea270c6ff89da905f1ba446688771c22230c58e88cb155a33d44628b7d1c3a20bc4f389ef129224245fd92c513da27a477485dd1d4a2c4c3d3854d087613fc16c8ce71e0a303c07a8a8a905f1ba446688771c22230c58e88c516fa20bc512892512ca28cc524854d09fa13fc17e843b0a9210e46078a9301ea312c545482f8dd2233443b8e1111862c744658aad19ea23145be88bb105e28c427f92b3151d2aee1038328905f1ba44658aad118a2df43118c23186a314482f840d157643dc65b85070a9a130c607882f08792aee68e81df0dd223145be862320be314461a8c2306b2230c58e877b1eb213f427f854d1246303c07a87d5084e375c12e867d157522ee50f8a230662188c6568d1d208a19e40ef88ba91eb079447a84ed232541de26c857d0ab214bc033914d0dd2232c4618aad163a471c88e8dac9f6f4bd45134e418e1e39043854abb8c123edc4bb452f87a614bc55d91ec8eff287c3bf8a26a0df2a441de8f0ca083413c8028a4ea06f04644bc502f84ea3e6a813c6a126513fce1eb929e9ebf26047af897c9fcf1a949944fdd976a293a7eac3d722913bee8b68efa9f9b07dc2e74bf597ea41027e5c3d706513ede2518f609f6b45d400790989f53282496989f49f4b295c2cf8a4e9f0334f43884f758cf2292a7b3c74321193d4e4fc8a0119ca27f277dc1970e653be62d391829d7b0d141914e958e862d32726ca39143627d46fdc4351bf62f4a253c6e9094e2312721c34f092d39066a48f669c57295452d8a4d0c46286451b8a550146296a283c6230a0d38a65e289e49c4b2954526862b14c1385e0f289f29c1306c44df4d9b84822a826c6c59f210d35de00983289acf0cb44d84d618b02160c00c493d899621c44548ef30b362f142b3893c9abf16743a54d23886a132c9384cef8a323f9a0b7c16f036532d62cf9358994b4aa45134c9189fa28d2149c29306fd32364f88a271496270c4ed8011142d30ae6158a26952b2a54572c07315c931e65168a1d13ee27844e4801114a130ae33d8a24979b11ec6878bcc88f70d2c23d4bad975a271a609c28d06f1302e8588a5297eb139c1358bed89ca02325eec2691f2e18725e6c34b1912264c1914bad93860f744df4b998e6a2d361e8872e95c33f344fb4ac98592187a549c92512ca267453c4943924225844cc8a788087040c1a680431cc924fe068811a926f3a942ce84cb1e8a104c56992ab089e166c10e90b284570d4c115490b8f6a07aa460cd991371226e4f18c69136520f61aa822a8d9f4d8c4d9466b93f23a644e644d3941628b44fb82e5179912661a58d58892b4bdc6f2859a88f70f346774461a46a26aa187c71109324442177d2c513e10a862cd8b9918e500fe26f803e851b0a841dc420382062b820fdd30b0e15010e4c9832480830104021832483eb16745d6411f8776422205bd0dd18e500fe3738067023e00fc05b830f25cd02de01f8a1f016e242a099c1fd238102de01f80b7146638a451d86e700ce047c44f81f5146a28c431183a70b4a0d1c18881d50b7221f444a8937158e0eec1289084816f00fc51d811f0dce019c05b828d1462492437380671526134a05bc4d30266227c101403f8dce019c08f847b107a00fc44f80b71446289451581fb145a32141a384c711cd02de01f86e700ce02dc49387392216226c2fd40b7823e00fc44f883d08f61b9c03383590a4602da08ec739111d02de05b8e1d05e2152c4988a65237e25c452b8f2b15ce321447488e717de1dec5b084fd0c0a02cc21c81c705dd02de3678e1d05e2152c4988a65237e26a452b8f2b06ca1c5c573862f0c5a23a44738bef0ef62d8427e854d016610e43b88c0f0f0e109c0e38c3e807f125441e847b0dce019c08f80b7061e19ac1a383d1191e2d24460801b003e07345fa919520fe2ef42c08461023a448438084b3007d230608f86e700ce) (q (ReplayFast.packedGroup 6 0x153409e80b48afb10ec2be472785b218a435e44839bee2d4435e86bb0906339a36ac3d50e6517ce1ec91d5228e47fa0bdc8cd10ee230c58e856709fe05ec2cd459382023af22c0c62905ae1af22bec56309f90ec601e8039203625620eeca1908262932092c4d9007e07740928f1e83bb13640928ea9040216047f384df03ba04940488a33146a27f437488cb155a2a3c10383d7223a1b544f441dd8402409c0ee83d3040244ba0eec3d3040217cc0928091012a1604890867718d60b145fa837f191e0e0419586ed1196233c67a876109be0a8c0488095123225645198a3524ee4a9c4e981af03561c9a092c201204e08047f38201024a02544729328824b08042c084f909b208040ee80670762164c0928a050dd2024404a857d1185164e04880950d4a194c93591ec824b136427c812503ba019c1d885af04020a8c37488c511962e0c67a87930b261fcc0ea933103fa276499482db0cee3d1450a47f3840247b49498733058e475a2c9c6e911862c747ac88c5163e2d444658aad19ea169433c8a7f223a32dc5758df70b2613fc2a687f28f27136427c914d00cd1b562738582876308047f383b08a632d442988a708763136427c81dd00ce1ba44618091012a08041d88a050afb1b5460c43b189b213e409281dd00ce1ba4465883b0122025410085230afa292466383b10dab4ca42738c6b07ae160e190931906510ec627c86e911962ab470e88c3163a2bac7ac88c5163e2d445be82a3076220ba2bec12509b213e40ee80670dd2232c5568e1d11862c742918aeb1eb2231458f8b5119ea2df41518679151e37dc3fe856701061d5c3e288470afa28043118f0520ea083a0eec1250b06296c2f984f903ba29522c1c20112060b1433b81250be61ba44658aad0b061b545298731971e285a36ac6e911862c747ac88cf0ec2232c67a83d30be60d6427c82a3012202543898df70e62159c2b18083101e3e6c1e5837f070249dc36a47318dd2232c67a8df7155a230c58e8f59118a2c7c5a882a30b4a2bac2c9c56714e2164c9558e688e4f304467c86291b6d1b1679883f68b071ba44618b1d07a613fc0778091012a4c4a1d8c99d14a629244f78567076229c2092c201024a16063508ab2824b04941008fe707ae13645138a29040213e40488095144a355c3de8679265244ac6358321068a1b122bec6790dd22314465877b155a32dc5898c3f1002096c90f412589b228a410084d90be628941e981250d421cdc3984531a016486c6738a91070a0fa2100c4d9007e160c2c0820109b229f4298854b192914c610085810b0634dc00b8d61002a208c40980350afa44cc26c8a7d0ab217ec83885310042457c77f86b985ca2f4c1988383118a230c4678e27155e2e0c58e8761060613fc27e80cb0876349407b83bd0f2640fc7344531840234dc2ac84d90b02160c53e857d22661ba44618b1d09fa2ea427f88c5170617ec8388017002a35842a687270a621ae44578653020a4c940ea8b7a8d731ba44658aad1186005c00a88231a1e263c2d292d30fe63bfc80e86b88e4f13642c0858314fa1ba446185fb20e2005c6b08015104600d4687898f0afa44cc2ac859d106222bc4418eff20961c9c19448838dd2230c58e84fd0876233c3b088cb155a0b94198838308be2aea418c59d1a1e263c9698c3710133bfc35ccb291c291ade01c8d24840313642be86b725ce13642be82010be620c403346b7840214bc441880904022a1c26c85590be615f403386e9119a21dc70888cf0ec2232c55688c517062df41518c23007a1adc48c8b5314691ade01e83d70dd2233443b8e11119e1d844618b1d119633d44628b1f05462d4427f80ef1fe610ec5f686b90d6e27c498d82e507162abc69246b9865645146e346b78a9a0a8c35c838b0d6d1ae65388d25036215247348ce7070a0fc235bc0ef03560efc079859b07de26cc35c86b71bfe49ca5f6c0ab17d92aee37488c3163a13fc4628b1f16a2233c3b0838326a60e2c55d8f0098471ba446688771c22233c3b088c3163a232c55688c517062df464884fd123225645a9c9e90a9a0cc41c182e518360e2c78081d501962d4c518865316f74c0c3fb4b538b3a333a404c20109b215f42ac85f300ce1ba44618b1d13fa13fc0778ff309ca202255dcef71a49220e10085f30afa136403384d90afa287c3748f6511052a1e1eb86a50afa4c5492f84e709ca085c54348839186287c2ac87a68a5f1cdc86c420189b200fc1004215918a230c5a08b1d0aa240143198631181e200427e82ed05d60852283c8c3110616942a58fa8894f26345128d571456129c511421588722a2a100c4d90afa141c100915f25ce13642ac857d0a0e08048af852f00ce1ba44618b1d23b908062be84d90ab208540338abb0402152c72642018a0e080435085810e6e1b7c15e91509577287c5068dfb13cd0856283857d0ab213641e98abb21fa489c27385070afa1a845a982151b9d2d4e28384d921fa15642be83d31576230c58e857d0ab2152c9304215842a43ea55dca29143e355c50689e71a8e10d45e980ef11962ab455d85de922f28a45128a23202a28aa45dca2913f6288c4f38e2313a1141e26c803f0a0e15642be8a3714b6295433c85a519b62862283c57d20ee13642ac8507106228cc51a90f70dd2232c5b78cf5155a2a3c10392e7241a) (ReplayFast.packedGroup 6 0xec44c28a051402278c2a4833105fa1534607931d18960ba47888a8b0d0a2c4a0a0c46d0d46024c30f84e713362f447fa412793f61ba44678761118a2e0c1dd89e7117605240a0833105ca0e0c91281d506920c0c1f582cf048e030c0d1831f0a36049a0a0c9e71e7a26e2082c17b04020c640a089fd03ae1ba44628b8306e604143fb8e6b13d10dce26c8141143e05ec1009051146a049437488cd16ea232c556913307b21ccc33b8a3120ca081c194832101de04044dd885113d244fc1a189d2828305ec100831909b2075c7ff8140829327ec48989e6828305ec18c83730cee080409290510dd2231446588c3119e2c7c67a8b1d0ec20e941d88b5102820eec2f9872507b237dc82590711f1615f42a48331071615346739224828305ec10086e9118a0e941d888cb155a2e0c18c837309ca05242538a011332414452581770dd2230c58e857d11962ab433b8b13118a2c7c5a888cf0ec233d45c1814108d2183c8f481b922ea1c444f6838106620b942a68c1b0d72120c2cb848b22cd05060a08534894f19dc6729065040e450c194808b1ea64ac423486150c1e074c0ea8c1b22ea27920a4c1251f0905060a081490cb618721d2c4d902f61ba44658aad06320dcc33b91f514450dce100812503ae414426c873309ca17cc8ea83d90dd2232c41d87eb002a29f44368cc711490c66337817a861f1ccc81d872e84c704ec1b7417b84c605ec773427787b2451c10ac015008105ee10a854b0dd20804291812504c6085451c830f14120c641b9869f0e660eec24d86b114ae075c28385490a9a05ec54e91f904ee07dc810831b03a505ee2d288c510020bac17688c325a62d045be8971126226a4527851502f64104558862f251505ee462877b081a0e94006884d02f50e96206800d0e92211c5388f6104b21a3c55f437384c6049464a83d906e6318c5e989c70b2627d21b9c201024a098c64a83d90e6619dc4658aad25c10c6652b85a512e224c44d48a5d1a4e1aac37486790936231446588c3119e1dec5568761237a2c4c3bf421584c60c3c26c8201122a26344aa8a1f145628944fd81d71aae153c2a88319042a0cf4198833b1372279c72189d0842b0e243768897042a18cc837906c863328ac5fb8318861f136413181250402148c89083d10cee1cbc3a186c90d3e17ec983814b061e0dfc54a83a5039e07445668c8f094e0cac37688cb155a152c970430f82960f541bd426384c6136409280670402448436583d10daa12cc25b8a5b146e38ac9208535028a2d14187840718aa172c0e68a19065210d426580ef1209098e092820104c614c41b98a351fbe2ad49a5453194a63f7c55a83d923aa451c00a88ae86e7098c10081250b4a14c455a8731140a1e4c2c183bb03ae0dcc26c91f903ee4084891831b23150dce26c8373156a28140eb892912d2268424d8a4b0a2a1f044ed45158dd223145be8c51119e1d844658aad06761e148058063109a05ec80e8dd682f7230c58e85670a2a05ea3e0c34323f207bc10985bf0532091a3c9c9f1183238122c1c201156a098c50280930dd2232c4618aad1832139c2c1473184c608042988ab501261364092912107a219dc41789f117a6232c55687308a63169410081250a621e4c8af8bc91fbe0f6470390708f2717cc87f4531a2420f447ef86aa86e7289c7ef8ab507b229f2131c4d9024a080429186b10f26075c131891912b2287c51990f713fa1ba488e88c51196230c46789e916fa1dec67a8aad0ec21c9c5478373093614c48aa873307761ff44e982db19f2407419d87bd82c23a02298ca330b4a25644c889190d6228c48c8840d0efd0dce35593272265098e26c8793040204940eb83730936098c37488cf0ec2232c67a83b10f7a267450187c11062455439983bb109e14c43fe89d918223cbc733484f86763d3c72189d88a631a1437488cf0ec2232c67a8531215211dc2648c27001e41ea418c2010f2604941b982630f7a1ba4465883b1492331c50a45838e66307c2c147c1933a1ba44628b1f16a2233c3b083b113de0cc41c186b90a9a0e2c2a4859519d11ef6291849b0dd2231458f8b51119e1d844658aad19ea1dec46183b10d62169433c8a8f1bee2c4c8a6877f8ec60bb41758eef0f81098e26c87930402075c3588a250f7a0bc4131877f067627443fec1fd26d11dfe26c86b10de2232c556877e8f830bb41758749001a1f044238c3f04b20d84733820e86e71ac4355873307b247548a3801506e514c64678761118a2c7c29888cf0ec206ac686817a8f271ac4092820109b244841e8867722da20bc3c989e9143e28cc5e988cb119a2ab45ba91bd040e323c19480ef10a226ec1a4913f13a51e4e26c812507a21ac4100912122da20bc33b86e9119633d46fb88c5163e1aac24d8793144a24944b289ef066215343fe84830c421c44888847707ee28523c9c4d9024a0f443588201224245b441786770dd2232c55686ab09360d642918a8f040e323c194832b01de213c41887fd238e1ba44658aad0b4a342c67a8727162637dc4628b1f119e153424186271e26303c3d287929063136437488cb155a1ac43bf482f874e42145aa8145029a160c8e181d1101f0a4413a47fd8dda233c3b088c3163a0f442b381ab09fe03bc0c391f906520fac1c08d6a8fe707f41a783108dab1aac36a8afc8f27))) (q (q (ReplayFast.packedGroup 6 0x26ec4e98a0f143e004451845fb846e29022e3c3451cc9163e32e8be088f7415c5748480880715bc747432786962762186c6b507e10bee1ec801485230bc41c18301052249b4965429585f62752148c327144504ce7f58a2681d705540da817481bb0e9c07580dd01be0c3a06ec29101d604cc186801b18e20a5406e865b18290a561d3837d20560a5460a430d81d6006c1d3892f00ea3ed214fcb5710dd03ae12a873b0e6a0a441d38c15053e00fc099834706220c4c0758c7100e635241be837b0c2209c43098b3508f60f3c5e684e10806162426a84ba8267163c60a8653074e04cc14f862104aa1cec39a829118e20df41bd825107760c3452f8a5913c2354485882411cf10c36926871911ce23ac3bd8cf521620c34605458f874e0c3e1a38312853f305412a83a7061e2d1433380e7053e410c37b85c709ed0c3e2c78c150eee1e7c12a8c1509b20c3c2fd86f517851e7e12a873b11920a441d386f70de60c4414f8051039e2cd432c8275058209323bbc3a7210a0df40cb834706261364818458f982a0e9c03a8347053d11ee047808d01160082148c3a706a60c4c07083111f8a00fc06d858f0522073c3bb8b3508f64a1413a458f874e163a3bbc3a706a60c4c0708b45182917ee1d38311062623fc59a80e70b1f445c842430f874e0d445e5927506260a7c06f80e70cb23eb40a88091032e09d48424255874e1c3a11ec52d1bf23a9a10ac22b02de30bc11e8956826f284c3118a14806b35b45114015931e00541dd8d0f065100560108afd006a385419d801517e21bc44618b0f11ad006633b8e98802f194c7414015802e006400a8137117e019c8564137806a38540108afd06761bc44618b1d114a019c4cb809780da021a01ac30f042a095409b8bf10032005c00a809700422bf437688cf0ec223145c1903f0fda0bc410d80350bf6218c9928383116a200418180af0e8911765c38c46861f086c18742558436008457e8331061d08561dd8f84834715bc6f684fd07f211720c6c3311d4504de0108afd0dd204dc4618b0f031a1c5446b418d91862c3c687898f150a1c6a09bc18d026e1c5a0c6c019002e00542b2855f117504de0108b9d15f904962ac8cd8808b04d40d383bf0ae203cc092818c80870b9409b80f1018a3e243bb87f8808312042b78de0804322940209133002e005400c81a30042010c8118bf08087005c00a80190346008426580410a6244cc033899700da218467a894b117a1cd468c870b0cee0952020c0170032005402080430a2e405c00b8019002a135c45f8d0f131e2b7477f80d10346008445284cb1046204c1a58e1503620b6c0248be90f3e1e7467a883b103221cc5e28e99089a23646d7859b09160a2c15b83951f1d010e00b8019002a135c45f80451a1e263c288821518be17ec56e80430776218c77f85d5202d085600c8015002e137c0228d0f0b1e14420d1c015002e006447284d72266343c4c78add1dfe14c410a885700ce025c0d18997114a16942ad90da842b085480b81b1002a005c00c88e509ae44cc687898f15ba3bfc1978bf1120623d445e832920e60f6a481cbf1042a405c0d888e51a1e263c56e8eff065e1cec64a84d7226623d619483bb174239448a048e5807e265c00b8019002a239210ac34d0429239629b88be842b006400b821491af006400b801517422ce445dcfd322651b7e37f8be30e01134636f84d105350646275803f1a5105be1a98cb91cca06440b748af88ae1a343014883932a019c4d6486d8e6225ca427cfa11f711346268807505c120c66d08a64905f28f4522862b147d20262f58b1a8ffb49d403b47eb8a3213da3e0c63721c11e4e51687858a6e00fc523477f820647123acc18f03691cc641a86e1963a01b236ac1e50c6a3e82368cbe905aa033454846cb885e10cc53946b995a21af47828281043a4a2a337c4e122b60c422f9cf151cb1090e29b8a2a846f14ec52e412d869a039428c86af0e0208dc12183210be604b230ac537144d183e0368a168be7198c0b745e3989213ba2cbc8e319d516464cf8ac88b17067429845838dd22c2c5d845318b16019c2c840ff81fe28ea28ac1ef0426092a283c2d1077a3c0a052c33705d20292259ca470a762992253c0e706a6146485f812c857f0ec404a82bf17d61b5a1d8cd8517d61b8214fc31320fe039c14f8076874b019c4ff41a18e461c940d0400580ce001426b803e8747081c2f1437384ba182a18cca2d1dca2942093c127144d0c3e687898f1011091e31886330ee108063ac81ea8347006400a8017115d05ee33c8fb282930754296406789b200fc0334127874628aa092c7ed1169041634f874280cf137c26c831900ce05ec1008105024a1a8c39584e50e86365c368843f11ad04961008125024e05ea0a0cf211925049e26c8105061e13948ea83d923ed04160bd8105024e194c6cb4127840204940bd8319020a0504351873309b2075c093814913fa28c46ea89e882930ec410081250282126c82881490dd2231458f8b5111862c744658aad17062df44668201024a050482885f70a46068c4d08a4b13e24c6c2ce833105ca153447a8c1a8347126c35187330776050437488c5163e233c3b08b51119620ec5c181a313da331c4f241a386620b941c59225207e486c83141498dd2231458f8b5111862c744658aad16fa) (ReplayFast.packedGroup 6 0x2e34044851317aa2cc450689d113f626e45f681d50782012419c81b123b21c6a0c0c181024a07d40a785eb154a135c30941258e7641cc0fa84d3029e17ac552873b07620b445008985121a27344ff89fb13fa167471089b500920ce444f89e31b920f9c44d81250e1e2f441c0849b0ab606c403685b510ba21945be8b830f462da484d8ade87cf012421a856f0806336c3d38a030cee1f2441a864d0a5a39b422642d183ea053c2f58aa505a2227c30942d189a6053c2f58aa5113e0b446fa8a3c85a32a940a785eb0762227c420873b1c4210d4659870f070204945e8849b0d3e2ad4396855907762ea442e886110ca1f845c1883b155a1e8c3b08aef11e6247c4f689d700920ccc02281b10a7a11341f384c505a20b544a1491f886a16745d8895b13962424024833903621db408d8119015a247a4adc2e50fbd23ce4df89b111e626ca092c43517c60f6433b86991fbe387409245b5886a3efc5d443b1829e17ac5528bf68523081c744421f86460c845ab895a83eb07d40a7873b1866087c0378ab505f5087e0fa873b0302087c2da80c909d6053c2f58aa50ab214745c682910761087e0fa873b17e216d40fa80c9029e17ac552873b113e0d345fa821f10812fd6552873b21b2387210fcc33086a2fd433b872b0ab2327410f89ed05ca28025faccdb0ab201bc55a8277a3aa09da2dac1f5029e17ac55285b517ea2fde44f866497eb1cec5f8cb4d069a0f44191819d223d16d60fa80c909d61cec839814f0bd62a9439d8bf50cc907d62698d2909d6134c39d85b501ba2fc429b8a4705c207d46558ecf145d07d626980dd13fe291c0a785eb13aa104c27589bd06720d1c5de81f503aa0e04582918f18d12fd628e8b8c97e30374552873b14a249545f88e8d1f792fc655280dd1402134c51e814f0bd6275c4df804913ae26fc19c8347177a07545f845b589d6134c5528e030e7616d474684d3029e17ac29b89d513d600444de45b589d6134c0a785eb154a2fdc5fa89f714a2278418c81e5065a16742da4bf7947a28bc4ea89eb08260794582887d1b7e2ff25fac73b20e6053c2f58aa5108215bc10f917c852313ac5d4885d1706087c4f68a01137e0b941978290843f2ea44308aad107621745be8435082616747eb8bb108962b4c10f86e097e331bc0d891d897db157c5104bcd9d1228ca56fc119123f03cc5ff48b9939e2ea44e9489b93ee29445058dd913c1210651889fd13d237644e94665942627944fc8dd9139d184e5118dfd13f5134e26c803e8763184c4f4414f829e1cec37d86fd193e2b7c83983b1069a147455280c909a50ec60a7873b0dfa0cac37d8c9f187a1c3c1c08adf20e619343108aa50e2619944208517117238cc1d8889b13ce28946c689fa9137104c74f88870ff61d8444d8d9924da26d245cc8b91419210639d86fd069a1cec0a793548ccb053c39d90730cc91b864e682e513951996332803f05c119961e082958a6e27ea0a7c73b0df61bf41958c9f187a0d7c387838115be41cc0ab864d0c422a9426c85130a320a540a7924f24aa167c170866513d2274c84389fc8ccb493c1e083c513c626144a6890d139a26d47d3881911d23ca446c8539203e3b62170c3c113fd0a5664f873b0dfa30f437d851309b20cac332864d0c422a9414a8e0b146229445098c3305c22f3426886771c3a336a14ac4d91c3a0a544ea89e1139e274c2ad86e0852b136456f829513ee27a46e889e50dc330cc1708bcd2142134214ac4d90e1e0e0483981e5052a2104690429593fa27fc4fc85b90dc221f20a7c7131b7e1c6c19588e911ce23bc3ce87ed0ec23bb444d814f123e28020a7c7cd1ebe1fd44408fa11b92077c0f381e51d3e0b941b5814f052a2514208840b1c3d2fae4ec89cf1982274a5f1c72d033e1caa5e8c0150a621a845604bcd9b2a2ad25e5ca0b05ca27da1d8c9cb139a26c462089d0857f0ec415f85ca970f0b6c7144b7b961e32125adc2c104312d5e00d821896a716a440081c50bbd2cee2b78da296530ef41df838522612c6e7f388f524bd2c2e6628cc31676005257ec9e91ba2159403389f6959b14dc4ff8a47142228fc4ea867b0b2d20e600f88389593067c2984abb8bd2320215fc2bf052e0b82557c0e1068a0c4a54ec7350e5e1cb48b68a95897214c2543c1b10a4a166a542c55f054129fe2b280ef18c129f63258e3c8b2f165c74c499f833a00524cccc9f07f70fec532499783e2173427887ae931f0ffc25b8618929709c42e4890307fe4202489cd6302da4a6206cc119023602b406c47858d361a7400a45b58b762a8c46584eb0dde1e1453140a5980623145c180d10c722f3c0688337006616d4052830902d23f42482c68321ca1aea054c0a911cd240e30c84b70c3923fe27084df0923186430f849108e123d627184e1011523961e6903891af024c5ad46b985fa18e435c48c9942e286c1ee8a12917f161c00a48bd868e40840fe88bb005e2f0c284810a91770d1c0178091033608647c948a58a2e1be428980850a1200ba1bec27106f9218e34b83c70e31208e2d3880089cf4534503418f8026042c0c7817483ff172c2e481ff083e01da272c4e709ca022a047c67b14b5023651e8a3f1a3a2902045c08b011e023400a452189ee135c29048138a8228b23cfca290a82290a3bbc56f14891bde0338a2e8c27)) (q (ReplayFast.packedGroup 6 0x368c91040218c96194c01081f3036a11b403286210e7e388426b83ff02aa17ec6df84db09ba022c20488e70b2223aa1ffc4d700a6226c95f41f3836a194c236802100ca3e5c325862107fe291499e91cd03e6229c5878f290e3228e41dd891311e90ffe236806507fe27ac2a089e689eb0f1467343ff836a192c31083ff144e3f8c4e844b38efe270a1ffc6210c9611b40da854114823f8c4ea41b58042194c23684b282ab195c51c40eb88da194c2f940218ca611b401085f281c706c44e3402189ae01942368f970ca6192c31080e30a32137426d84f10116008407586f30df206d4395872d201e042c8dc84b507a24462075c08b00ca11b47cb86550ca6192c31085cd080643240e781550cad008686485fb0042195a071c64b0ca601942368f970c42137426d808b01c6170427a8701069a43242fd8657004203ac0c7c3d11b7103ae1d9818f07fe0f6407543ff8e660ca488c84b507fd038e7cb882501c61faa412c4db09ba192c032846d1f2e194c31088bd09b6137404590c90cae17ec01081b5021620941e883bb25aa1c1c46d88e117de1d8448d855b13aa36bc4de491b8a7623c65d48a10904b1cb437a8322836b02441ec872d0e661bd410f402182ae19dc35286a323aa00840bb88f125aa100c4128d53036a355405084cb0992130c014895119cd23c609f9298917b022c325806508da3e5c32a86530c421bec2e68403219207540e681cf0cae055433b86a50d461c94010832922f24b540da882593e227ac4e589b310da27920dac70711b623743fa8cf51a424cd20aac61f08e2024c25a81b522420ecc0aa8175018614ec4f5891b13fd195e52e8a4513be286c43689c68b232d0467a8a75170e272a207cd79145509ce26e882480cb23c41f186570caa0d1c59b8065204222ec01780bf117a022c207840504e60f5c2c88b1a84e709cc01086a30c3d23c6329864b068e2cdc9a7446d89a6137c32980670c9611b452e8a6514c246fc65f446d89be194c325846d0c4223c437488c51682136447fd005241523c603388f114b523ce532933d173d23c650c8a63204628da44fd1bf12ce28e244dca0b13f2408c4fe446d88da3e5c0a284e5253209c489d861f096a2dfa236cf97028a139494c853508da2dfa42cc55f0b89210627c855b108246723bfc77f007e3d22044c103069a255c044816f238921060338a408eff1dfc26b8a348eff1dfc26e8a5f09f2285c8ce84d9148201b476791b717de0f044748a050812209626d808a8eff388439a86d514b91cee0728b668a0b141447446d580ce1b3e29d8a408cc7040c1a68957025104ae1d7831282530c8c09581290cc6038c0d946ab8a321bfa31ec82d0a7a018a309cf23174117562ea89ee8b8738bc4f0458786a229a21aac85f11110c761ea8014817b0f445a6872d097245b4355908d058a3e6c1bf83ab017a0542165c14f063a255c165431d91ea0d5410142cb8a2e135c271834d0efd06461968a77072e1b5446d414f89ae137c72a856f063a135c26f88f50322395c0a78e030596161c4dc8fb717da06c42cd886f161e0d2c64d8a668b0f14dc20989bd01a213bc42c87a310a203bc1098c88829f137c26b85f303ea053a165c19118f2380c16589b917da27448248a26859714dc4de801113a9053e2b7831d09ae137c270815905962b2c0a786f30a121be419183bb221a47ec56691808597135c18e856f0322137c0ea8e571e920b2c4dc8c2b0b0e2742165c2cb0a6e19ec4de89d50b0f3a649218be48adf135c26f8511819217ca287cbad1391131631e83991fc1100e2018d671365100e197833913950c7647a84df09ae0c7417183bb080603248ea83d116161614385872b0c4219dc72081f52302143c45987611c1e1314367450f982238dc61344c59e7a38ec4d844298b0a3c6a201c4df07cf135c2f943b191ea029c47f431d89c6138418e85870b0a3b84947431d89ae137c39782e38e6a17ca168c6a30d4a0052165c1811449053e0fa815911ea135c16882cb09be053c28784291cae014c17186f5221a38348fd42e38192493431086ff06461c241dd831d08c2332a0a7c0c90596199c5a284d509be13840ac84750b86188435388f509ae0b440fa82e30dea1c2472b8053249a0c7447a8ccb266a053c91484bb0ab23b844788e88863b229c58792050776251c70742e38dfe0b2c2e1862111ea135c16884df02b207d4064910d0e1e0e0499f82e30ab21444077831d03a609446a8819109961aec45588a90f3a1dec85891ae85c73abc99f8d510322132c35d88ab116222cc3fa88770ec2383c24a8ca505ca2b9c68242d1810a1bd490642cb89ae137c0ac81f503220b2c15ec2bd13710b2e16582d08323064450642d181923d22165c1b11aa2132c11e89d513c22a144ec423d89960b6c74c88ab0f9a344411e415983ea032432984d7007e0564723873511ea138427182d124463c7446989030c3211c4356807301220b2c0a8929926550b4647a8653002e42044128d3d1b01056626b815920961bd404288f482b307d426b86530b921fdc7ff922301ba05620fac4e103e90af629b89bc83eb07d410988f483eb17a441e80c90696014412682e3057a3a847fb808a830314dc51f414f827e36441bd819b0a21049622b9102819307d4269814f0bd61cec09284f901923a340c080dd068e) (ReplayFast.packedGroup 6 0x29a22c2c585117d2a763198c731d163e3c4d54a938c7e18c45244a858e06019c534c53b105d18ae3158a490c822a4a315c6330c56250a4d8c57921a5265e50a862b1425264e5ce8c8492cf00fc2f949479d7628c2253c0e50a32129c7ed491b9236065415e491ba57a065400e491397721a54819490b837e07a244dc695160d15d62ba90ee8ecf12d45644517868e0c8456e819b1fd9140e0cd810a874b15ac59142958996339c1fb86c30d121de43e0416582ca251a044c5170111059614a84d9123624140b24295874a135c50289f9052a27344fe889b00ce27fc43689b5122638821d2c9e313f20a544e680c914124b543b385190a2626d44fe853b0a060e923b3c0c914124b544f181650bca0a544e689f91a2e1c04505834d136a140c26b89fc8a0706c4196890d130a253421a85650f4e235443788150aa2153c77983eb078a1d9a14ac1650bd21ebc1a588550a2627e44fe82950a2627f4505856513f210d40b28503140616360aa84f10b91140e63988e917de3284281858d16e11d9e1978a7522822e441e18a78852b059424c80671d721cd44ff8a0507fe334403641659402251c14a806713fe05944898eb9140a27e41a5806713fe167467786ff136a144c4fe855b00da336c7aa88650cee280c3b0853b0e5a28241dd870f20960e046cc89e282cb0a5403389ff02ca03244854165939a0a5403389ff128e28144fc85f102ca1bec73f851913fa21b44da461391b63e344748612852b0a5406487671235258e7678d5d0dc11d9e26c8946843f258c69d821e8dbf0d2c36f4295928e0a5426c89fe852b280450291d31412282c2af86810e2e23a465088eb19ea14f47528bef128e24344c2894d052a273499a82db219a3ac426b86390d8227f46db87711f9e2c4c3b34947807e383a495c5190e01246e48589fe852b282c26989ff0192246c4748bef052a07d448fc9fd00da27e214aca0b09a627fc064891b11d2328450286811ea6135c14a491b8abe01921d2c3a514150f7e25683de8cd7132c60686c3093e0f7e155877883c718e40f18eca82cb2804502821b05b6246c33589e302ca28246dd93331aaa22ac1c0888116de2d8c86581d51842281a0b2c9e3140a0b6c10d8713121a26144a687030e6a281c865833b15f2232c46688cf040e082c67a8b750ec24cd43608ea50c72130c3de891f07760f7c1d08321065205941a280ef022a26d2335ca05043628044958dbb14121cd450390cb119633d4335491b8e262814500859d130a253434186851236281c86588cf0ec2247c1c08947072e2c9462e8a08928f28143418685123628042ce89e3129a26145028713140e432c4678761123e0e0419d86770e86251c62e8c7a928f25344c287132196233c3b0891f0702233443b8b750676019c4ff890d03aa078c1888317068a030c4da8b6b03620eec08a8733030e15643bc853d1e4e303a48fc33b05b6399c1f8817d1019246e03389ff12271cd4485c53b14112416879890183ee09ca47fce1d14d9238e6a68d32917b18e41c981e71f3d22be3448d068dc316742da46b989962972337cd0b1e25175675a8b1880c3018435c453f8e0623fa05ec0670179138e2ce89048927032454e415383323bea0a8c59f1201037e2d288ae8117037c04541438286022a0a3c1470115041e083808a81b7036c045414d829a022a060c0c1011502ee05d808a817302e404540bf817e022a055c0ab0115007600e81508037006c0a942bd80360542085c01b0215049e4fd8133024d05ce19c8fe482df0f644c940ed89ae138c47a84e1057a0c941918ff30426456c1e891d522ba03b47fc866f2042255c0b7849322362ad41db40ed91ea0af419281d1064647540b9853f07b2138c1e88ff322ba0eec10984d7059603b40d985d512ae048a2eac0670baa3a5c20180670dda169446188cf0ec61d843708e0f1da64b4c8c089eb1792209629d89f48bab28944e085d5140514fe7cb890282e70af419184e3064a23d48ea84e122b6135c039817306220b2c249cacb0842446c2e786cd085105ce15e832511ea3fcc8ae832323aa0f4427184e122b6135c0b9831507662ad4165911b1595103e2368902857b23d4271806702120af41e88c8f03a242d46b542bd904a23d426b8103010a16bc15e84d713f6019c70642bd8212138c0818ee101de23d40dc84d709c20af4399832114ce496c33b86a3040e103c24989ee881f019c207833705ca1bac73888c5119a259451f8a2513b224944118f5b01a24a44894853f1c01103e4d989b113820b946968e70857b23d40dc84d70776475420780670579103e033840f1cde393a207c06713ce22f455a840e917b0e0c172833112aa245451386eb1c0e3c0446288cf0b4e03145c1876115163484733903f1215209647a84d7020602141658a2900ce3a4a27ac9c3136238ec4da446d8ca620942368a45145614fc329864b01d6298437488c3161e232c67a846d1f2e055c31084f501d6195c32586530e862c2a27aca5d148a26a44b8893114ca4cf44798f8309ea1af2412c4d70cad1fae4718c0c8df34164606465781d6194c236859114c217368bf86e88b83025404885311fcd1646522855b147103ae0aa80ea89bb144c3d743ff8ab6132c2cd853b01c507ce5208a47036b28448118a2e82ab00842f484dd09b6265c04540658e2e)))) (q (q (ReplayFast.packedGroup 6 0x2c24361414982921d04531860b0df616bc37488c516fa104418c904b23e110465318a1d14be1d0430586fb0dd2233443b88cb19ea23145be85af09b2412c5238a5923e2188c68e84110b86075433586af139119ae52f8a1d178a0b644d6893512ea06c45d6853d0ac219ac60746fba41a294233fc5a305d61d8a305c60b1416298c4fb8a5f25461d045e5867f145a1bac4628b8318361bec7238a5103be079c1c18303119a21dc4618b1d135a24d44ba8a1d09b2021c7558a471e6a3bdc216853915111bee30589f714c61bec50547cb8f7607aa33fca0b0706298c37688c517060c0c065867f14a2391c37dd11d14b119fe5058a630dda233c3b0838b118a2e0c75a8c1b16fa0e0c52f89ad126a25d445e81df0a9239a46078a8b1fde1bb4467876111962ab422f86690bb610dc6eb460b8e820d645318a5f135a24d44ba910d14a207ec385870f14b218841c09111074e167c23b89f7254631ec375904503ce077c46288c317061dec3e58a2d0ec60ba4305853d0df5182e2cf87750ee21f743a683f51542182c33f825c8f9715342768f8712451b3600f8b948cc718c454e4333a19a1a5c1e1888c83c7157c52041898fee194c46985c9131e18720acc05302c904a6094814987f64722094c129139203240a48793143a278452f84ad14a105260a489f7120a1e4a0a4c7930252272450e81591476078c2da80c914ca052431581888293078c2da80c90252272450e81591476198c0a48621031329944f0833305e201244d6897503620e5c53a88db11be23843ce88770ec23bcc8a088d90552014c0c4466383c616d40648a6514b2278409489c9066628740248159147626b449a89750f961f443e78b4116ea21dc40d81b1072e29d45cf85511de6450446c86310c6603cc1548a788293078c4f08129139228740ac8663112620fc2da85e514b2012451d8435171e11342258677097a101c36d8b47059e0522331c1e30b6a032453289e10252272419982f1143a01240ac8a3b135a25d43d1876103620e5c331914111b20aa40298f0f0311198e41a8ad503c61d843d185b50192299452c82f113c2287409489c90092056451d89ad12ea2e3c80e80530d1a06220f1c663143a056451d81e3106a2c7403686fa83c704a44e48a1d02b228ec4f081e313c2287409489c90092056451d8435165e1f6a331c9e1025227241998a1d009226b449a897514a207943318a650d9a22143e887f916d208b464c8cad0c7e19043b883971f1241543a646cd8fc228740ac8a3b086a13646df84fc8cc7032452f84ad9d5641220f1c97314bd06261cb8b9f1b3203cc40641298f260d344ab85191c422e1c2538189019217943668a650cc6482426d81291e3204049378b368313255c2538b871c4228740ac8a3b13c2297c2da873f09960b6c38185f10cae10d42698a471b7e01b493888610cee20ec30c844911a6101c78e415982b2135c516415982b213ac044415989ae27840ac80c9239105664e48339145a287402489ad126a25d452f85b5099647240ac8a51063241247538837107e34445be87a30fa61d8445581e30312325c6d78e99056612b46eb4bad95c6297a5cfc1b10672046259bc4db04e609c45ca8903166d2e5630c861d096e11c259bcae5079d29ce52289d50c6a3fea1e7c379079e0f3400a486d868e131a37dc4d9148d16d62da8a2d0302134c52c85a509ae287451d8dbf19b51b5607980f114e516d62698e4a864f284463b89bc846f1cd437d4181846e19dc6a88b3716461cd468c8181172a16120c0c2370cf228cc11b8d510cf206040338a3f13822cdc59185b50e6a1bf436a886d064d060611b8d51166e16d459187350df6019c28c8180970f0d344954b37966e08da4cbc1931b4908de92685b50cee297c0338a41046e1cd462c8a830776019c52084b313e2265c51a83d102ca2e1c50b499795060eec39a877f132e39fc8c04b7f9e8231ba5b3ca7b15d2430a58dcf770901178e5be8b1f0bc616ea2dad24d0b691b565988a168b6b2c6c36a87350b6a1dfc71084d3030319e40c081328b6b19dc36a8735172a34642c2855916ce126470e8b7f040e2e4c59886790b6a28ca5c9ca170b6a28d25bfcee119112d9e36a867715060f440b28d190e6a2e542c283bb09a62d9c5fd8b7f0966285c5208a35170f01b4952886496ff2cc433c89d9147e28cc43689c096cf346439a8b950b0a2e3428e8b63920a17c25abcf751491129e1a984a68dab2c8c36a8b379aa2019c33c8da4966319e450a46d59646493436a8a5e9647297433c8a569637354452f4b19868e39f256fc5130be52b362898acb807e3c52549c40d0b752a1633d8aa0873b0e7467b8f9c884b035c00384248d0f41ac23f45738d0e15cc5c0498780ea199c4c349978e561cb41e98584928f3f3c3f088cd1b9d19a63428668917f2f8c5ca8014906338745c98a13128e294218ec69f063a1cba331c5190c560d3471087010e7238742f58957094e20c445f85191cc227dc75d866313d122fe3158a7511b6328445f8a51059637ca45fca7511b6328428c8bc713c2198c5f548319426273c5e389e48ae315c407984fe8c57265c5428703106222fc71286e911862c3c8788703150a20c44618b0f217638744658aad11362a4c2a8862a9593177c15a85da954b0d147e24a69825a255a45fc70309a6) (q (ReplayFast.packedGroup 6 0x269419d809b013a1bac19b88cd07022dd418b831101860d1427446cf8e0611b478e8d810c2e123c007466b8b4e269419d807900f6015402b809f013a02845e988cb119e0f1c67a876103ca1b0468a8abd07de19e41c186470796204445145a78b4e17f64c6803f0a6e26522d3c5a709a626522dac957094d169e4c484d713221cc45774533872e2af2208c09f01421894208433f867e2e2404d809d067e046a293c381157913a608d8978878f0f1c375441188221baa1e4c09f01360cd47b643c796023b421c7c7f70ca61724830848f22e90e361c083378dd62db455e425f948235fc51a4141818a2cb2094c79304be16d4094814114a217a40aa827f8b96098e0f882728283098c3c9825f0252086c2ce8a1d09b228ec21a8a5f099625d44d68a471b7e05040368cd9035606c443086850d0614ca131c4d70f25097e06491c9133204a20e4c5e9092d05065238dbf00da33445d640c585e20ecc029814104360f24062415d8d962ec20a0c3b3028205d45318b8305e24a8c1c64141968213a424580c5051200a40a086fb0fda0b941e08bd717be05743ba88a110020a242d885fd0c85031617286fb02822d041c784e909162e0c1838027018a16bc0b386cf1706306c17287ed16823c5c1d9817522dd060e19780d6818b2e0c172838f060e2d040b384e90916009c69081750df620040c18337018a25b45268fef2501060e1728801168213a431585f717060e3c18381670916009c0a083b30df61fb40c1896114a2413413f8f1706de02bc2d485a70ea21d4c3d5878f0fba07242a080d683072d041c7816709d2122c01386fb0fda0b947c88c4b0eaa1dd43d5878f0fba109412f8541030505060ba86fb0fda2e0c5a0838f05ca13a46bd8efd0916050427582630a46151c1e38d21060e009c3aa87750f1e1f7421283371b790f1e1318b4107663bf4274848b0df6151c01487750f760b941788801078e19aa131c3b305e2098c1e3c21b00a5098e1e38263168213a431a838f1dfa35ec3f68526878f05d4792814196821bec0ba83c7125a0ecc51481410faa1e942aa8a630f3e0e3c27487ed17060b9461483c9060e032c0c1880103920daa1e3c79f16820ecc27486351dfa0e3c6bd87ed04c60f1c5168c290a4f0f240ae90130f5e06f481a87d8879300a45a08758878f098c0148b4109d218d41c7848b1dfa35ec37d87ed17060b942aa81410eea1e943ea87bb0f5e060c181833503d6001c0de923a83072d042aa84e90fda0b9406588010276060c293426396820e3c1d984e909163bf46bd86fb0fda2e0c1728d21060e0cdc01381670eaa1dd43b887ab0f1e1f7421280cb1002149c0e48975188507261e383c90392098a293cbd717be149c0e4479f96820e3c0ba83b309d2122c77e8d7b0df61fb45c182e50a4615042a3879f145a24543aa87750f1e1f7461487cb1a420c1c19b84248f972d042a3875989d2122c37d82e50eb11ebe1c782e506d6404c1578f7a8eb313c4400471d944e18d451146cf916e4132344c59d146116362ac852a87670b9445b83b300ce2d041c7894f0a76154448e81751b7a1c0c2f984eb09d2122c37d87ed17060b94400833115ae0c0c433839d09e2101c3ba8771209a28443ee878d0dd6132c58184248767019c0ba86fb0fda2e0c5a0838f05ca14ec521891d1bc615442748f91188a122c2a58a910eea1dc43f287dd0f1a0cc418184250dd62db48a54175876605d45a084e90c56134c3f68acb0c42108c3678635129d13c614491390cd5108e39c88570d321cb41dd819f17ae094430d84b509ae2f421d9c4d3084636ca0bac42302ea0ecc0338129007e13c44cc85b489e3019c01f81290bd216321d9c17516821c0c17884e90c4217cc28c84f110ce17242f4840284cf2e0c56b81d514fa0e3c1728af30df62d0429d89d512ba26f451f84e90aa2122c84d8e771dc505d621187af0252019c34485e50d9e2d041c784230f5e04a438180670be6136c274848b0c420d6417883b30df61fb45c182e51af63bf46d284d704e617040dc871d06560d345798303071a219c0618775083e1f745ca825f04a20744133812f06d201dc1dd81750eb20ca238ec27300ce1c744818b9504ee107c19081cd0b9d1c7612881d119fa0da2344cb8316821c0419584e915ae18840ea85ca8a4f01f409d442388460b946e54423968229d417287ed07823c5c24586fb17be05745c1842315e61dd456b8bd70f7606f461481ea8847149c178832b065a152c34489d10806275c28c84228d132d0453a8527065e0cac35887ed07822f7c0ae848b17ae0b9478b838f0e0617ac344892b12cd1a2682d88a10c863dcc2fe87b28a4f2d043f683c117be057453a848b17ae0b9478b86fb17060e3c3e58027015e1dd43b88c0f0f761f743c687a50fa21a2453b85271a420cbc06b8541027601f40e488008a4f06f429381ea8d13289c5fc84b28a4f05741e082f106b2086c95f81931c763dec40a807d0d122c3c09d85270e391f465a08a7509161fb41e08bdf02ba0b9478b86fb071e2e0c5eb87cb004e1dc43c687750f7602bc27580d7065e2b5c614866b10011f2e1818307065a0cbc01481bd09661dd453b87ca8df70e3c04e809f0a96263437d853b11051bee1e083ed102a2c3c26b8ba1132119ae2d88f788c1730bc6128e648b8714f4078866e8823) (ReplayFast.packedGroup 6 0x5bc4ac8141000a00dc01e8949022e0d444a8822f967a3adc4aa411782822524685803912c2222c5be800502de25641a3822f167a07544aa8ad312a100e644987d302de25640a08005007600dc01c89491576251408b822d03aa08be6558347167a2ef208bc00502de25640a08abb06561bf445286fe8073224c4488b75045e25540a0800502de256401b80391d1a12644a0894501a2045a117c7d3028200140b78959007600dc73f8b3d0bca17a41958969192e2512101cc330b09050619f894112da0cdc0a0897500ce05bc4ac822f06560cc419d8949128a040c2e38fd504ee1614101422f92da05bc4ac814112ea001437588cb155a342c2d2822e867f25b419e8037007206c46ad86ec866f05044ba89690dd205bc4ac8005007a232c5568cb7045f2c2c4b2414182822544002803b006e00f437488cb10762ab42268e1316e22ec42f084bd12d225944b086770c96179c36b4141928a0cec002803b006e00f437788cb0f9e20ec556822f067e2dc45d885e1059e25a44b289610cee192c36e8951097a1132002c38d12e20cdc4a4800512da05bc4ac803b006e0f1c4b083c902822514208873712d22bc464b4411800a25b40b78959066e25241c68971078e25841e4803b007a25d4208894d074e1bac4658aad16e236044b24411800a1d044ba83c712c20cdc4a4816f12b20e344b8803d06b20f042308965071e23d436481f70d9d05060b78959066e25241e38961071a25c40a089412032030c00283c912da00dc01c8b7682830d0c0a043c992da0cac19d894501da163c3a043c7800a25b401d803d0b050e360b78959071a255426f854112b90e36002896d02de021a19bc33712ea019c4ae816f12b200144b683310dd6232c41d84d712aa15044b887371c2625a219fc03b007a4bb219bc00512da05bc19b808712a90cde3898005007a00ec4b6833118b6258439e82f102de256401c86ed119623345568b7516e221444b28941066a014c4a685e10cee23d4138866c866b0d240a042ff99422ec2002c00502de0b2c4ac4005807600f4002897101921cd406e896912ea25343408ccd19d500160b789590a76152c4ae8955000a05bc4ac8513178505be17f895d02de14ec4b8416f82de25b401d8039007a0cdc19a89650b4a3f0219bc0c912d20bfc4ae84f9007200f439a89751b7e141423f4335807600e401e8e4712c216747e042ff807200f4033897509a625b42b28b72841345cc4a2416f95023d620a3c537143d04fe1ea837b027e4ada0a1c27104d2051c09f846700ed0286194832306922e6a04fca410192290a04ec7771471026e02a8025006e29e202ac05513220bfc70888731a222bba02ac4d700aa17f44d2407b91ea07342e540798c463eca02bc14300ed015603c898100ae01544be809f013602743768209119a233c17f8b750ec226441f783bb214625e408d80d109ae263203cc07900ae01ec04f809d0142233446788770ec2166c55e83ef07020eec55285c7131a264429b816e85ff156c0b7c565110501ee02b86ec80f325e402a897d0686015c04d809d0dde23345ba811b01860c4c1c6805780f626b4033805713420cc44c0833d12f201e44c885c7185e0f5c0b7915d04072ad41f3407980f6220c04e80a10ab601e203dc09d0142080c03d8990840701544be833d12f20cac0a0c20311e9015e374809d0142233443b859b00ae220c29b855b0281015e4658cf500ad082604e80a100f107b635781ef04e501ee2b28079918e166a02bc09f0142362a02ac5a7134a0cec03c85a7134a027c04e833500f626a437588cf0ec2015433b868b133a2af41f78389077626146dc805711ea264202bc0790b4e269437588cf0ec2015404e809f07de1c5404d88cb0f9e08bc2ec8f6e80ab027c04d85a7134a01e419a807b13521bac46587cf045e081c467876111862c3c38c805512f20eec2998981068a0c8202ac05500ae169c4d28079066a01ec4d486eb11962ab419b8b131702027c04d87cf045e08244668b75078e1ac449c809d11f20cfc08c80ad09f62a2c2ed89ab0f6a22742ce864303da0bfc44b433780f2169c4d2833500f626a437588c3161e1c641dd809f0136232c3e7822f040e233c3b0899107920cdc4bc43c9985e14cc4c04337813e026c2d389a50dd6232c3e7822f040e23345ba809d0062046219ac0790b4e26944d086811f6237da03dc5a7134a2bc42d389a500f626041c6809b0b4e269476881d5013a0c4418b834501862de44bc407b84360274178807b1196233c3e787611ebe19747dd41419e0e263203dc5a71dd501e62d389a506761bac0a085a7134a0cec4d68079134201ec4d4821b1196233c3e787611ebe19742938c6c828326b403c89a100f6457c4d4407b8b4e269437485a7134a0cec03d8981119e1d844668b7511961f3c04f809b013a08bc10383ef07760c84194834501de40da03dc8cf0ec2169c4d283350a6501e64d685a7134a027c0508337135201e44c083350792050420886eb040e26144ce88cb07a233d436086c3065219dc31086190c2e448413784b5133d01e617885a7134a0cdc4d4807900f6015404f809b013a028419d86eb078e232c4678cf50f9e1d8468a822f157a0fbc31a8209071207b41e588050f690cde381866b066e169c4d2833b15e10cde4c085a7134a0cec76881d50b4e))) (q (q (ReplayFast.packedGroup 6 0xa66075814f0e261cfc2f281b1036a275419c89d50e260d1c59f9021005e28445178dbf01de012421a81190f4e1e62127c1fd0bd20d44125824f05760a6461041b5836a1aa6510814f04cf152c52241b58bd2053c5228855137a0d2c24b8b3f13d628bc1cb8e530776299c139414f829e03741708267145e2e844748ca1036a17a40fe87f7147e28bc373809f057f367c50841b5829e03740b286e7036a027a133c14f01ba0594373809f03ea06d64ea8a11036a165a0a7c2cb029d06d63738681013d053e37381b5013d03ae075812909322754373814f148a027c508868104ce165c0b24267829e4434522414f84ce3a345668b8d029d099e13380eb03e5099e24c85e51bd231644de89eb0bca1bf419589d501d604a448e854b1442284473f8a2f1b7e099c53a8621057d099e1cb81b10aa2153c46d88d511be1fd45f78b0f10ee3e24216872121e23bcc36c846081d703ac06485e504ce28bc73f85f284cf03ac0648a450da20c741c4872f137a06c42f286fd0656247424c86a913aa27ac133879b102e21c45088be911b20e2c2838ef3019a0b543b3c3c90a9e08fa18ec165124e0c74395472f9d7e03ae075818114821b4439783bb0ece26f4508849913aa22946d7476781d628fc0c08a41261a27545088e99115632847468d9f145d1b462ac80eb147e12644ea86d102ca0f4439684b90aae290405e916d148a31ac8088f9313d5155e1e8872d0972386c2ab819d03321232368c49913aa24743b380c90bca1aa45228de913d6100c1c483b3137a1e6c40b887103620e2c28388d91e4e166c50886d1098211823b3c49913aa03ac52081810ece3a3450889bd09963a640d88d748ecf12644ea8a4105b603ac0c08857145d03ae07584991616275451783db0ab21d9c33b869914820b6c42bcd2314210f6e5a6885707b51d9e39687670c2d0f6e661872b07b61cba49ec095012214c249cd207082124ae8de91b29247096412b812487b70f6c35182fa920f0d1c89348fd86fe0b0414944d1811622ec7f6429b8e722b0426884b1053522461a9889091f30324471c4d72331109e213823e918f19dc3408a8302510f6e4b583da91430cdc4508646915b28bc7788a0f181a22b446348dd915a3032442c5710b85124e24987350192221465d8be28fd71fac6b248c789962a1a452cd031d31224e1e88d7717452246072912704e521064208a34911b26ec63b8a0e910b14c400a920f0e5d13d60b283c11e7e13d22e8c41f0ba1220e2f384978686125a17dc3d705f5219e19483431ad62d6a408c1ab0ead03d61e480f508fd1f4e19e833b137e07b44eb427d93d642144ff4003800608862d2868115521c5c47488e719421dec2ed84a30bdd000e5ce8c8b1a8a1f4c67d818b08222bfc1e3884708c21a042f790b10006236c46e8ca116de33d428f86eb0d7a070c110820e80071c1c0b4827d08fa149413b800308b51f4e2d28681102223ac7ab8f63055e1f4c96148118d0233d455686bd054e147a047c181011d174632f85d0901b2c445e947f994c62be4528408f811e29523f2ca61188a293208fc3250646081c08f47db8d0a2e2a318c6330c6208fa3ecca37256a156c0338a428fa70ed445447d1872a40223e5c7030b3a1ef23e0c47f047d1ef652580c9149d1ed62098ad30b6e0a243ba415d879208fa02ac59d211d0016002805502b913c602a84f08f5f015482645c380aa170a36ac00500aa1b52331c0550cc519a600280550cd118f602a863c824b01540028124852b001402a829487bf015400283de8c27015400286128f3f015400288e280c301540304793800a2ca2052c00500aa02923bec0550f811de602a80051dbd1b2e00280550d95063602a80050319068e02a800503451b4602a86d08eef001402a8fd08eeb01549454773800a1ef2241c0050905091e02a82468d8b001402a86c48ee30154002893c8d6f015435b43f7800a01541fb466f80aa19ba3b7c055000a31323adc0551d091d660028d128c0f01543034757800a01546734755800a45a23a9c055000a25fa3a8c055000a4c123a6c00500aa398a0d4c00503511d26002805515891d1602a80050eb51cc600280551c3d1bee02a80051d451b760028055203d0e8602a83a08db3015400290948daf001402a8dec8d9f001483346af800a0154483466b80aa001447e464380aa269a2fec0551e6d175602a8c168b4f01547c7458380aa39a2299c055000a17521bbc055000a0dda293c00500aa375a282c0051b6d140e00280551e1913ee0028752801b001400644e9800a1d4225ec0050e911246002874c88ff00145454461800a01545384411800a01543be43c980aa00143bc43c7800a01543ab438d800a01543b94083800a0154041433f80aa1d5219bc0550ee9018e02a8062858701543b8427780aa2a4211fc055181d08be02a8bfe841300143a241ff80aa00143b7416f994633920a0c5e50cc207fa01eca4d214a295201dc3250a060c8201ccadd1f260f6408540378c3e12d4248400582de25640a08005007600f401b85a50b3a25944b080eb0072178433b811712ea1a044b485e514fa1b6437e823f057d045e396872b0586161201bc03b006e342c44987d30072258408b82091a1600e44b0889115da05041a5895102de25640a08005006e00f411741179a1600e44b0889115da) (ReplayFast.packedGroup 6 0x173c4ef88d31a123a62075c931149e3f7417e80ea8767019c2f9432780ce17cc03384dd1472164450d85e9088649845f788730932019c00c873907fe297218eca6114aa296c2d2867915850bfe3eb846085c705b448d42bb85d21d8a14cc75707e10a5e06580d30f81099e2b2855b0252019c00c424d849a134c6df424d80ce14ec00c40f58dd2232c223930f090e105c07a8826847b304460689ce83e71a040f14191866e1f9a07fca3901fe14ec37b41518cf217bc752863d134502e612582970499027e2af8dc109ae2882034c3991722225a01cc0190dd2290a00cc09f148a02e451f80691482006451e803913aa00440c0915913d61cd42f88c588173004404f8a450e6a1c3c0348a410072275416d8011013e291439a8019147a0e0405c86210cb2003c4f581e5065a3e8440c88ab196102e6008809f1872291204fc7030be600e44ea8019147a01a4520819113d616d401c89d5003228f40348a41032227ac16d809f0c6a26f405c867702a22f14508415185b622a44598b410ec219447818165077636e413940b985b63dc46088d5502ca22cc1c0876109b63c0c1dd837b06f2358c05c8269125d027e0348a41003228f431a803913aa28fc0c0809f13d6304443688a8813f01a40c08a41003228f4381803914e501a601c89d5003228f40648a4500d227ac0f9803913aa01a44f58019147a032452280110e721a64396809f07a2059204fc32d12662f1c3f88f150c422bec2114069803228f40648a4500221ce401c89d5123a284404f8165171a0d1c0a889bd00d22b7c517406983620ce41c4854f0aa201a440c887307d60fc42838ef3077e0b540ae4069886a01240d883390b3a1e746888ca100d22e7c787876d1592076436a41518072255c06484a70be5027e008808b8e720d642ab831c802300e40a8816500a600445108039011616d44de408b8252006451e86e70116027c522815102ca00e44ea891d23c629bc19981b58ad215ac2a7855102b90546373808b013e291400c8a3d007227540a889eb036a07ce4178bc6836b1b9c045809f02a20044510803913aa27ac00c8a3d148a2f1c3108b3682a304a4373808b013e29140088a21036a054451f41b580322c6451e415189ae3aac1398a2f08122ba4478408b803200e40088a2113aa28f404589bd095a2842045c6b10022288401c80190be22e1a044c3c90efa3452008c4eb0be6022c0948011042a03740b286e7013e26f401c89d5078236bc7a688148023022c4f58a1109d600e44ea8019147a004404489bc8117006451e81290dce28bc508808b176e027a045c4eb0be5012e38d8721078a0f2201cc6e70116027c00c8a3d0b3a00e4510821b123a284420984cb0a9a15240a8873502521a047d186210c721df4388876f05860e0444087f51a2232843b48ad319e2113c5d581bb085e012c3da909b08fd054604586e7003228f401c8a210826027c2ce84cb02a228fc82581fb13d61c2c387816505ca18841c09177209e28bc4438fe90ff62fe44de408b8be600e601c89bd088617ac5208a11003228f40458129176e06d2045c039137a110c2f58a41003228f42ce8a1119de1cd4522863501161d2c0dac4d7145d022e01c89bd088617ac5208019147a33bc39a8a450c6a15442a78a110996086c48e86850d06022c26b8a2f086a05d42b383c90eae1d945e2804b257505d626584350b36431c22681ab029f012c3b484108117006451e8635123a21cc43a8bef19ea2f143ab84d71c3228ba01cc0391422022c1a8888f167a290451784cb029e04a40ba81b50cee1cac2ac81b120d106d652080191abe28f2045c019147a167401c8a1113d60d2c6958b3d148228bc0a78129011632bc3a58175803228f431086350e162912045c4350996006451e859d021a0eec17d83d1093605941978f3d1032207444087f51a22328443b82fd213a30c42268ac9064e159c04d4039847a27ac01c858704e500e611e89eb021a01441a88a1109ae28bc0ba8a45086a006451e859d123a00e42f587390a2a04a46df808b1d76335c28b8697036900e611e89eb021a135c0f984db0116084c01c41758dce027c39a8174847b135c5178019147a247411e8a41029e04a439a8a450c6a06c45088771168229da11ec4d7145e006451e859d123a032439c8a45025236fc1cb8e5306960eec1e18a11064210d466b81b5840e0bfc30941758252053e00c8a3d176e2842075c2770cd10066508801913d60f8c075814f02521ce4520801913d605d444889bd03622754024833909ae28bc4b9883f0f4609cc08d80c3120d05d6075814f05c604a2010c677201900660a7812901d61cd400c83e7145d00660da8a210032284420382f101d6053c094873914821cd45228cf3106e2d041d9899702ca055459b4019836a288427c82f101d6053c09487390e6a00644de8175004228420bac677030217040aa8b3724cd0086075814f02521ce452084cb0e6a29141cb8d530c42172411e85e913a9006617880eb029e04a439c8a410e6a291442a89d51422404451f85c100420aec2e78165133605d430c88a9003106d6075814f02521cd4133414f829e29140da8299148217945c38ec68533053c38980eb0d621cfa0dac6a9029e1c4c4de81b50532014c0b282bb147e1a2c2d28a1109ae3aec51746d191a639ca15dc021166d)) (q (ReplayFast.packedGroup 6 0x81400c8a4306b21bac4618b0f09ae28bc1708ba0806f00dc6b19299033208060b682bc806f00dc33b8559037227fc33e8a4112de1c8c16884c5145e08041368a4484030064521891d040a1bb446288cb11862d040628aad163a17f44f58b1308fe13fc07882008cfb1a6433e426da09616aa01bc01f006e073c6dc89ff04da12d430b867d0e5a1ae432d8709220e16aa35cc62113fe00645218a45040a3f2233ec4d70b1109b600f803703a209b400a819d0651182636585da8b63105482745ab80f227aa299d07d083e24042e744bf96861092252c34516aa31c4821447d879e0b8e171837e88d727ac03c89fe84d341e45ca4143855e109a02bc26f04d2050c00a846308d6015a213c6050c1216ac23e84a5084e116a212c2050d410f9631f827687bb07bc4ea42058032290c102833b13a9081678a82050032290c19e83d383da26f2158cd83054b1674489879e840b0064521833113d508062c989bc830b0064521859d18fa07541cb89eb071227fc1cc839b07ba291c2ce801914861c0c1c086e9118a232c4668b7d19ea2ab49878b7509c617cc18883170656030c07289bd0362046c0c2817720622e8a0c2d09d013505e61bc837f0756246a0afc2c5059223941bc82e30651056e171837880f30b941c1815b06b201e41708a47077a0efc1dd801914860cc436788c517060c0c60d88cd10ee057c16d81790ab21ccc33b8e5b0032290c7d9891d0916059c278880082bf0e0c36788cf0ec20064521833107e216540af417987ca0b6409d415f8d9e23140bc8079077a0efc00c8a431706306c19882e507060c0c4678761119633d43f6815b123a0fc40af81b1030a27544d785050d82345417289af06620e0c18186790aae1a0c3c587d70e9a10920c2c3f102be16bc48e821b030a0a2413d86bd06de1b6433441858a0a1b04361855716ca1edc100417980f20ef41df801914860cc417283830d9e23145c183031836233443b88cb19ea056c48e8a3d03ce04ec0af83e50a0a1b0c2d8880082772474057c16707a501e61c1801914860cc436788cf0ec20fac17288c517060c0c0af815b1c760fa481f8c1b0fda24741b488b5037a05e405782a515b204ec3d487ab0f720cfc1c681eb097e19f403c415b87060b941ac801914860cc435c8a4705c220346758da3162e056c1f583e908f20f7c3c486cf118a2e0c3f683030a6622d40d781b11781056e1c182e51032205c3fa87ed06060da445a82b1030a02bc0ad82048d7329041ac86b90ab21b3235cc6b914811b3e00c8bd314851ae600c8a4306621bac46280c50d5629122bcc9ff118a031452286b90ab21aac00c8a43066227fc1728383118a2e0c18188cf0ec2230c58787ed148e0b842bc83e907d622d40af86cf0db302bc78546cd8032290c19886eb0d7327fc46288c3018a2c3c5228da3148e1aa639b8019148630cc3558585145e457c4f58bd30d5210d450846ab9fbe2ad417d46a991861e9c51745c187a21a7c54a858b03321702350c0190dd6290a32bc8c3163a232c67a8b33093e34fc7d940d589de4a2406a46518dda230c5ac855302b912de30e861912d612dc635431da5f20c7231ec08322c5186e40082ed0171184e3108f97112e039c7e145e58b3a2ec4564893887a714142cd437187aa0f4c00a869f0c9a2ad425a861b06e21c322e0d029218a0ca2214c4291a6a00542c287468b0f1bac467876111962ab44628b8306023e74173845f041e17722abc6b50cd205f61f4817d07e1141e86785dd058606ec81a44dd85520fc2012c025005208c2262c6a50b0912b6855903d0f4112861748138892f09c46b18ae50d99110e5748d7e834f069c1e2881e884715d47c183c887cf1244422424b85b2131204ec6950139081609d8b6508c105c6077811e817322543b186030c0a0bac22c845304ae1f0204ec5750e421182023c21302e1004602380110be5011e01f80119e7600445278a1b008e29942b2859d19ae13e47a3809d00a20f9c4e38931045a277c2f580b9040e108a05cc34b09f200ec05c824b040a2b747c983bb14fd108e0088a4f1436011c53285650dc108b60d88565067201243d3886f0f921e6441a8f2707c6046c3b680f101e6059c11786af04590ffe25083c9229d0f9e0088047113e144c1f385f119790f9e28986de813b13641a684d7008e00445278a65147202744b18a1a8023259c26c80470022108c07183e7138e28e450d83ff14ca110c24b83472042277c0178339009203bc58d4443808e004453283e71472108c4e389f516fe28244b391bf24c22fbc4748c8514ae195c59b442387fe2e1c4b343ff87ce011c2f2889e87cf135c4b3429ba03200ba075c1cd0431011e0238eb907ce286c0758a3900ce1644023926110c22ab470d829b0cee1a6496e43e7943603ac51c80670b22011c39c85eb0bca277c52792610b3a3d1c370886519b2081c3d186771582155c0b28dd913ea0d1c56e80ef07c6271c35585f287c701245cf40eb808e1ce4075869f0d42161489a40eb808e1ce421488be808f286c02386b900ce038c075832780ce0f9a075c59120d228e2023c0670be6019c0238a570302169426b859114723d1c66c404789ae286c52e86b900ce00642c88a391e8e41a403681af035621744308b7d19ea20ec5568cf3089a14e42038047094e27d407583270cae) (ReplayFast.packedGroup 6 0xb9c17483d1065205e4128860d09460fe4055c3e708b5029603c80ab13fd00de2fb8019148601e44ff8331123a02941748037148202ae1e887371fbe10a42e0872c814b006452183311ce100de2d286eb0cf205ec46288cb0992130c3bd8aad0bde181465b8a8f07f2116c0e183e6805b01e44ff8a4707a2291c00c8a430326291451f802d06621bac4628b7d015600dc6418653147a16742dc82f5100100de09f8019148601e44ff817d14820cc437588cb19ea1f6c467876111862c7448e803705ce0ba489080a70ab228bc27e84ff0baa06ac0c383ea806f04fc00c8a4306621bac4628b7d1e02072c01b8a2101961d4451e86530149072e0ab92b68157291c00c8a4300f227fc0c98a45147e05f4520802d06621bac4658cf50fb6233c3b0891d222211dc055867705a21aec35e817709861d5c31e87d0815701e44ff83ab22222a64523817d0032290c03c89ff1b7211dc1c08a4106621bac4658cf50fb6230c58e8aad118a2e0c48e8a970c2e0944137846308ce00540558177154e28bc3998559006e195c27e8a210baa10e42a682e70b5241540e581db0cdd00b60c9802d1421029603c89ff014a0de209fc07913fe04fc16840a58c2e01e44ff8d6300ae2e8a016c02d070218843888a44805b28fc5228a47005a122c052402d8032290c19886ed119e1d84466887711962ab448e87d1035e0eec1f882a9005a2904571830d0316059c78086e305ce0ba4304402d8d3200b2052c019148628fc522807913fe291c48e821d014a29040bec6990e6e0dc439640a586621bb44678761119633d426580a502fa228210ec01914860cc437688cf0ec2232c67a8a3f148a01e44ff8a47123a07ec39b8a41099608740bed0ab05b24aac0be86850d0618f210ec06310d5064e00c8a430662291c48e8397032628443768897118a232c46785510a9e2d0467a8aad0ec2087477e8c0909960b0c13b8aff0aae33e42c384f10a0d087600c8a4306621bb44618b1d072e225c3108a3f00f227fc5208699048e3ff410e4247947e290434c8079224227fa10ec5590b0a07fe4788a2e83d70ba42484193884a006452188c51682153c48e855114ea18cc19b87e7048e1e3431888051e2a0e5c0c988cf0ec2233443b8b7511962ab45c184eb066201e40f5830106120ba406b81b11b32313c80e83cb00fe062c0c383e3035107ae48e8019148623145a0855114ea091c3dc854f0c6609dc31888cf0ec2232c55688c3072e07fc2d283310ec60b9c17481eb08fe4074508842f0bb64bbc346821d02fa11820ffc4bf188907de0fb856908c107de46288c316822c3c0ff871683a728fc2d28a470ad228fc34587191d5a18344d591bd05660fe422d880b0c850296209859d0dd2132c6438447119607940f3883b089e02942c19164806f00dc13941858c660e4444b414391ea09c448140a79f36448413785848103247400c8a43037200dc51f80870102291410280a70dda230c58e88f0814f1bb44628b410ac6159c05386ed119e1d84462877b0aa2153c2ca8069047e1f541e481850e0a050c1f783df159e109a0a1c2b70285061626e906c814f15441c4900520da153c31983bd04ee140a040c0191486021c01b8a3f014e291c5bd88c30101029e01c80a71482006452188cb155a021c01b82bf147d029e00c8a430072021c8af89eb21fa15e201bc019148600dc040c6ed17a6074c4f54037919e1d840408037014e27ac03c83d113fd029e05380191486020401b83bb2096457c52081f7137a2dac76189d5070207bc0c2871083ef006452181ed13aa399c1c08aa483a70064521833b067a0f4c4ea41858cb61c2488340a78032290c52282050dda230c58e8a45040a006452180370776021c05389ff071241b447840a781020f4401b40818032290c5ce80370776291c00c8a431742021a01bc0191486020451e80a7148a081437588c5168200dc0e987330d32290431a81850e0d074e00c8a43010228f40538a45040a1bac4618b0f118a2d0448e8a471a9a34040438eab174210243a989fe814f029c755803911862c3c0e980a7148e07dc520864d194e18620fbcb5f148d074e0538271039e27fc52384eb0032290c03c89eb03a60cac19e831501ca26f20e9c01914861bac4618b0f013e368a053c26d03a609a44f58081147a006452184d70dd2233c3b088c3163a232c5568a2f006e07dc39b8a410b3a06e48968733014e19dc3088aeb02ee419438883810b26117c4de8e5d127109b600c8a4306560cec53389d483a709a44f5826d13fe020451e84d7145e00dc00c8a430dd2230c58e88cb155a167448e87330cee0b445758ddb162641940bb82ed040e08bc1ee81d284db09c4842426983ee1cdc5208081147a167400c8a430372247403c833117a627fc46588c3119e36e46b18aad0ec2135c33b82d107022ed4517817708be0aec2ea41f783f6412c2354081806e0064521808104d227fc03c89eb03ee135c51782e1148a09b4102861314820ee603785ca85c3194c170426d8032290c52282050c261bb42e788cb080e20ec6798a1084d3020400f8db904e2358c94c86a505a205b48bc8f9704d2107c2e781f101d60ca2040c01f04da27fc6dc8d63253205b415e8f9704d225ac03a841f0a660204364910d077109b6523826d148a11b42d582e183ee45d420f8f1c84db))))) (q (q (q (ReplayFast.packedGroup 6 0x114c3e0413b8b2a14aa04ec09d0e2d03f61989000813f3ccc84e823e80730c944c1802e806709dc84f402d8d063f1a010c39706621bb444b85510a9e230c5b78633161e1bec13b90f1078607da002c0050275006632586190c2e12bc14740058032290c01c89eb066200b401086cf118a230c5be8b83161e43c468090bb08c21f5c04f859d01fa17dc019800505ce077c3c090d104c10016010803913d61b3c4618033123a2c3c87890bb013e16744658aad0ec60ba40028a10832717541748800806703f42fb80191486027c010803913d61b3c4618b0f163a23145c18b7d0e0624740da871b0e2e32fc2ec8033032613f451740338b3a0cc4173803303be3c148688167156212243ad41b5813e00e44f586cf118a312c01087131b7e0064521809f007227ac36788c3161e43c485d8d0108222bfc23088cf0ec2232c55688c517062df4198891d02f2064c3e8871906ee083a0c9c207007227ac36788c3161e006401090bb1a0243c41dd893906520c8410d905c82f3167419890d1095a079c1748715156212f41f98bb481fb027c010803913d61b3c4618b0f21e242ec68084610fae232c55688c50ef62df40168713147e31cc61a851f1f5e074a04fc019004200e44f586cf11862c3c87890bb1a02104457f84611016232c55688c50ef600b44ff8713147a027c6df80fd0e320eec0bc8a3f0b4a064c0da81cb8a3e002e10781c3001630fa0dac21b06ae49420c9c1031d8a0ca20bcc65309c223d40a18db91296420455c815f0d921ab207ec021147a027c3898dbf005a27fc33b868b03e628fc32e861904e223d204fc03913d61b3c4618b0f005a27fc00c8a4300421c6c38b8c73197e0eec33b8a3f1482102432686191fb2015c1bd9111091e364c2f38986810321442c180fd0726426a01cc019148600e44de833d15ee00e44de81b10032290c19e8021123a2c3c878809f0786020452286ed119a233c43b8761170a01a4076c3c9036a1544793823e81032c3c04f83bb007200b44ff8b550102004c1dd802d13fe2d54178827d074e00e443380ec8103027c1dd802d13fe2d54178827d007202040bc9042810302046384179839e23d2076c313064631c40ca9030813f00848788039137a00b438d871901da027c52240ed83620064521833d00422474376906d119e0e643b083ef055606d204fc1b10032290c19e82f10e061bb4467876107de0fac1ef8283100e315a01cc0210032290c01c8a45040a1bb44618b0f163a17cc275809f0e360eec2e381fe80730d1401689ff00421c4c00c83a70e1e40b43a0402d80421c4c00c8a43005a0cec19e89d5137a00e44618b0f1b460cd46df408d801e2abc3fe402d8032290c01083c116ba0064521802d070a0f04389891d1b7e15ac2b485950dda230c4678b0f0ec233ac1f782ab08c2160c4bd8a20805b0f04595906d1b45008609d802d13d6023451e817913fe072c00786670702291c00c8a4301da26f419e81b10d42233c3b083eb077624140c98a41004227540fe8fab068642bc85340ed948e00b44f5808d147a05e44ff81cb03b624141a280ed19be02fc06d829a83b7003c33383810032290c20d85cf03aa07f418589d506761bac46588cf0f9e1d848af8a4105b6399c6ae82288397291c0e589bd155e43a20e5ccd51482008483d89d480430064521833d0de2233c3b088cd10ee232c67a81b10032290c48e8b6b1cba0eec3c9859b004233e20bcc02d13d6023451e8a470032290c1d38255120a1cdc52083d11746029463889bd0dd2406485e9043119627540ea87cf02e6081c194889309c24af2046c08d027702042f9408d8102288400c8a43011a26f463188cf0ec2233443b8b7511962ab40d8833d005a27ac523891d02f20e041d3800f07e20fac4ff847705520eec1df859d0326290472e82d913aa0d0c191832101de081c08a85df0276033c2d341938d5215647ef417998ba02045108019148602344de8c63119e1d844668b75118a2df40d8833d005a27ac48e817903aa1d3c18b80c3022a05f42db8415081a20040df80b30a9a1abc3ba417d8b662f3a0bcc0190f42290a052c34507a22abc5d1891b064502360408a210032290c04686e9118a2df42ce8c05142102362ce80a5010200645218a210dd2233c3b088c3163a232c556808d005a27ac0bc8a4681ab0b0c3bb878d01a905e600c8a430a9224741a28179145e30bc2e3820707760bec57c83eb07d242ac24d81ab035e0aac0ae41798032290c2a4891d15d604fc0bc83bb06460c84077820709fe008457c417987d242ac805823f0792414c1558af8827f06ac47d83ea814b291c00c8a430b3a00b44f58205148a0cac0408a210dd223144618621123a153460a8c6513fe29043be85e30cfe04fa046c01914860204510802d13d60e04046833b13aa16fc0ea859d190e2842046c02d01023c5452289eb0702006452185af148e1bb44628b7d0e221c3c310873702f20a1c0528f4b011905e600c8a43148a00b41c087110c42020451085490a9a1bb4461891d074208fc33f801914861bb446188c516fa24742ce85b7027f10343aa40a593d6480446889d481030204139407996d60d6c72e4037890e105a016c193148a00645218331148e00b42fb85a5006e029452086eb0cf2189c46288cb0ef62ab465b8a8f040e39c403c89ff123a) (q (ReplayFast.packedGroup 6 0xbc00881f701c200bc00880390ade04a41a38017049a495c47388e9194223bc3b08f390d16085401f892b098e081c4188add1f26145c0a0801311ae0c3c2c583b708e614d201cc02f0022152c0708017024e00e439f8269005e00e439f801700220d1c05e8c59043e075a01cc1a1005f134c002819b0e6a00e40648905005d066e01c80c916c6316201cc0e10192060426981c9171a147401c819a8393032439a819b84aa04a2017c0e103020d1c70e80170252157c03288e9194217741038add1f26066c26b810b005d03860e4803f0a22072401f80e10452216c2f94229807e001400b81650252157c29b89b9144e0f040d8829f046d072626b822904da0384064904b0e6a005c094835103923aac03288e917de097c13e92cd14260d04103803b04e5097e82587350252032447c84d904bd09f603288e911da217c43b888c84db08a407080c9120a0d1c2f8802f0e0213cc01d81cd062909a62898b8c84cb14ec130c4d9000908a62698215840a00120d0c1f70021067e0d082d081c30384096ca69094d038607083b30e6a0d4c6558e47019244040cf812d1506164c168419f8e6a0f6a096c93d033e1ca400a84b5011a196430b412b835e2042070c0e109a6001410a812d0a2204a42af801704520192070c353002e0854269812b0b6a038466f865b173622ec90c8f92825716d42f940e181c204aa12ac005002e059429b8a27048f28342cb89d0847b18144918602846f166c29b92f4805f23dc268802e845b368c06288e68093019c00b81650092274c4f48a0f13760e0c1168a3521920b6c72e873510361d74385422d80ce0324864404980ce0014116823d009208dc259404980ce00140368861155a20ec21a801702ca14ec00880c90e6a276c4f88dd900921ef42268e471bca06045c7423d942e08de0648204845b019c00282050d62019c002801702ca1cd411689cf122226dc3328e470302124c50a849b13ca16940d8855b070639740228819103620745f78ca119ea21dc58987271f9e3c9c2e1422d8d62156c03684cb10c241a467a81b10e1618846d3420b8e6a081629d801080730d1c39a8b3d0dfe142401c41f780ce02f20fac1cf101d062617f825c8283039c0a0415f946628d45188a0f111a188c46e408b93ca3a644e540178116136400b40dd8526246c06bc07102da40ba045c0d707a207dc04580dd031e358c94c827105a205b48bc8b49051a125a045c01704e6035c04583d102be0ca47f98d6b091a05b40a982bc82bf035c04583d1002e047c647834d02be135c085415fa2da0674890411f83a20b8c6b540dd84e6005a06bc01704e602f400880dd0192005c08f80d71d56135c0fa818904e2103c0af866c8313004406481810312473a0fac34b10aa00ea0c4c0c9025217144748ca111de1d844758cf5236e24ac0c48beb069a3a6419682db04160c8450a89110d820eec2c08772831308f45f586211d320b6c38889b70702236206bc017017a004400284d70b12035a0aac4090b89047e05e8011019200140948017040e07441098eab09ae05540c48409096e239c475862115321fbc67a8d6306fa0c7c18d812f0a56114430f8677023e4a1c3de41898022032409491a923621a1c5e64155817a005c00884d70b1207440e6801f019244340aa91150d4e10fc3848667079e135423a84ba82ab005c0aa827304e212da0afc15f0d5902f629d8004802f259c1028017019206040ff80bd143e00fc6e681290e2e35a45064017807e081400b8cdf0312032401f800503ea0eec1e8822d0252051c10e8681235907d606481f501ba00fc54181291b7e08dc1238321069a1a04646424783ea08641378d4e846f00140a380410e2e03bc474832306522fbc1a6820710d21a1c6464189807e081466f8189019207d433b815f043208b41948321069a147411b80bf12d63fb2116c03f000a0eec1e881291b7e1c7c114c8e917de14dc94e415f879a057a10ec44320ad0626064801703ea17c200bc20501ba07d401f8cdf1c8e062432986f517360c9405f84050802005a102c0dd059507d64b381f703ea07fe01f81e283ef1cd40fd80bc83eb259c06e89e70192289c1a5803f025207d45f6868103f61c5c47488eb11de328467a876103ee36745118a0d20ca047c6068ce5040e188450f83210e22040c1dd8381118107de5f680c9144e1a0438b88ed10ee1bcc0fb883d1f6e30b44dc41f797da0324513868126761c5a0fac005025203240c081f703ea36fc0f18a25143e01040778291191107de0648181000a04a42af81e3144624545138a25006a31cc3f582651776239c47582d903e71dec67a815083c714dc002417183560f141f540bd81921cd405e40d782e2188438883810dce2e640e9852301ba135c6df81e30d02122c38b88e9194214f406b8a1312222794507877d0b3a2c4c3d98f9505d211fa06bc4eb0e2e23ac67a84cb0d824aac477876111d232843fa885f13d2246451886891d320b4c11f833f20ca335c3df83c90f1e083c1e2800705ce077c6cc80d7060d05c65cc86e703a6148c06e84d703c636fc0b88cc9141d05c6340871711d633d435d84cb047a284c020834b02e1078e37381d30192148c52581e3125227c450b84b30f96335c4718a3504be2e4c66d822d10ba0ad46258b671271076e0b28a0683a704a453141b588b2) (ReplayFast.packedGroup 6 0x3e2037c04301260f441bf832900ce054c08e92c100220f447b3404387a20dfc0b680930652010c3308129025a05042c2806f00f505060498ff311e904b61e88329025a08641648137927a4482096c3d106fe0ca403381cd023a06641dc412987a20ca4109827300ce3c52049c3d100ce024c17183788127024c1e8806702160b14890850d1279049e20085ce82170a4c13a80711235024e1e88067017209ac04940b9a2f20472049c0110086024c8908b4d0172042408280148173010c03383d1023e323c19580b90dda230c58e90c901de03760338fcf000902e600880671b79024e008806707a2047c647832b01de15642c28dbd00ce1bb44618b1d09fe4322021c01107a2019c0028a61012602e48908043023a09ac0e885850652323c51c810b01de0d141a4894680870f4406e832911fa0f4406e83290126019c02182c106f2041e0b680f9803a0302021c3d101ba02e469791210126005425880f906f205b401f8661008503e605c91210126005425883d101ba34bc6c4804281bb0f4403380dd01724484033893d020e136c2f940b987a203e405c8127204a0a4a093c067123601c40b68d431f3503e604983d100ce03e408ec37904020dfa07cc01101260b1400a869f09723a52070c0110e85032617481b481270f440338093012203240ce847d224244d40fa916d0d8e1b242e540c987a20ca405c91212052066486240b980220f44191832b0652081c5308a570cee2d3a057c1010141015e00f83d509c2164c20085cf03fa2e6c647830b11250156008867714c20c8c194832b1b51011630c80570c2d010e00883230652086485382390db61d0a01fc011254100e60088a6104361ac44e3833d147224c4033800501c6164437688c3119a233c29e85390a6e2c745ba88770ec215c427f8d4100d6166c0788ba9087200cc266874f1092212c42683c908fe1e2c3b585a9041a094c3c0804f05ce036200bc0110291004e26f80048023004400982ca802300e400b81650022010c172803f008a1dfc05c8a1f1b9a283401f86e7086a0ae464e85f319c228946b78d1b03a50116008804300aa2a34008803f000a051c00b816500860e0c008803f000a0b9401c82670172289c48a89b91ade288c0d8832f008a1b943d887b30ff61d845518aad10e60c0c22f82fd015d02e600881fe80ab00fc0028537002600fc00280390c2a100c50f89b901922742021c0130022279c021804980ce078a021c01315fa005c0b28e450251004601c80130092010c4f489f115fa27942658011025239241aa4011802600e44f884cb13d22bf403380050a7641a400881b10e6a33bc4d940438092086c01c8013002e0594373804309664c6c50b8a35108246b40d8805503a6019c00285fb008a01b439a906910ba218424c84c1155a292c5a985e480ab0f047294043802e059417280490086215405c812909a600146e08da311d223ac4408bef194233d45ec80e100da4b3402a8a1281c31a04507868914622c9c44d8ea5026a04c414a40b98092010c0708cee8087005c0b282e500920d2c01c805101f2019c00280e1093202e402189bb12322234507868914620cbc1c181b110e621ec3fa8ca10ec2426c18080ff1e7a0e2c1f881d503be0eec1de82cf048a231c36583a280870b9409389b71222284c08e832f008a14f41c18ef90b3a18dc31c877d0086200464e827708fe222c21d86d308c1049e265806d20d21f84704859d12b5047617289b71222284c19781b1008a14f41c1859d0b7a1ecc64e8487103210ec14c40b980920d2c24c86ff00ce00e42ac82671c160f6c6da80b881f303e4269800481f3005c0b281290072157c13e8b7f136d01260248e21023a0386033820b000902f6398852a8093004c00b804901c23aba024c0bd04ce004c0248039002e05940948da31ca213d2064c01702ca0e0c13381b11cba01145cb853d103220743e68bef10ee15b40358f27087213fc0788779045e05ca05ec0390026005c0b286e713d2274c51a80f90092074a01cc0c9007202f409381290026005c00881650dbe144c126812d13ca4d144f4412d802e08b40b24127817a0476009801702b102f601c8739017a144c28c8d2b01c3004c02440bd8e7200e468b85eb0ade004c7108048807303244b340138026032401c8966802703840c080130efe005c0b28039007e001429b85f3141a28946ab80bd045632ac39a8129048e1fac2f48034817b283450f8dcd19b500e609680138072135c0708013024e134c0028e1d0302005c0b280bd0aba158429b8e030a7a28345128915144e188c3628241047902f601c8013017a038426985f30e6a00140c085370e163edc4dc8a270c421aec0d888b110ee08da05ec4d70451004e01c80130192202456680108073004c070801702ca02f4094811d0072032400888830c56370a01cc0e1017a005c0948013023a495c4748bef0302134c00281270452050450b8a0f119204dc01c41419efe057a093c01300a2093a08ec4d31b8102f60338005040a0384009811d0302019c00283510e6a356437f851d0e16188401c80b98302283c5188a33146a22b46cd8c0c8073387410d82f1002e05941338cd911f210d421c89b712222854509853d00720bac17684fb01721eec43e88a70b721c9c0f440399cf61ecc0798899047900be03380048027))) (q (q (ReplayFast.packedGroup 6 0x1df45e2413183621ada06fc02f104a05fc06b808b13da069437588c3163a23143f78b7d03761cdc4f7931f116e037c33b868d0d1e1184208813112ee16e40df82031a5e278a101c909005e0bb424881ff07e601ac4f44131805e2424316862f0bf209dc87e89e30262163435540df81ae022c4f681a50dd623144f7802f116e05fc4658aad0ef62df40dd931f12122be45da81c501be18b4317820321fa278a101c8cb155a242401782ed03fe27a429e8b130f81037e0e289770b72037c30283f3055a09ec23087d7097a0bb412e417f81ae022c0d286eb118a1dec0dd90fd02fd06ee06b89ed263e27c45fd82ef0dd62be463d88c5119606ec5be8cf5261e016c6088f9883ff1cdc10186aa83eb01b401741a583fe035a0bfc9e3005e04d44f780d712121bac46288c3119e1fb43f7876102fe278c1c383850fde022c4f681f5005e27bc98f8909116e19fc1768361036a1834295867717f61564559417f877e04d41b6836b07d20fac13c825b05da06940bf81b50a5507d64f780d713ea07d496a9014811709ac04542758b4a414c89e426d8b4a1a34583426ba42220940174269918a186c4614267873209da04dc4cb0d761b0404d84330256158424581178a7a1d5a04dc4cb0d820b4c9558cf9089a112476690b30135022e06b89f10402279437888cd10ee232c41d8cf5099600bc045821b04ce1134224811725561b0476690b305a6026e57185610aba14f404d4117822e00ba133c02f13ca035c4f882010de2230c58e806d13d2233443b88cb19ea10cc134811797f6099c08b42698996242495586c105a604ac2b084d708c2160c4f3412b8996166c29c812a822f022c01789e501ae080437888c3163a01b44f4867717f609a42e781f111e9022e01789e501ae27c410086f111862c7403689e9119633d426589cb022e022c8b0867717f61884134c617010e488a133c53b08d9045e4e589f11a2a33e4310867717f6186408b88d31e3a038212fc6bd090a1b0212acc2f058e171a030c56500c1016e02e805a808b301c02240038c4a000a038c07117b9006e291801a84a7148c15e424f8a46337a0a6c52308e100160a68004828b0514002414b82960012126c57f0009091e2bd8004848b11bc002424188d2001211cc4e500090186340875880b7016c0304025804a181a11bc8f3021500e601c810a845f148c2f940a5866222f2033c0670149009e013829684570d14305405980b21b52015c02b0eed08a60148774843f1ba4085408d868a023210ac3430a29083695181d284173d3c09042058a6a0012100c33103ff279410081ff13d108066e3833d066a26ca0ffc4f915fa30020fac1f5104a00120fac9ef067a26cc6e3806725460cd44c989e883d327d4198810a83c7297465f810a8023004477a41dd80221fe20ebc0110fb107260088520834300447a1419d8022139a0cdc01103b90656008891683030044712417380223a720b2c01125f1057e008918882b7004490e41598022480a0a9c011232d05260088d38828f004428d414180220d5a09bc01113b904b6008892c825300443a041218022295208fc01114b50476008873c82170044530410780222862082c011146d040e0088a2881af00444f940c18022271205cc0110be9024e00885ec80f70044526406f802247ba021c7210d6d00e67a38038807b004403380050a5e00f4021809280ab03dc21c84e90f2d010e29d85910b9900f62978326807328e4540806a803b0f44033801d012200e41948ff305820de4083837e8073007404a83d100ce11f413588f5003a019c04a83d108fa0b1409b401d80220f4403d837b070200740338055017200e4128811f008601bc5308a4d1c4a277406b87070cee236c89088810b0a00f492f8e1680df019c1e8801d00aa047c647807b06f60e0419580b9007209440778043000a01bc1a28ee12242030400a810919be021c08289df0f2a432a060c6770d3e0302037c01100ce0f4400e8055023e323c19580b9007209440e780ef06ae040408187ad19be021c375806f1186448458e855909fd01ee03383d1003a015408f8c8f065602e401c8251039e03bc021819512361eb4039816b247a01bc89085590b0a3b8466f812109ee101c03d86eb010e230c58e84fe80f7004443c406f8022010c33b869f12a601bc18e8a6080df387437588c50ef618144ec8a49164a27ba01cc03900f62e8a01cc3d114ce0d247708b4d224219dc1958067023e02e412881cf00860e04037810901ae041401c80c192a60302082c62b112d035e0088a6114aa43ac52640c18dd6225c4628a571f4a0ed2037c01100dd01ee00883d114ce0d247708b4d2242019c08f80b9039e0654037c1050f590156149810b02b500761e88067065201ec109829300aa054c06080d7003901561e8804306460d0c1948213023a08e48538055205216142e0806f0a6104763398d89182501561e8804300ce0014890853b00aa293a07cc01100ce024e6de8a6080f700441e8832306560ca4103804300ce086470e81d11ad604741bf83810332448433b807b14aa352c3f2407b9c3a2d2a021c3d101260ca40218d6b1f360b0410c809307a20ca40218d6b1f360b046c481f5214e172a037c4b10db5010e1e880930652010c0e882c106ea0a4a021c04307a20dfc0b680930652019c037821302a6) (ReplayFast.packedGroup 6 0x48407b90fd023e3d540834043800e01ec3108043020605240178101030f14ec085410181ee00bc1e88273222a07340e7871106520dfc1d5810104a50526021810309ae0414021810303a605240908e3f020d03de0ed82e5120a035a021c04301d714dc00940bd84a244441bc4043808601240e94043821a152c02180d7000e075c0dd810b03ae04143108bef09fe3054077848b0e26042c0eb84eb0c42076c1e08da3068a23bc2a68761017a042c03d812d023e034c2c782850516051c4ab8be707d9010e003810b03ae0414090812d05ca15340ed80eb1092227407b811f0302074c24586490086067c47488ef10a62fbc3b084fd093a133422084ef0b320bcc5c8404385d20b940ed818103a6010c0eb8105074a061c5f781bb91d2067e0088716830f0ba4173812d09fa015427f4043820a21cc4378bef161e2d644d8804281ef18a4313823e81d70b940ed81d7020a1534174810b000e04840758393050a18a408f80f703a6060639b86ab0b8234ba07bc181102a03dc1e281ab07d903de3c880f70dba37845b04181961e2d6402540eb821604b43108537005e02f424580d380c6228c32440bd8d62054a021c10503ae010c27f4007830e03ac0038121017a074c2d781810c5e18b42cf812d0c4206ec0cf82e705d23a2c47488e711de214c650877b0ec206f417b82f301a6009c0b883e907d60cdc11f86dd0fba2b3c306845507f204648298b70837b153401584ee833f18842d7818101d6067c0ed41bb83b6074c090819f025a0b9c17483c50786149c34885690e2e239c3bd854d066e08fc3ee847f04ba115455f41a5874e42145aa8c7106260c5c1a18b34833f305406b4187817a074c07581210c5e167c3d988e91d16074c090801115ce15a42b5859f1002222c3d9889916420f0c23087d7030609740e1851e83071184405859f157e30fc1fc89aa81d7001c09080bd0c5e18b40e980eb0242167c1e08ddf1d1505fe1268247002903ae17582ed0a6e03aa0b7c01303ad03ae0e983c101b3004c096810517e6153421c87c0800f040c003826081930484008816f1909001e2d78181024202f4317862d0c42036407580c9000d04261d38aa48193074c2af83c30e3e239c3f788e903b60484096853d182a0cfc06b87ab0a7a167c0848f9501921eca084c07d0a5612843d9400781d616bc0c080d903b602f40e9855f024218bc316859f025a188408484570e2e23a447387f50ef6183429e8711182a0cfc19b838101ae1e3c3ee825d000e0b9c0de830103060c1a092c4c1020d042606c81db017a074c2af85af03020484317862d0c46188463988ef0ec2042208cc1af03560572084c12d0a7a1c4460a833704ee0e0406b87e708c20f140d5817107da0cb416e40eb817a00440e940d9817a074c06c80bd03a60f042d78181024218843f680eb0bfe14a4388838106d903ae05e81d30782157c09681210c5a18bc084871f11d21dec3f787ed0b3e183429e852b06ce0d8c075810682131fbc2af86910d2617e429e827708c204d429540eb8c5a18bc13b859f06d20dac2ff825904b604d43988461081610ac1fe40d991ce31ba05ec5af01b209240c040339c3a0254045802f01b200cc0958119024a232c46188cd017a2ab458e8b7510ee0cac1a18fcf00d63bb40bf86230c7218dc07581091382061c6a084390b8505fe0358fcf1c3a2d5c52489bf162618a4313843b1109049606c86f118c6067c4df411981b20d1437480bd9c3a00bc46288cb11862ab458e8fcf01de00041928323040e0bec1e8849b017a2d5c2ee40bd963a01ac7e787ef0ab6188c31c86371002280c05984390cfe14f474880bc8067022c06c8095005e294c4948a351082292c316862f0dd200cc46288cb11860d143f78aad163a01ac7e7843901de0c94191820707a246f450285f90cfe02f2019c9c301b20cf463188c3119a14dc58e8b7510ee00ca04ac17f011600bc0d282a307ae095489581bb0122387406c80950cee0b2416291250652421419580ef03a2294c49489c3149628144ed81b10dde2be431788c5119a233c3bd8b750ec2046411183ef07e20efc1ae8387024a18320e8c0d903a224844df8a0113ae1bc45b588cb119e33d43b08cf90f2639720e8c1090c4603ac375892513b2280c46588cf05b633d43b083f10f261b0204ac25507ae1ccc04a8ee10651025610b88f48123024404a86a5076106960bf808b034a06ee4a980e1161506de03a9174834b188400d802f09ae14dc08b419f84160cf431189c282134bdc31181b1138503ae31189c116d6276200dc4d7161600bc0d286a305a21c94760859302120c8c1a180eb0432129400f81d10c3a053403981b70036067a0d2c5850e660bec30b846322e905fe01e862b09ae00bc0ff824281b3048408f862300f500ce7768a53146a292c42089c300d618bc31681b10a7a0cfc2cd8d410f1e00cc22280d8825728cc3118a30822f00d451340df8242189408f409f8a72045a045c9e50406037c01e89f1011627b406b81a50dd6233c3b088cd10ee232c41d8cf5263e2424017809b0cee1a0c342809f0ab21584399866907920eec3db84ad02560b6c35a890b18f504ae0b0817e813f132c571812b1e6606ac0dd40378d0a1a0c33483c9105200dc82786390d66027a101c08b01ae069437588c5263e20020ddc3c902ff)) (q (ReplayFast.packedGroup 6 0xdc0d18af88457183c01742278ab63002106c1190b3614f413b822a8373077c55841b38dda233c3b088cd10ee23145be8ab10b6e0bd482340378dda230c58e84fd0872233c3b088cd10ee23145be803711f606ac3ff41a3840e347a0bac12d020e01ec082811f03ae132c03684350b3a41a442e8cd90a722df4342868305fa04620a5c6370fd1048e00483f90dad037600780dd0246074c1068bcb1ba62942091c4d70246041c082934503b5048e13080418402021c37688c3161e2c740208b3881bb135c755800f01ba27dc0e98a1d1bf628ea06ec0dd09ae04140838eab1ad2098413990ed0812004206ec4d704e63aac130800f04021bb44618b0f08122ce41dd8087163a120407790ed0652081c04986e11a61033615981dc80eb24d41f787d1047e0f7c1e482a703b90016002814b0f0901462479110808335fc21a92cc80770334563400f808201d402883ad075e241400780e500761cec1a2812301de021c37888c3163a0372091c323064a0f6487181b3046a048a01dc05100ea003c4bd83a700820d1437688c3161e2c7413081750776030419180ef1f9e00ea0bacb3901e328740368a3a807728ec6d189fc801f0144007915f005e0e0403a80410de2230c4678b1d0ec200ec043806d136e285c72e89ce80770d0c01d405987824ab492b400f89ae01440078477074e0e0403a804104e606e413086ed02ea17dc4618b1d161e23143f782270346016487683c101e212ac6bf89fc82eb230c58e8b0f0372089c0d1817500b3282c50e8a3b077a156c0358fcf085a10c402c42279186233c587876118ce068e4dd89b516762722078c3c507860f0423089fd1016120407881a2842b0b3452f41c98a7a08a4140874f0b3206c436189c282eb495c9578b3882d7089c00b40c18ab6157c51d405183920142049ca1300da28c2028c0c10e222a9426b80750082457c48286f1119a21dc4618b1d119633d40288621005e09cc0438093042a156c0358495117239e48d640c18e2224143878aa502d6091a048d0b913f902262238a5080eb010403a904b04920e041d389050e1201ec0968107012200bc8af811f0996006c08281d70b3a10d403686e120d214f466c886117de0ad40d881ab0d0633d4439808902e902460ed81d30782135c08281d7174223a44778bef0ec231a4060873b068a09cc27f81cd2369006e048801a849301d40e4caa5120a136c38892b71eba039c0e44075800e048448284d7020a041c03a80a3023d01d603a807a848f07242008f5c80eb457c06481d280830cac020807500760842084c33d137d01d6195803b008225ec084807522be07e4109c33b13a637ac4e641f98676278203ac1f9120a0cac39d807521c62cd402081d500e609840438325064203bc1dd847b002e0bec109865b1205084e1788e1d006631f43e941f980820cac0078aa506260c44073807703f20842020c9050656010407782130e762a9414e822521c60c92112c32b0075084e19580c10672084a020c32b00820894109c1370077135c13981ed042600ea112d15f023e041c03d84d7020a10d42ce8fc10a02089443084cb1ae50106020812482d7039c1af81288083074c1958261008211ec1dd83c103b60e9c1bd831302d64adc00842458b3a1a0c58342438abe2e02115c56108c1089e59c82608433090430e4005828a08646d580048447065c1024219848a185a10bc26f0d4a1862105c617048201da101cf9103e715443cf41d188fe1df20e7c6770c2d06f63748d1d088e231446581e703e506ee00e8a08834f042c0f48b80833f44441bd41898e921c620a9cca31535046e1a282de81a323a40dd400781a2074c07c80070235049626b8104823700bc09085a509ae04143ef87e100da041a07cc0d10292074a07bc345204208aa06fcf810841034e0eb8ae681a3048400385a50f6623a46b2816f18e503361578188817b10742e4404388ee02f47564007800e01ec021848b019a034406080f7026e0ce407c8121025a241408586330e0a154411f81d30362207c0d383c3079215a409282a0819b034407b813701f2074c02180c103621b8c090812d0c42035c02982e705d2122c0698eab0199034e1c083970e22042a066c3390d1631cc40f81a711d2239c47783c30f3a1fd43bd876117220fc406980cd058608fc24887d50792097422a860c81a7046c113830881a3010c06080f7026e0ce407c81b1000e040c06f80d701a2054c24580d282a70a241458bb31721034e0a986b10a9604b406941538a96042c310815281bf03e4310819f01be04a4385810a833f1ac40218103018203dc09b833901f2074c0d88007024204b40cf881f0516122c2a580d38a9a034a0cfc0f903a6040c31083c103b630542a5810a81ef03dc0cf854b020506ee3a48e8a833f001c03d80f701be18841318ba681ef03e4003807b0c42042c0cf80f7221a04a42f382630ba2444a0cfc007021603e402180c1036201ec09686210206067c06b82e5065e03440ed81bb03aa054c38886b10702444418484771706205c2a68b9101a506ee5d38152833f010c0818007021603e40e980c1036201ec096862103fa004423281db078233ac2df88ef0702003c3b083ed08ee0a142a6870b01a61ac409440f981f2135c0a4c101005d03e6017800700f603e4080c537020503e608281d701f2) (ReplayFast.packedGroup 6 0x246675910d03b500ee0908007020a028c08340358002005c007811f02060484047807b196a041a007c6e911862c3c00780170252216488680130121003e37488c3161e23143bd8017249a0004675803b001e00d40ac8a02806b005c9268001118a2df45ec803b001e230c5878ceb006a025c5249205013e055c4f7409791862c3c4658cf50e4e054a01ac017000248e404f8034801f000400b803b118a2df45ec88c3161e232c67a8b6f249a02640ad87191876003c04b83e10d79056e5198a490a9a0182007d24d11862c3c67588cb155a33d4462877b16fa38745c087271876469404b85dd1e0a003a01dd24d11862c3c67588c516fa2f64467876111962ab43bd8b831c3a289c5298a4b042a28146428c730e320acc29b891321e228d41dd8461030600ec3eb81c313e205e47d74159a00e19ec7ab815919d60eec100833d0b8e26d20acd0f1115e1184405867b19163d5c675855f24aa05647b08a848123005c92e815b187602420adc8411b4628120abcb7d170602940a9c8af21e2401c2934035806a289a04cc017000228945138099143d053e0f3875a819b23ec31e82b70199048e20884610fde2e0c5be8c4b01fa05e42f2812301b904be174802b25fa16ea095c3ef21ea0faa020c65b036e0102092c461079209dc3be85b081e30f0c169845f02c2097c1d040c1838a083a05ec43d041e1f1c419409f80020eec01d4097825628d201ac0351449021e1e487570efa1af2020c65b041500d601a8a2313ce167c19886eb18f6231446588c303ce077c3bd8cf5161e003a01dc5c7034900b623080cb0979003e6458f570cf6127c0c5803a8003135c0168001001e484408f80410ca6041c08281d71752218441d8cf3080e17242e7826301710106007802d0242001c08380012422047c0518124801f00b40e9800f01ae000402086531c8e04a404381db05ca0e0c1e0826118de239c3f6836904a2187430c89030d9202f42e4841f0299021e26b802d03a60104130855f0002391c0948653020e003c082843500da08745f783bb11d243b4388840902d5010601681d3020e00b400884d7024216940828153190900b6020800f005a022c1008001010e025c37588c3163a030426b86eb118a2e0c57a88cf0ec2230c58e87ed007a00bc48f8383183604d40a58f0103aa1fdc78e80b9080e086c04f80f1141d027e37588cf0ec2232c41d802f0996113c2248433013e053a060c08b005e0b9426b89f900da43e204bc087005a00f400782010dda230c58e84d7012d021e020800f005a022c10080c109ae1bac4628b8315ea233c3b088c3163a1fb4358802f033a0b941c1813502963c0404380f18ab601ac77b88010b521752043ca0f0dd6233443b88cb107633d40178087221e026a060c00f005a010404580012422281488e8a52812f285c0fa8a34810f089c017404180024434007802d011600bc0208653012e1c94139808704e2187494c8bd30ab611440978f2d1189025e3298c0704e5010601690fd001e0804000804104e644540f887110172444420f85c8808343f41ac808b00821bb404388c3163a07d2020c6211222285c50a8bd3166216940bd88c5119613243bd8cf5155a1c9c5478621168a18140ab8faf0faa08fa016c0c1012e0004016800f04c2010450592091796179c37488c51706306c0ea87f7116e2962020c00f00810306130802d001e080400084d701821bb44618b0f163a056c078865d0e3643b43888409077605ae33b83a922220eac6d88d930bce1b420adc6ed11862c7458780c11b5a359407840dd85ce07aa04bc00f040209844f286f111862c7404b402d801e080400080170252391c886802d0782003c1008b2b02d500b65018a050cf6090c1304001801e0374017808b000200b4096807b03b60b942ce815b007a07fc0038121020a319440087b30f620d7c42e880311322a8c0ab856d026a08f434784610b7a30d4243827682b700b403d859d001e0374045800103b60e0c172802f025a047c26b810510021ecc3d8888b1152200c551853d026a0bf40ba83bd15921a14369815b08723a9439841758b3a20044458174813f06c404f83f0826b04d454f41758a0a05d431b877d04ee0f24334843b176905d62ce88011152222c271809f0d85052e1de8f68805b000400780dd011600bc275820102962804172838302ea00f452586eb1e02231446588c3119e2e0c3f68cf5163a1d8460d838b1c0e068c81e874f051209ec1de81b1005a0dbc1c6878f1ed5068e60d802f09ae07044908a310ab601ac77b82090baa0ef471d4175801e0374045814b0002280488e8a488297003c10080dd0dd623140a5859d02e9052e00780dd01160004100814b007a1bac4628b7d17b2233443b88cb155a20ec67a8b83140a02940d140938b3a024a0d1c59d007a281401789f90127026c34280928297022c70e86eb118a2e0c57a814b02eb37c4045414b9c3a1bac462880114061bac4628b7d186a233c3b088c3163a232c5568cf50ef61fbc01784eb05ce0ba40a5873703fe1aac38789fd0ab20e040358fcf0a7a09d40da8e2d0325052e5018a0502b2188c33c8c0d02a1024e265814b048a0832000c4d701ba43f4007808b005e05d426b80dd21fa003c0178201010e1bac4618b1d0456024c37588c3163a00bc7e7800101de156c2758c010b3a)))) (q (q (ReplayFast.packedGroup 6 0x233c58787610122014c6d18d8310c62c5c10d83c90fc616540954091812e1ba2046c075001e002c04f833b067a0234005800f0c9a1ba44618b0f0131023602c864d139a26d4374808d118609040488b0f0ab2073c38f409f80b2193437688c3161e025c04ccceb0cee010204bca01119e1d84256890d11862c3c58b90f12176149a048c2410c9a01041028785032e164a020d17500e6010203ac00100ea3b5a02cc64d000a0164120908104710166888837d047101360d7838707d500462ce8dda8017002c00081030a6e002c00080f9009a074c0ed83c1024200442d28e8b11d2239c3bd860504b6095c1e081030f660bb42a480d8809b002c09081d3000203e4081812d0146035c00880130b4a04140eb80d3190a23a4473836517de1dec27e860308720374422854908b5008e07489fa8017008c0058001008714dc5164023801614dc0058001155633b2005c00b001e008c52c8043009a004c92e404d91d220345b789ef0dda163c19d89d88087004c0118a59001e002c32e8a330aca305410092f11edd008e2d2801300860244005800f1476013450580230b1e42da011c935001e19740fc89e10dda29b446288cb1186233c17682eb0ef62ab458e8761203a008c04b85d51edd008e2b385630132140435b8527070a008a026c043012228ec007800b009a08044fb86ed11862c7402c8e30812f320c09f40598dda230c58e857d118a232c5568359126a159c04b89e1203a18f453682e705d2064c293901b07263b0c35b404d813e003a021c0130122002c00780ab04021bb44618b0f00b21bb44618b0f18e61bb44628b1f16a2233c3b088c3161e232c55687cf0ef62e0c57e80970d163a2c85d83bb0316010c05a89d30ad21534230841104ee26ac7588769009902d653682e7032626aa055c0a3173a016602c8e8a8147003c005809f8cba305204bc65d0bce2adc11c404d872626bc0f082d505d208c446c86cb009902460008a2d155632a403ac5651c71002e0058001020614dc00581d300220684090800101f2040c009812d020a075c06980b7190a0d9405988e911ce2fbc3bd854909fa42c43018439038e02aa005c6e90002002c5168537118a00040058a2d14a229642a6807513ee2df461a8b1f0b3e312c05a40758016294452c859f00ea02064628001145a294419583190bc501d6005807514b2004c4628b7d000228b45288c5105e2153458f88c30b3e24d451d880118fe02cc0408a0b013e19fc0d580f301460352040c001145a3dbc21c8c7f0166230c58e857d118a2df45288c5105e21534467876111962ab43e78935001e1c0c1ac8097139202044f08de7012219aa04bc0f3012d02d640082e9005613bc17c919280eb002c52c801300e9028e4678761118a2df4317874f15a101d64628b7d000228b45288c51119e1d844618b1d126a28ec2b3857d013e025c1008afd019a30d42ca8074812f282c0008a2d11862c742be800f0e060bc404b81f9067a02044e4409f8b3e230c58e857d118a20044658aad0ef62df417682eb01322b242f284611bce160a04cc4390baa124412c868f108a30fa04bc8c516fa294462888cf0ec2230c58e88cb155a24d406684ad20160e8411f8275079102061a7902c8017002c37440618a6e288a005c0610016000463a853714490186374800b11862c3c0308c731491018604b84f911862c3c00580011c3a020492b8c750e4224942a68da311962ab446788c50e3643c4489809f071a104423089ef0f561e5c0308c4b027a03ec29380b503ce12442068ab0812f230c587800b0002003c3588e1d010231d439088cd10ee2c744628a331fe215f45d48549010d02461d0813e810f43c440083ff016604c42cd408199a62892030c8cd16ea23145c180808017157c009800a806b12b42c1400b8ad615a42b28a3314623b2434586e9161a231446588c316fa1dec5568b0f237a3a2c85d8ceb0c86020c0c187d710161f147d78de70015003e094800f1c8e018401a807b010e0004081811f002e02440ed83c119d60d0447488eb11da22046888cf510ee24dc0834091801e04a40fd406180c2005c2af801280c300d403d859d010e0004081811f025a003c0948017020a075c66c904b0872035c2a6806111020bf42a482c301ba33fa047c3c507860492043c035023e1a0400b40358252003c72380170002021c10086eb118a2df45ec808f0122025c01a89ed17021bac2b585690a9a233c3b088c3161e232c67a90bb0a92250c3ab92ab0726180201ac7030002005c0438201011e024404b86eb118a2df45ec88c3161e232c67a8b6f1d4a00d437588c516fa2f644618b0f02ae15ac2b486eb119633d44618b0f19d623145be8bd9119e1d84556931f15f2016c0788526812f080412186eb11862c3c00992d081231bac4628b7d17b2233c3b088c3161e232c5568a27149627c45c0859d161a2e0c5be8c4b0e3242ec32181790a9a15242d3408f802e1a040438017000235c400782010dd623145be8bd9119e1d844618b0f0252292c0478da303f62812047c6970d2a15ac38a84ad0a4d021e0078129209500ee32986190c2e234c9118f1c806b1c7c444854d078a0f0c2618086801f04a400b800f023e001c090808f006a00ec27c809111d2239c4758ca10ef633d485885ef182230341108a8f0fb632dc0e183f90179) (q (ReplayFast.packedGroup 6 0x15637588c5168216745be804511862c3c4658aad16de0a941e2818c80a30004489841115fe0f1c4238a571e5635940e5404d8dd6230c58788cb155a314c4628d4d0b3a2df45a08045119e1d840268479078a3a1c0c8812a809b16744898c53054a020c1cd8162808b190438382870b71010e37588c3161e108c2a3823e804f08fc0da87d506e5005600088c325a606ea008c16702d20c22006c001001a00440a4815e802300040068011145607dc05840118002478400a82010022011200ac001001a011410f88c511862c3c0008a5d126214dc0178157002d0036000800d00dd004637688c517062d0400a400d840200040088a2b1446279c48a86ed001a23144618b6f007a2d045878a2d1f22153c2a8827721e206341e1874517721182008c00123c2012437688c517062d04022801500021bb44618b0f1262299485d90f1002100567c88043004e0052021c6ed118a1b8c02140278b4616842a98026808b00046ee404396fa2c7c5a08c4b10023e442aa812e80570e7c784402380c608fc416847f082e06e200dc00103d100160a28d8f0009005637788c518961ba44628b411f2215546ed82e90056466c558400f8dda230c58e8b0f13621942006c00114560e5c0ca400b891e0532000c00100360034007921100150036005802f0a6e0034000800b01160cc437688c51706005494b88cd10ee232c41d8cf5001e00bc51380430ca6011418081d51e3a013406f8a6b0cee008a026c00f0fee3c74329800b07a2049c0268d6300a24202026c0bf0652429c5cd4045801e0e046c04043800222dc5124015801a002c04583310dda233443b88c3163a232c556883b19ea00bc29b800b001a022c17286e3001e00bc0008a2713f60f440218a250ca6085c00a8a1f049e3f3c07780a106520c8c0a0823304761fda021c00b0002245401786790045005647a8143031e005433b8c1d1d81010617382e50dc615b40c984110c7a177c57f8e67018100ee24588a10726361a007c03b001e00046b7800d04021bb4461800b0116010401e81ff03024b4c4fd4041801600bc29e80010016003404582010dda23144658cf5155a230c58e88cd10ee289c511802f16fa20ec48a8b83014a024c0208a1f008a35bc46787610fde312c02188011c0e0ba4026817700fa01fc2b081ab05a206cc79380a7047e0e0423f83eb07ea1b5a026c8c5189614e4467876111962ab446287ef047e09dc3d2847f0cd204e48328bb5086e0fe43ab83c902760acc1f7404197062df451180a51ade2454017855b00d614f401b84391d4a0b0c06e8040808b289c5118915144a045c0de4027804e05f418240439ade381c4fd40419ade2002006c00d0077000400dc103001f0124005400d801600bc000800d001e00f4329801b049e00cc5cd803b01720e3a01dc3a700ce224a019d01903fa049c05d400f8dd2002c0178537119a21dc465883b19ea002c00781ff005e000448a8a270266008e04d8a0c801f002c01785370dd2002c000802f143e156c4618b1d25390036005802f00020184005802f0a6e0004005800f007a1ba44678761119633d446188c5005e00344fd85390a7a289c82582f10cfe008c04a801b1ade1e84384865b100207541888aaf065626e403c81c88047003400089fb0016003c01e86e9118600bc33f8b1d11962ab44628a27122a287c2ad806b1f9e35bc6008aeb0872200407a82ed03a1003e0058001001a457c017806105e201240198a25144e27ec2cf86e9122a00bc29e867904d100360058001074e0f4403381a4801700040068101001a000402180010082080437688c3161e0034007800b0c9a01342af8b390e2e0eec33b803b008a14dc0114045808a067a01dcd930bce00ea026c2010a7214f437688c3161e31bc29b8a2313ce24542ba855f0e422ce4467876111962ab44628b831ade3e0c04e8ddb0f1609dc17488430726048c16a922a808300340008101001a0004021800d0016003c00085370c9a1ba44618b0f18de30544fd400d8016003c000800d00b2010402a8053009a076a02ac0590bce3ffa026c00f0016003402c80410402004c37688c3163a4b6450540418c9a412c1c7895f048245d2006c00b0bee003c35880010e06010409681d3020601ec02c81db0782003406b804d0e3616744748881033615242a685bb029e16da026c04102dd0036020800f001601640ed807b03a61ac42ce816f009a11dc00983c10e3623b443b88e9025a04143d98bf31d9e0d9417682eb0872003442684cd074a166c0d8871b11d22fbc09681050f662fcc27f82ed05d60152026c00f001619348ba4041801e002c02c85f70d6200043818075126a28b45288a0b0dd223145be8b83008208045e589f701fa3acc1c1830301961d442a4875a808301d4000800b001e020402683bb011a010433b869d03ba05fc103925e80831934020408d8c9a01040468677040e0772040c07514a2167404086e8809b294437488cf0ec223145be8059141601342568a51126a19342fb86b10e0645d423b875b0632413a046c64d22ea0234020824104461e1203ac00f0016024403a40118b3a1bb44618b0f11962ab44628b7d12260044208852701ba079c549409180b20f0437488c3163a004c96c408d8c9a45d402082410f0a44241024075801e002c02c86b100ea023410086e91186) (ReplayFast.packedGroup 6 0x9dc2d388a308c232dc323849e8003001c00b800100de135c003811f020a408c08340018402001c00b80010dda00344618b0f005603ac00380170002080437688c3161e0094015c007019100960038001002e003403d8201000e1bb44618b0f0aca01940aa8272800300041008007002e135c37688cb118623344678cf5161e2dd43b08eed004a00ac0698075016e01e487888af19f230442a68b910a0900ae10d8201000e1bb44618b0f119a2dd4776802b13e2279c2a78d0104961d2458a402b8282080437688cd16ea3bb44618b0f11962ab44628b4101ae29d477e8681162a32fc31d83bb0642081c2ee85e10dc600ac45785a6804b080400386ed119a2dd477688c3161e232c67a8017004a02040698075016e01e403e90f1115e340449f854d079215243b283f7009d00968c282010dda23345ba8eed01ae2c5465f818b0dda23145a088c3161e22bc051400180020312006c007001a005a000c0a9021a0804003801709ae03ec04a808100ea02dc03c805d0dda2c5400088cb0a920f0c1e2856919ea1f3c23083c90a9a3a6401240fb840203ec121801281f7001c71a40a981520312075c201000e1bb44618b0f00f638d43af40d7800e468203dc00700f628d2062c201000e1bb44618b0f002e03e406280c99c921d7c4f440c5818a080437688c3161e2f6c03dc2010dda23145a08efd11862c3c48c8551115e43c403d40c5800e210450b8c01146902a61008007002e1bac4618b0f09ae428c1dd87191c6a02da012c02505ae09da051cefd0aa201ee803876680ef15cc2a2815c80e31224450406d80e201da00dcb1500e9003605580e2800f001c006803d003a022c01782010036076c062885d020e01b408284d70a82040a006c0eb015204140e980d7011a001c006832d026e028c037400d81d602a40eb810503a6035c046800d00f6041c064822d03b635a4204827281f302ac0308c0100cd03ae07c80a98402001a043c5510561001e003802f010e03a204bc0930b4a0052043c007007a007404581f7012639d402c40538b4a2314461877b161e180c2928c72809742ec010c01300a1001e003806f000e0334358804b000e16bc010854b0d621bb446288c3161e2c744668877217603ac028cd0100c202ac04b84fd17521c5c2a485d3010d008637688cf0ec2230c58788c517062d044f38079122a29d42a88d01072e008485d90f10a9e0f243d7878900d20a240d8893a800f012c028808d01ae074c054805303b6024426b8105000e023400c869b02e614ec002929904e502a60e9808d09ae0414051c0a3000f048400380a919090146025805101f601ac49a89f713c2432c46288cb118615442a78b4117062ab458e8a7509ae28ec07e8a59203a18c450e826d1c320f2207ec06b14ea24d404885af0d6217dc00c87af0cee0e7454d8a1c81f7014402980fb09ae1bb44618b0f01fa03c407f8b1d142a4b5c51940ff990a27a448c802081fb09cc755840881f7099402c40f1815631cc04940518096099403586e9118a232c461877b155a2c3c85d90f10436028c04985a500a103be0c2854f04ed028e2f3864b04fd012e008808d03ee00440518011011a05940e980d700f604b407d81d7020a167402588e911ce23bc6508b410ec248fc077817108c20f0c34b90532111012e3588d010e4203c40258bc714ea213c3f188e103ce0b743b083f10a9e046207dc01101f3023407ac53b002503c631f86411a02012c2a8823e81df3e442a7855104ed000600081a681d300040c340e38002078a037c00100dd00e60008038803b000400e403f800200fa070c001045d037e0008f4681bb000459140d98002143a06ac001046d034e00080e2819b00048e440cb80024c2205ec001252902ee0008ae4816f000499e40b1800202c205ac001259102ae00091be814f00043e140a580023caa051c00102bd0286000920a813f0004975409d800249ea04cc00124a5025e000898a812b000449840938002295a048c00102390236000810a810300044fa407f8002038203ec001138d01e60008a2a80eb000452e406b80022992033c001143501860008a3880bf0004527405d8002277a02cc001141100de32083e480471bac5c088c50a4a4792008c0010022293c29d8261001900460008011011600bc00684eb0b3a016437588c51196230c4668b7d19ea20ec5568b1d10ee2f6402e8a5d05fa017c0708093161603fc29e806b0ab610e4400803705d23a94011405f80021bac4628b7d14ba0bf45ec88cb19ea1dec4a98b232396295c37c815080bb07dc0084059802200f42ce808b005e1bac29d80148023000400886eb118a2df45ec88c3161e232c5568ae1002e00342ce891321e2016499e8b8109ae46fa02ccb4104050046000800d0dd623145be8bd907f6000437588c3161e232c55688c516822df42ce801113ea011487880558aa20a92008c6b10022015437588c3161e232c5568c530b3a244c87883c90fc611844108411119e1d844628b8316fa017402f8395035e313c0f28cad160a0c0432280dd07e626aa02ac6eb11862c3c4658aad18a6167448990f108c21e2c4678761118a2e0c5be84eb00aa0e4c0f390d1108621fc1748ed51721015637588c3161e232c5568c530b3a244c8788461118a2df484e827680231ac402a86eb118a2e0c02681e50021))) (q (q (ReplayFast.packedGroup 6 0x644dc8a2d004a288a011ce1d003229445248def0212008a012c33d009900660158019004a00d200cc025005e0062015c015005600ec012807789ae03e2039ce8702b901065168003144900ee00e83d101020b4401f40078aea001a012c53b002a00ac03f8025012201dc01d801704ca3b6c020802b0dd2232c67a80a0808300ac01282650082005403f809100ee026401d809700e6106c4ab814701723f6c042808a8143152c5138d711821025e012802b002a01fc04880770c42027c11c409187a22d346978081152900ee132803a80ef00ac1328032804b01dc050802b0172009203bc4d7014200ee01580150076025c02a8091070201dc8018621014e173c312922308364b1c840808a814314ec4bd802b005e00ce2a580b080570054015803d003900060198000813f3f34000409d97c2000204dd07b0001026608d800080af015c00040978fe60002048c2df0001022e06d8000810f3fe4000408590720002008c011045102062c9800080f71afc00040778cea0002038d23d000101b6042800080cf41f40004065a15e0002031d07f00010186008878680bb039c0004059862e000202ac1fd0001012e1a1800080830d14000403b869e0002015c041005600ec02e804b006a135c0338cdd00c1012e00c80418002012c00a802b0236197c02080cc809714ec0008013002a00ac01d811b0cbe010476d833b000a152c0164005800a08e2020c0010a662a9201dc001069e0102015c03b00aa01e4015805d0dd6233443b88c3163a2c3c462806b0d6200d40254055807600ac00080e5068a1cec47b81cd185e03e2021c5410a8a24544e88a2300b229bc1998042808f244c068403b8a76011c066854b0075011e015800101ca00541a28aa511ee0e040028046809f1ba44628b7d17b2230c58788cb155a274451190f114de0152015c001009e01ac0158bbf0776171c07c404f8a7600ae0158019802603e2002c001000a0062023c62b200500ae0158e5f008e18ac37488c516fa437c26780b50b3e301401d4047802a08e400081ef008d00ee37488c516fa2f644618b0f11962ab45a08a23141a35bc7c6889b21e207ca00cc27106fa41f43278218802b005401d8019067a01f201dc03b0032017400ac1f7002900ee00a802f01c200ae0f68000802b006401d804f00b20054031805d03f21a0403290e70dd232fc5d288c51196230c2bb8b4119ea2c3c2a9802b0311019600c803b01ea0172031c33b13b5013e00c803b04ca017201dc04f002a005c37488c3161e00ec0508e9b013d016619d89d0802b006400a805900bb0cec02e4059803200540fc80f50426006200ac01500d6026402c80ab1dad016600a8019067a0cd403e40158a76013c00980010dd2230c5878e5f24d2005434590df0f06497200ac6e9118a2d0429f8b1f175e0052027c001044a006200dc001047207bc7fc401980360064017803912f60382020d16b0001009607b8000803707dc00cc01900d6026400d8041003201ac02c80250002220c2d6805c8083006402c802500d601040008783014a4352020c05d2196230c5878da3002602aa00cc53b003100de16a82890461006600c8037002d00ee6b88f50806f004c00c86eb11862c3c03288410d0249a200cc025003200045058389126a220c4f090cb118a232c46188cf0aa22d045568b1d0ec240140098a3b1c4e00dc52c901d01de118421d85630f4d00de2a8854f126a1ac42d785f70f5e01a450e859517510066012809100261bb44618b0f24d219dc345801924b900d629b8078805b287c555850a80571a048604025804a00ac02c806b0dd6230c58780ab1b4500ae0158a0b004a294437588c5168240144618b1d11962ab41c48a3b126a15447138037005a41b4718402d8b3a0ef45758460805700ac500892124aa2c5437588c51186233c0168b41161e1d848028e8b2156122c3d7402b8dd6230c587859d11962ab44628b7d168201145ec8087005500b61e08e8680571bac4618b0f0b3a232c55688c516fa2d040228bd9004a27f453d8054804b135c012809500b201ac02f80790dd2230c4678b0f0ec2218c6c18d0108c2026401a402589ae1bac4628b7d17b2437c72f88c5168214fc00ac64111862c3c4658aad010e0282008c2f10001001e45780768003000401780e90002022c0178007066200442d780250056025403a807917a6231446588c3163e33d458e80150bee11b402780610ada150c016838107060e4c02c83d1007e358c33b82d1015e05dc04e8071090500b6003802b00ea00040458bd3118a2c7c017802500f2013c2a1806111862c742b68015066200442fb88cf0ec2232c5568cf5170602542d78713005a01641e8803f0cee0b440bb848300761b8c22f8040805b00040458bd3119e1d8446287ed170600bc19882e51c0e04d40a58823060616a4016401591962ab4000808b000e037406580bd0bae0052012c00101160cc4008802f000e0094027802b00ea01640308bd307060b9478088c51196230c467809710022e0c3f6883b163a1d842368f9d026a052c0ea85cf080e019c06f845d089615b4056810f0d6d013e01580670002022c003807517a6233443b88cb107633d404a802f00fe2c2c06e809a805707dc0004025803a0f4401784db04e6063c6b192990d4602ec0b6814d00d900360c5809500c6) (ReplayFast.packedGroup 5 0x6400a84d70016195447a806700da01ec18d8d62800b001400f80210dd6231458f8b51119e1d844658aad0022003c52c8a3b0aaa2b6c0158027004500ae80e827513c200a61c0809a804f00644e480f30ace31fa007c6eb118a2c7c5a8800f004b1bac4618b0f004e15544658aad0b4a3a2c48983c50045003e37588c50aaa006458f8b5109d6233c3b088c3163a2c3c46587cf002216bc4e08a3321763df42a989b1001e0f241cc8069104e400c85583bb004a27640158037022604445e7901b08721062012c01900aa012c032832280470f242308631112e154c1334021804a007e002801f004200b45164021804600540088021003e00143588019126a27244f08a5914761bac4658aad15b640744678761002a0d640d8854f00d200a421a85510ce20572014c0290ace18f40394029919a21dc2a881a88047007c00286eb11862c3c0118019119a2dd477688cf0ec221dc01d40238032270464289ba804301542f3809d0ba2198402e8070803f001437584d7145a24545558a250026151c4618b0f11962ab485d866300a5001600a853b0009002e00988f50286007c04f800b21010046008802300f20124010402787863712010c011003201f402f802300f20cf463188c516fa232c67a8aad11862c3c4668b75004201d40358095016e16745d5891301aa081c02d83bb011e06b4067803102290086358801100d6008c03c801900fa318c466887711862c3c29b8b1d11962ab4462805f18a60082011c01104c2135c01c401183ee004200dc9e114be39e452c40118022010c0198043006a38743158011003200541ac84eb0422008c377889718fa231446588c30a8a151c1c0839903aa00a45be877b155a2c3c16180590b6e20ac061801b13c2272452c81d9203a009c47f8009016644a420b4043806a387431580110032098410886ef20060e6446288cb118623340b48b7d155a2c745ba8bd90026010c51689e11392022452c8a3b0aa640742768aeb04ee243c230404380260984008801904221bbc4628b7d006a02d486f804318a200b2021c0110032084437788c516fa2f644618b0f11962ab45b7862b20060e6470e80b5008e013a01ac019006a004437488c5118623344678b7d161e21dc3b08bd90422006406c8017007706c48788069170a42ec0764035802209940198005002900ce021881280570a14144852c803715d41524011802a006c00e801b005e1504132801b007a00bc10d801913721c745118d6f18c60cf42a28c7b118a230c2a38b7d1682011400881bf0ec500962a080128037099401982650dd223145be8bd904361ac401285410096099400c801a804b)) (q (ReplayFast.packedGroup 4 0xc00e8005000600bc0088019002a002c12780010caa019c04d889316b63e6a000c3d1007a00045cd803f06520b4402b80be800b000c00a801d000600f400a807f07a22d34697827305a2066494c40038006006403e800500f201ac00885af002a0d6463188c51196230c3bd8cf5155a2c3c85d800700ea02dc07180d50012024c06580bd0b4a1c9c25486430fae202c7d78ead0c1a00341fc8543187d002600580aa800f000c0358011000a01e400c807d18c6230c58790bb11962ab4462801506b2001c04980a50b4a147c4d58e8b12260f1404183c708221f14419800f1e5222dc0e280610182002406380b3225210f2007c00300d60044002801900fa318c4618b0f000e004c07840078d6201ac00c807d18c6230c58790bb119a21dc58e88c5001601e4028806a800b01dc001c0050006004400c821106560154043400580060cac0088019002a084402a809b00c60e0420f8d7d2005000e0028017000a000c00c86eb119a2dd477688c3161e233c3b08877000e1a0401d80190a1626ea003c0190076270a001c0050dd6232c67a88c516820044005800f0006485c00d80290e0d000e008800b249a001c00189290049001e37588c516821554008800b11862c3c4658cf514a6249486080070025003e0028011001609940208a268017) (ReplayFast.packedGroup 0 0x100de09940468001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z4083,Z892,Z892⟩,(R u105 (R u65 Z1675 65) 105),Z2713⟩,⟨⟨(R u7 Z297 7),Z3778,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1069 6),(R u6 Z1918 6),(R u51 Z2811 51)⟩,⟨⟨(R u91 Z506 91),Z3903,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1291 u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3983,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2422,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z956,Z4114,Z956,Z956⟩,(R Z1741 u100 100),Z2753⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3816,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1103 70),(R u7 Z1968 7),Z2841⟩,⟨⟨Z563,Z3925,Z563,Z563⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2274 u100 100) u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,Z1506,(R u57 Z2496 57),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,Z4136,Z992,Z992⟩,Z1800,Z2771⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3854,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1148 71),(R u48 Z2016 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,(R Z1399 u27 27),(R u46 Z2335 46),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1538 32),Z2579,Z3500⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3721,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1028 u5 5),Z4165,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1880,Z2792⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,(R Z1210 u96 96),(R u121 (R u105 Z2104 105) 121),Z2911⟩,⟨⟨(R u6 Z647 6),Z3965,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1433,(R u48 Z2386 48),Z3339⟩,⟨⟨Z856,Z4047,Z856,Z856⟩,(R u32 Z1592 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u51 Z902 51),Z4088,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1695,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3784,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),(R u6 Z1924 6),Z2815⟩,⟨⟨(R u91 Z519 91),Z3907,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1295 u58 58),(R u105 Z2200 105),Z3199⟩,⟨⟨(R u7 Z704 7),(R Z3991 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),(R Z2429 u112 112),Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3633,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z4120,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1746,Z2757⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3827,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R Z2854 u115 115)⟩,⟨⟨Z577,Z3931,Z577,Z577⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u46 Z2285 46),Z3257⟩,⟨⟨(R u48 Z746 48),Z4011,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1516,(R u57 (R u51 Z2503 51) 57),Z3445⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,(R (R Z1820 u44 44) u52 52),Z2779⟩,⟨⟨Z428,Z3861,Z428,Z428⟩,(R u71 Z1155 71),(R u48 Z2025 48),Z2890⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,(R u91 Z1409 91),(R u48 (R u46 Z2340 46) 48),Z3319⟩,⟨⟨(R u1 Z811 1),Z4031,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,(R (R Z2588 u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3746,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,Z1886,Z2797⟩,⟨⟨Z468,Z3883,Z468,Z468⟩,(R u57 Z1226 57),(R u105 Z2112 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3971,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1450 u61 61),(R u48 Z2390 48),Z3353⟩,⟨⟨Z866,Z4053,Z866,Z866⟩,(R (R u32 Z1609 32) u64 64),Z2688,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3612,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z4104 u100 100),Z925,Z925⟩,Z1705,Z2730⟩,⟨⟨(R u71 Z311 71),Z3791,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),(R u70 Z1941 70),Z2820⟩,⟨⟨Z532,(R Z3915 u100 100),Z532,Z532⟩,(R (R Z1317 u89 89) u122 122),(R Z2221 u123 123),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3995,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2433 u112 112),Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3645,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z4125,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1751,Z2761⟩,⟨⟨(R u1 Z379 1),Z3831,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u71 Z1993 71),Z2859⟩,⟨⟨Z590,Z3935,Z590,Z590⟩,(R u32 Z1388 32),Z2317,(R Z3261 u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4015,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1528 u96 96),Z2548,Z3477⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3708,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1004,Z4152,Z1004,Z1004⟩,Z1852,Z2783⟩,⟨⟨Z437,Z3866,Z437,Z437⟩,(R u32 Z1168 32),(R (R Z2059 u100 100) u112 112),Z2899⟩,⟨⟨(R Z628 u69 69),(R Z3955 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,(R u48 (R u46 Z2345 46) 48),Z3323⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1573 91),(R Z2593 u122 122),Z3514⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,(R Z1900 u69 69),Z2803⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,Z1269,(R u105 Z2145 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3975,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2395,Z3375⟩,⟨⟨Z875,Z4059,Z875,Z875⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2696 u100 100) u115 115),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z947 u115 115),(R Z4110 u100 100),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1716,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z315,Z3805,Z315,Z315⟩,(R u70 Z1097 70),(R Z1952 u110 110),Z2834⟩,⟨⟨(R Z552 u44 44),Z3919,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1321 u122 122),Z2265,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4001,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2450 46) 48),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3654,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4130,Z982,Z982⟩,(R u51 Z1760 51),Z2766⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u71 Z2004 71),Z2875⟩,⟨⟨(R Z601 u5 5),Z3939,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1392 32),(R u48 (R u46 Z2331 46) 48),Z3295⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,(R Z1533 u96 96),(R (R Z2563 u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3715,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z4161,Z1019,Z1019⟩,Z1869,Z2787⟩,⟨⟨Z446,Z3875,Z446,Z446⟩,(R u32 Z1178 32),(R u121 (R u105 Z2096 105) 121),Z2907⟩,⟨⟨(R u6 Z635 6),Z3959,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2382,Z3331⟩,⟨⟨Z849,Z4043,Z849,Z849⟩,(R u91 Z1579 91),(R u51 Z2613 51),Z3521⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3763,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1060 6),(R u6 Z1909 6),(R u51 Z2807 51)⟩,⟨⟨(R Z498 u27 27),Z3899,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1277,Z2170,Z3098⟩,⟨⟨(R u7 Z688 7),Z3979,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1476 u89 89) u125 125),Z2401,Z3382⟩,⟨⟨Z882,(R Z4078 u100 100),Z882,Z882⟩,(R u1 Z1653 1),Z2703,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,Z4085,Z894,Z894⟩,(R u105 (R u65 Z1681 65) 105),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3780,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1071 6),(R u46 (R u6 Z1920 6) 46),(R u51 Z2812 51)⟩,⟨⟨(R u91 Z510 91),Z3904,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1292 u58 58),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u7 Z700 7),Z3984,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1482 32),Z2424,Z3390⟩⟩,⟨⟨⟨Z35,Z3625,Z35,Z35⟩,⟨Z957,Z4116,Z957,Z957⟩,(R Z1742 u100 100),Z2754⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3817,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u7 Z1971 7),Z2846⟩,⟨⟨Z574,Z3926,Z574,Z574⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2276,Z3245⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,Z1512,(R u57 Z2497 57),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,Z4137,Z993,Z993⟩,Z1803,Z2776⟩,⟨⟨Z421,Z3858,Z421,Z421⟩,(R u71 Z1150 71),(R u48 Z2019 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,(R u91 Z1403 91),(R u46 Z2336 46),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),Z2580,Z3501⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4166,Z1034,Z1034⟩,Z1881,Z2793⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,(R Z1213 u96 96),(R u121 (R u105 Z2106 105) 121),(R u57 Z2927 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3966,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1436,(R u48 Z2387 48),Z3341⟩,⟨⟨Z858,Z4049,Z858,Z858⟩,(R u32 Z1593 32),(R (R u51 Z2620 51) u59 59),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z905 51),Z4089,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1696,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3786,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),(R u46 (R u6 Z1925 6) 46),(R u51 Z2817 51)⟩,⟨⟨Z522,Z3908,Z522,Z522⟩,Z1306,Z2203,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z3992 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2430 u112 112),Z3413⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3635,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z4121,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1747,Z2758⟩,⟨⟨Z368,Z3828,Z368,Z368⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R Z2855 u115 115)⟩,⟨⟨Z578,Z3932,Z578,Z578⟩,Z1375,(R (R Z2302 u41 41) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4012,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1517,(R u57 Z2505 57),Z3446⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨Z1001,Z4149,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),Z2780⟩,⟨⟨Z431,Z3862,Z431,Z431⟩,(R u71 Z1156 71),(R u48 Z2028 48),Z2891⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,(R u91 Z1410 91),(R u48 (R u46 Z2341 46) 48),Z3320⟩,⟨⟨Z814,Z4032,Z814,Z814⟩,(R Z1560 u27 27),(R (R Z2589 u113 113) u122 122),Z3509⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3749,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1890,Z2800⟩,⟨⟨Z469,Z3884,Z469,Z469⟩,(R u57 Z1234 57),Z2117,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3972,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R u48 Z2392 48),Z3359⟩,⟨⟨Z868,Z4054,Z868,Z868⟩,(R (R u32 Z1610 32) u64 64),Z2691,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z926 91),(R Z4106 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1707,Z2736⟩,⟨⟨(R u71 Z312 71),Z3792,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2821⟩,⟨⟨Z538,(R Z3916 u100 100),Z538,Z538⟩,(R (R Z1318 u89 89) u122 122),Z2252,Z3211⟩,⟨⟨(R u71 Z721 71),Z3996,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1492 32),(R u48 (R u46 Z2437 46) 48),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3651,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4127,Z979,Z979⟩,(R u51 Z1752 51),Z2762⟩,⟨⟨(R u1 Z382 1),Z3832,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),(R u71 Z1994 71),Z2862⟩,⟨⟨Z592,Z3936,Z592,Z592⟩,Z1389,(R u105 Z2320 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4016,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),Z2551,Z3483⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3710,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1005,Z4158,Z1005,Z1005⟩,Z1860,Z2784⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,(R u32 Z1172 32),(R (R Z2062 u100 100) u112 112),Z2902⟩,⟨⟨(R Z631 u69 69),(R Z3956 u100 100),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,(R u46 Z2346 46),Z3325⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4038,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,(R u51 Z2606 51),Z3515⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),(R Z1901 u69 69),Z2804⟩,⟨⟨Z481,Z3896,Z481,Z481⟩,Z1272,(R u105 Z2147 105),Z3095⟩,⟨⟨(R u70 Z676 70),Z3976,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2396,Z3376⟩,⟨⟨Z876,Z4060,Z876,Z876⟩,(R u1 Z1644 1),(R (R Z2697 u100 100) u115 115),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R Z4111 u100 100),Z951,Z951⟩,Z1725,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3806,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1099 70),Z1958,Z2835⟩,⟨⟨(R Z553 u44 44),Z3920,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1353 91),(R (R Z2270 u100 100) u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4002,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4131,Z986,Z986⟩,(R u51 Z1763 51),Z2767⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3839,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1142 71),Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3940,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1393 32),(R u48 (R u46 Z2332 46) 48),Z3301⟩,⟨⟨(R u1 Z795 1),Z4022,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R (R Z2565 u52 52) u58 58),Z3495⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3716,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z4162,Z1022,Z1022⟩,(R Z1874 u5 5),Z2788⟩,⟨⟨Z450,Z3876,Z450,Z450⟩,(R u32 Z1181 32),(R u121 (R u105 Z2098 105) 121),Z2908⟩,⟨⟨(R u6 Z638 6),Z3960,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1429,(R u48 Z2383 48),Z3333⟩,⟨⟨Z850,Z4044,Z850,Z850⟩,(R Z1584 u96 96),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3522⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3764,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2808⟩,⟨⟨(R Z499 u27 27),Z3900,(R Z499 u27 27),(R Z499 u27 27)⟩,Z1280,Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1477 u89 89) u125 125),Z2419,Z3384⟩,⟨⟨Z884,Z4079,Z884,Z884⟩,(R u1 Z1656 1),Z2704,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z4086,Z896,Z896⟩,(R u105 (R u65 Z1684 65) 105),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3782,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),(R u6 Z1921 6),(R u51 Z2813 51)⟩,⟨⟨(R u91 Z512 91),Z3905,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1293 u58 58),(R (R Z2196 u41 41) u59 59),(R u46 Z3178 46)⟩,⟨⟨(R u7 Z701 7),Z3987,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),Z2425,Z3408⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3629,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z959,Z4118,Z959,Z959⟩,(R Z1743 u100 100),Z2755⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u7 Z1973 7),Z2847⟩,⟨⟨Z575,Z3929,Z575,Z575⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u46 Z2278 46),Z3246⟩,⟨⟨(R u32 Z742 32),Z4009,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1513,(R u57 (R u51 Z2499 51) 57),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4138,Z998,Z998⟩,Z1806,Z2777⟩,⟨⟨Z424,Z3859,Z424,Z424⟩,(R u71 Z1152 71),(R u48 Z2022 48),Z2886⟩,⟨⟨Z616,Z3945,Z616,Z616⟩,(R u91 Z1404 91),(R u46 Z2337 46),Z3317⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),Z2583,Z3505⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3724,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4167,Z1035,Z1035⟩,Z1883,Z2794⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,(R u57 Z1223 57),(R u121 (R u105 Z2107 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R u48 Z2388 48),Z3351⟩,⟨⟨Z860,(R Z4051 u100 100),Z860,Z860⟩,(R u32 Z1595 32),Z2684,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z911 51),(R Z4102 u100 100),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1701,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3787,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1079,(R u70 Z1935 70),(R u51 Z2818 51)⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,Z1307,(R u105 Z2209 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z709,Z3993,Z709,Z709⟩,Z1487,(R Z2431 u112 112),Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z4122,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1748,Z2759⟩,⟨⟨(R u1 Z370 1),Z3829,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u7 Z1978 7),(R Z2857 u115 115)⟩,⟨⟨Z579,Z3933,Z579,Z579⟩,(R u32 Z1386 32),(R u105 Z2313 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4013,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1525,(R u57 Z2506 57),Z3462⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,⟨Z1002,Z4150,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),Z2781⟩,⟨⟨Z433,Z3863,Z433,Z433⟩,Z1158,Z2034,Z2896⟩,⟨⟨Z625,Z3951,Z625,Z625⟩,(R u91 Z1411 91),(R u48 (R u46 Z2342 46) 48),Z3321⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),(R (R Z2591 u113 113) u122 122),Z3510⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3756,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,Z1892,Z2801⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,(R u57 Z1235 57),(R u46 Z2135 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1452 u61 61),Z2393,Z3372⟩,⟨⟨Z870,Z4056,Z870,Z870⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2694 u100 100) u115 115),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z929 91),(R Z4108 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1710,Z2742⟩,⟨⟨(R u71 Z313 71),Z3801,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R u51 Z2823 51)⟩,⟨⟨(R Z550 u44 44),Z3917,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1319 u89 89) u122 122),Z2253,Z3231⟩,⟨⟨(R u71 Z723 71),Z3997,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2439 46) 48),Z3425⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨Z980,Z4128,Z980,Z980⟩,(R u51 Z1754 51),Z2764⟩,⟨⟨(R Z391 u41 41),Z3833,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2863⟩,⟨⟨Z596,Z3937,Z596,Z596⟩,Z1390,(R (R Z2326 u110 110) u125 125),Z3291⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4018,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1530 u96 96),Z2560,Z3488⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3712,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z4159,Z1006,Z1006⟩,Z1864,Z2785⟩,⟨⟨Z442,Z3873,Z442,Z442⟩,(R u32 Z1174 32),(R (R Z2063 u100 100) u112 112),Z2903⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1421,(R u46 Z2348 46),Z3327⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,Z1576,(R u51 Z2607 51),Z3517⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3761,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),(R Z1903 u69 69),Z2805⟩,⟨⟨Z487,Z3897,Z487,Z487⟩,Z1274,(R u105 Z2152 105),Z3096⟩,⟨⟨(R Z682 u110 110),Z3977,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1462,Z2398,Z3378⟩,⟨⟨Z878,Z4061,Z878,Z878⟩,(R u1 Z1647 1),(R (R Z2698 u100 100) u115 115),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R Z4112 u100 100),Z952,Z952⟩,Z1727,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3810,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1100 70),(R u7 Z1965 7),Z2836⟩,⟨⟨Z557,Z3921,Z557,Z557⟩,(R u91 Z1356 91),(R (R Z2271 u100 100) u112 112),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,(R u57 (R u51 Z2490 51) 57),Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,Z4133,Z987,Z987⟩,Z1768,Z2768⟩,⟨⟨(R u65 Z405 65),Z3840,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3941,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1394 32),(R u48 (R u46 Z2333 46) 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u1 Z798 1),Z4023,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1536 32),(R Z2566 u58 58),Z3496⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3718,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4163,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1875 u5 5),Z2790⟩,⟨⟨Z453,Z3877,Z453,Z453⟩,Z1186,(R u121 (R u105 Z2100 105) 121),Z2909⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3961,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1430,(R u48 Z2384 48),Z3335⟩,⟨⟨Z852,Z4045,Z852,Z852⟩,(R u32 Z1589 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3775,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1065 6),(R u46 (R u6 Z1914 6) 46),Z2809⟩,⟨⟨(R Z500 u27 27),Z3901,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1283,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),Z2420,Z3385⟩,⟨⟨Z886,Z4080,Z886,Z886⟩,(R Z1661 u41 41),Z2707,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4087,Z898,Z898⟩,Z1693,Z2723⟩,⟨⟨(R u71 Z302 71),Z3783,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1923 6) 46),Z2814⟩,⟨⟨(R u91 Z516 91),Z3906,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1294 u58 58),(R u105 Z2197 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3988,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),Z2427,Z3410⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3632,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4119,Z963,Z963⟩,Z1744,Z2756⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3826,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u7 Z1974 7),(R Z2853 u115 115)⟩,⟨⟨Z576,Z3930,Z576,Z576⟩,(R (R u91 Z1373 91) u123 123),(R u46 Z2280 46),Z3247⟩,⟨⟨(R u32 Z745 32),Z4010,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1514,(R u57 (R u51 Z2502 51) 57),Z3443⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z999,Z4139,Z999,Z999⟩,Z1812,Z2778⟩,⟨⟨Z425,Z3860,Z425,Z425⟩,(R u71 Z1153 71),Z2023,Z2887⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,(R u91 Z1405 91),(R u46 Z2339 46),Z3318⟩,⟨⟨(R u1 Z809 1),Z4030,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1549,Z2586,Z3506⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3735,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,Z1884,Z2796⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,(R u57 Z1225 57),(R u121 (R u105 Z2109 105) 121),Z3052⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3970,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1445,(R u48 Z2389 48),Z3352⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,(R u32 Z1608 32),Z2686,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z919 u27 27),(R Z4103 u100 100),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1704,Z2729⟩,⟨⟨(R u71 Z310 71),Z3789,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1086 70),(R u70 Z1938 70),(R u51 Z2819 51)⟩,⟨⟨Z529,Z3912,Z529,Z529⟩,Z1312,(R u105 Z2211 105),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3994,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R Z2432 u112 112),Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z4123,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u51 Z1749 51),Z2760⟩,⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u71 Z1988 71),(R Z2858 u115 115)⟩,⟨⟨Z580,Z3934,Z580,Z580⟩,(R u32 Z1387 32),(R u105 Z2315 105),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4014,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1526,Z2541,Z3463⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨Z1003,Z4151,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),Z2782⟩,⟨⟨Z434,Z3864,Z434,Z434⟩,Z1163,Z2040,Z2897⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R u48 (R u46 Z2343 46) 48),Z3322⟩,⟨⟨(R u65 Z824 65),(R Z4036 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),(R (R Z2592 u113 113) u122 122),Z3512⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3758,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,Z1895,Z2802⟩,⟨⟨Z474,Z3886,Z474,Z474⟩,(R Z1237 u27 27),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3974,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2394,Z3373⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,(R (R u32 Z1612 32) u64 64),(R Z2695 u115 115),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),(R Z4109 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1715,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1095 70),(R u70 Z1950 70),(R u51 Z2824 51)⟩,⟨⟨(R Z551 u44 44),Z3918,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1320 u89 89) u122 122),Z2259,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3998,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1494 32),(R u48 Z2444 48),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3653,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4129,Z981,Z981⟩,(R u51 Z1758 51),Z2765⟩,⟨⟨(R u65 Z396 65),Z3835,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2869⟩,⟨⟨Z599,Z3938,Z599,Z599⟩,Z1391,(R u48 (R u46 Z2330 46) 48),Z3292⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4020 u100 100),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1531 u96 96),(R (R Z2562 u52 52) u58 58),Z3489⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4160,Z1013,Z1013⟩,Z1866,Z2786⟩,⟨⟨Z443,Z3874,Z443,Z443⟩,Z1176,(R u121 (R u105 Z2093 105) 121),Z2906⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,(R Z1427 u96 96),(R u46 Z2354 46),Z3328⟩,⟨⟨Z847,Z4041,Z847,Z847⟩,(R u91 Z1578 91),(R u51 Z2610 51),Z3519⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3762,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),Z1905,Z2806⟩,⟨⟨(R Z495 u27 27),Z3898,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1275,(R (R Z2169 u110 110) u122 122),Z3097⟩,⟨⟨Z686,Z3978,Z686,Z686⟩,Z1468,Z2399,Z3380⟩,⟨⟨Z880,Z4062,Z880,Z880⟩,(R u1 Z1650 1),Z2700,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z4113,Z954,Z954⟩,Z1736,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3811,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1102 70),(R u7 Z1967 7),Z2840⟩,⟨⟨Z560,Z3922,Z560,Z560⟩,(R u91 Z1365 91),(R Z2272 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,(R u57 Z2493 57),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3660,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,Z4135,Z988,Z988⟩,(R (R Z1796 u100 100) u115 115),Z2770⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3841,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1146 71),Z2014,(R Z2883 u64 64)⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,Z1395,(R u46 Z2334 46),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1537 32),(R (R Z2567 u52 52) u58 58),Z3498⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3719,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4164,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1876 u5 5),Z2791⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,Z1196,(R u121 (R u105 Z2102 105) 121),Z2910⟩,⟨⟨(R u6 Z644 6),Z3962,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,(R u48 Z2385 48),Z3337⟩,⟨⟨Z854,Z4046,Z854,Z854⟩,(R u32 Z1590 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3531⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3776,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1067 6),(R u6 Z1915 6),Z2810⟩,⟨⟨(R u91 Z503 91),Z3902,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1286,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3982,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),Z2421,Z3386⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,(R u65 Z1673 65),Z2710,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
