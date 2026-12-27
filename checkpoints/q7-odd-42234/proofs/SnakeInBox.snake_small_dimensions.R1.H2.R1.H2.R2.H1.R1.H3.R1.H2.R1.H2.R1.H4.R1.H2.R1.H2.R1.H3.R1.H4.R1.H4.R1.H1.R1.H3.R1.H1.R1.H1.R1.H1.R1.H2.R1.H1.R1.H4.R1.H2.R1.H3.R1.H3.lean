import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010416) (lf 193520355377184)) (node (node (lf 647199) (lf 3391835) (lf 647199) (lf 647199)) (lf 3020251173) (lf 8486466157489704943750) (lf 1621361843396739112)) (node (node (lf 10256777031044682629126) (lf 57349) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 7449862223) (lf 16040911055)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 136903762026649) (lf 17249050873))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 15772475619)) (node (node (lf 401425) (lf 3424615) (lf 401425) (lf 401425)) (lf 15906250925) (lf 972888033719779464) (lf 130307900334251)) (node (node (lf 10330428900450345598984) (lf 13422362629) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 114912858317001) (lf 17248919761)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 122610245001371) (lf 3547567))) (node (node (node (lf 1122439) (lf 3424579) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 50031738740763) (lf 16912449541) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128022) (lf 5704933397) (lf 25233924152)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 8389304349) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3408207) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 130857387704518)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 14027432139) (lf 139104127590605)) (node (node (lf 981886983952629915) (lf 13422878792) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 122610110881991) (lf 210015244632158)) (node (node (lf 1351717) (lf 117659019165736) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 69825364418591) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 116560715481146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441184869865881632) (lf 6778806339)) (node (node (lf 1433745) (lf 3375457) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 5436416009) (lf 61030211084363)) (node (node (lf 10671562903) (lf 139269) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 14966989007) (lf 140203773485287)) (node (node (lf 4228112411) (lf 10201735192) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 1117012018962530456) (lf 3195139))) (node (node (node (lf 172037) (lf 3522875) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 138551887888456) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 15772442787)) (node (node (lf 1450129) (lf 3309929) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 58829979623499) (lf 1071986469458690250)) (node (node (lf 119307817394327) (lf 14362001413) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 5839167571) (lf 140753462198448)) (node (node (lf 1318945) (lf 15302008932) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 122060489179290) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 139652339056726) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1053955576194228418) (lf 16980484331)) (node (node (lf 87421711769747) (lf 1187847) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 14497259716) (lf 140754200232120)) (node (node (lf 6644129827) (lf 117657945423896) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 8523604059) (lf 3227925))) (node (node (node (lf 1286277) (lf 3227987) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 127007083520195) (lf 130857387475110)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 15906513101) (lf 69826438324327)) (node (node (lf 237595) (lf 14362402902) (lf 237595) (lf 237595)) (lf 16711622825) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 128654135607336) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 140202699612367) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 6913024035)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 110514274869385) (lf 61030076801067)) (node (node (lf 118208171532435) (lf 10200743941) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782372) (lf 16040714443) (lf 140203773452495)) (node (node (lf 6375858207) (lf 12080783412) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 6376087627) (lf 3260675))) (node (node (node (lf 1220741) (lf 3375425) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 125358553464916) (lf 3288670247) (lf 3288670247)) (lf 55531042054213) (lf 7315693637)) (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 12175256455500821782594) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 15301640197) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606359) (lf 6107619411) (lf 140753327751344)) (node (node (lf 2214830105) (lf 15704662122) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 745501) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3342663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828759099802157192) (lf 136354072559706) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172895966150788) (lf 6913024071)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 1679437) (lf 130307900350669)) (node (node (lf 120407060603027) (lf 10201653272) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 118761551593620) (lf 208915598770236)) (node (node (lf 12013838499) (lf 128653061865496) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913244) (lf 8523604047) (lf 3227927))) (node (node (node (lf 1679533) (lf 3473749) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (lf 118211393151171) (lf 6913040425)) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482931) (lf 5436465227) (lf 69826438291535)) (node (node (lf 499741) (lf 15301927012) (lf 499741) (lf 499741)) (lf 136901614280857) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 1144036915530088654) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 139650460008506) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 15504023779)) (node (node (lf 927837191354318982) (lf 3424613) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 119311039013061) (lf 13355929156955920744490)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 16040960177)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 6107521051) (lf 3416479))) (node (node (node (lf 73735) (lf 3506497) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 138552693194836) (lf 3288670217) (lf 3288670217)) (lf 97926681115943859833552900) (lf 13134568224772871192612)) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 120410282221763) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 15704342533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 6107586579) (lf 203416228479026)) (node (node (lf 88521290514576) (lf 16912621692) (lf 88521290514576) (lf 88521290514576)) (lf 68723570810925) (lf 1024085) (lf 3162383))) (node (node (node (lf 630801) (lf 3162443) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 131407143526599)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 663629) (lf 15906676941)) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1540282755446358038) (lf 17181941948)) (node (node (lf 15235080355) (lf 98967321215016) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 52232909938719) (lf 3424537))) (node (node (node (lf 647185) (lf 3424599) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 7896134315035445444742) (lf 8121000009)) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 5302214727) (lf 17114718443)) (node (node (lf 12684894365) (lf 15704580202) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 4228358193) (lf 1144036915261587614) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010400) (lf 1859683)) (node (node (lf 647215) (lf 3178845) (lf 647215) (lf 647215)) (lf 4094009387) (lf 1646665) (lf 1621361843262521384)) (node (node (lf 87421443301523) (lf 1105925) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 100949364644900102929465414) (lf 16040911023)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 136903761928345) (lf 141304291885304))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 126457259802696) (lf 15503532199) (lf 15503532199)) (lf 15235342531) (lf 15504007363)) (node (node (lf 663569) (lf 3457383) (lf 663569) (lf 663569)) (lf 12684992677) (lf 972891882211819656) (lf 131407411962059)) (node (node (lf 10330428900450345582600) (lf 13422862408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571364) (lf 14027448521) (lf 17248919729)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 14899962058) (lf 3383707))) (node (node (node (lf 1237127) (lf 3490115) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 128657222615126) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 129757741859012)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 50031738707987) (lf 16912523388) (lf 50031738707987) (lf 50031738707987)) (lf 101167016493206) (lf 5704818709) (lf 141303956054201)) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 12839492371139302883356) (lf 3326223))) (node (node (node (lf 1286289) (lf 3178833) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 136354877866086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 130857387704486)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 13758980293) (lf 139104127590573)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 122610110881943) (lf 210015244632126)) (node (node (lf 29139809902627) (lf 119858042454056) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 122610245099727) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 117660227125306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 6778806307)) (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 12101424440460528091144) (lf 61030211084331)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 16040730831) (lf 131407411994831)) (node (node (lf 6375596059) (lf 11274616849) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 1117012018962432152) (lf 3219847))) (node (node (node (lf 303109) (lf 3178813) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 139651399532616) (lf 15503581351) (lf 15503581351)) (lf 55530236715075) (lf 8634112179769926238370)) (node (node (lf 1712273) (lf 3342697) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 58829174300739) (lf 1071986469458690218)) (node (node (lf 119309428007063) (lf 14362386518) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 6107603027) (lf 130857723101360)) (node (node (lf 2214846489) (lf 15435874321) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 745557) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 125358956118106) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1053962173398221003) (lf 15906726093)) (node (node (lf 102815008792731) (lf 1105937) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 14497259668) (lf 16711876792)) (node (node (lf 87650737709102135901454371) (lf 119856968712216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 6376054863) (lf 3277077))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 15906480325) (lf 61030076833871)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 122060287959190) (lf 141304358887647)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 140202699612319) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 7181459523)) (node (node (lf 1433759) (lf 3309923) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 119311039013063) (lf 13355938164705535475786)) (node (node (lf 14429642899) (lf 10201636888) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608782356) (lf 14966972615) (lf 140203773452463)) (node (node (lf 10805829787) (lf 12482723857) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 6376087579) (lf 3293443))) (node (node (node (lf 1351813) (lf 3408193) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 126458065109076) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 7315693605)) (node (node (lf 5570207763) (lf 3457387) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 12175328513094859710530) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 15301910628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308711) (lf 5839151171) (lf 811091)) (node (node (lf 270365) (lf 16643981329) (lf 270365) (lf 270365)) (lf 8389107765) (lf 8389353557) (lf 3260685))) (node (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 7449927751)) (node (node (lf 46732801155093) (lf 3375481) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 5167996997) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 11274616839) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 1761367) (lf 141304224653501)) (node (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (lf 1135011022429847708) (lf 8523603999) (lf 3277079))) (node (node (node (lf 918828892453732484) (lf 3490133) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 139654889193596) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 8121016393)) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 5436465223) (lf 69826438291503)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 88255274378863047984037892) (lf 109963242962996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 1004422578034032798) (lf 3408169)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 116561655005256) (lf 11342766243) (lf 11342766243)) (lf 13356277955) (lf 15772459235)) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 119310502109321) (lf 13355938164155175485482)) (node (node (lf 31338296188951) (lf 12080685108) (lf 31338296188951) (lf 31338296188951)) (lf 103915996995733) (lf 1712209) (lf 17248936145)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 52232909905947) (lf 3449251))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 130307497681093)) (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 15704563818) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259543) (lf 102157552558725185994768402) (lf 1859763)) (node (node (lf 88521290481808) (lf 17046683665) (lf 88521290481808) (lf 88521290481808)) (lf 68723570810909) (lf 696349) (lf 3211535))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 136354743648356) (lf 58827026554915) (lf 58827026554915)) (lf 56630687899719) (lf 131407143526567)) (node (node (lf 83418980840616371454885892) (lf 3473785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 7315529805) (lf 15906676909)) (node (node (lf 120409073868947) (lf 12482723847) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 1540278906820018198) (lf 16980476092)) (node (node (lf 12013887651) (lf 102265856147496) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 69825364451407) (lf 3490073))) (node (node (node (lf 385031) (lf 3473751) (lf 385031) (lf 385031)) (lf 1053944578930204834) (lf 8486430125394151096454) (lf 8120999977)) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (lf 1466531) (lf 6375989323) (lf 16040943823)) (node (node (lf 12684861589) (lf 16643981319) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 136903762043033) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 4228358177) (lf 778321) (lf 3195179))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969645944864) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 3277149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 44535120453701) (lf 1925227)) (node (node (lf 10268893331) (lf 1089543) (lf 10268893331) (lf 10268893331)) (lf 31339638579237) (lf 14027448523) (lf 17114718415)) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (lf 11584834534455803985946) (lf 1117012018962530504) (lf 3162371))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 128656283091016) (lf 11745419427) (lf 11745419427)) (lf 15235375299) (lf 15504007331)) (node (node (lf 1187977) (lf 3178857) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 972891882211803272) (lf 131407411962027)) (node (node (lf 101715094462613) (lf 14227767301) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 14027432137) (lf 17248690353)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 14899962010) (lf 3178761))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 136353804124246) (lf 97318121808009) (lf 97318121808009)) (lf 117111747322053) (lf 129757741858980)) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 129207314768067) (lf 13429788191944442740780)) (node (node (lf 10404224882845128286226) (lf 17046683653) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 1531270608053633044) (lf 17181909208)) (node (node (lf 2886000675) (lf 109961363914776) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 1826911) (lf 3178773))) (node (node (node (lf 1417361) (lf 3211601) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 1071983720075411622)) (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 2214830107) (lf 14228185172) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 119311441649815) (lf 210015244501054)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 140202699612375) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 119859250413626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 7181492323)) (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 114912455614661) (lf 59930565173291)) (node (node (lf 14429659287) (lf 1089553) (lf 14429659287) (lf 14429659287)) (lf 29140480991253) (lf 13893198023) (lf 131407411994799)) (node (node (lf 4228112407) (lf 11275477032) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1117012018828214424) (lf 3227907))) (node (node (node (lf 565253) (lf 3277119) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 117661971955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 1876069)) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 58829979639883) (lf 1071986469458493610)) (node (node (lf 119307280490633) (lf 14630469637) (lf 119307280490633) (lf 119307280490633)) (lf 12819308723) (lf 5704933443) (lf 1153052362329948336)) (node (node (lf 2214846489) (lf 15436226662) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 745549) (lf 3178765))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 828755251310133384) (lf 126458467762266) (lf 828755251310133384) (lf 828755251310133384)) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 29139004465171) (lf 3506547) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1053962173263995074) (lf 15906726061)) (node (node (lf 120407194837147) (lf 1187975) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 118761551593620) (lf 2072701)) (node (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 8523604055) (lf 3162391))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 8121016421)) (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 1062963875027697860) (lf 69826438324303)) (node (node (lf 270365) (lf 14630838362) (lf 270365) (lf 270365)) (lf 101716973658265) (lf 118761685827734) (lf 141304358887615)) (node (node (lf 55528894308389) (lf 138549740404776) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 140202699579599) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 136351925076026) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033746499) (lf 7181459491)) (node (node (lf 1695903) (lf 3375461) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 114912455614601) (lf 13355938164705535475754)) (node (node (lf 14429708439) (lf 11274616837) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 16040714439) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 12483436602) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 6107586635) (lf 3326211))) (node (node (node (lf 1613957) (lf 3440961) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 128657088397396) (lf 3288670245) (lf 3288670245)) (lf 97926090784102505085681668) (lf 6778560549)) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 120410416455883) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 15435874309) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819308695) (lf 5839151123) (lf 811059)) (node (node (lf 270361) (lf 16644186232) (lf 270361) (lf 270361)) (lf 8389107757) (lf 8389353549) (lf 3293453))) (node (node (node (lf 237585) (lf 3457353) (lf 237585) (lf 237585)) (node (lf 25841543503907) (lf 139652607492186) (lf 25841543503907) (lf 25841543503907)) (lf 43435608825923) (lf 61029808365639)) (node (node (lf 46732801187861) (lf 3408249) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 630859) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 1540282755446358086) (lf 17181941996)) (node (node (lf 11476983971) (lf 138548666662936) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 52232909938767) (lf 3375385))) (node (node (node (lf 253969) (lf 3359063) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 127008023044291) (lf 8121016361)) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 6376005711) (lf 13503516619794991923246)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 119311441764505) (lf 140754603065534)) (node (node (lf 95119098552483) (lf 116560312827956) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 1144036915530088606) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 117661166649416) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 15369789635)) (node (node (lf 139273) (lf 3539301) (lf 139273) (lf 139273)) (lf 11879686309) (lf 972891882211819716) (lf 131407546245323)) (node (node (lf 10330428900450345598996) (lf 12482723845) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916265447589) (lf 5436465225) (lf 17248936113)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 50033349713947) (lf 3482023))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 119861129461846) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 130307497681061)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 1744981) (lf 1851570)) (node (node (lf 88521156264080) (lf 17046839422) (lf 88521156264080) (lf 88521156264080)) (lf 95509714816837451367415836) (lf 1024077) (lf 3244303))) (node (node (node (lf 630813) (lf 3244363) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 138553766936676) (lf 58827831894059) (lf 58827831894059)) (lf 47834057990211) (lf 127008828350631)) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 630853) (lf 16980484301)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 15235113123) (lf 109962437656616) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 69825364451359) (lf 3522841))) (node (node (node (lf 647175) (lf 3490135) (lf 647175) (lf 647175)) (lf 1417261) (lf 8486466154191170060422) (lf 6778593321)) (node (node (lf 10256524826167014998022) (lf 3506559) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466515) (lf 7449731147) (lf 16040943791)) (node (node (lf 846764701413228692) (lf 16644104312) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576115739) (lf 136903762026697) (lf 17249067261)) (node (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (lf 4094042145) (lf 778273) (lf 3244331))))) (node (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 109963645616186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969377509408) (lf 7181475939)) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 5436416069) (lf 61030211084387)) (node (node (lf 118207768879251) (lf 1106053) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 14027448519) (lf 17114718383)) (node (node (lf 2080595991) (lf 10200743953) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 977398781112287384) (lf 3187075))) (node (node (node (lf 73733) (lf 3473723) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 1017924579749298371) (lf 15772442819)) (node (node (lf 1319057) (lf 3211625) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 1663051) (lf 129207851638955)) (node (node (lf 119307280507029) (lf 14228168788) (lf 119307280507029) (lf 119307280507029)) (lf 828761849185206420) (lf 941365585509941392) (lf 140753462198480)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 14698496154) (lf 3211529))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 125909249589412)) (node (node (lf 801725406134829203) (lf 3391859) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 981897982156300482) (lf 15906726117)) (node (node (lf 10404368998033204142098) (lf 17046741118) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465551376534) (lf 119311307415701) (lf 17181909176)) (node (node (lf 3422904355) (lf 116558433779736) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 6376087639) (lf 3195157))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 139653412798566) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 127008761233574)) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 14027432133) (lf 1957999)) (node (node (lf 1946378261) (lf 14362001415) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 126455112319016) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 122610245099679) (lf 3359011)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 125356808634426) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 6913024067)) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 119310502125765) (lf 59930564976683)) (node (node (lf 10671546515) (lf 1187973) (lf 10671546515) (lf 10671546515)) (lf 33538661720085) (lf 14966972619) (lf 140203773485231)) (node (node (lf 6375596055) (lf 12080021521) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 1794139) (lf 3252619))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 119860995244116) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 58829979607107) (lf 1062978719843958954)) (node (node (lf 119309428007061) (lf 14630821978) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 5704933395) (lf 140753461969072)) (node (node (lf 270367) (lf 15704342545) (lf 270367) (lf 270367)) (lf 4094074925) (lf 1024091) (lf 3195149))) (node (node (node (lf 6198790635083801870468) (lf 3227975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 828759099802173576) (lf 128657491050586) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412634141899923931268) (lf 7449927779)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 1053962173398212802) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 10200743943) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 14295793812) (lf 8389500989)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 6376054815) (lf 3211543))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 138555109113976) (lf 129204361715875) (lf 129204361715875)) (lf 127008023060679) (lf 6913040457)) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11289668610479358230546) (lf 1695823) (lf 69826438324271)) (node (node (lf 237589) (lf 15301640199) (lf 237589) (lf 237589)) (lf 136901614280873) (lf 122060220711062) (lf 141304358756543)) (node (node (lf 55528894341157) (lf 139649252048936) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 140202699579551) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 138550948364346) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644359235) (lf 106993846205060452603936802)) (node (node (lf 1695919) (lf 3391845) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 119310502125705) (lf 13355938164705535279146)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464594523139899412) (lf 16040845519) (lf 17248936173)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 6107586587) (lf 3350935))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 136353669906516) (lf 2751766537) (lf 2751766537)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 3422740499) (lf 3178861) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 15436128358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 6107586627) (lf 679987)) (node (node (lf 88521357631641) (lf 16912449553) (lf 88521357631641) (lf 88521357631641)) (lf 8389107741) (lf 696397) (lf 3326221))) (node (node (node (lf 368657) (lf 3539273) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 126459138850916) (lf 32438747504683) (lf 32438747504683)) (lf 47833655337027) (lf 13208364209366475784230)) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 7315497035) (lf 16980484325)) (node (node (lf 120407194820755) (lf 12080021511) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 12013854883) (lf 139648178307096) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 69825364451415) (lf 3408153))) (node (node (node (lf 385041) (lf 3408215) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 127008023109831) (lf 6912811049)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 7449747535) (lf 16040943847)) (node (node (lf 10805813397) (lf 15704342535) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 136903762043081) (lf 140754602934462)) (node (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3178809) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 119860189937736) (lf 11745435815) (lf 11745435815)) (lf 15235326147) (lf 15369789603)) (node (node (lf 270353) (lf 3408231) (lf 270353) (lf 270353)) (lf 12685025453) (lf 936859236700815496) (lf 130307900334283)) (node (node (lf 10330428896601853558792) (lf 12483338298) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447573) (lf 12396576851988690042896) (lf 16040730801)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 12765570287405265141786) (lf 3514795))) (node (node (node (lf 581639) (lf 3391811) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 125909316706469)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128038) (lf 5704933445) (lf 2039929)) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 1024029) (lf 3260687))) (node (node (node (lf 630829) (lf 3342667) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 139653278580836) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 893005) (lf 16980484269)) (node (node (lf 981871590655615122) (lf 13422362631) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289616048152) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 8338730055520019054755) (lf 116559507521576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 69825364418639) (lf 3162395))) (node (node (node (lf 385055) (lf 3539287) (lf 385055) (lf 385055)) (lf 3288703019) (lf 8486466157489772093574) (lf 8120770601)) (node (node (lf 10256777027746147745798) (lf 3539327) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550824099) (lf 7449731143) (lf 17114718439)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 119311307448473) (lf 17249067257)) (node (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 11806195463340117327904) (lf 663585) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p2454614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5627b836312212f4e33d893117a311242a64bcf86d61d225e6c3710e8d2f2e108834297931e8c43a8554978f2c544724bb3927a2ecc27b8911178b0dac3a34bc18df22b4a5d9c93d09ee24445e0858117652f065e0874a97871e8c4798b8c977300b4015802917712c2e0158029062a2c1c171891d16160d025e0c4f706d624425dfc5cd171a2ef657d85549777236443c4bb791ea21d25d6c57b0e952e8e0d48138973b18e4498482d8f7e22fc4164b9184061912001c00304752e1630d873c9607080c57ec61b0fe31b1c32247c38cea19fc3e144f78fe22e1449e44f589ea13da3e1cb0312691e5e04287970f851fc63f880f71722046c57e8b76972f0eac1c14afd975a2e745a38af104220d2408c8357122a088c49a8b9707ae0bc44858903004a2e8c48e83a50b7224942be805112422edc3d188f3171a2bf25dbc831080a0b4c3378251040624c25d1c3d707da25145c688f311f21e8c3cd886b11422d2c492857d1242116c39e86030cde2da45d18930975b0d3448c4b9d86921d2a5c8c0f70fe22e740da8b9312322df45c883b316f92e765ce8743036a009c01481230fb21e6c41a87d50f4623cc5d68b470682246417c8b7d073e24725d6c3d708062e344a2877b07da25041d2891c973b06d45d88919173a2df23f8c92901ee1fc45bb8bad0ae62eca5d6c90b12060d341ab8919122a2d1c578821f0ada15ac28981a501311fc649480f70fe22edc2b98925175a0f5c016802b0052009c0da81230fae2d1c3cc89191773205443683150e6e15125d6c57317592ede3f88744975b24940148027036a048c3ec879b106a100c2dc8b91873a2e425cfc41b08f51fc649480f7175a1fc42b98743124a0f5c2dc89410ef625141ee8b4f12391fc649480f70fe225143bd8941173e2ba42dc8924973f17942d7892c8fe32eb40c683d7125203dc484800112020f741ef891d02020be45a383410fa20d1c48c83690f1e084448a87bd0fe202143d18b9f11e62ed449a856d0cba1cf25dac6f10ec12eb657e8bad176724942dc8b9697630d943a54baf8b8a1d925d6c92901ee00a40138ae90b8a1d9447987a30faa2eae0da812297530f0c3ad4ba782b60e6a5d2c6d900e52e8e30d893897431b1c3954b9f8b8a15aa3f8c02b0052009c3f8881304760fe418c4b9d87662e5a5cdcb7506312e66224864296db1b745b64a87950e205a5cbc78112812e56111866297270d943a34b918eb225025c7c2f907da0e5a5c6c5cd0ec92bd62358af4971717b45c4c7110ee52e160da8b84970f11bc3304b8586b600a40138b8382462e063ed879f11ba1d025bfcb1511112df60158029004e048c18c8b7b96e21f5a592c775164a1dda5bcc2cb01312dde1a4874696eb2dc44194b738ba2180427bc4f70ec12dc6474881496df23a444b4b6d8dbe01ca5b5c8910fb52da6374865696cf11142a44b658f36235a3efc8e10fbd2d8e46b88d910692d863b285010ec52d7e2018b5d873a1d625adc2f3072d2d6604281470f761f8647187e096af1d0458b876496ab155427f876096a71e8c479876496a30f0c1cb4b4f85f20d025a6c3210c912d2e0168029169314a42a24b4785e20d941a04b458f3a1fd25a1c81311ea23125a0c5e3098616a259fc2f9072d2cf621f85488dc71b8c0394b3b8dfe1dd259cc4750add2cde47488e6966b2c544094b338ae61d2a598c5730e912bde016802915ed2cbe2bb8744965b17243b24b2b8bce15ba594c4c50b5120763d0881c964f1bfc3b94b258bde1c1c04c4b23902a2c863cc8b1f91aa1d0258ec2f106c20d0a439c79f10e52c6e474886c96330dbc3a54ab39566206258bc8d3162b23d44794b138bca15ba588c8f30f462c3e4698740842f0bf417d8022800724240018901010a085c3de87ef91a21fba586c38110431e8c4104b0b9216240c1f583e901312c2637f8668960f0b94582c02b00520c52581c921160311bc57a4aff8892129257ec77f12892bee43c88d911f12be62378666909f234442745d58a621754230855495ef14ac2a24af58ae215b2579c6ff0e5d2afe55f881495e30bc41b2834295df1f943ffc8bf0ffd2bb617283ab06212bae295873895d315cc2b54ae7855a0982572c85911c22112571c6470c8a13ac36d807295c3191c32284eb08992b5628a8ad495bf09cc3584add8dee1ac256dc6070d6a1a4a56cc6070d6a2a3c3498ad791ca23d44564ad5859e0262569c77f0ee52b463128022959f181c34d4acd89ca1d52565c38f0b492b261f883ef01312b1e3be8776958b187c39e4ac38efa2b063828772957f23a446a48a39186228a545ca8b001d2af618881e10c912aee3be877495730e5c0d285a4956f056c2d24ab588a61462559c79d11352ac636486a8955f17ac2f48098955b188439e4a97801e07bc54b4aab878e1b52554c6ab0d620a9c2728072954f1df43ab4aa58d921d6a551c6f90d552a863be8754953f1eec3c5c0610f161eba54ec785001d2a6e31384c50d5d2a660078a9780c21e1447087ac8dab1b543698072952b130c549c5e90b452a4639d8a7c951f0ecc3a84a8d88de15a2545c0850f12238c3dd4a898f760212543c79b11d52a1620f841d0d512a0e1b38138950304342b64a7f88de29f6111866694f719741a34a7981d6153253bc15d002201ca53ac031017e05cc0ae808700e5) (q (ReplayFast.packedGroup 6 0x30e408c878103ca30cc47987a3102631043a34c3380c6243c61989990afa03d418f874698830e740648349063e0c644c84c338c5a02ac054866f135a30cc3974c39936218b405580a900ce01944dc86e50b7226742be89990c6a23943d188f30cde26b43958c3397fa1b9c4de83ff8b9a1d820f2c1e50f321f5c4198c33136a30e41ff4c3d8b7226721ffc1e1186a26340f6899107fe26242c18c1e87ff263461e80c903c20d5c61782f101ee0c8c1ce834107ae06d41ab812304660ffa61fc1b500920d5c0914c3d83c21fd261ccc33136a30e461dc365132130e60f68c3786d2263261ac0a9014a0942601c0a9014a300a619c1e50f3223540f080a9014a19ec4c6825106921d02618c53315390ef60b883bc985f06d408e4c2d8cf62632615c5a7134930a62dc89b8984b10a42a746358d6a1d420f2c635131a079433d89b4929314b42978a9890db0bd417b802283cb18d44c681ed1322231c43681e103ca0d944a489a10aee307a4a4c9b1129226742be8c1f8cfa26624a4c6070a52307c2a280c9064d1e1e05580a917d910be5fe89ac83cb18d44c681ed132207940f588c703c226c430389491216026c031890f183a268421789990afa160c4ce8433085a14a42dd80610f5a1e1c3c2800f015a03c460f8c2386ca0c9a217cc1d0c6e10a431a898d03da26440f281eb11ce231c0f08431085e10ac4ce8365134218b4045808700ce01940318c230a6230944d286e50f021d642a783c3063603940ae85a70992109439e4c238c5a26c4303806700ca308c3728c278f021d1a612c9491216026c29a800f0f0a1e1c3d680610b7e30844dc4c23983e0c8c1ce8c210ea226e2610c7810ea9307e1718738983b15dc2b989990862267260dc6e70cc130660d880d10239305e1eb83468f13238c3c44c1581560294609c46f093d303e0da8408953f2a7c042463583c218d44d680a9014a303a5fec0ab0152019c03286ff17fa3046372872a851b0a341438408981f088c125463590da18d2606c69b0d2a135c2584c0b8d6a2a3a604c36f04a1301e06883128c6b078405480a50cda19bc31a8251136a26641b7857d0aee160c4c8899d134226245a4c0d3169130160da860098070da41284c01869e2ffe172839f06212ff605580a90efa2bca5fdc223068d2fe63d6806097eb17142e48bf497ef0d543a04bf58b4626925f9c3d707292fc62aa854508a610a424f4a9d8f0e2a725f7c45b0aa92fb6359873097d723ac46bc79b11ae1d025f4c0d306252f9e24f899890b3238442c43d1883a138c22843cf87a201b41e74be58c0a181c53186f714d12f8e111824e97c313a4273864297bf1c0c1138662831f11dc0c74bdd88ea19842b787030e02045404c4bdb8e061cba5ecc06500ce02ac372873097af28ac33e8a5e97ab00cc01a89230cee19f449b893317a718643234bb986a201240914b9d949215cc51d4b219616288c33e89e6961719bc33889dc94f315ac249856e902b1c14291872e800711b43304001800624545d980010cfe248207fc5750ad9000600189151766000407f891906b200b401580290e8223543cc8815112e0c6418a839d07661cd44a087570d661b5c5ce40ff800624545d9835901fe24a45eb8925176613dc488857f01d62f4a484c57f14f103fe27b891101ee15e407f893507f311bc2b640ff8006245433a8bb2800703fc5d983f9000503fe27b891106ce2ecc1fc891901fe248407b802b00521d0433988d5126a1e64111881506860b8c18a40ff87f224645d98909125213dc48880ff0afe24945a5886d0f32235443ac34f0e8103fe1fc891909ee244402680f710ea04e409b817717660d3c48581b9012a03fa484c4f71222013443a84f7122203dc2bc81390ad6066409b8177121606e243ac4f706ce24421fcc4f712220db443a4001976600041fc8bb3000224240014af784360d0a484c001069221d65d984f7122203dc4858903004a0bc458e8875044624d4336893104060c9c06f80e700461874571487584362c7242ac8c310a91fd617883268f8715d43c7c0eb0a950fe61ac891480070d3c48c40019766000448c8003124a2c845dc418f8e021982001c0031766000448c80f7005600a40c789290e82234c46a87a30f3223cc40a8315160e0b8c48e834107ae0fb45c68944831f2ecc000891909ee244407b85750ada15ac28980ff964603dc58540039766000448c84f7122200ac014802706ce245407f89290e82234c46a88db0f461e643ce887511e620543fa831506321cdc1d989410efa25142e68b8d0ec215540c683df07f219d427f800281ff2ecc07b87c280032bdc5ea8bb309ee2444000874111aa1e644368b4b124a15fc4908673126a2ecc07b82f10686088c33f8914800313dc48880f7000224044948575124a03fc17883410fa20f5c3c787bd17662424480874111a6235c3d1879b11e620d42dc89410efa25143b187650a02063c2fe80850566101a5ebc74116962c6c46a4af797aa2ecc27b891101ee0bc41a083d715ee24a43a088d511ae1e643cd886d106a2d2c49280eb026a0c940d4839d08052bde07b82f106860d041658bb317ae249457b8b2110d92bde485890315ee24b42b6856b0bce144c04c4bd789ee244407b80eb17ae04dc120832697af13dc48880f71216240c01280eb026e15342b6849100a5) (ReplayFast.packedGroup 6 0x338c3a2857314821bfc382870719a217546698cdd1542335467187450ae615f43378a1c99c725f452280990a96338c2a74ce792fa0262671c08d0ae217bc5cf877719c306842b74cdd8e0e1c1451689650e3302642f783f50eed175637f86f919a6337c38387050dce1c6451a8965124e266c4b1892514660264550817f0d662db40b183c702ea28241728aaf145e14c42ea47198dfe1be466f87050e3233745504cdf8c0a181c5304cdd99aa1b742a7803519b22db4465c1750b4d1c665508cd50e32153a2eac7391196231c46188e9116621dc34986950baa12a412c8ce28e331b9c37f86f90e0a2a8466e87190d6633443838429006a2db40b183c719be19bc670874512fa26cc4bd893d14d2294450a809905ca05fc39c88cb1186226c45986390d261a540f784ad0952338e12e8a9e8f7323843dc4ce18852338446588c3113618e433881e119c6289c5908ce586d21d1a671c57d093610ec4f582510496086c1978c3899c3338c2be8ce11429338e5038ce185ca1ce266fca630e8a1d1c2be83691641337666a86dd0a62153c01a8b6d19b2152c0ba85a719ae336e3378a4c99b310742644cd794a215f450f4cd5806205ec5b64cd399a21c1c37c86ff14b625c44998a5714b228c43068aa116da1d141e381750ae615f45078a3f14420b9422d8cd318b614c45258aaf955e169262dc73918b61552669c5c50b8e16945254cd18efa1dfc5374ccf806200d42a74ccd995226f2665c2e5062133261f68346998f1dec3b94cc58efe1d12661c2f9068d21b6487894d10d92e8605580a90dee2e82660c57d15fd21be46c886e87270e4c39e4cbf8e121dca65ec2f90e79226646c8898997721f444888fd0ec132e662089b4996f23e43ecc8d90fb1214e46c8852996b15c45464cb3842e1cf264dc66d0ce626a44cc8571193532c63bc83390cc51a9e353839a995f021c0318cac842f243c4a68216995b0bf40ae4cab921e2534436873c99531df45934ca7815602944a6808b0946129421d8480994b2c5c3b0472d815602a437386e90e5a1b244d8487991b221e42aa4ca3815602a435986b50e561bdc4d84ca1843a198a64dc6731935327e3738762993b18643304c9b95fe266259fc3d707ba2cfa57fc0ab014a2bfa64cc13b1311325e17b873c98831b5c05580a91881325630c8c938406191a648c3dd0ec5323e474825310460e02646c34d19170e7c17283128f7b1ef40424c89810a1efc45f87d301f9313e05580a9189d321e178873c98570d74615898c911f22444474c7f98fe26b2642c6f90ef1320e56b86949903110c3214c7f8c3226a263ec3ed0ee931ee05580a50cf6129422489a8986f02ac0528679186d31e61b5813898ef0f5c3ba4c75819231ba639c0e5065131c608680fe98df10a42a64c6d98ba1cf2352c6a507352cfe59f899498d702ac05487810e5d31a65f1898c98cf02ac052846f0aee128a632c5770e95318e0698314914323644504c618c421aa262fc10d0271317600e801f0c55316e43b88e9118d316605580a501162534033890f0902114424f4c578ef619c43a3898d12160dcc1b7879b1312034c4c84c5587da0e6a568c94d121e188c5684c5385e2314630c873c989f1cbc39886ff0dae312e4d68c498cda26a261bc4a513312fc65db88d2921702ac05486f90d921cb2479c6e70e551e6e3cd862d0efe2ff43a389ad0ce230da3cdc8710afa26744de85cd0f3602ac05485b913721e0439787a38dce1d823cdc5290156029447988f90f461e6c435887917e1225e229849e90e32664337867d135a26343cec3690f391e7e1eb87648f3b02a40528be28f0f0da41a1409b83ca26c430380c90136262444b89b90f3e2674485857b0b0626844cc852908621514438879d113618e43c08786921726d404d8989025e02a4052867b0cda26345f189ac915b0e743ad48978b7226743cfc5810afe26d42c8c6791331026e0f2862d015602a4033806518921e7c4dc86e5013626d42c887308f5b0dbc3a345918f32268405580a90e561dfc37389bd036a16423ccc573187916464d881e50c0e17343b088f30f46222444a86010c7216e4243899d0afa2662217c1ad0c01026e4dc806700ca18b437289b1085e26f4303890b015602a404d867b0cda26344d6872b0dce30ac3a088d311aa1e8c3cc88ad11e6225c4738adb0d2a1d8431c8635081e134c141859109f605c403084b110b21eb2615c0a9014a0d245f1442f8c5a19b4217479f8f3e1df4615875897f708a43354be78452199a3edc0ab014a19f45f3479f98561d644de80c91362312c4d285c90f0226d41ad81b50e82234c46e87a30f3e23cc3ed87650ec204741eb83dd0dd219ec07b8995135a0be45fd898c9897312c3c089b49897312c44b879911aa31361ad8740989731240f289b10c0e02ac052808b010e019c31c866d0cf210a44d68999182a127c2fc84690992168a624cc2b13621acc35a875b1371311e26485a8988b0f74619c1b5080530ae61589b5073a03240f28c3313220d54621cb23063130ce190831f0152029433d8251131930ae08c80c903ca26c4303808b00ce018c4878c33134215cc60e899d01e2007c05f84c9188618e444d879d10e215142958c2a988726c405580a90d661ad44dc8c418f021cc261cc62b0e7920ee47f84030f431e8441d4c33873a))) (q (ReplayFast.packedGroup 6 0x25a401148cd92ca008a464c9810045231e4be8022918b261401148c392f2008a45fc9610045224e4ac802291232544011488792ea008a440c971004521f64aa802290d32574011486192da008a42dc94d0045210e4a58022811f023c011408d811a008a023c047004501160228022808301040114037806e008a417c9030045024604880228087010c0114061905e0182007c82f001d1eae41787aa810b221c0424793910e1e4a3d9c8bf0f651e5645f87948f2322fc3c8480b917e202a29dc8d10a751ede46887b68f1b23443c647eb91a21faa3e8c8d10fa11f2646887c88f5323443d4484191c6216a3fdc8e30ff51f1e47187c68ff323843fc47cd91c21f32401c8d910051f0646c87c0907f23a4463441991d2106241ec8e91101208e47488228fcf23d43f341cb91ea072a414c83d10511f7641e87dc8f7f22443df4811912221f2149c8c305251ce64678738901f233439c480391921ce23f3c8c50e71185e44986168a7721a429d450390c2140a20cc83f08311f0642084188f7f210c20c42ef90220bba3dbc80f05dd0a4e401829283971f9c0e540858f8202123d9c7bf010901863db80608f631ec403047958f660182007c795001d1e4e3c9800e8f231e44007478d8f1a003a56fc62915bd354e3118c809aa3188c3214bdd80362f7267ac04719e931b60628c6c8f0b00ac3c246d18c361b426a7c57d194d30661a68c1897b302a45ec4b698c1a2da2679c04719e533ee17d8cfa9a2b0dcc68a4b5185e62d42627c77d189d2f7e3128bde95bb188456e42d981420b6206cc02901b1036e01480da83e300ac0f841f3805607ca080c03b020103f601d80fc842b00f410a4463807e118a232c03f08c910de0168436886b00b421a4439805a10e228fc0a30a3d012e013804a81af00a406b4d19852e3462274c0ab09d12e7e0238b9e8903011c2404479808e11e223ec04708f911fe023847e88f7011c23d40538082014a293c0ab0a4d03be01880ee81e300c407840f3806203ca170c0a905c106ee05381ba809f010402741bd814e06f2028c04100a12b9e13f8ae695ab011c56a41178086045a226c035089903d601880f4841f00cc10741b9814e06e2116c0450459114601a8450889f00d4227420d80660832104c0330411082e019820a840f00cc1034d1b8062346a66cc4e319b10f4601a83d08f0b18143078611001e07cc3c288e10fd1353617c8cfc9a9706d41a684029a9301c41ea4d478986168a6a2c4770cd5350e28b85090e5d142e394850b0e612c5e58b8bf69a832dfc30048b3918622ca473c8e70e8134fe5f586349a7b013409d4d3b96220ffa457c311102f236440b47bb8a622ef23d7c8e9115d0eee2df86ed010a1eec47187af07761af435d80609a73111c32546d18da21aa4271864291cf239c46a4d37833e0e5a69ac6cb0d9a01ca699c26b07291ee63dc80849a630a6c13b43bb8ea20eec1dc85bd00c134be2e987649a5b03441dd83129a5705bc18947b580c2221c3da4d298bae349e29885549a4b0b4c1284d238c0a28c2416c82d01091e263c4800e9097221c425484991a22122690c0c90625347e432884791c6211a68ec4530ab9346e05f817301e534660e7820c9a2f013409841d783ae07541ca4d15809a160c09c48e791d2239c3a84d138dd21d82688c2730729343e17983949a1b08441274d0b83c20922684c5e50ef1341e0d486009a0b094c1cd4d038a6228ba680c523093d33fe223864295530e6c1ca817515512e9636d8ba499fb088c19f4cfb84520d1a67cc75919ef16942d182a702ea2b340394be78c4a2f9a67ac4790a0e14543954cf387d62b52678c2c904ed33be2e5860109e61552676c06f00e20f32675c1a507ed2d0e193832302f603c2592c3a514252b86570889b806a191a274c4e90a4d17562ea889b00860114578895895d70b8c39e489b9686226c3bf8b2507e62baa463c8c70e712bae44d8b4315d533a60fc864495d70fd404c45d599d21dfc57585d512e22b2636b87548bab2d0c44d877f164a2d0c44d8ac90ba933a65a1889b0efe1bfc65487450eea17bc2b0866916f301145bc4ce38ae61d12575cb430efe2cbc44d85d515d6334e3838cd187de1dd2575caeb19a12d0e2f68ac295d725d43378960955f1c1c53bc3f30ee917563bf8b2f0baa1d6238cc031006a15322eac77f11361c643828707155e2a8415386d70dba1d1c3a283490af617542f287770b4a06740ba8a76955f0b8c1728cd28bab1cfc3a685d50df21bfc1ce8aaf14ae292c4e68a5901a618345758b4306252abe37f8aaf19bb16ac5264c1d853e0f3238cc39d11361dfc3b987750bda17bc3a387450ae615ec2bb836906920fcc38c809905ca25844aa896512a201240da80d30246242e5bd8312913b15cc2a5489b8efe31044858aa10eb226a41ce889d132a1acc4d886070efe1d1c3a28349183a079431c889b118620646658c3a913b1dfc3ac839d15421acc62089a9121626c430383c31322338c3a38745069215cc2bd8577183a07944ce8989133218e40698cdd113a20741894ce38efe31f266ec2e505c61bfc382870719a631044d6866f1351334e38c8cd1008601146644cd181322b24668471992ba1c62668c5ef0eed2abe3378aa10e0e248c4b08b6d02ea2abc2d58a1e8bab334438387050dfe175466e8aa119aa) (q (ReplayFast.packedGroup 6 0x27226e8c2e50a7a37444f183dd06960e7c5c68dd991f223dc47f881710461e846ebc3130706352c2018165016206046eac14701b21f243f14dd185ca14c46e8891512a60f741cf8b8d11f223dc47f8bbb1006208c3d085550ab20e041c18d4b082e07240a081431b3d374e30686e9107e23dc3b04dd18a620b9429e83dd06960e7c5c688f911ee23fc40b8bbb1006208c3d08ccb062615542ac83831a9600ac0f180af007e105c39cc13f0e71373e0e68be70cc6368e28a847897870a4c6be8bc3140629bc4f68d8314e52f0e6d18a0514022f0c4fb4da385ca368c53889ef149229541a985310e8223545b8883f0c0630040f08db58dae19126d1cd7d1b4629146c189e09b4735f46d189eb1b0223e45b288749b4735f46da8d8111f22d946d18dbf14a1368e47c8b651b7e23fc3d08da310462dc4172853d127a25ec1ee834b073e352c18983830702332c200813f028607040f482d501b21f146e6c7f9153a184c1314dcb8886109a6dac2e51b6a278c2988c5b107e114c47b87610ca61b9c64e89e69b6b0b946d1883f0a62360c5284dad8c32190a663c5070a4d0a4e6be85f106ee331c14989fb14be36b452d8d8111fe1e841ee839f1a9627342c089430e9136b64f28d839b0636fa149c5f106ee331c1498d7d1b5a36d44ec8dc98cf628026e3c3e507c62a7a6e0c73b068136fe1a987409b6b35f46da8a7113de36e64838abf10e936d66c889eb1787361c3a083dd1786234a149cd7d052636b652489e11b2227da149c2931b5a295239cc0d90f221f2a149c7390526280c6da89ec85270f5c2988db9140a27645c68dc111f223ec5dd88030aaa0bac176891912ae0a4c3c6898f0b6216b43d881eb1b7d0a4e22b8db313e507ae0f583a105ae09641494db987ae14c41728db90fce20fc40988f70eca241c4f74db99b8e36e44f74dc78c0e182c30482e507ae36444a28983120e0d2c1cf881316e220844198383070210040a182d505ae1e343fe82629b8b16045e747398a621ce450289d91232255c4c78a031b820f745c688f911fa23fc5dd8803111e1e842ac82e301ee0d041a4894d01f606d43008cef0806101c1d082d50f7213640b88bf89b8703dc1a04dc18c0e36fe6cb89fe9b7b050c54c47398a620b9439c89ef1b7236ee41f8da29b73254c48a82e50a7a182430583dd073e2e3447c88f711fe205c41187a10706352c09f8143137e2a742c087c50e9203641a483129b3f1e243e780fc8e730b942988d9f0e7136de3e487b09b3f367c6dacd9114e5230646086f49b6715f43a24da78146027c3004d9f8c0e36445368d978d921d52663cd9f198e365a6c5ca3f0b8e292a4d2c9a50036005c00c8860998f331c6d38d8b13be28bc51689f5146e14c417283530e82235441f8db50ee5362e6c58a4513c224a44cf8967147a27dc1a981ed0a5636ca6c5cd8b0a5216ac496896b1346278c52881ed06a636ce3a08d9d11a9331e6638da79b4e28c2426c437001e2132663cdb313be28bc51689f5147214c41728cc70e7236d6302860714661c2451a4db39b5e14a42d589e313f2294c1728cc70e7218143038a4d0e12293a6d8c2e5107d36be2d58a3c9b5b278c6c889f89b3f367c6cb4dab9b1e05126d4c78d0fc50a4e35c82929b3f36346be8d9f147628c46c889de9b3f367c6d3c5ab1495369640888fd1b01367e2d58d9e9b4723dc6c04da1907e23da39cc739103a241a27cc03f09f2119400788509b3f35f452a8d9113c536761728b71107e0c5466586090c16035406783a7153a366e2db8bf89b3327e42e389f69b2f28242d58a0c9b2b28ec6c9c5ab14a936461ee8907166b2cd43b24d8f8fc22a226c6c9f51b1716ac4fc4d898a6215626c3c3591b0b0d3c4ec4d8391a62c546c0c3dd0ec9241e1cf89069afb35f46bfc5c90b9a28f26beca490b8e29526bdc2670d5935e62d78a509aef17b42f7801a9aeb142428984a29ae73574211856c955309cc5544d7189321caa6b7c5af14a935b604580870bed35ae52f867b13dd35a622586489acf0b2416681de844f089c3354d6584e634d43554d639a6a1aa26b0c6b111c609d26afc5130a1e109a6aec047008615b26adc513090135662d78a4e9aaf27a44e881b506ae100a6aaca6d0d6a297a68cc19f02b92f7604d89a8930b29b452f83a50c69226e019889a9303024c2fc497d806600c419349798c5217d617a873c8be317d404a85f092eb068c2b64971812202342fc496d8c4e1cf24b4c1a3022d2596311866092c30bd439e81d30645014e052805292bb16bc525495982260d024aac2950d5524be00e82f7125d254602380450cd523660e788d8929b0dac4e0494b83da2bb24a1c36b139924be072890f864e0c941518208920f0b941a581ed0621240e30d844311eb131421348e98afa1d2a471c6a905361ac2470c1b506ae102246cc297040d23463118bdc804724ac01148cd924e2332464c9431191231e49f88c6918b251c46248c39276230a45fc923117d224e48d88929123244c4484887926e221a440c933110121f648b887c90d3247c4344861925e218204cc90f0131216e487885a908724344214041805e010201bc905006d20be012882e919f00cc68c4053805e014a027c02f009d014601780508097027401c804a8133241c04c401b8036026200cc0190131005e00b80988047) (ReplayFast.packedGroup 6 0x29d647f87a111ee208c47c881705ca0f741cf838307020c4c20080b1028e0ab46c7464f8526193c53a8cf914e5376e00d80170089135e34a84d70d3533e64f68a6f0b1e33e26ebc7e10ff6098c1c38dd58162051a3f8c6190fe1346630c864499f30d4c51c83dd11962e343b28a470b8a19d433f8a65196a28a253ac37714ea251c4de89ef147629c43ac875519ee0a9c33d8a5f0d9e34641e64a7594ea28dc4ef835312c6266c6ea85d30ba21d040b2c8d511be2dc441187a105ca0f741cf816494eb375c1a58dd70eb21d541538ccf06ee376c6c085c519f216942d18067011626d453a867b0a9e26a43678cd89bb7163c4654dd793d637cc667898d19ee17146c0464f8526163c3278a3914e6375c2e68ce3148d375e4f6834b1b02232e47f87a111ee208c47c881705ca0f741cf8dd68c9f0ddc46589bd0c9e28ea465c8cb133a249c4ef8dd51bb3171467b4b59856e2d620b2c313070610046a584030162059416a80d90f921ef267bc75919ee1d526eac2e50b1e0f741cf834b1bb21d926c6c0b11ba9232e1bb88cb0c9f1d643aa82a7199e33e432786cf0dc201cc68cc17502f6169c2a78acd8a1e3362465c7590eaa0a9c1bb80630799193e3ac8755054e333c67c864f02f601cc56685a7017e3462327c2a7199e152c2a7857d09d6113c039841d11950a4e32782931b1925364a687469b2b218c28f4d838dee1982423c82911fd0a4e3278d950c9e0a4c63d884706a6360c2e485d30ba228bc496896b1346294c33d8a4b0e8223544698b71162a376c5448d9d1b4b16ec2db878a9b3b0d4c6c8c2e51b49360e6c18c7a908f2ecc6c88d810b92174c2e88a2f125a25ac4d18a511b3a292c6ed8a890f7a1ee442387d116be272c70580d306a20b942fe85bb0b6e2fe41d381e90632204c40d87e710e62dac2a28bb9082610da705c5d30b9214b4297896b125a1e240f182e50aa60d4406983150e8a206c2bb8b6b143e0124080811e9bb70f8c3b186ef1bb525260f181e91291372654480b50f11367670585c90bfa38440f689a312d624b41a880d31b3a1f5c6e44e0b8b920b942fe85411c1638465af89ca9c1707b41a8831510362dac6e4cbb9165e287a6c8cd91146e16ac5284d9191f236442e48a2f0fb21d142bd85771396287c06985fd177136466e48a2f1b22292c7058ddb9bb6293a705c9a312d624b447c881710de0b943a2857b13960d440698315062607840f181e9075216dc5fc8e031ba61514526842917a5380e296852f1539372647f87a107ba0e7c6a587450af616ac4e34c7b93be16ac4f14bcf8b9236025afc57b179d193e32782931c0631ec4ec89fb140627e42e483dd0eca23fc3d08dc90ae61d244a685730e920d245af4de78a721e324a6c1b51299250e1ee839f1a96250a63dc64f052631ec4f2898d19c627ac33c866d13ba279c2b88cb51602379c0d186230c4a17dc705887c9c1b0f943b24c7b9c06193c1498c7b1c1a17246718a509c1b31ec6c88e0c9c1f26ac4b98a9e9c1b338c52d4e098cf6292a63dce090ae219ec33a8c7b14ae32d45808de70346188c31285f71102382e6ba8107009d382633d8e078cfe2882701c64f1c060a4a702c1b50241380e6b58ce314e137fe3388a669bf715d460dc10d0ad5193e60d85c50c9e0a4c6fd85c913c629446ff8cb51c0319d45264dff8cfe287a6fdcc1b0b8a193c1498a7113de37ec65a8dfd8cea299a6fdc9ef1bf319fc5154df78c2614dc41f4c1b98362b245394df58aea152260dc64f183537be33a8a64983737bc60d4df391f237c65b28de89bdf36046f6c8f911fe205c5b287a11bd227ac1ee839f069637ae2008235199537a66c387409bcf32d45808b870a2e068c2fb4de58c8e190c152820697c32f842934daf821a0d026d2c3a71aaf07a4188464f99c60a4a30ac5390a6e05045454293852618543278bb3947216ac529464f9b2a193c6be8bb3148a27846c189f69767193c6be8bb3183727645008d8111f22d941ac8740976735f43278ddb17660b9451789e314a2293c29483531ba61d0452688d30c322edc58a85550ec2114c60d4bb39b0223e45b28bb30e820d4c2d589de97932f244694bb38b5628da327cd950c9e36bc516464f9b1a376c6be864f05ca28bc52785291ba629343a3834906d6272c0698d8111f221bc40b8545062a10a40f08bd28c9f0b946ed8d7d0a622ecc6e9864f144a1d142c183dd073e2e346e88d568c9f14c4172845b0aaa316c40888fd0c9e1d825d9cd7d1b4a2f0c3a383490a620b9439f85550ab200fc2298bb3193a1b9c3b088f911fe205c40187a1082e0f741cf840319960c4c6a581af038602bc6cf4de38f221f4a6f0c74706d6161a5e1c5ab146518561498bc30c2a280c5238a730e8a16041ee839f13aa37765c68d4b1ba31e8447f46159afa37444f78a4914aa281429882e506960e7c4dd8983128a1d142c0857d13ae28ac0da80491bb629b46ee87d9102e200c0908bb91996184c30a80f901a207a454e8ddf8b5a2fe26eec1b5073e20d44468d4b11c218041ec83db05ae16c42d6851d153d376e36787549ba335f46e889d913f227dc29883dd171a23e447f8bbb0f4215542ac898f12ae24643a287470b0215f41a489c113e606d407d8459080e100c2d885ad05120b5454f4dd19afa37446c088ff0f420f741cf8d4b1b8a)))) (q (q (ReplayFast.packedGroup 6 0x17f42e685d30b8a0eac3a88b0d0b7a16fc1728e570f2a001401d803912ce1f946fd8147129e0e0c09087d91049397671788650f92397a71cc58f05ca0eac71c88eb11ca1f6440b8821162a2c146658d9106260e0c1c08b8d0ec61d940f180b1056e174c0a387e30fca1f243e887ff01b204041318691100614ec0038e5b013e02740904e398b1e0b941d587510b7a2c3471c8e5d0eca23e447b88fd0fb2205c411888f160a0c4c1c1878b0f2a02c471788650f96397e04081870302036430081210092147a72ec3ab0b8a17342fe8e5d16fb2df44948dfb122139767288e571ca71d044bd4db79ca60d2c4b1899b124a163c6db85bf1caa396e2e885d305ca0eac72b88eb11ca205c4108b1506260e0c1c087631cb3032c5ac4e578ba2174c17283ab0ea216f4586878b0f6a2a2445c8e570ec623e447b8817104638bc1c14e5785ca0eac37782b707021b0c412881712952c361728b0c9b6f266c49282e50756395c2e68b8d11f2205c5dd8d91062616fc72685bd1b6e036272bc58f1c7e171472ac8cb0ec9394e4cd89250b1e28dc1a987411ca30b941d588d511a62dc44118b150b7e0e0c3b285bd0ba638ba727c5c50b9a37ec4f04e4d815e14d42ac4e4b8dd2298a724c51d0c01391e2e285cd1bf62912722c5730b022722721c68d04c53906014802709ee047a71fc9c71be628b271ec4490c9538ee08681369c730b941d589b3133619ec4d3874111aa2dc418980c90a9e112433f89969c6f11242a44e35999636440f18a989c6714d405a85589c63110c2a44e2f85ca3644189879501621f940a34e2d964636726f1c5b905252c366c88285161a204a5dec0d5062d2d562ef8b54929b13fc2aa43a78bbe2ef45da429385260e9c5028a0313b2378c50083dd159227ec4a68357178a27025aec60713fd253633e89f3165e27dc5c688ff0f422d744a684029bc7280c4ec83dd0cf6378a715c1b51381388e2bc8c1a9bc726446c3874111a62c543b285c51c45193e2e68e18874f0b94149864f074e27b45398de313aa0d441ee8e1e9c5314b429787889c4f186c3224e2183aa09d26f1c9ed0696378a70dc78d030e1f8c0a34de393da163c6f18a6f07ba2d7c5238b8d11f223dc47f88230f422ddc70d4df38af6306a6f1c9b712fe1d0446a8b7107ba0c3e1878c00874f193c14983a713de0d2c1728de31be6275c70fc39f1c2937ae2948a489bc727bc6f18a711376260c4a282e51bd629242948df313ae034c1cf83d907b606d4189881310362dc45db888f106633bc47085bb0b6e1ee46fec2d717f137ce4f78de3178a29c26f5c2e5073e2d7c4eb80d3036a0c4c40d8b6b17722cbc5154de393762514172858f06a61d0446a88df16e2208c3d08d8f1b220e7c18980cf1be6378c5bb81470705378e1a9874111aa2dc417289bb130625141cf831301a6033c60081e31b22234c5db83d907b637ac5ff8a490b9614a42ac855501fa11746f14deb86a61d0446a8b7105ca0e7c18980d313ae37e408683f91bf929d617d82fd11890e9e1d38a751bd6361c4f54e13821a0fe26f5c34b14e9311e4a482290ade178c6ed43f98af20fe24a4c22908ee376a30bc383027a1692209c2b7153d0c3e3a088d3162a1d942e885d30ec623545b88d8f10462c6c0f481e303da00ac17285b71b4a25243da8a89107e1bbc37982b70c2e104c1c0830f0a892ffe6d28a8894eb0e9c53a8bff0b9a171417283dd073e38543aa8deb0cf6241c33889d3148a204c531810d104215bc1c1847508ee04f436486dd188d37ae1bb8dea9c232d944124deb9c42387a5ffcd8111f2205c47f87a107ba0e7c6f54a7585ca163c4c5895313d60f741cf8e110e821d8c3b288d50ba617445b888231b1e0c4c1c18381019e2d621d3c3a706960e9c53a8e131c4e1d7c5ff88350eb20e742fe84029c4f0e9c7098bff11f23602709ce1303da0ddc6c085c51c42388e70f87549c43018c03283cd0eb1387e70f8cf695df051c57782629c2738841f28e129c43163c7104a7594ea388c6484e258c0e290a711c8f917ff205c5ff4a7599220e9c71185d10ba60f7447c88171b1e07b42c7875511fe1e841cf8403013e29d436b896e9c471d8447f87a11c460f945bb4dcd8b6e15045fc8dcd1005388e2c783a70ec2388647c88f7104623fc3d08e1a9c3f1b5c4994e1d8aee129270dc8171b1e0b9458283dd073e352c2008ccb06260e0c1c082d505ae078c06781470fc61f943ff82631c2e1e345e2894e9c2f14b430988029bb30d344df43a7931a245c6ec83a69c2b034c6a58b750625372631482690d550e9e4a9891513160b941d383dd073e1d9447c88f711fe2eec41187a107060e046a582b7137e38441a48e1b0e9215ec4f08529100615542ac81c909fe105c6e44e1191fe1e8447b882311f2205c1cf83dd12a6262c2c78ccb16ee385470843a7874e0f943b088f7104623e45dd8e171c370d24172839f069a0e0c4df81870e9215ec4f08e198a52156270bc3a707ca1d84709c8ff0f422dde1cf81af08050e9e3b088f710460b945bb83a70eaa384c12c86c913d138561d382e50502384e1ee838096ef1d845bb89531316163c708c8f9102e363c47f87a111ee208c17283dd073e29d420083830626020c405c0b1028e1f9440582d89c1714a44014df38fca16dc3ca4d8f85ca0ea467cc0d50625) (q (ReplayFast.packedGroup 6 0x39b61cf8d4a9cd70d2c4654e6985f6399e314873c9ccb0bec562416582ca3602731c0fd0abd39860cf85a689b313643004e5f845619aa6f8c173017e03ba141cdf10e81059614185c50b92059452885a5027a0f7429d8e5d85ca0e7c6a5838316b3208c419416596b20d543a088d5104617242e282e502ca278c2d2813d07ba387a0b2cb5906aa1d0446a85d10ba61724141853d07ba39744b589a302c9397641185c505ca169409e8e1e9caf37ec4e54e2d999e15242a585a50b4603240b980bf02ba10742718313012a021c1ce84c90daa1d6a5acc2830b9a17145868b59130e37ec4cf491585ca24525acc5cd0b8a2d644a78dfb12cd2d661a98dbf0ba2174c29e8164861f0b9418983830702033c0c58b5885070a0c1878d809be323744478da6861f17244b589a313c628bc52883dd061d0a0e1418d809a571b3c3ad4915875234aa141c2e50b8a38b44f589df0b4a04f44a98915131617442e983dd0ec60a0c6f8882485070e241c18283056e2ffa728c4df0f1538b62fe85c505ca169409e83dd073e0e0c41088310696100a70fc39f07050c3e1a98dbf11aa2dc41874df983c60c52603c2e50752301a6eac2e51c3d0d761a98741157e363a149c3531c59001e149800706ba16bc4fc435d800e0a4c50285b906ba37e46ea88fe9c9f0eb43a88285070137563d089f51b8a27046ea87469bf3001c1498a050b7227d41ae8d810b9a338c4fb4dd586921efe1ee8b2286bb001c14985b913ea276450087bf11f22d946ea89c106ba1d026eaca0113b219ec33f8df88f7f001c5008293140a16e44fa8dd50f7e360271cc0e302f91efe4ec835d0e8223544118b370b1e263c4ab89190b8a174c2e885cd13ee16f42df87bf0ec638e454487e10f160eb43a882851c8f0e041c282ed028d38e637989fd0cfe32d44f947bf931e255c48c83e315121e2c1d687510d661efa6fcc9fb1bc727cc6ecc57f1c6d37564e085b913ea37546c047bf8cf619d433f89fb13fa1efc4f94dd58b8a17346fd89f696fb13842934b23874a30ca318c991002e006c00c8892800f0a4c0038d6f000e0a4c591834b000e0a4c3188b238b5e278a43cc8f908b621e23dfc619173118c6003829307ba16bc49689a31ca21d0452885af134625ac49685bf0bf614f431889cb1cb61d9447b8b37000918c62d7863111ca2c545c68b5f147918c62d7853d000910463c587b1109210422fdc5af087316e451740079bc6001c4f78a3b08720d4c1a887bf14e110e66f18007147627bc4dd89450b1e0b9414983ab087216fc3188a710bf6204c40d881d10422dac478838307021d4414285bd0f2a1f9446b8dc513ae1d142be8a2b0092048408f81ad1ba9235e0c380b5028d17ee51d863114e20eac2fd88f10f42352c51d87bf9b8a275a2fdc3ab05ca0c4c06485bf1376260c4a287510b7a22742a5854f149216042be842913ae28ac06580491c6a14cc22b85fb1b221ed44008ccb03c60b941c183811c5e01fc0c58e4318b518c659183ab05ca0c4c0648d91147619ec52f85bf137625142de88d70a9e1ec441284490f920e0c3a08a2b1c5e02c446e8187030203645b58049024110e66f18007147627bc2c7829307562cc4538843911d623944108dc50b7a16fc17288170626275c06589ef1996078c6c889bb130625145be87b51c6a0e1c40082b504c6184c401853319c6292221cca3b13de2cc4538858f075616fc3a885bd0d661efc40c8813103621545db8b6b087209f435e86c114da297c30d8645040e074439e4439947626ec4c189450f161ec44248dc513ae1d145ce857d145601246ec83d90823214c5448459091615543188411087137660c681830241122e28e84590915214e0c885cb15111efe4dd8983128a0b946658d910626078c3da80c9100222742a5854f149216042be842913ae28ac06580491c6a14cc22b87bf16fa0e1c2fdc82510a62eec24585fb0aa92df60c48e2e8f7f0ad41318e430d1e1efc4074b3196460eac51d867b14be0b9418980c90a9e11246fc4749902e2092209cb230625001e6f1858f05ca0a4c1d583dd000e277c4c5891508260d24598876511f223dc40b8b37104616fc3a88383070216f414287b10f921fac5be89eb1bb216043a44b7d86aa2df26dbc01910f92df61428db701b20c5c0e08b7c9b6f0024058831716fb18cc0f94b31869217344f08b7d166227aa5bec355161b393c4df4413922a262c17283ab0b7e104c3b288f911ee205c59b882319960c4c1c183810502070405885bd0f621ed43ca87eb10021f940f981470c6a01fc13144138b7e254c4c582e50756174c2e8841311d6239440b8821162a0c4c1c183810ec602c45ac44138b9a27842e885d30b7e254c48a898b07561d442de84130e82338c4f5441385ca23544698b7110462c5466583810ec60a3c20940078696001a3ffc0b101b11a4600c88c68a77391c4e940079b6e163c17283ab0b7e38e400288eb11ca205c4108b15160a332c6c8831307060e045c687630eca078c05882b70ba6051c3f187e50f921ffc06c82630d22200c29d80071cb6338c4cf40058b7e0b941d587510b7a2c34002876511f223dc47e87d9102e208c4478b0506260e0c0588da70f1639743d8490b90460e0a002c5fd0b9a171417283ab16fa001404e899f1bf622745748987019203dc4858120800b) (ReplayFast.packedGroup 6 0x198a746c56d0a262e7a744c44b0c85176e2ed87609cbb02f40774e5b8dae292a717c0d317ee2afc1894e2d83820a041314e27838607ca6ebc5290ab236fe5f887409b3b034c08f4be9904a23e45f44d918fba21fa5f4c3810d161d8a5dec82911e126460a1813f01b11b8e1a68be8865f14a44ef41fb8dc21b8a0edc03f0076156a066c2e507522ef2003c0cd140a001c0ed81fb0b8a17242e689f913ee16e44fa8573113a2ba473f81250e9507ee1ee83a513b21d9447b88ff166e1e843a885b90d6627d419789f3166227042c085490a9603840748991123619f433b89fb13fa186432284430896224c0fd807296630d5c3df432f91ee2cdc2dc89f5074a3a0c4fd863513fe2cc437b832e966319c44fe432f865e23a24c2c61b1731252e35e8750800f03340038a030f02076a42ac357036a101a0edc0cd13b2280433f80cd1402361c06689f3140228143a088d3162a076c4e083dd0eca2e342e28e2313ed076e0668a0103b627d43a088df0f42234c58a8a05131e255c48c89d907ba06d4622876516c2101c1d085d305aa2ffa20cc54908231074271844e83b7033450089d903b619ec4fd41db819a28046c380cd140228144ec81db0cfe27ca1aecdf10a9d076e5008b11089237344fb83dd1719033600289ef019a0d2c4f7835d14e20eac2088a5f1296206c40e8b7116d6223c47888330b7e1d444c286b303b610644eb41db8b7228ec4a385810a961524070867114ce1bdc310873d150a1aac0ed8950883316e451d89450b7a26ec360878b130606d459188e107b20f6c5448419173a15f42e58e49145510662dc8a3b0a96032411c8122882327bc1ae8a710756106440c8813103620745b88855176e2dac47888330b7e1d442dc8a3b0d6626f44a3841113ae16042a5854901c203a4221844b118a01cc2e7c61f03f61912208c5b914763a0c51585bd075627bc4dd8983128a01242e78b9d164623841ec83db05ae10422e7c5b914763a0c515854b019206d45dc44198832115e2dc8a3a883310644f7835d14e20eac172853d1376260c4a284570b022e744eb85c70b9e172c69685bd1d1238bc54483d91cb9115e1d58e90883327bc1ae8a7107560b9418980c9083228ac29e8d910c5a26ec4c189451d1e16045ce89d71a5a032c2de87b51c6a22e429984570aaa316c43b8613166e1b0c3a844198afa2f421aec3530b722cc2066c005000e29cc3c080cc852706d406c40cd800a27bc5388dbf11aa2dc4066890714bd03360028a73019a00144f78a711b7e23545b888d3147625141728353073e0c4c067835d13760a4c4c18c0103c6078436b8e2714da16dc2a087b10fce184c3c640cd800a27bc538835314e619ec52f874111aa237446f8b7116d61e8472d85c51d1a275c6fd89d70b8a0e7c172835316e20c4c0648c0103c607846ce88230dae14f44dd8983128a0ddc6be8a490b1e38b42d185a50a9e1d6c2bf84a7027a05d42148a2b1b6a29b41c18dd707b20334429878908ae14cc30984189b6b186c6da4dd7827a173c1bb838307b2214c3e38dd701b21a140568cd9012a0572746c39f05ca27bc53883530626032460081e3130625141bb8119036a352c47080cb06ea0f5c1ed8233024203dc746855302020d043e78a7508161e22746c5c51afa38b42a784490b15396e00289ef14e2396c7464e9185ca0c4c747c0c90a953a364eb8353073e0b9474685750a9603241898abf1b7d3a361cf835305ca275c29e8983128a292443a88d511a62dc45db8c010626078c0648e4d0a9615fc515816f01b21f1454e8e8b88ae3a0272dc39f17ee235446f8b710f42300411a88e09c8711246e6c5710a912c362ba854a82cb072472140059b9a00140b288cb8b72277a0b2c0051b9a05941ee85af13c6232c3b28b8d0b8a278458681191cfd232e29e88cb06920d344df8e558b021d2a002cdcd02ca00141ee85b91caa16bc1a588cb0eca38fe5c685c51c7d39562dc83510b5e39541a88d8d0b7e16bc49289631cb539ae1a88be8950f2a1c1894d8d8b72266a002cdcd07560594172853d1cd617242e983dd1d160d2c2df800511d6239440b8821062636341c14e8b8b9214f41a8800506a223c43d08b229cd714f41ee85af1cd61d92740c5330aa937561a68dd49cb304dc09c81770371367e5dd82e50a5215547198e191006105c0c381c91b3d37366e6800702ca1e044f64dcd82ca001c72c878114720f741a58dd513aa3a041a583dd073e25044db897f05ca1d9447c88f711fe205c41187a11b22363c665831307060e0420081e301620b546e64e878a521552742c5830e9531e6086857b18f12a362bb8a8c9cb30b9429e8e591d0a25fc4a08a530b920f741cf834b0eca23e447b88ff102e208c3d08ccb062636441c083831cde10040f1813f02860b547434e8986a2301c6c8878a9d0f03643e287f9153a37dc131432f8c42198c197873c9cb314f42c783dd1d0a39ac3b28b8d0b8a291c72c8dfb13a939663b285d316c21d8c4db897f0b1e0b941a8839f1cde397441a8833102e208c60383131cb20e02742c0070f020592740c5c50b9a3a02741c57d1c6d3a066f98a469cff22746f885a49cc339842d14e7d8e9a1e0a6f6c6c70c8505966f681649cf723643574e7991ae0e0a73bc2fd0e7939d630c8db49ce729a43038a5a9ce323fc3d08e6f87ba))) (q (ReplayFast.packedGroup 6 0x2dac0174033802a004c008803106d2231c49d8740805f245c069806b126624340128b1b16e2026467c81b11636088c0358933006a00bc00a8013002200cc2a285290cf2008c45f846f0496127c38f8668927f004400a8013006224fc1b48946836310cc218878b0f4e012c5d5409981a601ac499890d004a1cdc2a28433086210b404c87a517f2012c0d881229d730ebc0f783189d6f116c667c5310b8e15525eac1150bce15aa416c47b0add0f9e41683e692fb19b4463493f802a004c008893f10f9251e75b88c6927f01ac33889329257234c58a8b2c924f10b404c8bf8924704541a3491f8a623ae2482c6e90ec5164e28d82d30e550266482802505d20b9c54e40318062004c00880151256231c49f891f0026004400a897d11260e7c49588c700d624cc49d802f00660f5c3a0867b11be245c3d0825100d30b4c2004031806a00bc00a8013002200c40118069117e164c04c852308d6127a2c9c01500260044495893f118d02661f583e9013101a600a8013002224ac463806b0cf224ca018c0130022005449588c700d624cc0188679124500c66678927002a004c008892b118e24ec3a088d3176e14a42c9803108a6156c75b80f7126e0d041a1822b08da0fac04c40318aa6249c01a8031005e127c25085230b1201a409880f702122f5432780990b8a251c75fc70707d21de275bc06b1d6d2f2e07b8bca9d73175c2ac492b8e8e004400980150f0224aa5f9c5d70ec924fe03589330b2619b433d893719fa245a094c5310b8e1562034c59300d204a40dc8197068124ee00a801300220d2449d88cd127e231c4be834f112524fe1a48015002600444be88931d7201a4018802f0b023afa49dc93b127e0d245f94c238efe1d1a4bec59312f92fce00a801300221d1c3c085b9119124ee1a48593006200cc1a783271235182e294855a830b168c28b86a88307060c0c2876480d700d4019806b0dae192a15cc2cb045901ae30589470022004c00a88c9057224fc61188930b2601ac03480350066192c1ea86b30d8e191c5e98a8f1276180c44388ed11ca1ba44598b1519221a543b18bf310d1182e15c893f00d600d4019877f0e8e2f4c1b48ed107e60fd417080990c16350c5694c238b2600c40198c229dd31d44765cb3710650ae600a801300220ae4765887c9dcf0ba441f4ed18b26004c3ba87770c161c1c0d1822d068d0ae60098011002a3b44449834f05713b462c9803100660d8419342b9802a00440098593006200cc15c839d0652224c1d988c90dae3b4215ccee70d663b42157c2b9055e1002773c0150026004476886d711ce2322772c3c306513b8e3c087449aaf0ebc6ab4287875e0c4414384009dc309c41cd4edf84e20fbc1cd4edd8766100276dc277073133e61d88cf896c71d045b184029db3172c7244ed785920e6a543ca870ea13b5637687b89d9700d401986751d952fce1298bf29da71d045f8855a9da300d4019864a9d9f103c2584ecd8ade15c423d4ecb97a624da764c7e711a52dde1ed8b7697ab03dc0868bd49d8f0f946974ec582da100a761c5790ad53af637387668e3307bc1d783108b27004400980151d7a00440098015199e249c38c894705e2224c1cf85929d830f7475e4e3b84e21aaa44dc0150026004444d4d9f999e233238cc7190022004c00a877d1257232444dc035006216e46cf47199256005400980110e32231c39d889b126619b433d8937172a245a495c92b069238ec00a801300223b044a386e711a62c546488ebc9d83005400880130dfe221c38c88c70e76226c75bc66d12653ad637b8b869c77005400980110e321d04463492b806a00c40088015002624ac6cfc54f119924ae00a801300220bc44498ec10026004400a82f111261c64463834f05c624ac71788909257004c008801505e2224c2c989470e32231c1a78069006200bc4958d9f004638ec0988eb51d6e06e271dc5630216182c3b94d9f802a004c0088719118e01a4018802f0e82234c46f8bb70f42367c09880f71c32171419d87769b3f06a420183d71d6a1dda495c0150026004438c88c7006200bc09b80f71c7624ac3a0833b11a61ddc5db85c51c31164e17c891f07ba005400980110e32231c1a782e3121a24143a088d511a62dc44118b151b1e0e0c3b1876516c2164c1874bd59c3224aa3f4c1b5080620d45b28c4c8c171c1c382809883e3380c3f481f08c1318243058a9c8e33005400980110e3223243c08d9f0e8a1d1c2bb8bd506d2245a760c39f1d7938ee018802f1c753ae61a688908e33367c38c8eb89d7f04ec09b819503710ce619c866a9d7b0be44344d9f802a004c0088ccf1b3e232475cc5b9124d2a66219842d1531367e4958eb9128e1734667892705c6241400a8013004a004417882f91126247c1cf83dd171a375447c88f710460e046cf83829d77143c2d34eb980d601a43bd875905e20be41e647198ae61c6275bc1970eed3ad60cc81b89d6703ac1924eb180de01b43724eaf88be11845454ead87920f2c0394eab88361202754c39705320e6a753cb5b07320b1c6984ea58e6a0c42751c3ed072910d626984349d43182c1738802952f079c54b4d838c42360a74fc3b90d821d4274ec60b05ce20fa74dc365067d3a66111836904993a5e06582e90625358639d8d609d2b11146e64e938032006c0214e918dee) (q (ReplayFast.packedGroup 6 0x312a59fc66d13591a8e24089b5015602a4044808b0c32186c4d687150ce626645fe872a8cb312044da8659133219cc33c8c7e8cb31a8c31e80ab015202240458659135218645fe8f0c8cb31a8c3a6806500ce18b43728481136a02ac05480a50cda1cac251865913591a8e31e86270c52216c05580a91ada30f42a580bf0b4e1a7c351872a8c7b18f43a68bcd135a2cfc4cc8bfd1823120462489b497fb02ac052861d0c76127c25285611ab52f3603280670c4218643724b3f890219cc4da49b18c4218645fe47db90ca147a3ccc5af134918f605580a90e561dac39844818156029404589b10fb626a430c861b0c3a18f44cc85770902127c31d8c108c7b1f6c4d48c41137226c431e8799134118f63ed89a90c32186c608863d135a26c405580a9014a2cfc397874304a219dc4c64b3f8fb626a430c89ad08b6154c30d8c110c7618f43598c411372120c30f861d10b626c43018089010e022c3738717179a18c454788eb1142195c33b8211167d2f365e6858718b303942a74c11815602a4044808b0e561cc43bf87148fb718b44d88067182215f44cc8f010cde1f6c4d64c118c5a26c405580a500ce3c2c3ed89ad0cde26642bb8c588fb718b44d880a9014a18843128c110cb619643ed898d1dfe1d0c1274c11815602a4032806718d6304262ccc590846127a59fcd35131926c6784899d0a921d1405580a90112022c3bf89b11352186430d863b1e1926c63a2877f137a1e044dc8f09133a152c3a5834913622b446518b3e9363019c784899d0a92107c316844f0e960d243a2877f137a1e044dc854b015602a404480650116353c4d88b3f10b618a43728f0d8e2a1caa59fc9b90112021c0328063011602fc07080e5131218c41ea81b507662a3c59f8ecb080526c605580a9010e022c35986b50e5626c4351862910b602fc05e85a70bee15aa785c41f08a13c263a28f078f0230a2782c15b0b4d3c0620f844e98af3c044d685d51342310462b89a89e07107c49b4f018dfe31aa77fc0650f5a083469a4efd8a6236845f94df9815202941118367049d2bfe1738df885df1e4417748f38b9a23cc3b0413b8276266477e89ad0b9a2bfc65286e70cf219fc4d4898d18d318645ca4aff8276266477e89ad015202943a0867f069231a210bc2f30e7904ee77e8aff0b9a26a44d680ab014a019c25184a508a6106c228813b0e82234c58a8bb70aba03dc3b283d7042e0d1c616c22318593266359872a827702a405380a50112021c04583491856262409c813b017a03ac42d82290c62093c1a9898c95ff3bf44d680ab014e029457f84a3094a267422984290a523bfc43b8811163623742a2874101920d246158c989dff14a42e685549dfb154c32680ab014a022c3398eab13313bee28f86009d57128c75584a49a1f0f0c6874ef986860ae41a04ef7803e03c277acb5907013bce13986ae9dd70c9c191817b1dd53bc617983231ddf0efc1e080729ddb0bd430f832706461914323817b09d63bae15380729da317343b0855509fe1192760c5730a91379e29b8de69b57167c0c481691b553aee3ac8755078e24fa756c2210cc53a4e2fe8b629d031d8c5b0818305662a2271dc911130e1ed26edc6630cc211a411480469b3f018445d86c29ae718bc7524d6581ca03b40af4d639d761692448c9890032006c00b88909abb05ec0774d35815202941254cf7881a3a02008c0111d59311e0088e9283f700440fd4bab802233da4a4c01112912e960088dda96db00446234b4380223592554c0111551023e008808e92e300444b84ae38022358a046c0110119010e008804281230044048404580220112565c0111ab9011e008804692a300444a84aab802235ca54bc011174925f60088d34928f00445a1493f80222db249dc01115c501ce00880728dab004436a493380222aaa3d3c0d3036a3ae40918da50f4e012a430c0110e7601140238933110221843338887127615f44be493b802224cc02280470e76199c44388810cde22fa49bc4eb089d2186008886110b62db400888610a9213ac499844f0a96011c020817b0eb2128c390886092671b5c43049278bae1d8248dc57f01dd245e2bf81329227138c263486180220234021804701221d543ad8aa10f020e7446288c71d82218448985f901fe22443f4c35b0fd1244e2d28acb121b05d40ae4861918a3b0443085c90eca23e45b2887505e2224a44dc6e70cd521f614b82748ccb0c94194836f041110ce310866a80d70d841044035886610b454b403180220114023866d110e188437b8664804b0044022804305c60b946648868802b079c1738314802704541a0401180d624cc00a8013002200c4012891306d60d9c01a88c68e3f18843868e3a83631c243ba40258062009448d8015002600441b288c700d624cc1b080358cf621f2019c6c1076a1d42017c19b022d009600880150026367c069806b126624ec00a8013002200941d78eb916e220cc46a803310fa0b5c47040259276034c0358933005e07b401288330fae00c41818119045e0dd400a8013002200d43a1889b036a23240918759073a026611c8408806b00bc0188303023208bc1ba80150022004c2dc8ee3119100960358933121a009458d8b71062a0c6439b83b10a8a10cc493402f927e24dc018893b002a004c008891706d2231c01988d511ba) (ReplayFast.packedGroup 6 0x266461dc36b1d0930ae4c6899900ca26a40f28b9898232dc466549ad80ca30444d4499d87ae1d8a4c6c065135226b44c689b90b7230ac4ce4c3586ca0c924cac8ad0621263603289a9188226d405281e50112021c045867f0c8a26340f08b910c620d3c3a088d516e2300465e899498530bfc39e4c1183ca02943224beb86220c6417480d8950f33642d149bd8d762a7a4d6c065135207940528642928f0be41f6833e90db157442dcafb171903be178810d06c60d0a054c01d01dd029603289a90d661b5c05240a785e2251c5fe801d1df1029603189b88137007c0ae406787562a1a031cc3d00ca26a40318c2b0a9d018e05389b500ce268403380a7136a0294031809b01dd029603289a9015202944de40a7814e26240458089010e26b4318886d17ed1e762e88bb4814f1e740338065135230440fc885b01c2029c5f54c1180ce0d9c6084beb97d6022c0448087135a30a2608cc3500cd3026075836d064d26b63ce89ac97430d8419149ad83ca32aa3cec0651352110c03381e5192601944d484430a9e152400f879d135a018c077857f0ce62662436c8d5166e2a3a3cec0670112021c0458d3510da18c4608899513621e746fc88eb136a26245b28bf690db01944d4886d088632524dec203181126c61d587509343160432cc3730e9502ae180873c80cf01944d481e50112021c0458067131a328c4d680ab136a19fc4cc89b1174211a426485af134a169c32c873c8157263465189ad015626f44d08c3b0e9526864c681e50b0215cc4c48357036a329c1148cb3131a01944d48cc11332262402489a103ca021c00f8443022e37942a78b4701920f5c0918cb71719329e2b9858100ca26a466081e5010e022c3338479003e0084221811715e23792651c065135219d433b89b51982266264dc2f9170930ee5a78c3b131206d41a48065135233044cc898d00922a3c47587d91d1e048a5a7c581169d31ae1b9874698cf073c1044c578afe152a616c0eb0a9d30a65478630983f09cc3554c1584360cfa59fc36d0afe03ac69e4a7f83ca321a438c40308120ac416c406594fe21c44d680650cde2662032c9ad00ca15f460a406580ca26f44d68cc5194e326c4da4a7f933a29fc43889ad182a01944de8c57198921c659f89b5185a21c259fc065137a02ae3bf80aa90e3079403289bd0e5b1bfc331413b803e03ba04dc1e51ced019603288711341019609d80651332026c3ce866f135904ee60f80658aa6026c3ae80651a9e1e7409d406580ca026c3ae81e5133a1cb4657873c8e5b1e744d6872d1851026e4da809b167d313e1f08b8c98070a2c1488408813726d403286e701351e6e14482d889031744724413b995e34d204dc1e50cf61202032c1e510e2268403289b50cf619b433c813b131a26b44cc8df9172a088c2c486f70cce026c247854e80cb21c44d085cd0112021c04580650f3a263433e8999189e18c43cd899d0afa1d8477188f713722cdc6518a8e8f3721c44d080650f3a263433e8999011602240438c4f0c62300c1b5898901a616e44dc8c6b1dc61bdc3cd4c4f86ca300e3a388e90f0229fe614899c80cb21c43168065135a19c4337898d13320da46018d4f189e26741068f070f5921c6316806510e229fc4da8c67135a19c44c683691806313c1064c6794fe26d43ce8c67183f307c4c64a7f83ca19ec3368679131a26b453f899890e302a40528871136a19ec336898d135a0d845f1487186ca1d2c2bb88709adb17243b04d3583ca1cf2666c2f11d35330e0e68208995f0be41788007132931fe47c8bbb1c311cb63c0872c989f02a40528251039a093a625c42108f531263c08d96986f0f5c6614c2b83ca110c6594c1396221d82608c1e519792fd63b28bdd831a15625a7c36b0e952bce1f68b4e815702ac0548af296ab07541cd494d8a022532568cbb7162a2d5244bc3df0de61d8a32cc0c5195e0bfc42d463d874a1d422c8c4c50b4512065ca898c83cb079432c89a9090226d40338f0b186e019c0458c11135a188431184c90c7a26e42c885c517ea33322c8cc131312196460889ad0c422f746158ad1135212044da889707f2164244bc481136a196460889ad0c422f74609898918561d044698bb700ce0794785899d015602944d085850a52225c2aa4ad1982226b456881e5133a12044da80f7020e375c4d04c2b982226b40538ad0982730444d680670cb2079478584810156029408c858918261632608c6591821305633689b497fb0c9c05e894697b3108c23d4bcd8d662a82479c28b0801079647989a10cb226a424089b500ce2f6478081e501560294251846f167d23ce0f28481136a18f44dc813b17f90796033865917b23c042148481136a26a431e89b90c0615c42bf89a113122f340f2866d135a30ac3a088d511a62dbc58a86390d6623cc5fecc4f137923ce05580a911e52f3624089b50cb22f344d44bd98cb2153c4d48549013612044da8bcd8c422cfa4d8c0ab014a112424f46598c32186c31e89b9015602a4044808b0dae1cac398877d0e29029e05380a506920414098463d810e0224045863d00ce196430d861d0992168c3cc46598e9a1962351c1130add19664d48481136a19b44d6862113621e0c5ec463d890226d4043808b00ce18f432c86a313522f3433c89990bf215c47858c14979b12044da863d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x36f27ebc46f0cd13f4e2f78fd29fab1df47b04fd38bda021a7dcc10506e9310617e82fb10c12c9e0cf82f9073634dc14c827688e311c43b5c5ef0bda2c9c3b7876b1f0e310439d80a49f0f17bc2f68d4504563e1c39d82fb1f7a19aa7c3c22b068e3ee42b382269a8b0bf400b822b1e152c9e23885ed0bde1bfc3ba83f31e6d11c66a28471164d351600e86a31a8a0fcc1fa8f9c9a8b1a8c17e87790cbe3c2a238c4710ef23e1c67d8fbd0add1db6022834688e30fcc1fa876d1a8a3e7479b80910c4611c419e866a977b0eac4d88bbd07053f4617d808c9f9f0e6c162834695771c1c55d4ead8ae23ab27e6c21f068d3f2e1f983f500353f262a781270a913f1e2348a909f8b0d9c7e04fbb8d4617bc7dd492385f6086c4914471803611c46bb4fc387ea043c1a34f3b8e223cea7e0c3f51f7f04241a24fbd88ea011a7c3c1151f0d3eee35185ed002d3ee649183471e163e1c7c78fb10085248e1fa89229f6f0ecc2014fab88ee33cc1f483eb1e6d3e9e7d38faa9f6b324c3334a7d8c3229f27d9c8dd111e18027d8c4750cd53ebe5808fad82263e3a7d5c1a50a2e0b3c7d4c017003623127d3c517034a0b3c00c4fa58e021c0c69e42a18e5e1c9c15082e09f471fac3d84fa1898a3c527cfc2f106c233f27cec47508ee005c0234d458452189400c87111a89008e00d80170032008a7cdc2f106c23de27ccc22b129215ba7cbc7070e0a311a7cac04f09453e4e178836119713e4622585489f1f189431180429f1b198c11581e49f17141c23c4f8984560fcc19f4f878e221c4c69e4d779aee15ba7c2c3ed0ef13e0e37e8f8185ba1caa7bfc2f705ea231213ac6ad0d52077413a4ed58dde3b527beccd30eea1c1469e4f7b87862ea419280e7127d3de611183429ca316942d18153097a01ca0b6c3b3106a23ac47c8edd08062a3c1458e8102da39427bbc8e313313dd62008f7396ea0c427b8c36b06d2013a7b7c5730ad134ce1e28d329edb15f47b5c3690e953da61b082f100c53d9e2be8cc49ecb0fcc77f4f6383ee0c8a7b0c7590eaa1b740084f5f8cc6368c3334f5d8346069467d426f84de00627adc7130ee93d661f480189eaf1d6c7aac3c71ea70f140394f518eb21d541e381fa9e9f12a454f4d6983f635a27a6c5af14793d2e3be8eba9e930fb44a38779068e0d9c4b44c838c0e18d435a8c829e8f0d644f04f4588b6316a59fc9fd1466279c4e78b3f144523ce14888f29e87038462b4f419e82279433a8a569e8319b433d89e69e7f2974775c67b13d9018e0318eea9de3018c7784ebb80c63aea776c0631dd900460318010988f018c62341fb80c607ea5d5c06317552526031894896db018c5b64b4380c62d0a554c06315512b8e0318ae28033018c00c401780c6005a00dc063003535de0318d76952f018c54b4cf380c633ca4bec06312f933560318cd491a3018c468493f80c624fa49dc0631275013e031804e80a3018c0284ad580c62b52039c06300e51b5603186d49267018c4994ec98a523b243a04f3d8e023cee23686689e73294c5f98a729e6f018c043801700360064023866898bf0d9c62f4f358d921ab2799c3671b5d3cc61a68e969e5f187430f88c69e5b0a94194469180c6006c3484ce780c617a42f58ce69e571e243c582e714fd3ca63ba8c93068d3c9e275854e9e4b018c1018b910c8e13ac7754f2396222fca777c0631ddd3c8615382a506551efe3df8ecb0c793c7e1eb87789e3b018c36a86aa9b6f018c00d8db69e37018c00886d719fd325603183430cce32543314f198a22168a69bc1a51a6d3c5e18f83409e2b1abc35482c904e93c4e0318019002e006c4344f0f8d523c3c3564f1180c61be457186ad0eea3c3e31482c704e93c362868421098d130601084c104ed3c2e08983469acf07e46b34f098126025c783c4791e07007c08b4eff8e261de26a7c19b1a9d3bce0d28ee3833a1692757c15307313ab623585689d471ba44ff4e9b87ea0fcc3184111822202325bec50516f9040e081808c9d13001c4f84e4999222f1c31e4e2f843a0932710c22b0cc5383e41f88f70ed137e615183949b9718f45e38d809aaf283c0f689da9a9f030c0ae4d3d80c6005c6234d358b7228ca660c3d10b4532e610f833e985f034c1a68c2e996f06e40dd8177009a04da659c17b07a932be1b4839b03aa08b2655c3f30e1e1dd2653c7051947018c00c801b002e2322228c4a10946139c2284c9583422b52649c2cd010d312e08a856a810f018c0434c4180c617bc6bb8019002e01140218346987b0d547174005860600124acc2fd12b130ae031817300e500d60158034974b00fc75740058eba00125bcc9351c1d29fe1a58d5693731b6474444f9882a13e24dac7031d59089e3128226886b18a477944338e1210ca207c40f086926b617c8ea282cb0a140b249a98c3a372a4ccc2c51c4126362868c4a931318ec781487d839e21f2443c0630032005c00d888683cb000c052402f818600ba052c063002e006c00c8950811727ac1118a628113018c5bc408780322e92032ca3914e6193c5234063811602240438a7f0c62018c1a7834d136a26344c4406380c626e403289a9197202941718d34814b26b403189b900ca26a40f280a50c861d0446a8b71011602240438a7f0c6201944d481e10c822652031c0630d6630ac61e498d931a) (q (ReplayFast.packedGroup 6 0x1bf4137516b9a9e252a471c627098a238a21ac4bd086945a61df82df04d607fc1544aa98c520bfc554442f80c21e2c4338a890a3e10ba8b3c3eb07d21a428b2d14100e5458e36584bd22c3149422284eca2bf001c5074db7802e36da8aec52509d9456e008875a91eb189c47a513d8ba2174c89e43b791be1e841db8ec498cf0a5c6335159927e2ea28abc5b914b945561d88402a25b1ebc8968ada981727f46058a56a2a7044c23380469ed33da48118ba0a2a30d641ad89be957f2afc600514f9a560a8c367861b03fa004425e8f14a29b3244504514b916623ea8a4c98d0b45451e0828042a28b0d742d251438c36321a8a0c0ed0a9d44fe1d582e5070144f654485bf0f1544ee89b8a28a273132478251378b72286a828d051156d12fe25f8a92a26b17a456050719452116c5234f5987d63d625a9cb1516a63fdc4829070a2670bfc1cd82d102b20062898c2f9073144be2d285a302a612e4039512d894e168a48dc54f12361522348c0170d2137e66fc8206929726342b7482d803634f441643b98772252a895c5490a9e03ac2c551298de61ee2892c6a3224912fe25f8090a24f12fc00d5125a23e15ba891cb5b07320b1c13b512195a22de288fc61d0c3e010a88ec3b31401442e885822ca2134154179829722112a1637c8a84a2170b14885511b8b021e3a837c57320dd446651489ed0cfa297288bc5e92206006a88ac3750681444e58a8bb7219628ac5248a671bd62fba852c2dd2149432e8658760a2231c4c72f510f93ea07b44ef4f538eb610fc7a9510d8fde0852885c2bf055144267778394a20f14a45f751059cc20614853801aa2071dfc669439387261aba353c73b0b421a9a880c73b068d344617f8d10a1e30bfc87850ff93ce1ba44f450fd82a60f5287dc5291ba543e62d185a509c6054c03950f78c4232f287ac5130a2e19aa83bd07713d943ce0da89cea1e309cc1cd50ef88964152876d00514b943ae3278a409303025c4c050e9a122152a873c22b067d43968548ef8a1c742447f18cd921c3025480850df94ae279c48389fca1bb0bc41b287f50e7a074c48750dba156291a86cc5b914c9435e2d38e61195943561d283b313e1434e0848d3c9883310439e50d1942629ac4f48b3113a1049619f8125068d433e1ee8a06a1971d948659078a19b021c69e8344a1971ba486050c98a2611ea863c0c30085431650b90c38b722822860c3dd14213fce7f98a709bd737ac51d50679922419a0c2c4c3030942fe1ee90bd8b9a282a85dc34f140942e67898d811f512e861788ba0a16f0e1c1c08189028d098e1c38383056a098a85ac4df1c6942ce2dc89f4a163005c0a890a100e542be5198a2d17de286a856c5b9146d42ae2dc8a2c92a302941138950a15302f402150a78d520b2435750a5843e0b425a4ca471472280c5a489d4a14707d40ef50a18e1e099c355503782ae02327e8c2fd1fa1311e623821f067e0d1c1b39036a13f1de484ed0970b45426e0ff8322a1330bd47f850978a22336284ac3ab070d09be314826f0d5537260a681571b9201ca7dcc347067e3ee402150938ada1cf40898629008542462d190870b4d37266e4808ca11f2fbc508508d948e29945f78a28a117290c83c8b8ca11337446225087833e40423d1cb150f4542161158346988f005c6238087068d420e2df8dc6a103296c513867d13d541fe1ee8a0ea0fb10442d1507b87ba285a83cc3dd142541de0f68a02a0eb005c0ae50738b7228d2837cf6f20de15b276dc3e905f23b6a838c5cd148541be2f18d3ca0db1cf418082ff159538967128a3ea0d724147fb505585e64152834c1a11a79419e1ff8a0aa0cb28e42948a46a0c70d843fa506186c61fd282fc1a1033a023417e80c6a0bb025c1fb505b98da057282cc2fb05fa024282bc33b0e7941567778328a0a7005c00d902c9e1f351c00b4d7b859e35ec7875051802e143c782504f956e41042d14c7385ee31ca826c4e3083a1132825ca1514020b941c150499baa2752720ce411221411e81688c89c3f0b9470f4da18c1a36844825045800e2862583cb071239410e2b98acaa083336420e8090a07f0e0c5ac8c44a07b355c4f84ea39d4627f281dc5e30036005c565501ba036360281cc41b08f140de0618116a06b29ac3748a64a0672b2c4b8503180863be2817c017194640b62dc88cca05728dc814c5b914dd404605f9010a04f1dbc3c150258b7229ca811c06f00e20f4a810c3b313f5407e1d988e6a03b158423c501b9ba22cc280cc3ef07e2006280bc67b13c1405616782c70d55404e1fa83f3003140460b9815ca01f001c50b500d85ca2e5a079c137027205dc079500b942227f473689cea01328d43068a32a00f282c2948a08a00b16e45184e4b9c9629a2801ca590dd2295a800c45714e53ffe69a8a649ffb0dbc1914ffb94e617345234ff98b9a28fa7fbc5cd1481337e66f8a590c1a295a7fac61f19793fce2e68a449fe3189439e4c298c4a30a27f7c4e708993fb64668c3d11213fae03984bd15c53abe17986ab0d9625f47778eae9fd306840cd839a9fcf18642b6856b1fcb144c5ec4fa980323ea2772c2f31dc93f8e6b18cd90b4d104e2a780c908253f866b185a719b2153a717c1f71c5d3f7e0ac85a49fbb1c243bc4fdb8e760c9a7ecc5690ad611dc0858d3c9b7b1864331413f827e) (ReplayFast.packedGroup 6 0x2d43a5857b1dda308c81285b9242a285a776c0b512961d2c2bd8c651472282451989f5138e0e940da834d184628ec5cb83dd234a28d273dc4e50c85386e1018ba0986314d46184de183fa3bb25cbd23d0c361b1c3218645209a39ea05acb971bc229945238a73147214a483d8bbf145248dc5cb8a39148e14a4532897f1282285c2c78a0305ca37845398ffb20f6360447c88f71776200c41185bb00ca183c3088e1f016a386a6f0cb9715a61dfc38291ca972f3ffc9208de1172e252c9219113141628642e6920115f64732889c94b172e49049218de10b1e0d943a585b9010728b451d8a1b074a0f742e69201177e444c47b873711ca208c2df85bd1c9e020a921c61b0d8e190c322904d040a07f478a52419bc243142c7800724660dcc3a585b9247f0e945168a3b13ea0f742e685bf0b7a020c5c68dcb050a23dc411913ea47b186c36386430c8a413410081f91e2937865cb8cc50efe3782570c1fd15c1429e853887d0d5d48de1b282f1187648e25cbcb97246e2e5c1b2923b85e248e68f485a4a46f160c1b8874a972f43145cb8007246648d62c18658a46716e4918ca2d147627d44e383dd1cde48be6e88b8c82fb05f40cb81baa1071cf40e88644972f1dfc3bb8ad30e0a1c1c8098fcb07ea005c816494b972e1dfc89a8ad323962e5c3bf874706ca2e5c3bf877715a61b9c5e09083238d20b62bb882d033a06844a585a8a15f0fd4011508387ae16e4472882111da22cc50489f5177a387c253813d0b512ef65188adb14692e5e7ff8bbd172e285c51c8a7320f60d94501900f1cf337541b989d4972f2ef41b285b9172e28ea5decfff1cf242bc5de8a17147229cc83d8a031baa2eb44ea4bbd88ae42bc2dc8b97941224944cd8963146227d417283dd0b4a04f45cb8bbd10461afc36088f72106360273ccfff215e39e450b8a3914ba29cc5238ffb14061814916c529245736046d888f6a3b328245188a2d074a17342df85bd1b961b0404150af9ffe476485751e981e20c94193902323d147663a5857b23b142be2c78e79142e25044bf89b7147229745398a471ff641ec30285291b0223e447b8bbb1006208c2db80650aaa0bac17685bb01ee117c2308b4715e21e443c682cb0fca1ec41fb88d7074205fc1c282570f7939e62c790c521b640142dc85bf0b7a28ec2e683a51b961b043a58083924a266c03088670f6a20345fc87df1476436c2e68d8111fe1e8447e888f11ee208c47c8bbb07ba39e424185832416271c11781b50c02101428f808305b139e686d913b215e116c39b8e790ab9476617885a50e7a03c47ed832521ba07fc8ec40f1817e05cc07852298af61962824ca7320f64122905ca391476277c516920b138d489e33b89e4a44b3fec846522382263be2910ca2b0cfa27ba90fca0f13f6297c51889cd243b0f746ea521b8f022eaa90cc7811ec12bbe0f38aeea42f285c51c8a73242b27545019213a0f637522fac61f0be948460218af0a41f42a4487520d886228aa440c0171101482e2e6901aa41319f44f05207839a01125dfc45b177d0cbe19789e0a40b001c862520386ca25e417890dd0e7a3be431390a8a403422c3749066a29345242b451ff94921ba452151fd9d4628128fdca250dd228aa8fcd00314bd47de51a86e914752b5e5088a5714c2299435a8adb15ae18f2705ce0b1489473e4f389e90c1a277c4f091cf13b147d650489f1185e270a5a6cb4d0eb547ce0fd875b0c920a8c1e65059995a416403784c8a3e306d44e851ef8406418a8f6c3c922e947ae1f98778a3d30a8c0ba8072a3cf18c46008f1295df100420182ad03022bba8f2c1151a79478e5ec856ea3c3030c2d24a9b852e2a6a858c60f0c221e245d288530aa909be13790b1011d472e8e58776a3bf474c3ba51dd8efa46128dac61b03093c4637c86c71e2246d439351db8dae2a828ecc17507a5475e2d2854f033a40428d9c77d236547563838774a3a70fd41f991350d213df662c808e9e530be41f68f7d1e51220600c801b110147461f98abaa39f14a48c351cd9422282c503900717dd472e38383f51945472602482d8a38f4314802863d0d6a41ca8e2c39f069e0b9420951c3803240b28e0c3ef1552023a8dfc8d5166e18f446a8b37151e27c28dcd1b90b4946f6071854ea3770fcc64251b9a022153a8dbc3ed190946d68d985e90a4d3c4603780711e2146ce37c8772a20b189c2629104a36317943b94f119e2201ca8d7c5eb0b4946b61b1890ea3570fc480c801b002e2332083c10700853c4625e8f10a35303a462b51a7a122153a8d2c83b120924ce4998758a34737c47f151a18afe15228cfc4bd1ea91b5636a875aa33b0d3c4fe519b8c52077a8ccc17702f20c928cbc0b301b146562bf878e886b1b2c21a519382b20fac1cd519180120bac0e090b6a31f0e1c1ed8146a31b25f48b6518b85fe0e628c4c2c7072d461e17287e6a30b1d646cb8755127e33540ba8fe0815731740555183873e0d3c200518194160b944fb517f8b9a28728bec13d1c3d305617d8c14a2f71acc5475179a2da2b2a8bbcd8113e145a610f8086861b0c342a251298d9a45a2841c5d10ba616fc8418bf922521d8a1dfc3bf03fe0bcc19143ad8d820eb43a8517583fe2e828b9c091099145c6208854ea2df3a7c5fc516d8c5206148b680189f4300843138fa0a2db))) (q (ReplayFast.packedGroup 6 0x445c6518017238507263bf91030eee0fc40e48ca29c67155422f878d10ba1ec425886b90d2537b68fb8a3507660ffc6d4cbc70c69349683985a30dd2129c56c4257994616e463b41c98efe440c3bb901907e2414a041c0830392280450a8a63146e349412b86050c1a16e452d8a69229e29ba12bca4514e23fcc5318a370a520f746c088f711f22eec2aa864f0b7623fc3d0858f04ad235e36b8f1b0eb5095e22f8823146e14a44bd89b3127a16dc41f82ed05d62a743c68bf90fc60e8446b838504fe095c20281af1749349604181c9140234947ea8a6e9a4b020c85641358c3637b2041c1c9010627f4519921921b1020e0e4808313e248648624083839204d40414c99a286480a42dc7c501ad04d605a813510b64864735485b930233ac2e29237168e03dc0d18d3d0a12145c64c8a4714e641ec42d806499332d1c66682f106ca42ac64c913b0cde1d2c87685871bc2049c116820320c1326629480f70e96160c2ac8bfd10ee073459b822d0c7a08f464c4135816a17ac2f48135093748fc69e808715e104d63188e9b239d020e0e489f51b52486405a858f1c6628c4041861b24861b1c8da86430c8a2e442fc8447087a07f4102920b03460664046807306e2160c06e8134810728e41b2874b01063a149058d250406126c7b4864a9c6728e451d858f0c5a47645d84da9816a17ac2f4923f18ed34567c992028393072451b8a15247a163c18192470b7229bc67387070efa477a5f6c6e313ad1cce37189cc839348f42e2858f17da1ccc39a8d1512e628cc49a8a41142239e41cf925d14ce43046c085bb11f223dc5dd88230c9e15541c18381082e38cc46b81c91b5139e67ff8d158c0a34545078eed2189345673c860d0c0a1ccc1818d151dda1e04672915e9a2b0c0c92d8007209234548768b97246716e45355049860648cc824525b941228b451d800724620f7468a8bbf143539e673c85eb0bd2497492d44e98e5e13a4394525d8efe3bb46cb8cdea4b748fc915c5b9194539e62f585e90c0a180c8048a3118ee39e48e74beda47a2fb45208a330a5228442e2925b2456299a92dc5eb0bd2221c91fc3f3239d4756636890c98ef005c00d8c76a39f1dfc8ea4d158b0601346ba85f90346066468a48bf802e006c00c88be98ef00644664beda47a2fb463b8a171dda473c507522d8cde281a8e7c78119ca405633889da9cf31b1c80a4c77a47a48fc5f685c518ee39e48e787811789473e523922d14e539e618190491cd7001c70ac78119c931de91e923f17da17a42f5877f1c2a3bb43a3836b18ed385691e8bed247e0b942e28e1524aa39ac6358b21244e2882735ca47145214a47a24e158efe17ac2f48c7705ca0e7c735802313922aec1eb8e149cd70b943bf839f0a52495c8e789e5139a39e473551cfa4b2204c1818d970ce2473a92cc39f05ca1b8c48389bea4af1dfc6724c7785ca2754651839f1c2a1c1c63b523f97da28e4776923f146131ae3c08c6aa4ab160c662523f8f02339462dc67113bd2fb63a690c506062fb4003923306e616e43a683030b1e48fc3a54bed8b8a1dfc2dc874706920b945168c5b178a258c492899b074a271c0da8ce517da277c2df85bd1d2e38d262dc53308be316a5f6c3a510362dc440b888f106623ac3008409151e146c1698beca4a72fe43d88a9d0fd6033c1898317069607ca928c7e511ad493e1ed8e1ea47b02d451b85b9016a0c0c537858f016a285491e9246a1631ccc85843bb8dde0eea911c01d244540ee2f3903a9f0f0fcc7c34b27834a2c9a82ccfd120b146c63648aa09f870bf47e14f0b85fa3c2a5c5c709236218840d88b8b0ee617bc05282c70d62405427280891e1a19aa3d3c34d0f4d0c3e280830e885f369c2174e8181423a0270ac34d1c290e9e23083a6a4470bf491141f1805607c2891c2f322453e1e3898f86964f024c5934f7b85e63dea753c2f31d4d416617c9058a21301c488451c18bca168a033c2e500cd2db61158b6ca12b1c3c8e0501d85ca42525fdc62517f5359e30f8d6695ff0d4c57f4949845625225a1c62916853b3e289901c8983025c26044d389a63b3a4dcc61913713e9e3b88fa692271074489524d87b606bc5b1524b813e0284204524987be1bcc3b35247927a25ec5318a37148a28045388ff30a520b941cf83dd1b0223e447b8bbb1006208c327860f0c22412c2dd88d71c6636a2922c5cd1a2549065618e9b158d48f605a91d38efa474c56351b58d8e46d291dc0b104c548de2dc8a02a4430b942dc839f187a29ba90dd0cf13e637544e2521593e639bc4e2514f8c361b3c8a78644908f0f7464888471c3d480666f883ea3c3030c1018ef8a39b1d4c69c8010a2a715dc2b591530ad1444e9108a5e9ddb1e0456440b5a43602d273dc7310a16149a73cd1871025252e3ef8146816b3bb41b28eed016a1dfc73c40b5929639ec5cb8eed069202d43a2857b105a40048618a17242a28e2861d0011a6a16e450489c7146a0e941ee81b5234920b63b98777226a1c1c4164e7b9dda02d44a585770ad615a423584670b4639ec30d83310e7939ee8f08cd90992447c73d4e79a186285c51c8a0314e6403c83d8e78a1873bb41b490011d1200148614eed816a1d2c2bd923b1dd934965048a33138e28ec51a91f7074a0f7464881b5234a23fc1ab87a113be10141018d249ddb) (q (ReplayFast.packedGroup 6 0x24ca2b2c1c90aca31762bb8f6a98b71ad44ff45659bda15948004b4185fe399a2b2cffd0392316c1b482f9197a2d043a58c5d0aca3abc2b78d2517fa07fc0fb912f0085349670a8fff03920da43a58d251d5f0da465c8eae9a4b07245a08ffd1c2a42ac5188a391a4a27d2855c5b914ba40ee3378a2898b70da417c8c7f18b53ff67fe81c8a063275450181b5204b034c09143938c3604d4363904d0726169a7fec2f906d232f465c861d0c3e21244ac83eb20a13d4662289c09de3486c5034e6b95e202245a342c78ac645a41a183450e760bec17e83f7058e0b3c735808e9d5f178c2f38563010e1e1a2b2c5770aca2f64211878704360242555caab03b20d1a250c4a1083e1142719c5e30bce006481d4cb985f20fa465c4df38eb613b47aa4b7f8c022dfc68940f582b62ef408983e9018e0e5c0bd80f496f72dec6174d3987d20fac04383429a2b0a9c1ea4c7f821a2bda62dc57b1be636bc1f4903a977b0be46f9810d06d636bc2f18f591df124ce499875496830be465e836912da18a4424895902b6044c1f58b4115bf02241a14849808601141a142578882190a118cc7f1a25072611890db24320722118c2311092095c5198c5b1461095e39f808304ae440c3bf91350f6f38cc45442578392486412b82310e7e020c1bb8fff0b1e1eda424c2310392486412b8cdf0e7e020c1798cff15be28cc492899b146228ec8fb8a3514720ffc35a88f911ee16f42df8899166e1ebc337875100662ef41ce87b11ffa21240f0840f0c7133fe3bf87ac95bf072490c8fff0b1e1cfc0418377039208c412b921919ca1dfc3dbc7b719be0c0c2dc8529128229cc7fd897f14d640d46e9924511f223dc5dd87af0c9e155434a80b708be071c17747b7a2ae337c18185b90a5225045398ffb136e29ac81a83a70ec2374c35c86b711f223dc5dd87af0c9e15542dd80b708be1ec45fc87b710b2071c606443586420e6212bc73f0106072412b82f30c5209cc69c8eaf0df600640ac8399086a3bba12bccff039208c431392190e7e020c179825715be0fa468a4adfa0a20fac0878b4684af2b7c047808d04ad34e637e82711d5d33fe39f808303920bcc73b896d008a4842118c1c9046233de3bf8b928d071b6467f4231839208c43414cc980da081449d4b499dde01cc0a991228d071cfc04182f306ca37843a58cbd0c3a1a0c2c3884b0406081431f804f1df200bc88f9123156e3bbc6ad8525093d212e77886d91a711a0e1b28de1197a1874179884b04061a0c77c484b90961b641b28de120c2192c06f8971209d08c639f808303920bcc118484b86e208de1798eef1de20c9410280e700e508c630d83651cee25b43638de1172240c20e4c1c91096436a0e4c1c904623bb47ff42318e7e020c11b86e704623e142f485eb220622a60438d3d05f23322118c2310b721cfc04181c9046e3bb45398c9b2069229e7548276846f072411b88a7046108de1188237109623e41ff902490973bb40e44683820a447a11bc231039242ac85682310b72072411886830cee14a47a8862d1dda14a45dd81db10de2d2c1a588170fb201947fd89d5169203e467b80d3036a16dc21b8123108a08dc54e82e718c51a0e2948f510c5a1cfc7768bbb10de14a47fd8b4917de33dc2db8683086e212c45450ad84620724453c73f0106229c2dc91030efe44d465185eb23962b4a7a8ceed17763d42855ceed246d40b63018cbc9ea330ec9124e338bd60fc43bb423183921cfc04182311465229e3bd8f50846327d47768a391c6628ec2e6823111d623e454783ff0d6647dc882861b1cf239dc81642319c6608c464d91f6846322845dd88171c6628ec2e68eed14720ecc4b1899b124a0ffc47b88fd11fe2cdc44787a1151e16fc2de88a713be0d2c33b8a1b1876271c0da8e9711c2352c3008c0305aa08c41f0842f2162195e2798656914f3bb451c8e3314760ffc47b8b370b7a16fc547862d114e1acc35e8a350c36441473b864503f22332453c22f11422eec2e6899b124a1cfc3c587b5114e22e434186c308b62da42ae821101ee1e1a719d1030efe44d47198c770bd61dda84ac1af0c0136466178d911c311e1e17c8786a0a7317473b4edf8fb2205c3d34e9b9d360c040ad8ede9d371c3c13890950c4e39ae26286b09c670fbc8d541c98e7e020c0e48ded8f023aea0e4ce9b1cd607246f68a5d1472291c7fd85bb0a52299430289b712fe250453984ef012e025439f80830b1e0be42db905115be40d453587611ba623e447b82e705d22eec3d78e329bdb436c2dc8dec95bf130c37d896d15be02426f6c1c908ae39ac39f8083146628c46f684c30df60be456f896d1e0a0242735c1c90e7e020c73585f91302067c0d181a5195d41261808d371d5232cc0634caf85f20d0465783469cd739ac74dd23713e939ae0e48e6b14ba28e45238ffb0b762994539873f01060be455b8e9b11f249145358e7912da232274dcab7147216dc17c8605148e14a44db897f128221bc40b8bbb1d42200c032855505d203dc22f8a9d17f209f489788c91eb20d041a4836b1d72150c5a44e6b8b7239aa73cc7650ec20f5c3738aa89cd7072422b873f010628b45198a311bda0be44b68e6b11ee2cdc54786b3156e40b48b68273232539ae5c683ff07ae1b9c55b8aa91199072639f808322061dfc89a81c90bd6) (ReplayFast.packedGroup 6 0x110c7fa9116988f04942f285eb0bd20fb417c8c471641302e6058a60a44b1c1c440866d110d2bce2f2849b0a9e15242c58fc9025e2bca89ac2df04a20a94395501985fe00641369019072944661b68f24a16b27f41d58a64996317ac2f48d2d003218aa388ca171cda280a092c1250bca1c4430c86ff1a12063c89a91328d47179404b84770d4642d2388c711024a1bfc68485e50b4610448eb4711824a17943884125a232049430c873d0dfe32c290dc77907e6088c79b850d0cd1049688c81250b4610448eb92198dfe1de2908c6230c4a0232905d1d70ef144662f585e90dfe3cdc88c84792271481631e8a0f222319ec4ed47138e26088433191110cd1480e59b8823151e47ee70f8a16a3ef0bfc43051df8c4632f2092c12519a2104483e85e90bd63d7481c86ff1e6e2594782808e99a318642218ff519a21cf2092c1250e2125c631189708e2335147c287111fbe22a2668c3012245049624d85e90bd61bfc6688f370ede153c2a4858b05f208ac0924f6f94d2296c35a8a6e971319e433d89dc89373d9c24d8b890bca2ba47b7847708ea477c8fb8aad06763f728fbc5a3099216940378d4ea3bf126c2f28f6f08ea15cc6148ab715954766110866899a3334479b51c3836a273289acee30ef144463118478a0eb1bfc5694b8989363fc4611836906ca2e2430c8e772386448a5c4cc2309362e24208913520fa17a42f59039222201bc2d390e920ea1d0c7ad5111889e3c048888d2ca26b104424d8ff1197a188c83e85e90bd63c1488bc08f11512e261b2836b093615243a18b891eb64514866c5eb229d42161f990849eb70fcc7ad4ff185f63fc285ac5a3224e445c8b9449b8efe126a7bec34b137d3c462f485eb0ede433410f8345067e0bf44b44d2d8bd217ac00d4041802e006c02048f5837205dc2a546b188221ac435647b791ea3df224dcce509362f042f591351e52126c7b38f1116411ac620889890d61126e89a8ce31b8a3d9c8c2923f19ca1edc24d87770bd6221c45f86771b6d126e1eb83f51f96404c44380171122328c0118f13093636dc1ab88c3105e00dc4218b23074a18c4306883510660b9440b8803166e18f47988d2d0a6642d286fd0df1421470e2218de4971317a45c451afa2f242ac2d451ab88f242b28c9c22306d2325467e51698e1a45a48c4c159235d45a638680a70efe440c89a914f8dfe3cda88cc22b0c46198a113c021003211e438982269dff1c4c047846912c937b68cc81b89a8b0fbc77f49718e2211cc330470d814e446438686230c4a18844b88159034a3faa4b8cded014e1c343128623223225c42f19047002e0fa46a24971930241444b85139845619a2824cd4922713fae049808d0602229a7aecbdf00311c3688c80a722f21c345ef8f5d00311c36053911922f237b410b914f0dee360c8a58feb02a64124899870d1e6d453e0539119164e45e489991692246005c8a78ba6a2d345e400f9168a2f3144c28b86608b43168421351698bf23ef48565049a092448c8a9c4c51cc141260d181a52091229e453839a8e1b1c3413886b1174e1314023514f858a0b24331514b84d61b343554d4980de3522899d0ad01122b54331512f8d26452c3b151199bda2adc053904722321c04819866108e608a404850478c4618948235119814e44645ef8fdf0031446655b9119014d448e02280470ccd44662d185a502b242b42108046a22f14442868bfaa1fb006c00c846a9f6b025c04a91270b4525467da8950a1870da46a650b1946228fc52f8ff91d0d42b63338c930cc142ae288850d0cc140ce33185150ccd2e5e8078b96a06347ec5114b979a7a2e5a807c36919713ff617f9133072a0e6c14f90fc9ee3183434a4eaf897213b2733c61d0c3e023a70ec61d0c3e02425d3c301174d2c865908a21244e295a692c2e1052a0a7c1ca4c49854a08325dec0211bc92e5e17c83690f0e02241a04b5f8392190c27280728edb3fd417c8cbd0c3a447c3b6482d8306100a0e4c647054a190a053c1c9014e17943bf882d0e892c2e1f6877695df18746434adf81a60c5a555d1f7146524ce49c8977135e2a7a2b2c93112de269c54f446b808e010c2b743939c3e2bbc1c042c7821a0dac56f8dae81eb0fdc86640b585ba087c12740a781ea072405380b50bce178c1b28e6b0ac61d2a07ac0a7016a17140e48393058e1594235900f238e03d480045658726029c0e487811c2a2cbc5af8b21243d0b1e0e480a7016a312416380a724090b1e2f385e306d20b1c3a543938392029c05a85e71dda0e4c902846ba452485c2dc90c3138e0d344fa43938c362e5c09a86c71cee15dc21e917881eb239458a8d351a2641ca055d1890731029e0e480a70aee1d2c2b282f9197a0d947b8839301ea1284055846b08ce011c7ac8aab0ace168c66084c909c2387207ac2f90aee187430f8acb01ea454a1c9c2f9039215dc5a0896d22a640cc07ac0f51c65029e2b281c9014e0e4a21ac7310e4e0b0c17040a785e61cf45de83652446029c0e988490c3a437463380f108690e4e6f690011a4a0e4c6f68565197a24cc51989df0cee286a4cec61d0c3e2332499c5650b720be40e48a0313da28a481a911913aa0d2c024861d0c3e40c446487d502b6044c07a8b15133a32ba1c9c565072624cc88c85b914662c2c5184d25839215945de49338f02)))) (q (q (ReplayFast.packedGroup 6 0x19b44fd4b5984463cea48dd11d16b2274a484c66d17ee2732153c2771359072638391ea818b4064033c12500ce17a42f5801703921c1c56680c5088a3f8c78290e902a201cc16d82a71ae103162f485eb00ce005c09281c91fc6030c062849b1e8609ba0e4c06718b2019c48485e90bd6005c0928707003e00740e4854f01c6424454b84c90c9601c42928f81040d09be1f9826e9213019c2f485eb002e153c05e80c1210a414a0e4c01f23ba056c782830107de0e5c6a484c880cf17ac2f4812509360724224843b00ce339c04380191102011c3368b09110d019e0e48067024a10ec04785e5232a246a0e4c0670bd617a40929141039234b40438019008e0104584849f0a4a01cc65689089963081432549099962321a0e4c0670a9e049448485e512d207248488c87044a109404741c987de0bcc1a08347063e0b141ca40678bd617a4092849b00ce11240e48ce7110219b48a788868393019c092843b011e17940e4891b92d208961f9822505f60d1a0e4c067024a10ec0478acd0afe43a438385e923ba0fbc13682251ff9019e2f585e9024a019c6968019008e010424f85250992169c48d81730a9d019e2f4812500ce399c71b86470d0607242bf854f1be235742d384c90042081c2f4854f1be2169c2648021222a09ec38383f3214944566f88b8e98e70d9c02680b484df3e5c88a40678e0e17a48ee81250936152448d826f0a9e15fc03680c91aba05cc2d384c9004210942108b8f04f6397c6398a01142a29bc7b789d3069a019a639c70707e642947a042a7854e0a94639510b809a3aaa85ac5e90bd6005c38781250c422ab406090b50a95303e60789c2a16b123c330501d9cd2023a80ccf2d02493e5e1f98fcc95af2b5c5014f2f80de12e4046815c9e5b46848a24ae5a12e3e12269c40f15ca134a75fceef203137268ad80111e592a162108d5a9207285c8c38a0288ff29ac3038a5c884f11a4213426f80de111448d4219a2963942092c12504321be423f8c471206186c36391b5026a1b4432286ab150a1694137887c988f16442d185a5097a05344be8dc8920711fc092907d237111fe10c91b7024b126c10c85e90df2049423f8ce714c6289c33b866f13d6296c16e861b0d8e2f84395447f843211fc4818921a44a19cc33a861b0d8e2e444ee490388fe08640928a230cfe19e44f38b0314ad17d674d88a888ff08642f4812523ba179423f85eb0b8a17d44818c47222e4994342858f055619cc4908997143a27cc5038875069e0e7c17288d511a646fc92685bf16e2208c5db8c01062616f41478e4d0f6a1e5440087e51c5a051c80e4c478b1e24d44b989ab144629044fe8a65142242d44438c4710ea1acc46a88d30b7e45b45b88823176e023c6008e8b0b7a02b41478bf90fbe464454e4903a20a240c3599225188f27f453291bf10e917d62f585e90be92eae15e872a8beb3a6c93344bf86c60d0210cc5f5093612fc5d58a6f04323afc50a83a5188d32b610286db0c95311e24d8125229215d44e985a30b4a263409e856f0336030c8088f97121a34241eb833506760c945acca0120962d646a545f59d7e311c10c81250936168c2d2912b21c610442a5858b0bea41041b1906105e24782623c49b097e3afc50a8a0105ca2eac1e78a6f074a049451389b3127a086429e85a30b4a04f42de85bf188e3cbc87184e30886336484b854b012a14142c5811923f605746568073152e0074056827d0e561ec414e82df0f9227ac88580d906963ee418983d71026208482551fb8936049425f8a27043216946238f2f0b46054473290409d7f12fc24d82190b4a056475f8691224f1c147c24bab84321df45d548c787da231a87cc2df03fe0942463c2f91f0a3aa438387050b9f056445444bf843204942d185a5131a231c2e7856f0186066c69e8f97097e3e148dc8e650821224e02981308b9f173c24d82190b46224c87184110a96162c87c8c870c7e418287cc5cf112608642d1841119b21414271841d212e47742d2813d213e0f5c82c8e650e7a12fc4c481510e5601cc16982df1b0e1d0446a88df10461e84708908313e20e942005083a4061d3c2004e11a3f6280a449c5cf0432475c4494ad7a3f6384443a48938936477409285cf112608642d184a7248e1de4373866d15ad173e10c85a50b46054c8418411209e43e454b85cea10708642d188c70b4a05648938153156e126c8959083152e153c2a48b5f0c9637c4097873b223e481c1a15083843216940ac812521063e12912c66d2485420e382922495e707ec039875b05461912463c2190b46025c66c80931d7e46e210cc5eb0bd21794092849b04321a445798f2f1fc6110c225852721062a5c0a88e65118d2bce6238a268433049424d8af323ba1794931889321c63f8c221844b0bd617a410c9267910e499633988be843317a429390830d662a5c3208151011e08640ba82f50651086691391bf0e820d246c3821905ba0922841c7070e560b6c03981511cce420c0474893a256153c2a490910b1603a40708b5f0c3a187c43491c51125498e092923ca4c319b4440525f94ca49763368a5ca47b48f4923525b8cda2982923ca57248719cc510523d8cda19e4511522794ca445e3398a289e5f153c2a4858b01d2038454b8f2f0c85311e531866f14b52bce2f585e915e62b347f18f05188e) (q (ReplayFast.packedGroup 6 0xb8c07b82ab142e0bac1f98ba5068203ec1b189d48b9f24944cd8963146a40245198a09147216843a0835906b6277c63989c68b430e9446a88d3166e208c5db85bf0c7a1af435d8bf90b4220fc2aa82ed05d6173a2d0c7df0e6e14d4618825f216d078e01891d100ce1794137808302661c1c2e281e30a520b6c6f48741069231cc7888a7685b7234c7ff92330c1a16e4481427b91aa27f450882e515924802137c0311e9640ac0188f4b0bca436c09985e500ce1c1c137827b0b420b6c7a048538cda4012389ca330beb19b451845a184f617ac2f48e670d06332475f8b4884df04cc2f285eb0bd209bc6f4874106923ca46398f1084df00c42e280671e96078c2dc80671e9600c42e281e311a62edc7438e1901ee114c0998a650cda29742f485f507de0be4112826f068e023c162843d0b420e6a0f1c9251336258c51a9009146627d451c83b3069e21d447388d511a6237c35e86bb16e22edc3d085bf0f2a1ed45fc87cb101a078c3f3855505d20b9c2e7c45f1539078e39b853518620c4418981e301b206d443841338062179403385cf1faa04cc04187130249126e4698bb722762fbc7ff41338b9e3f5409990290062173c7ea85e521b604cc2e782f307de3f542f280670bd2171491e849b0e820d246f08853174e0e54733808f1dde2f8436c84411d5d214e1628946893714a424d47b794461a7e33c8a568937234c5db849a826700c403381328b9f179403380310b9e020c092869f0e2716e4913469f8e0e17a43be84e905822aea2e7c067006204cc7a5902900623d2c2f285e921b609bc2f287070b9e0b6c6f445cf80623d2c033813311a62edc2e745f584de399a2e7c5e50b8a14a424dc5b921190b6e17c821f1e9104ce51b8125946619cc50d40678e0e04cc01885e50b8a019c7ea812517be3bfc17b827b05b640a41158f8916120d242298741079f234c5db8e8721b50b6e5048a39074a089c1a48f8884f71c1c1f7815b174e2d6c15e8eef0a4a1cac2728f04824b019c7ea80310bd21794389812504f6296c168ce0713c909ee13d82a9946e28d45048a3113be28e41ac83a51a7d049603380310bca0fbc55d822b024a251c1a48363005e2d6c1ce822722ae00c42f283ef157608ac4a3834900ce04941b1802f16b60e7411385e90e2609ee5c49028844f28dc51a8a311a7e28e2033c5e9044e2f7c77f801f04de019c11583f305fa3ee2033cbdf0e0e0b7411091d904f6092c24a83f3214a019c395427b8e0e233c10682d1054a1dbc394426f803e0fbc0ad8301157641240554227806217942f585e9044e1c4c137827b07e62aec8408de921b623544698529166e471c23f8902853719e4503427b946e282451889f51b72277a137c3ef05f208ac65e86231f71099e51b8a35146227d451c834f0d6a407a099c6191c4104961789084818b461c46940698c0e461a033c29b04f5010631081e48063019c01886f9188e010454a8125026646544488f0f0032164424d86911a7a011c589802323ba328c4218037105e0d6c06281b50e82235446f8b370f4201a4789863d0b7e2c8c2de8c0304171e2c1ec88528267019c54a804100621be4623863123ba328c24d86910b4a04f443a88d5104601a47898f1f201901a60338031118e3942020c0312376019a018c5eb0bd217942e2849b024a019c37c803100d2339c6968f371a7a00640208d5b018a2244075857f11ea04ca062c01900823cdc443835b036a1d0446e888f0c02146c24f844924c101a601881250936019c8b186f912f201a4224843b011e039464b90b50a96126406281510b4e1a7c7c18f4114b6298c33889ea818b25f403982db1ae101a64bc8e9b0bca04942a78c590f6e424477f8a84806301a409280c50876112424d85eb0bd2019c6738017003200c4440406980ce01a465541bb8e460af435540698bd6049403380c50876099c0dd91dd00d20f3c105826f0bea4072137c49b024a019c2f580c50876099c8b186f912fa01cc8b68d712142023c2a5873b017a09ba133cf4323524634047420ba2c61c8c16d916d00e6023c8d481bb0be90316034849b0bd617a410580c51956019a062c069093617ac2f480c50417339c31891c51e2503163b791dd00d20f3c2f5812500ce458c37c80c50b9e25f4039916d04ce4284154861b214a082a2fac1511c71173e03380690a9e424407184c52039031639182db22da441403991bd011d01a62f585e90bea019e0348067024a168c2d280c50892336404a85cf21c6246c6369041121a0bc464381d30651246e87185a5024a46542d18cd91d5a00bc286909708922fec7cd8f3b213e0bc4199890e8b9f019c2d18ae5018b01a4092919500ce16942d18c592282373401780c50dfe1c1c38285cf23ae246c5af861f0c3a3cbc8b9491b85e2321c1a3842503b218aa062c0671aba482a034c0c500ce42740344917809a245a034c0c51f02438c8ee81250876112424d80670b46169466c813d012a025c2918ead18ae00bc82c909f07ae2b5c48d80691212235446f8b370f42302c7fe806d1d620544395809105a60b8410d83430692420c6564ffd8892416a034c44916b2152c6c38de911aa237c59b87a1240a1acc3a780691ae12b5e56b8a6e98af04940628f8121c6315a7c0c0c500ce42746aec0671f09312e2b88c4a92131d048ce8909195b) (ReplayFast.packedGroup 6 0x2d1a55fc109157d06de08481b7157f039c0984abb8a8e417a0dccd53087a161a0c9cea919660e5a0bcc179032606e24cecf55133a0e5a54dd09b00e52a562b98e8d15d1141652f8505152719e453845058906141451d8a5f10de2a540f681e703de27bc5498a3b1376260c4a28e030b76366a54ac86f1476120c282881717ae27bc54987371bd614ac52a91691ed628642bd89d718c62b7c1a483ab184e29ca549c54501a616e44eb8c6b14e52a1e1028072950b1b5c5cc499d860247da491c1e1063124865dc82d701a21e2a48dc5fb176524362d58a3892132a741d88bf890a311142a84797834617ca232c79710a214a470c85551912002c23245f38be600c42fc49038a5614a451e48f5949604a451f48cf83ee086c12648c785aa0f6442a46db86ca1b6a462ca550e1f16bc53946db85e2450407683270c821c3c7418a670db60d940768fdb118718fc2a7470f8c321c3c3218645088607f464b88c48e1f1c3c32091408e1f01bc5e984431efe0d9403146db94562e4433b89ee8933142c321809705861264393450b8c86142c398849989322f822e7c7590e2e1d6a2adca9b1f41141651d920d14bd12d62e78a36848b1b344aa8728826734f40438132814b3f741f980a4818b006c00b80191185019e1ce825f070100c603380c5006241d405341c9803646aa0aec42108f1055e408855a818b03140188a372052019c56180c500ce07243488ee3158d0316062806702ae3c64684815d048a2c4c892905686571b6c395424580ce1a8a0aec8cf00ce03140ab8f191a12231c6a384b507ae00c404a81c919821a8c58991c11f76043419a85050e1e127c2d2804f027a4044486815d1d621cac122832b1212235459b8823238e3842351c50d0b4512d604a86a3096a4702467c15700ce449a463c15700ce2b0a387c0310b1a452224dc10b1d85055e03381c9018a1c3c7718d090eee231c38b8115162615ac24d88cf08ce123c2d28fd10c96055c90383468937031403381c90e1e04545898ee3118e00c424d88f508ce16940ab804712463d0247ac713244a4362467cbd9173e190a463c067018a07243878ee324311c3e00b90fc8937019c56340c5818a019c6a3849a8bd718f4862449b80ce07240628031093632142c8901307ea40ba24dc0c500ce46ca16dcabf0e8102967ee87090c420fd4052420b828e0e1a062c031018a082c81542678dfe3e12105c20b0b72099c0628a650e1e0b6c3a0866d189a21d41ac8a5d13aa280c4f68c8723de037c70e42db80ce0314018820b04ce291c2f5870f012a299429488d505b62c6c92e849b118e10a42a280c9190e18fc2d190610a1a141482685891f29231e6438e1d0b4a168c0a884b5152e32c4039449b893647ba387c0c50392328c1fa870f189a21d44ea84bf14051c3e03381c9018a00c41058267148e17ac65183f50eee1de438b852905b62a1c92f864b0c8607f4101861d119208b47e14267841616e413345f58c4a243a133c0c50bd6072403386ff0ef20f5c1fa8ca312e2099c3a088d5104617d430c8c53235e04f470845f58392019c37f877907ea328c79f877907ea486c549426786b60d3c1ac89d5140627b47cd85e5228d082e06285eb0062163c492899b12c628b451c8a351412099c51990090b7a16fc2fa820b06b616861a78359138e27d4154c9df05e20aa2105c3a50e82239c2d086bd04163a4a154c2032232418406f899c84cf00c451c8a09074a072403386ff0ef20f5c1fa87e918ee271c133861921562a4a133c2670552185e7cd8b95020a3e3a2f5c1c900ce3e143829189115109ee101864a818b019c8e981c900ce09ec0628ac7158642ba13dcac715860fd48098fcb002e230a062c5eb00ce2b0c13d860d0062019c0e486170a521c3c7ea9241158e0fd478980c510e91c3e1f68ac68c2f2b1c56183f518ed09ee033803114663d2c294877d1faa490413d8874852f0a5c13b460b84060db419145eb80ce32a225fc2f1021212fa2f4c03f0076182c4b345e58c4a087481945cf944e10c452d41c980ce0722250c3a50c2d126e80885a4810724ec100807280cf00c42f485eb00ce020c8a780a6879f186485640838bd617a4033803118ee48ac03385e90bd6020c4438ce7003234b400b8843105e00dc2f28023006231dc2e288a91e263f5431882e510ea0d3c1cf88d511a6237c9268c3d16e22edc3d083131c323a1c0678461191203f41ec87cf050e3692099c631163a36da041c0670bd24332033c067010604cc8e7426f80763222099c031014e18842f585e92265020e01885e504de436c01885e5026609bc0338e9b01060f3c7ff849b0e8219cc33a834f11ea24844f9449b806217142f280671d3604cc041826f079e3ffc8628529093619b433a85b914ba233c8a1922114050f3e01885c50bca019c74d808307e628cc339866d0cea286c51889df0d8e31cc7c98f83138e27d428d8bf7036a3eca137d1b100cd078e02784a08267019c38786211c41019e2f480310e0e019c05391cf0efe0b2c16087450cd213a42498bda80cf1794018806723a2436a033c0670bca00c41378083026617142c791d103c6173c1e78741118e19d447acc4d0b72233e4f68c7313a9231e6268359139e31cc4f343cf91aa234c46e83cf176e223c7ff8e191b4e48cc58d8b4b0a52183441f85b9016e))) (q (ReplayFast.packedGroup 6 0xbc43fa80631df2049c05e90a917fa447c221864680c718645e9864509d6018a466c27323151bce37983e30ec507d60fa8acb21451276234843b093923262b68b5f0ad122a63228643040a112c03948918c322202443c2a5041122068bc90ac8d3b18842728f0d0d3921a67de866b01220222430c56f0ad611bc2c64091834a3382047c6191e4902360468091011e005a34ec69d0cc121260a685a69087088c3cc482f8e061c0400b47bb8a1e43d47bb8adc8f33188474847858c422b8a39cc5ed0bde11bc8ec80168e670d8c6d746918dfe2e1a318c6d7172116d65f98afb123d11ae3c48e29081a1512099c3f307ea2d6400b40ff809a306c0868c5f033232da062cc69168e088c53e8ad503420d0c23a8fd0810f175c3dd40478ec20aec3b2403787ea005a011cadf0fce204c181839f0622008c92c910e804b278c4838a4a80471ccc518401b89d6152200cc5490a9613ac615401788d63ea400c801b002e011c0118887010e2c22011c0f50d22008c33a8db68047006400d8017008e021c06288810b6a221c5788799026611ac7d4801b0032005c01280f50d221d0446f87a111aa2dc41438823060600c44d2822f006e008c29888a910d2479c1cf8e1f107e0c4c0588784804704cc07a869115e21d0446f87a10032006c00b8849119a1e642358fa9008e34f401180ff112206d47368fb710d23d2c46445b58c32199a099c22f01ea302c34840c58f3211ac7d48031134a08bc07a86910036006400b80c51946309c09988df0f4223545b88b37108620bc01b834f004a0a1c1d98a8f076e16d41888d730f62079c6f3883e818b11ac7d4801b0032005c424877d1ec218c401280f50d220d3c3ac839d0f3200c44d2882f006e3d2c6cb8869018a181c3a088d511be2dc4411883f1bee1e841898311070614e46a581e70e7121262358fa90062269429580f50d221e64117801b0032005c01b8d3d010e22a44348133163a0d3c012839f0e82235446f8b71107e1e848f38313050e21240678ba68f332184651846b1f5200c43cc486188d63ea445480f507ae11ac7d4822f0d2234f400d8019010e005c434834502660d1c1b38025073e21847f64ba78f0a221a259c5310bae36ac2aa841509652bc6117813292a30d3c0b648bf993e19a2235c0f50d22309c4698b150eba22fc23588d3162a2542565c295049525463af8ba6917f34f404390b9186e1d92235c0f50d2211ac6528c2688d7006c00c80170b8a173423548498c06006400d8017008e021c33346e3923e175c65d40f5802e006400d86e32086008c69e808715e218c42f980f5178200c48a780251ece03144d28887117e183429885c71e8903d661f8891036a005c00c801b0dc6410c0118d3d010e2bc4318834d1f5203d41b48951109223244308c4692a303d41b48fa9187e22440da8d3d010e2bc4318834d0036006400b87810e86328c56580231093001443482f9068e0f5c5c68dd11f6d1b8e00d8019002e2334371878124551b8e00c801b002e23343718d3d010e011c42489510e76411c623c3471d760fda424c0a7134a006400d801710911b8e69e808715e218c461f88910036006400b8031229e1dfc7948025134a221c434852b0b660e7c46486e310261f9c3068d97018930fe00d8019002e0dac07a80310efe26946e288498b56233207ac01b0032005c42482f901e9309e3a0835918170d3c0994bdf8a66184c41f4ba78036006400b8765171a1714235c46b00452db61788f2495b713a456d82a096bf159c0d190ac92eb45e44ba90ac86e30dc41788c791b5e065c6f64b4985e23e6c7d69192865b0ccc196882316e20f5c600839f05ca07841c0831304a6032482f862503bd2d1e53e8475044618648198c691e16448c17d8cfb1ace4792589c4430a9d2ba64d1803113752b6e293807105c125a60e48031037124be79e8d3c91eb419c47c88f711fe1f643d787a121a223d456d89cd13ca2cc450748f593aa27b461f8a28808b0d940db896911ea24bc0229211190d26067a68a46808b0d940db896911ea24bc5d885731caa0bc408b8e6b06861c04114804508e6259247ac36512d239544748051176215cc6138c2305e206dc7cf919304463de405a90f91c5e0f5c0d086211f1e03dc06183f704ee3e9482883990cd235f41ce84531302356447a87651add23d647c88f717762cdc31a88f49303291c79c8afb0ab925a61b28c2718460bc45d881b7123625a44c091931ef22ba40618f8e9303246c8b482f106ca2ec486e812706862d1c4c0822b033a0fda4c0c91b22d20bc41b28343168e08ac67585a492d30d94613891b22d2308c1788bb1036e47a4574898112d2158c2f38b6d068526061b282f1184e246c8b4923892d30bc41b2898119d633345a38229241e007c4b44ae99ef216942d385630a1e1e5a572c5cd171a2bec7434adf9bd600c456bcadf120628b2564ca0f142e18d450941c99aaa29ca0dcca4b14a61ad452741b7836e0d946f041b78c322b2400f8ad717620d941789193037232746de8ddb08ea106c239822b0b0e014c32181c9036e2a5a0dccb9315921c5c0dc4adf9206340a56bcac90c3233244dc844322c92b2630c8c9722452afe04b82e0879f327438083ce8373186432187030e022e44664843d0882006c029807317620d941789199157e06e44688115034a) (q (ReplayFast.packedGroup 6 0x88c55b8ceb1dc522ee45d8b8695c3029c5708b75041b0da46328ff100a23a641068be2973b0da41118e9917c61db4106c29d04192dd60118ae100621c3490b85b92462282257cc73b19f92b8602280a69583088c3344a7588ea25924a1c17b05460c841e649098c3a32f2439c3f1002d203e011891a8f771eec7be89c08f770d341ab89d88f0317b456045d58b92344a10ec21d15f1160e2568f4e836318840d88709197e06943dd85f28aef0b94407450b93ba27845f789e6821f241c5ba8e6e80473bb43c08c210d923aec7b08759073a38543a387450692242428585770b06008c3ae915f15c2043c4fb80051415043e3ae800713e2401c5048d571326256c48e89c30b9a364406980f901f60c64409881b162a2edc3f38ad110e6011c74382e708d62a22011ce150f023d843a38c210e8a142c2c1857712120d2475d86df0d923bb40118031155e0b840878cdf14ea31ec3388bc31499008e5028a5f14da286430380228a1724243c087450e8e3854285836b0b0e3bb42ea91128a1724243c087451c2a3d8475d8eed0eba250c2bd8b9d243e19f42854b9d9de2286a4a1c7810e8e0dac4a14ae19526181c0028a1292871e0448485870e8924263c087450e8e0d2470a8c21127e1d641ce8f611d76058c3648eed230a15cc2be85811212250c867907f1566482483c83dd07c227c44c9895b123a276c4e18ae1106a23e449388e10b5a3b546fe4ab387ba2832484ce150f021d1c61087590e8a15f41a48cd50dbe1b243598eed1566242452f4ab3973a2acc4f78909955e0b844848adb0dfe2c82559cf61156619f44f94ab39d762d740f68759073a332c5598bec973b180c66f860714da2abc37f8b9d19512fb60f68c250c712e768bc8ada92871d746be89430ec92b8640b81ed19962d724dfcb8d13c1250e1a488ff0f422b844a189bf16bb276c33e8a06937f485433e8e6f137d250e4a18a0e95c33d444f840c7818e0232549cb5d13f52a363ba81a50ee52a1e00b85f30e0e2b4a53ac9fb141e008e17280229213350c561481594320b94502410f955e1bfc6548815002e06943ba4043821e010a285c9d913b626fc90e89de892f142c24b8644917715dc2378a8d0a2e2322410cdc3025120664f486b513c9185622186488bf3005475c89090631166e2eb8d808a0b27dc6cc85cd00622812281c61b16d91266010861f15c1125e24c829d05c10bde170872a85eb0bd417b808c81cf039c1b18324892322ec3624301891a3fba13ccb270be5092e2298a7c83eb145c2f941df8b922dfa0abca870645030e180808c817b297c421822314da181c2828a7515262814082834906d2077c1a380f703ea3e3c089810f018629247d2866908a602f450c82e502ae14c452a85a50a2617e205ec2230a0a29d40ef834710862a4c082834906d20d9c0fa8f8f021e3e94334845314e2044c52480c3017a189407b88a71d520b74784820d0496125c248854d15be3b4a0faca75068e03dc53886670cc6114c41781150336068c5248ed30a62166a0abc157101d077e2828a75152604141b48a7106ce0d2452f8a05108629b4303822307ae2e743338663206626d489986e719e63e9c0ce8a1905ca0e7c1968c0b0a0630041898bed03c2032451d905f03be09e40fa8051092e12442a4450388a629b430389bb1306251440c8813116620841c1838104be096412e85030b37169452a45038c2a14dc2cd859d0a0604fc26d869298170e7c17283d710061f9c412881307023004189825303c203240ef905e865b0d241964b9d87ae141453a8a93020a0da4538836713ae0d2452f8a05108629b430382230c4a2e7479e8c0b002e0fa450c839f0fd1302e82f83eb033a06940648a190b4a0b941cf8a550626204c8c385310a56292465a8a3a973b141453a8a93020a0da4538824d94be19e45154105844633f47bc81a1192a3e947c786250cd2044c0828b9d1f16014489a820d04992e7611186691e7a005c16e80b504921254624872a9527141453a822306c23e6c7cf804507ae32545388f8f020a02f44eb8325073a1fa2282c2230c4614141b082f1192a3e7a282c2230c46199c2348a2b14be2a4c11186230cc620bc52f866708d22e741f58a19140a28ac4218e1519ca0da43a58a7303921c7431e8be311d601442c08504973b281411186230cce11a45158663105e2adc4eb8a9301b638548004ab786ce3efa3b6c0210c4a3d7a06dc34d023238547b6836914e628ac02883b3036a036c52f876d0cde299a3b6c84317c629b416986351d96102206dcce5036a385453983b30a7a0da43a58b9d02323db402880b514560d3406d8e9904a2093453382d30e460b7c10d84090c96191441a844b0886186c5dd8073011a3adc52a81511fc5036e5398f6d145607e42df85bd036a29cc1d989bb130625146b780db10362dc440b888f106623ac76c8d4b08120f5c158876d14322ddc4d887b918062fe23b6c2f90eda2adc5c28b2720a1036e0f08aed0632286406488c3197902be0908123015e036a5ded0330cce3d7c81c8bbc97a71bec37e801688cf119c54041979476029c6c94195832e06541a34ba785e60e625acc7430ad52d1e1f48ee09613025482e4afb95223de2578cedb072d2b8e1f883ef002d17be2f7801681c7038c0464acb8b221fd655b808c824f346c0c940639bc2) (ReplayFast.packedGroup 6 0x355c21085af037230a40ad82790b49329669f8ca508da11a46a9802f0e9a1e5c2d28d5a9b1717340e44d5382123d748a34ca59a7e1d341968c8917ce362c021862312ca199c37386ff066e03dc684874d0392173465286e30e8206e47b788e91aa5362e5f3874d105e19a44b2822b218e005c6b18d5a9a7f11bc5f38d8b022a34fa6c5cb011ae716e4681432d8d661d34111815f1ae60cb4684811508de02441a3432d865a1bfc3a681c90dce1acc6b9817f092a0da47b7836118b60d9c61f83490e82234c46e84df162a2dac3b1876107ae0f7c2ef8c851a3603dc60c432d8e9a1acc6b9849506c2316c1d983691ede0d240af8223172a189431180430e820d1c46a83eb166e0cb45644d73892a0da41118f3d002e20bc16e87291fae1e0c2f98f64892b088c79e815f19fa3de40d08017105e0b0405a91d9092a1caa6acc74d1ab21d046448d7302123e6c1a78c5a9ae70d6c61f4d5991a62c547fc87608d3f489434f4d578e9a356c6ab83030062001a35aca570d6a29826abc74d1ace07246ac8d091aae06e45f683729acf1d346aec0311ab716bc0dc4d598b9a16e4681874d0b5e06e45ce837706d2395461f8e712195355e2d98bed1a0535563598045000e1dfc7ad86ff20ea2cec39383f50a12453a6a9c031014e01148b483731a8f001c2104d438b9a362c01881c8835b296435d86bd134e24c43a685bf00c22fe443381ad0a3e13cc27a8ccf12d106b64d3896f14b21d3430085af035a06e401881c91daa0ffa69fc82f14ea044a64fc47508ee327a69ec367021a34b657d8f7908ea039268fc5cd0e82137c4698b150ec216fc68f86ed0cf2296268fc74111a62c540238c4f1a37343452c86c11265343635e86b50ac92fd62f08bf49a13290c35a8a3e9a0728d435a8a30997f289435a8a209913322465f89ed06b20d2c7b78a03008a446c673c0a7123532fe644881919ce0d641a58f6f18b6011488d80a7197e28c2673c81919121ad41ac834b1ede316c0228ccd223628d2666c53d014e32fe2d981b89913322440c8357187d316e62d89fa991327b41ab89d4987f274435a89cc9717148c393492b92561d025a4cb49033600725a4d0c70336007a548c0b3052525e664a833e8bbb17741f08764841b2d2410648f586d203120d8cb8b036122063108c3e8e47068408b44e592f20232210c023142e16bc5068723008a32fc50484210ae6227476082c71cfe38cc115879921c5108665f8a090e46008c50b85af141a00c450c80450842008c50b85af141a32fc5048723008a27c430186190c42283c5ce8a130d6a40f45478c8911d615f444c8549085218e2210c0230e7a33340728ce700da220427284a7083a1084321854f0a922a4433080c901d215f437388f499cf435c20e8ce18a9e15242c0813a89cb1cf40728ff11102107421084e51522379437248819cc2469c2d1841b1101333661f8591098a45e473085f2998307341034cbf8a7a008c8624cb78ba6425264fc113022a3d72079c57b01e51c8e3918c9e994703dc2af47238e46276c5088ca30cee281a659c1131529328e7418ca28e47328c5088f6b06d23db467289a10ae6281c0288a0b08b6495c50c85cd19661cec07284430c861b1c5098d1311f222843918d0d16d132ce2b98a0b143217345088a0708b6328c5e58b8514252f2e68988f9177622842ae8bcb16d132c65b691ef1bc232ae30e808c9947284464f8a0f194615f49164c7598ea0c62651cf6b141e40545084c9f814e283450485b30046285a64bd11b014d322650b8619141e188450986b516ba32244f88a8f11d62d9443a8a15173a16bc5064c89940e186450780450cf228525aec61916ba283a642c22302be0d1a280c50105661ee263fc2f5065110de21b8d1f0a3d226e2e2856711361d8263dc36701ff15e407f4c7985d2033c18a4c778c461894854414980860524063430f9b1e0c3a079c2c701e517ae3a685ea98db1d348e34c6b81ca3ee2436c5cd10d91c26072909285870bd490740418e1201020ddc2c30375318617d8c7e98bf05547f540e785e2039a3c2c6f70f092d1e17c8b468e670bc439942fd8e1231820afcfc701cb0bec0af408d81ca02320a7c14f011905260a4808c82ab055404641138226023206ec0dd01190386070808c81bf037c046415b82b60232060c0c1011902fe05f808c82bf0bf404640ad815a023200fc01f02bd007600e815e822f007408b4c598b5e280a124c1f904912a0e0268a8298af294c2e38a46989306d44ea4c47992e25b40464c37986e30fe73b8e69011925664ac8c15011905460a8808c986f131422191a6979314a45e48740984f030c5c249238a522b42061c2ff01851c2e3ad864b073a248a0f2c0170e160792612c4d91df50dc639d834303b23be2079c10d06d6014c911837101e52b56075906090d3043454a42c786d615ec60d8a8108ee2b540d288690e760b1a56ac959184921a62bd8a8108ee306c0d282c715aa0bec17e8868984b3ef42b38cfa984306948994c0b8a92152c7f1844518552fb62b98f6a978706cc3004b9d808a0dcc5bac9a115f33dac2be80510ae62e72570c82f0cd11c3650281c9151d0dce57083731d0a2b841b980a700621c345e18bed16ea2e541fb8af897db025c11086630cd2188c914847897872b8405380310e1a1c0c4178b758062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2064193489181b2002491d471b960211bc25183370e3619a2323cde50c8e190c0e687170cc521ce1788c3490332c4c17a47778eee07ec07683cb0a9e19042218c7e8eef20643bb8b4d105b187c65548198a9e1dde225915a87f30bcc5d481fb0dc203b482a88c30e79042e1fc8579021622442b446b5800e45a421046a38c4241b2335c2cf20d117b65468a77002d12764e580d3145d0fd6311811286631c14048c8730eed00063a68331197e11cc7b78001187630fa000c1190bda340c0008331197e1d342398f6f0b5e227476081b90afa2ec48d140018e9a11cc7b785ed1a0619ac0da8331197e3d9c0e480911a1212747b688190002146c5bf867114b100063a684731ede0cc465f85ed1a063db42be8119009e00042518eab0b5e0fd40dc466b8e9a11cc7b783311b6632fa32fc0a70bf517b63a684731ede000466645d98a62176407d855888e71d3445f80910cbe234c58a889708e61e742f785ec8cbf35cc1988cbf0e820d6c1a78c3f232a316a198c74d09060004198869f1edd17be1f08d2e8bdb16fc68d45e587c220b22efc3631d650cc63a68d5b0bbe342400080a71d82177c68484830002029c2b9874b152a1d340188f6b17620cc419a8007084232f420f8f01022635240ee83948bbf1d346ad874d0bca177c62d836505e2024422d803103922f2c3378a588bcb17342e389688bbf02443378a590bbe0da422d85530e9a355c6b38d430842072417c8bca8bbf120c0008b20893b1d343bf8d8a88f3067c657432d8bda17ba048c6b500030244684874d1ace072400080b919120cb468f8f6e88e71afc35d8a5887eb144c351432d8172359c0228d4707ea0cb40008483012202e48ef847917f619a46aa822b08422bfc00b43f581721d3419683f517f625946aa84211ab6056c6b143f5808a02e43a68d6708e6144c28680070b5e10840dc85a91852056a05ccd6701223424196800109061acc5ca8ac10e76188c67a8479017201141b4810481230fd4048847501ca12744a48c9f068d1276048847501ca0fd408a83470cba12740228c5b1aae14ce65e8420893b1d347b7809108ea03941fa8115068e088c29943f581221d3423b85e5002e0fd41f5832d0002120c2ef822315b612743c145df81221d3423b85e5002e0fd40e4819d07d6069408a83d708ea03941a183490b4a06e42e485de8bcb024423a80e5065a1acc3a6822b07e60b042f28c9f0e520d0c5ac87828bcb02443a683f303920fa411583d708ea03942e2856706860d242efc74d16ae3dbc24ec0450842355c62d4091865a19a4359832d0bbe17942b6856f01221d3411580891fa61424393849d0f0517965fd8113067a188c33545df865a2b045fd800109061acc3a685df1ede011462d8a750cc219a46ab80e5022637045ae822b0ada34943a187288bbf0cb456085338bbe000219cc73b06710cce11591011cbd0cb63a683331ede20bc1968d09022a00042998c5b1f36177e33f88188a671d341998f6f0dfe0724417832d1a120454373834f0b5e1d040dc88d316562c5423a865f0ec6039460b449d8b7215cc681432d865a0cce0228c5b0e9a1c0c4178d5708420be41f585af0372056461488a6865b1d3437f81c90aa620bc37380011ede19e46ac40b98e9a3dbc05c8701012e07243a088d3162a313c1968b952066198440c822908e6177c0728332865b1d347b780b90e82237c3d088d3176e2c5416980970e761894311832d10320ccc2ef432d8c46189439d87010e9a088c3348513065a03dc863891f0a650cb61118f9b068e316c1eb8edc81731c043a68c8906b60d3c2f28b95187e316c31191471f3500063598cbf00021c045c580b906590cce170829f052a34941cc83d702b62fcc0dc432d8e9a22fc3a6875d0f0502e60008cbf0a4611b41968c3b009e16e4251857d1a05000665f8ca51a7e3424196874d0002188c2348965215a1b9c37f81c9017201142e6800707fe108447e82f907d6223c1a0836b187e16e40da8d030c0215f428d849c81731d3423489650dfe07247b78d3f1a121b9c1968c891a75000665f8001017220bc89c8016817302e461f874d0666316c69c8d531ede2b245fb4d539aae108269ccbe715ff0fac62f433397ce1d341968c89008a3dbc57f874111a62c541998c5f159305fc69f8d090e9a0cb464488190bbe22fe6ae81c88bbf235459b84df0e9e237c3d088d3162a1d345648d8107ba177c1db840105aa346a199c3d707ea0ccc45f81c895ff1d340228f6f01ca329469f8d09065a32241a083d7034a0fd40ce81c91e4614ce2d281b881732f9c072832d0172037c8d640b9994a02e45f380e50e9a316c2998341068e0dac1158f6f002e1d3443a88d5166e16bc63681b901c240dc06345339a7e3424196874d07ae435413c83f503922e3400388f7166e2b2213cc82f011219a205cc0e5017234e41a040b997ce039405c8347045606b662f801681730ccc1f58ae08003039465f8453035a329469f8d090e9a0cb46448819187604643a68f6f0e8223544698b71162a2edc66781b9006207242e68b8d179216fc2ae855507ae00ec05c8001031a03f429983410f9e0d8c3e3878918b6036457f41ad88a632fc69f8d090e9a0cb46448819187e09e47b7874111a6237458a8bb7111e333c0dc80310392173433d81ac84f334fc3a6804518b6) (q (ReplayFast.packedGroup 6 0x2dc41d5831702de137c0148ccb0fda036c23988230606082c52d896f14be367c1a982851c9e3614421838714ae02c4308860f0f221e4c3f287cb100205941f1c5b301b1082e59b83ab02de26c426f802908e6208c1728e9f1d3a1e543da87e50f96200444882630b662cdc2e089b110460b942a080cf107e051c0c488c282cb0f8c1f281650415230e89f900d11860592545ce2d227d2a1e4bd893d1515257630d8aa2918b11242a747ed8b5e00c406d8d79069e00c44628b370b7e24b41d589b109be11cc5b88aed051e2fe43ef87b50fda078406d8d7912ba1acc41191911a3238040f948c58062036c5b88b370b5e29444d886331801036e06d88c5166e26c4000882317ae1acc5434869851e3e8c4344a878efe3d9c5e086f90eea0f5c0d2913f04a61ab4358850f1d822a1a06dc0db094235ba5ebc0db0bf5231646280db806212845eb874d200216044eb803101b6018a582d17918412316250874d118a1dfc92b8747178a0d2457ecb7115da078457e83ab05ca0c4c5828bd708e62cdc3a685af13c625ac4e58a4f093a26c42df84df1e6215cc71a8bdf13012f5e2508f6b198a018a488c45b1795230e03f814690fb186c1e744a190462cdc1728a8f07ba1acc89f900d04a6244431680010b722ef42508a33014e181443e8a2e89430f744118b37151e2444316800111860b9425085c50d6644fc1298bbd16e20eac18183771b0223fc3d08be90afa16045eb4be98e96152c1a48d2091872cdc54786b310460f7489f8253122218b40008bbd201a2fa43168b7105ca0c0c1bb80251186437a5f4cbed166e2a3c359882307ba44fc12989110c5a00045de875d06060ddc6be8d8111fe1e845a78f6d17af402c3379214977b188453b4911966e2a3c172882307ba393c26f8473201a05a45b88911160a1ed4576913f0fda07040f98bad845e0012488c30306920d2c2dc891113be39543dd4911966e2a3c35985b9069a0d2441183dd201a05a426f913f05ca393c23983ab0e9a24445d692351caa28c448d8bbd014d244671d894f138e24447b588b917f23914361825f17d21a346188802977b29f46348dad0836368a239c473157b16bc57444738b72266c23989b30142027c5b88b3707560b9454783dd0d6610144188b15157a262c5de80c906260d344d08986977b22745c6899e957b0f7403c807700ea016404f805500ae0eac483834b134e2bb40f08afd1a3224cc8d28b789187181443ec597107d11ce59b887d08e616bc4d1447380b2015403b807900ae01d44618565166e26c4239910500f201dc03a805900aa015c44089bd8cda2de2461c5b9133601e403b807500b2015402b8b71166e0eac17283770b5e268c4d886b31186153c1a7844915da265c0f086450c3219cc5bc48c381920c5c0f086450c96186c871487d8d6626c2434c62f1c4d215e018896a85730bc407782b91b5d212621d813b0a990c9e0ff82f1064e25b4046481d86d206dc65880a68fef036c50247f386ce00ba386d04f159a169a36dcde10c3a037a288c73b05c62af2263c17b10921314063448ba1ce434c1a043e781c215321e7c0e50e790ac60ad85a7233e230a0e4c87d012e244a079c61b1b6a1b3c85386431226111c21e809710fa131a031c02301e6018c741900081e727bc52f8dff004640040798a05004629cc1d989ef0696018c52f81ed0afa0ac453681c90e1a181c4758899102e0d4663a86388563018c6c184690c4203cc822819781861cf2079c04500c60d94474819680c703cc502802314e6444c0db85af14aa0d9405386db0e962a5c03188a90c7e09f6416854e81e72fdc28889d7145603cc5248869004629cc13e8001056109f6011851113ae28ac0798a49079e09f435982b194e627bc1a88303009226ec4c181b507662a3c47588ef11e21f6444787a11db23edc47082b1000e0f9a1e7c869004629cc53689ef0a22275c1a88a2b009203cc52489bb128a260c3f987f7168a2cdc5b5888f106e06d41d98a8f16ba16fc76c8fb711c21aec35e80fb05622a7a13ec869004629cc53689ef0a22275c1a88303145601240798a49137625144c1881d11e2215c33b8a670c3236b45de8d190852110c10881cd03c2122c103823b04fa0a7467a83cf0b7e05fc54782d51379207640e802314e627bc28889d706a22f5c6d68d1903c22bb4668842097af27bc5eb8a2a90d3444c30d830313de28ac3638afd11b219dc53b8a668af71cf417c904487cf0ecc5ae8d4b01f60f9a288cb4f17ed03ce288857b01e628ec16388690a9103ce288853d01e514462888bf780464002288c9ef1456275c02485730a2215b407b811516ba1f5c59b8bd7004629cc1e780451b061c32288c9ef145614445ebc67714cd2d760da835702411446760841b01ca27bc6288bd6898f1aac3578511098d2d661ca83eb07d2005a5a6c0fb01f22a2a595c097012617cc6a24b1382663e7a57fc08d06492b2e39d86250c4602342fa47398e7232d2564ce71179d2ae6311862501192a561f081ab1f6d2a3647c82d70bb616c46ef46a785f225b465e8e691596056c5a385a71ac6005c77986a6841b15cc2fd80a70af6083402286b50bf529de37b86aa841b23d410649698c5a35ac336884314cd230e46180ab12cb16942d3850f002d230e0ac8ab88bb717743dc8ed50bb522fe6f881929033) (ReplayFast.packedGroup 6 0xf443d88a316d225dc363861b0cea254c0e8cb9110ea255a0a5c031130600f401f85cd029621ec5dd88a311f22da44bb8d810d4e10820a5c0311306173401d803f0ab9028e30f861d07cd027e5ed82c1167502760a880c680f30bc41118f9f06c23e6c64a8c77064901de139826b02aa052c25d807280eb02545ac40598046294202bc32d1fb1009e02a802700722a7a02ac09d136608ec15e89a3014e2ba41f2899f00ea01dc02b807900aa01645bc81d11316027c051850316fe0f8c4d783dd13263db417c8997170a19bc2b242bd86aa16bc4db423b813a26cc11d8045131d08ee04e89b303a2262c7b583e5133e0af41aa89b70eba08ec1f1888b07ae1284861899287cb0d540e8898b013a26cc7b589b7013a26cc2b98d8c86ab02741aa43e3813e028c2818d4117190af60e8898b013a26cc4dd8abd136e1dec672410b88de042a141c54f0896110c0088c7e824302cc58f40ff829e01ca050c33f0fe60d1a04ec3e3131e03fc0e8898b0142027404f87410506237446f85c50a062dac3d0899f2496101c15e839d073e0f5c4db899305f20e5c7998df1130e048409180f701a6266c2a7854b0eb61cf42b7848f13110a0e07f828287c70f8c07f83e505e2028404f80a311ba237c44787a10c02492c203839d07ae177c399899b133e16ac23943e383a2262c07f809d013e261c1f1898701fe07444c5809d00f201dc03a8059013e015402b83e511ba2dac09080f71f3626f2281c5c708e7173457443e581fe1d021f1c9a723de03245c1438797020482099c361196103fe1a7898f06b6261c0e8898b01fe26ec1c389ab04463e7c7cd813301de1cb43b68623228d0e1e1a7898f06b6261c1a481d1131619b44d3835396da1b6c8f740ff869e263c03c807700ea016404f80550146015c07f899f0b9a18044448b15070e0d4c5bc438783a2262c3cf8f9e86a7027c05180ff133e17343008889162a0d3c4c7834903a2262c922866d135e140c4d340ff869e263c1ad8987069207444c5807900ee01d402c805500ae03bc1118b790ce603fc4cb420f8b8203920e8c20f136601d403b805700f2015402c81d10cea2de2107c20f08e50af61d9924a854b00c448d420f80ea01dc02b807900aa01640e88b79041e19c42b2420f8e9a01d403b805700f2015402c81d116f2081c33b8996840f3a0c67341d180f201dc03a805900aa015c10789330b020b8c15e8353131e07444d98023136e0ecc1f2924b070e20d40f088ae83a30d4c4c782bd054a07442a08d19136e1acc1d983e283a30d4c4c782bd0b020b8c0f081d1136e0ecc7b9924a83a30d4c117858103a2081c15182a50e7637943208aa7000e32f44c945c1887615221a9c2f10b010af62c0834b131e0af41a982f1131d1606628858113660a9602b805900ea01dc03c805505491606107805700b201d403b807900aa31444998023136e343401189b7008a0f944c7454180ae01e402c807700aa01d473a82a488e7008c4db43e587660d2c1f1cee924950e1e03c807700ea016402a86b31a3234321aac02313650af602289b2854b19ec2b2423b9376369c2e6820d133d083e10789b30476269c09a867f132e10f4440423b857a083e022820f04761fc44d3423b931e0d544db8799042208ec1d98b45106e0d2c925423b83da028404e834b0475083e310822f11b20e1c10782a514ed0eae3638bbc870f08bc46c81350c822ef21aac355134e18843678387175236d43678643214e138c8ad4387845e0d544d386210d9e36d446c8a7686ab008c15ec67b136509163558729048a0af4170426394a634a45234189a28e031a0b2c6211d69018e011900100c6059432c806313ae1fdc5d8816580c62fdc2c089d70fee01145fb858113ae018c3fb802314ce29cc2d78a5500c620745fb857d145619bc52f40cb879e02ee38b841b1aa102ce18187ed000e032c11780b3005611cc4118b3707560b942d789b1051e137c3ca88690fca20fc0b280bb001207048c740cb8fda032c06d8a7116e20c0c85d891482cb02cc411913f201a07042cb80ba81972cdc4d884df01660a3c015847310460b941ee913f201a07040b487b51172032c41f8597175a02ea065c28f0c5e1a3436140bb81662cdc4d8828f0756137c239802b0f6a20043d887eb0f2a1f9441182e503e618d413180bb028e01fc0c48a8a81672dc417283ab062e00a4665847310462cdc4d884df02de032c31680b302ca1e546cf87e50f960f941aa883f0d1a0e041c3818901620f8c0a343e58fda036c538897b08e62cdc1d589b109be2dc417283170052032c316816f02ca367c5fc80b30d66332c1a4882307ba0d2c89f900d1b4227ac12f80b114c6022c54e8495018a18642058f5e82cb2dc460082e510462cdc72787ed01b60f7453840b381962dc417283ab062e2cdc0b789b11996036c239882306ee150405981650d7a0a1472783870312165c0a387e30f9203641aa8a69146e294430d8c3682cb02cc2a0816f09be00a43ca87cb0415032e5b882e507560c5c0b780291996032c2a080b302ca082e1a680d882cb2cdc1d589b109be1fb4239882305ca1f143e587df0f2a3a7c1428e4f14be0e1c1f28597028d032e5b882e507560c5c59b816f1362137c0148ccb01b611cc41f816506aa032c4bd8a5b0c1245ba0b2c2e5107e2cdc4d880010d0a))) (q (ReplayFast.packedGroup 6 0xfac45344c782b2169426480c3034a068c2638e608993030c04a8fdf034a3984264806f02b20e6c62f81d51a6e05647f1854f0346069441b831f068920de0ac8fe30a92153c0d181a5015204bc1a247f794de18d452d44c782b20e5c75484bd21e2131c03947f39fea309c62f427384e6466a088c111018d1f7e35e86bb023d1f765228ff30b8e00c452847bd8b3e18242d881da8f73041c2b547b59296047a3d9c321063e09423d8c3b11d891e9e6918a328f2b0f8c08f479386aa047a02ac055150d1e4602a8d9e807300e402a8b4c8bb700e402a85da8f1b015401c8a8c8b07015401c85828a03015401c850088d700e423545f980aa00e42fc478b80aa00e44a844b380aa00e4259478980aa2482232c03900aa11923bdc03900aa2a62137c05504dd1db601c8c308e4700e402a92528deb00e442646db80aa3b7a361c0550f4d07c601c81f0885f00e4217468d80aa00e489e413f8072015409f416d80aa00e40b646598072015476a462f80aa00e4795460f807201546d546098072379a2f4c0391d0100d601c80550069160602a8ba48abf00e4701455780aa3692187c05500720c3a2a0c03900aa2ffa299c0550072371a007c039001d140e01c8790891700e43c4447380721e321f1c03915390eee01c805515110e1e01c80550f790d5602a80390f710bbe01c80550f65021601c805501090b4602a8794857b01543da406180aa01820edc0550f61074602a878a823f01545fc40db80aa00e41dd407d8cde273a03dc03905dd015e5c482d0807f0d0c391833e807b28545058bc9141100ee3118625022100e601d8983007a25cc01c807b12f6036c4a7803f06920d641a7895312ae088c1788ad5163a3f147c481f7002e25c48a3403f807e259c01d8983006225ac298807b12f636fc0ed403f8076260c03d897b00fa00f44b980390aea37ec7c38056807701ec4bd803b12a60d640e8807b12f600fc4b3803b12a600f44b98e130cfe257a01fc07b12f600ec4a983591b7e00fa01dc03d12e600ec63486e701b6253c01c83671962255c03d897b069e18643a088d3162a32441f1403b80f625ec4b7803b0cf2257a05cca8f108602e203ec387129d00ee01e89730446057c01d846d08d201f406d894f06ce122c8a386251929036e03d847280fb00f44b9815f00f625ec7bc834906ce074201dc03d12e6088c03d897b0cce2f9c33486230dce00ec7cd8c8515f6255c1eb83670ec62c5c4a7403b807a25cc021882e807301ec4bd803d12e600e401d896300fa254c15e894f06b61d0446988dd176e2dac2f4811f01b603244ab822323de3e6c4b7811506aa257c4178fd6857b0af403e895312c600f44b988d3176e34f42f4435580f619e44bd42bd80fa254c03d897b007a25cc15e895f0e820d2433c896f0c320d3c5b68956857b01f44a9807b12f61d0401e897300f625ec1a789570217088c7cd8c731e7a434a03ec07b12f601f458782bd00f625ec33d896f0cfe257c4b1803d12e62edc08585e8857b01ec4bd807d03a30af44a7414b905e3e3206dc0390076367203ec07b06b225ea01fc03b007e157409485cd06a901ee0e8814b12ce00e401d803f00f6260c018877f184625ac6e283490a62171c4a7855710fe1f74702407b80aa052c4b3803d12e6008c4bf807d00f600ec480803f0b9a157443b8bbb166e23e42de83ff01b625bc02285bf12ae3a7c3c583b3117a18d437a40db804625fc01e89730c3206dc4ab80db0a650d5642b89828297008c0a5857306a9052e0a58f6b12a5052e0a5896f007a25cc33e895f08de22ec7d6856c840f1894089414b8296081c3a1803d12e618640c784a1919211d41e7420799c607420a5cb3303a100f60a58967040e00f4597895f0cee33944a943e7955e0cb2103c473129e25ec1f3814b12ce31ec103447392f60e1e1ad82bd807200ec0da838684770d9c63042078ce6257a01ec20712f60f9c0a58967007a255c15e896f047625fc250894f23de0324103847312f600e401d811f16d6237462644a1a3de0d846308aef01bd11ce4bd834906b60d644a7895318c247bc06f861d0c610af6103866d12f508ee11d8963057a081c73e42bd806216cc4b5423b840e1d3401e89570296259c11d82bc87cb15c45e842bd840e25ec336896f057a23745b5803d12ae0f941f3c67512a50f9617880390076080c8f78c090192047c4a7423b92f60d6c4a78733204e37ea01ec03d130600c44b5877d04750af61038e52807b1d74103803f007a25ec1a7866d12de1e0c36b874111aa236c5b888a316d225dc30d82bc87c732f44ad42bd8c8a078465e8c0112b5081e103896f0296259c337867112be31744a9420787ca0f8c15e80230eba001c210814b12ce25fc326820d0b72081c4b18ec11c623fd465943e58efe260a1f1c3650296259c15e895318ca19dc4af42bd8296259c5f681d192c6008c2dc897e829707444c182bd0efe052a1aac97f0b72258a0a5c14b12d614c401d803f057a171c2af887f0fba07444c1803919ca254c33b895f24aa2d744a742bd92f6052c4b5823b0cda25bc0e891db130507460a5896b0a6200f401d803f0bae157c43d8811114623745b48977057a25ec33a866d12a625bc30d86c703a10af60a5896b004608ee2d7897e8297052c4bd8031130600fc01d85cd0aba204446e866d12de) (q (ReplayFast.packedGroup 6 0x2ec3fa42c7a2d2246a05dc61923262e5453e80bb01c906de38e81b7058e2754501861909421dcc2b98bd510fd1dce2f68a730ee628e2250c91b0e3a18640c7857309410b1e163871d8e8a28a440e871d13d9207647a83691666339a3a2ce830e8a0d941b485ed0feb001c3c4c91b22d2285a3a2c5ed0e8a30ec4ea8a7311d228e40db8a0312361dce8b4921308411d163a2857d014e2eca3a2ce37014e3a0c48d4707a3de3be22f6c5ed006233142be891a8bdb495c4f68a290bda1c1c38ec67714c91c1e37f907512ee255a2f6c77f0bda1c14383832d239517b63bf87810bd91ad604983f1114d107630e841d0c85199e0ba8b488ccb032c6be877f0d690f3e06780d50f29032e01880630e8a1084065866511160f3c0188c99000d199606587890062018c3a2842107ba19940538ff7120a23dc059850506ca23a433b917e8ccb032c01880630e8a10841e7c045000a1412065c03100c61d1421083dd0d6a0f3c053884304462e743fa86630196199a1e7c3690d6a1d3401880630e8a10841ee83a50b8a26847b68051016a1c7473483cf0e76186c313907d0ee6141487c9141011a0f4c332477393420c0c8a243cf9cd2108401880630b8a1cf41e782f116521314282813d1ac21b9c423471d93423db4028803100c6222c3fa871d1fee241447b8b37016618d43b9471d86d22f8c38e8b948feb222c01880630fea3fdc30c8b9c8feb00c403185c50dd2241447b80b3225a1dce282881d1ff11d1635a803100c645a43a287730f1217145a788e30e860d944638c0b00da21244a78c290fe9253e7fb8e370ce23fe2463c8c70f11238e8b48b4f0ee632f447181d9007d238e2e285a505f200bc0ad86231df11dce8b48cbd098e17144d08b970b4a00bc3c381d91f6a056a3a2c4c70b8a39445e98b410d9a09ac47186ad02b6130c5a380168d6b33943c48b930d6a1d142be8773118f00c4031917f118e00c42e2800708420be439e8ff511df18743fa48c78cfa3fe235acb9319ca17ec01886b48f131e244f0488b94861e262e685c700c600c402c47738b5e01623a5c44901462e62323c367228e0d0a317c3dd1df911e63e8838688db11b429184a2827335d43cb85f3033204e21b7c5c90b8a35fc72b8a2e86630ed460188e6813f1bfc04f82a080b30cc41b7805913c6292c33e8a1f1ece18ba21cc175168d01661b78059084210e400343518ba2174c2de85bf0f25016639f805914a60cc45258479145e0dbc4f1843913f207b41a583b30c8e293c0dc86070c6a23ac33e8899102e335c1a846478662292c1b789e305f219c45568a4c88730114526836f13c60cc43388a4a86df1cfc02c891b06de26844e5436f8c8e27e4022864713f20dbc21c833119b6292a323c11906620c0c3238af91499191e1988a4b06d219bc21cc73f19ae1d2a198c33108721dfc03144398c5e2d3c21c463b8c3e18644a7443988720cc4317863b0c3206dc323874788860f3a31dc62f12fe1d744e581b50872278c1ab8a53149a1d1c4fc83b3000e108417c8c9b149e46941eb87890c3e18ec3dd8e3d0ee51eee46c8df88c77187430f8a970c76038c2a7478992fe10e43a3875d149a001c2108a5313c627e464d8a4f0f121acc54788e5162a491451e8e430ee51e26526843913c62e643b9c677143d1d1e21c8a4d13c61cfc5d8867719ad10e621c862f945e11e64bf85b914a510e621c8a1f12fe294c3ae89a113960da40998b3313f228f46be83b31bba0f5c55982f9170a293c6a68911149910e64bf8a531eda10e2198c73f12f633945e28b93139627e43a287470692278c19880630e7e24b42dc8a2f19ae338c51e8d7d08f22a3c35984970c3219dc5264479876606d42df85bd11d62394477881717762c544478e971d16011c2f78ed90c5e0eea198c023066228f4671891a8663008c529847906620e945e289cb036a1d1c1a48cc50e7e24b46728cf713c627e42dc8afd145e1f5c419888b19ae2ee44708b77118e3b6406882d706aa16f408f43318842440c198877288f311e430c8b05167511e62e2878908420fb43ba8517247e3ca40d184788f1333944f1873f125a008c6628cf714a62f144fc87bb074a1fb44e585b90fae20cc44581b5145e2ddc46388e109b2180466b87890a3a0eea4bfc73f00b125ee02c8a5292ef025c04985f292e744341c349718c32373c322496f970e32d4580870116bd160e12e82590b0525ae66382a092cf29944e7901b13cd258e4278386807f0bec01f495f87360b14453495b81ca044c77c49578efe2b4c56d85090541216642c811e92a7254c2218ec092a73b047328cb292a303941a3494f8c3a451c1b8494b86aa365249dc1f720c524ce17885de924302342a549158c4a188c089873b033a067c1a3865d0add240622180c2884f188c21348c98dba4582461c5c50b92168c528481981d60db41018818917b10d473d8abf0a4d1b6622586d89177287433b8a40866f039419b80c6917301b4195829d1275191e30c864687e7114c64e403787e600da457c9430c9122464f78bcf13b521fe0c7882f1c42005a43dd177140915462bf855090d3461472d485793f2343c506470d82b61c32426c61d0c3e037a264c2f90992005a425c20306c2212a36cc6d90c9520de4a289350dd224e2263c83722a6131a41bc4c70042056404982f90993) (ReplayFast.packedGroup 6 0x3fa10bcfd513f106e60c58788803b05d400e41b1874a239a052c19f0d69009602c8a51004a06c44fc8a530766029450682f903161d0446a8b3718a21f5452541b1814a28341f68f9f13c601645288e090c32085a052c05914a202940128a5303161d0446a8b3706ee1fb44fc863d04ce1dbc0d88c530371099e0128a5300b22944052876b03161d0446a87ed13f20bc459b89771f3e0bda012c0250efa2cea012c0a50b8a0fb401240a580b22944052822313c60d64654805914a22c7c52980a50456088c1338a0d166e1fb44fc82f105ef294c31e891b0d662ab40dc82fb0dfe26e468c8c9d040a331c17b40a584ce283437f8ca91b7a294c525818b074a1e2446a8b370c6a18f452786b3014a10cc28682fc901706340c88e188fff000431e44dd9d72151426e842d023e11cc1748cf88e97186465e45c18b821d2a3b8c3c300f11a5e070808d06e9199e50f805914a219cc526461386c62d440788ee489f70be45ac84d58cce0e6a260c535107d0ad6037844b0a9e04ec6f880c1072d03fe15a84d480ef09c41358077002e12dc26080fe89ab1a5434b861309aa13ec42c84b08abb0164528867f0cea19ec50f8a4d05f6292a15bc6bf03a108d659e892083170164528818b06b2278a0c5c5fb031601645288235143e04cc139c679149508d60c5805914a246541ad89ca83170164528834f13f10606333839482cf0e7c172837700b229441a7855d14aa2acc0b58c911b022d8405884030802060c28087c50e5e23545b8882306260c3c70f81b3036a1ffa058c39f05ca20d4419881710460c4c1c08e1f056e062c058816704e505ae1cf82e5069e23e447b88ff102e208c3d08c0106260e0470f8403050e100411a816b055a0604405472f80b221d4528455d86ee0164528834f0aba17143a088d501662154529455d80b229441a78741141a235446980b3162a294c6c08a55004b28343be805914a224b45578855065a28f43978b3b0eea293437c870503ea293c3cb81990c1a3f544fc82e5069e0e7c43a8ec911aa237446f855d145e2dc444787a108b611846008313143e03240b78771139615fc48b8bd100491dc60da8e6d051a13641ec842e8e5f1df43978f6113f11cbe42a80370a121dc41eb805914a21df4506834f073e21d446f87a108020b4c3974855958e2b0c01b455d91aa2dc402c8a51180207841a782e5073e0c4c46f87a116ee1fb452988d3176e208c51e88551c9a15542ae8ad710d21dd41eb80371a960e04277825d04dd21a602c8a510dfe2934339866d143e292c4348e3c90ab0164528877d14a621d43f688d48e7f0fb439f481d836a272a3eac635149e1ee602c8a510cf619b44f1884314991e2602c874114a11e06533803114990bee30c82fb02be1cf23b9c5c51e5a35f217dc6190892314417882fb1bc91d5e19e8c948e9715242a5844501c601ca158c0c3056119261418547105a1922288c9010a211d161788aac8d5b15fc3a543ef889630b21c5c3f107de005c38286c91586143c356838b0ead1cfe38281f50f2e067c17c8b2716aa0d1a38ecca90dfe2cec5608513006d1c6e1a48b6d22a112664268fda820f1c6c531873f0e3a1d044698b15165a293429e8d810b8a3fdc86c86d7020e235c2bc861f0c3a1ee2083c4990b4610744c681070add1c6e88d8a330b721c6a39fd0c10e8a299439f8a63223634d239fd0c107ae1ccc3a28a6506c608dc39f85b914661e3c225857f22551d161b182370dc22ea238ec7450e3a3ffa3a2c71d1466337438e80a714c60d644f38631109a47ba38ec8192236279c1ac8a628e37008c532470b810a2032378c54f01921c2a2facb4f014d17b645f854a88db0ba40a2445d840238f20d5c1ab07c246921b9c47310b90576855815c862b189431180df0be902466698781065a024211cc6f1047109ce0a387e1077505de0bb81bc835b008c013c1ad062a275491a85ed14e6009c1398045140600143c44315804e09cc022871c84e7009c673426382aa0e5a11cc5dd008e0eea0dbc21b04e506b60d68027123506b65148027036e29741b9867d13d9009e0138a65036e29740d6857d207506b60db8a5d004e29947b5867113d9009e5a789d5036e29742f68a730ee627b4027867d145215f423688e91b6631241a483650e36280c83b8ffb1d1e009a087c659023d009e33e8a470e8a043c50b82f91282048c08e823901ee009c26c888d1112205c5dd8b15062a00545c680470e6e0f5c568855519f60d1c01c84530456102c6c181ac804f291c3a2811d01f603e407b8123021e285c4a0802711f223f447f88171776223c3d0831506323ae442a873707620f7c677842e804f0be45238941171a011c1eb84f5068e1804115888d002e205c5dd84c706323ae42fc82630762117401347458faa1f6458a888d189e011c3a24773969e06dc0228af88e8b180426c84f589ea252a388d099011912860d28088836f06dc5238745145217b45398ffb103a299483884a105f22e145358bcb06d219dc4f644a18e8a06dc40e8a6520e21dcc2f684a113aa291c7fd8a73084241ec6c0886d11fe03dc3d0871102660d941788de11df1207625085ed036e27547fd8a730c3232f4210907b1b0223fc3d080450e211fd60a780c68ee706dc25089d50e8a161c5d8871d94061dcc48d44a18bda2f145a78ce7008a)))) (q (q (ReplayFast.packedGroup 6 0x112c320915a831707443ed41678ae2152a067c32d1f0900960128a4f02ce1ee452540598c42210c38f914b05c21ca2012c18b13f2033c529805914a20094496816d87660d3c3a088e70b7e16f44698b650d7a2c540b681d10bde0f7c3c4416782ce326c506436f8d8e186c5cc82678d522df439342378c52307a10ac58105d21302067c05914a2033c526866d00b22944012818b13f21cbc4698b150bde033c52688970f3a0e1c3f783bb10820d543d288dd16d6236c45188d50f5e0d3c0b38a0d0eba292c11b85c51afa099c3b183d705f2326c527860d06de272c0da8675042a2da43398453143e012c8928a85093a048a10ac215038a0034606436f80b22944799867513c5099e0128a4b019e29340b38a0d0dd2326c5274237819e29340c589f90e5e234c58a8167141a00943b287611a260f5c3738a4f05f239e4364861b0d562ac403b83970da23d52067c167141a033c3a58a4a819f00943ae836f1afa28f411b83df00b229440c589f90e5e234c58a85ef11aa2dc458d834f125a099c6eb890312463a741aa838709ba1f4406780d301f9099e012805914a2062c4fc872f11a62c543ae836f1afa1d840b38a0d046e0be41eb85ef11ba223c3a68a2f197a2ab43128623149e099c3768863110619e450f83a109a219ec4ce89e3218e32121d0c51f1786170a1b7c23702ce283417c83d700b229441b789cb1e66278c6288e0886df154c012823707be062c4fc872f11a62c542f788dd111e2dac46a8b71125a06d45b983bb070e1f441a8818b13f21cbc46a8b7111ba2dac01288d3162a17bc11b855307be223c0da8b73070e1f441b7835511060f5c0b38a0d0e9a0cdc2e284d90b850dbe1d88c191e6204021a8cc2f0aae04041d78f30866f0be465e8aad0c4a188c62f81131f320d1a11bc025031627e439788d3162a17bc46f87a102ce28345c687650ec62d8451e85c50512272c19b82371f5a32f219bc05914a224b41398a2e8513043417c8c1b0ade11d47d58daf068e33ec097833702aa2522139c34f036a352c20383af0566150211bc05914a232d42b78a1f08ea030c628827283170164528818b13960d6c587818b139606d402c8a5106b600944968b150bde08dc1ef828914a61d0446e88df111e1e845b9833106aa0d442df84d9023d0a260128b15046e0f5c0c58167141a2d441d087610dce0dbc01783d702ce28345a8830310ae0f0c0c582f305120d1c1b081d7058a08b41da80f1157232f21dacb511dca442463382770c3201dc558436f846e0f5c0b38a0d16a20c0c42b83c3004a062c179828906c20dbc7728c6718a22e145268d13149d0dbe1e182f301e2359404a8d37022a32f41b7856f15722f621d0cb15046e0f5c0b38a0d16a20c0c42b83c3004a062c179875d0b8a35f414483610742184c77280ed1aca0dbc65e8b49012a24548f143a193c601645288c6718a238021b7c0f118963592144c325068203c40cd8d64846f00942f7818b1396059c3b28763051208dc5294289836a0164528835b004a24b43a08e9311be0ed43d0840705660d4211bc1b500b229441ad83030e9a1d0446f87a1080e100c280828910560ef20c5c167141a0d8c0c5823707de0e8448d418b8316278c02c8e0914a1062e1b1811902ce2834179802500b229441d08a5303161d044698b15123614f48ca836f0eca0f5c67e866687430d8c0b38f7b1419085e1e18ba082cf0164528816713f2085c52983a106920d641ad89e313960ff430582f120c61c1c24c91188e0f01645288a4b0cda19e466a8a4d092a287a305c05914a2059c4fc80e700de080c525866d0cf2293450f893f09290ff602c8a5102ce27e4178860b149619b403c8a4c81cf0bc400880e7153509fe1ee85e907fa1f840e8827f1c8d055e1b182f10022039c0ab463f8452243c59c80de87430164528802507ba2d5c02c8a510aba0e8c1d0816713f20f743ae892d0b8a35f42e985d10bfa1d0446988dd11be2c545b587a11922101c159850107761f144028557145e1f0c4e580af0c7e292c3368a4d196a19e450f463f9c86472450f455d87ba2c447498d80842f00941ee805914a2062c0dcc3a51d262d5a012c02513f2085c52581b9123615744168c868abb06e401289f9042e292c48d91ef0aba278a30ac82d0c7e43ba286c44b04f9104e30f8619109a451c1b1870687e306bc4058402842f0164528876f0cda29320dcca55004a085a048c75b073a104a012c02514a6295404881b88717187430a437392ee47aa0f2c373096102463428167141a0fb43be8ac701221cfc3ba41b9804a294c0b38a0d14aa293c37c877d07161dd2012ca550faa00940dc80590ce62942012ca55004a29320dcca4f0e9a059c5068303143e06e446a8b37151e1acc37c850d149a188400182fd0e3e079433083f108d23c346a4876a8a1b17ec5278a1f0372235459b8a8f0d6614323f6c2e908e5143602c8a510cda14323eac1b9076629540128a4d0faa292c2fd805914a20d3c49688d511be2cdc3d08a8f0b7e16f435986bd057a20343398675143e21c4356881c8fab01643368a508f131e242e883ba8f1323544698b37162a036c3b0476f804a29523b5cd1101860e5c1ca815504e2269235ac57f0b8114364c28a4a88ef152448d443388ee2b8217bc9ad1f0a09c41964267949e19643b040ff8576) (q (ReplayFast.packedGroup 6 0x3dc0188129004904ae01180311af1045e01182f900620fb438c8947069203dc2e2832d1af200c4012874111a62edc6c48980814b008c1f682f90062009453780a5035a3e14095801d04da07541968347128e291c08b80f706c60d9c0948bf11bd104ae1f682f902560d1c4af82f907da04ac1a381ad1f0a02940188239058a0e540ba801f017e0be47cb83ed068e08ac04b897704aa11ec1f282a484ab008c17c83ed06820a946388cbd06ea18542a7423985f20fb409581ad1f0a029400b85130a1208e41ca8175193a2a5c12a4239835a3e1405280170a12144c17c83ed025634c464e825482570fb417c8031054e008c07b81ad1f0a17140528a6f07da0be4018809709f60b141328947069208e457890c7169201bc265836b148e3c0c6eb812b1c6228e21b5c031004a159c4d4890c847300c41f6809709f609940d68f8504720f54643861d022625da11cc1ad0062025c7c2806f099600c44bb81130ace26a448d41ad814a0fb417c81ad04720dac76b88a686d700c45a4806d02ea33c44d6423987da0be41a38705192506b605283ed05f200c40d6801d872a00741cd41ad814a0b24653419b85d208e2052c3ed0062025404980a50346066c27d8f85239613240e781dd0e2e1912052c3ed05f20d1c0528f85164e067c5aa40a580460be41f6834714de029462f821b19f637bc4f640a58dfe025417c8021014a472c1f68341068e024c116871706ce08fc0d6864b083635da131c0c304c50da6011866d14dd01de35580770d5109561a08347045a090c395421380463cfc537420d84e20fa485241cb989230920d6c02314de08bc4ea835b148e250401880250a62312462b874111a6237446f85b10b5a16ac5db8b6b111e1e842ec855919de333c30080f908a603ec5328bef08be062c28f828d10c62194433835507c61f1c3d58611042609540e5804b05ce02ba07dc6ff158103d6229849f088e3d5a05dc22302be18644bc40a7997a0be404080c702b6055400b83e9068e08ac2fb8ecd0ad5020617c81d91eb20d1a03ec74107f9018e0408146808b0f746ee4027827e15f2011c36b00fa1084022800700c6008c01385b900fa108402280a713ea02cc1ee883311ee39bc71f8d80814f029c0228b7501763392053c0230b060dac05389a100c6011403e802721aa10847b58f6d0ae6199407a891913fa27044f989f710f60f745df845b11ee16bc39b853510da2cdc41180fb0b7e393c1c185bd0f6903d603e849d0841029e1b5804500fa351a022c0450046339c88d80a701ea008c67f8b19041a009a053c0f5014e160403e842106d2018c0d680231632009c2c381330002372a0d6c66503590da667f80f486cb00c401240f58046009c1638023004e011405383690cca160403e842100c6432c1b2896705e223fc3d090d101ea2f2c22d89c516622772053c5f5008a190405345f58c82203a2c0c0450b02160e053880e8b03190401185830f5a16022c1c365166601f421080270efe018c332858300a21604099836521f2233c6e585af0d6600947d0808d0a9e21cc811844e8b07011464b8b4f101d16060228c988afb16b43de44c78d2a160c34943158e760c5224ecd81016623da243c2590e450dae018870686d3008c013865f00fa10842b98cc516660d9400342c78062160214bc45b010d073e0e7829681eb22ec4f040cb81861a940cb407d8e0e1a9c38382c705f2008c065836506d601f445f8fe10e0e008c17c82c70e7a032c1b5836500fa22fc44e8153005e0d1c0ec849d02b501f606583650e0e0da407a836b00fa0be4163873d098e0fa400b8d6302a637c42a5849d0a9e1d0c227898900e2139c21a436981ea1c1c17c82c70e7a18644a983690c3a187c0ad88a712ee23ba1b4c707058e0be439e861d0c3e056c26383e912c903d638380cb058e0d941b5857d181601b407a80a90a9503d6065836506d60b1c2be8707181601b442482f9098e056c07a8ea881970b1c474870705f21cf403e80cb0c3e186430e837121521c342a782c681971c1c17c82c70e7a131c06586250c46056c1b480f587d2358c07a436985f2439c45340cb964201f62fa83d7058e3db41b48707166600c403182f9098e2e5c5a7872f1ef22d4c44488950e7a1e1c0ec8023004e032c27786030b1e14f46b1815302b60e3430e849d00022e840f0876b00fa1dbc51f407d890e01f23b7ca5712222962243c639090e30123b5d0311442289489784d30c711cbe0178d628beb403c1b4870705f20b1c39e84c7218630541a088a702b6108c83785f5005d0a9e4538b4900da05d4153471983aa13540eb47078b0206b2333c2f912da2d04089464186ca23a2305c519002d16062d78024810f021c5f944dda1d628ca260c14f07310b1e01182c6895306bc1f08402893b1cf420f8ce08933108450a4283905a0a0a1fec06314e108e625784a90f2900ae3a088d3162a00ac0f781e703da22441fe88d3162a08e43f3860514ce4304596423991be1e844698b1511aa2dc429586090a6e14e4404848b0a061f2c11c8a19073e21c418981b50366036211cc5c9165a1d8411c90c087fb234c58a88d50c5a210c11180bd0b922cb4023876107ae41e437386070dda198c41f873b0c4a188c2988609068e0e1c0898ec714150ef61a78718876b136408f816f07620c4a141c54f0506) (ReplayFast.packedGroup 6 0x3de47e083450e76057c85d83d7033a06944f9867913f629f4229815d010e02762d4802480f70d246c38127233a027406b90bb009a31ec28289f7027203cc03d80cf11a62c545db924513fe1b2406e89f501ea442c25280950df610ec72c8237228d03d62928f5681bb14f42d58e87004a114c2c8845080f724646ec80dd13ea27fc2948d130462374c47c80f7016e2eec03d8e8681e731ec4fb8505009a27c443d83dd11f223f45dd888f0cda27ec6ec89f515ca386422980f709462a0c28d8d0681af013463d813910a902762bf89f5013a2814018c0310b56009204ec57913ee15fc4fa85290a0a246408c84831b0e0d2404e89ff1a2608c46e983a711f223f407b80b710de2eec5b2888f1d0e033c33685bb08be01ec4f882eb09160f8c3e787c501fa035c65b85450b6e10da03dc6d708be0b8c639837700f606fc07986430d06191421e8f550106073c26040f38dae013430e8dc10c8e0fac044852301e902762bc89f70afe27d42828d8718e60d2404e80dd019e16ac4698025176e386407b80f30c52189c15840f385f21b240c2801707d60d0206ec6c90c361a0c7ab409d8d921d742bc89f70afe27d4294850513e221ec1ee88f915ca2eec5b28e19019e03dc32986510c3636d4707868301e607e42ad82e30106037404e41278a2a049c2bf90b2824f086432d80032176049c4f88137179e009210cc65b0a2a467447c8b65019e1b1c35690b2824f196c00190bb1b0e01341a48c7b13ee04e41ff8b8d0dce0f5c093862718b208640124137806204dc43d85c51836141209bc515233a23e45b285b9019e38dc4fa412781ca0d245549147026e0384093465b8cb63164012465b93fe14541ad89c1233a361c01890bb0cb627dc92285b911f227d45b286731bc6033a32dcc7b0c8319cc4f9410584462b046de8b9508461cec082451594060d3c16445078a2a324c38a82cf068d11ee2b7850714f211ea308c10d0bf70d9c1a1458d8e76189411586230b1917d630e861f022517b60da835b0c02164c204458d82260d1a2c5c0ed0399008e0118e4a8b13008c34b458780461f722c2c0231185160e01187f68b03008c43040558046015201ec023007915ce0118e72896b008c25a42278046089a2b6c0231edd14ee01191668a6b008c70544fb8046447226ac0232255132e011904a88ef008c635408b8046022a22ec0230a7510e60118be48843008c2c2437580460dd220fc02313d50dae011893c86d3008c2c442fd804629a217bc0230f050b260118a6e857f008c51342a78046162a152c02314890a56011858c84ef008c51b426d80462802132c02313a5098e0118a6284ab008c52d423f8c422f620d6c023205506062f7804706a904ae023826e819f1d04336834f13f501062a79195089d000e0d6812b03021be411f871f019e1be40c082fd0006188412a4003830208fc38f86f9046e0bf431091b10062000c330804108d22b8c78680c304c6311c6a4425582ba198211fc18105fa1be431086ab006208fc4cc80711e1a360a11fc6210e59089633c8a28830300c43668181044a1a743cc899915b908e607e845f0a061f4a0e6c54b0a9e15c449b418192fa1be40c0897d039a1cec31486270d42053c62a41cd839a08960d6812ba36204ac01880250b5e497a0eac66d14c907360d686b3236204ac37c8b2b039a2b8c79b8779033e068c17c8b8f10860d041ce834911ce3cfa0e6c6f903990726514867914b906b601191b103a906067c282f708720cb2095c13502561be4363861b0d5200c4489850f1f0904ae30d86f90d8e1aa409580310c8a072409a412b8d8e2572052c367009a04e200ec0a507da0be4018801d012604ac1a38225058a08ac1ca839b187205d400f412b803a025c1f6803109f60b241368f850256044c65e8563083e11da095c01d0062025c1f684fb0592099200ec2f900620fb400e81810256077439e4181914e06b40c0401d803a0be41f683470446029401880250b5e29741b48a6483b3008c0eac0311af229ba00ec2f907da0d1c01881d90472075400e839b033e3e1438b8b0a847302940ec8eb105f20fb41a080311a620e5468a831f1dde3c9c48d41d985f20fb41a3873d03b208b4311865b18be3e1479b850903af349439541178b5e2992052c11705f20fb41a380a503ae26b41628d3104ee01c4036829505f20fb41a3823f010618743f980170e0a3e14284872a814b0be41f68117068e02940ea82c50722229a0e6d1791f09029617c83ed073605d408b8347014a00c454b823904aa0a9411f832d004233ec0e6801d0c9602542b7856b091e11ea152c0a5022e08e40ba8a9705f20fb41a08347012e089416682bf054e1cac32584e7054a149c246856c854f0c743dd42a589ce35c4293425585f20fb41a38255047e0b34132c9771f09095617c83ed068e187c0e68644847f08b437f8c9d1f0a144c5938f368473008c0ba8a9705f20fb41a083471f2e088c1b08367047e192c1ea823904aa11742c585ec84ab00c42fd4239865a15ac7c2856f091e1c145cf411787da0be4018811709aa0e5208bc11707da0be401881ad05923e144bb8909022506b6453827700da2d2208bc3ed05f200c4095826d022d04ae7f4801c822f029408b8f850256045438280168257029417c803107da1c644a3834902561d044698bb71302))) (q (ReplayFast.packedGroup 6 0xc6e2e283fd07ba0bf4131890511fe1e844bb825b0e2a0afc2bf8265036a10142c98b7e833b05ec24c839d027a40446a78383099606741718f1683470ff424c83dd0eb60e74316809b02f6196c2c285490346169409e90111a9e067419c82a5171a23dc47f88230f42132c075831a867315d42b78df108ea1c420d1c50f034620bc2f980170aea158c2b083330456397c560833906862ae41ba41a382f60ff424c83dd0b52068c0d282a5171a23fc3d0831b01d604b40978c1d17c6001a18dc39d04ca0114622826d06920c6c1a0465b81ba421c0124585959a336487085a481370ff43ad839d0a9e152c32080dd004a067c0ba8d4f01361612328c357083d1616012813d0b0a12641ee876511ee23fc62088230f42132c7cd85f1087a191e13283491889190656684e30822425c2d2915b1ae205d460e407f8eb60e743168ba91eaa01fc13284c9057e096c2fb854f0a96104421f80dd004a3b3c0ac815b105e2fea2fbccbd0bbf189431180e0899315fc5b3446d8c5a15d474a8b0d0a92104421f80dd01c2168c1ae8b9f18e10d76312906c80ff0ff403f83d706b9009e17e837b0416098c0138d1286f70be417e82a5248a11b4131435d85f204641ae82a506f611b665e86250c46056c22ac8a712ee16921bdc2fd0c0e098c01192450cde23dc15f87af11921114253854f0d3637c4682435d9d2a0afc105825b8cde098a105ccbd066e18942c686230b46056c264407f84da04641fe8d4b10622c543b280278b8a16142d284e306b90026316856d04ee0bf430886b90d6e1acc013837b00fe00220cdc2f90786177a03fc3fd0b920f7c3b388f70f5e20f447c849905fa0dac2d88ba905a2076c13687e50b62181c03f85951d42066c401407f80fe1a6c12d86090afa11b4401400986f618b42b68277004e126430883fd0b920bf435c86b70c0e0dac3598455095a1d8447c88f7102e1ebc34d85b10eb62ea416882bd073a09b43e5880104c2002417381c10622082c18b445586f609dc01384990c220ff42e4862d0ada0bf435c86b70d6611541318d1311fe1e842cb4599836606bc3c9459786d616c43ad8ba9057a07441ce826d101a0eec1f081af095210141a582d888ab18b42b68027093218441fe82fd0d721adc359845488570be421544cf883e21c41a48cfc88ab17241b585b10eb62ea40e8839d077605fc1f081af105e1d9c1bf883a88572a040868a7b19790dee17e861107fa1bbc01186ed0dce18b42b68277004e126435c86b706d60dec1f086590bed0dee1fe85c90d661d9447f87a117520dac136837b06ff09b41a4834b020a107a1bdc7b103a20eec45684a8804f18441fe86410c220ff41ee862d0ada0bf43598823004e1a3c2cc875b073a0e12013c61107fa0f742e4836b05fa1adc35c84550ece23e43d7883d10460ddc316856d0c0e1acc34d825d04be16c4013857d0eb60744205814106fe0dec1dd8597085613bc00882bf099e232222ac83d1046172437686ef0d161a242d881d1077605042cf8737071110ae35b86b903b60744303838107061a3c12e825f028204fc30483bb085611543e0459787fa12641ee860704da0b9432388230702387c34585971c1d191e1fe84990c8323dc5e746118c5a2f342b645f78b62047a2f8c6250c460bc41b191471ef20b0a18aca4705922f2451c42d584da01ec58f83150be20b541b28003152620fc298847113ed0b561b28c590be209b403d85f711be1e844698bb70c220d943be8f4b16761d644f883e706760f5c1ce82ed13ee276420087e9249a04a416a826e8c2317c41b284ef18b21df401b8b3a8bef1d0413645f184da27f418a8cac87cf1df41f38854892b3d2c00e4315a3b60b1c50141038206005a161c619062902ee17885f106860cfc79e8335034218643118c77002e0b0c19283e9092a02ec36e90228be31894114897881770d8442180bb092a3c8403986e5079601e2110c22115c110ce1118432859703bc1658732864f0d8419345e780e2372203bc23700ed0cee3be871c866b0cd419d42ff8c3a0bfa2c7c58f0bed007e2c7801e899b163c26644cf8b1e133a0b0c58f02c1169e2c785f0804b169c01245a58b4a00922f1d0370049056e0ad802482a30544012414d829a00920a9c153004905660ac8024897312e401245a98bce0092261c4c30049168e2f18024898b131401244bd897a00922c8c2d50f1907260e482c88ab700844b844f78b1e246a1e7c34d15290cee19d8756805300a41e744c181ca191a0a4c0e502910ae61b182b8807313dc01c402d805a1dea252c02d0de9104e80b82a481cf0d8c07342ff85ea104a0dbc2ff036d128e3118fb089430be45ac44518e022e2a21ec619159510de1b088ce87ff0d845b6430186da0d4a158c6ff1b790876241869e843325a41fe41858c4a08720aec619172104e68ce8262826f42ec1fe41279ad60ff2084c41b060103d607b8d88816b088c02680b481e73ccc250861081bb168c012407b869e361c1a4835b138203d44fb80dd01ae03cc4f9804d00f602d60af8f79016a24ba079c0f501e627da07ac35b1382361c1a4810d18f627cc6968673233903ce6c380d70ce627f433c89fb105e31a206ecd87044646743208d870446037206bc0d7233a0d3c320834f01bb0d6c03d89c081af154c1a7835b138204246c383490446) (q (ReplayFast.packedGroup 6 0x35600482c90b0e0a9439b82e304aa1acc18182e5093204ac43188b7055e0ff426f86c501aa071447c88ff10de2eec3d0855509e6147c24285450bfe0c1c60141c5854a17bc5c68761008e0f5c373802309ea31a468c84830ab61eea06ac2e905ca126415783fd01aa161c15285ab196e1d6c7aa81c506172eec47c8b8d07ae0dea0e2c2e905ce1cdc1b585550ab203f43e7848b1d16117c15f8263088e36b206ac2a50e6e22344448bbb162a2b445fa80d482570b9424c8587054a16ec17482c90e6e002417e812b075e0a2c0e283fd055f1df442a873f18f907160e28831055e0f840d78404855f1f3407e86591976193a0e2cb1515a20602095c36b023b137c030c0610921035639b82a50b0e04ac2ac40cd854a002412a82fd06d61acc2df86ad0fbe0afc74583e281270e2c046406398a62bbc4ad40299be2153c2218ff502b5003625380dc8013003439b80630932002417e861107fa18b42b686b90d6e181c1b586b3023a071417382e9012623e447b88ff10de2eec45087af0f420c6c185830701aa034c01484a90802100c16882bd023e099432c87d3100203f4573864f0d360a9425784ab082a03342cc8263055e2da218dc5bb005a1512049c36b0aae024a0e2c6b30c5a15b403181c50931024e3b186ef0125073e5d380ab039d024e2f78b61077501d604981cf00e9047624c83fd05fa07141b582e705d20f841ef85410dda17443b088f70f5e16ec15e811f10020f8c13084ab159d01e61e18d0f16a203c4192832906c2319a006c62d0ada018c24c800905fa18441fe86b90d6e0dac359807904c600342978529054a0c6c1eb83df07c20be42bb8265038a06d424d834d01a61f5c47b811d0f3a11e408045779e66118a18dc2fd0c220ff403c8263120a23e443788170636118e338841e863700240068529054a01e4131831b063f31ec19c431b801218b42b6806309320bf435c86b706d61acc132831b038b2ea4136400d8c220ff403c826300c6002417e86b90c0e200c47c890507fa0bf413180231ba617442e985cd0c0e20fc44f88031162043c1ef83bb070e1fec427831f04c207140068b690cde118a18fc3bb1082181c5678c0d001a10545b4867112e5043e2e4852b1ba501e600485ab021d013e23780c91c260994069826d07863b9403c8c67009e3404250410f80120bf430883fd0d721adc303836b063e0a942c38529100623e462785bb021e1d8218fc62d0ada018c24c86b317520c7c1d4c3d704150c7e004861107fa0bf435c86b704da0c7c41a88f90751126e58d8b7106350ea6136836b0ec62d841c486e70dde166408f837f22a90e262f786590ec50c7e35c86b706d621bc40b818704ca0c6e069834d19f2318c00a811f0c6e157c2a241879c260afc69e867d083d0336144853307d21c0c2c68e2080cf160407b8c2e80c718b400482fd0c220ff42b686b90d6e181c1b586b30936018c2e285c90ba61744033826d07ba0c7c40b81870aae0eec12e88030c0e14bc29680cd00c20b4442f87e5181a051c18d88b4819b14b42978607075203341c081e7104e003c459885f1819061e40b86070dde200c70b852f030d0c7e13682fd06d62094458838907020c7c1d4810e87130bf41b5825d0a810c7e1c4869b027a129c04e418786d60eec02a81d103ce0332033c3fd0ba2174c2e4849b05fa181c1b583dd00ce098c011890511f223dc4018e1710461ebc297818704ba097c02a4187870230341d1885880cf14f4178865e80c71acc17e86b70d7218b42b686110012126c1bb860700ce018c1368187063e133e7cf8f9b04462c2408a866b1eba128c089431f8a7a0ff41ee82f106ee1acc20f84cf04ca0d5c2d5873d2132188c08985810a6608ac1a1875b073a0c7c62280c7106604f448545338b52168c00b433d84560cf46758580899f0bc41b18733059603bc0868ceb0c7d061e1fe82a50a5236ea031c3fd0d721adc303836b0cca018c37686ef099e0a9429488030aee209440885bb1c32074429983bb030e0e22267c3dd166a1942031c66507fa1ae435b860706d60f742d586890a5e14b4267876903ce23e447b881710461ebc066838900c20b4442f87e500c63032344c3fd0c0e383a332c3fd07ba097c34583fd0d721adc30384ce8ca3375448382651a7a107a267c36b1c1e157c2dd811e80cf18b42b682fd0d72184400486b30d6e126c13183fd06d6374c689852f0a5a23dc41183dd0b76047c3ad806707c5126e17e84cf07fa008c172826d05d60bb439b82e3192223e447f886f0f420ff41ee826306ee18b41b585930e7a126c13285bb023e00b43ad83e30a8a0e7420580c9188a18ac49d865089371ccc16583f719d619bc24d82be8b270dac1528ae50b76117c3ca44cf85ca09b417582ed05c614f41fe859311fa23fc44787a10cbe133c2f8873c899f0ff41ee82e504da0ddc171836b04ca16ec0da82bd0c0220343ad851b073a3114202835705a6107c2678f9b161219ac395465f8b8a161c39e909908eb188c23a459387ba360464885ef16c217142c386ef00aa102c39e909908eb17c40898580863720a41c4419d833e0582004c62d0ada09dc30886b300121d6c03f81a3033a153c2a5864101ba00940cf91d4833b0ff424c83dd05fa098c48288f710460e7432d85850a9206742d2850f063615c419cc66f057d) (ReplayFast.packedGroup 6 0xbc4306811d11f2344c0688586823b0bc429a80d1958a018a060c61f19d1026630e8c808053002417e8049005202640608263025623f444788f7104623e4450826505920954359845d01a2126417c86ad057e1d6c7aa844b1bea0a9422d867716d2107c7e482110bf503461ee82c906d61acc3ad839d07060e0414280d109b605a403040d197860472060c0290592002412a86190d66190c2218c40815f0afc1b582a51d1616b409f40a389a2071426b409980120124014809904da0d3426f81b5059209541b586b3060e028c030828f1ee6300a051c26d069a06d408c82fd02c605a43ad80a31eaa112c4dc854f04c637c409d8e5d015203048d283d70736229c1628fcd08ed028e13684991cde0f7441988230995026626f82c904aa0fe424c83dd015e02640b48171207d02661b580990522018204cc3dd04aa0dac0578061188a0a1477a4029801209543ae804905fa0dac359874d0d7a1aec17b874f0b5e16fc0ed811f057a1f243f5880d01a200a413680a304c604cc20f8677057e112413e8b98805304640da875d0e9a0bdc17e8303069a0264064854f0892110c22582bf03560c440f08d1904c646941eb83dd09320394014830b1d5222f20d5c1b510362dc4447883309020f3c6a583df06a902661a681b50626206c5b88b6b1066048c04c887081a314f417e825504ca034413681ab04c6183409588f911ee205c40180b30932465c18b831303c20d2c17c838b03e606fc070815b031106ae13286ad0eba1d3417b8619137234643218e7b08860a7445e8073047a03a45868f5e8257117468940d18d5a0afc3ae874d05ee206405180cd883e19dc13140af86ae04cc20f40a385f60574095404981a20c0c15a853d014609940fc841f06ae03341fe800904aa0bf41b584df035612641ee8233106202bc58a8049120a0afc17d826284670d5c0da8c031646100c1d18060815f06d441a88310fb22c54091838902de1f1405741ab8012095405184df01a20ad413281f9083e0d5c066873705fa0dac35983f905920bdc35e874f0b7e047c0d5826305f604ae68c89b9025506ae1fe81b5234a06ac1ef83550ba20e9c5bf82a50a3a321c15f882d02cd03460048255056a07e420f80cd07fa028c13281b50e6a0bf41b586b304da001c17382e90932137c1198263065a03442e285c900521692196c39d07661d6c164423383f20334003849900121d2c12a40d186ae1ba468991a5035623e447b88ff07be1f6440b87af0f42300c204823301a2076c08f84730ff20d5413084ab0d3508ce091823306310c1e1d783b100c10ad6051826503f2107c1ab81b5001209dc15a826d01a60cb426f8306865b0a3c1488b9b18050c1e2dc836b060d0ad6004825518a6028c13b826503f2107c1ab80cd07fa06d400482fd06d6098c15a91a50522137c2dc8306856b03341fe82770d660f7424c8ba9042f16e416441f9842e07e4116c5b904ed07e600482550d6608b40fc820184062e4430a864a83f3002412a8217045a03343a682f7045e0ff40518265036a1cdc17182fd0d6609b427d82e705d20d3418581f904020cb41ea80731372098c8d283d705690cb635d86bd04ca06d41b581630fbe0af41f1880d081621c4071814f106a031c5dd80f702260a942c3855886170bf41c58e3d1a32191436c82630c3e39ec8d282df05ba0f5c039814f114d085e06680a30012095435982c9042e009e013849905ca09b41018ba10c923e44008402787fa0fe4132826d069a06d417e875b073a3d5422589b90de2098c40991a5162a0f5c2ea8026842f002416480a304ca06d412a836b0d6609dc10b826d05ca0d340698499061607843ad839d1eaa0c642688b71106616ec6018060861709dc1858f568637056c063430b8b56192c322844109c6187c145c15b0049085e051827700120b2406683fd04ca06d412a836b0d6605741018023042e12641ee8c91174223fc1ce80110f421014268828b060f16ec030422d89320b94099826c83b303541b240cd86ca002412a80cd01ab16ac13b40cd83b23d2c24c82e50eee09b2051c00904aa035413b80cd06ca028c11682cd8b5e0b22116c2e3060e0fb439e86190c3a187c8a38341068e0d9c11682cd06e5028e171857518e21f0c6fd810d0a2609b4196803705ca0d1c24c82c5003a26b465e8f550896028a066c00904aa035413b82e3061603342ba810d1fce1cf2185c0d504ee002412a86b30d590336152811901aa09dc1fe845d0e6e002412a82fd057e033410282630e960c1e24c82e504da055e1f78156840b21e492240cd854a046406a827707fa117400482550d660b2417b820504da0b9417382e9019a12642d7830a840b206417f84970f1d04ae10288bc81ab1cd4171800904aa0bf41b586b301aa04ac1fe85b90592137c2d585bb0eb63144131802300c20c1c1eb83dd1e6612640868cbd1cca0d1c30e822d058a056c1cd4307850a0e7448288f711fe208c3d787a10d3623cc2538349004a04f41c28499071a36ba0e2c2531eaa0e52095c5b901aa0f9c16440d581aa00c41fe40d5823216e406a826d00120b242c386b3025623e46c08ba9093104ae1648587054a1cdc3598bbb0ab22ea407b84df0592161c29e825509320f746c0836305fe055c47f85bb0f420b2412a836b00c218c4341828b052210840298ba30809))))) (q (q (q (ReplayFast.packedGroup 6 0x26c17a80f71f3605fa035c26500323f541fe806b010e0e741e1801109323a541ee8c45245e0a92043c06b0eee09542418fd507fa09940da82fd05e20dac3ad86df127e1b740b180ed06520c941b0841f0412319c01081bf039a0a942c3824709323aec2e78721010d091e6c088f911f623f45dd81eb111e1364300811f03161db4677408789422e9c687815307ae13342d38ab5010d01ae17e8fd507fa09940da801900d60e741e1801109321b741ee8c45234a20c41318b15137209545e781a280d701ac153875b127e03b42a5406b8eee0bc43ad86df127e03b42c58329064a00840354051897a196a01fc96d09ca0ca200ccfd5003100be1ad89c48033093c0178297007e3a5402883490032454403782f106161cf414183170dba3d84123893b0a9e10fc0898959018e417c0b0430797a63cd2123c2f10642091c183808d084a13b439287b2852f00bc0379158807f0d2400c824f22a20bc40178297007e0d7c099848300de06f4181853d067d0d7e1788cfd1ef22ae419a433fa2a208bc1ad89cd0cda2cfa17ac3dd0b6900fe153803f04690a5e19f82a70a95093e01782f106922b540758933049e07dc2a7843f228e031c0bc813104821302127c02f01d6046c00c83ef00ad05ce1ac89ee823711142a8402f80320bc41a4801112660c9419180ed00e607fc8a8401982e60bc41a4802f01ee046c56a8933054600640bfccc30685006608d80eb12662b5458682a5079600440cd811902e600bc07b82f1060608bc8ca81f706be153c40f843f0f9a02b406380fd02fe05841b2801882370bc41a4826506ae107c8f6811b002201cc076832482370d2413282f102360c9419f854b07861264127836505ea0a9a08dc06f0236077e49f875a823709941ab841f02e600bc07b82f10692335408d854715ee08d208dc26506ae107c1a483c302e600bc07b8f9b04c6046c1788c871b820d0c10f821b011a25b4211842505fa196c276851b03be0ff401b8d770a421352127c357083e05cc12a83fd07ba0a5c152824f062d0a5e1fe82bf02e600bc07b8357083e3e6c1318297003105ce0ab826506ae107c8f782031c3620b40768d69002100be0b9802f083e0d5c13280eb126615fc4288010805f0d240b98fd507fa47b48ca82f1067e03b40398e95054a00fc046802f0972232219fc3250a9e111400841739faa05ca01fc21b007d05ce12a82f1069205cc152824f0e7a0c5c20f843d06e20d5c0868264862f0bc41a487c300a20c2c1e18011062e153c49d8411087e044c06e8343043e14ca18bc2f11286196c12384b901190c2e1788349064a0b063ad80ed127d093e15f82f106920bd407680eb04ca01441ab841f049e0f0c5d4896106461b541428ea700ea007a127c2f501d609941ab841f05e20d2418b811506160cfc1fb82c1049d0c5e7cd825a861719bc04542478436091c60a430785e2151c21f823512b2086c123c343048e068416083f685eb0bc41a48325078600441e58b0d0a96153c132843f06ae107c49d895902262aec0b080c682e70ff41a48019005f154c17886e30b6a0f5c1ee84990786066c5ad8d0f064a0c8c017817318ce3e6c36a80228033154c1a482f501d609941ab841f01d60a9c26a84110cb600941df801917510bd62a982bf04aa0bc41a483250bce153c1e18011082213ac01280dd033e07d44bb82750136096a0c8c19117b90b3e039854b02f61d6a166c0a1072d0b1621d8426857b170c1688884856b130c06e429d92ea15a2148c60308721aaa142c2f51ec6023213ec73b0c52189c57f425d82a6095c5a1815a84af131431386a8847b189465042338d52452c25e8072842f0264060819683f305342d241f38a6603720edc4bd01b907663738f1c838b054c01241af8a62249c0238bf51da225344b1401d803a285a0d5cf55072d065e0ad85a4821318645ca8c9d1a4a0424395415d808e176a087c61910fd0346072858921c901863ad80099286153a002c00507fa0d94004825523b60b3202ecc71219237ea024c00503b20ff2014c8b90e5608f4660400580120174002826d18a60952002c05d0012095430c82fd009200a4068841f000a1264087827700c214ac0cb88d10b5221fa030c2550c32107c08780610b8a23440cb4061883e018413b410f84ee0a942c3852900c3137c08788130b760dac2dc8a7f00c1043e58a87e70d0e1d82002c00501a31acc0048255005201740ae826d0c3209dc634882f0182190c1118a7d0836039402184c1068e09941eb8cf31baa126202ec02904ee0124004825505fa1acc131802301a2043c02e811d042e05a630680c1027e17142998d1305ba23dc3d781470eb600947aa84a7083a138434d80c30e56094c167839a828f056c3ad861d04ae3d5209fc0c10b4a056c095c41d01b9017624c800904aa012401480d1021e08bc17e82630c1a008c13b836b19220f7447c88f711fe385c40188230f42085c3a6805d073a0e7c70d826c80bb14bc1c0838304ba0a1412f855f08e6201445b87e305b21b14202805d035e051a087c2fd04c6043c13b40d184c600a413b82fd0092002412a80d10932047408782f9197a3fd430e85f502b616942d185330a763f3a08ec2a50b0e43ea068c2fd009200a413b80230012137c20f875d04aa0dac00380d106c6099464883dd11fe1e8411940d184c6) (q (ReplayFast.packedGroup 6 0x158c20881c5127e3d4c053410380fe040c2ba8df501d2077c7aa843f01c20d7402e4103802202542e2807b0e82234c58a876507ae14cc2d18df1041200942a4856305f232f41058fcd01021094068409b87ae163465e4095812a169406e85751be245c203fc01100fe026c0818a0507fa04dc40a8a1914be21d41cf88d500563042081c09b00fe004408186c9025e09b415282550932161c172839f07ba360477e88f7191e0a42097c1030d92026c03f801100f607343a088d511a62dc458a8bb71ada2cb4867907f0ebe04bc0158994825f0b8c39b918105ca2ab4847410586ce0412081c07f01360044098807b0e82234c58a82351659026e04d8103025b09341fe409b80fe0044364875b073a33b408d83cd183a0a64151809b0a9e152406482a7025a04bc1288007207a12644f8807b1885040e03f801102c20a9c08182bf04da095424c8587073e0f746c0825b11ee068c411893f099603a409e8018820701fc0b082a7002201ec3a088d3162a040c2a78411041203740cf85c50be607d486585131582015a081c01100f605842a380e9127e040c865887b0bbe2bac04841038a0a42f4172809080ff004403f86c90eb63d541e381030277095415f82f9155a096a081c2410b4e01ec3a088d3176e040c5158a491d6e43dc533410380f61d044698b1504822cb46b683d70dce2aa40bb80c30276152c2a782a70822139c358878504e20e4423e80c70a32040a09dcaa901c204ea0bbc62709761aa209dc2a702ee37c409d8e5d0a92069c20884e70d621e14138847d0c15090625e802503af09740ac8bd280ff00440eb82bf07fa09b4152825504b601fc2d382f9197a188c312823f0a96153c15384111e0226248a384e70eb6031c1c68155105e091a11fccbd0c4a188c17c85f718ee038c05f8265127e0cb46ee83d7068e08ac453407f83ae09540e9893f00fd075e126801100f61d044698b1503ae169c6b68b2d0dce0f5c11f854b0a9e0a9c20882410eb63d5421f84e7247a091e17c8cbd0c4a317c8a38347045619743054241931232f211fc241002201ec3a088d3162a075c59683d71ada1b9c75d82a71be2152417c839707363d541e3875309ce02a45d588a683af074c49f81df1eaa08fc2a5854f054e10441048f5309ce03741c6838f02b2056c4bb81f503ae0d9c60a423f802208fc120c5f7247908fe1538df1041215220e9c1530412153c2a480e9054d07364fd867913e506a64f9819d8ce627f2098c3fd04da0a9424c857305ca18ba094c9f70bae21ea08dc17b02ea153c208802481f31d6c1e38f551be2151c72e8b471be612dc00b83eb034d026e2088f010d5d025620c80dc80d7152c6f8806b02f60f1405485c080d71b54466806d0b81014e6f8820880a305ec0ba80198412153a008cfd503a6004403580950f86046c07583c907860e7400c82f106c61d0446988df162a2edc3d0805101f204c45968403145629240d48eb70252299c07b88431125014600c806b03a6004404d809502361f0c3a088d3176e2c541b182f107860144029813187ae07344108a491b02282a029c8d3162a2cb41264051812a0d8c56a81d300221f0c08d80eb01360f2c1e180510a9e1b74320820901ba05e46a7897719d604c41a2824100a503e636984bd01ba00944bb819f17a609d204acfd5033a074c00880951d2a120c04d84d107860e7403580190e82235446988dd11be091c41e8b15176e223c3d0823f05061a1407c8a1914920f649268531039a06d4677894b0c010a0e58a8e950506297c50c8a4914da181c29888c9039a1f9c253837d0b3d0a0e6b686e70ebe1b742f6419d83a6004404a8e95088a026c1e1839d00d600642a7865b097a12e404690990e82234c0ce8b15049e297c3368780849f0f740dfd0bd2195067646988df162a1e8420191f1037e03d683590ca812b074c07a819d012a0064035874111ba2dac72088df0f42234c58a8b6507860e741278283145601ac0e9809b0cf2297a141c3d7033641e41ee8f9f181e1644448409585e20f2c1e18e6912da139439e8113012a031a127c8d311be2c543d08403165a06fa0cec1d30786004400c806b01361d04268839d033a093411ad0cf0cf241fa0cec8d511a6237446f8823162a2dac3d08e410802100c0ce81bf836a275a0cec183036a06cc13f89c281eb074c00884d107860e740358019054e08d40df80510e8203d434288d3176e2c5446a883d048e08fc0ce80f99ada0f7407c84ff1a52282a07ac8d3176e2c540df8247047e03d40ceca19145629241ec85c7199e04a47458459007103d61eb8d6d033a0f743af8cfb01ea282a123c8d311be2c543d08c33047d01460b080510a9508fe4e489c30b36275a07cc3e107be0f741dd8a0b1082247c07c84b282c305842a541d385821ddc035875b0b9e1b7c1788329064a0d844438cc303a6198c7a04209804a2b342d2419da19642fc59641618cb616142a44095833a05842b78095047d07362e385c91491066e2e490ca82ff297c0abc66d14cd01ae00c806b02ae026c0bf8fd50022046c1328e95054a0f0c24c839d07fa0f748448b8c823703ac08d417f857e09543a2825a82af2a94035409b80220f0c370844b0a1a021e457854e80d701ac56a80eb03360d8c4998157161a0a8c00882a502360afc12a849905e23f5436e83fd04b6) (ReplayFast.packedGroup 6 0x1ac2b88161189a04a46458a0f138619ec33680e113b60614508412993f619b40b289fc824f14cc2e28dcd087615c42a581610eca0f5c384820f024e39a42b38fcd01a102b603f800b0ae2152c00885a5183637c2005c01100f601ac03f84830e8223544698b71162a2edc0568129165a35b4583907f05761d7c41e8d810bba282c6678531129a3a74005816f035d02b6008807b0e82235403588d3162a208c053807f11ba223c056876520fe049c33690c0824f2ab407280f9898a0b12056c483002214f43a68161211615fc05387610dda36040c089c310c6220c0da84d90741029e2e28505217a16941ee917c80a7026c029406b80d60ff452f8157010302f4093406b80fe020474a85711eaa01ac36482cf04d612843338af480d701fc0408e951eaa15c403582550022001417e857300a6172405388f70f5e0be465e8faf04c6008c3388695083e094c63d83991be2152a053cd1304c63ebc65e40538ae200440968052810301ac12a801104da0dac03f82a50b0e020404d85a70a621b2405388f911ee23fc5dd8ea10f4243dc1318605025a0cb413285d91a9634a41ef8214814f1b2400887651cf20f5c17c875b1a663d541e386b501f21702040c06b0b0e0a9412a801104da0ddc03f800505fa15cc04088f911ee20f43d780a70a623a8440182e9015a0f7c1f0812f095e12b402a412f8c1e1bb434940ad802209b404088f905fa0a94053853110060ba41718ea111fe1e8447b87af113200141b58377090614f405680230d2a1a4c257847307c61ff44228ae7081e18e41848305080102b604088f9002209b415280a70a623a8447b883d1776161c2418cbd0c4a188c326853106d634a448f84f901ee167c09e823f018d029e47f87a111fa223c2c3801104da0dac29e874d025a09941a681b505f202a41eb8d4b0f6204ba040c2fd0b0e0a94008826d06d60ddc02387650ec217bc1eb86e700461bb41dd838705f232f431186250fa202a40568531014e21dc036cd29123e114c07b80fd15820d0408c837480d7004403d8b11010201fc0a2857100222cb41eb806d025a01aa036ce951eaa15c400882f9197a0e540ee85c100da05743158467109105761fa8b00828b0204008807b00fe120c2d3874111a62c545968d6d028a04b403586c90eb63d541e380f9888a14940de80f90a9d051615d875f0e82237444788d3176e2c5446a883d16e20ddc0a281771252290c51f91ff0bba05743768a4107760e1c65e86230c4a02b405387370c120ef40f383b507f60c42053c83d1d3a029c307417785761d7c5db8b15107a14c4694819115a20e1c427800b1da2193432a9003106e3a7410a400b80161054307414585761d7c4fb89ff248a1bb429881af001605120b7c60504290516257860e810301fc008809b025a02042b880539b9a014c2a5408180fe004403d80810e82234c58a82f90f3e02a2097c3af020504b62bf84c90a963d5407481de8153026c008812d1eaa0f1c22284c90a9e37c40548454825b077c0a98396810b0214460409b8d921d6c1208f54812b056c4bb88a6810300442e285a502a6077c7aa84450ee501fe096808100fe025404d8255057e00440978498827734f4132412f84da2b2400382651a7a096a04dc0110102025403d809b140e2c445e7409b8022020404a807b0e82234c58a8bcf0cf2283a04ac08100fe004429e874d012a171409d809b04ca0dac136825509320d340da839f1cde20d441c8817111e301c66581ef0205026e008807b00fe02043a088df0f42237444788d3162a025404d85c50b5204ec6c0812f138504ee5868df50822196a097cbd30d921d6c1ce85ec8137004403d85330b8a05842b185610e82234c58a90cb0eca1d841eb86e706650206040812c812f32f4312812e8103020409d808100fe025c2ba92250f6e1bdc53a86a2812f004403d80810d92026c1bb807f0e82235446988dd16e220f458a8b6b111e39040b780470eca1d8473c83d70dce1d6c1ce8f5509a205dc06180ad0cce0d1c1a0837504861cac2d8851b09ce18042a791c3030603247158015188607bc168811f0fca0d540a284fd0af9020604d807f012e068c2ba8cbd1bf62a0408685130846163c040853b18bd068e04d80970b9215cc0028255002209b415f807f04ca0d340da8cbd034623e447e88ff11321f6444787a10b5a18042408489024603242a78429131218e419681ef1a960f7c2cb41a3997a0be42e482fd0baa098c3118625025e044c593858f0eca0f5c0d14097802201ec588807f012e15d40b7876507ae32f46fd8a8108563f9204bc16f002201ec04d807f0e82234c46e8b15111e1d943b083d7197a071404b819f0b1e13bc0e6867923f210cc02b41cd944a27140ae81b510c616b477d409785f20e6c0ee8b27114e025c2c741c580fe00440b7807b0e82234c58a87610eca0f5c19b90310cf2400a0d1c34108660dd20b7c5c9013504be65e83370c460fa41f581131f3a15ba053c4af0915026e096807f002202542d48533025e17143a680a706d60afc1368255000a15cc04d88f911fa22643ec888f034605bc13241a3961a03a40ef846d1ea905be29e834d036a18042448123019205bc2a78103085207bc31c409b8ec21d9404d8022825f09c418386c9097a3d5a081c4d90579029e008807f012a168c081854b0a9e))) (q (ReplayFast.packedGroup 6 0x3a600480c4819b313433c89c71c26286a03cc5cd148628fc71280790cda3fda03cc5cd125200245168a3f0ba6174403c807b0a0a1d0446a88d316e21ebc58a85bb019a32443b190bd07ae0f7c1c3835505f2028c08f80e1877a1ae439b806b085a02b2066c07b0e8223745b588d3162a23545b885050b9a24a4373875f0cf219ec36189bf020a272203cc5cd147e033485e80e1192223e45b286790e8201e48bf834901b103862e686e701c20d6c7a38617139103862e98659100a1bbc1ee85cd0e82234c46f8b150f4219e433d917f137e01740da810b1391036611180ba819b173451f80d90e8203344698b150ec60f5c5a8815322b103663b88f46819b1d7c3a088d3162a19ec3b889be818b426417884750e7902fe84c8ba9078624fc0a98ea680cf0a2403389cc815f2d2c49440ad96de2c6c41f830d0c7102a633689cc814f19b45194091947e19b452040878e82033c09c407d941227d455583dd02d6453203cc413147d01868f782031c3605ec8e681fb0ea90176203879b0805014e5888c9080a30c3c6484045801200ae1eb800a804f108c315400b85e6002a008cd0f1f3e319c309832280171ccc03c40098016476c005802700121b3c4c2400980120bf4004800b004e0bec131844907fa004413686d70d5a0994721834d054a491447c88170de1009e015800b004e186c3678d2b0e8e021a015c00b1936009e00483fd002209b400282fd004e126417283dd0056098c0118c910c1a211c89788f9100604f4253859d004900ae004802709320ff4008826d00161864015804500a20d241a580c5083d01462e4861904da1b5c4dc8e7503c2063c29383dd073e0b941888f7510260b4c58a8ebd0e550116028800a805700241fe802709320f74008826d073e0b9417e800b054a161c5c6804511f223dc1328bbb1046132c1c0813d04b2097c05782090a9e03a48f9402780120afc015802700120332013c00907fa002c0158023000a0bf4131860d057e1b5c03085d511ee1ebc34985c900a6026402e80270b2a374a030c00b0012098c011805305fa00440b4875b1eaa0f1c225854f1bea39741ba83711979014e17e860d000a0a942c39245040a23dc29887af0cee1a4c20f84a701320304145400980122a8436b800a8053026443e400980161b5c02980090892018471e400980a60024014807d014e004403d8b0f0022002c36b807b162a066c5c282e301ca110c048407d8052004403d874100fa029e515867314cd01f6008802900a6002c36b875b00fa33b43aa88d3162a029c2e285a90a66168c8658bd30a4e186c0dd872a814f169406e817522d501f603d874111aa234c4118b15014e36045088673140d01ae17387ec80a7002400586d7002201ec3ad839d1eaa112c2a780c91886078436c400980a6002c00886d700521d6c0d48449001238f2029c00b00221b5c502802900f6014c2e4819d13e62e6430d91fd1825014e00580110dae00a44fe8a0500f6026c3ad89ff073a19cc4f98b990d5a014c39d8e2b01520f5c8d24029802201ec00582fb0dae26e473a81e100d600ac02882db0c3201ec50c85c90e82234c58a87610dce198c3308cc7005101ae005801100f6281401589f107ba24ac028c6d7013239d44dc861905f61d6c57982a300a205d41678bbd0dee169476789990cd100ae3a5800b8022002c1b282d5005601f41b5825509320b9403582630c0a000c42a83e7000a0bf42e282a50a622a8441f8803127e21dc41288b102c6349c0568653098d02b60a0924e813f19f415f407f85ba13a203ec00b0006004400582d500fe00ac03d83650a7a0f9c03e407f80d6004403d802b0016000c16a8cdf0e8223545b88b0702520b541cf867b05ca0d9429e8b71107e0ef460083130a7214dc0f386090a061f2c03f874110120e7c46f87a110e101fe0d98a9080fb1d0446a8b71160e237c3d088dd111e234c5db8a3f141e29642e385b10a620b94600839f230e2f7c18981c31c9a0f8c3e280d9036a0a341da406b80161df442a833b167600dc284809e80573d2c005c07f00d6002c52f8011102a04dc5028a19073e01f446a8b71062603240b38011102a04dc5028a19073e01f446a8b71062603241fe83bd1802237c3d088dd111e41141178a4900562ddc1cf89450a7a1d342a5857f13ae06d47368c07020621c41ec85cb0e15002e035807f0022002c136825509320f7405680bf0b921d9447c88ff102e1e844838e6f083e31ec13240bf80fe02b42b88011001609b4035849907ba09540b0854b0192196c26180bf0b8a1d9447c8817120e323420f8265041e03ca05fcdcd087615c42a581611d2a169409e9011017e30ac0a688470c5209a40ec40ad8022002c136806b09320e7c1ee82e504aa01fc2c382a5000e36046ee88f704ca208c265813d015a04c477e860504c6057c55640ad8afe058401285a5098617cc3cb81991505002e008807f00d6002c05685c901c201ec29e812711f223dc47f881716ca208c3d08b07189a04b417283dd073e300470f918306260e040e08143055a26443e287f907c637dc716412d941e270c3368e131421049e03f806b001602b42e487650ec2360483f86e7024e04a63368a10824f11bc7d7866081c301ec588887a815b02b403f800b0ae2152c035812711f2205c5b2801100f6032403f8dcd0876) (q (ReplayFast.packedGroup 6 0x13c1ef800d225d013e17382e9070e01543e8842d020202b43eb8c2e808b002400583fd04ee012417e85730022098c011802d006a23dc3d78693094e011413282cb03e5011600583fd05fa002402485730022008c13b825504c600b401a88f70f5e1a4c2538f7104a616dc1b581b50b7603742e285a316fe13c4022849904b219bc0c540458786128201ac3fd19221d8c0228498805b0dac1528587023a08c492283a7016e23e447b8bbb0f5e16dc7438f710d26117c0e381e48023002c0048277002214a4152802d006a126404b85a30a76082a01ac26d07fa0f740038dd5027500b6005800904ee004429482a504aa031404282f121321cf42d185a90c4602244178113163a107c7eb809e802301b4005857305fa002402483fd006a0044136802d11ee36043b283a9093100b612a827716e220fc74e8db1015a061c2dd82e9093210a425a802d04ca013c1a68eb88023002c004804905fa15cc036803507fa095413b836b002202fc84c88f911ee23ec47e88ff0932200c3d7888f0f4216dc17185bb0e7a031404281870c4614cc19e826502260aac1a18b1d0692107c62281eb0cfa0de421786ed0d2900d632683fd04aa002413b82a500f209b401a887711ee2fd474387611b021d9402384530dce1bb424c83d715820be4051841f023219f423240358b760dac5b8883f1d3a02b42db82e9085a10c401a800f11561a041a585430bf101e615283fd04aa002413b801111f22eec401864f1d0e0b8c07b84531f36107c33e82bf0e7a17c41b481e280db002c2c385c504aa15cc004827707fa01b4136809709320f748c388130ca101b600585870b8a03a2008cd810eca12641eb8010805723745b588d516e219e43614027859614ca005c00b14be055c040800b8016002401580270012002c2d5867b0e26277c6268679138e286c69e8367044628b405a87410176035a013c00b0012009c015c5ab1461009e0058027001200ac2d58a34805716ac4698b150bba011c3b086ed05de1f4c68986071b021d941eb86e7176e23540048a331412004417c802b00ce06d44e38d3d1c26015a033c8d3162a011c2ed88630ec21bb446e888f0c02136433c851e805727d451685311dce01b2005c02b19be009c0048713001631343a0808706920d3c7a0821d247a019c336893114b204b44e68d13147e039c47c85290462134436e886f1776200c5d48e87016e16ec507845f05d612941f1885b0a89019e00489cf18f6039c0268a410dba14945d4875b2182432c57288f908a62eec24f84dd07a2082407b865b02f2345a005c02b004e234c58a800b14b2344c52b400b91a62c54013802b0012337c38990cb0016496a025c5ef107e13d405b8601036a09ba005c8dd111e0be44698b1511aa344c3b28761008e17bc49a83d70dda0bbc1dd87d30096154c00589fd00ce3d0479989ce80972c543b086ed1a2617bc0238bb714821374294804a805701e40158c4d0e82273403d85f1190d00ae013802b00f2296400488d3162a36043b28761008e17bc50783d70dce1bb4008820b13f601ec17787d30776234c58a8d81141e0be45db88d516e224c451f80cd2162193c08c845304de2b0463c89e503d2150203cc079189a19e43a0834900f60bc439e85f122a203644e24079804e00ac46988dd162a2dac6c08079004e00243b2876107ae1b9c042810b0a6608ac2c684a311362542042c2f1018a1cf42c6853280f3009c469864d00f2290c58a8761008e17bc491808480f3234c58a8d81176e002430387650ec2011c2f783d70dce1bb417783bb0fa601e403d80e1019a0b8c17c8ec914150386303811901c219ec08289e081c3193c76480b701f9033646a8b1b015e234c5db80a313ee019c4e440a38c9e3a1c07b845306822b041ba40799f3e0044888406791ba2dac46a8b7106a1012e41f85b7016e09bc33c81b509ea1802015c027001228d4518802b009623e45b280cc809700246c0876507522822015c009146200ac33c867b0e82286c4ef834901b201ea015c009145a28c446988dd162a223c6c08761189e2e3450486ed0cb20f5c431888305f21d3433c867b0742277c26882231eaa0b32008c2f907860042013c5c900ce01e42e985d10012009c03d87130e82234c46e8b1516d600ac8fc8a5713f61d8c44b83d720fe0e1c17c87a91e82087433a8f33009627348e1902480570024033802700f617442e980790e26337c015925b0e82234c58a87630cda0f7c1c383d70e8223543d78b71126a43044fe82f90b76028c0708b78805701ec2e9875f24b61ba437786590205009e03380790012009c093812d11a62c5464887630056283a096cc4d139a3d0463d923c824f019c00485c500f2009c09383d707ba002c09441278ec619b447c8b65189a19e44e78e231445009e2e985c523f21d7c178873d24b61ba4377865902060d6c1ac89cf21fe043411d80270add040e402874111be1e847a0923d0cf631ec879805c80cf01e42e28009020603a403d874111a62c540338c91012e283a033ca310e82237c3d088dd16d627ec49885d30ba217143af8273139a019c69e915e820701e42e28009020603a403d874111a6237458a8b6b1922042e04b810b1c260a6a085c58101ee47d2081c0790b8a002407486e70b8a025c0818d3d1c26001c14d41038b02045453a820710fd) (ReplayFast.packedGroup 6 0x1d14131860507fa026c24c83dd0d920024028876511fe1e843ad839d188a12a41328049004e01763b288f91776098c13b836b054a14d42948ae50ab20bb4175823880ab002c364915a807b002c01e821914bd01462e28048807b002c04d803d07ba41fc0318128807b002c04d803d00aa01ec06788d311be2c543d08051000e360476386f316c208bc1aa88050bfa017202ac03d0c9a002c04d86c900aa0d641ad866d13ca27340738071097a012491e8c7304ea2f4c0cf802480ab026c364874111a62c5402a80518cda283a01ec03d0016026c030807b0e8223544698b7110462c5403189fd14220e7c0288d8080c71b2437b825711010186005809b0d9200243a28a1100c20d241ac835b13ce273c0738071097a01242e28765247a23e463d8c73009a2eec26e8ceb086e03dc6e08f1480931b2402440618e82234c58a80559b02013e2e2804983b6456a01ec00b013600245188a09014e00b636486f70c42210c3548007097a456a008c39d0155002e008800904ee16ac00882fd07fa0024024827706d6002c316802d09320f7401e826d05ca0e7c0278263120a23e447b88171c2e208c1c085bb0b6e097c243404f87fa013c152800704962b9201ec3fd09320f7417e827706d6015462982630046183448288f911ee23fc3d787a10d2a097c12c85bb007a157c2db811e807b314c13183dd04ee200c17683790b6e164c03085331cca0b2c3238062805b004417e83fd0012012413b836b001600f4136874b04c6008c03c860d054a161c08e92450a5223e447b83a717761ebc2aa869308be01ac42e85b7096100460088009006a00b4008800b001201162d58a09179e23e45b28741189a1682016c011001200b401ac5ab147500b600885ab0022002c00485c9005a2aac51987610cea19cc47c89df14362d94425807b0e8100b600885c905f2002c36b80090c3236b45d4807b0e82234c58a8b2d0ec20f5c3738e2102110046005801114da00b483c803521161d940368084806b284c47c816b16ca27fc3a0805506b227a2016c00b00f200440048a3514da24e400586d714861d2c2e68a61175201ec4ff87411792235446988df08c2117c5b88b15176e1e8492480ad005a0e1c4f4806b14fe1502008c00b006a180c30680870022013c6438a67142227f4860816b175e01f2008c087006a183430180110016027c5338a112182011447c816b16ca27f43a081070e35027e30186d71cea321c0f0807b0e8223544698b71162a1d6c1ce8ea5140a14148bb4087a05a00d6008800b006a021c03c8a19013e01ec5028815208a01f43a0839f0a66235461e82dd043e2dc44eb8c0106ce342a04fc0350016021c02780791432299c732894500221b5c00482f100c2015464382b90b8a14cc0b989ef0bea275c1558741036a236c46e88df1146223c3d0875b0c020e74470840305ae0f5c1ed8557068e0eec10886eb0cad021e01a80110016292404f8a67015e028c02a8086815f00d4008809f14ce002c01680a2815b22b41f8402d8dae03040168b27028e17cc2878024814719d44f7409f9492002c30c874b190e021e40a807b1d9100d60058035009e01b403d874111a62c5403c90cb010b171403e408193b619d4508407d80161b5c03e812b01c901f600586d70b4a013c03c8e650e7a18742fa912508f605442f185070e5630743ad40799cca0be465e861d0bea056c0cb853307d23f3a036c00b009e1b5c00482f1190e0bfc2fa8ba900c2171429990cb11f22d943a0834922a2087c1a14061990e17d417f8e650dae15bc2b5829500c2123c031864b063a1d6a027cc51021e03942d48115167100d6008800b001200d4027807b0e82234c58a80450e82235458d80af11a62edc58a806d008e344c3b085ef148213744fe86ed1d922f2405b826f07760b9c069846a80db17147fb802d0b9a19d44f0404f8016004401a803d0dae002402288f916ca31343a08359009e01b4294832f13920bfc5c8406d86922eec36b875b00aa454431d8f1b0a15015636b91ef04f6161432d404f9fee19cc8bf80610b9a3d1a022c24f01e900f600586d7175100d60048e750c32321c0f0807b0e8223544698b71162a1d2c01a87611b0200f437383f2806b141460090bc805b1b5c09f4011801228ec0058011155628cc016807b00fa1d044698b151a26171465e8e650c3a065a016c02d0ec223e45b28c4d0cea0aa44e3402d8b8a17345168c8705fe17d42b5829500c219d44ef4011801239d430c81e1190e01ec4fa874111aa2dc46008cbd1411002e005800904ee16ac008401580120352008c00b07fa0044131825505fa002413b802d0e6e14b4294852f023a00d4136801504ca19c418f841e802b0dac0da834d01a6011400a8d1316fe23e43ec88170ce2048c24486c2802b17442e98014808b0f7c338890511f219bc36d401581a60d3417780550fa600540808b7a806b002c1fe82fd001201242b980110046098c13b802d0e6e047401a88f70f5e3dc447c889906060954338853f0c72070414081f0805b002c1fe80110046098c12a857305fa00240248277005a154c022826d009e099403685c50b46374c17180f308c501b660d85790671013e1b58079009e344c47c88f70fb2205c056867100d901e6069883f0fce1f5c43588130ce21514036c4310d85013e2e985d10b8a)))) (q (q (ReplayFast.packedGroup 6 0x39b422e40ff81fe04062e285c900d2169207fc6bf0d821e740c085bf023d03f674f85bd0b7e074207cc41f0cfa01247d782be801300240d640f78012072207ac00909ed03ce00488be81d300242c140e7801241c2072c00903250386004906481b3002480040d780123da206ac0091ff5034e0049034819f002486d40cd8012408a032c00900c903160048940817f002453540bd80120bda05cc009059102de0048a02816b00244ea40b1801228e2057c00914c902b60048a728157002451440a78012291a04fc00907a5023e00486e480e3002452e4061801227b202ac009142d013e36082b6807700240308a5d0076000c0008054807700240308a5d0b5e00240308a5d2042297c01d8a5713f624c40278a3f019e05b447385bf1a76235446f808f0b7a15743598791051e1b9c5b887a1141e300c18c823704ae01a406191c301920622027cb1f166e013c0048a5d016601c4507408f8012297c52e8a5711a62c543ce88d5166e16fc3d7893123f2296400087610ec616f41dc85d301fe1592030c009007601841b2866d022d0186004803b0cda29944fe8a6700c22c7c0048a65166e02cc5478a110b5e01c400040878d96090201ecb47007901c601e8069168d018649a8ff714821d0446a88d3166e2c542df85bd1d3e011c03087370e8223545b885bf166e3a7c2de811f0eda079c188874f203d01865db8b1517ea448201dc00900760d940308086803b002400e406180c20b1c01d4061801200ec16a836500561bfc001847f00c219e45148739148e14c43a0801d91a6461c00e406180123baa01dc03b017a027a01dc071013e00ec04788748077027c038803b1086018203fc223014e20bc219807f002d01de07c86f70c4211441198077046e16940718797018d019e583816d1086422a01dc009013e08bc03380710056016c01d8224814f0be40ac81150b520fac0ca81a680bf3c24453403b8012120c01d8a471ff621d446988dd10860be458a888f14d617bc5c6876107ae1bb432c8cfd10c60d9c0e5405b8012250450b907b05ca0e7c0b58c911b022d8405891830bca100c1598501100a0b6402d805f050e1d2413f409f801201c417b8079203e027635980010c421bdc122403b92de32d42378b0100760884299409b98be3e7203ecfaf12dd019e038807d00ce1d04047c8d5166e210c027406780fa02f43a0806700fa01c446a8b370171019e03e802b0e820024469808f148e19e45148e1302ca32d46248a6b0b8a019a047c009176e2c5429885d7124e2fcc37383d720f60be41118ac1068e114c65140878b5e2972042c0090e1d01f62d7807880e3002450289fb1232280c33d867913b227cc42182231e7a27fc54980010e82235459b80330ffe18d42de89f102e20e7408f807104a61282038c8d511a61ebc58a86950bde1962028c5b306c900ae00481ad00a228c401586791435014600490ed005616e4018c009044900ae03d8009005628e451889f5124a1d0402888d511a62d940018b37162a28ec74f85bd0b7e07442f7878b07be018c34683bb176a28ca015c00921da00c401585b9007300240ea402b8b720024326874111ba2dac46a8b7100e2120c4a0802b00f200e41178e130d862752015c00912821d0446e888f11aa234c24187350e6e16dc03e8e1313aa19ec015407d801229cc5db8b151ff6291c03280471246012a01cc00914e61d044698bb7162a23547fd9065148e019418a80471d3a20fc4918bf5082e00e423240798012084a038c009246d01be1a6826480db002428a406982a625f40eb40638dee1884330846911010186000901e80a30024028405d81ba13140cb4055a042239a028ca390766089a027c00914ba000454740498ce219f4131896f057d01162e68bc90e82114c46987a30cc100f62998014806b131404e4015856a16940ac8016801f0a6c507400b818611a433040098012476c005400980160d9400a80350012002c3ae800f07ce2b7a007c03d00121e9c007807b0e82234c00582d500060f9c1579187141100f600583650b5600240058045007a28c2022c75d08e22b7a01ec009001e01ec3a088d300160b543be80030dfe31f451a8069141100d6018800a805b0bc41b0808e801f3f54005c009001e03540078009006a0024016807b0e82234c58a800f00161b2401e861b0b922cb43b083d70dce1b4402282f900ee06aa01ec5ab1462029c421867b13bd00b6007800901aa003c0048035005a0d64007800b001216ac4ef8b0310861c4a016c00f00161b2400487410b56234c58a8bcf17522822013c1490be5003e005800f170a026c30d86c901ca13148538db4801f002c004803d07fa09dc12a809b09320f74007826d05ca3754132802d004e0d2c20f884304c61d9430288f9063e14d2013c09b09320e7c17283fd07ba1a1401382630eca181447c88f711fe205c40188230f4216ec14383110a5e0e4a016c03d07fa002c04d849907ba002413b800f04da375413285c50b0e043460d856f0af2009c4c680dc804f026c0168498801f00f4005809b093209541fe86c900120bc43a282630c0a009c1a4804f00aa01bc26884bd001e076c012873d0a66353c6bd8dc0801f0f743b288fd111e23e4131827706d60a9429a852915ca2efc1d382ed05d6117c00788670a3e32dc30081b500b9009e01e82550016) (q (ReplayFast.packedGroup 6 0x28200ec00705aa000c0138741058e0d9405380bf015e14c4306801c804f001c16a80030016009405783650e8202fc306801d0a5602c446a8b710e6e125402a839f062603241f2805e804b0b1c003401387d6004a006c7af001a1a4a008c6750ce62772003c0070012001c1fe826d00160044012874b0931001e003802701e900a62d580b0804f001c042800b00220bec4dc8007017a18642e4874111a62c543b086e718d238844b58c9c800f009c00580110c32001c014857a800f001c30c8cbd00a900a60058011004e00a430c8cbd000e3a2448e816d1425009e01a80d9006a002c0088619004e02c40228011006a009c05b822f00b6002c30c804a804f1d0446a800b0c32009c02590b30016210c3a088d3176e2c5446a8b370091012e4da8533012d009e03585b9004d00d600580110c3226e40418035015a281442183b311ce1d0435988d51b5a02cc02c8a18806b002c008822f006a02dc3a5805a806b002c00889b90c32020c17d804b0e82234c58a8065006a074a032c74111a62c5446a8b7100ce01aa025c00b137218640258082808b0114053404b831e26d429981f9002d01262dc9073019e249469d85cd171a1b9c06d8c9d031a3472014c3ab11b21fc2008c0110012004406c800b0c5a004401480490b7202bc01ec67500c100a60088009002203640058011005218b43a088d511a623745b88b15176e2dac44780490b72031405b80af0f3a225c2f783bb05de1f4c0258553007a02fc48283d705f23ccc1a880b4807b1d0446a88d3162a2edc46e888f112e012c2d580690079012e3ce80a701aa03840328e87220e1d842db8655009500f62d5803c80931d0446f87a111a62c5446a8b71166e27d4058892514662a3c2df879d076605b444b85ef0b7a0d543c887c506620a3c0da8bea805308bc3a088d500d6009c2d585b900b5009e05880b3141100460058011017209b41fe82630052001c24c80bd00fe0a9402480b906de1bec37e853b0b5e01a4878802680ff025405c402984c60ff405c8025093200a415280779936012617e800500924912014c0bd04c60ff405c8e4300520bf400280230c1a2a3c2d788ed11ca22cc58a86931a26129c2e280dc80531b1c09a8099089600a2012c0b9016623dc0814011802200940518a66804b0044003800b010201dc3a088d3162a00d403f809b0cea009204dc93513fa05b45304035817a00d203bc011000e02040058741017a234c58a8035012a02bc05f85d500ed02562d7807785f232f47fa861d0bea034418d403586de1b9c3b087630b8a17241eb8069006a032a012c9e9248a2782008c00b017a00440128a0513ee34ec373836f1d450096008874111aa2dc459b800b00ee02b405983b3151e28642d786b3042e030404c851102b6009428785f30f2e069407280c680ef00443a088d3176e2c54117800b00ee025405780e7014e01fc6678c9b00b50256008874111a62c5446a8b37017a002c059809b05f2326c5a983d7151e16bc35982170182026404a40a181c6052204dd067037e1b9c1b7407780221d044698b1511aa002c224813500ee01fe05780d51a2602fa03bc449026a02cc0df82f91bb211243b9876507ae03cc46240118016390c00881a880d702dc4f890d50ab900460058e43002202bc02fc673015500a6061861b0d8e099c04180c117a6053c07181108023002c090874111aa2cdc0088a1905f22a3c2d786b3042e030404c853302260fa47e64011801602f4721812100520be45c280110896110c02f8a970b5e016202fc2f9018239ec08982df00e6038c3fa401185f21d0446a8b3722f6030404c864b03c216bc0084029a1aa2474473816d0d6600a4509405982a60822008c15b0a9e085c06485330022310a024cbc7151d00ee0aa80c6801700ec05c82c7017a00ec05c84fb07fa09b412a802b00ee012447b8b37016603a43a8849905fa1acc2d780fd00150126015803b04aa0ff405e8077017213ec136836b0a7a17bc0248587054a36043b280470ec212641eb86e700b22a3c47588ed11e2226440b8bbb11661e8403f82fd0ae61bb432c83bb070e211445287fb0fa2017c20f81ed0cfa18e4188840f0e6e0b9c174806b0d322b9c20688e11cc5017e17c864d045e2e541118ac1047a1a0431180a1068e1304241805e80ff1d84373876507ae188473c8e2101fd01261fe80bd04da040c24c8049013617142e48cb5057e19f403f841e8137026c07c40498c9a18843cc8049011503f6359800502ca041203bc0b909f609b41b5853d04c619c403b88f911ee23fc40b8b370f423a7c2de85bf0ea203f41688633100e1f2c188831910e20ba4149407784c619c420f80b900ee161c6c087650ec212641eb86e700462aa410680ff8b5e009e17c808700d203947548073002a009426284c3004d01de2f782630f3a19c43378605017213ec136853d020601dc54788eb113203fc17e80230baa241456c8c8307be134c1dd86390ff607bc0f3826081ff09b40818499020209b405c8a8f11e21e8447588990206126415f8571083e13ec3b2818107ae201417c8c7b04ca03cc0da887103de31bc31c40778206126405c836b01fe0012005c6210dee0414005807680b31acc02c800481371d943b083d70dce2e54560823d14ea163404d41058dee18841334103817202cc1ee8d811066) (ReplayFast.packedGroup 6 0x3d042b8800b008a00c400980591972005c05e85231d5a145c393801b011d00467a0923d0016018c0228031002202f401d804d009e01ac4be8073087612ec8ae403b8016011402884450d9614943938bd300a601ac021803a80a7002c02884bb09d901060448041152e0204029406989720372029c209011900e601c80930db22a5c0278052803300d47f8807f0c46056c00c403f8016025401f400d99be000452b8a5f14b2400c0068d12807f0114043806900a244c4633803e80bb0114018801100fa0134045805d009e021469b8073087e357c2f940958016003c0228063010e01a40288073072e013c0be400380061252003c1cf000d024e1008006811b09ec003403f807e001a045c27d000d022670d8006810b0a1400340838be2001a040cb03000d01fe55c800680fb45d4003407b9096001a03bc82d000d01ae046800680cf22a40034065a3de001a031d129000d01661df800680af2e840034053a0aa001a028ceef000d013e0768006809b0c94003404585e6001a020c3c1000d00e61018006806f07dc003403186c2001a007c045001d00864ef86751465003e007802100ad00be278818a8043003c003800b06c63d04161814b07d612fa007c00f00e2002c01c800706da35347cd85f10669003e007800706da002c179923d1a9a088c2f88c948023001c0fb81b6801f001c8ca802b004d002e003800f069200840089151005e080c8f78e1b01ae05ec04f829f001600c400391ef1c3605ec77b80cd0406035c13d8037089900c60498006805f003c0088065006219e40174031800e003c008802122a22c4c33680408023003c0278031000e013c0088c530099013e008800f0692019a018c06b004201440314011801e004401082c700c50046010836501ea001c01080311266004406684d5089e106c07d923c806300841b28053058e0086003803118a6001c02c800f069200c4037806322a20bc402780eb1266243c0668021045202ec22784d480df001c178802b04463e7c7cd8b09192a068413c85f11e0d016600382f10062003c1a4806d22a236bc1658b0919d6043459c805880db133c003406b86b2277a033c353000d01961ad89cc80830d6c4e74031801e00c4020806386b20182020c00f00620104027c359119501060079151009a001c00791511266033407582f10692243c01080408063001c0078031015e0d6c05a866d060201c2018c5af0062009c0038b03009d00c6003800f026600c402fc35b0152273a018c007232a24cc56a80cd03fe046c03940118f86001a007c0070022314c00780710062003c008802b00f101561689250805b00b4003400f800e0044629800e802b314c003400f80aa000400a81b1001d016e8028679226d0166003873301de08a404480df20bd0156008803d8e8a001a015c00704460d8405d4015858e001c05e8011002a00ac3a088d511a62cdc58a85eb0d6600f46368619005a36b4664843508ae123483386e7193900f631086f710863884394895505c100ae00a80bd002211bc0b2874111aa2cdc63685eb0c3229f435984970539005605e801109060bec03e874111aa234c46e8b37162a2dac4478029002a390401580010ea22c940b8863d143242f4507803320ce16f402386ed085d00ae00386210dee210c3cc8d831c4208a423482a1011a124c246854c805346540034015802201f43a088dd16d639044698b1511aa2cdc17d89d7138627344e48015075a16f42df80631a76047c32c89d0802300ac057803d005602bc008802900aa00dc02f405580560092014c007005600441b28055103200a202ac02b00220d9407b8053800e46540144037800e0bc4101813307fe47bc70d836117fa03340bd8dc100e600dc16f87050a460caa026c00706c60bc456a80eb03fa3be42a78443228d00ae16380118022015401580ad015e00f40038b0301a6014a008c5af0022036402680110056012c33a88cb009f001c10191ef0602035c32580f104110046015801114ce001c09980a280230044026ca11218206e2008c007005604cc05e80110e82234c58a90670dce1ba41b7908a802300ac72180108097186c01a40498022288c33f89e6808b001c17f8035990e001a015c02502fe00d452b874120fe24c450788d511a6237c0158b37162a1e8431e890511e6137c3c840358cda24d450890c1074a1d045b188e711a6237c015804f162a1e842f4840080570f741db402790a634d2012c0af0cda01c200ec00706c20bc44b6873d1cd2139413e8113064e031c0ba809e801b171400640158bc23832003c007002a1934036801d04da0dfc1a5834d0dce1bdc37f882f083e022c132800507fa2adc1f58e490931005600a8365000e16bc0364015800e0074136806f004a00742c382a504c60ff413680b9002a127403b8498802b009400e826304aa0ce412a802b0b0e0a941fe826d0172001c2bf834b09f6107c63980a5093a126400a82fd1b52491200ac5af00290096003801d04da01bc00e826d0172001c2d780b9045a37ec63885130aea04341a485a90696396420f804d173e152200ec07b000d002e10d8248800f001c1b2800b0b5e02e2005c00706ca002c00e86ff193a114c012874111a62edc1638ccf014d00960058007003a0ac430c86ff06ca1a440c78a75004a16ac05889b917c222e4039810f0452))) (q (ReplayFast.packedGroup 4 0x5c17e80050046096c9228b7f11ee2cdc3d78033005e1a4a00bc08700a20172009c00104aa00a412d82be80230004008841f04aa19c41314011800e16bc0008007001a011401880131972005c299822d0002098c12a8ead067100360008499001e098c12a8009001a118a007c001000e0ff400280231c910036000800709320ff405e83dd074a003413281b5003a0a942c38b8d1b9623f447f86b3111e1e8430084050a360b4c398400d8002001c005849907fa16bc1ee83a504aa00a415f85bd003a0a942c38b8d08b62efc6e585bf11ee21b439b86c100aa242a005c00106d5001e05c800180020054000800700f201c433c802b0155001e0058045000231440068007119619ec802400d801a00b4000400d800e003402d40078b5e001a006c02b0001001e000800b007e0062000c0010016001c05786750ce6018403d80aa800f003400385b9004100360068007001e16cc092400f800201ec005400d8002001c007800b00ca03c402040078002002c01c8049000711242a7804f00ee2a5c0334001804a009c005800300163d040188059008a0044000803b0036239c1ce804d009e01cc268874111aa2cdc0b88057006e01ac4698b150122001c03a801f00d205fc00685c50be6313c023866d09de00cc5bc403b801e017a00dc011247a) (q (ReplayFast.packedGroup 2 0x2f41ab809d0f7d0026001803100da01ba002c003010600d2001c007058e0024000800d000a098c01c841f000619dc15f400d80021264007804b000b0014005c5af000d0016002800980020022002c00104c60954231800700020ff400680110026099412a8587036a16fc000800700160a9413186050b7a) (ReplayFast.packedGroup 1 0xe00041168003002a00140058364800b001c00280030b5e00f400c40058002001c24c83fd000a09940018009083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454614 : (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) p2454614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4060,Z884,Z884⟩,(R (R u32 Z1609 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z296 7),Z3735,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1798,(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R Z500 u27 27),Z3895,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1261 121),(R u7 Z1978 7),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2265,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z4106,Z931,Z931⟩,(R u65 Z1679 65),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),(R Z1849 u116 116),Z2733⟩,⟨⟨(R Z552 u44 44),Z3915,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,Z2038,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2317,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3625,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z4126,Z980,Z980⟩,Z1725,Z2586⟩,⟨⟨(R u65 Z402 65),Z3824,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1890,Z2771⟩,⟨⟨Z596,Z3935,Z596,Z596⟩,(R (R u91 Z1371 91) u123 123),(R u46 Z2124 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u46 Z2348 46),Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3682,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,(R Z1210 u96 96),(R u70 Z1935 70),Z2796⟩,⟨⟨(R Z630 u69 69),Z3956,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1403 91),Z2201,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4038,Z845,Z845⟩,(R u32 Z1544 32),Z2401,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z4079,Z894,Z894⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z302 71),Z3758,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),(R u52 Z1818 52),Z2703⟩,⟨⟨(R u91 Z506 91),Z3899,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1274,(R u71 Z1993 71),Z2843⟩,⟨⟨(R u7 Z700 7),Z3980,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R Z2272 u112 112),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3596,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z939 91),Z4111,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3799,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1860,(R Z2747 u125 125)⟩,⟨⟨Z560,Z3919,Z560,Z560⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z739,Z4002,Z739,Z739⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3353⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨(R Z999 u116 116),Z4131,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1733,(R Z2592 u122 122)⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R u120 Z2781 120)⟩,⟨⟨Z607,Z3940,Z607,Z607⟩,Z1375,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4022,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u48 Z2385 48),Z3415⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3701,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1775,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2817⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3960,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u91 Z1410 91),(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z856,Z4043,Z856,Z856⟩,(R u91 Z1571 91),Z2422,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4084,Z898,Z898⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z310 71),Z3763,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1829,Z2713⟩,⟨⟨Z513,Z3903,Z513,Z513⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2849⟩,⟨⟨(R u7 Z706 7),Z3984,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R u46 Z2278 46),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3614,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z958 52),Z4116,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1707,(R u52 Z2553 52)⟩,⟨⟨(R u1 Z373 1),Z3805,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R Z1874 u5 5),(R Z2752 u125 125)⟩,⟨⟨Z574,Z3925,Z574,Z574⟩,(R u91 Z1351 91),(R u57 Z2076 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u32 Z751 32),Z4006,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2333 46) 48),Z3375⟩⟩,⟨⟨⟨Z189,Z3651,Z189,Z189⟩,⟨(R Z1003 u116 116),Z4137,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1744,(R u52 Z2597 52)⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,Z1158,Z1905,Z2785⟩,⟨⟨Z613,Z3944,Z613,Z613⟩,Z1389,(R (R Z2169 u110 110) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4027,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3712,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4166,Z1045,Z1045⟩,Z1783,(R u52 Z2651 52)⟩,⟨⟨Z469,Z3879,Z469,Z469⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1962 7),Z2823⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3966,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1417,Z2251,Z3257⟩,⟨⟨Z866,Z4049,Z866,Z866⟩,Z1576,(R Z2429 u112 112),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4089,Z925,Z925⟩,Z1661,(R u121 Z2516 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3778,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1836,(R Z2725 u61 61)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,(R Z1295 u58 58),Z2005,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R u46 Z2285 46),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z970 52),Z4121,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1718,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3816,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1883,Z2760⟩,⟨⟨Z578,Z3929,Z578,Z578⟩,(R u91 Z1359 91),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4012,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1499,(R u48 (R u46 Z2341 46) 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3661,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4148,Z1013,Z1013⟩,Z1751,Z2632⟩,⟨⟨Z443,Z3861,Z443,Z443⟩,(R Z1186 u56 56),(R u46 (R u6 Z1920 6) 46),(R u120 Z2791 120)⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,(R u32 Z1393 32),(R (R Z2193 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4032,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1536 32),Z2395,Z3434⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3719,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1054 u69 69),Z1794,(R u52 Z2661 52)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1971 7),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z673 70),Z3970,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z875,Z4054,Z875,Z875⟩,(R u32 Z1589 32),(R Z2433 u112 112),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z4061,Z886,Z886⟩,(R (R u32 Z1610 32) u64 64),Z2488⟩,⟨⟨(R u7 Z297 7),Z3742,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),Z1799,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z501,Z3896,Z501,Z501⟩,Z1269,Z1979,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2269,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z933 91),Z4107,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3789,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),(R Z1850 u116 116),Z2738⟩,⟨⟨(R Z553 u44 44),Z3916,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1317 u122 122),(R u120 Z2043 120),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3629,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4127,Z982,Z982⟩,Z1727,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1892,(R Z2776 u56 56)⟩,⟨⟨Z599,Z3936,Z599,Z599⟩,(R (R u91 Z1372 91) u123 123),(R u46 Z2135 46),Z3097⟩,⟨⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u46 Z2354 46),Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3689,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4155,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z454,Z3868,Z454,Z454⟩,Z1216,(R u70 Z1938 70),Z2797⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,(R u91 Z1404 91),Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4039,Z847,Z847⟩,Z1549,Z2419,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z4080,Z895,Z895⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z303 71),Z3759,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),(R Z1821 u44 44),Z2704⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,Z1275,(R u71 Z1994 71),Z2844⟩,⟨⟨(R u7 Z701 7),Z3981,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,(R Z2274 u112 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3598,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z942 91),Z4112,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1696,Z2537⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3800,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1864,(R Z2748 u125 125)⟩,⟨⟨Z563,Z3920,Z563,Z563⟩,(R Z1321 u122 122),(R u57 Z2070 57),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u32 Z745 32),Z4003,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,(R u48 (R u46 Z2330 46) 48),Z3359⟩⟩,⟨⟨⟨Z164,Z3639,Z164,Z164⟩,⟨(R Z1000 u116 116),Z4133,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,(R u71 Z1153 71),(R Z1902 u69 69),(R u120 Z2782 120)⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,(R u32 Z1386 32),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z814,Z4023,Z814,Z814⟩,Z1526,(R u48 Z2387 48),Z3417⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1777,(R Z2646 u123 123)⟩,⟨⟨Z463,Z3876,Z463,Z463⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2818⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1411 91),(R (R Z2219 u105 105) u123 123),Z3245⟩,⟨⟨Z858,Z4045,Z858,Z858⟩,(R u91 Z1572 91),Z2424,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4085,Z911,Z911⟩,(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z311 71),Z3773,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1079,Z1830,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z516 91),Z3904,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2850⟩,⟨⟨(R u71 Z714 71),Z3987,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R u46 Z2280 46),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3615,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z963,Z4117,Z963,Z963⟩,Z1710,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z377 1),Z3806,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),(R Z1875 u5 5),Z2753⟩,⟨⟨Z575,Z3926,Z575,Z575⟩,(R u91 Z1353 91),(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4009,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1494 32),(R u46 Z2335 46),Z3376⟩⟩,⟨⟨⟨Z190,Z3654,Z190,Z190⟩,⟨Z1004,Z4138,Z1004,Z1004⟩,Z1746,(R u52 Z2600 52)⟩,⟨⟨Z437,Z3858,Z437,Z437⟩,Z1163,(R u6 Z1912 6),Z2787⟩,⟨⟨Z616,Z3945,Z616,Z616⟩,Z1390,Z2170,Z3199⟩,⟨⟨(R u65 Z828 65),Z4029,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3427⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3713,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4167,Z1048,Z1048⟩,Z1784,(R u52 Z2655 52)⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2824⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z868,Z4051,Z868,Z868⟩,(R u91 Z1578 91),(R Z2430 u112 112),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z926 91),Z4102,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1670 65),(R u121 Z2519 121)⟩,⟨⟨Z315,Z3780,Z315,Z315⟩,(R u70 Z1093 70),Z1840,(R Z2726 u61 61)⟩,⟨⟨Z533,Z3908,Z533,Z533⟩,Z1301,Z2011,(R u120 Z2893 120)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2289,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4122,Z972,Z972⟩,Z1721,Z2573⟩,⟨⟨(R u1 Z386 1),Z3817,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z1884,Z2761⟩,⟨⟨Z579,Z3930,Z579,Z579⟩,(R u91 Z1360 91),Z2086,(R u121 Z2943 121)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4013,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1500,(R u48 (R u46 Z2342 46) 48),Z3384⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z4150,Z1017,Z1017⟩,Z1754,Z2633⟩,⟨⟨Z446,Z3862,Z446,Z446⟩,(R u120 Z1193 120),(R u6 Z1921 6),(R u120 Z2792 120)⟩,⟨⟨Z625,Z3951,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2194 u44 44) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4034,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1537 32),Z2396,Z3437⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3721,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1055 u69 69),Z1795,(R u52 Z2662 52)⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1973 7),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z676 70),Z3973,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,Z2259,Z3291⟩,⟨⟨Z878,Z4056,Z878,Z878⟩,(R u32 Z1590 32),(R u48 (R u46 Z2437 46) 48),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z4062,Z889,Z889⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3746,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1800,Z2700⟩,⟨⟨(R u91 Z503 91),Z3897,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1271,(R u71 Z1988 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z695 7),Z3978,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u61 61),(R Z2270 u112 112),Z3317⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u91 Z935 91),Z4108,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1685 65),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3793,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),(R Z1851 u116 116),Z2739⟩,⟨⟨Z556,Z3917,Z556,Z556⟩,(R Z1318 u122 122),(R u120 Z2049 120),(R u120 Z2905 120)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,Z4129,Z989,Z989⟩,Z1730,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3833,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),Z1895,(R Z2779 u56 56)⟩,⟨⟨(R Z601 u5 5),Z3937,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2141 u44 44) u58 58),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4020,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2382,Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3690,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,Z1769,(R Z2643 u116 116)⟩,⟨⟨Z457,Z3873,Z457,Z457⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2804⟩,⟨⟨(R u6 Z635 6),Z3958,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),Z2205,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,Z1550,Z2420,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4081,Z896,Z896⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z308 71),Z3760,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1826,Z2707⟩,⟨⟨(R u91 Z510 91),Z3901,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1277,(R u71 Z1997 71),Z2845⟩,⟨⟨(R u7 Z703 7),Z3982,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R Z2275 u112 112),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3610,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4113,Z947,Z947⟩,Z1701,Z2541⟩,⟨⟨Z368,Z3801,Z368,Z368⟩,(R u7 Z1113 7),Z1866,(R Z2750 u125 125)⟩,⟨⟨Z568,Z3921,Z568,Z568⟩,(R u91 Z1349 91),(R u57 Z2072 57),(R u120 Z2909 120)⟩,⟨⟨(R u48 Z746 48),Z4004,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R u48 (R u46 Z2331 46) 48),Z3372⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨(R Z1001 u116 116),Z4134,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1741,Z2594⟩,⟨⟨Z427,Z3840,Z427,Z427⟩,(R u71 Z1155 71),(R Z1903 u69 69),(R u120 Z2783 120)⟩,⟨⟨Z610,Z3942,Z610,Z610⟩,(R u32 Z1387 32),(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3422⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,Z1778,(R u52 Z2649 52)⟩,⟨⟨Z466,Z3877,Z466,Z466⟩,(R u57 Z1235 57),(R Z1952 u110 110),Z2820⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3962,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1415,(R (R Z2220 u105 105) u123 123),Z3246⟩,⟨⟨Z860,Z4046,Z860,Z860⟩,(R u91 Z1573 91),Z2425,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u27 27),Z4087,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z312 71),Z3775,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1832,(R Z2722 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3905,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2858⟩,⟨⟨(R u71 Z717 71),Z3988,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R u46 Z2281 46),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z964 52),Z4118,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1715,(R u52 Z2557 52)⟩,⟨⟨(R u1 Z379 1),Z3809,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1880,Z2758⟩,⟨⟨Z576,Z3927,Z576,Z576⟩,(R u91 Z1354 91),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4010,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1496 32),(R u46 Z2337 46),Z3378⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3656,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1005,Z4139,Z1005,Z1005⟩,Z1747,Z2606⟩,⟨⟨Z440,Z3859,Z440,Z440⟩,(R u32 Z1168 32),(R u46 (R u6 Z1914 6) 46),Z2788⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,Z1391,(R (R Z2191 u44 44) u59 59),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4030,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2393,Z3432⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3716,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1051 u69 69),Z1786,(R u52 Z2656 52)⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R u121 Z1251 121),(R u7 Z1967 7),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z872,Z4052,Z872,Z872⟩,(R u91 Z1579 91),(R Z2431 u112 112),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4103,Z928,Z928⟩,(R u65 Z1673 65),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3783,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),(R Z1846 u116 116),Z2729⟩,⟨⟨(R Z550 u44 44),Z3911,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1306,(R u48 Z2016 48),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2294,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z4123,Z978,Z978⟩,Z1722,Z2574⟩,⟨⟨(R u65 Z396 65),Z3820,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1886,Z2762⟩,⟨⟨Z580,Z3933,Z580,Z580⟩,(R u91 Z1365 91),Z2117,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4014,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1506,(R u48 (R u46 Z2343 46) 48),Z3385⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3665,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4151,Z1019,Z1019⟩,Z1757,Z2636⟩,⟨⟨Z448,Z3863,Z448,Z448⟩,(R u120 Z1196 120),(R u46 (R u6 Z1923 6) 46),(R u120 Z2793 120)⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨(R u65 Z837 65),Z4036,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1538 32),Z2398,Z3439⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3722,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1057,Z1796,(R u52 Z2663 52)⟩,⟨⟨(R Z495 u27 27),Z3885,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1974 7),(R u120 Z2836 120)⟩,⟨⟨(R Z682 u110 110),Z3974,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1440,Z2263,(R u120 Z3292 120)⟩,⟨⟨Z880,Z4057,Z880,Z880⟩,(R u32 Z1601 32),(R u48 (R u46 Z2439 46) 48),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z4078,Z892,Z892⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z301 71),Z3756,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),(R u52 Z1811 52),Z2701⟩,⟨⟨Z504,Z3898,Z504,Z504⟩,Z1272,(R u71 Z1991 71),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z697 7),Z3979,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R Z2271 u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3594,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z4110,Z937,Z937⟩,(R Z1687 u105 105),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3794,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1852,Z2745⟩,⟨⟨Z557,Z3918,Z557,Z557⟩,(R Z1319 u122 122),(R Z2059 u112 112),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,Z1486,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4130,Z998,Z998⟩,Z1731,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z417 u105 105),Z3835,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R u120 Z2780 120)⟩,⟨⟨(R Z602 u5 5),Z3938,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1374 91) u123 123),Z2158,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z809 1),Z4021,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R u48 Z2383 48),Z3413⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4157,Z1034,Z1034⟩,Z1774,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2806⟩,⟨⟨(R u6 Z638 6),Z3959,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z854,Z4042,Z854,Z854⟩,(R Z1560 u27 27),Z2421,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3557,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4083,Z897,Z897⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z309 71),Z3762,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1827,Z2710⟩,⟨⟨(R u91 Z512 91),Z3902,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1286,(R u71 Z1999 71),Z2847⟩,⟨⟨(R u7 Z704 7),Z3983,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,Z2276,Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4114,Z951,Z951⟩,Z1705,Z2548⟩,⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1869,(R Z2751 u125 125)⟩,⟨⟨Z569,Z3922,Z569,Z569⟩,(R u91 Z1350 91),(R u57 Z2074 57),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4005,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1492 32),(R u48 (R u46 Z2332 46) 48),Z3373⟩⟩,⟨⟨⟨Z188,Z3645,Z188,Z188⟩,⟨(R Z1002 u116 116),Z4135,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1742,(R u52 Z2595 52)⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,(R u71 Z1156 71),(R Z1904 u69 69),Z2784⟩,⟨⟨Z612,Z3943,Z612,Z612⟩,(R u32 Z1388 32),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u46 Z3178 46)⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4165,Z1043,Z1043⟩,Z1780,(R u52 Z2650 52)⟩,⟨⟨Z468,Z3878,Z468,Z468⟩,(R Z1237 u27 27),Z1958,Z2821⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3965,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1416,(R (R Z2222 u105 105) u123 123),Z3247⟩,⟨⟨Z863,Z4047,Z863,Z863⟩,Z1575,Z2427,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z924 u27 27),Z4088,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1656 1),Z2511⟩,⟨⟨(R u71 Z313 71),Z3776,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1834,(R Z2724 u61 61)⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R u46 Z2283 46),Z3328⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u52 Z967 52),Z4120,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1716,Z2560⟩,⟨⟨(R u1 Z382 1),Z3810,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1881,Z2759⟩,⟨⟨Z577,Z3928,Z577,Z577⟩,(R u91 Z1356 91),(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨Z766,Z4011,Z766,Z766⟩,(R u32 Z1497 32),(R u48 (R u46 Z2340 46) 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3660,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z4147,Z1006,Z1006⟩,Z1748,(R Z2620 u59 59)⟩,⟨⟨Z442,Z3860,Z442,Z442⟩,(R u32 Z1174 32),(R u6 Z1915 6),(R u120 Z2790 120)⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,(R u32 Z1392 32),(R Z2192 u44 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4031,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2394,Z3433⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3718,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1053 u69 69),Z1789,(R u52 Z2657 52)⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,(R u121 Z1252 121),(R u7 Z1968 7),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z670 70),Z3969,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2257,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z873,Z4053,Z873,Z873⟩,(R Z1584 u96 96),(R Z2432 u112 112),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3581,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z929 91),Z4104,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1676 65),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3786,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),(R Z1848 u116 116),Z2732⟩,⟨⟨(R Z551 u44 44),Z3912,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1307,(R Z2034 u56 56),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),(R Z2302 u61 61),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3623,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4125,Z979,Z979⟩,Z1724,Z2577⟩,⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1889,Z2770⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,(R (R u91 Z1370 91) u123 123),(R u46 Z2122 46),Z3052⟩,⟨⟨Z792,Z4015,Z792,Z792⟩,Z1512,(R u48 (R u46 Z2345 46) 48),Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3670,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4152,Z1022,Z1022⟩,Z1760,Z2639⟩,⟨⟨Z450,Z3864,Z450,Z450⟩,(R u120 Z1202 120),(R u46 (R u6 Z1925 6) 46),(R u120 Z2794 120)⟩,⟨⟨(R Z628 u69 69),Z3955,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1399 u27 27),(R Z2196 u59 59),Z3231⟩,⟨⟨Z840,Z4037,Z840,Z840⟩,(R u32 Z1543 32),Z2399,Z3441⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3724,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),Z1797,(R u52 Z2667 52)⟩,⟨⟨(R Z498 u27 27),Z3886,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u121 Z1260 121),(R u7 Z1977 7),(R u120 Z2837 120)⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,Z1445,Z2264,(R u120 Z3295 120)⟩,⟨⟨Z882,Z4058,Z882,Z882⟩,(R u32 Z1608 32),(R u48 (R u46 Z2450 46) 48),Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454614 ok2454614)
