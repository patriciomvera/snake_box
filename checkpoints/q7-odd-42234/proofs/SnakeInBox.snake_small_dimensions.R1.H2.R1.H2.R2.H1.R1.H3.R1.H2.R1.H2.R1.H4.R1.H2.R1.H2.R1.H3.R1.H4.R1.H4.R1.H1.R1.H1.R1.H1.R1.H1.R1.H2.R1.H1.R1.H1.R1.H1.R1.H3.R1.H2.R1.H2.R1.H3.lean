import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2473860 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 6912532515) (lf 138550545711156) (lf 6912532515) (lf 6912532515)) (lf 35738356162593) (lf 6778806307)) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 127007486173379) (lf 136904835915945)) (node (node (lf 1253401) (lf 1105925) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 16040730831) (lf 131407344877774)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 14832853195) (lf 3227907))) (node (node (node (lf 73733) (lf 3424567) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 126456722931776) (lf 26940786647049) (lf 26940786647049)) (lf 7121298999747529801888) (lf 13134550210374361710628)) (node (node (lf 1450129) (lf 3195235) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 7969822190145161560200) (lf 589829) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543157) (lf 14027423888) (lf 811059)) (node (node (lf 87045020344130017658339344) (lf 14362484822) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 68725718605853) (lf 3260685))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 128657088397396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630403) (lf 13208337187768711561254)) (node (node (lf 46731190509587) (lf 3309933) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 5167996997) (lf 8389500973)) (node (node (lf 4093878299) (lf 16912449541) (lf 4093878299) (lf 4093878299)) (lf 35737953443865) (lf 1531274456545656852) (lf 1153058409375531192)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 1135028616763703452) (lf 3227927))) (node (node (node (lf 1679505) (lf 3490121) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 7047274537)) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417827) (lf 15906480325) (lf 1957999)) (node (node (lf 12684861589) (lf 1105992) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 516155) (lf 122610245099727) (lf 3277089)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 7181459523)) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 1035945575395639430) (lf 136355080093864)) (node (node (lf 10330428900450345598996) (lf 1089553) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4228325415) (lf 16040714439) (lf 7449976937)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 14967070875) (lf 3416479))) (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 14227767368) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 128108474179749)) (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 12175328519692063694914) (lf 130857655943338)) (node (node (lf 10404369013426501148690) (lf 14362001413) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362543145) (lf 1745043) (lf 206716307046456)) (node (node (lf 864779649745649808) (lf 15302008932) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187765) (lf 8389369933) (lf 3211535))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 125358687682646) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 130857454854342)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 6241787981) (lf 139104127639781)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 14832803989) (lf 208915598770236)) (node (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 6376087639) (lf 3424537))) (node (node (node (lf 1417373) (lf 3260747) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 8121032805)) (node (node (lf 47830433718291) (lf 3506553) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 5436465227) (lf 909415)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 136354006221012) (lf 770110)) (node (node (lf 125906229469349) (lf 136350717116456) (lf 125906229469349) (lf 125906229469349)) (lf 516127) (lf 6376104017) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 128655343566906) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691323553) (lf 57731139264549)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 44535120437257) (lf 59930565173291)) (node (node (lf 119307280507029) (lf 11274616837) (lf 119307280507029) (lf 119307280507029)) (lf 3422871575) (lf 5436465225) (lf 7449944113)) (node (node (lf 8191210140627843104918) (lf 12483436602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 6241869909) (lf 3547567))) (node (node (node (lf 73735) (lf 3178813) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 15435874376) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 127558718357668)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 129206375243971) (lf 7315742797)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 1794243) (lf 141303956185305)) (node (node (lf 2885984291) (lf 15704662122) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 105181121517887267174711324) (lf 3326223))) (node (node (node (lf 237585) (lf 3162439) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 55530505183301) (lf 130857387475110)) (node (node (lf 99516071190675) (lf 3539313) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 7315628109) (lf 139104127639725)) (node (node (lf 85837127663781805736280084) (lf 11275395112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 1761367) (lf 141304224653501)) (node (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 6376054815) (lf 3162395))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (lf 4094042157) (lf 47834058006599) (lf 66527500738601)) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (lf 33538661720085) (lf 5302214727) (lf 909359)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 52233044189259) (lf 141304224751809)) (node (node (lf 8412526037914533249156) (lf 12080185396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105565935583390) (lf 193520355475536) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 59930430971973)) (node (node (lf 401425) (lf 3473761) (lf 401425) (lf 401425)) (lf 4228243499) (lf 12101532530700077023240) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 12482723845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674166186006) (lf 5436448841) (lf 13577299093589848621104)) (node (node (lf 35736342732825) (lf 1187912) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 51133398294605) (lf 3227913))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 117661971955796) (lf 128104984289445) (lf 128104984289445)) (lf 13356277955) (lf 56631493189671)) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 129207314768067) (lf 8389501029)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 51132995510293) (lf 140754200363224)) (node (node (lf 3422871587) (lf 16912621692) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 139103053717709) (lf 3227925))) (node (node (node (lf 630829) (lf 3375433) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 136354072559706) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 57731273498697)) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 15906480331) (lf 1135037413930598572)) (node (node (lf 14832345243) (lf 12483354682) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 4362592287) (lf 6376087631) (lf 3440925))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (lf 7315365933) (lf 56630687948871) (lf 7047028777)) (node (node (lf 118208171548823) (lf 3473789) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 7449731143) (lf 7449927759)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 104466222637210) (lf 12765570287955624935450) (lf 3162371)) (node (node (lf 2751782947) (lf 125356405981236) (lf 2751782947) (lf 2751782947)) (lf 35738356260921) (lf 193520221159456) (lf 3457321))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 105565599039546) (lf 6912598055) (lf 6912598055)) (lf 96716463925156082222497824) (lf 7181492323)) (node (node (lf 1695889) (lf 3473751) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 127008023044291) (lf 136904835899561)) (node (node (lf 18143619768341) (lf 1089543) (lf 18143619768341) (lf 18143619768341)) (lf 101167217803412) (lf 13893198023) (lf 131407344877742)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 14832853147) (lf 3260675))) (node (node (node (lf 172037) (lf 3473719) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 128655746220096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545776) (lf 13134568226422339960868)) (node (node (lf 1712273) (lf 3309923) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 58829979639883) (lf 130857723322570)) (node (node (lf 1269787) (lf 1089608) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 1761493) (lf 24831082546)) (node (node (lf 106113677910169) (lf 14630469649) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 6241820749) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 136353669906516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1663171) (lf 13208364209916567142438)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 6241755211) (lf 68726792429645)) (node (node (lf 6241361947) (lf 16912523388) (lf 6241361947) (lf 6241361947)) (lf 66524816023593) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 93469629776035) (lf 10201137176) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 1135028616763637916) (lf 3277079))) (node (node (node (lf 1286277) (lf 3539273) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 138553766936676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 954875284410613892) (lf 66527500755017)) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417811) (lf 15906611405) (lf 7449960551)) (node (node (lf 14832345237) (lf 14227767303) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 119311441764505) (lf 7449862207)) (node (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (lf 4228341807) (lf 122610245099679) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 7181459491)) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 44535120453701) (lf 136355080077480)) (node (node (lf 10330428896601853558792) (lf 1187973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228325399) (lf 16040845519) (lf 7449976913)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 14698504347) (lf 3449251))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 14362001480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602263833815416992) (lf 130307497435301)) (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 120410416455883) (lf 1941613)) (node (node (lf 102815008792731) (lf 14362386518) (lf 102815008792731) (lf 102815008792731)) (lf 4362543129) (lf 1794263) (lf 25233924152)) (node (node (lf 864779649611399312) (lf 15435874321) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115557187757) (lf 8389369885) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3195205) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 126458199326806) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 130857454854310)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 7315529805) (lf 130307900350669)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 119311307415701) (lf 208915598639164)) (node (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 6376087631) (lf 3473689))) (node (node (node (lf 1679517) (lf 3293515) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 136355146301546) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 7047258185)) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (lf 29140480991253) (lf 5436465223) (lf 7449927759)) (node (node (lf 2214846491) (lf 14630469639) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 119311374647448) (lf 7382745150)) (node (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 6376103969) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 1035923583082487942) (lf 136351925076026) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744817) (lf 59930162520133)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 12101532530700077023300) (lf 61030076801067)) (node (node (lf 88520954912905) (lf 11275378728) (lf 88520954912905) (lf 88520954912905)) (lf 4228177943) (lf 5436465225) (lf 7449747505)) (node (node (lf 1318945) (lf 12885426193) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 6241869901) (lf 3383707))) (node (node (node (lf 188423) (lf 3195197) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 15704342600) (lf 101716705222823) (lf 101716705222823)) (lf 6644342851) (lf 129757741613220)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 129207314784459) (lf 7315742765)) (node (node (lf 120409073901723) (lf 15301910628) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 1794195) (lf 141303956185273)) (node (node (lf 3422855203) (lf 16643981329) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 139103053766869) (lf 3522835))) (node (node (node (lf 368657) (lf 3211591) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 125358956118106) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 1908841)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 864788446912544912) (lf 100344827939109294114947140) (lf 139104127590605)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 188022797295686) (lf 141304224522429)) (node (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 778319) (lf 3195163))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (lf 7315267629) (lf 56630151028807) (lf 57731139051561)) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608782372) (lf 6375989323) (lf 7449960551)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 52233044189211) (lf 17249042680)) (node (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105565935485086) (lf 193520355475488) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 31338833174565) (lf 117660629778496) (lf 31338833174565) (lf 31338833174565)) (lf 141300197728433) (lf 59930162274341)) (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (lf 7449468971) (lf 12101532530700077006856) (lf 13355938164155175485482)) (node (node (lf 7969714099905612644488) (lf 12483338298) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973103722518) (lf 663629) (lf 1657385143260282928)) (node (node (lf 2214830105) (lf 14227767313) (lf 2214830105) (lf 2214830105)) (lf 68723839311917) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 119860995244116) (lf 128104447385737) (lf 128104447385737)) (lf 13624713411) (lf 61029808136231)) (node (node (lf 29138736029715) (lf 3391851) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 981897982156300482) (lf 7315693645)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 186923151433796) (lf 140754200363192)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 139103053717661) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3408201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 138553095848026) (lf 129205167055019) (lf 129205167055019)) (lf 97926681115943859833552900) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 14027432133) (lf 1067481769849749676)) (node (node (lf 10805813397) (lf 12885426183) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 14564384967) (lf 140754468700348)) (node (node (lf 99517145063587) (lf 11274879016) (lf 99517145063587) (lf 99517145063587)) (lf 532543) (lf 6376087583) (lf 3178785))) (node (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (lf 11879686315) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608667668) (lf 7449862223) (lf 7449927727)) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 1558296054712582170) (lf 3187075)) (node (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260913) (lf 6913040483) (lf 3506473))))) (node (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 12482838586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568176) (lf 6913024067)) (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 127008023109831) (lf 136355080093924)) (node (node (lf 18143619768329) (lf 1106053) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 16040714443) (lf 131407344681134)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 121510733373595) (lf 3326211))) (node (node (node (lf 303109) (lf 3506487) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 136352327729216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545760) (lf 130307766132933)) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 10404224882845128286226) (lf 14227767301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639449) (lf 1794261) (lf 2039929)) (node (node (lf 106113677893785) (lf 14630920282) (lf 106113677893785) (lf 106113677893785)) (lf 95509714830349899919622172) (lf 8389369941) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 138552693194836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 131407277777063)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 4362477613) (lf 7315497035) (lf 68726792429613)) (node (node (lf 2214830101) (lf 139271) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 14564368581) (lf 68726792364093)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 1135028616360984732) (lf 3375385))) (node (node (node (lf 1417349) (lf 3162443) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 66527500754985)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 8707854109071898132676) (lf 909419)) (node (node (lf 14832607389) (lf 14228185172) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 136903762043033) (lf 901214)) (node (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 122610177917086) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 106993846205060452603936802)) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 40136939708425) (lf 1925227)) (node (node (lf 10330428900450345598984) (lf 10200743941) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228276263) (lf 8781650092566125297862) (lf 7449976881)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 999920078253801626) (lf 3482023))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 14630469704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 129757943210180)) (node (node (lf 1812127763) (lf 3506533) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 129206509478091) (lf 7315742821)) (node (node (lf 102814874558611) (lf 14630469637) (lf 102814874558611) (lf 102814874558611)) (lf 8120705081) (lf 1761475) (lf 206716307046456)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 68725718556749) (lf 3260687))) (node (node (node (lf 684626317392527492) (lf 3227973) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783114616866) (lf 128657222615126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 1071984270166769830)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 6241755205) (lf 130307900350637)) (node (node (lf 6241361941) (lf 10201653272) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 121510330671253) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 778331) (lf 3490073))) (node (node (node (lf 1679533) (lf 3342667) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 138554169589866) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 7047258153)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286629) (lf 6376005711) (lf 7449927727)) (node (node (lf 2214846487) (lf 14630838362) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 136354006220952) (lf 7382745150)) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 6376005665) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 138550948364346) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744801) (lf 59930162520101)) (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (lf 7449485359) (lf 12101424440460528091144) (lf 13355938164705535475786)) (node (node (lf 119307817394325) (lf 12080021509) (lf 119307817394325) (lf 119307817394325)) (lf 1396149973103820838) (lf 663631) (lf 1657385143260479568)) (node (node (lf 2214846489) (lf 12886089792) (lf 2214846489) (lf 2214846489)) (lf 35738221977645) (lf 8389369947) (lf 3178761))) (node (node (node (lf 319495) (lf 3277117) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 16643981384) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 1062977070777794724)) (node (node (lf 1220755) (lf 3424615) (lf 1220755) (lf 1220755)) (lf 16040583343) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 15435874309) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 981902380739608722) (lf 141303956054201)) (node (node (lf 6644080675) (lf 16644186232) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 139103053766861) (lf 3178773))) (node (node (node (lf 630801) (lf 3227975) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 126458467762266) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 7047274597)) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 864788446778294416) (lf 13758980293) (lf 139104127590573)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 188022797295638) (lf 139104127525053)) (node (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 778271) (lf 3244315))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (lf 4094009381) (lf 56630687899719) (lf 8121032777)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608782356) (lf 7449731147) (lf 7449960527)) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 1558297154291458122) (lf 17249042624)) (node (node (lf 8412526040113757855876) (lf 117659824472116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015844126878) (lf 1585318752055590944) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 119859653066816) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728417) (lf 13134568226422340206660)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 1663051) (lf 131407546245323)) (node (node (lf 7969822186296669536392) (lf 12885426181) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149972701069334) (lf 663625) (lf 1657385142991847472)) (node (node (lf 4362346525) (lf 14228267092) (lf 4362346525) (lf 4362346525)) (lf 68723839311901) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 1614019) (lf 13208364209916567371846)) (node (node (lf 46730922074131) (lf 3441003) (lf 46730922074131) (lf 46730922074131)) (lf 3288719401) (lf 1053955576194228418) (lf 7315693613)) (node (node (lf 2214830107) (lf 16643981317) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 186923151433748) (lf 140754200232120)) (node (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 1135028616763703500) (lf 3162391))) (node (node (node (lf 1286289) (lf 3424585) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 126459138850916) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 8121032807)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 12684894365) (lf 12886007872) (lf 12684894365) (lf 12684894365)) (lf 864792845361676440) (lf 122610110881991) (lf 1153060608667254972)) (node (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 6376054863) (lf 3211553))) (node (node (node (lf 9961593105864873607174) (lf 3359063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 963853893275631750) (lf 3539325) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916265447589) (lf 14027448519) (lf 131407411994831)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 1558297154224209946) (lf 3195139)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 7181475939) (lf 3522857))))) (node (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568160) (lf 6913024035)) (node (node (lf 1433735) (lf 3539287) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 963883583311200390) (lf 128108541542568)) (node (node (lf 31338296188951) (lf 1187845) (lf 31338296188951) (lf 31338296188951)) (lf 846777897163456660) (lf 14966972615) (lf 131407076245678)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 14967070923) (lf 3350935))) (node (node (node (lf 565253) (lf 3522871) (lf 565253) (lf 565253)) (node (lf 89464347790445215167578120) (lf 138551351017536) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595480224) (lf 130307766132901)) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 12175328513094859710530) (lf 129758144315562)) (node (node (lf 10404368998033204142098) (lf 14228168788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639541) (lf 1745091) (lf 25233924200)) (node (node (lf 725166411895472272) (lf 15301640209) (lf 725166411895472272) (lf 725166411895472272)) (lf 95509714816837451367415836) (lf 6241820701) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 119861129461846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 128108608413863)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 4362477609) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 4093911069) (lf 1187847) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14564368533) (lf 208915598770268)) (node (node (lf 29139809902627) (lf 117657945423896) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 1826911) (lf 3408153))) (node (node (node (lf 1679493) (lf 3195211) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 136354877866086) (lf 3288703019) (lf 3288703019)) (lf 1026937276495052932) (lf 57731273269289)) (node (node (lf 1677910035) (lf 3473785) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 1695823) (lf 7449960495)) (node (node (lf 8117414157133615939732) (lf 14362001415) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 136903762026649) (lf 901182)) (node (node (lf 125905692598437) (lf 128654135607336) (lf 125905692598437) (lf 125905692598437)) (lf 516143) (lf 122609909481630) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 126456320278586) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744825) (lf 1876069)) (node (node (lf 1695919) (lf 3178845) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 57729796874311) (lf 61030211084363)) (node (node (lf 10330428900450345582600) (lf 10201636888) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228276247) (lf 1712209) (lf 7449944145)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 1810525) (lf 3514795))) (node (node (node (lf 1613957) (lf 3522875) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 15301640264) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 129757943210148)) (node (node (lf 10109040946669330530323) (lf 3539301) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16040452267) (lf 120410282221763) (lf 8389501035)) (node (node (lf 120409073885339) (lf 14630821978) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 1761427) (lf 206716307046456)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 68725718556701) (lf 3293455))) (node (node (node (lf 756683911430455428) (lf 3293509) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 46734412161093) (lf 127558852591782)) (node (node (lf 83418980732527781374738436) (lf 3506545) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 7315497029) (lf 139104127639757)) (node (node (lf 6241624093) (lf 11274616839) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 990910679573102740) (lf 141304224653533)) (node (node (lf 55528357437477) (lf 128653061865496) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 778327) (lf 3522841))) (node (node (node (lf 918828892453732484) (lf 3457357) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 66527500738633)) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (lf 31339638464533) (lf 7449747535) (lf 909391)) (node (node (lf 4228128799) (lf 15301640199) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 1794139) (lf 7382745150)) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105565935583406) (lf 6241787937) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 12885491776) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 55531981545509)) (node (node (lf 270353) (lf 3440993) (lf 270353) (lf 270353)) (lf 3154468903) (lf 12101532526851584983048) (lf 13355938164705535475754)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820822) (lf 5436448841) (lf 1657385143260479536)) (node (node (lf 4362346527) (lf 589841) (lf 4362346527) (lf 4362346527)) (lf 35738221977629) (lf 6241869853) (lf 3211529))) (node (node (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 16912449608) (lf 128105521160359) (lf 128105521160359)) (lf 6644392003) (lf 1892455)) (node (node (lf 1269907) (lf 3457383) (lf 1269907) (lf 1269907)) (lf 8781505959783715651750) (lf 129207314800843) (lf 59930565189677)) (node (node (lf 837756402579759250) (lf 15436128358) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 1744981) (lf 136904835801273)) (node (node (lf 2886000675) (lf 16912449553) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 139103053766813) (lf 3195157))) (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 128657491050586) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 14832738507) (lf 1135037413930598604)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 188022327394326) (lf 140754468831452)) (node (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592303) (lf 6376087639) (lf 3277083))) (node (node (node (lf 385031) (lf 3473749) (lf 385031) (lf 385031)) (lf 7315234853) (lf 56630687883331) (lf 8121032745)) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 6375989319) (lf 7449960495)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 1558297154291458074) (lf 17249009856)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 193520355377184) (lf 3424553)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 125357211287616) (lf 57727112241189) (lf 57727112241189)) (lf 141300197630113) (lf 13134568226422340206628)) (node (node (lf 1319057) (lf 3539297) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 50032947060803) (lf 131407546245291)) (node (node (lf 7969822190145161576584) (lf 12885991488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 14027440272) (lf 1657384043480219696)) (node (node (lf 4362346521) (lf 14362001425) (lf 4362346521) (lf 4362346521)) (lf 68723570810925) (lf 68725718605901) (lf 3244301))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 126458065109076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 13208364209916567371814)) (node (node (lf 29139004465171) (lf 3457387) (lf 29139004465171) (lf 29139004465171)) (lf 4362477615) (lf 1679437) (lf 8389501005)) (node (node (lf 1946378261) (lf 16644087928) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 186922681532436) (lf 136904768684216)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 995415378645057692) (lf 3211543))) (node (node (node (lf 1417361) (lf 3457353) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 128658162139236) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 7047274569)) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 483379) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 14832378013) (lf 589831) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 999917878962077846) (lf 139104060407996)) (node (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 6376054815) (lf 3244321))) (node (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366442524836) (lf 14966989007) (lf 131407411994799)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 122610379350171) (lf 3219847)) (node (node (lf 6912548903) (lf 136351522422836) (lf 6912548903) (lf 6912548903)) (lf 35738356228129) (lf 6778806339) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2473860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22025dbc8ff10f92e5e28e8875173e17c25bcc3db16fd2d0657688a4906720cc49a490187ee1dd2083c0ef020d20ce58889308ff323bc41947cd8c0619743c6c4750c79041e3c68107127a0cfc3c7c02500460b5c5a044ef89da13ba3c6c9150f9a00840118107127a0ccc494878f123a2e5c08781930e56239c3c687f91792009401083d106260f8448c83a9084e109415c834916f11f3648a89290f9a24745e78941077e240400f8bb70ed21d941e883e10dca246449c8bd586ee09745424bd3804e008433a8b1e96c3009c0118b6097a30ea417f4bcf820e2f363a187728f9b041c3e64bcb8626102a3e6c93d0f1f0ccc01180210e5623a43c787cd033e043a3d8c07d0f0e1ec25e0c7130bed041e077810697430e3c1b54abb8a3a17da43cc5cf1749041e4948879020e2aec195891d12420c7c01380210e76194c5d08915067624445b28683178224d25d0c31f0e76194c195891d174224842b08925004e008c0108bcb0a8621cc3c4885b163d2f2e2c785a5177e25025e0c9310a3a2c445c8849a97430c7c39e4b939742150a57fc87311ea225255dc02700460cac48e87711282148c49285a50a8621cc3c48895176e17ca43cc92917822aec2b0892512422f2443c83db123921e65a7887310f21e243c7881917261cec57f834d17952e4e42d8b9297970b5c48a4bc9976e1da255dcbc11252009c012802300422f2448e8b99122a0b5c291892505ee204c40c87890f1e1f1c42d8879021e150c49085ef1576126a5e4c92917820f6c2918925004e008c010819f021e1f1c3e487890f1621cc41f8543080e163c2d283810eb625025e3c3db0ed12f0649480e5004e008c5e0891d0ee225045e38561124a24842d2851d0a8621cc3c488950be22ede2e68bb6978f009c01180211242147429189250b4a150c439878910b6225424a85f108d6171c2af4bc585ae0bda5e0c9291782249401380230042067c08787c70f1221cc2a18591176d2f0e28e85c70bed2f062918928977f0efc3ad47fd8f221ff25dec6f90ec91fde47287f697772ed43a54bb996662ba25dbc52b12592c46013802516212ed6545881497672a2c43a4bb18dd217ec31e4baf969e24925d6c5fb0dd2195431f4bab914e1fd25d4c6fb0ecd2e9e2e68ba58dd21d925d1c2b101212e8643a85f9173f1e2c44b4b9d972a20f25cdc5d30bee13be277876497330d3439e4b978f9a1e3c474872a972b23d44094aff804a008c57f4b93804e00843298b1e9723216c453c8f5114d2e3e55187f2971b043c5c5c8e9171322743e6483b903a23fc41d4b878f16238a3e8c8ed0fa12e1647188e5107d1ea603e81270f521f4e47787d297070b1c1164b8187a22dfe2e7876896fb175c5bdc3d10ed12de6111891096ef0ed41bc4b758bae1da25b9c6f10ecd2dc647388b70c7d2dbe1c4874a96db205c1148b6b8f1a1fe25b4c6d500dd2d9e2e98b5e96cb1a045b1c3570e752d862d2854296bf1bbc3b24b5d8df2174c3b24b5b8b8e1d925acc74b16af23845aac8f511e52d4e2b0873e96a3158439e4b4f804e008c29f4b4d8cfa1cfa5a5c34d0e752d2637488a70c7e2d1e3c488b2968b17343b44b0d961a1fe2585cb0b10392d0e370864a90371e4440d4b3d967a21ca5a0c2f7167f204c59ec78911c21caa59dc3c100dd2ce639688e111ea204c17b4b378f1e21e259ac7710e792cce29f88ab9156233443b4b3185ee2cbe43c889d10312cb642d8b2b91ea21ca594c46b0c9d2c9e1a8873e964b180c379863c96471ba43b34b1b8bf62c6a590c6b912612c7e28e849a963b2bb446f4b1b804e00943108ad10e592c6638e8b1791c62c5647288c8962716543a54b118bf61882587c85f161b23344734b0b8f26237c39547ef91ba1fba57fcaff0e752c261b488298f2620a2583c55309f21d92582c2d91607009401182f695e72bcc3fc4b0190c21fea57fc34d05ee245257ec67d0e712bee377876690c31e3c4304af98d921d6257bc6e10ecd215646e885495eb180c3914af38f1a239c3964acf959e204a578c3bf085520163eb88c310092bbe16c838f05e52bb647f88b095d7137c0374ae988a61882573c5fb0c3d2b9635f86c100b52b4e26b8ad295c70a3c1254ae190ca23b44244adf8c6218bc270846295af142456b4add84ba1aa256dc5fd0d5a1a5a56cc2090d02193a45cc8ff11712b5e15a809095ab089445888ff0fe52b4e26c875695a3229c567c8f511c12b3607980f1159522de46688b6959708041018a9395260022564c0b90a792b1e0e28632958b1e344554ac381de0c5a560c1ff06292afe3be8008957b18cc316868303d92aee3298738957314cc298801c956f16d40374ab587722a72559c6a50d520a2c26c806e95631ea4557c05b155b1dfc3ce4aab8dc618fa3bcc77900112aa6004805b0ef223b43cd4aa7862a2a9646f8aa391fe2072550c6690c3d2a7e458863c953b1b44367806e95370ea41bc4a9987c21d9a54bc6b9152b0e643a44a9380fa1df447787a895231dfc547c7a900f92a363a38a8b8f1623da544c8d311fe237a543c43b0d452a16296852f00392a0e104864e950319743944a7f8cd21ca253ec1db060529ee196872a94f319743934a778cba27ea53aca7314ea0cc419681e913b129d618f82ff14e70c9c19689ee94e329c4530865514cd29c6334865d14b9) (ReplayFast.packedGroup 6 0x35de56782f29aeb16ec2dc806e9ae701ac03683c89ae31474371865f0d5e1c526b7c30305fe05840704d6d94220e245114adf95be00bc3184d6b805a07745424c118bf630426b4c8d50e45359e2298a2c9acb07743174ba3807a2e8a6b1c7230c3a2b1446c4d618bf617f45324d5b91da1e9a66bc43b09792d0631e8b410c3932763918c9d0aa531de40489b910e626d44d4858f18ee335c393480990e626d44d48c431a2e16cc4ce8873136a163c4048d089ab30b6417948ab8a7622ac3104d559a62154a596c65508a6124c596853a90e7353c43988791359354e163871e9aa303bc2ab48739a2e356c2d98d511a9e163c4d4899d10e626626a8cd511aaa345c6a7890b129235644dc86c90c5e31946a9864a9ab3345c02e80610e8635626afc6b91abd21d647288749abf114c6aecc1b0a7535566aa8d5b80c2345c02e8d598a4a17126abc7151a3a231a6aac9990cfa26a46a78d170b1e16cc4ce887388a614ec43988f5112a173c6574d53837a2ae2454c8e5115135466348d4f9a2e353629589a09a971b8454c47c991ca1f2266ac6b9176233543a34d4991ca21726a3cc170e8d338e1e88ce29a8b051c2f94d438c061bcc6584d4191ee208418b4827908e209a69fc3e1062d34f635c87469a771b843524d3988a6150a68ec8f51a39326e18f8333193534de61284209a47067c2fc4d17934a163c6918d17136934d623a8d338aa618f4698c8b7110534be68888409a47348c69889a50b9a34bc4ca876918af028404f8c569a63348c3b889951a5f0f6c5a289a49a5b1ae43a388f711ca238c695c6690e4d34a608d89849a4f08243254d258dca2f72691c05d00c2170a690c7050c95347e33e864a9a3b23cc3a34d1b8bae2f1a68cc5cd178d345e4cc8d158b9a32da689c71d1a2323344654d0f8b9a31c2686c5d718e1342e28e84929a131c9c5f1853a9a0f020c030801b037e12ec3534d058e4e340e33189989a0317343b24cff83d233f633f86309987330c3194cfb8d5a33d267cc0ef0656321c1ed8cf7993e0c5a578c0a1013e0d345784535802e006c29a4cf58bfa187a679c67f0c5933c61898642959b0c5c56683148f571eac03e4ceb8cea33ac657448f891e17c2677c6f30ec933b61f0876899d72e7c3974ce991d2339e2fc889b913a226a672c6af0e8d338e072831699c3027c04e83530ace334266fc38f0e9533765db889299b707fc18c4cd994fe335e35c8a8c99ab2bb44784cd391fe2312668c0db0241333e5bd8428999b1cac4da4ccb951a1ca2664c5f30e96331e5aa8894998b0b5c1794cc383d21a22660c3fd0be532fe0e88ae6997b15945ec4cbb96f60de265ccbf50d4532de33a8caf173e1c9a65ac19f0be532ce06482f6996307fc31f4caf8a3a17c25a3c1ff0e4618fc5a388d4904323944104cad8dd21dba45ac8e5116932ae5bd84269953032459ecb3d0a79329e0648ca598321cb2651c3d50ed132861a2872a993f221444e8824993b21fc47a88d49937047c4c24b9f973e238a64cc0c90f2614f264bc47513313256329867d135a07fc649c2c7045532465db88de991f19ec3964c8d80ba242c05a80e28f2721c4077879310fa1552645c2c70e2d3226229853a990f03bc2aa4c858a6604da641cb7913292fbe3378bef15d132061a8873a98ff173c2f84c7d97de187a63dc66918f31cbc568861e95131c8c544872c98ef310c4da4c758dca31ce1ea876698e31b943b24c6f833e2aea636c3330e5531ae1ea8b44908b028404e86530ce2091c4c447918f222112634c9b118cf1b946314c658dc2318e2e7876498c30f6c18a4c5f81de261258fc453163d2a2e54588a898bb147438a4c5b8a3a1c7a62cc32d0e59315e1e883e1084e0ebc4c84c558ce21c9a629c31504321012628c4510c39313e2d28746989b163c3af4c4b8d561d7a5f9c19f17e5312640e88ff0f89311e05c8302988b1ad43a44b15962a1f22621c66f133131063b28c3f8dc2192261ec5fd0d5a19a430e4c3b8d5a18723bec8ef0ef930e628e8abf8dca1c523bfc77f089a2afa558cab100f9202622989988f0f092c21884c10ba6173440484a50f0e21b254fc4750a3a1c5446288ff153d30de16b8316986b1bcc5ee4c33832e0f642054c3186a2091a617c0c505e930b6458879311be1c9a615c383080d30a619c82d907060bca613c2d913211e6e3cd805a984b0f443b34c23982e1d2a546ca8d11c53086064853c983f114c30e4a9195221e723bdc33f0e551de63bd8778983b11d42a94c1b951a21d260cc8e9166e14f260bc8f70f171e2c471872a8f131e244794c1587321d2a609c61d151a22a2608c4530c3a22ac29d4c0f87aa1daa432c8ed10c911a621d84d508d12cee1e18b3a981b2b4c25d4c0b89be118a604cc0913b619b45174c098cf219ac4f14c0598021b4c36a8c04980f18c44994c05956e01bc601c3c30eb530063ab875907822ada5ffc33b17fb010c0874bfb97f628c433989e497f7196432d89da97f3173452c4ab78b6e2ada5fbc3bf06012fd6370876497e70f4c2034bf186721caa5f7cad10e4d1e263c48bed91c21c9a5f5cb870e4d217e466885e97d31aac3164be783ee19425f2c3e116fd2f8e59588e097c30a1c0374bdf8dc22f761ed876697b707dc3254bd986a61cf25ebc3530e752f3e2b2873e979323dc3a3488191ca)) (q (ReplayFast.packedGroup 6 0xac06f40e180560382071c02b01c50b4605082d085ab028416a404b8072012a0d5c09f0355013601c804c84cf099c57141a7813e069a56bc03f15ad03ee01d80fa81fb00ec07e4213807a084a107c03d041d03fe01d80fe88c700bc23142d381420b4a0fac02d03e906a604f81a8842300f41084215807a0852232c02f08c907ce01681f283df00b40f741f1805a07c20f6c02d03d9365604f8d949b6700ac6d94cd789aa335a234c02f08d136fe39082e103aa187a6b5c27b05a52f56365862e95eb067c19b840695232904541c6e50ecd2396242865091ab23d446a8af490fb12dc37e86a2846708cc1e8875d96fe1da46df8a38846708cc3298965133a249c3ae887d1452239451f8a91059a19d43358a43147a0d5c6c9841b11962a0c0468bd50e092a0e048850915052a465148233152228a4119866b147a1d74329835711961cfc4b2899d124e15940268d6b048d22fe46688be9b731e9c3954da987ce1d9a594c1f71651368e0f382469ab71a7c3174a918cea290a472c65f0465232e6318a38902b239440a48bb83ce18ba458c8f5117521f63ae82330ca625944938a290cbe28fc32582090eca17346e1481d8b9e37423aec75d046628a432f8675147e2d94521475d8dc208cc3ae841b0dd228fc3298965124e192c3248db1045e28a43358a3d1b9e10e4318475d8eba08cc37086e514820eb44ce8927075601bc3298a290cd628f4409c6cb0d46135431647a79b5223823aec6e10dd228fc119875d148619d4514479d82b20de23aec2330ca625944ce892706ae108432586491b62082c39f8dcf0906120445842338f4e290c514875d06aa27141a489f30ef6237c47f881d11ce233446588e111ea204c18f887d042e08cc3ce48f3953a1d6211ec25506ed08ce3ae835510fa1b843748a3f11e62914548823d0466192a548c3af133a368a479c7a714861d741aa89c5069227cc3bd88e111ea23cc4cd892512c61bbc3788dd31b822a446ee48e39ab601f23aec7a7148628a439388df11fe207447188e5112e239c46688cb11c223d4479887d133624944b1851d1b7227cc16b83270eba1c5438e82b91b7a108c21483af032629142fb85d31ba51d763d38a4314521c9c47388cd119614746dc89f311c6239444b88e111ea23cc43e899b124a258c4ce89270dc21bc437786e51482371415c82cf0e3e1aac3518dd3148a0ebc3ae842502be135c55b85be9ba737046ef8dd89b8b25944ce8927084610a41d783ad1566064c522825d1b8a17e26dcc87d12ca267449383a90846109415c82cd059e1c7438f8a9b0dc21b94355817f02a62904048806f095a1a8a572c28104c11e7616b89c507ee266c492851d0e2a1c7435582731b7a0b2440688ef0f3a36e46e98ae488b7126424d842f08b5377e2d583a10e9537763a4874707420e7c2d4805a9bb70a8414f83149b830fa45e6c5d50ed121f63d38a43179a0d541a489c513e61dec46f88ff10fa37046eb8a389bb32a445724dd78b9e321a6e0cbcd082e37026e9c0c507420bd26e0cdd31b8137560a682f4989b06fc1bb4bcd8f4e290c5148bcd148a0ebc28e872711ce238c46688e51196225c6ea87150e3a1aac15c8421032631342fc4dd58f4e290c514872711c6239444b88e7119a232c28e83af1ba628e42e78cb70bee163c0c984210572312c38f4dd38dca29044b2892717a92f363d38bcc8f47016c44887a29b9b175c2a94d9d97d623226ccc6af0e912ae62ca8a3a916302440d1856a8f4f0d5c3d388b10e752a1646588cd113122c6493899d06ae1e9c6e68a45150a28e451486830d0228f451f8475176222cc45888f511fe23cc4628d988f4f2a1451c8c63150a28e42e78a2906ae085c4b289270dc21bc437486ef0dca28fc52086810c92192c23581f7041608246ce89f31ba2271455c87a69ba30b5c07783250632327c2ac4ab98b9e1dc4522838112ca249c55c8a3b0b2a154c3a58b5510fd1e9e28e8965133624944b1899d124e373c080846b090210fc04886a302d2068c355807d08421e9c15c88ed0e3e1e54464804510bb239442e84989b9f007405b83789b3b0ea418084411b3937361d787590eb6108c212828509c6057c0374dcb8aca1cf2542ca851b8136fe2e68dbe9b9316a43a34dc78d061cfa46bc8e511ae1c8a6e2c5951b872ae451d4a858dc2259449386e9147e1a04325820915091df63be80089b47368c213484f9122213a556c2c900b62ab4406484d91ba21326e0cd011b7f14ac51d4dbd85260a4418a4dbb870202e417a484b91de212a6dcca451b6f0ebc3ac4db58d5a29026d9c0b302aa038a6d8c1c106ed36766ce801c9b5f1b846d6c46b0c9136ae2ca87469b5323d447987489b4f09f41bb4a8395062a126d2c2010c0e18fa6d1cd9506f136862e68cee9b3f09741bb4d9d81660de26cdc1e917a1366637486b90e2e1d2415c83810845365e1d484249b2b05fc0a981a69b271a0c39d4d9187021d226c7c6b90e91363635c8d8a99a7334c4584d8b8e2e1d246c4cb55118d361e1bf837702ae2aca6c2c3a908411b66355871e8daf1b5c03686d89b070b2403e8d5b1015214647688509b03187c31185ff08ad322e3368c8a9aff0b7c1f0836a87e301ac03486da87df0fc404583ee9afb198c23a8727192215626a2c8f7112e16ac6a2874a9af70fa46bcc5df0ed1) (q (ReplayFast.packedGroup 6 0x20a43d783171bb60dac2ff8601151e02b43be47c783a217344d1896b125a17ac3e389c90aca1cf418f83591c1628741f0883d18551f1e0e889a312d624b419d80c91c161f1c5ff8a2c86cf164416c833b01923084438887b105e206c2bb836705e93a6619d8b3181922cc46104e978b4639a274aca1f0cfa2882749c59119113a4614888e29d1f39ec4fb4e8d994627ba745c6ab18b53a2602187ab0932126c42a8e87885e11fa742cca313b13a0e73d89e09d030f943b44e7f8a46380a73eca5b1cf717346764e798ac21ce273bc9ab12e62ac273ac48b0be139ce3728a989ce31bcc54c4e6f834217e2736c1fd03f62a4a735c5931cd3145c2f84e67838a18ba732c6310c5a398e14481ec9cc30b1c2024e5f871639760e682f29cb7296c5d38a689cb30b1c4a44e5794aa39563748a98981b1b246068d750ead394e28e8a32981b1b543ac828704fe18cc35286a708be14146064e5195fe14ea723c6c90d461d5c3ac8ad31c8d393e1f08df29c9b1114725c1c50c61392636487570eb218b426f8e4782ca16fa722c01b037a2b7a721ccdd195d390606485910a7938fe5d28a689a6b180c69a4e3d858e0cd42024e3b8cfa28c271cc509090d38de2358bf51c6b19f43244e33857a1c72718c3e507c62ac2717c33d0e55387e2b38e1e9c5b147424c4e2b815a15f2714c09b012e17da713ce1d0b7616e4712ca9d16761d62710c3d11c41384e42385771c2615d24d2c9a5002a004400988849c4724b44b589a313c229640e8833d0e56382c4704e219bea1da270fc3590e79384e2a985551c2605cc437812505b61e043ea4e138bf618047094e1d8eae1d6c1e18a9c9c371f043d54e1983ee08aa70bc58f0d561d5a708c6010bfe17ec01b853b0a7a114c0618e109c2b06843c287e09c2700dc2788e1188fa383e00488569c1b14ec2298a2a9c170b645958b9510de0bdc6ac85ff0c02032c061838b0ef21e6c704c5a31c0f115429d4e058bf621ba701cdf519d938063ed81a09bff16442f885f309de1e843f081a1027a05142bb853d10ea22326fec867094d37ee2f98b9b0b462ac26fccdf906860ce44ea4df993b20cf44f74df786620c9c4ea4955870625526fac5cd0b9e291a6f9c2df062937c62ca8a589bdf09746c34ded927a25ec4d989d10be617c40cd81951bd7146c28a8ab0988b2d5c6224de981ba0ef41804de781de15626f2c333066226ea6f1c347008608b26f0c4610c65377615782b30385376610686509ba733b45094aab8c062aaa6e7c59514ad370e6768dc29b8b1b8c34a4dc3978e280a6dfc5fd0c3936de28e80430931366e04585e69ad300b4015830299ab022404285e69763327c18c4039813a00e258dc329065626ea578c6af0d72297a577c93f136a01ba4c0c0ef139125f62ca888492bb005c4ae49798d16192a4bac38f0d7225844b8cbb50e9125b601f803d0ca125a63198943837e250a4b2c6770e5125860e88aee92bb03544acc30306020a1c0f7495585b20cd40e882f292a30f4c1948404929b1a8c14086a89293067c1a0840c928709f40f6492f90761012485ca8708c212ec35149058bea2a1438f48ff85ae36fa47ac655176123be32b8b1a803b24ac00e48dd924e237246dc91f11b523664a188d891a724fc46948cd92762332461c9231185228e48b88a29143243c450489d926e2272448c9331121222e489888a9113246c4444885925e2212048c90b012120e6485883891db0a8c5784039805200e2025c02900950136014804c808f02540234045812a0112024c0950091011e0188046808b00c4022404980620122048c9050121005600a80908027004c04840118022024200ec969003923764b2801c91b7257400e48d993020072469c97d003923364bc801c9187258400e48a392aa0072450c94d003922764ba801c912325c400e488b92a20072444c959003922164b6801c9073252400e4087810e0072042c085003900fe01f801c807b00f400e40898112007201dc03b0039016e41c805a801320e4004407d912201f2435c89110d51e8646187a08f0b230c3c2478391861e0a434c8c310d11e0646e87808fcf23743f347c191ba1f023dcc8dd0f711e6646e87988c1b23bc306486791de219a400c8ef10011f9647787e48f6f23bc3db47ff91da1ffa3f5c8ed0fd51ef647687bc90df23d46b4484791ea222a415c8f510551ebe47f87ae905f23fc44440af908e02ba3ecc847105d1f3e42387ce8f67227444244d3919a134a391c8db0e451ebe46987228f5b2364391460d914218323d2c8a30c19134e43784d282a31f640a840af8f6602ba03ec7af00f91e863d6807c80b71e9402d479f8f3e016a3c2c7a100b500263c280088f071e0c00447818f02002265fc65519a92d062fd8b40982319646084c9586523252565c0351595329e19f8ca68f9b1b8c3e64b638d062d8a32dc65b197d1e3e193878e81eb00cc07a41a1812e0682067c023019d0b2604c82c883ab00940ea41d7804a075a102c035040911ee01b847a88ff00dc23f447d806e11f222cc02708b1115e0138456808f0084023404580420112024c0210091033601180cc9ad71dc46db4c0b869a2f42578c0a11ad52b8e1a48d9a8a3f1dc45784489805e302a051c0a30a3d121e01f848688cf00fc244404f805e119a01cc039009d1486051852081bf) (ReplayFast.packedGroup 6 0x3b0c58188e91136239c5b5882b0ece1da42ea85d30446238c54787db0f363a8c0d0851b0bf1088e14a829b053e088c1b78225024e19ec3ea8799008d3bf616c8b95160619c47808efd006200d41144f01812a02641164eff87c22dfc77dc52b149d3be67518ea89d8b0fdc16c856f004a07440e381cd1d8a1cac47088e916562e5444d8ec31de21e0c76886f70ec60f941f18dfb1dae06840648e6109de2ef437a85f10b461e8c3d2c86f0a7e10cc3d24e618e5623845958e608f07240c4a38c0512dd1bde39587690ba617543b388e1172a3b0c4158b2b038e009416c878310562cac0e681c703a2009416c85a31d461e8c547886f0dee1bec14d87a508660da4178853e9de324240498c05134d1e0e77587830a763b1e219886e8f071e0c3c087d70f56049c7784ec5927e26d46028a609c17261c4c489111226253c4f48c0513c61cac4708e0b0e5623844158989122630144f1894f1222261c76381cb1d8a3b42778c29b06dd3b4639588e1172a3b0c59587650ece17542e983e31cc3238c3d58a8f0f363a8c2258eeb0f01314e31a856f1cc23b442ea85d30b9e314c512899312b6247439588e11df21d8c77e8ef11df53bf60e88e0a9df71cac4708b951d8620ac16c87590eae0e042c7836b06d23bac3d44ef98e5623845ca8e5f1d8623a444d8b2b123a256c4c982d90ece0f8c47187ab151e1f6c3cd8ea308963bac3c081c705ee03240d085f90a2e285a775c0c31679112e225853a98a70f541c186351cc2314c7758d5898a715bc31a8e611da217542e985cf07aa1d9c16c83831d9a314c3958ef385b225ec4d98ef310222a8c41483171c3602b41b54ef385b23b0c17a80c31de5314e46f88eb15461e446294ef392f626cc70d8ef3103d386e18b8ddb1c3603d2779c82b06d61ea41b44eef8a763b9622286329da30b643b483e507c60f5451289951326256c48e872b11c223a44538b9511363b0c72f8dfb1dae06840648ee505ea3b44773c3810eb53b5e3ed87dd11c63a8c765c4ef0be1398616c856f130e253c4f489d907aa0e0c39587670ed223842ea85d3172a20ac76182f506d60da406187a88c6b3b2c19186349a9b225465747c3949a372c4e746359d962a6431a8e6119da171c2ea85d30b9e1d8c3e18d4d05b23b5c3ad83811ab22044414836b024616342958ad312562cea76bc58f1dae24ac6e58e99121d3b5e6018a9d1ddd1f0e16c87590eae3b5c1c083c10b1e21cc4088ab7154620a4481890906d60da414d87a10f860c5c0568e9901e939867658a990c6a0d8c7798ced0b9e1d8c77c8ee71de220fc730875b0702356440c8b370a56286c20385eb1c1939862db8ef50706398277cc3630eb21d5c1c085b71ab20f245ca827f107a1b8473086e50d4a288a77bc4530c453bd648f8a9d1db53b9e45488151ab20e041c18ed10eb518d60e281d11dce3b7c3ac8757078221cc55b802f126618d433e86e9126d3b9e0e88ced0b9e17547788ee69de7017402f887307921d6a778cee90d923bbe29586e514993ba62958a489dcf07440e28ee9143e3b9c3174eed8dd22882774c75907021d8c7748eeb972a20f47304ee98eb20e040e681c705b215bc76182f501860b1c37286f1080a20f4415836b06d22016093880504993b963ac87570702163c7724ee78dd23a52772c0c905ea206459b8c209dbf3b8476f89a90d923b8e37289b09dc324cc36486e512753b7e6018c05153a3b763728a5e9db71b945114ed98bfa2932601c5b718053b5e3ac875707020f0443982f5156e032476ac92b121e372e1ac8dca9da71c5c38a82bd1bd53b4635585b7123e2adc54e86d51446287c2fe81d10cda187a765cecb0b9e3b3e29589de9d9b032457a8b9d05e93b2e3b28e851d8b244c4c486e51d893b260cb84069d8f0e2c489898905b2074c13489e306d230141ea89d89d8b388c4f34ec385b20e34760c0cb05e93afe00a801100793af617a813f06d53aee021822a98573aec3048c2a9d771a5c262869a9cc718c431681bd1cc53ae63e98801049a0db475bc0a9024d3ad636686329d67010c24d4eb18d76146c38a4eaf8b8e31c2577c6ab088a1384311867115dd3ab60e886229c4b1f1c7128eab8a4a2912754c6f1151d3a9e3748a689c4b14947128ea58b9e39fe2958a388f530a6c3d44e25924e26746518a1918e22904711ce1d0b6a16dc71247c78f8e3a3a701c6050c0e2a4a615c60b0efa2a3c1f186f70ecd1f1e16c8e7f1c063a0c3e3833d19da17342ea85d3147624b44b589a314b6388c529872b11c223a45958b95113630ac54787ab11c61f6c4378ea11d46308429d853d0866032c0618aaf0f02131c0da85f918520682751c5a70b462aba750c33d1cbf0b6472f4e9f8a2e28b2711c7251c453a762c98aae9d371ca433d8a288f8f39f416c855119da17342ea85d3147624b44b589a314b21f1c5298c2b151e1eac471884b10aa391c4e4833b01923a6c74c8c21039a21c443b887b0f5e217c40d82f5071a1e6c5168043089e145c24d84950cce10d423f4e9b81920cec16c85eb0b4e168c3cd838b039a0bec40888190f5e2cdc5c4853f17fe10cc22c4e478aca1ce433e8e5698570f8c3b386e10dee391c52b47cb90be1f2a3e3c5cd134625ac49685d30baa0b640e887c71d3227242b2873d063e0d6454c8a1d07c225541c188111546)))) (q (q (ReplayFast.packedGroup 6 0x314c74dc52b133d3a66235849898a7173c2e985d51d3224f44bd83e106462a64779838b1df1183667682d90baa174c2e7860d130e253c4f489dd1bee1cac1f08a991dd6238446f8b2b1546308470d460d8ba617542b782d90c1a0cec629899b12c6290c3bd8b3f07c22a6447088df172a20ac5518c2f062e37cc6ed80e703f22a3c3e988010dca049c126836e98a70f8479640778ba6175479883e300ed18362e785d30baa0b64629899b12c6290c19e83e115323a6c47088df172a2a8c70d83171be6376c0018005014e07fc54782f710de1b940e8860c98a7314c2e785d30baa15bc16c8e99127a25ec1f0832315323bcc1c1838d07161bc44718deb0fb606842fc889710ea20847888e1a9d330b6471788df15460f841118c29806600d418e4223867a38bc4708b95160a30a41114ded86761da41f183e50eca0b640648f331e6e25ec3778e8f1bda073474c4ded927a0cec0648f33020237b444b88751dfd3ce60e382f69e6f0cec0648f330ef63cc4474889b1c493cd63648632985f0b641c68c2e98070b646014f2d8ade0cec0648f3300ee1e0a37bcf2d06d101de064833b0ba6175416c877b1e62238403b8b950dee0bda799c09b012e02542fc810f0f92225a798c0c906760b643bd8b3f11c223a45958b9517122c1417b81c71dae00cc018810a9e5f32dc5144f2d84921a92795c76907aa0f9419e8b3f1d8638bc47088e9172a226c58285f30be206843ee851b155d314e04d8097136617e45cf8e2e84470cf462982229d870cf43958acf1d852cfe19e8b3e9cdf37ac7374f1787221d2413683689e1705cc6bf4ebd8de238ca747c3e507c62a3a69fc2df1a7d2ae61ea8ab886cb0d945844e838ed20f8c1f2874b0e8e17c4712839109962ac2723c66503fe2a9e553872896133c2c7474ab98712067c2034961931a004400a801311451f1e71288e31e3a1f6c2658e6e86cb1f1c741832306c91ea62d28ab886cb1f1c74187c706ca0f8475e8b45125a25ac4d18f170e5629643d4881b11fa2c243b447a9968a268c4b5892d1d7a25845298e470f522722723cb4516fe391c5234e019c5238942f988e3028a38025fcc8f7170e1cac5fc87689e531ba451f4945894e21b402d894500113c9e60b8cde886f13d421b8a9282e705cc05681269d4b05e40b7810c8f8f1f1c1f085251d493af616c838f1bbe23dc478881510523af2752cea50ed11ea63b485d30baa0b641c78b0911ee23c440a882905ea0dac1b4876701761ea2584c5d30baa0e3c66f87490b522c245578b73151d2c2616c8b089e2f0b641c788e116aa2e544158cdf1bbe0dac3b485a90baa3c5a734c5a91cd12a2e54587489e4b029c2aa4f1d955e3c745474f238de6299a790c7dd151e068478fc5110bed3c762e98e2509de16a470a85f68d231a441264f1b80460084083810a9e3314944cd4f1587aa0f8c1f2872b11c22e5472f8aaf151e174c78a4f1785b2397c17a878501521f5c0934f15912e1f7478a8a8e967f2cfc7504f1589de06842fb47c786ca0f843e3469385b223dc478881511ae20a41b5836903761a4c1268057039a049c06182f89613397c1368b0910212d86349824c8f8f169466f88f10ed2174c2ea8767071e0b64414836905360dac47d889b11ee21d42b78b611e221f1c4c3894f0f421f5c78a47c7864621d478887690baa1d9c14d8b7f102a35647618e5f038e14ac3e34f15824e3c4e065853c9e23030c29e4f0f8bba1552583c5dd160d3b2e27c85528f8f259c4cf87c71c4b174c76547c791c6389454743658f8e0d94785c3e11e161da2786c5fd13f93c2e2e78f098a5627d2782c6e913f53bf637289fc9dcf163c7734ed791c62a3c7518b3d018e02f4712c79b08961df23bfcdfb0f5e1884172877e9bf718042ff877c97ff173c2aa43658f8e38941b289eb1bf6274c77e8a6f01920cec4a089b712fe0b6476b82f5102220644148b3717fe073467685d50ba63bfc54783e306d20a6c3b34eff9d4630825ffc0c905b20cec77e8a6f1dae0bd440c8b8907c21da477f8bff146d3bfe2f58e988bdf20645c48b37102e217c064804308a632245ff85ef09353b5e77f83e11dae07445318f05038a14dc3b386e11d4e3c1e71a848315bd3c1633e8f03964629a277fc33b01920b6417b8819166e2044551838b071a25044db897f07c21da43b385d50ba60c5c18a8ddb01ce07e44718a8f0f561e043cd8ea308953bf6064833b136e25fc16c856f0ef623845ca82f707c21bda778c1c104bd37ee4f583231bf6289c1ea8ed09daf2dfc5284ed196fe3b162958a509bf715bc4f58dfb14de372c705cbe514a137ee4db897f0e5623845ca8dfb144e0f54614c6f7185137ee4a089b707ee25fc0808c5307c2088a629c72b11c22e5472f8ec311d2226c0e386f71da20f941f187631bf50d9671283650f8d300e1c18ecc8c6b1ebc452861e86cb18d41b28c031bee27a2601c3650c6a0cf419a8a250f061d944da893f1806300454e8c2b8dca29aa3c1c5cf1df50d9631a82d90ade314c1fb8e0b1d8a3bfc39588e111ce23a45ca88b116d6226c5818ec31cbe356417b83810186032477e8ef10f06088c1f283e306ca37ec2e985cf0ec6238c54787db0f363a8c0d08c2b0bf2145c5178af9127630146a7875a9bf73b5c0d08dfa84470b6439588e1172a0bdc06480c31cbe) (q (ReplayFast.packedGroup 6 0x32fe1cf8b418d8a1d22588c60105b621ba1fdc6b90bf61954374876719a62c4431e8b41197e22cc45a8027099a229c5aa88c915ce1d247af8717029e09d43d183fb101e20dc164865b07c20e8a588c6e90ece17ec58888c9116a2eb418688d69f3300dc7cc4b118dd21d9427b8b11006e1d9c669817d0caa17ec35c8f5f0e2a1ec442b8f9d0c3a2b1447c85e90e8d3e7627b842f0b9e11ea588c6e90eca11d4588899f0b9a3e6e29589a296231ba432a86b918ba00dc37486550bf61ae446488c711522d54573861d16221d1c3a4876704ea11440a78cd31f332abc7c94cd38dd2195435c829d05262eb466987169f2f2a8c3d78317062a181407380eb15953e561a58bd09f2713dc7c8c17d151d3e3e18b829d06313e3605d82dd05e93e2e33887289f13004c00a803a9f0f00ac017854e9f0b026c04a849b132d3e0e2ec87649f0303243bd8acf959e0bd2134c1b104d209327bfc1b503ad3df633a87269ef71f3c4434f798d721c7a7bbc6b90e2938c62cf85a11c613dd6478882f0ae91f663ec88fc966f2cdc3914f7387aa2c8a7b8cf6d151d3dbe3368cfa8eff039c3bf4f6d9bf61eba7b5c6f30ecd3da621f8503090d33ee0e88cfa965f2cbc29f4f678eca31c43748a649ecb2b143d64f639a221c527b0c031006a25bc0e882289ebf026c04c871c9ebb0f8c5b94b698da62da27adcf0103a2269a7acc8a90c3d3d5e2358519089e124a7aacdfb10dd3d4e49589a1180a291a7a8c0370066155a7a7c795008d2c2603b8b089e9b3b3c7a4879b1e9716a435f87469e9316ac1c9874a9e5714746578e690bee16ac7954f0985861c7a767c3911d1b1b043a44df9998e1d1a1b3c07706ca28041b387711e123a3228bc341033e102a1b3c0771316254c48a89d513fe3b3c4f98f490cf61c9c47088df11d223ac4158aa311361e441b389ef1bf20f546518afb0ece2dfc2ea85171cff0b7c18b8e1b014e02b473f8b3c8a2f0f540cf8bf308160e1c1c282bb151e3a8c55785170bf10d9e4ff89f313aa262c4a9891507ee0d9c784c5cd1d2f173c78489f686cf147433d872711d2226c4738b6b1a223a5c65787690eca169c1b386ef1c620b0c6f182770e3d07ee30381fb0c7d3d2603b89f086cf1da43b285f707ca0f8c377814906cd3d1e66385f49e8b1e643cf4f438f22227a7a0c80509253cfe2f881710bf13b9628d84cf0e293a6e0e28ee49cdf2a1c231446d88da154a614c0a701e91a46149822a837706ec348475d902a0bd2349c6bf0e2901de03b83e1168a2dfc737407780ee3b3c1f08b45071e0b643b485d50ba6173c3ae85a519be23dc410876718521a4c74d89a28d270b64478882906d20a6c03e87a1100e1f5c3494f3d88c618ca5dacbb505e93cee2928df49d9f1e946764ec585861b0438b4e85813637aa73ec559100b2edc42c43679c521f842fb407780ee0d941b389eb100a17342e78e6f9d9e2782601c337180520163b88e8486cf01dc1b28e7d100a29141b38a27194617342e78ec514b50d9e7378a5b0b2217341fb89b712fe0d9a798c1f717593b4628e8eb98dd21c52737c3e11da1397e0218f30900b0b643b888051cde0f541c18335058e101441f883d102a20ac17a8d591cbe0dac3b4876715f604fc0e381770b9a1bc4372896b13463ae45474e6f943239bc50e4f37995e285a737c5910b9a256c4c9836785b21da43b28c7107ca0f8c1b386ef1cde2a3a402c56f05b233b42ea85cf1e6e0f541c18335058e1d9c20286f10dca20fc41e88151056397c17a8d5906d60da4054813f038e201279bc52b14353cce0e28f078cfa3c1a798ceb30932111c23f4e7d8a4a3cc473e4e3d87aa0e0c71e4f319e620f5430687689e630d9403b877106c62874797c5cd1b853cb62fb8e6b1e5706545584f278a46286a78ac5a51e4d3bfe3198ef992861a9a761ccaf14693a862d38f129d3b1ffc1264e8f94d617f45304e8787062bd2717c51d195e05242fb4e2d8a321ac438a407780ee33b23f0c1a10f421f826ffc5f7099217ca111c2230e5537b638a871d04e60b22654c04317171264743849a967f00dc0188e2d12bd01de03b87a58a4a18362918df480ef0b6430680770ed21d941f283e307aa1e944c3894f13c227a44ee859118e21bbc74788671bfe0cfc65447a58ed20f8c1f2876517160cec3d289251336258c5218a3b0ef62cfc47088e9172a226c3778c2f1d1e2abc6f585930be11e963b483671bda29642d385a30f492e2e3b48765171624944cd8963148628ec19e86770dde1ca474788e1172a3a8471785971d3938be7978a4297171da45c585910b4e168c496896b1346296419e8e2f170e3c525c5c76907aa0f8c1f2876505b22e2c52c897b136631c43778e8f1cdf219c6ffcdff112e225443a88d7108e14ec2ba84330982129a5c5ce2f1e56088e474889b1c5101de2e685d50ba624b44b589a313c228ec52c8077167e38bc761822311d20f8c1ea8e8f11361e8475187e11cdd18363068b8b19d92c16364875e8f4b032419d876907c60f943b282d90ef62cfc47088e916562e5444d8b0505ee38a40e881c71e621e8c5de86f50f492e2e2e78b8b1d9d39fe1b7836b04d60a6c629cea3151d2e2e2e78c53171639fa779c4d1155d2e2e19d85eb01923bcc04a89b3021e2e2c7174ef38b9e15bc03b8efa98a7173c73f85cf0ade) (ReplayFast.packedGroup 6 0x33c0538f8f0f8d0d9619381d105ae19c439488e1172a0bcc1d082f716aa32fc474889b11be2a8c45383f71212240c00f874518f23ab430085ff099a1de40538f8f1e390196007800d001601942908364815f0b5c481801f10de2c442ff877901ce02ec0574b0b873e3a3249dc3e901d60c5a48dc4510992124a289c6751212240c00f87650ece1c540be83e70a26146455849138e5632442ab4521a02225f21b2c065064e00bc0168cd91266248c33a872911c22d543a386ab0c6501960da800f001a002c46c80651142002c006800f064e0d8c1fb8c070e52237c5db836511ba149444285cd190e148c00e44378b9a1da420fc57707a2048c1bc4365864e301c39488e1172a2cac16b80c91f020bdc13a8364882317e4087851d00910d960648909003e329c29f814f099a0a5e1d280918f0a20d2032c32700ca301c3944065801a002c1aa81b5075e0c9c16b872500ca018c0158029005a239c46f88e91a222a8c44d82970232064c0d1836505721044166841f06f20ddc130809115f204e425b89330cd210dc12186850dfa248c74586a2886f0ae4007800d0016085437e86a30d563fc438f4365801a002c0da83af00ca018c0148067005a08fc12381f7062a0f441bc837702720aac1308091042a12dc37e8647124614845e1850c852f237c55181b5075e0c9c16b80630016039418b83d106f2061c07f852b027106d648d8297036a0d94487800f001a002c46988d9200a228c193843707c22424481801f0e56238446f882b15462dfc5e6876715f639fa21bc00d0016003c80288a3064e0f8416f802b0052237403b835516160c5c072811d0ac62dfc49543658016003400788d9200a003c006800b11a6228c1f0802f005a2c8c1b28b09126e33f4499436586660f8416f89091206007c3bd88e111be2a8c676876715f60c5c0bd8ddb01ce3d5454741b580160034007829711b2246c80288a306ca244c1928edf003a06d429188dc836b0c942e683e105be2424481801f0b2230845988871154620bc3d7876f062e15d40da8ddb01d6039c21b491380160034007829711b20d942b7877100c6019c4878ed506b210642b38923124e16fc2c8873b12761d5a1b2c00b001a003c14b88d9200a228c3b8891b05be0d9419283231daa244c2e78b65113a248c23a8c9d16c617ec499436580160034007829711b21dc44428525124e4014451891b07c20d940648b7f1da93b9e3ad87590b1e1cec49dc5cf1f8e24ea76fc91b07c20b7c2e78fbc883300ac014800b06b2372c090811d034603fa1b2c771001a002c00790051146221416f8fd3121e3b544918365103e2cac5ca853d1dce0bd21b2c3590ee240141f082df005200b418b831501ca07dc8048edf083208fc1b24edf8b9e1dc43ad87590b1e1dbc7e38ede9fa71dc4006800b001e4014451888507c20b7c80982f507021d6c2c78c211fa621c2809c00d0016003c44283e105be20447e9caa3062e03bc78ac52b003935a62d68746852f246c1f082df1212240c007800d00160a5c4518b45071e01dc442901119be2a6447b88f1102a20844148dc116fe2bec1b58369003a0a6c54787d31ad224fc1ab8f15064a243c2b2873f1b8e3f4a78ac2f5062e04fc0b94d699ad23c52808c00f001a002c2d290018a4a237214bc91b07c20b7c48489030056003c006801f001600b48008303060a234c18f83810e56238446f8b5510562a8c3a58f491e2e0da46e08afb062a16a43cd829711c5403e21884a4976307dc5d8500d904e0c6278acc171e29402e07985549e2b003c006800b1e2a337c46e852512f90e8e3c288350745301e329802f005a19a46034cfb8cda33ea804c02b00520d6408c5001805600b480050078f5e237a5b8c1ff06622dc44b25005805600b4801c3bf060935a618f83271ad2245a800c34d06053ffe1d48376968f1b8c3018b469ffb0aa41684bcd87ca2f327fdc33f1f013fe637785dd0ed93fde205814708093fd60a5853c9fe714744914ff18a3a230a7f7c5dd16bd3fb61c78db89fd71e243a44fe9951e3f9e1f38ddb0ecd3f9612d86a49fc72d5430987468a7314e417b4613965621bc309853a9fc3066c2fc4d3b9a761d9a63cc67103a231e27efc86110853f762ff86010ef117be0e885ef05ed3f6e1218247054a0b4a7ecc453165e0bda7ebc56506b61cf27e9c6811fa53f566888c5a9ef73dec085497192e20bd24a8c2c712a13f4e49983fb11393f4623a8b249f9f048c6bf4fcd83a219b41638fa1107e10127e5c121023a06040d44e439c8630727e4caff0be53f1e2298b970a753f1633e86309bf337e46574fc388a6230a554c455089a2aa27e0cb7912553efe3d788f09a6b064c2f9493b8ca6003c006800b12663b8433e86c9113a34d449d4fbd81de0c5c41287b3190d33d60e98cf49f771b34365806e9f73036c1804d318aae34c43204fb788ee11e45494fb5878a0f1c0374aeb8eb21d5c1e283c715d52f863ac87570c5e05945f04fb391ee1d227d8c86f103d3ebe1bc827f06fd2d2632a85fb0cb607fc5a44fad8e2a3eae58b87289f530de41be82ad15c93e9e0f4862e9f4b0e6419a81d11f4135061ed82d71a822a527d1cc8b1ecb229c4634cfb8bfa3d9467d4199873a06642064fa19152205430f8f9f8e420bca7cec4c108ad334e0f486cd0d960bfc181816100dd))) (q (ReplayFast.packedGroup 6 0x15dc3b484f502ea02a409f82a10f421eac54787d70f0237ec09282e510dd40f61db8758a0772a741e3875a9cd3082c3254c518d863142288ce690be217cc28881471561305e60b874b0f2717ac3c950398ece2bec73f8295151d40de01380250c4540d617182e10f0140ce53f8ad118792f9e1f08a99062a1b845f3503181aa037409c4869894e21a43eb502f930a004c00a8011114140b616b8321062940ae28d85a318fd40a637189fca04f0b145585025885e154a575c08100fe020c29285530b922692005c00b15d53ed60058fb49f13002c7c44b6980162da27ddc00b1f7523ce00588f29c4f002c7134cd38016334a5f0c00b17c1388e0058e229803002c6004ebf80163afa70ec00b1c3930360058c0c9bdf002c6f740878016021a66ac00b19a9021600580848077002c01d40898016022201ec00b007900fe005803e92db002c4b64d75801635d26c3c00b1b0d35be0058d6e980b002c6024b3b80162cea55bc00b156d2af60058abc80df002c0374ab380162aca54ec00b15392ad60058ab4a04705940ac837aa0431384232501fa00e1c9a3b5c5cd0ed5407626a84baa0370f6c3b65019865a1e2a80bc27d04bd405636d901385120bfa808c5d70ec9069e0af81a6a013056409c4d77864e0b5c6bb87289f2313b47c8488980161aac36486d110722a7444488db17ba401600586e10dd225b444e4fd586020c141a881ee9f873f544204889878e2224469834d0ee21d6c0b1830091132244334872700162244334803d007e23844538fc311122a6437086e90ca222727e1c3c71f860d240f7830502c605543ad840f16ed3f0e4488bd11bd2071446e8fc30c4540061b78ff3836e08127f8c6fb0c7d3f96076855502e204225f1cbe30a7d3f6606483649fa71bfc7f24fc5976e3b521b2c67308a62ccc1b24fc18bae30727dec6e90e393e1e2ed87689f0337d43b24f4585261d9a1b2c1d106ca1c845744f15889217fc3104ee781ca2ffa770c5a518413b7e6638c149dab17242aa4ec18b4a14ea746c7710e7539fe0b781710ed1397620287491c032d5441e4cfd96aa2a5264ec29d193906e60dc81af05e53276148840485c70b8c4374c9188a614fa624c3b50609247e2cd874a803f166c29e400b803e247c0058fc0980f0b1c5e1c51d0e39240e1ca8e5c801f0e54179826f080900362d28cde8017002c006800f003e247c1ed89030ed12e167a2804492fb1f9c0eb493f89ee18f249bc7ef040924ce15a83f292572054410879105e60c5410c892787321012491c2d706420f640798316922f0e5c76047938e562e1420345dd8bba11c42a945c38bfe1e0220fc6810e7d10661ed8b22836b180c39140678b92321a016c3990192169401640638e7a1ce4341835c805b0bd440a88f7182900ae61080298bae1e4a00fc1b500160034007802911b20ebc00f893f0ee21d6c2c7802d1816228c2e18419114200ac291841f125500ae2c78063001e0034033800b124e16fc0158f148b870ebc3b8875b001a002c007806300ce170c00e8561121f14ac2df45ef819217ba2e1c3af0ee21d6c2c7800d0016003c0168c0b1146107c48783590ace249c7738922883f173c16b800f001a002c19280ef0056237429288850aaa21fc4438827062e211c20f4029801a002c00781b5003e24fc3a1802911ba170c2b085671256228407785cf0a4a1554442897d10fe2d54423874b070210da2e1c06300ce3e1c29285c29213042c62483188afb11d46e84029801a002c007802d036a007c49f8c0b114600a445080c90b4a00ac00e89090afa230a484c00f001a002c481c5cd0a5622122bec5a5195e225c017c8750a7900ae2e78c98805315f4499801f127e0fdc48181010b4a00a42b289231256173c6e08b7f07ce00ac43888931c0214f2015c02f005a2edc60e8fc5126d00a600f893f06b20034005800f005a06d460588a305ae00ac014811d024203940c9873f1b8e19f4491888b113a147419181ff0bf20c6455188928afb248c289c5a51abd0d960e88fd8803f06d4015802d003e245c1d48304815f1b9456d4065841e194200fc1b5001e00340058065111602bc499836511b20c9c16b8909120600bc007800d003e002c016857d0e52238447388df16aa344455187c70c66248c3558b0b0e8e1d241d085130dde376c5478aaf0b3e16b480088848afb00bc01686530c610d96193800f001a002c44580af126600bc01686330c621aac77086531fe63eb2057c363015e0d9444788310fb60744338832705ae0fdc39488e111ce237c47488a7172a2dac551889b05ee0bcc0a583a500b209c413c822d18f23ab42ff87c70afa378c2298491034217e42fb85cd0b6115f64248795008e032422b43658016003400781d10ce20c9c16b89091206007c39488e111be2e544238aa305ee0bcc3e3836518f218042ff87790152030c05388dd1f1e149447188850b9a1d9427a857c86cb052c1fb8909003e09e41d288370d761e8a057c1d10ce20c9c16b83631212007c39488e111be23ac4538b55172a2a8c65f82f705e60e843a2879b0fa21f1c1b280bb024a02ba3e3c3e9062e05ec3b447458d863ab4290c4cd0e8d0d960e8867106ca1482309c0a902491486193872911c22d5465f801f05ae2e5417983a112121d1c361879f0f72237c17b88e911362a8c1fb89030c26) (q (ReplayFast.packedGroup 6 0x42a44ca83bf0c1e202402e8bbf081e0c04427c0b501c1201622b899d215226541df80df136a0d2c33483010172037c4da872711c22cac64889988a8f0d2c7dc44578bde037c4da90a9132a0efc39185370c1e19a439388e111ce229c68888b7100a115c4d685290a4e151c41c81db037a25e43d28bf488af17ec3748ae711ea18fc38b87151d6210bc148826f04320b2428e8457109e203a402c0df136a42a44ca86690e4e238445385ef077e1c8c31181c50a8f151c18247238c1e202462545ef81be26d45af90b281bf17bc4ce887321522654307805d00c21c8c2948c27100a037c85985511701309e232854e97030d646824805a15226542f7899d21660d34050809f0b9e20145c08420900b0ea467689908e4717bc4ce90a9132a15844d08805069a1c8c050809f20b91c8e2f7899d0ac21c8c0418e6f184d20162f7899d0ac226842e78567130a1c8c4cc90a9132a028404f808100fe020c4b0880508d6309c5b2898903a219cc19d804301de0b5c5c781f70c9e1cdc6674b8f86322e3c1144c278bde26742b089a10e62319432448058bde26742b089a10b9e26648548995010201fc04188050ee226e435c8df915d7165485d48058bde26742b089a10b9e159c4c28723133242a44ca8b65131219cc021851d09321ece4028de68e4726642f7899d215226544d685fb0cb2315c29189a118d214a44d685231342173c4cc8475010201fc0418061219e2584292852715d634cc41c84bb0f661b843918add184d433e050809f069a41765c0842888cb149c2324c57a15226543b8905c8bdf17bc4dc86b90b4a1d1c47b8875191226622f7cc57135a42a44ca877116ca2624041808100fe147c4b080a1013e19b42f7842b075e2c244c845ef863e0d644c282d70bde266262bd0a9132a0fec4dc877118ae2c8a866c67300860d040cf82c70a3a17dc44b88990fee3524688822d1d66186c62d4d1d8b9e169468e8552a19709cc13c840ca193134426585f89e3f174c78f50c78baa43161ef8768a18742dc0f950c18bf618fa85fc1f5038542f663189a0a17714944d250b98d7a1e6a85bc0a1013a091c0de8244a16b091c12281bd03e542ce29189a0a16326842b48b5ea15342a4040807f01062f1c857c5cd0a562692856c6f10e3942ae29190a996f22682853c149080d429605c82f501b62632851c08300c21494294852709762b7441c50a18b42167c557455788ea155a84fc1790aa9347668e887ea13b0e7484dc5af0e9542662d6844f0a7502c604f809d00ba048408f80b101c5409e15f9026a12f19f439d509587e607041bf4da98de236a2849c39b0d8236e2848c6c10e9209c438b4ecb89f63b2a583cbb7160d423e0f18304a11b19e45c1c04306822e0a845cbb3003d41fe3b28c710dc226c435284b920fd42264c4872703d2194c1235073a0e62382843c3890e914216070830489db13b427d8714a1070f6c5614c9b976e15544a380930eca1da437886ef02f2326a840c6e9135941fe12e8838a0fb1ab463e507b832a17ca68bc59113492b463938ad10c4130b62d98d168f9b30b43e64bed96562fb283cc6b50c3d41de3618746a0eb085411f4a8d8b4a2a32609c6b9182535763578d5ca0e72d54838c59b0e8d41be2d28ce4983f19ac60f506d8cbe3172833c2c70a3a1c747b6c8c9116a32c27b2cd710b4a231c5aa8ce49e73147422987151eca1872694cdb1041d341604f809d00fe419262fc2db1e712d7e68289ad18be34a433f89890ca6419c0728999128e027c04e8093120e03bc07980f106622614397811f0236238446f80b9172a2a8c5db8f6d0b9e11b45af906b15253db61988f6ca0d70f9c378876c9edb020403f808305c207e4630899506963ce44b04d2998be194c4d4872711be173c4cc9067176e1da43b282a102f2251c04985dd19372a3c4a3890701e20c3c7b64c5f933234144d6906701ca326c39588e1165615440418d291352173c62f899d0eca1b843248e6f8a4e121a62fc0e5013e02742298c5e9a53266468289ad20ce039464d872b11be2edc4708b55128e024c04089071a5226e42e787690eca0f440bc86e1054239bc3558db90e8e0e040a7906b133a16b42ee8553151e11ac557864d073e0e441cd898d132226546d88ae3041d41ae2938551010641aa737c5cf0aa2020c63889b11cde18b422f906b890e1922737c0611cde18b2834c4450c5934a669486c918d134a668289ad20ce039464d872b11c22cac2a8808100fe020c316844520d22584694899d08be121c040807f010614944d285d7188134a604f809d0a7e02e40648d28a0d318bc316844501ca027c04e81e320d2267462fc53f0172046c62f506988be14a441c4c9b813e027464d4be9888a2fa43a350678b9e15544cc87b311d23df2832c11f024202c407f4d058b9e341446f899920c711d482250618412090282fc6210e420bda82ec3fb13713616050809f1b09416e33f86dea0b30f0c54e5057876a0dda82ac6ad0d29414e3c88404a09b0974353416186060bfc0b0904ca0a30bfc1d9c3b1076601ba827c30305fe18bc318816109c24136145806ea09719d451844f98b9e1d942a984f908f90a4e1498b72a0931a0459350478e8e1d2c35f83930f3541165db8552a0870eb40978166983f1ab460f504189c60594037503f82a604e2172c8470aea) (ReplayFast.packedGroup 6 0x774830448f8ac6020c3bf85270a52148c2478839090e2b644da4c3183d230c2621c38f0e912d0e0f4834905fd123e4d085cf13321d1c47b88fb11022e1c44d8727091e154a2b1c563131219e44cc47b387b640b22f7c27504e208922b1c563136a2624198872911ce34444708b550e86251c050809f0126241c3a38dc10e9216a42d583810ee617bc6d48a8f155e0b0c1cd871f132a17a4655456381be26a44c48c570ac626b433e87b308d61924370856121791ece4c48c570ac626b406f89a90cfa15844d089991886261402185cf0f66125c2228631038a0cbc6f3888316d608a4631885d83ee2d0a3d9c5cf0f65158e2b089a11332310c4c2804308ea147442e856298af037c4d4898918ae2d344d6899918862614021851d0ac6352424c8c972165158e28e856298af2624621898501be26a44cc808100fe020c18f8c570cfa26b428e8c65132a0d344b081c70ac7232475c41c783fe0b5c28e80430fee20846a4822b04520c647598499057a071c21784730ac5319628e80430126241c6324c57863e26644c48c43130a010c04989070a3a315c4ca8c65833e0b1c6a988c9119e23443fb8d4911361e44115822d1d6612642fc85f7081a102c0cc829d04ea13347cc4c5781020d34584899118ae105c2078c650dc21ba44d68d290c95319663190b298af037c4d48afd1cf226b443c89a09887020c040807f19c225842b380df1352266404f809d0a3a310c4ca8359023e039439f867d135a1ba438a88c910420b5c1918cda9887354c67e88c697eb159407f4b81837e07ba5a0c3b50ebd024604883a695df09743524aeb965614ea3eec01701c51dfe040807f010616942ca90bb13391c8e297852d1071170e16b83188ac7251c049890701d6039c54944578c0206bc30f44118cd217f483e40df81be26d46218083010201fc22b8961082226240e8877f11c22d5445389470126241c39189b91bbe32fc3a28b110f3e158c16e87811e2a26622b1c9070126037c4da8083010201fc22b89610ac6261419f877f11c22d5439189b9197e377c453841113121d143cf8b1103a22e544a382f710de02ec2e147238c1e31dc06f89b50106020403f845712c2104403b8991131207442b18985067e1dfc4708b95114e42a44ca805f00ba0ebc39182f7196602e44ce875f15de15b62a785230ad91c8e854899501be26d4041808100fe115c4b0841100ee26441d789890ac6261419f87210e4631e23dbc5a70f351046208877f11c2020c040807f08ae258416c8e0501be26d43bf88df08221edc2b1898511c22e54041808100fe115c4b0833f185e2f3416c8217154620ac4a3809307c233b454c83171be617346ed8a8f0f561f4c3f7817320011ede2e98cec882326445b380df136a020c040807f08ae25842b189850efe23845aa8411137232fc6ef88df1546024c48387dd0d862abc3db48098df61d9c14e90c08f6f0cfc4a380930f6d1f766ef833f128e024c48387470b522abc3dbc2d712763fa2208c2170106020403f845712c2037c4da8563130a0cfc3bf88df1546239c68888e1172a42a44ca860f00be018440483af05ae24ec20880c9133a1c8c3af85ef0db61f7438b87b7108b074c13882f28fbb1b8485144118efe237c5518083010201fc22b896105ae037c4da8563130a0cfc49d88e911362e244738d1111c22e5485489470126241c17b82f503a61c8c2f787b70e2e1c7c6ed8deb0f56051c0a7879908211ede4a380931b7a360a2f7c5150dde3eb22b1d0a9132a020c040807f08ae25842b187b705ae2674080877f11d2226c46f8aa311c22e5406f89b5128e024c48383271b8217bc1aa898903a20bdc06580c310de37ec3df87dd01ea06847c78b9b151d17be06f89b50106020403f845712c20c9c854899505ae1dfc46f8aa311c22e54050809f013a17bc0e281d1131208fc0fb831506320f4407284211b7604623dbc5cf0efe326c46f45638106020403f845712c2037c4da83270ac61dfc46f8aa311c22e54041808100fe115c4b080df136a42a44ca80a1013e027416b85ef038a07444c4823f03ee0c5418c83d101ca108408c8381214917be16b80a1013e02746bb82f7070202e42108ce30231158e2f785631342173c06f89b50efe237c5db899908da14dc08088e911362a8c4708b950106020403f845712c242a44ca89470126241c1aa898903a20b5c6bb82f702963c9406787b50f6e1de40fc831507ce0fa4790477f8106020403f845712c2037c4da877b130a1c9c22b80df136a42a44ca860f00be194c338898906aa430c422445781be26d422b88e10efd25e61c88b4088af25e44ce807f0102020c22b89b915d62d5422b8d3d137125e606f89b508ae26e447ac5a51a59201647b8b870eff3df44cc4457a15226543078809077e1d7c06f89b508ae267404f90a9132a0efc05088f508420c7c39588e116560d244c48805130a251c049805d120e1dfc4bc81cf03920c1407080b306f2264454c8bcd1eba1bbc76b49798d56037c4da8457133a027c8548995077e028447a8421063e1cac47088a70cd23bdc4cc477fa152265435580df136a115c4ce809f077e028447a8421063e1cac46f8aa311c2229c3348349100a261430789470126017c48381c503de31f40df872106ee37044c88a9907c23d7437783170efe2a3a47ac80508ae))))) (q (q (q (ReplayFast.packedGroup 6 0x118c616875f075e264412f877f06cd01fe04e8c631372353c3af83af00fd071e4d882c101c9024e4da805d128e024c4838f7d11c2239c5c38b551a22377c28e86bf0d8219d45b3848f0f36175447180b1852642b203fca99132101de06f89a900ee18b403f89b5013b19d428e80a113621aac7be88e71a222afa03fc0df135201dc31680a113621aac318809d1342148c03f89ad0cbe02c44c482bb0e4623240f181c68163268406f89a903ba1c8a03fc09d1342037c4d480770c5a0284246851f0efe02c424188391362020403f808318e2173429989a48a3f037c4d4862d014218c404080831cca06f4690448d80be018406f89a900ee18b405086dd0d5618c40e2809d134233fc28f8989132a19e41638c5b11921fdc0b88985057b15941a9873e82e3010c1a0822c8163037c4d4808101061c1471a409f8106006c0de84870c9d027606f89a900ee18b40508c6880ef037c4d48653013a268403b89b50d0619f44c489ad08ea14744a38093120e173c37490451126231442c8e2f0bee1c7438a849909260af416382c3099e010c5578f2102de1db203bc09d1342037c4d4808100fe017c0418725013e19fc058862701ca26c42e78b5f0ad205c44b081ed00ee005c4c8904d20fe341a0b8c0df1352078c29485271071039663389a08163194c04f80df135219fc4c486330d5602844d88d9d0575028606f89a90d561b24058409f935a02744d086530e4e237c2e79062813b194c06f89a9010201fc041851d014226d4341867d0a4626244d6809d107e225c464809f12c20c8c07289ad03fe020c040807f12c20b5c28e80df135205c4355805d13721b244d886e30e2905c6041808100fe25844ce80df1352017c55e8633002e07140b88563130905c60218b6d1965027e4d689890a46267406f89a90a3a251c049890703fe027c4c2832f008612344ca851f1372017435f86c10b4a1aac65785f90c6605c40cd81c5155e08a43fd8861093211cc54786ed1c65123619789470126241c163819f1aa61c7461985f921961bac3768c52813f027c072c995058e3ef204fc3530dd21d9c54c83d11b0a264204ec0a1136a148c4ce80df135219f434189890ca6027c04e8875038e039418f8329065e26544c2851f0aca26e409085a51591039632980a1136a037c4d486830cfa148c0e388b510421fdc43a8523133a037c4d4867d135a1a0c4c4865303fe03944c28043192a08a44ca81c50a3e18cc4dc86ab00b9039606f89a90d06262433e89ad03fe194c04f809d06a61594090811f0172039418c831b0e420b7c1e886410a7e26442468d85192a26520e3c821135a262404f809d010201fc041896106460b5c0ff81c7063226140728565191a046a050c0a1170e3df2058c05d13710286392851d0aa2353c05086ab01621ddc3ab89b90d7e1b0426340b1814202c44dc86c10d7e147405889b9098f020403f8083215e123e5b38897128e024c4838d450bee1d945578e7f1d5102c62a88d4f01be26a404080830e860b0458280b1077e0ebc38389910cfe0d9a160c08100fe020c4d890af18e10286464851d0aa2353c329805d0e2a1c7c4dc86e101423b8c058c0df1352020402f86c90d4a2c1431981bf075e097a050c0df1352265416389890cfe420202ec05d136a123c05090b080bb02c46188989133219e4247899d014226842d2851d00ba225c63f405d8a3a02c461889890142268402e834d091e26742d289470126241c43a88810a7a426405c830107021d3447c88fb1a22226c62d8715195e17e416182951d9617440a28ab0857719e461c40a1891e267415d89b5016201741a685a5183623dc43a80a08577201460d40a181be26a4391853d03c6311a02ec0a1183623dc5c38ccd01be26a4058848f133a16940508c1b11ee21d447d889b11fa1e4402e81e319061c8c4d0405d986226244ca899d128e024c483805d070214d41818353130a067c4a4853d0a7617e42f9840705760b0406384c7155e3e4229acac91339017602e82ff060a0d4c42740a18162123c4ce85a50e8e0c7c4ca80df1352028404e88f7170e14d44da8343211114d64ca8c3106522622058c535091e26742d2874711f6226c47b887519b60c7c041808100fe2584247899d0b4a0c944c280b10aca26644d0853b0b9e39d468e4cdb8106020403f8961064e26d260dc48f189e267229ac535091e26745e4c5a5183514d6247899d0b4a2f2466d89b50106020403f8961091e26742d2881511023384610853d0a76261405c84450a6a2684041808100fe258404f809d0a66338c773811899c7037c4d4809f013a01fc1ac899501fe0e6416b811b05e61cdc72545359342037c4d4809f013a020403f8083134a3b54072811902360d6c39b85351cc93386041808100fe2584247899d0b4a308440a8cdb136a020c040807f12c2123c04f809d130a159416b80b106b226541cc82f50172046c0728d4099b7123c4ce8ccf8b4a351a4b8c38f12e132ae064832505e9315e1c489508ac70d6402e80e3013e027403f856297eb0c94659456381622fd408c448f81be26a462b89b50ac60204341848f014202746558245216e0852655c357193742ac4ca4c3181be26a434180a1013a30c264bc5c716f531de06d8c65869e0c0a62bc48f135a340c4cc872711ce3444768477f81be26a433f80a1013a) (ReplayFast.packedGroup 6 0x1fac0eb4ef3873220fc47b8927080e2a5460a827320720524779494d8d5225342b14f938a6214cc44e4f91880a2e74179423d876e08f27c4c333065a27027c1c7590eae16e47024f418b22114c7288b709e7309fc1314d8998b636248434f21977e0a2427186da9e2b1dc46fc4517858e145a77ac1db05fd3b463558c5c9c6323845aa8f5d1da238c4773c6ef1f0538c61f28ecf1c62238c8234ed19eba23845aa8ecf0ed22bec2ed88e3151e42848234c2d87a630b212cc25900253afe19389f484cf148c2928df50a46099c6768a089d73077c1e283049a83180c6a04e759332277a147ce75078a0f1c1474e75860a39d42a48b690ebd39de1be8189027139d606e83049bc30eb41d5806e9b1f0ee41db806e8bdf1d6c3ab83b916d1099e29182671d7d12862508ab0851f01bc5b48de084cf148c2928a4704ce292473b88e716d623845aa8e750a52149c00e899f12ce24a412e828f07a21d9c57d87690dc21ba437885db15ba1a9452588e30d56380436486cb0276294464687490e8e19442cf81f704123ae43cd85ef13bd0a3e00e825d06ee0dfc1c0815702723804046904d203a18cc31681c503c6194c6bb89f484cf39dc4738d1111c222c45aa83630a4614a4293801d035a1494523899f12ce183c76886691dce0e041338a4d1de21b843b383db14360ebc6c78a5084cf17f43568c710dca1a5c2ed85d90e2e0a3c547880104cd3bc656e86a5156a0a2c26c86de9dcf0ddc1e88ee38f4a1da276bcdf5178d3b4629185290a4e007412e8ebf949a1b9474ec7a50ec939de29185271cee194c74e8a4b1c723ae62918e9d149614a4293801d04123aa64ef867b145538e63258e390c9d3a762918663145539de3948e758a460c9c4fa831f065a0ccc50d89c707523ee2737c32905c207e46304e6d9cda278c3328a5c9cdb195c33889e49c97164452c405d80ba4162713c05d2081058602e81609c4701748284e1d80ba413a005c05d0015381602e8fb496d301745b44e0180ba3eea479c05d11e537e602e8e2699a701746694be180ba2f826f7c05d1de937ae02e8e22980301746004de380ba3872606c05d181936f602e8dee80270174009401180ba004200ac05d002935d602e8d749b0f01746c34c0580ba301259dc05d16752ade02e8ab680970174025404d80ba013256bc05d15ad01be02e806e956701745594a9d80ba2a7255ac05d156936ee13c83a29b0b0df41bb81892011360e803872a9a9f195c0e98ae704f20bca0e3c05d038e004400a8013007e19326a3c5fb0cae18720aec15d1f7135068038a809a6717f483c4d2182ae04e2685c05d1f6a1d6414483049a0f01746ba86dc9a0b01740f48fa70c6213840b04c2d865a30b439443b380ba0eca681c28b05120c1a55ccab91c02421a67ec0d706960c02150c72711d2226c4708b550b9e16946318ddf0be6329c71287691cfe0a843f04cf780ba2a743524cf580ba0ee41db837100de2adc259858c99c70acc1074ce18d4e1a8c157825e99b70ab412f4ccd80ba16d42db8fb511e5331602e903b0ead326e02e87711c45325643c89f4991b140c21f84ba9907006c25a826098f31a043254c698baa2a3a629c12f06f9311e4fc83fb14011fae3f587e298630e6c1628404985b23ac3c888df154623844158b5507120b7c5b790871d9e37cc1b5836909a2050c357879b193a06dc74e46138af615d40bb8612983f0f8416f8cf6983b0f8416f831c9837065c7424be78412090a5d1c2df13d92dc62e485f096db3efc3a34b5f941a07444eb4b5980d217125a4c6b914192d1e4f789bd13da0cac55c4abf8cd6114c6854abd80ba00447c44a87a05227ea4dcc19f1f9230824dac65508ea114c28e8f41183926c602e8013002a004446c49ad8566071e02e81c693530b7c5f349a18d722d224cec661168d266610b8b08932b0cac84147038d6e33d2380c05d02aa01ba2e0c701011e1c0a2dec5bd00d617024c8c721206926363358f3893130cd47e649858cca2dc24a4c0371f6d251e1738b08921700d473647cd8cc61f32483c33d18f11f8604b87e0920724d473b48db8bfa4152016c337005921ce19a8902907319ec6f148058cbe3f423bfc5fd183d1d3604d8f908e4700dc7c9426d88623e720ddc26d0375158e1558ef08a6b06fc80b451f80ba004c00880151139131e02e80130022005446d448f80ba004400a801312d9123602e8ba2838f004c75f40e596b21cba06fc3af0eb502861c080b90601017602e8998813f005c0f18d6e813b0e64041c3211989020605c854280ff10f4291846280ef0e046bb4061913632ba02fc5cf08ea124c822885880bb018403b805f00ba326a02fc43d08c5017603b80df1352017c030807f038e118c02e80a10c4a1b744d887711cf2039202ec07f10e602044d8805d058226e202ec6af00b9020603b81c700c2118c0418081013e1c1c04e43679136024a04ec0df1352020c04e409f80ee01840e3846301be26a403f867d0c5e14a404f42c18ee21d5a04fc0df135219f441c8523013d071e21e8076813b149448540938b9a16542f8407f936a01fc4c6851d1efa23a45c3889b012602744dc805d0d7e1b0424785cf098e268204ec0df13520efc58281c68127163c63f8d4e80ff26d417380931372027403b808100be01840e3807f0dc21ba43528a87135a)) (q (ReplayFast.packedGroup 6 0xb2e5098e5514cd093e12782cb051943ae2e78a0896b7454410c84450ca60e048c583f7231a19fc43e8b5b08c20eec58490eb21be43a448c8957131e28144eb89ed11c2239c4748df70a3a35dc5aa885f113636e40e6874b1bbe3acc6e08da909a23c725adc3812232118c8ba86a300da0f343708ffd0a56463c5ad858ca31f1dcc0bf842906962a948a4872711c22d543a58c6322ed46362928137a232118c87286a30d4e45940358017026e0234383518b8796149423151899532284a8c3ca191d82289a402c805141146165258c871399460e5268c87139d46064ce89ba84e71c741398714a2ff0db41b58299049945f61cc8a0296072c0c48a4d719ae2283a8bdcddd21f545e60648be2a2ef169451c5175a23243948b28012a2e7108c21383551b2945c63f381d4a2df2f8c0a68d08a2db123c6ec896c959f2b3c3944cf985be33e28b5c75721aa1dda8b4c3d31431459e1a48302826f04dc12c850b0b19456e51e915b1489459635182af0d4d458e3b286e922c333b4507515f94e61ca28aec6b9188507960f282fea2b70fec51f515987b6280a8abc38f06d9455612986a6a2a7318c50d4ba385ae2e8a8a8c525009d453e526914516fd45361f08a14a2970f845084aa5942a29bc52889d305be0f843938de5154a2b0a8a4ca1317ca293a738ca1514d239c45365147942a0f54513514594220f5451151439b2a109a8a0c767227f1ba43728a64a27b0d34180513b864e27e289cc2550d4d44de37291358b9e293276cced9149115f60ff85cf0af944ce2928488a263147402f512f98c62822723c3311c8d30163b88c04a25b32bc514512b945629347b28a4a843314c410c512982c6059418242198a4a0862893ca0901de26fa10cc489043144968748b091a12281a831ca07128e27ca64bc38f071227ba1bac7711b9508662928c970432418c88c8374a2470ecc18243758b1a0dd435350638a4a0864831853121cb44648728462a2431ca4880c333139543960368ce08433418c88090fb21ca0f44299853121fe233401f87671ed61b84820851e837306e410c511f96122a0c508511d8e9616946cc8a40a1fb43f416b89471422283c4ce89d6a1fb27b44fe89d521fa27ea88bca4314d6445c537511b8e0a123a88cc4d50876118a73ace751411445e51a8f6514cd445678d890c9abb1abc50848d98a6214cc46c88cd1aba2372889ca09190e26fa888ca1b142e2014510510f8a6214cc854c8d911ba42a446950e5811a335c872510d85b20e0c1b551018a4a4402885ccd708760222884c3570d0d2d7e5af89eca20f28bc52f82bb13c52e465c88eb2a20b10e424340658d020192881ca7306422892880c531009d43fe29885330111438605990e0a1fb0b7c4ce500785ae401a855d0ab14dd43ee2988533010d30ee5318c3b14d943e65788748879701ac03683caa0c7149483150f794ce284c7388a6aa1c72bc48718a62a1eb0ac4879c2570385438e3568a6ca0c7418c87150f18ed21d9c37490aea1df284c5038ffb137d43b615a82ad0d4943ae86890e993d2266450950e78f22145a871c01b009e118c31484d521c643960c781890b19438e009848d055a070a870c155026d418e0469063011e0fd264acc9513f5437e5848a1497430b645d050dd93f627d44fe880513e12f8e5f18726a1b7047408f815b01c54366301863ea1af29043018a3ea1ab2cec3af50d38b4a28f2868cdf70e51433e5358f6b14cd430e86187669e473c8c53550c394be1bcc52e42a194d225cc5338a3f13f6292c1fc82a0a17b0d4477a50bb86a20bfa85bc5cf14a142ce85783fb2163173c52450af8b9e292a856ca4b18ce2992844ca5110f229a26b0cd6114be180c52e50638a4a325c8319088a15729ac6ae8a42a153169468450a5a09a170428650638a5618a400d846320c61354826858d0b820dd432281c2a147173c52750a1859e0a32844c5250036013a841c75f0eae0ebc3bb508185fe0c141a780e0a0ff3dbc4ee507d947229346aec5a51ab941e64fd89f513fe27f43e689f0a0c718a400d846309aa136c2c6850d06ea119c32381c2a0c32a543a385a514313e5e1dc806e9c073e5c3d783e71c05417627186a298a70ecc62950598bfa358a82aca690b3629521e6c06b00da0f3258ec657163a4302829c1e906920c1a828c1950be605ec086504f80de0eec1ff4be783b62f9a58ecb1d0e5941161048fcca0831924328867f041d40ee33f903983ba2b7a81ac44519fd3eae33a8343058e3eaa814c1e5060d2e160ce819f1709306e60d840a9f573eac62d50178cfe192a769c8e111ce2d546888ddf16163b4a7d1cf6f0d5a3e8a804cdb713a5401e1c78c430fb20daa800c2cd047d3fa61cc84069fa326b43274fcd8cfe193a7e4c89b0bed1f9e3f3879e9f7f414c47e4fbd89061214008803e9f770054008801300393ede0b180e085a70914121828305a53ed66b780e100d207ba7cec4fd090d3e660f18302998300e42b4811c993b138c3b88c9d084e108c0af835900de0a046ca837a993b138c142806f20460a8c16847eb86ae108c21282cf02be01ba1ffc0d706010fe62e785a507fe1d2c1fc872b11d2226c6608b7e87f30fe45bf43ff8b4a173c47b88fb170e226c3958b7f07fe17ca2bdc59b0af50eee1de83bb00dd08661cc8c9d080a0bcc0078219040a) (q (ReplayFast.packedGroup 6 0x6143a491b314e61ca429588e720f222dc54a9110998723dc5c3913f0ece457c8794c258b4a28a2469c3d1219d22763b490af1ed644d203bcc25113a01dc469489da09a09748dd84b3096e1a940f0806f0e0e04bc876908480ef00746618c25003a18cc29885331b3612dc2c5807704ba421435290ed0e0d01de29885331b36162c0e2865311462274374876707a201dc1bc51bba09a09740e184b70d4a0acc3834c25984a00746614c25a27e3094344801d237618cc0ee88d38a6614c446951bb8d12194c8dd91b9038a07748de837f06ee04d41c085311aee228a8ded0fb04c146ee344801d03ce18ca8dcc01d0c65413e1a5904ea36f14c429980848b8b408c2e24b5980da2d628dac37906fa0ab413043cf850e0f3a8cccd2f1aa5441e47b88f9115234448cc9106a35f46bc55b51b3944a0e644ff51b18b9e28e28d7c5831f5d46b628e8a28803b149400e84df0a62118a8d5d0f30ecd46a60ff89dc8f1b17ec3c651a7807e00ec2af51a584fe1a9a8d1cde106f546864ee8a41147a28647d189f298031dc4600519f884e1ccc210519d949e21e4533401d8a6200728bed0e322f9466e2858704a2234444511517d94da28dc522917d14c546668cc8dbf13f946666df8ead13cd465e51989e713fa29047ec89cea30f1ab48bec5fd0dca26328bac3db13dd45ce4f981d113b945462e388cca2631dcc8b948cd98e22332879c3db144942965e38a1ea0fb0cb419889d89f271da43b290a90de62332757c3730d4d18a61ed8a2289b704cc1bf4219a00a1d9209bc5070a16194202fc25103850076292804f0a4a41f488b8533026e44646cd907d0a4a18a479e84db0a56445c2339119026e08642228653003a3abc5198a65149a394c02f4eaf992a3e4c0998eaf0b193e4e89f90ad0c061d942e390a521e607dc55588b705ae1eb200ec52b0a66230c7c991310039445e33e804ea1870b5c67d50ab810e0224042911aa1530f6c510507d8a6614942228653218642a48618525223204dc222904d0a56149432990ab0e4e2384595880518ce41f4528510f91621a5a885c3991b3143f661a88d30f9b230c3e68f92a187420c09b508584ba0dfa6d3c3b31b4e448a10cc52504313ff650f83db2185335e1d48546919b2f1c5114219891208623e6c01d0f9a233261ac013040e43ca10cc219009d2f7e2d28a40919716241bf44699496286c61a8a4c843304dc10c84690a662d0422288cb0cfa366c66b48d9a27e318a465c137043211a45a084451ffa442c222846908c614cc314806b210a194c46585c721561c9c4708b2b178e461a465c5330c52118c035908509b61114329858d0a56236409990ab0e4e23845959187100a43f45ef850d0c8e070c1b9830501722f8c37288caa1fb14ac314910521f9442e329904d221d43ce8798012a1fb45b48bd911aa16728941ed90cea10b0ea47ca90849ffb04dc5a08629043211a429984450ca61a24231806b21020e046cd852b222e422439388e116562d546cc88049b3741340448bd98d464594383446989aa11a41d9862906ee0de489181350e020954128910a830f2c248c98a0d13ae27b450186e51f4503ee0c380fa883b2de450443cb811e366a09bc525026d0b0684490b31ecd06165348419144d04de02785250796061433e8489058204dc295841c879714941e54429a27e2a6220ed13f1ff90f2e0c2867d0c52086479e8489026e01b403584890c520f2c87e91190d0600e4314834d22a20c0c295853301c21074398811508520b4415182a5038643ea20ec34d17b210748328187023d0f2e03583cb22a243f633e868321f945462998efaa26728cc6a189da9ee73dcc51f50efa2ee29427b9c5a514d13bee18282ff06a603826b6c5c71ecd061689981848f131e243a54cc1942a29a47b98a26992f325c8be89ec87871d2c3a386af1ad906168a881850eae1d7c1e18cc10cfe1ddc1df8b0923261b943b285cf1ce314ac5044cc1998211145338a350ca6147402f8efa99830f0c0c6c52b0ca606321e1ce7110fa454433f81850eae1d7c1c0877721aa0efc1e083c3082e13542308ce122ea2c2400b8ba3030e27b4071852b198243ba738d151030a04dc230916a9a77092469d4b5b940a0f5450b480594da3b045204185830a2d6c40291509ae31c9c89f88e71a2239c43b383e1142235c4502518d8e4e2c3c75948058a562012892ca69229a2c8a870c6af0e2d2a9654c91590ecd20162928653100a44648728629088a194c8c691250e4e23845aa91950b8e1634870830506060e04552519599da31c450848058cfe20128c9ca11128e27f28c8c861119d449683190df0b4a44928b0d0af22c1462e50a85a5140d06165ad9151043214940c24805a1ee063689f872711ce22dc54c8a11140a20145074187831a061a0c2c445030a19fc66bd13f0a564224631907c830f061c2c64185811a335c2228463030a462a8c7cbb7079b33b488941858ca61dcc045806d05a214ac855872711c22d541e6858d0b8e06143b48427229a0e0488e43cd8ee6022c03682d102fe109c2148381079a2a961a5911d154946365098e7314d5462e29590e5a29e1b947fed15318e644ba5add1510432194c5ad918d0cfe21f42928445223243948ba86a322aa1b847fe918b0ee6109c0c2817f0b19462e8c48a750e5223845958bdd230d) (ReplayFast.packedGroup 6 0x3b326c0d0371b0124be190892e91ff40dc47f46ed8caa1bb25c2c0211709327612e8ef08eab1d5464e4d0b80da342a91fc657101148f617389989b4f01b46d3503b803640ea5b8c59116e125c616c89709c933034724523b8c6e44fa8abc2d922ad48562a882669a0f138c6834c5f867a317a881c3f7242934ee2608d3aa07f0b9c8814c83811e320a807c4c1201d05fe0bf903ea03b10ec80e4e278516389a91cc0970132103291bc6c90c5d48d62e881970be545fe054917e98d33a8c63452338d9218b48b2862e830b1b240c2862ea46314c456f522f947248b66338a40a457288c9128a16a453288c50d85cf19de2882913c3590ad54896356898ca4470f8487852218ad61ce290fc65f0cc2276a90ec7750e75486e54c8a08a433078c70e5217947e47a4591474186b61d0290ad20d065626f2909c7fd11a148460f18adea2cb446429ad1650a6a1a9a907c8211de53f6619d8fd8a41b0c8419289c092eb28f44f9897513b9384649a8a4b215e47942a98e251c211d763ae8ef2a4170a1c0374ee1816605540704bb397663b82904cb791405481e33389e2965b11d428e8b2c9f4729244fa8a1b13be3e8c526520593f21ab44fe41198e7a04642b552038b6a2adc70282890eb1480650691ff97ca29228feca1f141a27e451e89cb07aa300a8fdc0c9033e2e4a5adca0513e22d6c4e18c03142d37ae60087711bd61aac6b0913f131947e65848a0e9b37366c85951f798021dc41a683bf177e404c55b51ed8a3a28c26b7c1db1add44be89791ec925f24bc8165191a32212628fac2b1042947ce50a8a4513a6289c5009147180547c627186dea25f14ac3748e55225d475600891d4a3df297c6338a48a3db14ac8b04bb988a60c0417f80b9038a2ee28f5c1bd007947a61f08a068de71bcc51951e7864627fa8aac8b50c85160655b85810da245528f2c5a516d9478e28284bca3c32da43af8633050e0f22561ca4d1586273a83cc4cd20f1477e4fc85fb13f547760f38eb49b8b180c6e2486b90d60b228edca5d1ee634f282ec4b320b947661678420a3af01ac2718c84a35726ac8d58996a3ab004c00a8890a3a72f7c53650c19aee27b2376c8b71a221bb486082910e2d3cfe376870b1e7e2a3a1c5c38b04de3562435c86b101d474655a875a959b0cb41ec8acca39f2a743af4ccd999a3312800c207200130de1938c36a39b09740e1407780ee1a128e5c3fb14a1472616b85fb1a86471e43788b2a38b0ab41bc4c85990a163245cc8b91149470e00b80e0a38345e402242eb85d62f8a8dfcced140d46f62e78a2aa377026c04b85f8a357026c04a899f08ea12628c4cde1214d457e175853e87630ec40f242538e8e310c8c541d983b2094c1465151808a126a898c4b3209943f662984b30d4d314e629806e8213031c08450f7808e08b2876c3b3214d437604b80990815433e275863c9f2f429c11e8f96a16738143af50a786f20ddc0979076a137174c2ea8a8f155e16ac1ce874aa0f3134430e507784aa01ba7b1c8eb0f2223845aa839d214e1d2a290cb55114e1b0c2908d469b3712cc2724d878742426a6b8c5a920ed2e0613e8b809adb06742fc4d3b89e6403a150ccb113c506361a183451375061669d8d6c80ef0a840c2818d0d9218cc03b868903ba079c6708ab7096645aa6b6c1eb156e2c1269dc2870d92078c70284b319c133c67298714831b01dc87b818d00ef061403b8b69077204bc364914107a20de2661c5cf143510a62d785ad0f3506162148a670dd206148c44cbb8c4e1b2c0b04ac781ae0c1a546c4ed09ee232445a8b24885310a40c282a10ca61a240f48d710c661aac2928a8d224a07a431987270d5623845aa908719a60d247768a98951b28545028a07151a3df23e6c6ab158d10a621481850ca632ec5d1872707c21d9c7828ea711c22d545c3838f18861aac3e64cbb830a194c5028a0f13da1ba4193872911ce237c45b8bb70ece39c42abc47519e2155a469c6ab189d10a60c286530852234a61ac32713e12c0e19389f291a744fc50a8a05142227b435790788f9b20b469d83688d230e3c16c836883fb07f43484625958e0bda1d5c33113ad0a86312801c830b01dc31381850d9638041d582a088cf0f4487843ab825e0ecc8948466854301dc0c28e010d9604bc35586530542299c5378a350dd20eac8d58de108cd0eae2c7874711f214747b142a1825e1aac32982a11bc20eac233c4670b8e32ea233c58d0d420df21d5c6530b1e1c9c4708b550e8e0eac1938a0085431aac5398467025e1f3434e86a10a4a14ac6c383d10ece1ba415047cd8b1a171c2e0c7690eca1ba485444678b1e0eae39488e116aa1d1c5348a370dd2366a0c2c18500ee189c3448ae307561b7426c84e309ba42cc2e091510a66163409985310a56119c2868c350f990eae1d88281198506166b686890b8201dc31381850dba136427184dd0a66163409985310a56119c28690fc830b1a240c2807700da0eac14282811606234c89891a2960714945815079864e366e28e8fac9a831dcc2154b03960629a45368a01064e0b5c6a04b0380ee061435586890466099410b83f70ca614ac39388e7116e437416b913f11c2239c3b38b55172a344445b83e70e921d1c86e814f0b5a0c9c7af871716062ab20c2c0770d56194c0c24cc386ee0f448a041859986)))) (q (q (ReplayFast.packedGroup 6 0xdce233867d2529037e2988467007a00fc327867d136102be3b880de80bf14ac6f5929108ce017c2c781a9235e438c8be874723de23e445f858306fe092446691bd1abe02bc52041a990fa23648f8405f9bd64a44233853323aa14c4044804f03521b5c02f83cf1f3a140c27283b306e50f3e8be86d721c6119c56c8c0925160e041d986b50956139447c850f1a22233489b871480bf4a442338deb23aa45f48f786d721c614c40278533011213747ce850309ca1634097806f04a20ddc1c083cf0d6a017c1048ef1119a46848de876308a62a4226ed17d23de438c2338ad91812468477e82d720c223dc77888a911ae17f430b8a411dee28ca0d4c4671bd6475429992910112013c26e8f9d0a063f8c2c681a9076a0dce85e928a835302341f881a91b661434340864700720dcc3ad87310e66048458d498985ae27e2286c509041236c41c083f10d56468477e8def0a1a4904314898913cd14368588bc689bb14cc6f580892522119c56c84dd076a4a2a26ecdeb011a14cc23391d5011203fc9058ad900724a4426e86450a0a16340978db303520dcc08d875a86e70edc1b990be89bb37ac046853308ce475404480ff24162b6401c92910ca236c46c783b9095606a4071850d09ba046c3ab52418dca4682905c4670a6637ac0448ad92522475428486491b621b841da91a1a3422f747d751d58a661bf42988dbd0111465e29992791fa63abe00a8013007e3aba6f5d2911bd63e8c8f8858f232e45f48f788cd237a357c92651978a664a44233927922f73f4c00a89b09fa3193c32482b30e093e8e7d18531090d3e8e0518deb25223e8c36b85330a62119c855804f1f2e1c14944928522f604bc2c5837709ca482a7d1c5332522119c93c853113613abe7e8916c9363121c8b686ff248249144d8851323a937ae8d78dea82371cc408d8b1a89b71b9452041c78c9608340e084db038d37ae2338eaf0a664a3494880a30a62121c02790ab1f2e1c14944928522f6162c7f190571bd53e5e328916d0382136a58dcf970dca288c58d91969f2f468492c8b791f4523662da8d8f156e16dc54e825511b13abe7cb86cf09661d7c757858ca51b4a34233529994323ebe50f8a230bfa3eba946c5330a624a324d6c64f135a1922946c681090e2b6494652918a56119c33e92990a12119c33e9290a53314cc23392978cfa14c4947c487251e2b7a94ad2910a114a4e28285030c914a46299853123d648c2284c64b0a12193a947d1eb0c9d4a36243803d0c9d49f693e89d2a40f180c34b4bfb97f6481c5175197a32e297a1b8c3b306e2389c26c858ca5170de41bb812f026a2e0477d5207a40e2972944d28506fd4a1e00d8e64a50b14cc12b8531010d4a0e5068a0f07f62852940c2551c021a9a408c811010549fe35f85191aad492e9258a4a99570b5c655527d939a0fec4e5527b9dda1d9a760cec1144149e629881330a664214042527786b6371a461c93912ee26bc55848a3926225bc4d38ab09143138c36e489191ba222c461889111423f64451527594020b5c5008bf513a549ce2fd898c8eab1dc43aa80dea38b47141be46f394621bcc5ee5259942e27044ec8a1f1fb227ba35ac74b0e92474c35a90d2a4572ecc60a51f78192043a016c2d70059476e1ad8bcea397476c53451c98d060d441525131940a301c4eb44678a56119a895d21f13ca19e451850ef944227bc4ec91c91445429e190832913a93f8e3af84e51b1d3ebe9158a1e9ee703244844e11850e07d26f5c28903e92f6651f841914312f264f78f0517b923667d7913888cf23642338a49149628e492c91cb1bd628aa233c8d924b244bc5e48c0514a228e48958bd908cd2f2646c9259180a43bc8978bc913e92ed65da874a966f2cdc6104bc9980a294452590a7149a180c67288f105ae1eba46cc8d924b20d3489783a9060202e489891f710f2456c52e8a691ee61ae45e4853c936b1fac3aa48d991b244c492c8c9b22b626d42d2887913f6297416b86b91fc6313c43f889511ee21d470849b5a262456c5348a63216e26d451b513191b2496489790a797b2378487883d1214d2f6689886cb096643fc5ec51318d9644c2938c1e9217549be5bc8a26a4db01ac03486dca4d7078c8e6526987b643c2233c46721d9499e1a99262a4cb1a0c1a88d04a4c70ecc711830103d6035c037401d8c6600743175259a4b2286c930c41914953ebe2c2837a9787197c5e143d79f5e098215fc3d7057e102a92fc51d204e1c72023c7950f36011c0e6822c9b6f11d46db525da04e1e44205525b8b4e066c2f944019192225c20085f6a4b3173c2e05257832e17da200c76d08021c726b6cd6d155d441e4538b2b220d311e62389faa3e32d648f85255978e286a929c9f524a32de44f7524f8ed21d941e886e11b79493651c8b791431492e8e58a489d830fec50f4be98b4a2cac5aa8be91d810a960f49219042b091c12182a504294926528914d16fd491e6a189d899f333e44e54f6d998e32ba645c6551eda322a920c011002a4902922c011002a004c461524386b6364a920c01311b9441e7048ae7155e3a8c7894ae78d7a074c57350479d9e411a2abc6630aad2e1604b8b848eab1d546b54cfd877a33f23c6c6590f19350e3308d42981b14946064e839c523a0a172c02305c9144671485109de330248834ecd866e) (q (ReplayFast.packedGroup 6 0x1dc43ac4e238602388c06e828900dd24ae1cc83db182a3bcc49588fca17f380431981eb03c6338426b806ea15716cc2e68a0a8bc3148c233455d8bc215747e8509582de05b418b4bc1832e2f0461950619b6e290a734c32b13a135a633f8fa686230cb48498310959b26fc65589ec8623197453d88df176e2a8c47388b711c22d541968477062126464ec8347138111de35f8d6886232d5484e879f159a264439084770621360e0f1801c97b72f6c18a4acd9b0618143038e6900f62b324bac975140d41663408c80a09744a477d443f887e121a823ca451a5a28f281fd1691d0d402e5068a15231634b2214cecf0852411a7f1c1c1041d3a1e50c89f31d0e27127dac1ff04553e8e16f8a109c6717f41938e329f3b28dc0c78a629cd31e7c3cd87811cd203c47c7436d824e0db27cbc1e3038d306e7fb8c1a9de309f41304eb583d20d3c17f4eb1858a1acc38b4e3385ae360a373c6e71c6539b635982c30e2d39a6471877901e23c3a489c9131421383669381c69bd719d433b89da9bb3082428448a188a62f8a43ec8a110fa28d26dbca3508a629826d9c46b157d36c650b8abf143d368e4f88abf13f134a65038a0d157e2812450c6691141244e502877f14191906534906f14c90c4648983110c8117462e8900a9a3b38b492f4cf5a1ba409c55783850809335616390f6935b19f44d644638d02118a629c5a511c2237c4748b8716562edc44d8d450a7a154c2aa8f510be217cc2758c52993b1b248dc923698a705b408187e0919714742388c5b119617da626c65d20952d667368728968f262c7ad8986963740fc53989fe95c30c9c19989bc832b0654742426d84da2b848074af794da17f45314ad78cd227e23c6ca05141a1e3450449b183d63ad2148c51d04e62f0c2fd8b1d1d6218f4148879b08e6238a4b6c8e31e9925661678da283c3078431748d996d201bc3af82870c5d232e0cb9026917f0d3c68248a18cea28ba43ec66b14c120ee3348a62900b114455846478416405a322ccb71465179e0ce84068bc710fc32445c5866a26ea2c4c56724ed160e66e8de68b0319b4609450d974623dc47e88150f2214345a3457f862e20ec7f4450d87320bca283c6611b6d118e37f8e6883db2b7c73281ed00da118a27ecd5f14651236502867913ad0ee6949843f13590dce7da895886e3281c5028a0d1422114c82c41f58dfe1aa20c7c5fd244904de913873a8237017c08d8133031e04dc84291b6826f017c08d818f0266178c045837108ce0ee4046801b090e07d208dc05f08ce046c29885330a56335424685e682370dc402f84670236137405783eb0afe446c8cd83730a0e0194285411b86e2017c233811b0d0219f429885330a56162485584fd026e0704286837c8237017c233850b2236046c15788ca8a1f0f6c513450b8a0e142c324437180be119c1b885330a1e006c295858909fa022c0c790850e0a121c7cb450f8a66017c298852b19a913f6009825706fe0ad42438dd887af27f469289ee87730f5c1bf42af85560abc325437180be119c09b808f011a43fc2c4909483eb006c00b808b07da1c147cb40df8dca28ca02fc0df00be0f44233837100360ee40fa852b091a1604340867d222e1b5c286850f1816077c0de81bf06fa314c2c5858309f91606233848d0a56142410481bd181648c4287c50f0b01123625b848c8b03438c8be91ef0e8e3bc4281876908a646c2287ca8323a5123637e8adc87730dc40fa80af0b060dce2da8ab71b1e09441be4371a1fe037a0fac05f01be038e047808d07e5037e071846706e619f402f80df0036005c1e881f50b8a45f4295848723de2a448b68651026607041be83810d6a1da447b91bd115221d4229877f100907d623383730cfa1a0406f801b002e038c02f825d0a5626c4099837d193a19140e1828703ea0dc487e437380be037c00d84670a56143c233811b02660f4412e837d08ce14ac1b98af719390dce00d8017251d037e233887d01c614c4299852b010a037a0e3c5310a6600f208dc9ad091a2b5c32540e380be119c29981c7003614ac1b985c50b021a0433e8039090e45b432883ed0266062c0c181c106fa0ee41da8d8f01c616d42c6811b15a5171615a87048b03119c02f81c70a56006c1b9850f890e3f421b9ccf50b0209743af837d025e2a720e3c5330a6243ec855808519360fca0d4c5a51a3a38320c8d26f14a103f607e81ab032100f601e803f0c9d017e295846700be13742998373038e143c0d490ff0b8a1424340850d0b060de22e2c4dd1b620824286450f811e2d6433e85090a1e2284317862d037a137c13085c48a1f1bf46de8e35090225b20e3c37308ce017c26e8b590a66143c4508647117e006c0e38681090e14347cb8377055e1c120e3c467038e1c14157858306fd22fe287846710fb14cc29890aa8c8f19f4317862d1fa210e426f803f1bc23132287c37308ce017c26e853324f2143c8f8917a8a1f19f48cb86cb231113763aa83cf8ee22d921b9c05f08ce14cc7d191d50a6242ac1b983cf0b1a04bc26e450194c627ac8618a0089bb02bc36b804f09ba1a042868db106ee094403784fd89ca140427e86508a1b45f48f790e307020ea435a8ef10a06114c91745039456319c51944dd8a1236c46f084e50a0213f432443cf811e141494984ab0a061a046f08d290ca1) (ReplayFast.packedGroup 6 0x2a7c37948ed953a1b3c06e8c2683830ed415581c115ca3f5406e8a9c84c332e43b888ed0bca0ed439a873105fe388c02681bf17021b3c13082ab0489342e65c854916820ed482b837d0312342c18085252061342e1be81890e6a149c29290312042153a140c549168201a414085251349152665c85e5076a1d3c6aa8d851a1635d413e85490609342e82581bf04fa26b468581631a2e0c04399843d0c59342e070806f06023f5426f87330c5932e61da875b1a1632e46aac5b30235342e1da87590eb6138c44880171a2e23cc0378fa90166342a68bc06902c63f5265cc3b50eb21d6c27188911b0a0a046ba806f2096058c0df8fd48bcb0ed41a98fb905fe0c0408d80d701a2269413e806f0bca1d64271875a8bcb0ed41a9830101a20bfc7dc811b01ae26940df89ad04fa01bc3b885e51bea345c0458261153a12c465c4d17827247141f98378935b02240438085007d17961a9830101a23ee408d85650a5a022404285e4934b0ed468b49498ee226944d68a1d0b9a25242c78b41157a3554035806907e20374891924f03dd35563b885cd1bde1d924aec3b505fe0c044ae8b8101ba345e73b9056957b0ed41a890bd03ca0c0471180d501ba1b3c7d48139011606241309056935b1dc429289a492930ed43b885cd12923cda4d2ca1f0236286450e85cd1216285a4b0c82f086d252644a8847086d242e2c88fc691bb2bfc6444891876a1d643ad8af916d21b540ac912903c646d2445cb690c4e2b1a442c5cd0be11cde35c8daa82e305c474d8eb28abf0f143ac45579b6a28f228fc477155d13de17b82f3029609e414b448f977a1be427b864285b71c8416d82dd0f02242c7f887aa83fb1b2477f41fb91be2a8c0ff833111ce22dc332863f0e420c6418a81790c0a190c0fd8bb716d6155c07780f112921de47a781fc802b2cac777401386723bca008c51f002a0044009848f110a1d942e7852b1f75147e0098011002a4012263ce250fc217ca247c5cd0eca1b842478ba50a3d0dce2c88b3084333554321403f8026004400a803f1f76173c10c403f8026004400a803f0a46157c2b284c711161cdc4d6868106e6224239bc0150026004429187369117004c00a80110a463abc39bc467134a401468044c78abe004c0088015248a14742b2902f0a46237439b8735157a131c0cf8eaf08ce345c4d2888b0b2232042fc89611eab225c43a8e409d5f00447574d17957a131c18f855f0aca40bc9228013002a004429188dd0a3e119c68b863a957b157c39b85650022004c00a852306ae0d340f688908abf00540088013007e2af42af85c704311d761ed832105ae1d722f2c5e5234d3c7e078830f1ea933de034825519ed31a63a4827118b50afe78f83db080e102c13882bf0a3a17dc63485f8a32f11ac6f34d97a46214ea5c8c9f1142e14dc4e18b5b023628b42c885cd1371214e3598f0889e3164465e9059181218dc2a88b911262269c51789cb13c614742e68043195e225c44a889910ea35244238d111d6612642ba844f088e13c423f885310ce129c15d86b3155e031c29e4b918b222e442c88cbd138617348cb85f3033e285c1a6819f142e064c2e68ced0ed228141e88d96a32f17344af89970b22225c44a88750a7614f422682e585ca1d9287fc5911723114c29d8b2b112a465a231c4530ce614745c8877e8813147433690cd1d66218c6a487911192145c3b18c0685a7268c4b5892d06a21a045e7873f13921584516804d1476461c52b84631f863a3450e82d3033e4a7c2d385a30812282c1da852f21fd3f0e51d8a5b2002357a204c3d50cd62bec5e68f5d204e238c3cd83850d7a3f0c204529f8a3a114c72885f8a53b38d4671cce30c9d469626f8305225215342df457b96fe282221dce2702ca18cc26f843b234a01ba1d8c3490761001600280a90af615dc279c4f3094d141e7e085068c770b1c32f851d0086067c2fc889711321fdc6a48d111926126431d8bc2a537175c5d24fb39f423eca94aca1f251f3464529528d8b9a296a945cc8d0d4500f62988533007a082471c4e6f96f22872707c043033e1f244108d49021a39bc24c8eb31952039c2178e0ea51337d4942d2270ed149be9378a18a4f32a64505526f9a3228ea92cca271a32296a499c37d06ee0624499524d8dc22a928acc3e122b126064c08a46a483007c29f9231946e114c531522787b628726e1c7a51b8532d64e38cb5143548965ee8a1ca417289c2cd8a18a3e315ac5a651d589be01ba8dcc7470e9613148dbc1411b7546be2b0873f06ae1dd473c51a18ed20f9c28851978b9a32ba8c4c5cd14a945ee0f2806ea2db32bc50250b99fba312e35d90b885e30e0443a88a90a7e14ec178858f18963bda7e0c859176e3f028b4c1d10cda1ae47d0513788d638d2237c46f08e62a4a88dca3d0b22294a87fc52d23d60bfa800c7a914b616445224f8393f2294c2c889b88ebb0e643ae4e4b9c4e3e0a548c6810e7520768f48a90897b28244f6881d137d090e94984bc83e7091412182cf03e50fd65218e4b0a7903de27185be807703e407b83550a5a00ec0ed90011f2a0fd2840c1db077e4202166c20b059a091287ec22f0c9d43ee19f82dd01760bda66eccdd0aa905761a68de8824303741a9856702ba048256ac32903fe2b546584b8590ee2cac42f889509362e142fc50f7877e))) (q (ReplayFast.packedGroup 6 0x1aac23987590702101c1ec8313021234724dccc21165622544dc8f36836b26f44e18caf112e226c43a81b51912272c3418e488fab0fc43ac4459908e21bc2bb8433024a1f54426878116221162711c11b0b7a2a441ad8db517261fac05b858f0ed2489c1ed8a1713de27046f7cf55195d36d608d87eb24dd361654285f09727046c5c98d6f8b9a28ea0dac9cd139e0b5c0da4d61937a27bc4f88d378a3a348a5c9c11b0b7a1fac05b858f0b9a37d44fb85d50ba6287419082d7244e28b450e896b134624b428e8d3706b62724064819f1d9a348c5c98397113e113c92e4d37945a287439e8d930aca4a544e4845323f51fae08d85bd04660d5c1d78d6b0ee21aac27187eb16ca0f4468b8d370dd21da45168d9324e60c1a6a0cbc3145934de2e6811b0b7a1dc46b584e3075e2dec3f54d2985ae2cda68bcb4514a926d66f087711369336e1d7837697eb0b5c5fa496d8baa25b2669ca3b235a024a572d08b20e1222612e837c8df71bec1f18766909f16543d3cf751b551b7e1068ddd0c951a76317862d03d6118403745698dca273a20ac67f1a090fb63348a5285a71364646869c846b00ec11a86d705a61b2c036806b217a213c7ea43cd94760ef673d8a0685a708d4014834905fe334c14486de855b024c542871a846b1a0401d80290dae0d2435583bd1c0208d42998d6f038d08d61d48381046a0ab418385cd05a50c1e2e68a52855b4004156874911f6226c676916c855b28dc5318a5b1216291211acdf524921d2447b8881079900ee01486d70d5600ec700817f07020ea411a868123b60ab46fa8f810dc219242358769229a1d2447b8d4919da34a2156c681007908d60bf83810dae00a401d8e01046908e681b8930846b1aac11a8239055a1d2447b8875170e14fc6859060855b21f415642398d5608d443e80b9060e29bc51b8a631a1623844538238860f1aac11a887d0e9223dc4548b871a16298451a82399dee07148b34235948629143d38d0a82ff0d2468b80d102fe3bd4042420b94a63f0c516417f88820d2410586fd02fe0bfa105c029069208e432486510d02082c11a801103463502156ca6f148a48c45f142398dc21bfc008834905fe068c1a48d37046308e487e418b87da0dda0bfc6490462194208fccdb055a044e1f680108223296c2eb8a50807701ac03483bd01ae414c36f4029805200ec36786d1209d00ee1a483bf060200a436b80d701a24204042803b0a5a00f42208df50c9e082c57289a5232900ee36b802901ae034484080850a5a1b5c1df8cf900520d2408980d701a2420401d80850a620bfc6fa8239084205fc1bc9194807703440428349082a0bfc1a4823b0076047c296856880770d24088818b00764192089c1130cfe0d241df8f2105fd044e0148113051207a444486da82270efc1a4830701ae2efc271806f059e091c089842a9113138c5df4029805214bc1df834905fe076c0adc52d010900a667c86d702b619fc1df834911120c0405c8ee1005122261df834905fe076c1fac533045f14c40424029845e274452783f500522962117cdf5045e237c5db876907a22ddc1f09112845f34ac117415b8dae056c44483490a5e34145fb83f101c122261df8349153a358406982ff03b614b44444d61877e345e1a4830082b70efc1a4815b060108be880872a82b7345c54e815b01a60efc1a482ff03b6071c4448df50882193c1178b7b0841345e68b83bf0692341480a4d178dae01ac1a4884f17ed33e63408cb48daf0d2429486d7077e345c17f4cb58ee22d2a36bc08909c214a467f86ab1aaa0e041d480870412076c0e186d70d3e31e4292852319f221f439388e111be2d545db8749128226dc4bf8a6314b629448a68ff9196935561a4830105fe035468bc1db010f149c042c085010d342e43e872681130d246f483bb22f5021e0448087002133e652c8a13149e175c676469d8d3a192265cca430b36296265acd7b0bae2dd476a906b1e3e2a3a613ca530cda27825f0c669147909ee13d82d096fb006c03684e119c12ca616f8a08957b17346e091a0841f06f41074a9f943e19bc50b49ad806600d42e1495d8d02251a4a4c67916d6217c6498b29092d23b636487570c5a1bce26f8be08bcb1c34206454f9492287c67c8a0c84c30d3459a41c188a6270a05bc1c10a5e0a042a780b71c4209822a4ca83149902de2f289c719721dc450d8281148e37d40e083b524e215244ef8a390b2202dc65a8379113e0f44873454f99720a040e08771076a2de450e80b716fa0de22a4c52903810a06292811a84c3070400b83b516ee02cc6d38fd4838332e42f283b50a922d040e0826112920a0418080e11dc20fc41be825d135a046c2968ed6850332e413081c1023615245a087710bca0ed41a8873305020c1477d8ee107e20df48e2869f04ba083c32589ad0a5a11a66fa85c085030ed41448b8103de415c1be8933134a006c0c4806b07e20fcc354808f09750986130854916821b5436483b5038232e42f28ee1236a006c04f81e30e662b7a130c3b524e215245a086c90382046c65c87710602312439981e3135a14b42208df5253a3e4a0e0c549168232e41da81c116d21b4c06e8e2318921cd4315854e83830a042a48b411a1609840e08cb912922d04355877111da148c2928abd0a4e25743998c091c723584856913f08d2) (q (ReplayFast.packedGroup 6 0x1b944e489e11a43301c9098b828383308429d81c11395095e12b83eb06fe34841bb4f9d9d82289a2e2cf9d138217144de4f9d9f3a0cec19b89d89f3b27bc1a089d485ab063c52942b793a628044dc8a4485070adc0e1828305a914365ce8faf0a1a3e74536450d8a1a0f0a0b8c20918f1018e85f8a40801705c429582b50d5619f40ad85230016194c85680630ee206d65c88aff227e147438a88c9116a06d47b583db248d018e0ad8523001614ac33e82b500c6163c694d0fd1ece17346b789c914ae34a44fb406382e21b4c0ad852300161d6c59d806282e3056c29181710017027c0f18733001505c6291852b0a5a19f415a90ad21321d5c39e858f09120c7c31981c502e235ac5d19129220a459e4e79181139944a64ee8a41133a28fa882cb3109af27ec4ea899d13f905c633e865315fe2e4426b8171143227bc50e91038b9a26e284cc5230a5619f432982b5215a1dc457f8b9109ae05c484c4b91972228a20b8d23b02e227846d089e682e314741638c0711921fdc6a4817089af2e9c4e442b5a15a1b24867867d0a46119c8818ed70ee2056c296852f220a446479a89431b6a1a9425d870700d6135c04582b5027242148f051058a5a056c36481fd209a01fc2448d731609440e29190cf1e7a1ccc880c09f02b5433e85685231df31b2431692372466446405b8ef8a15b14b48674aff9442273452a8a3f146242b42c88afe9a53180c69450fd94aa343c5324aff95fe34da873c68320714366881920d13dd433e29186830a5e40e404250bf939e295c72089fca15b273452a8e4113f540fe8568a22973b28644f98a07070640fc5ce8d58a17b148c81d815a9d133a2450150ad98e22a942e6811b143942665d38a1c9d133b6c54c44a38cf2216c28e8afb1d11128625184a0a1171f24086508196fe291a832cd1913c1413e76c85fd204140c65298a2d13c227dc4e48fd9147540be68c8a0aa04328444f38c1f139d40560e88372a00b28741ea8a0a959b2b345034f0d9e1a27e2608ca55145a304451d43d9860e0f6451e476f9bea1dba7fcca4b0bae2952379c6f30ead3fc64ea8c0713e13efe1da8c4906fa02cc0aa89a49eb33d644644f4f87023efc48f4b9f9efa2e7c55d42ef85de14fa0e0c1c1138910265068a050812275a64ec6c91e6a32747a74ce399c619220cac5f3032a17c207bc75b01ee1d623eac3c70fa93bee2e789f4983f03bc1978c1f190d3b5e76b8efa9fb70d647464f9388d63e4a721c5c91c853ee61a881e91ad2091c1428fb89a3b1fdc6a48d111a393f567aa815a9f7736f40ad4fb983d23f6a7aac01b2421002e7aa83c716d2002c3194fb18b2227827c9c6e11c693e0e29a929320392b1e0f48d6916d21d445634f75a35a3eb27aac7590eb62da431391289e9f46943af4f3d91221b246628af90016059485f40d381a60212240ce65253a07b424091049e6f3b841804c078cf2301a790c5cd1ecd3c7e3b88b629dff368451d4c9f993e019a153c42508560a9c1684efb8d922be43ab816500de0a1c21d8f3c9ddf1a048ed4ed78d9e1d5c56984df03f93b3600d844319c138e600d8e389d5f14243278e39220a4a1a09bc67d026e2bf274dc6550dd6433c38a4e778bf61804102451f907e23dc618909d0a3d346e4fb89ef1a3627d2711c2df1f6237ca6dac6a50a0a1a9a472c6fd11c9364e296852b1ac31a9435484d90975056e297815a823b159c1a980db0239347616386791aa61aac0b84d17823637d2050c897112a21d45aa92410142247a3f5c10902360d8c3f583f706ae02bc68b868315c62f3c48a898b13ee28044f889bd0b9a32bc44b889510ea2d5429e90990e8e247c0638dba9a2f0424057835707ee046c1b184e9145a28dc4f88a2f07521cdc18088f7017221d492044e9972613a46578897112a21d45aa88471b2e32245a790990e8e247c2bb89a7236d2e4e2e68b928fd7046c3f58bc70b9a27dc05b83510eea364c5c9ca2d1f860c1a3f5c9ef016e0d4451387751b262a4476045bd946e28bc1fd8a3089d33f0c5294109823616f405b87eb09d2046c2c785bd016e1fac6da81091726345c6108bc71381345e5958895195e2e425c9c5cd1392173450e8a2d1a6e225c43a8c20821336d4084811b0fd6163c10b835b0aca2f3c6e3841f0ca6170418385cd143a28b452a86e90a3a114c2fd898d0d7a2c9635d8b850a75248e5188fc714b921a668c8a188213046c2de87eb016e0424274c9f708e334644f741098212046c6fa8c7087e70df41bb818907e5042608d87eb021249ba22cc4d71919042608d87eb1bea4a1408d858f0fd637d408488951a323cda084c11b1bea1fac92a88470236163c3f581090b7a37d43a78459144615d424e86a30dc2404222cc3630236163c6fa832116563a84788853b169e211c16b886f0aee15d421984c109d2225c4108881124626b42a9812508b211c443444e9a46a17c409284e910d12a1e1ec8fc717210f664e58f83143d04266da8b930fd6046c2de858f1c4604247eb83d9145a11ce68c8a1687b30f647e38a491c8629721ecc68311da0f648548d1687b333bc0daca571a32288a084ce231b6a2e4c3f5811b0b7a02dc2c781b51372254c48a898b13f627dc4f789f11ac2440c0cf851d0cbe242c44b8899113e3e0c3e488b51a221e4434188ed150e27f438a90d9164a) (ReplayFast.packedGroup 6 0x2c241b8408d8a4a119c07e811b009630146008531010a1dc43ad8b3b0a560f045b28bbf1c221b7c13181c303ee02347e8846b161212f2046c08d0a16475a025c52508ce046c025867d02ae2da446c875f0c5e3e5c6b941578a4a119c025867d01fa046c0b88187003608bc28585090b1a47ac295815502ae45641828b090af508be295852508ce4a5c02541878cfa071a0b8c52508ce19f40e3867d0233006c81c404b8a4a119c07e811b009604641f8875f02ae16342958531079602148cd8171030d0466292811b009603f40c3852508ce1a0408d852b085e071c6ec82090e0a31e2025c5250232038402581ab850608ba08cc06b07e242ca025c22f0a4a0384233852b00961d6c18083050e6603ee0de8e388097149407080fd0a5603ec29284670036046c75c806f07de445c295804b035610bc8ac8f39078e13943a88119063e0bf40e181f7077215ec2e78e23209e153a1f7c5250036013c1f7442f81160f2c64243ef8a560fbc3a887390a4a15aa1dcced907710fbe292811b09ca0f1e051808d09fe32121dcce23141103f62928467023610bc3af8c010772090c03584af1ae6038404280fd05070d4453e40fd8a4a119c1dc8243095612bc042842f02363004295858b0b0e01ac1f780fd00220abc106924d05050ee621787570e661494233867d0d021d7c600811b077242cc1e384af0956038404283030a5606f4243924d0ca110be292846709b2090c340867d0db60a2c3ad873320261dc41dcc5250236061a121c3b90bc6090a1dcc5050e0a478c04583b887b32de4526436586b62a42178ca4d139e327c56142d58bde35d436a903c857f27bc16b82be84af14ac00483750a5a14bc291825705aa0bc41aec41914a90bc6296852f0a56148c004837504ae14ac68c82d5943a2e9c51042b18562084a12bc77504ae19f456f91eb1a3e1b8477c903f0cfa2b7c8f58d1f0dc234649124257a4de082e1058a17143a43fc50f420b9812082c2c78591223628b44fb89e1244e114c19082d703a20b1c7c8838105e21d7c4648e8a8417302494790a720ca082c68c89f68417082c68c8a2c8417074416381b5072e114c17883651a3222ac4648023018625ac4d190b918b503e600485650a4614ac297815b07ee0dd41ac8bcf07b210bc01c90db01f2095c33e820b1ade27cc4ee8a45147a0c8c16b8cfb12ea493c520420b84162e4c0d68b0905aa27c44ed8a2f140a0b5c67d835c85ab2e4c80084e9195e225c44a887516aa211c5a7853b1d423c446cb906f08ee2c2c2ba8765088e1bbc4a24257a002295451f8a310d0e17348fc8caf04ae2254109801116aa0b54320442f8a56148c80080090a5a056c8738eef22b629542e6892287b314ac00483750a4614b40ad83d921ce2e4c5d243d9801218dc1ac8bcf0a560dd429185650a5e056c01c868721b603e416d82570426004416a83d91e4228ea1ecc3d90b9a4a345168f6514ad0f6631b8f6685ab097416a42db96122e9c50542d58386189c6da42bf93b22674511421f87b60b1c19182d70aa20e640058927036a24bc57d8767107e071401a821f0dc21fdc40a88211e0e3d6c17a87c71c36030c51e41b585ae0f6c7c8400b866a2a5c1cc916911ed00260ad852d0a56148c0da800b00120adc37084db0dd228fc15f858f20021dc46f142bf947635bc8968895108e15d424e8add129a281c4ae864a856f35bc3b2400982b614b42958523036a002c00489c9145a0adc2c790010ee2378c3ad875714ae2cec37286d305a90ade2958a2d0a3a268c4b5892d0a4614b40ad8551184221c443b8b2b15da344444a85f10bf217542e9819b057e27841ab90e7056e0c1c52a8c110caa1ba45d68c4b1d221c7215fc51d18422cac44a85f9033617c42e985d510ee217c688887115da268c4b5892d0cf20cec7ec804309323acc529842f088a113c15f88571cbe1ba416d87150f9a2cc215fc05b0f62018e37882728013056c296852b0a4606d400582bf0b9a16440d683d90ab6252c4c1890d137632bc28e8897112a226443a88471a223a8429d8f110aea111c22780090ef221b4031879a8ab717342c88dee87b316442e689c31c822cac44a8b0918e245b41aed24f14650afe291852d02b60d5c87382b70b9a16445d28922856f056c56c855b083d06d60d6898b12a624544de89f713e627c428e85910b9a32bc4858897112a22644fc8875108e344429d853d0aea111c22780c7017a00243bc886d0f36018c87389d480c719e442982730dde129a005c5230a56002c4f789bd13ee27cc4f8851d0b22018c69b90ad112e226468e89d48017148c2958b9100160f64937806308a624b44b589a3143a272419b819f019214fc43d8b2b0f22225415f400b8a56148c5c881b5215a002a0dad001036a0adc2e6928d143a48ac4e442b7856e0d744dc89c086bb3db460a41b5a00228646b78a451dbe44b2031c5910b9a2a1a005c5230a5a0ad40318adf0ca6002c33e8731056a148c2958d291c2e06d2031c523172214ac297852d038a47ac03186532256193c2ad835d0e7d018e2e280631432270450e85912205018e03189c509b634844ee40638a3a018c06489c9137615a42c885cd1b0a301a031c06310e221ec417881b05f60e041c18b83139226fc2c8843697072cac44a887716d614746918b831f61018e29e80630b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b421e8e648af729a452d8a511c8628da2aeca27033e274a294c1e324d636f487a8212810f14a4043450d8aba143436583b3007615ec0ad84688af709740f18d9f21ea0fca2aec50d0d96499c1d986cd1c0205741a683010e020de41e8809f02b643c2286ce010a1a057428691590a4643c22adc9e5174a153e2e689e08a5f17344e4450d8d9200ec36586ab24ca143465d852f07760c0405c912520021d1c47b887522c614f46b7453394a229a494d8a5a8a5f499490e850d869a4564660850d0a5a485c2cd8e55141514b682a8a3e8a1b1d1c3b388fd1dda1e443748a0f18ae2792285c6e91ff1094e50a8a5113d6307c4e941c78dd22a9201dc03b03e600ec129867d0a160d3490c81c68a1700ec292867d0a561b243ba82fd2441017e1e88424807714ac01d80770a16094c364805f0d56467429283f524320c7c39588e116aa1d1c87883e1231500ee285805f0a564524129805f0d56143401d8ccf0a4a281a01dc3ab06660cb44df803b14051436286831f06660cc419682530a5a1c9c329921907e914b61f086ab11c2237c5aa8aa30e923d746768afb070214b4297896d006600d460e452f9326260c0bf89868a5b2474486817f12211436355872b11c22d5446f8aa305be0f846768a991a7e2bec6ed80330a4a333c492899b12d9142e364805f0a19094e292825286ff14ac2b542538a16094c02f90e90a160dfc364805f0cfa14ac86f8e750b9e2c24831918b140a2fa46a6450b8a160dfa286c52b2491142e36486cb0d9a416c01ec52b0079094e36486ab04a628044f98c4f11ee2e1c7be89f084a71b241bf805f04a6437c50a914d064e1cac46f8aa30ece37cc37081f7202d094e02f86ab04a6281c1938cce84a71b24355805f04a623dc5c38fed09ff1c9c240c6751869109e53c8ba511c2174c5aa8f5d12d90dfe02f912e852f36747af4083924a2fb45a7405f8502017c2e386ab0106149414b8a43189e169447d889b1d850a5e02f85c70ed2380409783d106fe1b2c70086cd09fe017c2e386c90ee6020c29282970d561d2447b88fb170e226c3b285a50e4e1c3c2f84297825e1aac4f982970ed20f44240874911ee2e1c3b286e10d52096c1e8877b138a109c50c83391b71109e6f08233034a0b442134481825e0dfe1c08378852f1a845bd837e810713fc364805f1c0229bc75589b712fe28044a085c70276020c193872b11c2237c47488eb172a2a8c44d879120d6142c2c785a3052e0f6c1ca901b15f63a8c5e08a8e852f26dc4a083630276289c2408275052d1206500832705ae49d417b80b90901142e16b85f30be2425428a8e85072a09d45fa87e08107171c4db897f128204ec16b832701063fec3958a2713a6238446f88e9172a2a8c44d82f520d602e4240858f0be617c484a85150fc1020e19c872b11d61e4446f8aa311c22e541ed82d7010641ac8168afb080e003c0d781971cc1017e27f8e01025e1b2c36486ab0a4a017c1fa908511120f441c08de10a5606443b490a314e636e227fce01025e1b2c1d9888907e913f61a5926289d7058c6ba85b301aa09f44d244e9877e2efc3ac816324060a2454e84e31a0e16fa26cd045208112be1f38ddb0ed912ae2a9853b0be617c481281a109d61f6c428847c890f41ac6294481834a410a231c147029e17ca217c6d71ad106062eb85c0823b17342e040ff807204741a9856719a20604294852301fd0fbe907902c876f0f2c1db8ab51aea1d5a1e5c75b0b7623ca1dcc7af10210dc616b81d10c690bf657e92430cfa159c5eb84811c8a3aba154cbbb05e50a0e00d84832539090e3708d00845f1abc6ab41f38a4a119a0f0c0db1f95070e0ce85f683572a2c31141a79dfa318c4fa41879c7207ca070c52501c105c650d8edb18c503f62b3835b083d038607084671dde012c08d917d23de438c07e85fd23a613f452040fd82e2479440e40e18a660384296811b01f90386042804b08ce1a046ec82090c961c1415486e101c2046c026917d048a090418f8357038a2e7428691fd05fa2f7a070c4670d024124070855d0ad5038629980e1038616347db81aa81c3119c3408243030e01ac07081a6838714cc77081aa834f0a0c0424187895e090a07ed1950b9e02365268e731411012e292804b156e03f404683c5045d03f60258ab70a4a119c33e86d503c2071a046c08d01fa149408d91fd030e284417e8a06830f069c046804b01fa149408d91fd0b1e061c0e182fd235a27147438f431a450bf6372818f16b5070e4e78a41180627f20d3c525011a3b6c94c4187a28a0f543729298811b03f402585b5156e30043b88b3b050a04541a680fd0ee214942338b65180a046c04641158856108c0c181a681fb012c2da8ab70a4a119c08d81c3030e301460087711d1a2cd459d86ab050a0d94329842b022a340c07e418780962adc0c383c50a4a08ba131ca2b1492461c526422f8a6214cc82581df0109061e29284670236061c77790e48387149408d835906b60d4c0c3d159223d012e295804a82af4564541404b8a4a012c233815706ca046c3b890e482e33e8c16f8a07141a461c50241578a4a046c0ab8c0518021dc460486ab177e03f20abc52502364392025c533009502365848a11140e26fc50689d708c62812025c52508ce046c0258c0518021dc45b286ab177e023432980fd9746) (ReplayFast.packedGroup 6 0x2844502848d13ae010c19d86d5141a2d7c7b788a5115e20bc3fe881b045208b416189ed067624644c78957174607e417982f7018a02ec1d28831106e1f443bc87a3093e184a36ac805137e160c4f68811097a1dc45b289d706760354505867d1cf22e8c5048eaf224e2ec403344bd8daa2014408867d0b06148c25e46d5900a160c40886d506ae1a0420f856109791b56506858313ae2d7c5d1866d100a26fc2c189ed0676285435c803d1232263c4ab8747055223dc1cf83a111522054311861f05ee02ec7ee86d50f352016502881101fa275c2c189ed06462e8c2b3803d1232263c4ab88ad1c3e0d643b88b4d091a28545068b5f169214746ab870105521bbc37888f7073e0e8445488211d5a1f1c40245839022160c39ec0fd01fd160e2c1834d14060d4418f89bf033e275c01e82c7140a12340218d37112e227c3e487f70f2204345e58c928b0726fc4088a050b062a444eb890d10222a444eb873d0ac2282484b832f0b9e242c6fc91948b072044502851d137e00f42c189d70d0241242b08a0918fe173c44b88811bce36bc6314583937e0cbc10b8811140a147401e890d0ee2242c33e8b532432338c504846b18fe173c2c1490d865e19e428e88110c6e24644ab8a0322b22de428b84011c1e20fa485ca05008619e428e803d102218dc4c78957142a2d243808d5711ee23ec5aa86f10f92226c828916d18fe1d8c25148ad9216280a404d0cf1d5d00f64868a03007a28543b880d50b1e378c50886e5101100f601e8a070b2a22b225eca0918c6204437086490c9611ac0fb84bc921b00f4503890b9a3222b62928a0a88031bbc2e9901a807b204448c898f12ae14dc2c885a30b4e16948c58a0b009603545018a0510ae283401e88a5115a229c454889b118e100473848d98baa495a455c66b0a3a409c92f871f0de222aa200c66b176e14742e78fef0aa610042fb88cb0de2065c455c8e31895215e33e923290a70d040218b6b12923934846485195821c84658481d838a2fd21e5c3cb1c963312408ca0f0dd207cc404cd0114151f6e2b3873e8c731c8431c83188fb316cc8b5440989f610223dbc51d18ba1c7c2768409852a238a1e3c66b08a61af41628aeb118e316a01eca0b142a2814506866b1232263c1e389ed0812284c3ec8ef703a6168c3db858f00791f662c78a0d1232263c2d3803d1895102650285e311ce217c1e389ed141a19ac229891912ae45bc5f1917901861024756861d1dee3f740e987950fb2011428c849a8813283435d86bd0fb10f1e2c78a0b1226285429b84090d5614c402783c68813244c50a8a0b0b1e2814506866b1dee07142988537009e33345028a0d08a60f1c54e8751060a02e406b8be3137e284c06a90bb0812280a01ec53708ce2814506866b08a627b43ed86ab1d5a00f44eb47db93da2814506866b08a624644ab875f07021f6c31087211fba030c59782f88fb714dc2338b5f007b1a0401e47d9940a263c48c851d14162abc3cb858f12262854506866b08a614dc4ab872711ce237c5f1885f176e1f6424d8ae90c3a1aac298804f078e27b40e891c0878f42cc6cd806b09660f1a3ecc5fb0bfe1e6c4288fdd157e2d9c0538bff08fd1f3633586bd039e3bda398c1db02b501ee2bb8575000a049403d84a6851f0a3c0f180868e1f031c59e45218a4248fc55843958d7a0e540e98f9f15411c161ef8d7887bb1bc41ee87668e032d243a346df8baa39fc2f946dd8baa41ea36dc2dd01860bda36ac45114091b3633682c718663fdc60d88e31896354a34ece010d391a8662187d90d211a1e27086dc8cab1b5c7d342918cae0a42320c655220d0fbe19083ee8aff0b5c2bf41b5864206d231dc5fb1d3518d62fd8c8a8bc71c94685401b8036439a2bdc65515cd156e4da80ae8273195440440d59936012a042c0d5010904b60968084826304c404240d181a2021209ac135010902d605a8084816702cc04240a5814a021200cc0190271005e00b81388a670d0431d452d9c0236d20a9c6c90076396a030c03b0d921aac299806102a514365ee852d1439054e800855b0af5018601d86c91cb61b2401d853300c2143435590010d06476c3a388f711f223ec43a8d111136334c0a98587003e03242f1458794aa28b4374906c8a67148c01d86c90d5614cc2adcdf505b616546d588fb113617c428e848b974a28c216dca5510f2291a168c9f7128e282a0a9c9c30a5e32ba030c0610d923c0c3648061007614343558ee32002156c3b387471e0a23dc410876905ae0c8c560918880c3122c01d850d0d960f44030815305b637846cf858682a70f44245850d00761b3470086cb05b63784168919f02a60de2168c2d105460dda16dc2db23f1018601d86c90d56018472d45e39e0a3402030d12b00c228c45d38a2c80c301842ca85c594aa21e4285c523148d018628e87471aae23ec3b1806089171b24355803b0a1a122c28590a9174e489a296d0111435142e3b487670a46142a245d12b09163c0c93d90a70ece3c1437482d712e626ac49a89e50a5a24aa245c5c50a1e42a491386e907b628644ec8a17241641c40ff8d5711ee122c8aa45c58a1e45d485486e9244e0f6c50c895b123a276490590710cc20f9c16b81ff06461d945b68d5711ee181c302874d10ea20843be8541014e170a03fc07f0c61060e0c181668b0f)) (q (ReplayFast.packedGroup 6 0x1bc479585d50ec6173c25188c3114e2d543a2437f9dfa1b944f3833b005629b44d7893912ee1bbc378913f0dc238d42358d1f01be394c0fb86790086126442d886316aa1ff46ef8b0b04563cac38685d50e8e16a4461436785e23bf42b486e5005629b44d7893912ee1bbc378913f0dc2148c52680df1ca6173c63f8f2b1b9e2c2c07088f71c6a22048cb42f18ad20bc476d86e5005629b489f80bd0dc2394c1b389e706fe024c52b80e119fe38d40f484390caa2b7a1bfc6e50ad20bc476d836713ce225c440837f0a4629342e78067232a295c57180e086ff1b944d786f112ee1bbc0158a6d0ad20bc476d80bd069a0d9c4f38dc111c622545aa873f05ce24e426d91d30ad63d343f5803c86cf02f42b482f11db60d3439f86e5005629b44d7893912ee1bbc37880df1ca619e4021836710be3524464837311323cac04985cf14ae29345a9837e86e719e416186c118b50d9e3728e5301be02f489f86e11b5a1262178c6e5005629b405e83f70eea0bc44f387390c522de428b8a4d1086236c44d8e531a450bc601583f70eea1b94536913f017a416477e802d09b639e41ec402b8096153402580c70dca44fc05e86e10ee23a3465a8b65063e0d6477e89e70ad20b5c17884db0056293480a83731e663b72015c5d7005640842c780ae85e302f43b8913f196a3bf416b8e8d06b20c7c5b2804b018e39e46fa8a4d05e20f443aa9020817b44fc05e83670b323b6c02580c70d021b943e18a4d0bae29343b88e1f0096408405b84dd07a217223e1c523017916661fb836700961536063820b8b9a2332063c6e514ad02f605e836704163bf405b82df007902f626d913f0cfa3b7434083670096082c77e87c30dca25dc49c89af14ae279c51989cf08a615344538b2b10de1f3429f85ff0c0202f43c0853b018e16643cf454da27e1a044f38a330f86273c021867d1dba114c32987f510b6126c24b846b065e15323e1c367016e00f402586e514ae1f0c6358eda8f8744fc3728a3306ce012c52b81010cfa3b743b889270f85082e1b382e7127e24bc3b8820a927f1b9489f8681232524be89f867d06ce012c1058d6b075e24ae1f880f6841744fc340867d09b60b9c1b3804b0415249e7298f408b9327f44f38a5706460b5c17841159aea389c142811486cf1b941b3913f0cfa3b745368a330b9214945ef491391f223ec688889b18b60b0c79545c99abe14945204367a27e19f487186e514da295c6e78e530e8e0d9c47d41e18b9238bc796412186a6159c09081e0850719f41414911871e32aa486c67d0c59242e28e809291b715843d4c52b0f511c5637288da84df1c5438f826f052a2ab22ddc0cf000645fa2a6c6e10e26386432843c59aea0f146ba81eb060a35d40f585bb16d2153431942d58eee0b52457c6bd154111c692889f508e214ac4fb4707823600f2120c1e7048114a60ad81e304ba14a46ee852d0e0d22b635c90869037166c5b748199e7a3b5a40bc1f71a3d20462d580e48e030f7c76446f9861a21ba375cb090079160e375870b1ada3cfa29cc79b1896074c311449f977a1be449f448d8cfe01da20ecb551b0d10063938b571b0d08c619382d70f8d087616b832707423754072401387b6004a0d7c5db218901fe30b8538807b06bc501881100fe281424f8a070cfa283401e83c70d02275c48c898f12ae100410e83db065220fc4648c070de21b3210ec81100fe127c5038a050cfa2834229803d10ea14ea0d7c49f140e204403f8a050cfa2834229803d0a76204403f867d093e281c43b887511ee2cac44a885f140a2834229868113ae194c01e851d195e3acc4df87010b9e28541ba8a0880ff107403f8231169501fe24f8a070b0626fc03f8a09224e00f44088637131e255c4f68ba301920c94610887110f62a8c5db87cf1036170c7c78f0f02163f945fa81af0f56087449b42318b0601fc8938a09083a127c503803d0ee228545ff887f16aa2fa438041ed86ae107a03fc07f141a10742c189bf093e281c01e8a0503da27b40648fd91a72275c43a835711ee3a343808a1483db127c503803d196a357c50a407f883a2044502851d00fe285465a8f1f050607b203fc49f1faa204440b86490dc2107424683570b06281428e89bf093e281c01e89ed174603241928767176a0f441c082310c6218bc270807e846307141188bf5084220640c98ce6902f20442468583137e127c503848315be07140f489ed17460c941b988ac891b10744088583140a147424f8a07137e0fdc01e8919131e275c141848d008607b41738f55253a11ac24c885b10be2d5444c84770e961d1c2fc819b1b7507b6408849f15be07142c189bf140a275c021848d140e27b40f68bf5037a205c327885f1d31107650188af0839160e2c189ed057a0d4c5048a052412147424f8a07007a3a3450a8d5f18fe283436acbe91129160e2c18a151fb61b5450188af9a3222b62958a0a8dab127c503803d14122814456851d141a114c29d8b2b0da922b624f8a030b062854919804b205d160e2c18a0d093e281c01e8d5f1409160e24f8a07007a160c1ac8a05179e1474504880597d21b5644a8c7e8b070b5c173849f140e00f45018c9706421d2c15488f7038a21d431884450a7512f669b88531131127e4568805137e160c4f6803d10220fdc25e87430ee203546fc8b651416) (q (ReplayFast.packedGroup 6 0x33dc3af86490d462adc22c43cb9d1a3c5406a8cb5063e0d644cd89a31316260c16b901486d70cc4336860f042e026404d872911ce23a44758d1116d6226c3c8871f1ebe2d1c355836b0ebe163c8dd436d8686026404b872911d61e441ed840a866f0db44d9833707960f944c5832f0652260c4c98cfd153a43da1f2c32307950cde029805500e201cc03a8051066e228c3298099136e265c35c8c5b118e2d5439b89a3189e3c621e5c36d1366265c029805500e201cc03a8051066e228c32982170132025c1e58b470ff62dac3fb8861113621044648f8508a6266c1f285bb136d0f2e1b689b3132e014c02a807100e601d402883371146194c04c809501360f2c0fb822b0ff62dac3fb8861113621044648f8508a6266c2f28f79136d179604c80970b773c544c9840b1ebe100e3b18e288797265c329809501360f2c3fd87f710c2232424c846b0ca20f8e3708f5e87970db44d9805300aa01c4039807500a20cdc4518653042e026404a822b1e020f2c0e283e306090f9604c809b1ef10f2e1c08653038a026404a809707c60c0c1a683530e66264c4c183cb10c61f3c3c8810d0626100a1e5c9970132025404d8f850932114c235899b0ca20f2c3708d8d136d0f8e4cb8099012a025c04d80b907c63e1424c84530c3611ac4cd865101fe1b844c18719162a043a1f1c0b9012a025c42d886316561f3c087898301b632444cd436d866e085c392868a86d7025c1c083bf0bca264a19bc67d132e194c19b89b30132025404d872d11ce34445b5885f1e02126c0e284450db218ca19bc67d066226ca13bc293059106ee1a48bd082871dd482c4079801a210c4158b9516aa0e3c16c8c430e96366458584d100f214dc0a1856f0b4206ec6ac82f900461e143d187bb100e16ec19f8df08377050c5aa838f16161d2c62184d11086168401287a30fd20b64437923d0c29050e173899904ee06ec5aa8c430d720e3c3a58b0b1b3220ac0a1427786c60b9c5aa800d18861aac35c838f0e9601e429b84d116163664421882b172a0b6449e8a5914c243a4246862f038a356417c814d0f0a1e8c3dd8807066d01e65aa8843001a0dac49e8a4308521ffc3e88d87127e0e3c621882b172a0b6491e827700f20be21b5c93f16aa310c35c8b0b071e36643a5882b037648f40a1c2770286455c1b581b112fa200a13bc02516aa310c1c782770e9506ee5aa838f0e96310c2688b0b1b32210c4158b9505b2356417c833f004605343c287a30fae1eec40385bb00f3030c437807907c60f940dd836c80f31a445d08079037524fe5aa838f001a1d2c62184d116163664421882b172a0b642b7891f0b4232e449287850f461eec403923d127e356417c833f0b7524fe5aa838f0e961684621827789a2210c16c827686d70e3c16c836b22ae0a64134427784ee21ba497c6b9147924464bd893d15251f9e2cd8a3c84ef09dc3f3861490370d5c6e3400d96aa4574006407980f2049a006c81b16aa0e3c3a1800d162624444a38683235e149416d49119caa297240dc743001a206c4ae8947235e47fa40dc00d071e2e545aa8c430d5619f431781c51ab20b6417c80230e9616ac2688537108620ac6cc8b0b1e9a1e143ff87bb066f0c942dd400d96aa003419b4707921a459400e4337866e2d548ae8b55071e310c355846706c628f4486867d0c5e459488e433796aa0cda2b9c91113910cde3a1900119bd033e5aa8c1510560f545d08143152a134434882d91e2e210c5ca838f0e0e008c05487a30f3e1e6c40387b90fa215cc6ac8337019e206c0938079037621ba2b9cc150286442c13480790de2049c2b98c0e8e0f0bd417c8335004a06c43d18a970e0d233635c87449087210c4cd88cd124f14944d148cd96aa0e3c58948af91ce217c7c2484396aa003230ac6151efd20de2d080e48fd7188c30f84511f3e3f742cc82710f351f6e7e9801085d30ba429e45cb8a2a172c2f847c3a11e056a3a2c7270e732c5c38f47078fd2075a21dc6c915f23cd43ab843b091119568e887568b93074433b833d0b9222bc1388fdd008d17263d1879f106e1e6466a83a48b33051c0a5810e8b0316cc3af44c18aee1ae43a388f710ea1d943b4906b0dde05d454788670b02130422684a68b0316042a080a91bf5153601d8d8307e914a633e8ef88a0b111479a44fd8aca0d645a684fd00d614a226ec03d071e2ed20c4c19f0682043200bc189002d12ee35286a70a0a12ea251c2bf14410dfe370802b25161922076c3511b8d03a607680e915250bc629d84451219087e1ac87da817b3f14438402b817a00ac178821f09b61f6c2b3873906cf0d643ba421f8dca0d9c372837f13ce14dc1788101005629b489f80bd057a159477e80df043e3b6c1ac91d3169a357c76e437f85e202f41ad8bcf0dca0d9e52685370dca00ac53680bd01be474c28e8d5f18fe1b5476e42f18dca00ac53686ef0de20bc477e8367112e22546a48b551bbe2c2c1bf87470b523704461437f8dca00ac536913f0dc21aac578870b0e12243471a844508d6124c06f43678dca00ac53682f11dfa15a437786f106ce136c8e980c90dba0b5c1928bb506fe0e841cf86bf11850dfe57289710e0e295a1b3c2f11dfa15a4372802b14da44fc31b836713ce0cec1bf90e31dba19b40e88fb307420e7c519866d0dca26bc49c89770dde) (ReplayFast.packedGroup 6 0x17342ca8f470e9508ae2ca822b0e4d0a5e4cb8675052d0d0633a8996866f31dc0ed8086844f19bc3938453115d003611389b3066201c4039805300ea014402a800d1206089c4d9866515e601c4039805300ea014402a800d1206026404a8227136619947da422b91d2226c8dd422780e201cc029807500a201540068903044e119c5d389a2844f249c19b899700e201cc029807500a2015400689030cc2089c4cf8fc12355089e038807300a601d40288055001a240c11389b706ea08aa19bc99700e201cc029807500a2015400689031306141c291899e844f089c4cf807100e6014c03a805100aa003419ac879120508ae20c8992844f01c4039805300ea014402a800d1206198404d86e91ebe233c44d80930bc2268a06bcd2f08150036115800d1366035c0e2805300aa01c4039807500a2228c3388334813b1c9c2c88c18801b014c03a805500e60144038800d118608ac45185fd01ae071404c809b013a194c01586ad1eb21c6204ec05300aa01c4039807500a208ac45180d7038a003446182270fea1fec453889b1c52027469989b7009617344d1422780a60154038807300ea014411588a3013a035c0e28099012a089c0fb80950136193c325846b0dc20f2c04c809b1a92232438e422b81ae07140068099012a026c4cb8337136619f401586790456089c0fb864f08d646447af4337932e19ec06b81c5066b0cc42dd422ba4263d7a06bc0d7131608ac4d9833d00a601d402a807300a201c400688c30132026c19a8653066e1ca44738d1110be3e1422286330d561b9438c4335867a014c03a805500e60144038800d118619dc19a833780ea01cc038805500a2014c4518f5b17563dba115c00d01ae262c029807500aa01cc0288071118608ac46488a91a923dbc4d3867d0c6211144cb86791f0907c608d89a281af003406b89b303e20c0c182831f069a0e044c992391082344411541f181ae26cc00681f10457014c03a805500e6014403888c3005608aa0f8c1f1130602e404a809711921f24197810e8457026404d871b1ebe1aac35686530c5e269a0f8c00d01ae26cc029807500aa01cc02880711186026404d835301b6265c4cd802b0cf21c7446488a90efe269c33e8e1c81af014c02a807100e601d40288341114619c400680d7136e08ac4618c5503e223ac1c0879105fe02e418f833706850d0606b89b700a601d402a807300a201c400688c30682387418f83348683026404d86530d5e1d1219bc095012e0c7c1a5872b171a260a06bc337045602e4029807500aa01cc0288071012a025c06b88a318aa23a44758b890f22043c4c1834105fe0d2c1a1c1bd13250d061c083bf2472264a19bc31f06860bfc1df899281af02e404a80970e56239c474885f1712043c4c180d716d218cc31784450ca63e12115c22b13060d1c19b89b720060c144c98381247220fc5c38c8f132d0cde1158983068e003439588e116aa014c03a805500e6014403888c3060a0e046cc422b8456264c1a1872b11d60abe3c881bc84570d2c18141f1988a1c9a006c099012a0cdc1b589b7001a07c4157834113660cc439488e71a222dac42f83e3045607dc326846b012a026c1e5c499132d0db604c809b11990d0604c809b069a1cfc156889711323524688871f0d561ae44d3890d088a3e12156ce292376173c46d899e83e30cdc4c981f113660d0c15689a7066b026404d8677079625940e288e70c5e344436c42ad932607c44d9867106d904d66cf8531026907c64c9836b136e026403a807300e20154028809b00a60abc0f888a30d721c7c4638b55115a1cdc4c78281134507c6157836b136e003419b8993042e265c01c81f113361a74090806b13060d0425e8459247243742ca838907a2268c876898e83e30cdc1b589b7001a265c4c985a5097a260c3ba8bd6837b0f6c86e400d86d626dc04c807500e601c402a80510136014c00688a30d7219b438f898b00a60154038807300ea014400688a30cda23243fb83231eb500360de800d06d626dc19b8099013607c431786e10d5600ec15689a285a72d546d541f1801a0cdc317803b05a61aa20dec33703e206f432542af8cf2265a0f8c00d066e356a0dec337055e085c7f1409d8ce6265a006c98b042e01d4039807100aa014402981c51286027445181f11c2206f41b589b7066e026404d86b90cda0f944d9864b0a121b8437f8719007e23244638fa5001a264c0c5898e813b07141b589b71316026404b85e513260e6419a840d107e205404e45e59316085c4a185e5038a0dac4db83370132026c1f289b3121a398c355864b0a121b8437f803f0e36231c5aa800d0e92263c1c0818a8bcb18ac2f286a70a4a44622f2c6a50d4e1bf480e43e5867a0f2e33b85ba86d70cdc1b589a7246e1b2447681c50c5a11141e589930ee226cc33b83e513160cf42ddc729161a3c021f2c3bf160a163c1e28d0913350f2e1fb8217066e0dac4d381850eee23b20c2c3cb0d9218b491b80b7030a3e0a1e5c6c9246e250c35286ff041e20221b5c33706d626cc1e5899306520cdc1b589b30796264c3368099012e0f9405b898f08b20f542054459866e026404a883f10821fdc688822b10ba3d7a1f2c33706d626cc1e589930cda183c10b80990136262c5a387f516d61fdc5ca88411192255491c871f1ebe263c1c086ab0dc2)))) (q (q (ReplayFast.packedGroup 6 0x26e0188033006e04d44b7895f017a252c0a1895b0136253c339852312c6114c24b88630f9e062204dc143017a252c0678973013600d4018803320b21a044a98e7921b2043c4b14143819e25cc04d8b65017a252c06789730136257c09a896f129e050c2b089631fb2254c29584f112d5050e04d8b9912a604d44af896f0ce602f44a5833b1ec21fcc55189ac817b033c4b9809b12be04d44b78035006200cc2b28cbd12a60b5c0a1894f064602f20a1c6810e8102f633981d1171d026e05e809b026a25bc0a1856112be25fc28989628287033c4b98143129e07b43ba4143826a25bc336897f026a25bc35c8b3f10b62d54627852312c504d609a831f019e25cc33e8035006242f44a78283028639e44af8adf0cf2071459f8b010451050e0a1897f0a5625ac04dc7710135050e295896b026a0c7c0a18953135a209444d890b12bd050e09a8351129e0d344ad831f006a00c401983db0636208c5b58c930cf2257a09ac0cf12e619f401a803316a6257c09a896b0236255c0a18953183a208c42f81bd167d050e06789730cfa2d4c09a896b0236255c5e7894b12c6032416c8035006200cc1928908826b033c4b9867d179e252c5a9896312be00c40198135028621dc43d885f0f9e06f44a980c9064a042a0dec0cf12e600c401b86790a3a253c81a84948287164406789731c8214ec4a9844519fe19e44a74135819e25cc33e8b5312c616445e7894b006a00c459f885b10c62cac3fe8e410a76254c2228cff0c62253c0e2832f0451043e16b8f7281a73df45878b3e819f21e44b38ba7017b14ac4b5409b9a32256a04cc00d176e15540788b070ed241ac1878f70812f164451c409584ba0954098812b096201ba03ac08b07e501ce78880f1017901c6286811b15490156318843915bd014e2d68e0680a3003401080311561003604a800d133e01c4039805300ea014402a8334801b148c04b8993012a034c4d9800d130e266c23389a3132e026485689a68133114c038807300a601d40288055012a240c32c800d013616445c28c88812f025c4db800d130e034c4d9835701a626cc038807300a601d40288055012a240c006898701320fec37489a71b8e265c1568a851785025e006898701a626cc03a807300e201540288053215a148c06a88a31336268c87f8996812b00344c380d313661a040878135133e02544c5835119021dd42e78b7f07a231c43b289af0dc20f844c78649075236f422080b50601025609a899f021e26dc006898701a626cc04a8097019e264c1ab814301fa107c4c182ad01de0c948458896828704d44cf80d31366266c0a189a302362f944c74143826a267c006898701a626cc340809b0bae2dc43b288970dc222046d68dcc819f04d44cf810f136e034c4d9800d130e025c1ed83211fd2050c41e80ef019e260c4c78b7501fa07c20a1c3210afd04d608789b7001a261c06989b30d0204d44c9835716a6266c2d28143055a159444b88951306265c40a8b55189e1aac6af89a71f4e18bc40e898a8287034c4d9800d130e04d40f68992826b043c4db800d130e034c4d98681026a2c9c4c5839906863e6a09ac3f7136e034c4d9800d130e15942b089831336050c016898a821f00344c380d313661a0404c807500e601c402a809700a2014c09a8e8d132606f44cd810f131602dc4c783d516fe267c8568eef1146265c4c184530cd60cac7c28fdf0815043e06989b3026a00344c386811d1a06f44cd89930642043a0dec9930a462de44cf410f801a261c06989b3026a1a047468993012e026c087899f0b9e17dc157889e821f00344c380d31366025403a807300e2015404b805100a642b477788a3132e260c229866b01923e143e5810e826b00344c380d31366026404a8097063e0d441ad83571316260c4c983db05ae102c41f87c9104226544cf852323ee266a069c05300aa01c4039807500a2089c45182970456014c02a807100e601d4028822711461ca4475879111d2226c46f8aa311ce22dc688809901360f8c38f86ab0d5a1ae44d789b7068226ac0de89930456088c0fb8e4f131e1b8435286a301a6100c115822303ee393c4c783af001a261c104876906f204d408fc15b1be9034e12a8223001a261c10481f704560f4408f8315096a4a4c25682d7046e01bc4c580d317ed0d06029805500e201cc03a8051044e228c7988222844f01c4039805300ea014402a836d132e19d4115800d130e089c39488e710be19fc8348f84844f0d04355822b0132026c39c87288447088c4cb822b012a026c39588e710be089c23586750931089e4cb8227134e00344c3807500e601c402a805100a63f341e58902844f267c4cb82270a46266a1f1c22b0cd229fc58b8f5e837b08ac0de436d920608ac04c809b06d90f2e11580990136198c39788e70dd2344a1b6c6e90cba2c64540436b825a01ba111c5cf0456088a14bc66f132d08ae115832d132508ae18f800d130e01d4039807100aa025c028809b00a608ac4db83cb064e0ccc4c58983077e0a5c37286e9135e26ac0bf8ac70ebe228c2c78ce91a5508ae1b5800d130e0db44d381e9063e0bfc1dd822b0ca63872115c36d134e1c9400689870132026c115874513461abc2468bd5135d0db6334836c87970f2c1df836a8797026404d87590d560d043a2436b864e262a1a1c0970136) (q (ReplayFast.packedGroup 6 0x61415acbe5148d06160c289f7007a0b44004802d143a1dc452d81172002337c47b88151476476c2b941858d060b4208bc1170cfa171208bc009022e1cd40c29219010d08565f2803c830b045c2b082db0b12045c2b082db1d5e15147314117801200b450e881b0e7e0d34207841705a20264076ca5718ce142a04ccd9f010d006e00d81e901da0264026811718c900b61fb8009005a1dd204cc1e90d060d447dc8214805b0fdc01680b7200a420401680b7007a42b4639802b01321b1c15a409980561ba42948a54805b00b48568257001100b638c8a550cfa3e04370802b10261b241bf4009801228741ae8009143a00b45bc8a46805b19f40048a1d07b600b485e81850db100b6004867d1cf228ec51690970132272450e8a5b200200b44fb8351097a278204cc359013229521acc00905fb106450e409995fa159417e40098e4a0d6416d852300121b4452a4009945a29645b1857d00120d3404f815b01311ede72b803c813327244f08099148d15f66e58718801329645b18a2d13c227dc4e4857d0012291a368ca5906b32d8c33e8b4b212e0d644e489f70da239e45238df51d5e07dc71b8dd08da319f45a58137a12e0d6400481368ab729646b580af09c6156c1e886d10db32a0c52b46d1815e35ac05b83af0db23c5447986d10212057c153835920611ec62018d528db3303436c47ab967642823d3cca90f4721541a047a187c200f23cfc25d010d1b1e1a98784855b0ab446086c68f371ab450f40db81b635d43a9834f20511e1606d8f99010d1e0637e86a8851b1d7c1468d748eff14746c28c5c8efb271c50d8c6f14550c0e06d834f03d20c0a2c4c779010d0a162c4804d0a964722120c28504811de61048e388a9707a4824835119fe152c18147339a1a27f206cc0d902cd02462058271012115c60cb8558898727dc82b8a0a8003197400086e9151a1d92000c65d18e200045f588bc800319743998b2302fa0cd443683430dd23714903800111ee22d45c38aab06121ca2000c7490e8e053c13584c30ae20a5c00084a48e67180c3748a8305260a6439990e08ebb1b84352874d805630aa0e6c1cd073e35da0ddc1db03751d06535832713f91ce657887468e67443c46347239bee479c4f441e383c63e5238dd29b14411c666fa8ba481a7225c06946ff872e179a36cce490d062062333caed154621422f2c88d11ee15dc2ba8ced0bc90d6e1ad82828133199c04c46cd86760a0a23acf7b1da9026623a81ff01de0cbc6a88d31110e1c84806403180620262006c00d12211a7600680310fd51a460068e148b93003401885c8802700c4006801281d300c400680e884df00341374583801a00c42c14539801a14e2339c031001a244a0f0c031001a078232cc031001a1eda213c031001a109a250c00d00621282327c031001a22aa204c00d00621022326c00d00621b32290c00d006214821f7c031001a0fba320c00d189518c60188abc832b00c40ca451f801a147a315c031001a25b2237c031001a11ba0fdc031001a07ea172c031001a0b9230dc031001a2aa230ac031001a1d722f2c00d237113de00684f68523003401882908bc300348b845bb801a19022d6c03119e915fe0068031119510a600684288623003401883108abf00345564047801a011a2acc031001a409a1d1c00d074514c600680312135144600680311de514360188fdc8a1300c40068ed28a0f00c40068e0289f7003461644c7801a00c471844c1801a36ea048c00d012112d60188510896300c43a64497801a1c8a24ac00d1e9912360068ea288b300c46fd444180620034730441f8062003478e440d80621f82201c0311d090f960188e8287c700c40068e1a879700c43be436d80621e021adc0310ef10d0e018800d151d0d06018800d0f550cee006803111c50cd6018800d0f610c3e018800d0f4101f6018800d00f90abe0068784855b00343d1405b801a016a151c00d0f3d0a5e0068aae850700343cd427b8062384a11bc00d159508ae7ce8b79249508a6676803c844f0ea40c5422385be284a0f8c58f196d07b60f18c9c837b340493c40ad801a00c441582df153233b41f08d3f1fce1f1c27d8e1b00fa02b4403886f1afe0dbc1358b60806f0efc15380370abd0626151827a82e70ea41804143828a12aa09ac3bf19fa473a087ccfd01ed034e018906b1a8a131a067cc7114ad02f61b4836f028205ca04dc00d0062166c35c87a70e8e23c44178c71098100de2158285054d00d676a830b16e900ce33a8c5c8063257c018897b0cea034a018c95f0136259c01880cf12e600cc01b8035129603f44a786790b9e39f459f40358136259c2e7809b12ce00cc01b85591106217c01a8953167e19ac0de896e806b00dc04d8967006a3742018c963017a00c44b740bd817a252c09a895b06b21474087413581362de44b3410f819e25cc33e89630136259c746897f0b4a2012085c8950be102f604d80cf12e6040405e831f23e2050c4b7403188a6026c4b38031006e043a05ec09b12ce258c01880370216256c05e813512dd02f608089630136259c0678973017a254c1a691f082170404026809b12ce258c067897307ee050c4b7867d017a254c7dc894f10a6220c7a840bd806200cc064810b017a1f120a1c09b12ce258c0188037026b114c087c66b092e216405ecbb71ea1) (ReplayFast.packedGroup 6 0x2266fc86c9153a1b3c6f480dd0112103c6248b8120ad01de78a852505b63c541528df9065601dc1d785250e4e23a444d80c50b1e35d412a874f11ce344416588b706a228b452a89c9125a09bc28e86e9067e1b7438e82910572294c146827d03ce1a221a8cd1506b903161528077075e1c9c4738d110a4a3c548418b050d5603142c342cb9e0a34044fb85810d560d6203bc2fd0656013478a82a507ee16cc03b875f0d560b2c39388e71a220d4c1a8835886a728141a98a0e86a31c9c47088e71a222e541a8833f138627341a9c6e900650d4691e8f5d179a2d9c19d880b06a21c5c38f86e923d90d461c5827680ef37e41c08f1500ee09f41bf8b0921d22d7c860426f875e420c2c0858f145a272428e8fe0818b37e41528f150e4e239c688835911d2226c4708b950d0a0cac0268353067e0d441bf826f027603146178a9d239e35d4167839304aa0a340e28bc48727163c855916c84df0fdc137437f8782106c20b90b486bb2e9c518435993e23c1401943538ade14bc5d289cc84df1c9c47088a704720d4410b8ba70e4e23a444d88e71a2228c428e80330b9a1d143788e6b0abe09bc1388d7686a30cfc39388e1114e08e44748b89172a0d445188a5d13ca14740e880430e8a43ec34e43518ade2e94183865b0a9d0cae29181011e2a0fdc1958a67146242bc5258cb7173e05247f787650de239fc206432b854a0cac8de8ba486571ba478a8879149e1c9c68088e7148e34442d980330d56420c90d42fda2c606f4374918885b729645d38a6685a30efc014875e854b3c54329887d04fb3c5436492370c5a118422f8b3b0fb212ec582827d1ae9091e19e867103a22ce2117c39b219636e2090c0090e4e296208fc92b0eb103e635c82c71cb900b62d586cc8013035c51d802d13c2002452980f914b6047c50e800b13ee28b401c812113921e94866411f805a047c16880d71476021c06b8a3b01da05763d2924e823f035c51d80ed023e1e7c1d480871ffe0df40ae8016823f28b4016800914a603e452d86b9184e035c51d89e1125a00f42918a471bea318c7ae86ef01fe27243398495179a0cea087c6ef068503e606b8a3b021e1dc478a80f914ae00f408f8b990ac2057e6338a46823f00b4584410f943a0f6c06b8ee31475035e01689e10012294c496853701ae309c087858f0b4e057c05b803d07c2047c01b8a1d045e145c4a889c907020d4c1ff91ce845f431c1f088411a2233b41ee8afb0bd20cec3208d5282bf0024529858f005a309c4f089f705a2074419180f9143a489c16381b507021d7c3558bc70bd617a48cc840a806f1dc41a683bf006e33140af80f6823f00245298a570056063c516410f823e035c29b802d13c208bc194832f143a27243b883bf021d08be06b811f016e00f40048a531cae28b4229853b10e221dc551885f030b36cc4d4411f81ae00b416880f9143a047c5e382571be9047e4fb80d70012294c01682d101f228744f081d1058e0c8c16b92271f220e045418a570a6e195407b8159111200b406b82d101f2287408f8bc681f31c943b8855a81af296c29b9001045d00b65168185143a091c34082a523b627240cf80f9147600b42d185a70012294c496922706560b6c2e985d50ab2035c32742db830a489c50e82470d020a948ed89c9033e03e451d851d0012294c2fb88971a922afc6d7876c854b03e451d851d0012294c0c28a1d005a168c2d382470d0224b45238df5244e0a9444988c511b23fbc32742a5976e1db46d78552848f295417e8185830a03e4800802c81f303e44e480fd0b89061e0228799068103e628580f90aa20b6a07cc10101f227dc02683510d022f9c04340f98012040417380f914aa1a042918a4716f228741ab8df5009a061c63181f70dc236b46e840f98a461c62016c0f9147600b434085c4805b03e451d802d1cf21cec52383571cdd00b607c8a3b005a296c2918771251100b607c8a3b048e2954340802d11f6226c1528a1d06ae28b45a98df5195d0a963a18900848f00241fd8a5281f303e452d822f8012294c6af8a2c81f303e44e4800914a6085c5168453045e1dc450e824714aa3bbc29d8df5172d091e0048a53078e147433584530bf61ba4592898c845f03e44e48a2d0012294c1b28fd714aa2cb452340f981f227dc1178a5b0012294c1238cf9143a28b42298e511a6d091e07c89f7045e296c05b803d0012294c52a85fb145a1ba44c686ab21ee31cc50e422f945a002452987430a6e3f0a07cc0c90012294c5168d391656225407c8d37143903e60048a53019228b469c818501f2296a0c2c7250ee22d942ad87b681f321d447b802d801234f45294009805a28740c2800915c603e208bc2831b520cea004c185001200b450e8771022e400452d89e1145a0d6428e8679054a0d741238a57005608ba1aec02d143a03e607c8358854b00b450e8359069a03e2123c4fd22010616004802d143a06141ac835d046b0d343b8868303d2476c0268247054a0b3c67f8fa7046a1a1a1aec009005a287411485d50ba6045c51d8a2d0a3a00f43b8900114b624b44f08f5d0c560cec1a188f711f223c447d886710ea3444414889b0bf20d741b98283072604f46bf435d9a22147435f844b089e134c15d84a886b300240168a1d1bea1dc408b90011476296c51682db195e19f436a4185807a))) (q (ReplayFast.packedGroup 6 0xf2c3cb43999dc231220dcc39907de0b5c0dc446595022384453857b11ce22dc68888b10cba3dbc35690330d2a1c5c31d86ed10d6403a11bcd3f1276039c11b436b85ae3f9a04ac25b04aa025400884ad19060daa089c3eb0225113635f86cc887f002452c80810e52239c68888e116aa24b452b80c70d5e366467290e11f5a053c13884c9074510a639588e91712166440844179eba0cec214408180122964040833113c1020600482e114b21d0c20b8a3b200210fc52981e9065a2874516844d11c22cac5aa874b0e8e0e043559053010218ca226c0091efa296221fc00914b219a400484171476296439388e116561d0c8008d670a7510660a385f8882f00241708a59065a0ccc50e89c919ae0ad6505800914b2485415a43ff8bf6127c29042e18012296419389f68537115c170831482ef115c102413f82960e8a093c38305b220fc41e881510560bd41b4910d053605dc054813f024d0ff60048a5908ee406447b43e580c2006a1e3c3491a09034e5c3835101a50dee0c4837a8727225c47b8d450be21d1c3a583e5099613021c5ca6f18da274a1b3c7d3028106360c6899086cb002452c867514590086010802504590d761a38eba86b70cb41ed8793178d0d6616b8f8e86a70b2403e880e86a323a444d86de86572cac86b853b0a7a3b1c22780f90c16181c53242fd80c2286451088791e4d0bc61ed83ee859b4a4c21f42b38b36357a158c0a7062d0606158818124c10ac638d8a1a8427175c4178b07024b0a442bb87d3024908464e389df035307445fa41738422084c15882b31b7905ae01380230a81048e770888881af005c1be40a1974a2972030c5370142018494880d681031114040403b8076119a030c5cd01421694091816b003e14ec05c84450eca1b842e08f6722c6018431686330d4a1a0c4a1834d02e505ae05081230b4a05ac35582f082d7173483587650ed216946d5884f11e213d4417857702ea0d0c3e98ced0a7a0506054813f0249048e2e685a510e221d441788f70e8e1d2c13c857702821aac2ba84c5093a1da43b2906b02ea1b8434784f50d46230a050c2cd001202842e687650b4a1734374892281430b34004816b014217343b2906b024616943a5874704f21bbc39b847713f237046ef88a28247173429b906b0eca1da42d280a10c6e23dc47888fb10ea20bc44d8577195e1bbc0ba8921145e27c41a0809b0d720b5c0e0885513b62db434091db0bfe11f40d440a18b9a16941a6876907a20284478882f0aee048c54d87a081431cdc2d287430e961d1c13c8a2f1262028431842e580561d9216dc0fb19d90b3629b811b007a33b429580fa82d714dc0b580d7023645645bf82cd0a263ba2166c52b1455049e09387d3068505ae2d285cd214a11cc6448871165621d4417889511ee15dc2f987470e9605ac13c876920d60ff448e84b48077046c01d8706859700ac5ee42ab90fe2cac29d853d089a0b92098c13106f10a96792850c852306bc088d06b068503f61488a448037006c52d80fd0221006e07e8a37148a006c531856f0523400446e8290850b3464513425388b20d0a088c11b0a56382c01e40fd8a46044407e89eb0d02162207ec5250e4a42dc3b2874d0dc203f20f0c66d11062204688889703c21af478440fd94a2002410b80fd216e094c5ba83d11b7a021a07fc0bb08b103f607f80fd0223149472d40ff81fe006c292850114da148c08880871612493c50a42359c5e087e20685f68037087c00d8190843f006c844801b14a228dc14289eb0cfa08d4004867904be0a4410f89d300ce220c808885f0dc244dc80442858cfa08d4004801b14a228dc12f8291043e0a144e98a0100ce0c9407788872022209c37088170b85097e44b88811b9a3e4c80842358a4a046c924801b8a460aac33e82a523b608d408d825f003647ca12fc52305560a9411a811b229a19f48ed804d20761c941ab8959059a097c3b3874d00761d7211aca370a460aac33e82a523b6274c52280d70522496444b8b65046a21d47208a00855729a4233928d17490a9633e82a50aca2f3c1b38afc854b28dc4f586790a3a274c02182a51a22217c804849b08d6111471a890d0dc23b42152c523146e22642958291a0024a34657428d85563f8a13ecb51221239e2137d07d0e5503ee79d8df5023600f400e8e73226900766fa85251bea046c00e86eb1bea119c340811b007a2a643708e0c803b171c00e8df5023600f42a690b10d7203ec1c083bb0e9212cc478882904de3f3c2c6426f803a37d42a690b10d7203ec1dd811b007a352c82e40fba16200741a680fb0ca644f417f91bd017207148d8845316663bda07dc467069a0bfc07d83f483f720041a1401b8a96006a07cc0c301960d6a00ec01d0e861dd200ec01d0d1a00ac0fd803d18e6330a00ecdf504fa44d42e781fb007a0a341378cc3003a42c41ea83890e760c7c55c80f9138e0d944ef427d83e637d200ec03b121a09f400e428d8d5609bc35786b90b9e293452481fb0c5e18b413ecdf50a4a4592137cdf504de1ae4858867d03e509be2e78df50ca6330c0fd803d225e1a044ef8a2b058e36220fdc2811be9031633281fb0e5901de78a8df900ee03143a786c9153a1b3c09a80dd08ca15b2062c077077e02242c082fc811337e478a85250112420c6ba8255047a3efc20784eb17ed) (q (ReplayFast.packedGroup 6 0xf742984117801229640408a1d065a045c0408a1d001229641ea872b11c2237c47488eb06a22a8c44d879118e6328c5bf80ad010228741ea892d033e2fcc20585f9070a0e1c2048e9f050502b657d82df015a000c1f1411788e6296c0408a1d07aa1da40408a1d0012296408b8387070a0e042c783d5125a173c2ea85d30bd61cac47088e711d6229c42f879118e6102c14a840906820a0c42a84d1099a07c45298d47145a19bc83c891b0bfe11fa0f8cb050db1045e1ea87931945044630b8be281db03b404340c78ebe02961bb82551ae902060528a5b00122964040872b11c22d547a581110baa029452d80c713ee002452c80810e5623845aa8b0b16ce377c49681168223029452d800914b2020439588e91136044473f8abb1459044600480a514b62964040872b20d6031c4fb88e116aa2c2c6ef88e9113624b40888403052e16a42f8411196ce0442067cdc10685029606389f70012296419382d70e56237c1078aa3095e23a444d80cf148e35ec5db88e1172a229c6768a0b075e1d0c1fb892d18e2295c052853703e2294c1f682e10b1e1d7c8e786ab02760a9420185f71f5a1bbc643840c854b01640e985b105ee2a84152888e85c30c9c16b872b11be2a8c25788e9113635ec4708b95114e32dc63f85f30a3614541a1833b10960b84201864103a63602170c463028a0bd20f8c20f0012296458281f114590296107800914b2031c4fb80a5064e1cac46f8c7114ae23a444d80cf148e35ec5db88e1165633b450583af07ee24b451d8c871d420b845298b050b1e32dc25542e1864e1cac01888de8403100c34885f6819f083c6768a0b0402033a107c20f018e0b8215acff30179083e3d28a3b041e295c51d800914b2031c4fb872b11be2a8c4708b951656174c2ea892d05ae3f9c1a182b50c16182475084410796030c36d827505e90ad606389f7043b0b5c437420f9bea031c4fb80a514aa002452c872b11be2a8c473885f0402282c4a38a991c9e26a437081f708d6405c5168abf14a508061d780a514aa002452c80c713ee0b5c19382b507a2044c37e848511ca19240fb8653154d02960048a59018e27dc49680a514b6083c1d7821d14761c642a882e907a2044c27382d7064e1cac47088df114e2cac5ca8aa31ed630dc18a8a570402080c5bd85d506823a843e084411a9e294c582858f06ca3c4465380f485d3002452c80c713ee19741748a570c060b5c80f42e9814a296c38c820f075e0ad66cf815a843b029452d863700ee0872129c63f0c86181423d421d8012296406389f7014a083c31b8a570c061ba432e836307ee24b416b8327130a2a0410e87651646238447385d50ba60f9c5ca8d11116e01f46d28a2d0b0e1fa471686b303ae13da10ec5fb0dc61192107ca2d018e002452c8a0b1612085c1fb86630e4e239c68886fb179a2d7403e86e90a3a203c6f641bd84e60b22052c00914b2031c4fb8081150223845958b55014a28ec3a19001037a24b423b8b0b165621bc29e86070c0a03e20dec2e90e95029637480a5042e002452c80c713ee020454088e71a2223845aa865d07ee35040f68b0b1bbe06f20f6c51b0d2506f64968f450abd02964f0800914b2031c4fb80811502237c55188e7116e23845ca865d125a0b5c6a181ff1342073418a831914ae294c0bc82b50dd236944c28605043a142435586bf05460db405280a708be18920afc0e70a0d050e1f38ba882430ea41828301069207ba063c12114b6002452c80810e5623845aa82e707ee24b41b280c714764004667847308ee0394260814b1679031e0638a57056a021a090c00914b204840a182d10b1e057c6fa8cb71459057e0048a59018e295c0908143005235a45298d2b11d2226c46f8aa311c220ac168858f07ee28b4657851d0baa174c2fc815f141606f47ae82df07c21b841a186a50fa609241b480bd028e34fc199840c82bf0d243988bd08287031c52b812106ca0efc1fb800914b224b44f083310e5e238446f8aa3176e050c529815f026a27240f6815b041e282c7ae82df179a34fc5b3886f01ce094a107c3bf1b3e09741f581131f7e083c47241ed948e26045ff415f801229640638a5702420d944f083310e5e237c551858f02be37e42dc80890e9e282c7278d4b03ee4a2c328415f801229641fb80c714ae0efc09083650286294c51d8d671a11050e0048a5913c20cc431b8b0503da163c1e2815b1476002452c872f11d2226c46f8bb711c22cac5238df5194a35ec6438cb7028617ca090c0c714ae0efc0048a59125a295423e86e90242278419881ff0e5e2c7447088e711be294c59588b71546199c5828cb11b4a190c1f3858f078a10d431c8a3b174a14f424b80a70795048652a86e90242294c57181bc82430d240638a5714aa1ba40048a590bf606f40448bd1147607145f78a2c818f057c1b2868d05ce10fc1df80c7024223844588a831ce60f4450584c316ee092456d8a5302b6148c3e181e31dc110fe17383f714b61a34739843e81db0ad4076447d94aa002432e8a58856b0ad41e8800914b22dfc13342b588fa296c00482b504ba0edc66d877688fb002452c892d01021cac23988e114162d546de8d9f249e370437083810ba61d9c3a4874b07ce1afc360802c88e70b7c1f08081001229644968ced17f21cac2e988df15463f9c31543ef808a) (ReplayFast.packedGroup 6 0xf4c04b803f016e17342e980ab138e038457a40ab816e17542e9803f002e00f41e9882101ee0c840258ba30706205417a80ab02020f8c63940f78096025c92940e1824e31ca057c19d0ae1012e00b80af03e6012a057c097015d035e00b8e7b007902be00b803d007e286c1ea80af01ae277c4948329218e2dcc07089c70e7a28ac51c8c7300561bbc42b8343149203dc41f88c912a20e1432640f788a622a443a87cd091a14ea070ca1b002e00f419483d516522dcc863851718d620fc41e87f7104220ac69f8a8315f60d0c3e98801017a28ac134908c81af00fc50d8017007a328c340877907ea37d205bc017045102be01f8017007a006c03080971472286c07d873d0712271c3be8895113e2d543c888ad1cb229242a589de812f14ac00b804b9e5e000a01fc017042900763758017803a03dc01f8097003a005c025875500560a5201fc03f003a005c0b84097816e0b5c01f8097003a005c0578a23144223544599110815f035c0848233015e0f9206bc01d01ee035c2b3803f003a025c00b922906ae1dc405781151ad5035e06b801b002e00fc00e80e1012e48a2070c3571669035e01f801d012e005c3a182fd10360b0205bc01d012e035c05b8c9481af005c00e80970562006a032c1bf1de100e60fd824a803b148c0328017005600e400e809701c2018406b801a81c328fc4ee8a3d1432155c31a40d78236000c04b8039003a2fec05b8065002e3ff42e68bc721dd019600e8097002e096c02583af0ee209f408f4039803a005c07081830005007685680390a46046c001801700560074030801b0eaa0f443b5401d8a46007201cd0ad0072148c08d8003012e005c0158065016e2bfc23882d7225609ec8b382bf0b222cdc06b860313cd019600d900100c207c451f40398072159493b8243003602dc03286d309be095c3ab4039807201ac12d8065a4ce159493b8523012e005c1ba80650945035e330827b0b22035c1708c0705ae267451940d78cc223244638875102a22d40b58cb11a8644cc39089fd10e60caa01cc56524ee148c08d860f012e005c12d80b716d235ac0ad86330c5a1f740df81c50ca6035c01c83811f960c7c11281b513ce27944ea860305ae0ee2112c017057e3a520dac0170056025c1638225036a27ea112c1ff15aa089439087f509ae2e547cf427b947e435c4ee8a1920ce28a212dc01b0487148c04b8061147e005c520811b1dfd060e00b82a4812f025c00b802b050218343b241378a4a000a095ca1b00ce270207bc017003603ec1724097803a018400d80b70236005c04b8771075e04dc08f40978236000c00b820a807f005c165401d802e00ac00e4017802e1ba401f801b00c2057400ec11b056d005e01f801b00c2057404b82330236000c51f8d6f002e19f462082430cfa347c409828d191a1aa200bc15d023600fc00d80611ade493c0ae803f0036018451e80970466056c00e811b13ba005c4f9832305ae45cc001900105520e7c4928a290ed20f9c1f484b5112a02d65aa8736802f00fc00d806102ba025c119811b0752302c89e8b8106fa0ddc1138ee102aa006400b80d0812f00fc00d806102ba2864032c11b1a32000a01fc03f05d2056a01fc03f1ad6057408d8003016a01945e380718b222862032c0b5178e057408d800301ee0b5c04b80b5007e35ac17483631432286c51080731fa604ac43f8dcd00e211ac370806482572474595886f0a763a842228433121a287c64482ab04f503de0ae811b007e35ac05b8d1a812f057408d803f1ad6025a05ac15d1a2d025e31b8468807f0ba40ae811b156a00fc32a80f702b6046c710403f8ee22ad401f869f126500fe174815b0ee21b240ae811b007e023c04b403f8e9e2a743648ab505d2057417d825b007e04ac1ad8379016a060a1adc7710236025c1ad848300c90d6e08e8002863716444914097800637d4234806508d6025c5ba8dcd07b6220c50c885f1b610bee0ae811b1ac2110c354406580ca1922174c15d0236000c2e6924e82bb057404342e19fe227ba158c0fb1ecd0a962e682e4852b0f443b74097949228e404b8fc7145503de3ce80f683e328644ee8a290a662712076c023004a0bea06bc0d706ed02462e680030f061e9408d4081807a284a004c1d1120e091c179814b0c81000e0409227001229640408a1d012227dc0f888df15f623ac3c88339218e2a8c4708b95165624b416b836b001e0d0c00189c901da28ec2468c208007002452c8081143a02444fb81f111be2a8c4758791067223845ca82d7001e0dac5bf8a470ece2bec37f90c7125a04041f180030882148c51d41f1801229640408bf11439045e19d82a51a8a37fc14140918102489c0408a1d218e02444e481170ed21d9c14a81f114b50a560408a1d033e002452c8345125a1cac60b8bf911d223ac1cd889b0f22102c14a82a58a620a7e8648dc883e3020450e819f001229641a282e70e861cac47488eb11361e442058407081209c441883a7029e1c4c2fc409185ce0204080922703e21d0c076800914b2020450e832d022e24b451d8a7b11be23ac5518791218e2f1c5bc876715f6083c59e85a70bd6168c048835a841f083c3da80ab019a052c2f340ab81560ac2107c7bd067630a414f831a83e3002452c8081143a0cb4913892d14b603b451d900117f20ff43a5839b178e))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc55d8193029205bc21082b90e8a1c7435e86bb0de2080213dc5d50ba61d8c38e827305260d4a10ac12f01b1034e2e6859501a505d632e901e82db2b8412b83f702020aac39388e911360adc031d02b0b9e3df433a851d1c5e2e7c47388df010634445db8fef0aaa05b434880630819058e808906b0ba213e476587a281670b9c19e827a803300640594159864a025a047c0fb03822a0a032c301060a07a408f401781f611fc00b80a10d560f3c01e821501f60f1406b83b511222d04081843502b61f0c0f18162802f005c10a80fb079e00f4355806501020f143a680d70d66060c047807b0869023e2c782e7023602ac08a85cd011e194c06a851d195e225c44a889910ea211c6888ea10aee15d4373876d02ea1282047c62f0c5a250c37984df0ea60e1c0ac837c80cb251c00bc3cf002e1aac1e280d7042a03ec541803d08f619fc317862d07a210cc0478065088a060c81191d4886700f433f862d086610e42448183088b0f840404433807a19fc7e84017802e03ec030807b0865110e2f7875906d2363a10ac21508850a665f280b6849309247ff4039853200e210ac2150d56120c1d784450ebd120e07d847f9ce6020223ec879016d1116222836a88f719fc45d44739b420daa10ac3c501ae0f3c01e8215021202042398c6b06d511ce35581030ead1026001840888e30c0417f84699dc20ff2233c76908cb173403d446383821d9a015cb07005511163a68d0088870f1406b4017802e340221fc5cd0725058e0b191c2886b319c05b4433848633ba1e7c60f079d10261b4806e87fb0df48e2806481172bec1a140758116019403a43f58eb21d5c1b48b3a87db2dfc05b43eb84860f960e08768832f06740cb86cc87c71e6c51143d3949a1abc52843cf81f61ab401e43cd949a1ab452443c58d5e03ea0e1cff7078902be28e8abb015e070c0cb833b078b190462d43b9a0e61c9a057c51d0bee39ac05743ab81e20f2a194c32d0652046a1d3c66f114101e629b8078872b173c243407f8e4201fa19cc2bd0671006e577801a80031abc000438b8c8e13621c4c06925010e1e2b785be803315bc00c40038b6e000a1c2c585000504be0978002826704cc00143758b16000a1b5c5b300050da62da800286cb12dc00143618972000a1afc4b300050d761fa800280f714ac00140478b3601ea010c021008d0d6e193836a81fb15bc07e40c5866203121abcf75015500162cd8004869b1d0c35a433995ee30ea195c36322c50c8e19c83948643411c055431ba0160202183c67b06b90bf61a38bfc85f701b43d540f9804603e20c5c67b231901d60c5807481d3041c07442e9804e186a172c0250bc10b8639380d685b7148c2c442d589aa2df2166cea9016d020e041811485972f8405542c195ae028215fcebf016d0af641d80d6856f30d406a42b1a27600f2155cb0301550aa61d58080854b1e3c08a429597a60452140c8ef022909f653b80a084f737dc08d42618cba18fa00bc0171e45097e00b838a84b7005c3a04257802e2c6a125c0170e45090e00b90a28447005c111400d802e0032114c0171ba5089600b8e8e842b005c16a41fb802e41820f9c0171b6d07c600b887c8383005c87941bf802e46ca0dac01721d1060e00b9082823f005c1b0411b802e27a208ac0171279042600b8a248207005c3bb40fb802e29aa07bc01706bd038600b877281af005c53740d5802e28d205bc017149d02ae00b8a428143005c4ff4097802e274204ac0170d11018600b8a66807f005c342403d802e298201dc0170d1500de00b8a708057431c835833a803b005c7c48e691449006e35280950d45005e00b8229003a148c01580fb1bea035400d401d815600ac00e834d012e00ec01f80d5196a0efc1ba80030ca600f46fa80370d0201845dc85fb06350186015801d007e32d401b868101aa02ac1ba8df50076028201bc02b003a00fc1df877101aa00ec01b403f8036018405b803f147102de00d8061002e14ac1e6403b8156007400b80b70036018401d82bd0cfa119c1e6403b815602dc00d8061235a28e443c8a3f01ee000c01d922c816f00ac00e834d196a0efc44590f6815700ac00e834d007a018400d8cb5077e02ac17f862721ed02ae015801d007a018400d82610ad60354001877101560c1c27880a081570074015803d00c2006c65a80d50006025c130856b0ca60efc3b8834d177217ec2e6859109e2248a01ec02b002e00f400d80d5079900f600b83cd0a5602da00ec0ab0056005c01e80e1003901e62e68591195e225c43a8c89038227e200ec017007a006c16d8017007a006c00e806113e601e444a881f05b246b405580d71dde1ea44e285f9064a34fc08184dc81af007400d806101ad007629180ab005600741e780b7003503de12f8092816f03ec05b40ab802e458c055802b01aa006c233852301f5035e00b90628157035c00140978056025c51480610036035400185cd0916005c01e80ab012e28a4030801b005603861e78b08815700ac04b8a2900c2006c06a8771196a0efc0558a311c761a0401bc037023d02ae01580971452018400d80d5174e000a04bc03f0a4628aa025c5d30c5500ae04b802b007e286a015c0f7002e00f41c183d3012e012c5d180ab105a0da48788c7304922574370802b187e0b3435440ab81ee0c8400b803d0706) (q (ReplayFast.packedGroup 6 0x1bd425242039dea02120c7c35f0d4d006e00d8a9a82db0ea411a8fd302260044099837880bb1b843a686e90262018201acdb5055500be0b6802f015604dc0b682b700ba00d40c180bf9cf6020201ac2b702da00bc05580d50a3a163c1b58523016e31fc44b8881006900be0b6802f056e035402e824b027202fc001836900de080c12d874d031e11ec01e42ab84aa44e408983852345080e0b680d50272092c12b83691676000c037805d059e07641ae41398b9a16446578897112a21d4423853b0aea31c43b282f9089e111c27a8dfc817f00bc15b805d0496095c05f816d078902fe29b8183046a028c3af8b3b07820d7c2728ce105aa40ec027402f856e05b406a805d04ae01841568081075e0e3c15581830a3a1ba432f874302da028408a80bf0202092c10b825707ee163c10181a1005e225c657827b0ecd00be374865f0a3a06841398bc305c621d46a488b5005e3c446d280cb02723b9422583ef0935068628e86e90cbe23244678875116a00bc44d8f11019632bc2fc85d503410b8e28e86e90cbe31743bf88c9119e175443a88b5005e226c78880cb0bf2068619287df0341080e374865f022a1a343018017174a31742ea88c9118e22d41718202871f05b4030805d04ae01dc3af847304b50cf62d385a3074a0abc41a42ad82da395403041398abe04e415643259b4a080c302836c8407369431f863d040611ba184cda90eca12c43b341dd83ba0ae610491cc856f095c02e816d0142035c12580bf07ee0ae405b831f056e1194184431d9a2209ea098cfd315de1a8c1b2836106be044c0088de102610c2606a851d01ae0454177859500f5043e378810e85f336a46e0810f0ec90bbe17785f50eca225437886ef16aa2c2c3a38dc108990bbe6ef85ab1e8d0ade07080d703260adc1d08ddf029204f44788829105e35fc04082ef0eca1da4370874d07a210943518de1093a15e41af42ef88ca02da15bc10107ee0bbc2ea85d3056d0bbe08083f705db36a46e087650dde103215cc0d50a3a045408082170b9e0bb417782f9057217da17cc5cf05da22545aa8fef1af62c2c6d48c6306861c246e4829685df173c176851d057217dc44a8b551fde35ec5858da900fa0d0c407829704ee1afc2d4890485db38bc6638dde85733fbc6bd82b79b52103211ac6fd067906ae0d586a2809736a402541ab86be01ba0b6c1ab02da0c9c05f8257056e1bc4377810107ee3df428e88e91136148c4fa8efb1af608d2158c6b9064906ae74e816d89fe0c9c155805d11ce217c0d5816d0dc23bf478286a30c924464235862d1b4505b6240816d04b3340403d41bd86d2060a0d5c2ab0ca605b42a8824b064e36a432988e7116e217c68880bf0202085c12b83f716ce37041a0807d0f3221544078045037a27ec782876703560c2412941bd8ca6092c33f82b1163e0ada0d5c51d037a2f0a0b6c32702da27d20acc3e707d2107a02ec05d017f2b840ac80a080bb017406a824b057202fc28e81f102021aac10b8da90356216c4638c5d1b821bbc19d85230f2a07ec8a841ab80ba02fc15c81f101aa028415886ab0a460aac0fd81aa83eb004412c81f48357229c59582ef1ded03ce07980f1001902fe02e80b71b523fbc6bd825700ba0fdc125821705720ac405080b7017e07c416b86ab0676202c0d582d30f5a2b14688861f0e3e074c13b42d382020d0c05b811507ee089422c8a9d01e204ec20682c9816e090c66e85f68357017428e80d4817f07c406a82d7022a1aac06b83fb05922a8c5db8d7b1fde36a419d83410686202c3f780bf05da072c0e98749040a09dc47b8d8b11ae1164078831d0ec6155205fcfef0676202c1a180d703e2035408a86ab017e06ac311839f0742229c13b8297118e146438f40bf81ae07c406a81010d56114422480bf00ae32fc20688fb0a3a173c7e440bf8676045414183a10e9223dc45488150c3e0be430081150676003405f82828593229447888c5197e1d2417683a10c46114414b8c6318b6203437882c88217035c06a82430a3a1654169810a86a704bc15fc88906b9017618f82570496085c19389150572040415882b706a61aac0198efd00ba08047be88e710be344428e82c116fe37043b482bf0cb2148c3ca82ab008a114c24d4353856e0c9c48a824b05720b0415886ab042e095c1fb8a01064b14740198f7d0e8a1bc469688e10b5616a45aa855f04e21d2215cc6ab05720284192809704ae0d4c0d2842a86a70f3c07080d701420b5c1a98257063e37041c7842508420f8404083ad085738041e2438f8d560f440898a830ed21d9c57d808101f61734378830f06860e3c62190070d4238043eb880111ee09a409d88151d6e0be2210c4210ed10f3e36483c584b61d34048435386a603541a980a1064a1aac1258257078a380436480d7079e10862328242879f14741e78ba500c10f3e09d84e707ee19fc3b286f1079e1d1c47d889b1b8210342fa43cf8b4a0b6c05543c586a6096c3a68c711a020d4c03d8242812302443b3421f816e174410f409187c202040488c7086a71aac15cc257063e2b841938353034a0adc15c86c91dfa00ca15cc51d0cea28040708f7d0e8a238415c8b551b2210aa1a9c3270d56380477e82b700673df458b8032823304641ae433d86ca1a8a100c3d11efa23a444d88e71a22147433783f704f6) (ReplayFast.packedGroup 6 0x4a471e8080811f00ac08186e1011e049a0b2c1270eca049c3b380510b9a0424015810307aa065c040412780a200f40b2802f020600ac028838d01560424093805107c9049e05086f10dde04542e685d50ec6065c087833b01021e541c18c03247a049c0228405080e1bfc2d687110e2617ac22a80d515d6216c24d41658056014408481031a32055a028c1030056014404786e1071a3cf4364875715f20594680832507920a1c21d408f8d921d5c57c81650d4a1a8c13f8ad300dd01460288037011e287c7768a210e4e239c45b8bad0bf61d9c1868174811f2f741c68051011e095c01b872911c2229c4198f291e0a1ba40d38a5c832f195400183691b1e23ca047c051006e00ac081838d02ae023c7948d00811f33142c7872711d2226c712808e80a300ac081838d00a23cf447682570ca619fc3948b0911ce344407186e11a020c948988a0281c71b2435286a31286446479a405180a2038c680807b22a5038e0288a1f0cd21c9c474889b11be2a8c4708b2b0056040c370819701c627bc10982570415084e1c68a1919da280c1098591090e0a2672082ed0be5084e67b81ab00061952105c2d70de21bbc37085d50ec601f43f8845081c700ac08180e31e5e055a0cbc051143e19a439388df123a330c50d81519af600c2028c05117b902760138023004a417c48a408f8e4e23844238cc502ae163c8638c6b0b9a02742bb83670521014637886ef0dc20544015810314f6238447388df11d223ac5ca8d1110be2a8c44d8791011e0f6c68c832d02ae27e44c487b3001e1bfc0fb865103e228bc235851d0926126446c844f00a1023e01581030de21bbc1ed8d19065a055c04786bd0d761c34205819703970a9448a408f865a0f6c33488a70c6e40dc14d808f034e27c20e1c48d0bf1055e662800306d23814479415197ba0e341658a3d071a1bc437789250c6e0f6c1968c5911c2239c46f88e911d6229c6888aa311361e4451491ad11b20cec0e1870d0536023e19686f10dde14747d58c5b11b20b14087807d0fca1fc447f820518c100ae015808e825317bc192858f110903b645888a7025230f2015c02b1d1203b401581570056451423340ed805603b2094d00f0e2903b68a78c67065100ae081802b01da082c22140ed820600ac2f78b690416000a01ccd0f13f900ae1b18103071a00ac1eb825701da00e41f192050e562e1c0e5858f1dd6084c4988a5f0d6631c435883dd218e2d9c2e6830f032e228c3eb8397019604a40a8421387c61cac47086ad1272069a0e5c183005700ac1c686ab07e200e417184e3121d00e61b180ed04ae0d8c395843311ce344447088b104ae00e41098a2305b219a40e5421391c2229c3349037034f229c5ca832316560f748638b67162205867508440824b239c68888e111620e3a01cc2c11e1a27f44f78efd18fa1a5c5b38a83218e3ac40d8803881db0b2c224402b86c6040c24b8289005617bc448858f04ae1cac59e88e111d2211c44d8d01078a2d140b887631dd6032c1ef8e25024900ae24b828906c6040c015858f01da0f5c12b872b034e3bac59e88df1a022d140b880cb1dba0f7c10983cd02c10f5e1da875881db00ac1f884e301d90a260818289064b17bc221800316d10a26081802b00060da46c7875901db00ac2c784970d5603b4192416187ae05c2076c06f0512363c1c6830502c211bc05c831f18123292015c497020611ec5a087610702363c25f91ef04ae1cac46f8171034e23845ca80ed1656229c1eb83cd1d4200ac19184728057173c35b802b050511ee24b86ab05c60c921ebc257034e1cac474889b11ce217c68888e11656229c0f88263206e127a192c3d7005e11ec152872b11c2239c4748b2b1a22217c44d8433064a127e0f885031c123a8455f85cf0afd0b8e1da82e2892f0e34917448b85ba0ba48af8620890f16747894483863e00bc6828264890329042fe8a3c88f7288c50f8e3313dd0e3e588838e88e72c1c1ee8705118511262248a4088df0ed462482ff069e10e2231c4db17b9117e03086e908c5038e7dd815b01c609746c941ab953a06aa228c31510de2f6c73b82170075113622c901e8897167438744498aae28f44f985fd04ae1ca463d81cb91c2239c0e981cb116234441c7444796d21d440978378871f31c454186e509da05f41c74439a3863b847d44433943e349452f438d871a370a215c76907a2031a1c6c103076e0e32210c9f913fa48141608dbe87df31c407d43cf83e22faa1e2c73313e90e3e01c8ada871b082c09b4385937e019c504432998ea2822192cd2514990b8e081875a85b3104450f42b78ed2090c1968cc284cb0ca483e8108848305f484f4145828a44fc680836b05b10516120801712721aac16a8a5f0d7a0b642c7836b028a099415b8a1085b33b8c355818322950b56679847b08c235d486a42b785b219a4567838d0c822f347ae8b6706750996120801712721aac0c1858f06d635d42e6826508f60b5c52f86690d7629fc567876511d21c2c44d85f505f2051c14b4241802e0b9c35591930306163c1b585cd0c8905162e680170d7629fc773876511d21bc4385889b1dc617d40a2816f118502fe09b85b900d6090407d91cf075e02fa120c523086908265a2836a810b03746b4867f19fe118422f806f010a082412042ad813a035a12dc6990d2e))) (q (ReplayFast.packedGroup 6 0x40407f81e502a2058c06c41a7850e275206cca7f11c22e5433488a7013a239c45b8b671b52370406c833b0686069c418812c82c72a740158183046a0da4155806e82a300ac1d78352825b2e5459582d71d42407c0ba845881b329fc4708b950cd2229c04e80d881ff29fc4708b950cd2229c04e88e91136237c5db836302023b9c680808f1b523704374803f01b3277401089f2807f2d141e885cd249e00ac1d7810107ee148c21580a5153a04ec0d280d9025a10342168abb02c628aa010ca7f11be36a455188e716d6344447088a70cd200ac1fb874305ae08c40e88247067635dc0a58831074a09c43208059045a1c7c7568491004100a601583af006a00a401780890bc608cc0ae88de805329fc4708b95114e237c01a866906c60024015808f0466022404e8bb700560d5410b83af02020edc0f28ee30a461734100842b174a493c54e874f034a03640968a2b085a058a004c009005228341f08ced168a03fa014c0291bca29fc4748b8911be2edc55188e10012054488a803f05222a6469f82df07c22f945e680ad021e039c22c886e807f11946f28a7f11c246fc676807b0b22370401f41518052379453f88df176e002477183e1137e148c8758c87141100260a8800902c3297c63885cd01ff01ec85840098012054401583af0052379453f88e111be22c45db80ff024a29044e7815d00f6375c526415d8b222582092ca830dca0f441248ada81ff00a46f28a7f02a21e9446f8bb718e2148c8c1405194fe238445889e718e21b9438a90330d5a2d9c2e6803304d900260148c0921a22384453815111d2226c46f8aa311ce34445ca8b2b06c63794015800902ca072c0ca85d50ba6014476e8a5f139627e44f18767019239b41f38c5f02c1014647088b1114e302407f8efd240a27f421089d51e1a36a434a8c7b0d2e01440e4878681ff23845ca812513ce06a44e740098052302486888e102a22e546f28ee30a46072c8f7813707d20f9c2e680391dce340463882f905ae0cec2b489e7048e03fc004415182a205740d585cd0479084601583af1b3e098a0d5c15100520574604872711c22e542e781ab1df642c41088a38835711940a8415d82a217340f24151835605740a8823d80560ebc0ab826100060da40378255047a0df42078f3682a306ac0148de518121c9c4748b89222a237c5db88e1172a091415282b5138e05444e542b5990e277c4fa81a914910a960ae807a8543297437482a0850f3c144c289fa848b1c9c46f906b11d22e2488a8aa311c22e5451e89f313ba27148b982d721f61f1c5b3824505f1057601481ab06c6493c3b483d102ba098e0158a9b047a3b84090415d98123794773872720d61da44748b89222a23845ca815d147a27cc4ee89c522e60be41f482d721f6091619d8459001107961b582608357493c043419b9caa393c69f82df07c20ad2092c8e1114e1ab43818124832b072c017802b07ee1d0c63889cf13fa0b5c2578ffb1966496c13a833d0329057601780a38e56023e47085910b9a0d4401fc08f0eca1f4c087402982ba00ac014803f069201e48ca85cd009d01e601583bf17a211a45fb403f82ba00a40158079007e4654027c5cf00f6098c51c403f8056057403c802907ee08cc03d85e311d2226c46f8bb70a06098c2e78c8700c500a62f188df176e013c014803f01460a4454c86e10dd20504857832a828300ac1a483bf05a2000c0f281aa814701ec01fc02902ba178c4708b2b1cf628345038e93140900a6015804f069205740268bd102822fdc77084e915360f44209803f00522d140b6403f807e47d4122404f82ba178c474889b11be2edc47388b71a22238445381f1042e00ac0e58079006a0a1c051804f0b1e0a4454c8f5d16ce0d44385833b18fe17e452489c703361902148d0eb2225013e10b815d03e2178c46f88e1114e239c68888b7009a00ac03c8035050e028c355804f007e00ac6f1837f0ebd028e14886e91caa1e32027c15d0bc6237c143802b00f200d44738d1111c2229c0f882170c6e0a443558235014600ac3af8b3b07820d7c2728ecd009d0a465d1802f1546463c85890eb09da3d7472787c70682115c49b42878056057403c807a806b00d4130c02b075e0d4c8e740358056000c1b48a9d00de095401a407980f208cc1de40798bc6238459582611c8201e44e1426180f227c20d6c5cd232905760d682610a460572133c4590c390576017872b11be2edc0ae81371a022d143b18ced0709098601581ad00ee07c41df834905a2163c1b58d7504c223a444d8d01168a0f443b18d3523b106b6291827f005e03a639588df176e140c09b80870f4a099c2aa85dd1a0206b4236906b01d215a213fc02b077e3552130cd2b224105960b28a3c842700ac1df8b4284170a4c14e8306839f37ac39640c3818614fa0d3c9fb23be3c1413086f91645065e22983a7018714e4061850c82eb00ac1fb874301861b6c17a82750749059652089f3046641fa088c0f11da903d61e587bf068603d41ac40f981f20bdc308811082830ed444481db073104a6324864b090a0a346c94127823e11c2047cb2b011d01462fe86b700a1023e423853d028215da028c1cf0c3d00ae047876508ca0144015810388fa0182015c08f00a20424015810302ca3cf447680a10cfe035408d851d180e233c468889b0f22) (q (ReplayFast.packedGroup 6 0x241fb874303061aac5b480630276069409789fd1466394c0b382d70cea00cc3a280b9159e1bc4138855f067a113c2a14063864a2a0c1e88446803700240108041005e01dc00a801b1612418c4eb896511d2226c020810100560fdc502806300f62822020c6c90056098420483690259006e0158355006a00ac36483f524661cac33f88e710be03b428e804100362c1420481e7059e076412790748083194c020823b0a0a126a03bc021026d01161b5802b01fe2c1459d846106be07f2010c021008a01dc06c800880ef01dc010c015005600bc1fb8101004101de2e680090d9201143b286e10d46446479a91dd19e607140518f04808b00bc0228015020200ac1fb80218b9a00846804045808a002401586c91a022d14370876307a21a944a18f3508c22cec58280c70b1e2c2465b8a04808b00bc2e6800901fe0054080802b07ee1d94010c6f10dde037c5cf8ceb0ed205bc0a4840c803700ac59d83c10836063c1af85630a6a08fa00ac0090042379403b872b11be2edc00a801b008a01e48ca85cf00f60a441f0854880f300ac1df889100f2103c1bc8ee1025e369c5b484090305011601583bf035a02744488079081e0de477087c2803700ac00a83bf00122c1400d803f881207ac64e401b801200ac00a86c900ee00846f2872b0b9a2d143b283d10dc2006c01f401580ee00846f2872b11d22e2488a889b11be2a8c4738d1111c22e54004802b07ee1d0c58480e3008a04d408885cf0a923bec5048f53149a271c4ef8a39059a0f443b18cab17ea39b422381c5067a005209acc71032a2902088c07b008b038c03b804481c7008403b8b090056002436480e31bca1cac4708b95022210241b4812d137e27b42c78b2b1842418a096c2ab06ca0e22088cb0504c20e0456640e984c2000c0b140e3801201dc01080d98b9a1d9437080e280ef148c03b80211bca03a204ecd010dca15a40338a4c80ef0084015852300ee002409b86c91a021b8435286a3051a3da432840218012084c10b80090c1e00ac1fb8743005e00840e5811101b21cac4708b2b172a22c404e85cd0b9e17542e98efb149a271c51c854907ce39cc37280c919562fd419d833504ea1f8c436833d03ae150c30581b11a761a6a06cc111004200bc10b802b07ee1cac4738d110a0619d4096913f113a036401c8c70825b0024094c67f05b50446010802f00121cac47088df108e2edc0888129006a488c14841298b9a2e948c2411181fe19fc088803524650446364802b0b9a340437086a31026127459d85750b1e2c1207fc6c900560b5403b40f5a28209ec28e80ed94623954502409d805e1cac474889b11be2a8c4708b95013a00aa06cc02b13fa05146784021804200bc01585230e56238446f88e9172a2a8c44d807b0b9a02768ca8ced032a08ca022c02f0e5623a444d88df154623845ca85cd1a0233b40ca84da804300240278021005e1cac022809d038a079c051404593e63c1454c8044814700bc16b872b11d2226c4708b951656002401583f705e60bdc1c0814b160a163c2048d010b9a0a24794409d801200843648f3522321a8c3708258809f1b2433f8d6502b50116047803513d900ee5c080d103de01b4353838706c1008603b802a801300240108a0d23fe00a629185e3007e01ea004c021001200a42f19195007e013a014c00900421e948ca4009804200a4004809d0bc62d9c473885f01b219a4080803f066237046d4833b0f2a01140518e5517ca2a6437080ed028200ec09489de81db485c58f8a3081b300240148021013a29fc46f802b1546238459581011b8204d42c780d907c22f9406dc0ad153103665038c891409028e5038b1f1409027601583bf0a8d01460158df900ee036c1684029805200240808021005e2e8c53f88e10cd2229c5ca809d11ce2dac595874300a22c245af906313ae27b46bb86db1c123a8480f81970b910146010802f14fe2e8c014803f042e19a453f88e1114e2e5404e88df154620ac5b38da90f8e0cec1a1834110621f4c3f7819b13da04b4503403f8b9a2d14676808f23d100a601085231dc604dc0178a7f11be19a447088a7172a02745db8ba30b9a19a417c83e1141204442264021805200840b040398a3a09ea010c02900120404015803f00420d2c7ca8cd717ee071405c841114660e9c52040218cd20d8c015802f21a22384453802102ca023c05140218cd200bc86888e1114e2e5404e83630a6e014409b802f00723b9c010403f805200240158355007e3e5466b8bf7038a08cc05c8411074e28ca01fc029001200bc1b1802b075e00fc09b8233014719a453f88e1114e2e5404e8b671b52370419d8335068620c4436812d01da27f201fca7f11c2229c3348b95013a0d5410b81010b9a2d146388201146500a600480a301fe00a405189e306623024498836300120404868898913f2238447388df16562e5445b8aa3007e07940a88163147a297415086e90cce36940ff8605018a0f9c1f4848f1d4203d419d883102e900fe1b1803f011e28f2051c0290012036401780a281b300d41b1802b0112178c0478232814700d41b1802b007e028c119403f8b9a148c5248d010e562e9437886ef11be23a45db8d7b113600fa014c0090052036407f802e81b300a400480d901ff00ac67e8f95153a2e047ff8db502250366004802906c6) (ReplayFast.packedGroup 6 0x1060018a0119b227547c588e116aa1ae43a4814f122a36a44738d11114e19c42d48b671b822c241a083a3109a09d41b98d80803729fc05a88e0802f00bc0f88017007a02ac00d881f118e000c06b86b90142045416b87c71b52008401f804111ee21d40228053052d01161cf81d31f41010665f8477052d00fe1a1810f09de3dda00dc003002e00f406b80ab014204545aa84770d721d1c6c388a7172a2cac00d807f018500ce5e18252802f005c4f983270006005c5228a3d13e6249466c8a7f0b5216ac47088df16aa2a8c65f8b67052e0d6c0674017802e27e4017800314c6434c39588e116aa1074585847716ce0d446d488a2802f00bc019803f03e2005a019c003057a00fc17088e112820b5c9188032807f000c47a8a0080772e1c009402b8006035c2d28243193202da00bc72b11c22cac5ca8b55197e005c390802a806b000c6e08941216e00c45284017802e1caa015c6010bfe014c07c4021874216bc0658bb48037229c5958b55162221bc65f8d87091500661d080e5029a2b3a00bc8e116221c9c4708b55197e100480f82dd05d20bac56840099d4a1da2001c0030f4a006c001802b00a200240448228800700ac00d83bf0006005c582803f001201d200bc00901f611fc00480fb0006006c687806300f1000e0048003010239ec03d8243001208a4001c01700360064015802102ae098411e874f0812000c1a58f9503be00ec5fb4021803600240158017077e02ac2c8815d10e22b2401585cd17ee0d2c5bd8210802f002411280fb002e00f400d847f0032302401583bf004207147ca82ff060a3b845bb840f0faa10e41eb40218c3e22e4092401b8036002400c802100a21b2402285cd00e606d2010c0090036028400c811b00560fdc01e80411812013c0da824303ca36a401085ff0c0200d2039c077005500d605b8243022a035428e8fef01e63b545ba82c9110207841f4840d112e38ba010c02b075e0dc4355842a8037006c00480ab00a2008401a4051801203ec21a800901f6343c03d401b801200f405580a10032046c08a802b0082013c60480b7048606d400d8151153a058c02e806103fe32b45d6821907ce0fa445984790b760d0a00dc2d70b2201cc00d40418012028400c80fb0236430c01e40358012006402081b480330234004801900a203ea00cc009006a0064046800901fe10d407d4051801210d200cc08d00320024081401b8012045401585910036235c676888d01020ebc21b40198012023412183ef0012023405b802b0032029405f8b3b00a20794051405180120404052805101420b5c06a851d011a090c05b802b07ee3fbc06c80c710de21fc44a8e2f043d031e004808d016e035428e80a501b23fbc015803d0c0217fc5f2808101e62dd416483d102de0b4c06340d98de24042052c009006b00d406a40198012035401a8019001200ac1688089088a082200cc02b0012035404680b7012e03bc01a8243007a0284017813719da3b545ba808110fe0f441d780a5003100d6004808d016e02ac09c803501472f94040409d807a07ec6b1408d811a09fc00480918156035409c807a811b0024027806b8e9a024407d404f80d60024027808d015606d40108040811b002402781b500d601142e6802b0d9201de1d7842a80d70024050804f023600f416b806b00c207fc2fd91c7175901ae004804f036a148c055802101d1013e027800900c22e9c01a8e550101013e017852300120284027806a80eb0084055406b80120b5c0558115007a03540f981f1027200d40408033103e216c0c24033914e2cac4378e091d42030a010c13901a9006600485cd05ae2e5443780190451006e22c82f880330b5c004811500560fdc3a18363075e473c09d82f90ff2116400c8f8d00b20e9200cc459052e02ec0e982f6802b147416b866900661d146ed88450abd002600480150036008400c8063232a173c03d808c80c700ac1a592630da606f200cc02b06960efc0d681e31f2a498c1fe8bf700ea01ac00c4021802a00ac00d83bf020200241fb8b05051e163c1098021081226c421e8488804337ac39388e91136238442385cd06a241ac2f98577027a172c206401b80ee0274584801b005e0054080802b07ee37ac0e5872b11ce344401090632326275c50289ed16ce37046d486e51cda14741a1848d01b10086017872b003623a444d80630b1e028c0108e9700560fdc04e8deb005e01dc39588e71a22006c474889b00c6163c0518015020223845ca85d50ba6037c54180ed0042072c58480e301b2147403d850281b323a444d88e71a2223845ca80d881db00e44ed40e38dca1cac473885f1a2223845ca8deb0012183c01583f70e8646b451489dd06ae0b5c6d4871d1c5a13dc19d82211092116a06fc02f13fa279c5208e5301b30b5c75e85f9081a032c0a382f4814731c46578a3280c700ac1d7802f00ee1cac4738d1111c22e540e5809d1bd62c2400d8021002a00241fb874303061aac5b480630276069409789fd13ce29045198e5319e2059c16b8ebd0e8a1bbc05c82c305ea317c19e84410baa32da04ec217003600bc03b8021001200ac1fb872b11ce344404e80a3232a313407a40a38cfe046204ec02b00420024192809d08121d3c0f382fb04a20d7204ec02b00ee08cc1d78363005e1cac4708b2b0396085c00d8021002a)))) (q (q (ReplayFast.packedGroup 6 0x662798046802b00bc06183f7002a036409d872b11be23a45db889b00ee2aec7178c8705d9005606180ed05ae006401780150c6e0fdc2a880eb01d2061447388df1a22217c5518b671b5237041a0833b10aa202c03b851d0cea32a45c580cb004a1b8480b81f70b860c540828039173d03ae06183f7020201dc7be88e9113601ec2e68cb71576165c17640c3805e030c39588e111ce23a45c38b551a22226c07589151df6351483589f10cea2aec73f80a70d8231a2061c02f01e2030c4ea896511d2226c4738d1111c22d5433b891513e236a46e0851d06e6029c2d5841901c9030e07880c3039d03c6017821700320fdc07589150e56238447388e916aa344444d8dc116ce36a419d880b092a27b44f8851d0cea024c01286e11dfa04c4355810a81d71cac061c8e111be2d545ca8aa3004602ce6d48231015f2c2c6ef80a796ce0d0c7a58296812b3b9c03c86cc804b09cc13b871c8047008c0128bc480ff2c2c23b8d87052d00ce2ef8e808033025400c80ff01da037c0748a79067e237c55182d70066032c0ff85c301d6039c53c88df16ba141a019c21702ee006603f809515c2006448a827d13f626f44ea90d1174a069c0ff88df0baa174c3908aa30185006603f809507ee2b8401980af0ef6487c3748ba51646072c47088e705ae17542e983e716aa344400c8343161607b414b407f842e025457083f700fe3c1413e89fb137a318c3b2872916460fa41f385d311ce23a419d83411a2222dc5c4879510aa00e413d804904a617b4189810c80ff085c04a8ae107ee072c39588e116aa377c5858b6700fe36a46e08f4b120501fe39588e71a2219743748b2303da0f9c03f409581e2056407680b3017e032c06f8a8111ce22dc6a180f902a60b5c46f8aa303fe0c64723817911c22e5490f80ff02fa2d746d48da519620d0c30283cb014e2f1404a8e6682b303c408083f7006700cc48a8f0504fa27ec4ea8c630eca434459181ff0baa174c47088e711d20f9c1a0834316aa344445b889b10aa3b140f68253052e14742d584190e9500ce12580af0dd2318c01940af93ca0b5c33b8da9003207346e08b6712061afc05740338496487c54086e91646238447388e90eca2d5468888b7113617542e98ddf161607b40e58033083d03c610b83f701e20fdc017821702b23c1413e89fb0eca1ca459188e71a2200e44f8407f852e157c03f4159805e072c08083f7189a1cac4708b551bbe23a444d8b0b16ce05646d48dc1081a0a7c48141598e5623a444d88e71a221ba459181ed02b106f608881b99646037a0d6c737141905de1fb80f180ee037c32e8f7d0a3a2c8c0ca831d11cd02ee5aa8f49179a0ffa01dc03b0e5501161ca8a1a802f48a41ed889c801702fc01e801703e2042406b81bf0142035c35c8a9711ee0f7447e87910e0223e468888a900160fec08a80d518ba1bbc1a087ef02ee0bc200bc1f1017e005c050803d01ae1ae405b824307ee04540d688f711f223ec4548815104222040228d11113641ac7f782d705f235ec07881d122d2187c17b83a108b2100c05d821e81e33fbc6bd83410fde0cec40582d707f61ae413b81770e3e0c6420180f10b5611645b641ad81ae32fc08a8d711bbe0a5c17c41ab848608a200bc523002d042e6d5807a8007000c08541a980060ab20cbc00307a506560018e3e8323000c94141858006097a07ec00301f9060e001822a82fb000c7534175800649f20b7c0030ab9059e001850e82cb000c7ce4163800616f20b0c0032461057e001832082af000c18d41518006492a0a3c00324d90516001915a8283000c8e9413d8006472a09dc003216d04e600182e0826b000c19c412d8006462a08cc00321c50446001914c8207000c8a340ff8006250207cc00314d9038600180e081af000c06b40f58006289a076c003140103a600189d281c7000c52240df800629a206cc00314a1033e0018a628197000c4f540c78006285205fc0bf13f2005452e80370dd2000c5918a6315021d940be88e116aa2c2c47388b71a2224c45ae8c631bbe07b4451803385460a4c14e88550065030e0af8318817f000c00a8017006e1ca44708b55017e29a439b8136817f000c00a80370e5217ec470821d188d02d636180af8b52332a052c6c50e9209d430f40a38bb60fa43b4408d87c23e1a044c39d106d005600a8137002d01de0018a36802b005400d85950b9a33ac5174015800601044a08a63057a29fc6808ee70b9a238447388df11d21bc45ca8d1110be2a8c5db889b00ee085c51b8cb7173e02bc2cb85931cfe0cec320801480ef000c2e689410c6e27ac51b8cb70a3a2e7c05785971cfe103403b87a680ff0c2438e40798d7e167c66540778bae11b48088b751622090476a83ab021d01d611a87da80e7000c0c8406387b606e2009c013142d014e00182848083000c31b8017140224544fc8041042e04dc028ccd90d7229fc4708b550e92053c6d488e71a2219a4773859f00a60a5c02881af007d014e66c859f14fe237c6d48aa311ce34444708847114e1ae4334827504e234cc63d87170e4217fc3e3803f0682219c22c87ef094e39dc18a83190ec638aa028c72911be2a8c47088a7052e0e8c3f682df07c2393c7f3829b0409013e0a384c08083000c4fc8a01002e14dc4ea86711f16239c68886b919b201046a985e9178d) (q (ReplayFast.packedGroup 6 0x286a02ec00b1ad233fc181814709c20134037808505160192025c13700763cba023c72911d61e4401d84c71406275c1ee82c7033206bc04a40098012279a020c00b0cfe0f1a01dc0ad0e56237c55188e71a2223844158b5507ee028401d86ab0e921d1c0968c25072219d47ae8c3919da2a647278d3f07c20b7c276817b0682043c3f787d31002066c02080bc8077002c1fb80ad0e5602844748b8911be2a8c4738d1111c220ac5aa8021002a35a46f58047199604b47ae8e7319da34fc0a084ed02f600ec19d91150929011e056872b11d22e24023911507ee028446f8bb7009601ec148404b8e5623845aa804a808f0fdc056872b014223844158b5500420054080803b1aba2f94023403b80160d2c6b480e101620e0401d8069034a0a9a01dc00b046a0d2c6b4803b00da01741af82a7034607d2058c74b025a2a641f082df0dc21bda050c8e11656018c5a780a0815b002c09b8021002a10bc6f5802f8e520fdc017810101a5024688a80a08097012c6764063924a02b2010c0211e5e018a020c1f904990086020806307ee0082046cb21047100860f8872911c2229c0108091206e0282020c55103e21ca446f8aa311c22d5403181ad011a34fc0208107098d018e03d813703e21ca44708b2b175e055c5f28062815f1ae44e58067149102b62638a0681432e1c009409196921ae48ff408b8e5601fe5ab8daa80c71cac46f8aa311c22d545248b2912f22f346b88f4907c23f9c14b808a80bf003c48f859b0e8e09e4501909d167a0abc02d87bb10da00140664015802a017c06f81031645017e00a915924f6017c49a8a0f189a13ea02fc1c7002b06f402f92230029017e626807b0e5200544748b89170e15441fb805f1e36004a02fc08d008101760368e0106be3382023cbcd0083237c55188e107c2036a01dc00b077601bc0f582ff001500be4748b89170e0fdc88a8012802b005432e8a0e802b1ca400a800f140e23845aa8b2b12320fdc0968ccf184609e423b8ff50745005600a8a0f140a2c8c01d89bf0e52239c68888e116aa246450783f70a3a2e9401c802f1d7a17540218429014d00ee005834b0f0900be3749090802b005406f80c7019e17ec32b82df1511005600a9201002a06448b0872b11c22d544bc88e7116e195c14080ba8043003c52485d7126216543958b870725005600a802080572c8c52e40218aa20082011c00f123e04fc00f4015802a29745068931084d005639588e91136237c55188e116aa148c0158a0f147e008c4bc85a51e92370405a8e2505be0052015c72b11ce22dc4708b55114e17ec32b8281014a02ec0c840238e5623845958657147e333c2d286190a75008607f80df018e033c08886570bf60b7c0a1872911c2237c4158aa3168a1d9c57d8f6b179a393c69f807d061e02b411b88070fae3b1c05e826915a100567f389028027003c2ca843e801f0b9c005c02f001e005408480a1022a035c00986370382002c16b86150a22183c40a882100c620f45aa8a95182a2c2c1ee8afb0f8e1afc0a686cc801f00bc00780210cea27c2010c015001e27bc01089d5058e1ca41ee88eb0f2223845aa80ed122a45d47b18c31081639fc0534021801e00549298013001e0054020867f13de1ca41ee88eb0f2223845aa80ed122a45d43b38f6318621b84323838b1a4e3ef40b480a6801f00840158021002a03d41ed82d70026008c07180ff04ae1ca447088e711be23ac5ca885f15461e4448b800f04621d9c3d986e1021e07dc14b86511eae01da015c67500ed008e0108523002a01ca010c021002a095c0158021002a095c05f860f002618dc39488e111d62e543c8802300c500ae33a8921007500961ee809480430054010801504ae1ca44708b5511be2a8c48e80b2804319d450b4013802a117c009801502ce06e2009c01504ae0084626872911c2239c5c38b551a22072c2e080130baa147405880ae80432f2400ac02f002a035c01280ab0b4a028408a83f7008e090c16b802b07da00841f383e905da0bbc664839f0805011e00a8091004b005429180b718c6005401280d70016035429180b718ce03ec12181b50a3a038405081150dc2017402380f700fe0bbc0c9805f0ed101fe06b8595026d01761d68de1156638042308968804b002c0948024808f005405080d719da020428e811507ee04040238caf05de22545aa8ddf05d9011e3a680d70b1e165402e8e01034a0852012c01500c211f400a8025036a018437480e10142035c02380970a4602ac2d280c905ae03dc5da876707020f4421284231b2a0dea023c551002a0094030921f02361ba4050811501ae0fdc08082d71b521d9c1f48523015616940108047174a06842e98ec503da1b32023c1ff0dd22d74023834100fe215447b88b504a5009600a806108fa005429180ab004a025c00a80d70142169406482d7176a0e7c0108061022a03ac5d9847681d70a5c0234025802a035c29180ab0b4a085c03086e9014204541fb810105ae008406a851d0cbe2e946ab85d50d7e1b0434882970bf2203444c8d110049011e6e08da916ba0d0a004c72b11d22e244738b6b11c22d5433b80c3008600242cc874b0292053417e40099fde010c0238009052e239c5b5810f0686082c3b340098e5623a45c485df0011030e36082c30e9209d441c40478d7e146466584cd0315) (ReplayFast.packedGroup 6 0x540438063020a00a42938120805303ac08640178256004e01480170026014a014c013002e01ec0394025835e009200bc031005a004c00b80291b56194c47b84830f15005e00b80310d5603b46f58013002e00c435580ed20fa1ca4470884716aa2cac036802d0b2a039413c8869169e11dc3578094806300b42e68595002634b4852402d802e004c018802d00661d1c47b8b8704de015c0854033805a005c018807b002601b435580ed20fa09bc61188e104f22cac5aa8baf1b520d440538051073a2862016c03100f6004c036802d0ca619dc06e8032805b00b4036803100f645dc00987271fd6020c4738381029e34440878a75011600ca016c06d002a005c018807b22ee004c35584d10d5e1b040768bdf006601d433b8169010636a47f7802c806301740188747079e23da018c06d21a619a403d91771a56237c2e78d7b010600c202ec01500da005c01b8169012601ec036801302be0144395805d0e4d014600988df11d223ac0228aa311361e441fc805081271ae4869406d802601b483e81371bd61ca44708b551b56004c036907d1bd61ca4474889b026e340438580928117004c66785cf16fe286483583df07361ec201bc6ab00ea046200bc013006e044400b8595019a41f4137808b11c223a45958b55108e226c5d7874b0d7e1abc36080d1018a02560808b3d0296016c151886d0f72001404a40c58026286451c8a3f0b060312068c9d913ba279418889de819b049408880cc802f044401b8013002e09bc06892690089005e09280370026005402b807f021e03e41c08c4d1fd60d743558633002e135482641258026044401b814502a20fe47604111802a004c01b806d002e43c401c90a910f2054201bc037002641f4291807b0b2a00541b1872b0116034461188e104f22cac29e853b02d62d140a584cf07b6034a068c01317b100de2918037019b005402b810f00fe03e41c080cd189a3fac3c486ab0c661abc88c845d17be413406840378a4600dc2a88013028a3b042d2872706a2237c47488eb1546226c3c880519c4a040419683db0ece044459e400f801e0142005c1250015049e093800a825b05b400541218406002a042c08500150446007820e821f3ad4005410d8242002a085c4150015041e00785e4820b06ec005410383c6002a07ecfff001503ee847800a81f3498c00540f78f86002a078c22700150346068800a81db35a400540eb8762002a06fc00f05c9037645f800a81b749ac00540d3801e0e8a066cc650015032e66b800a8193448c005409f813e002a063c00f098102fe1d9800a817b2b8c00540bb99fe002a05ac0dd001502ce54d800a8163003c0ea40ad860a002a050c3010015025600780cc810f0ea4005407f83d2002a03bc1db0015018e1a4800a80af0d3c00540478696002a01cc00b02e649ac0434033808e277a009c00b069600541d48013060202e475a8cd70072032c07180330cee06a201cc00b006600541d480131d6a0fdc0808deb01a61c9a019c00b002a004c0f1835c8027002c01c8015002600cc66b80e318120d8c04781388073004c01980cf181204e446f803580f600d2019c00b0026302400a8cd707ee178c47088e916aa226c01980390a26013e007801506c624c48698c4f0a3a1e2423b804f0bf100e60318a2f184a3362019c00f0bc6239c6888c09002a0d8c49289dd147a015c514815f06e61ae405a85ab07463faa009c00b002a335c119801302c2033c2f188e1114e04d4005801519ae01dc07f821706960ea408080fd040201fc0dc402b96562d540114013801607c400a8cd704660fdc1b185e311c22e1c4538b2b16aa00cc015807f169e004a015c00b001e00541fb8cd703e2178c47088a716aa239c6888b870466085c0b188330b4a313c1c986b9007200aa03fc00b075205fc0b64033801e2bc439c834d0472434c612814f17be17f40528c51074500a603f8726802b0054019802920f901be0b2834502e900a60058015063e01bc20a80150066456401482b680df00540199159065a49ea034c9dd068e2712031c33113b5015e19889dc809705440a285cf072a0652019c033002a012c00a80331bd61c9c47088e716aa217c1548bcd1e923d7476780a7052a2482019c0330082085c1fb801500c607c402b872700de01a409b406f83e21c9c4708b2b00ae055c5d78ced237a0ac4858406d866e002a031c3f7002a07c4031803b0e4e01ec034c33301a5018e0f882170202148c2f1815711ce217c031811101c601dc0b0851d179a2bec7ae81870935018e29185e307ee018a019c0150066458c2e780690666271a034c46522c50196199817480bf173400981948067017c878916107c200ca02fc00b189a017c181872707ee06f4031c0a100f5017e626819107c21c9c470852316aa2c8c09e405d865a2a7a02bc11102761da2025c3310195011e4ec83f913b900ee19980e8806700548758a09140a1da41858d7c8043002c6b486d700b9005600a80c700ee04445a2867500f6036439788e111be20ac5518fef1eba00cc5418e4f1a7e0c3c03e87d7100e0b7c05e81b7049a09ac02b8f0a802b002c00a802100961cac4708b5500ca018c2cd874700761aac6b48deb0d7e0f0c346891f04f22cac0b58847098e011c02f406580961cac5c3803b22b22a946e08b7f00f6043c51c89290a3e))) (q (ReplayFast.packedGroup 6 0x1ae40018c0902361a340408005015603540fd80130b3641c400888f711e21c842ff860101363d744548875105217642ed87cd1dee150419d807d001a02a40608283100e49fc134876306dd004e000800500f602dc00480010102000c604803d0d72046c7ae80d51fde02ac11183e1002a027445488210bfe180477b80f3183a086c18b40058a4600040d54003801e00040048013000619fc076807f17aa38040028019019202e405a8ae501550016000800f00060104084807f0cfe02040028c730dc201543244005801e04a4001c0010016002400982170d1a00f400b80030156166c83888f711f223c445488751a2220bc6d480a301aa07c40fd8ef7002200fc2a086010fca219c13380b100b20012001c001002e004c2918002802f04dc000800901aa00f428980aa802b002400588f71af6105a009c009001e000435586b901da00f2008c001001200f405581fb0b36304a007c00100c22e9c000806100f611f2005c0010229002606b8001800237ac00480010ca6002c03f80bb001e10f456f400f802a01fc00480ed017613840648013009a0212005c1f1000100266268000800f021c04c40018026000400380e300761cb400a8363011e000400980e900761cb446f8bb700f6036409d8c86800f002c000c001000e0024009801c8013005400980bd1bc9000600780090002004c39488e91712445400880168003006c004800f00261ca44748b89000e000488a802100221ca44738b6b11c22d54009801506c6288c4e089d9004a285a00bc0790e52239c68888e116aa00541b180171b323394372814f0045005e39488e116aa004c00a8363139e290403c891f002e41c2012c0791b323394061802880370fdc00d80098012003c03d81711a4a0f62011d09101a50026000800700f6010400780130e5223a45c4911511ce344428180130046319c00489ce8047065c52682bb13bd005e22580c68023004c39488e917124454012400f800e1ca4000800f0046004400988e91712445446f8bb7002e009604490930049008e0088137002623a45c49115113623845aa8b8700460f748498b67218e045c0ce80a68047011450c401983ba0d72007c001005e003c00a4011802a004c0ad852303ba027c06d825d041a047c0788011010e14b4444815501f500060038019228200041e88022800342a40008628804700540098087017a03f4059818901c2450a00cc007002a00b40158181002a001c015872900f223845aa8b2b06c60fdc05e8019004e2ebc48f907104f2008a015c35d01b609740b98207005602f405f83f2805b01ec016811c804f28fc4928f291dce2c8c6d483e9004e0d02016c3f7003601ea015c6cb031d009e4ee8013138a1ca446f8aa311ce22dc8d489851b4a190c302836d01ce18e200fc0bf06f20ddc09790768037004c39488e91712024200cc015017a00e2003c0070032038c00980e9003603d465088eb0f2223a444d834501fe05bc0b383dd16ce431c1a1876708160b1438981c28037001c00c80e30e4e237c00a8087019e057401a4019800e002e09b801301d21c9c46f8bb70a46019c06c40078026012439388e116aa006487c8381000e005409380150032012439388e11162006c51e800b1481006e0288019800e004c024868d003e0064034801b1479007e00380130092005400f811f004e3fac1c0835d02460282013c007003e004c024818d004e005401b8133012603941c082be803f0054013800f810e0d7412e88891b3e0dd43c08112800f012439388e116aa229c46f8217000e1ce4007801f0b361202007c0490e4e23845aa8007006643e2003c00f0026012439388e1000e0074453808d11be2edc346802b005a005c7f58089009500ae00a802706ba01dc15c400f804e012439388e116aa00541fb82330056003c02740518e4e23845aa804f8b4a1ce2007c01511a604b2003c21700921c9c4708b55009e003c39c800700e2166c231400780921c9c4708b550e7243e445388b1000d003e009804f003a085c01380490e4e2384453808d0c6e1a3403d8019001e28f2027c01500920fdc119802b00f5012609b85230091012e1cd80248093004c39388e111be2d545db80af1b5500ce39c88a71162085c003c14f15e208e40a090d31a6617f413a90790506037c43280070362096a018c0fd170202b2016c019125d00a60a780d2804f00a4009802d004e0fdc01480131bca2d645c388e1114e20cc02f4027802600a439388e111d223ac5c388a716aa226c3c88833004e04dc03d8032804f0634013402d831a2d6447088e911d62e1c4538b5511361e44419802782ca004c0ba819f218e08bc5cd83dd022d007e5788739005a1f9a00cc59b002a0d8c393802b0f123424470839d0736009c5958b55108e007c3a384cf00b60abc43687d70c2610c400c40298062004c037872911c223a444d8b5500520514627801302ea3b041ed80930ece067c38585f8806300a4018803387ee012c393402b8e4e23845aa859b00561d1a018c015005208cc01883b900f500ae2cd801506c61c9c3c48d0911c209e401384cf005500c600a802904660fdc10b801306c605d4032872911c223a44538b551712226c41980930dba2d9c66c8c230d7e36a41a0804f018e1e640248598805b16842cf861f014a037c0d987ae805300a429181828053) (q (ReplayFast.packedGroup 3 0x403540038002000c00383ea8007003c00080090006046c0038109058e0034002807b02b6148c06d825d015608341f981c104ca3d3a003c00b0012000400683f7010e004405b80130bae001c055859b020e21d44408c87012e011c56480a0800f00040098011016e00345ba83d1000d004e007800100220034002812d0d96090c5bd801e80230034043800502b6148c07b81030245003600080811cf60004040807b053100160008009007a035400b800d0002005c29180b70bae0f9400080050a4602dc00b80d50006046c04380cb012e010c077832f08ea2dd405c83d10061003615980aa800b00040058009007a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473860 : (runProg 6 (evenMask 217) (s2473860,get4 s2473860 0) p2473860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h56 h58 h59 h61 h63 h64 h91 h100 h105 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473860 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z913 27),Z4061,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1595,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z302 71),Z3719,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),Z1784,Z2682⟩,⟨⟨Z527,Z3896,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R u105 Z2307 105),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3575,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z4096,Z963,Z963⟩,Z1634,(R Z2565 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3767,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1860,Z2736⟩,⟨⟨Z579,(R Z3915 u100 100),Z579,Z579⟩,(R u27 Z1376 27),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u57 Z2927 57)⟩,⟨⟨Z760,Z3996,Z760,Z760⟩,Z1500,Z2339,Z3376⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1000,Z4118,Z1000,Z1000⟩,(R u105 (R u65 Z1681 65) 105),(R Z2618 u59 59)⟩,⟨⟨Z428,Z3816,Z428,Z428⟩,Z1174,(R u6 Z1912 6),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z641 6),Z3935,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1392,(R (R Z2142 u41 41) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R Z2378 u112 112),Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3658,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4150,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,(R u56 Z2654 56)⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u70 Z676 70),(R Z3956 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),Z2252,(R Z3210 u122 122)⟩,⟨⟨Z878,Z4039,Z878,Z878⟩,(R u63 (R u27 Z1547 27) 63),Z2419,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4080,Z928,Z928⟩,(R Z1611 u64 64),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z310 71),Z3733,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),(R Z1796 u100 100),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R Z550 u44 44),Z3901,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1327 27),(R u71 Z2003 71),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R u105 Z2315 105),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,(R Z4102 u100 100),Z975,Z975⟩,Z1638,Z2583⟩,⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R Z1878 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z606 u5 5),Z3919,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u27 Z1380 27),(R u121 (R u105 Z2100 105) 121),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u112 112),Z4002,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1508,(R u48 Z2343 48),Z3384⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨Z1004,Z4125,Z1004,Z1004⟩,Z1696,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,Z1184,(R u6 Z1920 6),Z2784⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,(R u105 Z2150 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z849,Z4023,Z849,Z849⟩,Z1528,(R u48 Z2383 48),Z3434⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3666,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R u56 Z2658 56)⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,Z1275,(R u7 Z1962 7),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,(R Z1450 u61 61),(R (R Z2270 u100 100) u112 112),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z886,Z4045,Z886,Z886⟩,(R u63 (R u27 Z1553 27) 63),(R u48 Z2437 48),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u91 91),Z4085,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1621,Z2545⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1812,Z2707⟩,⟨⟨Z557,Z3905,Z557,Z557⟩,(R u27 Z1336 27),(R u48 Z2016 48),(R u56 Z2866 56)⟩,⟨⟨Z735,Z3988,Z735,Z735⟩,Z1490,(R u48 Z2330 48),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3598,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,(R Z4107 u100 100),Z981,Z981⟩,(R u1 Z1647 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1884,(R u56 Z2756 56)⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R u27 Z1384 27),(R u121 (R u105 Z2107 105) 121),Z3095⟩,⟨⟨(R u1 Z798 1),Z4006,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2354,Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3642,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4130,Z1035,Z1035⟩,Z1705,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z450,Z3832,Z450,Z450⟩,(R Z1212 u120 120),(R u6 Z1925 6),Z2788⟩,⟨⟨Z656,Z3946,Z656,Z656⟩,Z1416,Z2170,Z3199⟩,⟨⟨Z860,Z4029,Z860,Z860⟩,Z1534,(R u48 Z2389 48),Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),Z1751,Z2662⟩,⟨⟨(R u27 Z490 27),Z3873,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1286,(R u7 Z1971 7),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z695 7),Z3966,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2278,Z3303⟩,⟨⟨Z895,(R Z4051 u100 100),Z895,Z895⟩,(R (R Z1583 u91 91) u127 127),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4091,Z952,Z952⟩,Z1627,Z2553⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3761,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),(R Z1824 u44 44),(R Z2725 u61 61)⟩,⟨⟨Z574,Z3911,Z574,Z574⟩,(R (R u27 Z1346 27) u59 59),(R u56 Z2023 56),(R u56 Z2882 56)⟩,⟨⟨Z751,(R Z3992 u100 100),Z751,Z751⟩,Z1494,Z2334,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z4113,Z990,Z990⟩,(R u65 Z1670 65),Z2610⟩,⟨⟨Z421,Z3801,Z421,Z421⟩,Z1163,Z1895,(R u56 Z2764 56)⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,Z2135,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4012,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2372,Z3415⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3652,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4137,Z1043,Z1043⟩,Z1716,Z2650⟩,⟨⟨Z460,Z3839,Z460,Z460⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R Z2801 u120 120)⟩,⟨⟨(R u70 Z668 70),Z3952,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,(R u27 Z1540 27),(R u63 Z2396 63),Z3454⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1763,(R u56 Z2666 56)⟩,⟨⟨Z507,Z3877,Z507,Z507⟩,(R Z1294 u58 58),(R u7 Z1977 7),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2300 u61 61),Z3317⟩,⟨⟨(R u27 Z900 27),Z4056,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1588,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z916 27),Z4077,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1608,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z303 71),Z3721,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),Z1786,Z2688⟩,⟨⟨Z528,Z3897,Z528,Z528⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R u105 Z2309 105),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3577,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z4097,Z972,Z972⟩,Z1635,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3773,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z1866,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z580,(R Z3916 u100 100),Z580,Z580⟩,(R u27 Z1377 27),(R u121 (R u105 Z2093 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,Z1502,(R u48 Z2340 48),Z3378⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨Z1001,Z4120,Z1001,Z1001⟩,(R u105 (R u65 Z1684 65) 105),(R Z2619 u59 59)⟩,⟨⟨Z431,Z3823,Z431,Z431⟩,(R u56 Z1176 56),(R u6 Z1914 6),Z2770⟩,⟨⟨(R u6 Z642 6),Z3936,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1393,(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4020 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R Z2379 u112 112),Z3427⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3660,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4151,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1741 u100 100),Z2655⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1951 70),(R u56 Z2807 56)⟩,⟨⟨(R u70 Z677 70),Z3957,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,Z2253,(R u63 Z3231 63)⟩,⟨⟨Z880,Z4041,Z880,Z880⟩,(R u63 Z1549 63),Z2421,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4081,Z931,Z931⟩,(R Z1612 u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1800,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R Z551 u44 44),Z3902,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1328 27),(R u71 Z2004 71),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R u105 Z2320 105),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,(R Z4103 u100 100),Z976,Z976⟩,Z1639,Z2586⟩,⟨⟨(R u1 Z376 1),Z3780,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z1880,Z2753⟩,⟨⟨Z609,Z3920,Z609,Z609⟩,(R u27 Z1381 27),(R u121 (R u105 Z2102 105) 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z791 u112 112),Z4003,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1509,(R u48 Z2345 48),Z3385⟩⟩,⟨⟨⟨Z188,Z3633,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4126,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,Z1191,(R u6 Z1921 6),Z2785⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2158,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z854,Z4025,Z854,Z854⟩,Z1531,(R u48 Z2384 48),Z3436⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3668,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z4159,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,(R u56 Z2659 56)⟩,⟨⟨(R u27 Z480 27),Z3864,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1277,(R u7 Z1965 7),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z688 7),Z3961,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R (R Z2271 u100 100) u112 112),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z889,Z4046,Z889,Z889⟩,Z1562,(R u48 Z2439 48),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u91 91),Z4087,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1622,Z2547⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,(R u7 Z1118 7),(R Z1820 u44 44),Z2713⟩,⟨⟨Z564,Z3906,Z564,Z564⟩,(R u27 Z1339 27),(R u56 Z2017 56),(R u56 Z2869 56)⟩,⟨⟨Z739,Z3989,Z739,Z739⟩,Z1491,(R u48 Z2331 48),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3599,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4108 u100 100),Z982,Z982⟩,(R u1 Z1650 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),Z1886,(R u56 Z2757 56)⟩,⟨⟨Z622,Z3926,Z622,Z622⟩,(R u27 Z1385 27),(R u121 (R u105 Z2109 105) 121),Z3096⟩,⟨⟨(R u1 Z800 1),Z4009,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,Z2361,Z3410⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3644,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4133,Z1037,Z1037⟩,Z1707,Z2647⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,(R Z1213 u120 120),Z1926,Z2796⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3200⟩,⟨⟨Z863,Z4030,Z863,Z863⟩,(R u27 Z1535 27),(R u63 (R u48 Z2390 48) 63),Z3443⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1073 6),Z1752,Z2663⟩,⟨⟨(R u27 Z493 27),Z3874,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1291 u58 58),(R u7 Z1973 7),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2280,(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨⟨Z896,Z4052,Z896,Z896⟩,(R (R Z1585 u91 91) u127 127),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z953,Z4092,Z953,Z953⟩,Z1628,Z2560⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3762,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1126 7),(R Z1825 u44 44),(R Z2726 u61 61)⟩,⟨⟨Z575,Z3912,Z575,Z575⟩,(R (R u27 Z1347 27) u59 59),(R u56 (R u48 Z2025 48) 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3993,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1496,Z2335,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,Z4114,Z993,Z993⟩,(R u65 Z1673 65),Z2613⟩,⟨⟨Z424,Z3803,Z424,Z424⟩,Z1168,(R Z1900 u69 69),(R u56 Z2765 56)⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1389,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,Z2374,Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3653,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4138,Z1045,Z1045⟩,Z1718,Z2651⟩,⟨⟨Z463,Z3840,Z463,Z463⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3953,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u105 Z2198 105),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z873,(R Z4036 u100 100),Z873,Z873⟩,(R u63 (R u27 Z1541 27) 63),(R u63 Z2398 63),Z3469⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3715,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1768,Z2667⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,(R Z1295 u58 58),(R u7 Z1978 7),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z704 7),Z3973,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R (R Z2301 u41 41) u61 61),Z3318⟩,⟨⟨Z902,Z4057,Z902,Z902⟩,Z1589,(R u57 Z2490 57),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R Z4078 u100 100),Z921,Z921⟩,(R Z1609 u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z308 71),Z3722,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z1789,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2311,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3578,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z4099,Z973,Z973⟩,Z1636,Z2579⟩,⟨⟨Z368,Z3775,Z368,Z368⟩,(R u71 Z1142 71),(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3917,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1378 27),(R u121 (R u105 Z2096 105) 121),Z3052⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,Z1505,(R u48 Z2341 48),Z3380⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨Z1002,Z4121,Z1002,Z1002⟩,Z1693,Z2627⟩,⟨⟨Z433,Z3826,Z433,Z433⟩,(R u56 Z1178 56),(R u6 Z1915 6),Z2771⟩,⟨⟨(R u6 Z644 6),Z3939,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,(R u105 Z2145 105),Z3178⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,Z1525,(R Z2381 u112 112),Z3432⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3661,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4153,Z1057,Z1057⟩,(R Z1742 u100 100),Z2656⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u57 Z1234 57),Z1952,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u70 Z679 70),Z3958,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,Z2259,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z882,Z4042,Z882,Z882⟩,(R u63 Z1550 63),(R (R Z2432 u112 112) u127 127),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4083,Z937,Z937⟩,(R Z1613 u64 64),Z2511⟩,⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1803,Z2700⟩,⟨⟨(R Z552 u44 44),Z3903,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1333 27),Z2005,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R Z2326 u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,(R Z4104 u100 100),Z977,Z977⟩,Z1640,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3782,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),Z1881,(R u56 Z2754 56)⟩,⟨⟨Z612,Z3921,Z612,Z612⟩,(R u27 Z1382 27),(R u121 (R u105 Z2104 105) 121),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,Z1510,Z2346,Z3386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3635,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1027 u5 5),Z4127,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,(R Z2643 u113 113)⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,Z1194,(R u6 Z1923 6),Z2786⟩,⟨⟨(R u6 Z651 6),Z3944,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,Z2161,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z856,Z4026,Z856,Z856⟩,Z1532,(R u63 (R u48 Z2385 48) 63),Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3670,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4160,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,(R u56 Z2660 56)⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,Z1280,(R u7 Z1967 7),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z691 7),Z3962,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),(R (R Z2274 u100 100) u112 112),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z892,Z4049,Z892,Z892⟩,Z1563,(R u48 Z2444 48),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u91 91),Z4088,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1623,Z2548⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3759,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R Z1821 u44 44),(R Z2721 u61 61)⟩,⟨⟨Z566,Z3907,Z566,Z566⟩,(R (R u27 Z1344 27) u59 59),(R u56 (R u48 Z2019 48) 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3990,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1492,(R u48 Z2332 48),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3602,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z4110 u100 100),Z984,Z984⟩,(R u1 Z1656 1),(R Z2593 u122 122)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3787,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1156 71),Z1890,Z2758⟩,⟨⟨Z625,Z3927,Z625,Z625⟩,Z1386,(R u105 Z2112 105),Z3097⟩,⟨⟨(R u1 Z802 1),Z4010,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2363,Z3412⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3645,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4134,Z1039,Z1039⟩,Z1710,(R u56 Z2648 56)⟩,⟨⟨Z457,Z3835,Z457,Z457⟩,(R Z1215 u120 120),(R u70 Z1938 70),Z2797⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3204⟩,⟨⟨Z866,Z4032,Z866,Z866⟩,(R u63 Z1538 63),(R u63 (R u48 Z2392 48) 63),Z3445⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1074 6),Z1754,(R u56 Z2664 56)⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,(R Z1292 u58 58),(R u7 Z1974 7),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z700 7),Z3968,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,(R (R Z2297 u41 41) u61 61),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨⟨Z897,Z4053,Z897,Z897⟩,(R (R Z1586 u91 91) u127 127),(R (R u48 Z2459 48) u64 64),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z4093,Z954,Z954⟩,Z1629,(R Z2562 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3763,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),Z1852,Z2729⟩,⟨⟨Z577,Z3913,Z577,Z577⟩,(R (R u27 Z1348 27) u59 59),(R u56 (R u48 Z2028 48) 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u48 Z755 48),Z3994,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1497,Z2336,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,Z4116,Z995,Z995⟩,(R u105 (R u65 Z1675 65) 105),(R Z2615 u59 59)⟩,⟨⟨Z425,Z3805,Z425,Z425⟩,(R u56 Z1170 56),(R Z1901 u69 69),(R u56 Z2766 56)⟩,⟨⟨(R u6 Z635 6),Z3933,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4016,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R Z2376 u112 112),Z3422⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3654,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4147,Z1048,Z1048⟩,Z1725,(R u56 Z2652 56)⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3954,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u91 91),Z2201,(R Z3208 u125 125)⟩,⟨⟨Z875,Z4037,Z875,Z875⟩,(R u63 Z1543 63),(R u63 Z2399 63),Z3470⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3716,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),Z1769,Z2675⟩,⟨⟨(R Z524 u91 91),Z3879,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1306,(R u71 Z1991 71),Z2844⟩,⟨⟨(R u7 Z706 7),Z3974,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),Z3319⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,Z1590,(R u57 Z2493 57),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4079,Z925,Z925⟩,(R Z1610 u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z309 71),Z3724,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),(R Z1794 u100 100),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z533,Z3900,Z533,Z533⟩,(R Z1321 u122 122),(R u71 Z2002 71),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,(R u105 Z2313 105),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3579,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z974,Z4100,Z974,Z974⟩,Z1637,Z2580⟩,⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3918,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1379 27),(R u121 (R u105 Z2098 105) 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z787 u112 112),Z4001,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1506,(R u48 Z2342 48),Z3382⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨Z1003,Z4123,Z1003,Z1003⟩,Z1695,Z2630⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,(R u56 Z1181 56),(R u6 Z1918 6),Z2778⟩,⟨⟨(R u6 Z647 6),Z3940,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u105 Z2147 105),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,Z4022,Z847,Z847⟩,Z1526,Z2382,Z3433⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3663,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z4155,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1743 u100 100),Z2657⟩,⟨⟨(R u27 Z477 27),Z3862,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1269,Z1958,(R u56 Z2810 56)⟩,⟨⟨Z682,Z3959,Z682,Z682⟩,Z1431,Z2265,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z884,Z4043,Z884,Z884⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2433 u112 112) u127 127),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u91 91),Z4084,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1620,Z2541⟩,⟨⟨(R u71 Z313 71),Z3742,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1805,Z2703⟩,⟨⟨(R Z553 u44 44),Z3904,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1334 27),Z2011,(R u56 Z2865 56)⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2329,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3596,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,(R Z4106 u100 100),Z978,Z978⟩,(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z391 u41 41),Z3783,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1152 71),Z1883,(R u56 Z2755 56)⟩,⟨⟨Z616,Z3922,Z616,Z616⟩,(R u27 Z1383 27),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2348,Z3388⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3639,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1704,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z443,Z3831,Z443,Z443⟩,Z1200,(R u6 Z1924 6),Z2787⟩,⟨⟨(R u6 Z653 6),Z3945,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R Z2169 u122 122),Z3198⟩,⟨⟨Z858,Z4027,Z858,Z858⟩,Z1533,(R u63 (R u48 Z2388 48) 63),Z3439⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3675,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2661⟩,⟨⟨(R u27 Z484 27),Z3868,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1283,(R u7 Z1968 7),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R u7 Z694 7),Z3965,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2276,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z894,Z4050,Z894,Z894⟩,(R (R Z1582 u91 91) u127 127),(R u48 Z2450 48),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R Z4090 u100 100),Z951,Z951⟩,Z1626,Z2551⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3760,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R Z1823 u44 44),(R Z2722 u61 61)⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,(R (R u27 Z1345 27) u59 59),(R u48 Z2022 48),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u48 Z749 48),(R Z3991 u100 100),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1493,(R u48 Z2333 48),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4111 u100 100),Z986,Z986⟩,(R u1 Z1659 1),Z2594⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3789,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1158,Z1892,Z2760⟩,⟨⟨(R Z627 u69 69),Z3928,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,Z2117,Z3098⟩,⟨⟨(R u1 Z804 1),Z4011,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2365,Z3413⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,Z4135,Z1041,Z1041⟩,Z1715,Z2649⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1940 70),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z868,Z4034,Z868,Z868⟩,(R u27 Z1539 27),(R u63 Z2394 63),Z3446⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3712,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1076 6),Z1760,(R u56 Z2665 56)⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,(R Z1293 u58 58),(R u7 Z1976 7),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,Z1587,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3510⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨Z955,Z4095,Z955,Z955⟩,Z1633,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3764,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),Z1857,Z2730⟩,⟨⟨Z578,Z3914,Z578,Z578⟩,Z1375,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u48 Z758 48),Z3995,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1499,Z2337,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4117,Z998,Z998⟩,(R u65 Z1679 65),(R Z2616 u59 59)⟩,⟨⟨Z427,Z3806,Z427,Z427⟩,(R u56 Z1172 56),Z1905,(R u56 Z2767 56)⟩,⟨⟨(R u6 Z638 6),Z3934,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R Z2377 u112 112),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3656,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4148,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,(R u56 Z2653 56)⟩,⟨⟨Z468,Z3858,Z468,Z468⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1949 70),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z674 70),(R Z3955 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),(R Z2221 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z876,Z4038,Z876,Z876⟩,(R u63 Z1544 63),(R u63 Z2401 63),Z3471⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3718,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),Z1772,Z2677⟩,⟨⟨(R Z526 u91 91),Z3881,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2845⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z3320⟩,⟨⟨(R u27 Z907 27),Z4060,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1593,(R u57 Z2496 57),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473860 ok2473860)
