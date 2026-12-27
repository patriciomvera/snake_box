import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754468831420) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 12544200348022960848916)) (node (node (lf 253959) (lf 3244315) (lf 253959) (lf 253959)) (node (lf 792726454291169416) (lf 102265856147496) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557171377) (lf 999920078253867162)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 15705210964) (lf 62126769446959) (lf 62126769446959)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 981886983952621714) (lf 3391869) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 15906611405) (lf 68727060930637))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 10200743953) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 1540282755446358038)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (node (lf 434227) (lf 14630649946) (lf 434227) (lf 434227)) (lf 114912455614661) (lf 15369535652)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 16040730831) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 119311441764553)) (node (node (lf 5570256915) (lf 3424567) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 1135028616360984732)) (node (node (lf 88520954929289) (lf 3195235) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 8121016421)) (node (node (lf 6375858207) (lf 786437) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 101553901350691461298487312) (lf 62129856946257))) (node (node (node (lf 368669) (lf 3178773) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 105565935583390) (lf 52233044189211)) (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 138551351017536) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 7315497035) (lf 8121098281)) (node (node (lf 53328528777241) (lf 10200743943) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 14430150867) (lf 17181909176)))) (node (node (node (node (lf 286739) (lf 901214) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 15301640199) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 121510599237829)) (node (node (lf 9961593105864873607174) (lf 3244321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 1810525)) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 119861129461846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393151171) (lf 1876069)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 5436465223) (lf 13429734148748914294828))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 119311441748167)) (node (node (lf 1187977) (lf 3260715) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 105181121517887267174711324)) (node (node (lf 963857191810515078) (lf 3277149) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 15435874400) (lf 483379) (lf 483379)) (lf 119310502125705) (lf 7449927751)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 14966972615) (lf 7584211023))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912548903) (lf 15301640209) (lf 6912548903) (lf 6912548903)) (lf 4362592287) (lf 119311441666201)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 6510338139)) (node (node (lf 88520954912905) (lf 3424613) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 16913350780) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 7584145481)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 114912656949392) (lf 7584194609))) (node (node (node (lf 1417361) (lf 3162391) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 109961363914776) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 12765570287955624935450)) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 13422559304) (lf 11879702695) (lf 11879702695)) (lf 8412670172896167501956) (lf 122610177917086)) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 6241755205) (lf 131407546245323)) (node (node (lf 87046200935750735069642768) (lf 12080021511) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221082) (lf 14698602707) (lf 140754200232120)))) (node (node (node (node (lf 1204357) (lf 7382745150) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1916935) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 990910679573217476)) (node (node (lf 1302663) (lf 3457315) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 15705227350) (lf 97318524526761) (lf 97318524526761)) (lf 7896134315035445444742) (lf 59930162520101)) (node (node (lf 6241394717) (lf 1105925) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 6375989323) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 12885426193) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 122609976631495)) (node (node (lf 1204243) (lf 3375413) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 136351522422836) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 10330428900450345598996) (lf 3342687) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 16912449632) (lf 3959840787) (lf 3959840787)) (lf 972891882211819716) (lf 131407143297191)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 1712209) (lf 13503521126143398363182))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 1916945) (lf 96218610196643) (lf 96218610196643)) (lf 516155) (lf 136903762026649)) (node (node (lf 14161207443) (lf 3178813) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 6510338127)) (node (node (lf 119309428007061) (lf 3309933) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608667668) (lf 129207314800843) (lf 6912811049)) (node (node (lf 12819095703) (lf 917509) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 5704933443) (lf 679987))) (node (node (node (lf 1679493) (lf 3375385) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 10201333784) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568160) (lf 122610379350171)) (node (node (lf 117108257235091) (lf 3342663) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 13422690376) (lf 12819226795) (lf 12819226795)) (lf 47834057990211) (lf 53332555735073)) (node (node (lf 120407060603027) (lf 3424633) (lf 120407060603027) (lf 120407060603027)) (lf 3422871575) (lf 13758980293) (lf 130857723322570)) (node (node (lf 106113677893785) (lf 12885426183) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 14698569875) (lf 208915598639164)))) (node (node (node (node (lf 1335431) (lf 141304157634752) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 16643981319) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 990910679573102740)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 14630518874) (lf 797232803100295312) (lf 797232803100295312)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 7449862223) (lf 1135037413930598604))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 14227767313) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 999917878962176150)) (node (node (lf 5570207763) (lf 3506485) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 1135028616763703500)) (node (node (lf 88520954929301) (lf 3473761) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (lf 972891882211819656) (lf 15503769766)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 53331750395977) (lf 131407344877742))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 16643981329) (lf 783718705347707014) (lf 783718705347707014)) (lf 516127) (lf 1117012018962530456)) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 6376087583)) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 1053962173263995074) (lf 8121000009)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 5839151123) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168319113) (lf 10201464856) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744829) (lf 122610245066955)) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (lf 98531217785703672605851654) (lf 1585320401457250336)) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103820822) (lf 14832771277) (lf 130857655943338)) (node (node (lf 864779649611399312) (lf 14227767303) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723839311931) (lf 46734814781461) (lf 141304224653501))))) (node (node (node (node (node (lf 548869) (lf 140754468700348) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 1531274456545656852)) (node (node (lf 385031) (lf 3277083) (lf 385031) (lf 385031)) (node (lf 828755251310133384) (lf 105564391079976) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728441) (lf 999920078253801626)) (node (node (lf 7822122132367603810436) (lf 3260753) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 14227996756) (lf 35737416605737) (lf 35737416605737)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 8707854109071898132676) (lf 68727060930605))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 10201735192) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 1540278906820018198)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 68725718556749)) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 13893198023) (lf 1135037413527748780))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 136903762043093)) (node (node (lf 82814444134824463330082835) (lf 3473719) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 1826911)) (node (node (lf 119307817394327) (lf 3260771) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 6913040457)) (node (node (lf 10805829787) (lf 1089632) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 114912858317001) (lf 7584211025))) (node (node (node (lf 630813) (lf 3195157) (lf 630813) (lf 630813)) (node (lf 2751782949) (lf 98966247473176) (lf 2751782949) (lf 2751782949)) (lf 105565935485086) (lf 51133398278171)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3359091) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 5436448837) (lf 7583899689)) (node (node (lf 53330676293661) (lf 10201653272) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 14698586323) (lf 140754200232120)))) (node (node (node (node (lf 548883) (lf 901182) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 121510599237781)) (node (node (lf 1302673) (lf 3277089) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 119858042454056) (lf 32438613270563) (lf 32438613270563)) (lf 141300197695665) (lf 53332555817045)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 14362083414) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 6778806341)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 4362543145) (lf 6376005711) (lf 139104127639781))) (node (node (node (lf 303109) (lf 3260675) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 122610110881991)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 126455917625396) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 1917024) (lf 417827) (lf 417827)) (lf 114912455598217) (lf 61029808365639)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 16040714439) (lf 7584210991))) (node (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912532515) (lf 15302008932) (lf 6912532515) (lf 6912532515)) (lf 532543) (lf 136903762043033)) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 3457381) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782356) (lf 16643981424) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 7584145449)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 1728595) (lf 13577312605488510795824))) (node (node (node (lf 1679505) (lf 3211543) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 12765561280206010400794)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 125357748158536) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 122609909481630)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 4228325399) (lf 7315497029) (lf 131407546245291)) (node (node (lf 87046201075363972919820304) (lf 12080701492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855787295844155546) (lf 14430134467) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 7382745150) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1917063) (lf 12013854883) (lf 12013854883)) (lf 95507501207548606221221916) (lf 990910679573217428)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 15704850472) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 68725718605909)) (node (node (lf 5838675991) (lf 3539285) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 14362214486) (lf 106114751783085) (lf 106114751783085)) (lf 8486430125394151096454) (lf 7315693637)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 7449731147) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12886089792) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 118211661586583)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 139103053766813)) (node (node (lf 10330428896601853558792) (lf 3375457) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (lf 7969930299079227113608) (lf 15973802182)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 53331750412365) (lf 131407411994831))) (node (node (node (lf 7379382255801213173892) (lf 3162383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 1917073) (lf 127004935774371) (lf 127004935774371)) (lf 4228341807) (lf 136903761928345)) (node (node (lf 12013756563) (lf 3277117) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 6510338079)) (node (node (lf 119309428072601) (lf 3342701) (lf 119309428072601) (lf 119309428072601)) (lf 101716973740197) (lf 129207314768067) (lf 8121098341)) (node (node (lf 14966579351) (lf 1089648) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 5704933395) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 125354526933016) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 121510733439179)) (node (node (lf 99516339626131) (lf 3375433) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 1585320401457348688)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (lf 4228177943) (lf 14832738507) (lf 130857723322538)) (node (node (lf 725166411895472272) (lf 12886007872) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026805) (lf 8043744303020015894674) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 17249042624) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 16644104312) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 1761367)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 68725987057749)) (node (node (lf 87421443301523) (lf 3473751) (lf 87421443301523) (lf 87421443301523)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 14027448523) (lf 1135037413930598572))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 14228267092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 972895731106496662)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 945866985711370435) (lf 995415378645057692)) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 972891882211803272) (lf 130857387475110)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 62128917192781) (lf 131407344681134))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 16644186232) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691405487) (lf 1117012018962432152)) (node (node (lf 29138736029715) (lf 3408193) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 15705047104) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 7969822186296669536392) (lf 3408241) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 1679437) (lf 8120999977)) (node (node (lf 53328528793629) (lf 16912523388) (lf 53328528793629) (lf 53328528793629)) (lf 103916399648923) (lf 6107586627) (lf 25233924152))) (node (node (node (lf 253969) (lf 3522841) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 136349643374616) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744825) (lf 122610245066907)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 14227865684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217821735768159698950) (lf 1585320401323032608)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (lf 1396146674166186006) (lf 15906513101) (lf 1941613)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 1531274456545771588) (lf 141304224522429))))) (node (node (node (node (node (lf 155655) (lf 139104060407996) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 786439) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 119311307530437)) (node (node (lf 647175) (lf 3178785) (lf 647175) (lf 647175)) (node (lf 828759099802173576) (lf 109962437656616) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115557105825) (lf 990912328639266970)) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 1695823) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 1540282755446259734)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 963853893275631750) (lf 3440987) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 14966972619) (lf 1957999))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 786449) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 119311441764505)) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 15704997946) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 101715094462601) (lf 3309923) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286613) (lf 1917040) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 6913040425)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 114912791199888) (lf 7584210993))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288670247) (lf 102264782405656) (lf 3288670247) (lf 3288670247)) (lf 105015844126878) (lf 12765570287955625001034)) (node (node (lf 46732801155093) (lf 3178821) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 8412670170696942895236) (lf 122610177982670)) (node (node (lf 50031738707987) (lf 3391859) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 6241787981) (lf 8120770601)) (node (node (lf 53330676293657) (lf 11274616839) (lf 53330676293657) (lf 53330676293657)) (lf 102816351084699) (lf 14295916739) (lf 16711876792)))) (node (node (node (node (lf 548899) (lf 770110) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 119311307415701)) (node (node (lf 1433745) (lf 3293473) (lf 1433745) (lf 1433745)) (node (lf 1342097980676988962) (lf 11275075624) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197695649) (lf 53332555817037)) (node (node (lf 1677910035) (lf 3424597) (lf 1677910035) (lf 1677910035)) (node (lf 91882494649641645491191824) (lf 125358687682646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023044291) (lf 6778806309)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 4362543129) (lf 7449747535) (lf 130307900350669))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 122610110881943)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 15704948788) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 3162463) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 917600) (lf 417811) (lf 417811)) (lf 119310502109321) (lf 61029808365607)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 16040845519) (lf 7449927759))) (node (node (node (lf 79791760605864921497911300) (lf 3260685) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912598055) (lf 15435874321) (lf 6912598055) (lf 6912598055)) (lf 4362592303) (lf 136903762026697)) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 6510338135)) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 16912449648) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 8121016393)) (node (node (lf 12819095707) (lf 1916933) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 5839167571) (lf 811091))) (node (node (node (lf 1286277) (lf 3227927) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (lf 35738356228129) (lf 12765570287405265141786)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 126457259802696) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 3825524759) (lf 7315628109) (lf 130307900137643)) (node (node (lf 106113677910173) (lf 12482723847) (lf 106113677910173) (lf 106113677910173)) (lf 846779546229620890) (lf 14430134419) (lf 208915598770268)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 917511) (lf 12013887651) (lf 12013887651)) (lf 95509714830349899919622172) (lf 972894631594852500)) (node (node (lf 1695879) (lf 3227941) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 11275206696) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 68725718605901)) (node (node (lf 5838659603) (lf 3359063) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783081) (lf 136353804124246) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489772093574) (lf 7315693605)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 6375989319) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 122609976533143)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 10330428900450345598984) (lf 3408225) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12148170915) (lf 15705342052) (lf 12148170915) (lf 12148170915)) (lf 936859236700815496) (lf 15973802150)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 53331750412361) (lf 131407411994799))) (node (node (node (lf 7379454313395251101828) (lf 3211535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 917521) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 1117012018962530504)) (node (node (lf 14161240211) (lf 3309885) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 12885688384) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 6376087639)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973740181) (lf 981897982156300482) (lf 7584129097)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 6107619411) (lf 1728691))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 126454038577176) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 121510733439131)) (node (node (lf 117108525670547) (lf 3408201) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 1585320401457348640)) (node (node (lf 102815008776339) (lf 3473785) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666500304918) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 864779649745649808) (lf 13422362631) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 1744981) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 17249009856) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 52232641470535)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 105565196386356) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (node (lf 864788446778294416) (lf 126458467762266) (lf 864788446778294416) (lf 864788446778294416)) (lf 5436416071) (lf 15839568068)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 14027448519) (lf 1067481769849749676))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 999917878962077846)) (node (node (lf 3422740499) (lf 3359031) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 1135028616763703452)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 837768498751226002) (lf 15705358438) (lf 837768498751226002) (lf 837768498751226002)) (lf 1663051) (lf 130857387475110)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 62128917192777) (lf 131407076245678))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 1117012018828214424)) (node (node (lf 46730922074131) (lf 3440961) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 12885819456) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 5436448843) (lf 6778593321)) (node (node (lf 53328528793625) (lf 1187847) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 6107586579) (lf 141303956054201))) (node (node (node (lf 385041) (lf 3162395) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 120410684874907)) (node (node (lf 117110136316053) (lf 3260747) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103722518) (lf 14832738501) (lf 68727060930661)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 1531274456545771540) (lf 139104127525053))))) (node (node (node (node (node (lf 548871) (lf 7449862207) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 1106016) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 121510330785941)) (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 828759099802157192) (lf 116559507521576) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197728433) (lf 999919527894007962)) (node (node (lf 7822230220957683957892) (lf 3277139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 13060754226330580041762)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 5436465227) (lf 68726792429613))) (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 12617996332616565440534)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 12080382004) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 105180088500219139439820828)) (node (node (lf 963857191877664902) (lf 3178845) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187603) (lf 15301640288) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 1892455)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 16040714443) (lf 7584211047))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 1187936) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 136903762043081)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 12483166266) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 3391845) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 16644915320) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 8121098343)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 114912791167120) (lf 62129856716849))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 105563317338136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 12765570287955625000986)) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 122610177982622)) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 7315529805) (lf 13282196221107966115880)) (node (node (lf 87045020344130017658339344) (lf 11275395112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844221098) (lf 14295916691) (lf 140754200232120)))) (node (node (node (node (lf 9518817198302440767492) (lf 7382745150) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 15436144742) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 121510330671253)) (node (node (lf 1695889) (lf 3326241) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 68725987057755)) (node (node (lf 2080579607) (lf 3473749) (lf 2080579607) (lf 2080579607)) (node (lf 91882494649641645356941328) (lf 126458199326806) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 4093911069) (lf 57349) (lf 4093911069) (lf 4093911069)) (lf 8120705081) (lf 5302214727) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 119311441649815)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 12080513076) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 31338296188951) (lf 3318163) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840803) (lf 16643981408) (lf 3959840803) (lf 3959840803)) (lf 119311039013001) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 136902151184565) (lf 8781650092566125297862) (lf 7449927727))) (node (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592287) (lf 119311307448473)) (node (node (lf 12013723795) (lf 3522875) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 119307280490633) (lf 3178857) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 8121016361)) (node (node (lf 14966579355) (lf 1917061) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 6107603027) (lf 811059))) (node (node (node (lf 1417349) (lf 3277079) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 119856968712216) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 122610379350219)) (node (node (lf 99516071190675) (lf 3227975) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 15705112648) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 4228276247) (lf 14027432139) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 12483354682) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 14698569923) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 17249042680) (lf 1204359) (lf 1204359)) (node (lf 801734203301724323) (lf 1106032) (lf 801734203301724323) (lf 801734203301724323)) (lf 95509714816837451367415836) (lf 990909030104334484)) (node (node (lf 1433759) (lf 3309861) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 68725718605853)) (node (node (lf 5838725143) (lf 3408215) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 6778560549)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 7449731143) (lf 139104127590573))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 999917878962176198)) (node (node (lf 3422724115) (lf 3473717) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 139103053717661)) (node (node (lf 10330428900450345582600) (lf 3440993) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170899) (lf 15301738596) (lf 12148170899) (lf 12148170899)) (lf 972888033719779464) (lf 130857387475110)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 62128917192783) (lf 131407344877774))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 1187952) (lf 127005338427555) (lf 127005338427555)) (lf 516143) (lf 977398781112287384)) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 7969714099905612644488) (lf 3309935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 1053955576194228418) (lf 7584129065)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 5839151171) (lf 1720498))) (node (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 15704719384) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 117110136283283) (lf 3424585) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (lf 98530627489893313900199942) (lf 12986944728738600452128)) (node (node (lf 120407194820755) (lf 3506553) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820838) (lf 14027432133) (lf 129758144315562)) (node (node (lf 864779649745617040) (lf 13422878792) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738222026781) (lf 51132995624981) (lf 141304224653533)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 1540282755446358086)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 15705260122) (lf 1466419) (lf 1466419)) (lf 12101424440460528091144) (lf 15839568036)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 14966989007) (lf 1135037413930401964))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 14362484822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 999917328870719638)) (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 12483035194) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 1135028616763637916)) (node (node (lf 119307280507029) (lf 3539297) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 15435956326) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 7584145509)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 101553901283135817486237712) (lf 7584211053))) (node (node (node (lf 630789) (lf 3391763) (lf 630789) (lf 630789)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583406) (lf 1794139)) (node (node (lf 46732801122323) (lf 3506497) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 5167996997) (lf 8121098313)) (node (node (lf 53330676293663) (lf 1187975) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276715) (lf 102157552558725185994768402) (lf 17181909208))) (node (node (node (lf 647185) (lf 3195163) (lf 647185) (lf 647185)) (node (lf 828759099802173604) (lf 98967321215016) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744801) (lf 999920078253867210)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 15906480325) (lf 62129722662989)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 1531270608053633044) (lf 140754468831452))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f65b7890c997731ec4da4cb98a3e26c265bc5070e6532ae17a809c9933180c2de8c91921a1bec636c837126d319e3d487ab01110dc642a88da86db26e40db8c67135a0dc41b6489d90f220ec4bb87da90ff1b4437c858d8b1a202242ac983116520965fa85070e8e27221b8c05d132a00044c789c108ae11440b3887f104a2154636436d913a00a40138cab19320db41b8813710e621e441a883b116625dc6488bff805600a45ff4c99995622740858c9907020e543f089d4928f260c4a34cab836e32ac4e0805d132a00044c7880d10161b4436482e3192932d64d08cb387721f92655c89d021632aa658c137195f25dc656c93d10f132ae016802919320e441c38395134226944ea8815138227644e88cab136a1a6c301890b121a20d441b8935130a202c37d87c10fd932ae3218c1c993300b40148027026e21c44398879107e20d441d88bd121625dc64c4c6798ce26e2654c4dd0e41305e60b880d13921b0c283863c994f136430848d9917a263446c4ca5906e25c243ec97b10f9328e4b8897311b9319e1c6889d0052009c6338136994307542314c9f901a16644054c9d8d12326e1f8880298cf21e441d897710e620d44858871107e22f4085802d0052319c2258c99901a0ddc3ed86c30fa227542ff8be51369319e1b98c66992f0ccc1f44c6790ea20dc46e8c66992b02240b48855192725f443f4c6798ce11ca648c7db13a92276089889c991f19343f24c8d8d9a2032645c5530d09322630f85971011321e3d48808990b099c4d04c83884a0fa2640c35f0e4531ee016802918f531fe11b871e98fb137c03c4c7b8b9a17fa63cc3f90fe131de41c88a098eb1b842a8868698e7134c3084c718f2e01e244ec89d089606dc02e89950002263c228845702ce21f443f8821104a221442a81eb18db02243688c6c98df1a6c3014c6d90121ea44e84c6b87721f82630c87f12fa21aa61ec6c3101130ee4c18980913b26e461d89d5187a04bc085889c9817190c3f24bf78c861f8a5f8c02d00522fda44fc6430fbd227662e89a518c2268444e83770fa2227c4d683af0fca191c605489f805a00ac014802717e2099c44f8835121617fc4da8c69989a2f9244ec02b004e22f441f889d04ce319e40587c513a131961d787e098c7191c3ef4c6198ba26940168029076630743f08643138226d40f289ad102a27444ec869b0c06243441b89851016317e3df87ec98bb00ac0148321069a316e1bb8c59971222c261dc9b9187a04bc0858c3a98af1b244064c558d8618e261dcc3b18a72684628c76113a1312e371863e988326544c7880d101616646204c3b805a00a4625831f0fa20c8419489a5135231444e48c4f135a0eac20c8c3b132200941b08363046e08a407b89c5004614343ac8bf51361314662789ad075610643a089c5046e0d82627c1e513813136361880c98970ddc622cc45117931263d28734988f30bc1a44c45907e25b43ed4c438aa61a1a620c7af011130fe41e88ba987b0dcc1218c171836272261dc9b50bfe30e6616890a986f26c461ac75f13a130ce3a389d098630d34617c8b3185b20d4615c96f0fb530a62188078984f20ec4884c25902a1f8a611c34d1843244449e88b8983f260c4854c1d87661f9260dc73518331e944054c1793a230563d3880a98272644012823706c20cdc19a872109a2008a608c8a902d1303e34787f0981b2084451828c913325ac44c4c0b93621d8c4e84bff97fe1f82604c3cd119320fc4644c078646301601580290699300e2838bf49803137429d4bff875e0d344d24bfd8f1620025fdc64d0fbd23be4b588ee97f3022442a8825114a0a325fbc5cf0bfd2fd62f086410c752f465e888b297e710bc24d48a9910620b4454828c97e30c1c4e84bef8a0e1ce25f6c95511512fae19183ff06912fa60d486bf0ae616043bb4be78f021e0c0324bd78ae62f5a5f2c5e10c8618e25f1c7210e3e15fc2704bdf8b562f7a5f0c29f0ef12f7e17c809c97bb15d4160807897b715d43424bd98c42044c5384bd78aea1ffa5eac7d507b61a025e9c28f07d52f464c1896e979f29c40728aa6979b03642fe4bcb8bf62f2625e871c978f033c3eb4bc58bce1f5a5e1c0d906992f061f481d50d012efe0bd8680977b11741f44bbb8eaa2ba25dcc11306f12ede26385fa976b29c45d9c11301ca18842fe8bab975624525d8c5810ee12ebe41a88b306952eb606f85fc975720fc4844ba9907e245430f4b8d801e088c5c64ba78be217bc0114ba58d6201e25d1c429170d2e8619c833b00452e7e3b98779059a15d403c4b9d965a1d4c5934b9b965a2e663a38b28972f21545cac065104a21225c9c81f001d2e462a98776971f003c5c6c065103e25ec4234b8b92da2e264c688bc970f1e4c3c88078970b0ccc20c83e8970711444054b818efa2dfe20487ee96fb141c31b4b7b898e2ba25bcc4fd16ef153425d424d8e822c9a125c24b049a2dd60078089104625f442a4b73904a2dc642a808896df20dc4c24b6d89621dc25b5c38f15b92da62f585ed00452d9e129873896cb1f542f285e701fa008c5b1c22906c92d863a38adc96bf0e3c3ed4b5d846e1c825adcaab0e8e2aba5accaff0e8e2c0a5abc389071e2a725a9cb5316ab2ce45a0873f16952d4e5a98b330e8e2cda5a9c7410ea62cfa5a8c031018e066c0be808b00f1) (q (ReplayFast.packedGroup 6 0x18040008c1318a530de1058360982718040008c670c0230dc300800107020e3c4d68003133a013c6098c85850e08dc6424c13890e304c642c9d10ea62712634c75316ba271247cc96111f1319e1c489a498a70e4c4d040018c02000402f89a4986b1dec38e4b6584861cf2488c4eb0e79000600086010006267448887db12de20d44858c7b136a193c61b499188a23232488c003133a26e43248837936230d43004829983e25ba000c9110c02000c4ce810b132e264401287db12de25c441a88371216260449b800118f626d407e815b02b220a402a8b650c2a184c344857d034601e4119836907e210d43f889d890532444001899d021618043ed896f106a242c4b88837126e000463d89b501fa056c0278c528003000c085802d005200044c789b918d226d42ff85cb0c721b0c4068809037a046443689d11052215c6334c698006267408580fd0bc20564309863903b21a2436186f513813176164807892231804001899d0762314a481c44b1015228612187349077200c40086b3170d20b61da87e08c032754300882d18d120e63fc871e905b18044ea83810006267441c89ad102a27044ec89d1105a22844dc482d870220b241cc3810006267441689b90fca194c62e89b11382242c41a893513a216f441c86cd08da1be2416c0030b822672300c9d50c0220b44d28003133a240c4dc802b00520c841a688b9107624443ef8c5d8ca232ea481c003133a22ce32587de8c03275430089c118ba000c4ce88b3135a205448148b3905a2694001899d005600a464286510ca626d44d88c7b1166244441a883b126a22e44e883510b7a20e4366846b0df132163f28c5d905a2694001899d07760ef44d689a108963174405824304921e9439a89c8989f1b34620460193aa000c4ce89b90c9618043f248b3805a00ac01488b28c03000c4ce864b105a2694085802b00520eec4d68321069a22e441d8911138200b40148c4f17ca18e44da85cb0bd2180434589bc989f1b0c620c44b101930c64b98918905b000c4ce83b5105a1f824cac6cd125b2eac30f489d931a2452416c89d135a20b4001899d076a20544e0890393b22744450c6cd0fca194432989b5136231ec34d85bd121a31b4379489d905a112c41ccc8d138120b64dc8003133a20961da85c18c961f92001c1130005163635a880486e7178c3eb436d86661f5a001c00306da27541d0805f805600a41908c3080bb162c2c64003934a3344013802906da27541ca89b90216043c62789ad113a04dc0ec805f00ba26540168003131e1f6c4b78975106a20e448588a111f20dcc405880d0b3232e40f5888511162084416885311da24b44818c67188213ec36f85c117e2147c4da882513610dce015802708820dcc22889a90832125c24a82fd07563212668c36d13aa26944dc810b19a226b466989d9085e27041ca87db132200a4013802512de25d44bb8835107220ec48588f910f204dc65c880d088211444d489cd06660f9c14f8b690fad31be016802918dd3356199841906c1319e4ca898f18cd334e1b687eb102d32e60168029004e1b0c37786ed0d92180c4de89b50bd218e431f864109d632e2668c36d13aa313e1ca8029004e1f6c4bb883b10f2313c09b485d926220ce044883310b90db6089836c999f20442398cc58f8e1be264cc3ff079d32462de86f890ef0cd43eb436d93720db4097887718d30e043f0487790ee190c32389c1136a26c4634838d135931a60168029102a27644e8869b19312ffe64886029297242c47bc983126921de1c087e486db26e41b6887718d2190c4e089b511ee33145ff8997005a00ac01480250c061a2434d89d910061ffc1f8842f086610c43bd89a500f20d443ca85ff116e27143e6883912961c62459c8b312160d34660c7d10bfd23de32189b5138223dc4d6802d005233043018bff922220ec45c87e117fe0ebc19089a4998300ac01486890d36276440183f1085e107c4d289a906a20c8c65ac8b5079e20dc4664c6990ee1f7a47bc02d0052009c0f2813710e621d441a88371216237430184710d121a6c1f8880313b123d6257851290ef26e4085802d0052009c43b88f70c86191c4e089b51362112c4d6881513b223d44e848f790ee26e4085802d005231a44d688151382276447b89b50d36180c488883b11721f940158029075e26941b7834c91ef27444e0802d004e17845f2863b0d8613ac65a89b10b7a147c47b8837126e1bcc3448611095e2644012845113522e843eb4cb58bc218ec2838cb5139131a622588779372042c0168029004e21dc4d68815138227644e88c690c86191c4da89b111eb1a6c2de8603121620d447a89350a3e1bcc27586c30d92330431f4c69805a00ac0148c69136a1a6c3018911107622e43f283af134a305e190834c90ef26e4085802d0052009c60b86430c8e27044da89b103ca04dc439887510ee20d441b8839121624dc47c86030d1626f42f489d10b7a1be428f86c309d618fa60bc9b90216333c4da8c17136227040168029004e079409b887310ea20d441b890b126e180c34589bd0bd2274431c85bd0d861be2667c9b9021631a2666c4251009332e0bd83ee999310bc4014825904a274265ac74b19691eb63d68808998f2dbc3f84cc5889626b2661c6d1102133062f489bc86db044c1b64cbf89ba1c725b7cb6f1169) (ReplayFast.packedGroup 6 0x1ac3c587710aaa12c438e4e0397420a82700c15f144537fe3d28a43148e37f636488089bf7086438f4df9866e1f5a6fbc5e10c6d37d6222880a9be71e2c5294df182260e346a8844b1ade0de25f9c0ad01560ebc5f94def803a00842f9485790ae02226f5c55f0a7d350e521806700d61aec6f58d429bdb378452d4deb8ca2296c3278de48a3b187c28e86f29a87291c3448a231a86296c3268643146e28fc36285d514ae16f4379893712e624646a84de98baa1b146a84d438c121a246a186411bcb378451b4d43948e1b243ec8a3f0cb617546a18973126e37926a1c0af015224646a1861e9bcb1b246f24de7894e14fa6f2c6f310121f0c52b4de387421f6a6f0c75f14ad377e3278ddd8e9a28da6edc6fb127724f449d4dd98bc22df269bc01f02f634da6ebc3491bab08643904dd382160de26e8c7d50aa62e441f286869b7302ac05483b50ca236e26e7c5cb0fad37363bd871e9b970f643bb4dc987fe1fc2633cc671301371e2f287d69b8b042c06b4d77913a24ca616cc2d130120d641a89810fd934be6b08d771a5e227c52d8a571b8219046e1c75f146d370652b8753149602bc0548a570ebe300451b4dbf8116277c09e80c5024536f63f882211b5f262c61f83489aef34bc361808f01161ba43378daf14b6190c6bb8a570fca0ee404689df101220343d287a708a2294c5278a2f0e6a2f8412c4dbb8f7a1dc26d7c08f01161ba4338866f1b5e297c69786c30d121f6440c8dbb1b7a11ec24187db011a01a44b788351302202440687ed0f4a11443bd8a2f07d20fac19c8771054536f66978dbb1b5e297c36186890fb602b4055896f106a260440687f108820fc42484dbb815602a41c08389072a28ac51186451b7303f40af4db78fb6296a6dac4091b671bd43f88db1987624d26d7cd2f011e022c35686e89b5b0c841a44dab82560efa6d4c1610ccd369e07b83669b4b11ac37a4d2f9a5e295a6d1c237050d368622588109a5f35846978d789b3f1e944044d2f8d8634ba6cec78b0e39366e2838a4e9b331d1c5274d2f9b1e293c6978a5b0ebe28dc6cbc5071b2b345c4044d2f815a02ac620880d1466110422888151a5d364e05780a91b23141c32385389b1f1e9c4044d8d8c8e1f926c5c0e5069936262de86f29b0f1f7c52d4d8592e623024a6c9731299360e22888129b030e243ed4d7f81ca35f661c85fc9af70e9c3ed4d7980d6019c3604d77988228ca6bac18d0de920fe27785bd0c3e245441f89330de5349e6938653077a28dc5138d738ec6295a6b8c0691336083c11d4d27870228ec51f85cd1446195c6b88a2b06660ebc5178a331aa235bc6934d718b9a353467f4d6f923a24f44624d6d922e260c4b24c339866242a5d5c5cd09de131c30f8bab0bf535ae39f8a569ad335445114d67872a1f6a6b2c7db0dea31b663689709ac71104406492d925a34ea6b0c08f01161baa6afc11303ca188448a883f12661bd25d9c5cd176535760f286f49ab7112c1bc4d59913a25b26abc75314b535562e68d509aa71c745254d51822618826a7c321069535364848113107e24543104d479a8e0d2a6a5c5cd0bf5352662c83789a8f22744584d458be205f26a1c4eb0a693506356867e9a7f0fc44024d3d87661f8269dc5cd0bf934e60f28c909a6f155c34348e1888a315a41ec83d11c134d636688089a670ca41bc4d3188821144697c497083e28ba696c3771a57097c2374d298bae2082693c31f1a4b044c691c44306f134862e885d3171d347e19a833700453476033899b06c20da419b8102917b22f44c688709a3703641b24d198ff20f9a68bc7a50e65208e4be88229a2b07840984b97972e0222689c4eb0c453446089837a9a1f0c841bc4d0d83be11242394d0b87660a1a684c0e10695341e1f984709a0b0e6c19183f30691340e34585fa9a031b0c3404847908e019267fc6470ca628fc5118b938b9a2dce07285fc90932dcc424482190422e4a67ec4ef0c3d33ee3a98a5699f310243f84cf781ca0d2a63ac5e918e933d604487b110b624bc4ab4cf3888a203a678c4b10ae2139a677c5e30d0133b60678122985310cc6144ceb8af615dc38e4ce997ae1552673c57d09c133965748ce38c8e2c2a670c57d09cd32e665c8ce1150a1d5c5754ce18ec61d545474cb999722cda66dccd70f2a1e5c66d4cdf806600d44d9875d19bb1c844e34cdb974a01e466cc4331005335e3ff880108622e92669c39d19a3012409b4cb995e21d7454a4c85990a2bb43ae8a90990b1d0c3a28a8498d31b245914ba58d662e92628c42f06c520de2828732800300044d08c510c010006000883698a713443904c13805600a460b40018002269430083890002269402f86008003000c4ce8c530c9e26d460989b90762013c0008601197226b466881f118d23212668c003133a0ec402786010216055407c8c6909360d7c1434c69932e009418b89d100f21d4c63484db1389314e6298003133a042c02783b102b603f44da815d0342304c4dc8601132e009429c85370aee32e403c89ad046632ee18b828698a7304c4dc8003133a042c02783b102b603f44da8c7b121220fc48a85cd09d6314c30f4cb998f6242c633c83512de2d7a629c6cd138130ce41a89350de9304e001899d0216013c3248997182614e429b863d0aee167c2e24c138c02141c61989c88003))) (q (q (ReplayFast.packedGroup 6 0x1a7c3f64ed18d9a1b6c044885910a625544bd888b10820134099813501c207aa411c823001d23a64b588e89d9f1e943d38cb715fd3b361f883e69d9703641a548e792fa239a764c41f10013b1e06587d68fcf194c3f34ec38f4a201c7614ec5818e066c0834ec392221892760c20d047d3afe02781549d7b01e43c68e7c9d77084c10883e69d731e9475bc4eb0e653ad6027865302b93ace34787ec9d630c8414382850432090c1a48c5906f53abe0898a6a91830c8457e8ea9160629ac3be8113070e1fbc4c28973116a23041a4837b0432090c13f4ead97423aae28087329303260c4c087ee9d53194c3f24ea78926126420e81c903e52da65b38b689d4b141c324804f050e0a1429c820b04aa2da431d8637023e167c04e4ea3947626dc1f8841f083a106c1a48b0700f2086426d87ef0ef61c92750c5750f3d3a7e14b83ea9d3b1f545b48e9b853e0f9a74cc5ad01393a5e1f48e8509213a5627f863a9d270ccc1f34e9187e23a3e10c83489d1b134438e4e8b846e3352710c1c50912388270fc33b1c3d3a2627f86369d0f0e245504e85838606640f94e838a9e12ea740c5d515f139fe0b783e89cfb136c38e4e7b87de0f9c0ce8b9e8f370e041c48aa1083212423ccc79900ee1e6a73cc0d50fad23b64bd88ec9cef0ca422883ce9ceb01d4039879c9ce7178c356880319de39c633f82cd033a2f5c03c4e6f8a0a1ce2230c1d103aa2f9222fc461012e117a71bc985126e1a8471b87f09cdb1164735c6dd101939a65468b2d157e0c1c222846e9ccf1adc35a80789ccb1b2c37c85890c3d398e03a8077087139861b28361034a040a72fcac507f22b6a5f1cbe31cbb00d43904e5b806608ac5b44e598716395e194844306ed395618f87d692cb25943e94e538a361bca728c22b0e3d32ae0218caa9c9f010c17a82589c9b00c401a8614976f173c5db4e4b8bc2190c3094e4983a218fa723c01f00423842721c6810d0612e42ab4e35833a1a126e1c97b10a5361e25885569af32c8c3268ae69adb1f4c6b6861e9ad300c401a86169a4f0c8c1a44cff87761f825d3c6531ad124563668da091ef23dc5278a570f4e291c69a8d529217293c3a48a5691ef294c6a18dc311ee1f544cd89df174e19cc33a890b145e291c4c88d5292170a7c3bb87fd07d923de6a18dc30d5a35e45238a531aa6186c69786890fae23dc2a986871c6237443fb87df0fc21b3469348f7949628ec2e6899b00d6139c68f8a2b122a28dc26385fb121623dc6c349158b9a02bc054853b0a6a194c67f84eb14462424089898d122a188a68fc99b13be347a6e1cd79148e294c6a18d531a5e019c4cd89df00d61b042f187d71b862e844c88a2e9b8701a403585530d0e38c43d18dd09af3294c5238d431aa60234034899b13be38d452f878b0e3e35e43d28d349af31cd46bc8dc29c6b294c52b8a471a86354c046806900ce266c4ef806b0d121fac36085e31b7228dc3668d89126a260c4c087ed10121dec3d28dc29b7319346004d998efa131c3f68cbd0bf524364b9890c9b0f295c3668d889af3082c5d3494992e625226a9cd43147e366452d8d870c9617a43eb89df1a5e354c31f808b19d9354e6a18a3f0bd234bc046899b13be023c3eb8d530d0e38c41f28ba10a1a294c3de87789aa7350c51f85e91af2366452d8d870c8e28dc356808d00d2266c4ef808f00d612d42ab84e114ae354c6e1878b1b71354e3238a3714ae023c25a806b0aae1da46a94db98eaa292a43ac97310e9361e6978d43147e366452d8d790bd218dc3568d870fee295c2f4808d00d2266c4ef808f1b721ef471a4db9933601ac6c9850d146e13846a9c7551aa5361e6cc8d869af335e46cc8a5b147e019c03586430d8135e652f8a3f1a8617a4697806900ce1a2431c810b1af236e45158e431c8e10f45178dc9130a25cc4608321015a02ac046808b08a2119471e837914660e042484e478d12350c6978a3f0bd218e40858637015a02ac4cd89df174212d425786870c2a0f6c1f08dbf092228cc722c44b1c79390e6a18e3f147d39061df87e49b73350c6bc8d9914b634bc51f85e90c72022c4ef8db919da1f5a71fc5e90fad38f61908cf90706380a71dc7d10bf937663208dd89c7311046e94e37831e1bd271acdc314a5380e4c28d8506f136666cc8a3e918f238c4634dc38fae1dc43b98553042a380a6cccd9914ad366e3a0874d149628dc3208e0c9b33350c2f48d990fae34bc6a185e90c7e366c04589df19da19246e14e33846e09f26cccd990a0e370a718c08b00ce38be069817c9c5b03943014e2b8f8e11ca714c01f0a1a048c31f4e27898e180a712c99b13be347c3eb4e23876e1242710c12319da387e06683e89c3b16f46ffc1e50df5366e3af8d9b146d350e033806b0d7637fc5258d4319f733ec52d4e1b815e02a44ef808f0a7214ec26785169c230cf43eb4d439c22350c3ef4d31815a02ac6984e119bfe292c6a18d2f133601ac52b8e11147e17845f287e50c6e1cfc5278d930a1a138c6df86149c23384452388151c33313c5194e1782ae288a70accf91465384e12987349bff37fc708c06700d61afa706c74d1c19383e3d287a70e6a293a706cc01146d382e36a8c409b3702bc05487471b3614e2704c75f14b5381611b8a2a980302bc0548c009bff37fc7028a529c0f25844af4e05811e) (ReplayFast.packedGroup 6 0x2b8a429c5510f661dc23cdc76704de11ec4fd8a3b08b6117404e8441147226d44fc89b7102a2c0c5838afb0f363a2c550885312e6246443c84eb0a1e142c57b8ba10d9a1f5c2e5861e90f322ec3994853930a2124405479b95f609bc581847b15fa1e6c3aa8ae28f3711046c68c8d15ed1d9e57f826f088230545814481870e2ee2137c9fb147626dc3b3826f09022b8c4a78aff0f360c54581875f0eaa2c1457e83b90fc21f942438afb1d7a192c42980990f76257c74e871f04d21ce43eb850d1741214e04e85ad0b562d9c5b48e291da91e6e2408ae31b5e31ac2408ae31b5e1204571894f15fe1e6c57e826f0ece0ee47458afb1542214c1f88ebd0fca27ec51d89b70c9629ac0298387050e0a147588e5b0e62042c61e863e90a7120457183b915f61f944a78aff0ece27ec51d89b71d7a0ee432580531c411e6e3aa8b028903214c43c8481062a10645508321083628ec4db841d00f20fc43cd8efb04de39fc57e87e109b62c141c48ea30b561eec3c68f049d47136c39c827104d23a8a73fcb030f361d4c77f48798f3631ac58288791cdf39fc57e48798f363bec6358853083628ec4db841d00f2106455087671cde0edc5358b0507123a9428388789d4b136c39c826b04e63a8e392857b0a6939be3cd84991df6214c20e876713f628ec4db8f030a0e3a945b481f31d4e071431f498193021f6a429c79b18d639bc42948bb8f662c02429c26f1df61e6c24a8493062a31ac5828b030ea62bf418b8853147626dc400880319b61e540d186ba90a727ec51d89b710a51e6e78884871df22c14244879b1da22bf420c8aa106423bdc47188bb185a3a8a768cb051cff1d4c581485390a639fc4af8f0c9cdf2c14581875315fa3bec13789fb147626dc7688e7f12be1eec737825304d6314c76a495f8f1e1dac3c687b312be0faa768c2f705e61ce41f38501174121e6582851908ce097451c89b513f22bdc08987db12ee202449e86dd10f23b44789c45710153c3673f8f0d0e41214e115826910a61ce2788cef9160a2c0c3a98afd13f628ec4db88171cfe1e2c5804f0f809e057a783c4eb0e713bee77c8f069def25e43ed4ead846a0a1a73fc71d0e3e39fc26d823500f1122e3b5871e84df122c1378ae318d636be77d8b04929f1d24581426f84de107c583841915420c8420d8a3b136e107403c83f109162c0c6358b050ea60e2457e84db0e3a1c843bd82191b5e1fba39bc78d0e4909be24589fb147626dc77b8315062e2c0c4a78ead07d20f9c6358b050ea62bf413782a304a608ac39b87210a0a136c4afc09d02d601e24a7cb591dfd122e4af8315090e2c0c4a7848a9e1b136c3cf4f0989b61c82245c95f1606122c3b38aff16b21d245828ae31b1a3c0e75e8afa9dfb1db43424e7f8e3a1c7c268822b174239fc011495f92be2c1477e895f147626dc77b841d08363c0c03c48b592e622d24b8c97312e21f6a781cb0516061d4c7818afc9def3c244fd8a3b136e1cd412a8ef69e1708d438f4f0992be3c1e5ac8b049e0b1c9410c8c4692bf28ec4db8b031df22b8c3a4875515fe2bf44af841d083601e4781c8c116013be61dc8afb0ece363475ecd3515ed1d9e4fd8a3b136e1e943b38ef9062e2c0c6358b0516b21d7c3a98ae315fa2c04137841d1d793b6e134873484df3ab473d829f062e0c5442983e91db61cdc3c6826f00f206660cc84949e031b3476b4ef98ece2c0c77c8ae30ebe3bfe6358b049df31d9c77c841d147626dc20d807916061efc20c8aa1083e2c1c19083f118d62c141c4875315fa136c3f78b01130a1e344b98725116a3a3a77cc76709260ee45828ef91dfb2b8c77dc75f16053be63b3849307722c143d283b716b227ec51d89b71df22c02761c2431d853be624b8e851df11d9e3b38b029df30fac14e8ef68ecf1e943b38315090e1e9c4a78afe9def1cd43998ebb10a53b6e3b9871f053e09a44298736929f27ec51d89b70e6a1ccc75d826910a62b8c3aa8afd1daa12bc39048538a0a140476d47678f7e28ec4db8ef707e2106420f841d0912106c5508b0700f20c8458087ef130a25cc45a87670ebe1d4c3cd834915c62bf410c878d09b61c923b3cef7083e2c1c20c8aa107e21e9458087a90f56107451d89b7083601e42418a3913f22bec772808910a625ec4a787670eaa2bf4460c78d0ee215c438e47678f4e2c1412e8ae30ece3b3c38488c115ed26064c0896e9def1e943d38aff160227ec51d89b712be2c1440b875f0ea62b8c57e878b100a1dcc3b8871d0ae60a5c268807917423bd60cf83e892bf27ec51d89b70772124439a87331d76095477a87e51daa1434285895e9deb1414280809d1742070c1f44ef3839e0fa2778c5d515ed3ba65c3880097cf0a5c1f348498f521eac5f38ee510923ba26e1cdc301112f9e7728eeb17cd3bbe16082a29ddb0adc1a44eeb8d4210443f84ee98fde1fb4208840f0d3e0192773c2e505c60dda772c4591dc71b4c4064be790922f9a070c0e108220d2a770c19506953b6e04e8ba11db53b7e10683e69db73b6c1f4484f80ca24bc4274edd8daa175430f4edb82ea008a76cc68f15f1257e04e81ef0cad24e64af896112713b5e1908113070e0dec6b786249dab2e840118e7907d13a6632587e29d2f042c1bd4e21850a3a5c24882550faa2e84710850d0e6618fc0e48e989da7)) (q (ReplayFast.packedGroup 6 0x3d6e01688e511da208438284ca9eb321b442b4f538e021bfc37e803d0bf634ec26380df1ea53d5e0f3883111153d560f3853f11fa222a2c7c03d0b1e3d4e265800f11e13d461918c1f10aa24741a68d270dfe1c0407380df07f6208442386991e9f13242fd4f4d8dfa24727a5cb1b0eb62a2a7a4cf311da13d1e44281e69e8b173c34586f30dea0174426888b03ce06140c686670bfa24344924f43888a20327a0cc9316e13cfe3a98a949e7b23ec29f4f3b8baa188243fc6f510fe1a645cb4f399e720e941cd8a7e9e732a0c1cf8a9c9e6f329479ac7db1e670e4c1c48a7e93f70fcc4fd4f319e5e2c6436a8b0a9e5f1b243668b089e5b0ca41bb4f2b965e1a3c5914f298b3e16a429c4f2795061d5c56e4f25853e39ea791c9d5165e286452c8b4b14f61bd437981e103ba3c862dd85b7172d3c7e07f842d06c53c7608986249e370e541c98a609e33137c3914f1785e60bdc10b4f1584ae1cf2788ced115913c3604d85a51e0b1de44f582a09e0716a42d284ba9dff0114020863a9df7074c0934ef99da2299276aced11da93bde0e7817c9dab310455a4ea39d462d1272ec0331cb93b46228880c9d9316b43de8ec5812e1baa373c03300620d92372c6e701321b92760c09501221baa75ecd6f06f53ad60e981289d631d5c3b08b389d4f0d8c1b483350479015605480549d4b0e2c1c68a609d471df459a4b69804208542aa87789307260c5b487ec9d0b38a435f86109c5318540d38610978b0cdc5e24b698fde0ffc553868f1549287e490868f12c9286e25884d31415285e5b787ee942700cc0188368941f0114021873c94171dc44f587a293c708344f14a078ee61c7c10a89e2940708845f549ff86ca0d8c164823c9307260c3f649fb86460e5c110834893ef110c1c5846e93e7178c26b89ef8aa612ea4f5c77105821de24f3c1e5074611d24f1c2bd0475277e1948443071609241bb89db91b211ba4c6cb6d09be15543b84983957e1a3c55e497d8bd638a2011c9d3004525ce4dd897292d726dc4b54969935e25a24b3c9db12cd25964e1896492c7275c4b14961939e25824aac9b312a925164d389449287267c4a149419396250249ec9c7127924be4d1892e924726ac4914921937e248246bc99b11ad00fe017803e92f700cc742409d85ce2da202ac02f00a90146017805080a700bc029404b8142012a026c0a10099012e01b804a809b00dc026401b8036027200cc0190139005e00b809c8047285c011497393fe008a4b5c9fb004525a64f9802292cf287c0114965940e008a4b1ca1b00452586509802292ab27dc011494593d6008a4a1c9e3004525065078022927b282c011492f93ce008a491c9ef00452486501802291af277c01140938126008a048c0910045011602280228087010c011403f807e008a04ac09500450106020802280cb235c032400f91ae003a447c8d7111d02264978088905f24bc417488d925e223242cc95510b121364aa884c90632554418482b92aa20aa47ec95511f9209e4b58826912b25ac44a486d92d621b2432c96b10c921164b588448e0f25f438348fb92fa23ea452c97d1149218e4be8862914725ec451486992f621a242fc97310bd24764c189648187260c06149079306248a465c9831195216e4c6885a91c7263449048cf91c6233a43dc8e310f5224649e891c8413258410447d392d21f4a42fc9670fa5216e4b187d28e0f2504383485992861c1a428c9450e0d177e48385de8413224410440c390be030a044c85b0111213642c808880cb2144032484b90960192418c84d00c9003e418800e905f20bc007482b9056003a413c827001d3a763a3874f152a08dc3a68ca915e1092e01d824a9d171f6c5974e29803638a269bc5f11a6d207e015881e8fcf0ef43f34c83877a3ad227dc3331905017e1c4805e823300e408c430d814a0c32185c0a506150c3e052830e83cf028c0f341eb814607aa0f4c0a303d103ae01480ea86130294184422580560892127c03b049d13de01e84f689f300f427d44cb807a13e2016c02d0995012e013804a8b7f029c2df404d804e0132074c02901d13a1615e8ec09cff20547644e5b875e33525b4c0ad16d138861d58e8a97e720545f948f5808a23d2673c03519cd338601a8ce099db010467645c7815e171a28bc0450a2d144602285108a2b011428a4513808a144a272c03509c9015601f80548b9302bc2e445c5815e1712080c031020104160188104820700c408141078062041a18cc0ad06310c76056831c83ef02ac0fb4051807e01420fcc0ab03f1014e01f805283e702ac0f94bdf808a2f7a091c0410245049e0208126824b0104092425980860962094c0410251138601a84e0821300c4084431b815a0c6a120c033048107d605581f484b7010c12d44e7806a139a271c03509c513a601a84e8847f00cc11f423d806608f211dc033047536be0558e849b0f00c47624cf18ae2361a5d0c03519e1224e1be837904861f44689873a903f1bf43818705001e089440f897b11252da615d831a92bf1e3438f494f83ca0e64238491983521b0403b843e9177013c0ae48798f262c023cdc5510cfd09be581879b04dd1d9e287873c84df2c143b3826f13f628ec22d845d10f2027241dc83b16011e6e635826f0f361d9c4fd8a3b08b6117404e8b03160a21e643c85050ebe) (ReplayFast.packedGroup 6 0xf3405a81871f870b7c64a4fbb86960f3c237894f08e202d40c282ff01d6219442b4f6f87020e743f1864b14d520ee51d89b71a621b0c3668af70bd239c435986b1107623747b78f8d936e28ec40083f118522b3c222846f060e2c0a738c8030ffe39c4340483b844226dc51d88b51a4e0fc441d4f6f970e2c0277bc0b51f1934c64db8a3b1e862b3c5808d019eba1ac43598f6e937f0f242f186ad10061ffc1668e3500d634c472589bf16a2340271ac6ad10061ffc16685e31ad239cc71a878b0f2a01e40ce81a50d0a185c748c5a519e134c635688030ffe0b341e48067147e10e46988c8c9c6b1ab440187ff059a178c6b48e731c6a069403c8bd70d0a031c77b4e35859a178c3568d690c26185c326857f09c601e42588e34937f0b346b486431c9618440d2857f087201e4698880c800f001c27ccaa71f6e2a92003c9bf000e2cc454684f9165e0e7c6178fbb16322bec546875b164e0e7c2e783230fb625bc60f85fb097a2cac3c58bfd1d221c8a7ddca8d073e1a247bf83c912f220f47e244f9937e001c57d8b190b9e2a345988f4907923eec7e18b27116629c407284f91172215461388db0bfa1a247e2cfc5165513e619184f89f872a347dd83c91f8622e442a8c2711b62cac7e2868916e63f264598a709f8b291c4e18f5d10062b541f88e689f8708847dd8323069a27ec0728ad51ec629c27ddc381073a1f8c3258a709f532ca47a8c7a7165913e61a583f117fa2caa0b1c2211ea1001e4df8f4902c613e400386c9164a1d6c7dd4f9b8d3a1a645ca4f95873e3d561918fa8800f058c1cf8f950fb625bc4bb893b1012001c3ad8b1b1f362c92003c80d088a114c22a8f73120e307c2e7868b07963d1433285fb0bfa1bd400380850abe039c7aa4f9582c62c1c4048f950eb62bf27cac7a51f2a2c0227cc4f91f832c947dbc6c91da113e6191861b1da21b2436986d115f226f45008a4116463edc58d8fc316e2215c6e188e711de22cc537839d01ca3f047e28fbd16e6087c484890f1226216c47c8c3f06960ff442387df0c8e2b9c02484c50b72147c3a884ab09f13f1e3d38b829f8b03941ce83230dda1a7434c884707f6087c1a888b11172216c6138cad0bfe334c252802c9f831b4c36483230ba2174c7e08a01137a208c10d8c9314820c8c1ce80e5069a1f7c45888b90c8e23246138cad15ce180c66984c503c22e540b483fb1ced3f0e2298f9b10153f065208a01137a1bb42fb869d0d3234847e28fc89a43086c10f8d209f6f1b245208a01137a1b44369832304423edc7e08fbd14de192c3f1838107762e0c569845113f60fcc4588b891192216c1bc8ee7079e1bfc3808b710176208a7e0cfb704421b245208a01137a1bb47e08a6f0c961f8c1c083bb1ea22b4c22888db1a0d3f061108a41140226f41ce80e51ea221cc7e14fb78d921b0c19185cb1f8e3f04537864b0fc618e41c083bb1f6d3f06110839d01ca0d3445c8c270c06131c7e04fcb8e7e2c827e3c6ed0bee3f1c7e4c8b314dd3f1e1108fc5873a0d3445c8cad1f87334c7e0cc6315cd3efe610860287971a2c2e78323073a03945b989091226238c61f866707960d2a7dec39d184703946118b729f772c6c7cb8b1e9f7317442e988209f0b1a647d84f638c963d8a0b2cd8914f1058e54c8a8b0d92058c54b88090f4a3cfc5478f951525058e54586c9150e1a2c2e789e5134228941918a9311c22a0c7c2890911c6216c3338665101a20240b28163095a114c3d285931f2a215c5478701104d3e167dc87e307763e127dcc64b1f0b17f40728a60937f3d244df8f8516622a345938aa71f721d6c5974fb9951a291c4e183c90c861f8c1c08b2b1ee22b544fd83f310aa236c7344fa38d86042c5f245dd8bba209a7c2c9bf1e923e8c7dc875b1f093ee67dc8f8596762c6c3648f849f731d5c44f8b4a9f6f042c56984451a9227ea7d1ca99144e268c5458a930d923dc47d0cf431505290e5268a0d172d26fe7d18ed10d9226fc5218fa116493ed60f386fa9f472cc44e18fa29f671d3c3a38a949f6316e43794faf9bb2300c65b85ad03a61ba27d6c7210e3a3eae165823a9f530fec7d3c21f06913e9618389e69f47291c6748b2a9f432c7c674c78b19d2399c3ff4f9f968a16f45774ce98f2e200416482bf0e461dcc3bb84d70b4e33a27cec94b0bf52ea65d4896c9f371e9458f8f958f161dc43ff880117ae3e527ccc5ff069a375625e8dd49f2f1e2c3ff88010e3a15f47cac1a90d753e4e2758d949f2300841058be29f1f039434585fc9f1b05a4075886511013e2e22883789f1316ac2884d9d89ba36727c3c5e509ae12ea7c1ca4b1f053e164e38a4b101a111456b8f839ee22cd27c0c45508a62e5a7bfc39f0fb53df64eb8a5b1ee22d1a7bdc12d0de93de63ab8aae9eef20342228a831ee22a4a7bac44519193dce05380a30df13dc67ae86b70d6a3dbe5c38c2910013db65408f6d1581163e48386670b1e19927b6c757158d23f644188fd0a7d3dae3ad8b229ed3290c00d8017003224827adc75b1521277e18389de801f00b400788ea8a3712ac2c485fd0bf6037c28d85631eb53d9e2fe85fb01ca131c5368ae51ecb194c3ef4f6387761f8a7b0cf4102cd163e30f86210b1e06dc48e8167064a209c4404f5f836202ec0c281668b1f1bf4380858e9ebb1ffc4018433170d)))) (q (q (ReplayFast.packedGroup 6 0x22c44648209054e0fec5d283cf02c21a02104cff102c622dc45c8c270eba2bcc65688b111922e2458a85e914b228644ea83230cbe1d145a085070bf218dc31f85fd0c92042c3e685d10ba629ec68a8fdf05be0b8c1048fee8bf3296450c80df01ca3d620b1ca5914320c8c1a680df01ca058c45f8f5882c73fc452c8a1914b6275c4ea89470bf2058a7feca591432275419186890d3a1a6434081611ffa22c446483cf07aa0fec7ffc2df172d3ff652c8a1913aa3d547fdcf9b16e21eac5a54ff988ce0c8c32f802b0442086c10f8ff10fb625bc4bb8c1f10aa24ec7c18ff71fea3d9c1a3880708aa114c43f8fd303ce03946f9805d0f5a1bcc34c8d21109e214648e85ff094a21426f9c7db12de307c6f94ff59326277466d8a08868f1f6c40686d10da6202c4b788551f06232c60f821b00560c8c7fa88cb183e087c10d822100560c8c34c8f9b1a42213c5b8891d0f5e0b7c42884a5079a0d1c2ff4ff79332027c66d8a489feb3f9c7f785d10bf63fce252891c9fdf20ac413888310ae05a47f74ff193ae296c66d8b388bf31f342fc87190ef6335a7f7c2df07a93fa63018fb90992211a7efcdc316e2211c7cd84c90c053d9e3ed896f10aa3e0c60f880910161b4c36884531be7370c42b8b71108e3e6c2608fe7104d34b6037865f1be63d9c36186d30da21b346968adf146628c44f88b83100e1d6c7ef87db12de21547c188cb064620043ff83f10d120f3c1e68fc31fcf174c06f8d7c8983174426085fa9a5b0c8c22283f31fae197c0378df310163d9c36686d10da634b46938c3f12f23f9a696c65f00de37cc7b386d30da21b34222880b06460fcc7eb8d2d1fcf1f6c7f1c323143229647f188b1171223241bc8f5901760f3a7f1c3231f060d2c06f8fe29a5b25b44bc8b89107a34b27f1ca1914b23d647f188be9eb30de47738f5902313f8e46583cf1f860f327ecc4bd0e453d9e191880d08aa114c2228adf146628c44f889ad0fb625bc4bb885512763e0c7aa887f1fa6079c0728f6706963f6464d4fd3910a221c6e18f9b1f8b01743794f67935a27c451880e5069a086c7f44df38646197c51289e5152e2a0c22283f30fb6202c406896f0da61b4442a88cb1f060d2c1e783cd01be3f0a037cfc5070a01ba437c9351b1101be7e28b831fa601bc76886d30da21b34403886f1be61c243ab8cb918c62c4a437c32310021ffc7f183f108621a2447b88b1174a2e244648025132626641e783cd05be213442b886f06f20ddc05d8119048a209c2e88fbc80df3f145c18fd306460f247f38fef0d861b344038ff31fe23f7c46688dd00de200c1f88d27079e22e40b08c270d02172c2f48ad108e21bb47b3406f8f4a0f2435886b31f9a0fcc237830713a601bc5d24ff387923f9c40087ff07e2398c3598d270872215415f88db0f4a01bc3b98ada9fe322d469383f107e63f644014fef87923b527e9c21904423f4c6f988010ffe10c447b8ba5006a3fb639289c69fa708841e48ed10d861b347f386d31fbe3f4a7f3c06700d223dc21c88029fbf273c7ef878b0f2e2e947f34fdf939e2c342f48e710d663f7a7e9c22104320f2440087ff1cc61acc21c8fd30e3e2b5a7f5c7a715b13f4e40087ff0d6623dc1f888070d9a1b0c3d283c91fa6215446d806f929e11bc183806e9fa720043ff86b311ee0fc410f821b0f4a0c8c32f83c91f060d2c06f80e500de0c1c3d5846f11b6232c1e78c11079901be0378a791fa62c4a7f4c8010ffe0fc434480e5069622e4613893b16e6180c37a86f31f7207842b188469be7273c7f48df314953fa666c8cdb1fbd3f9e73885e916213f960728e2699b31acc66c4fe390021ffc1f8843111ee0d2c5d280e51fc326ec7b1899e9fbf2e1c59a49cf938e1e2c4e74fdd806600d466e4fdb8c8e14ea7ecc6b31f9b26bc5c38ada9f8b3f143668a891f9a0e043f1864b14c20e647d58a829f9b289c4d18fc50d861b3454485e91ce22e9435986b106460f247e687a5100e3eac54183f31fa629847ebc0e5129e3f561b8834a9fa717a432586390c6e047c08e817d0d0e168c25a85571dfe3f465c38fcf852a1dca7e6c9a3144e3f1436186cd151217a47388ba51bea2a0c3588c2910021e4c5494fc59f423eae4d18a271f553eee2e686209f5734045494f8386460ff443cc0e7069520ee003883b10f23e0a7c6c01b002e010a7c1cb4f15322c1c76886c30d9a34c66988b169efb0d2c0c383ce9eef1c8438e820b1f553dbe64988a5051a0f4c739c0b502d134c63a787651686376457a49bf92de25e442a88cb107a39ca43cc9bf160a2a1c1cf89f9147226dc51d8d310d861b4c36886cd15ee17a43ed8e7112de25e45d28855119620f47398acf086221e44004e73864611141f98fba937f26fc35688030ffe0b342f18d6907923c9c3618e7319de19fc035808f14b62d443ad861714961e2c6784f27937e1ab43ff85e31ad20f2440684451e4e3df43ad8f6f1be6336a7b7c5e30d5a35a47c14f278d5a200c3ff82cd0bc635a451984391ce206740d286850c2e1694678878b1e4e2b5a4dfc6ad0bc635a45138e710d863dda41dc00710762c1c76886cd113e2c5a41dc3230cbe26fc51d89b7150e28e44fc8d310d861b4c36886cd15ee17a473886b1174a3dbc41d8afd19b61e5c567844507e63e3440588dd11b622d4465834b079e) (q (ReplayFast.packedGroup 6 0x2d416f86d3182140c62ef8a03205f1f6c50c502da04e31561c2832307fe31547beceeb130a25fc45a88c91ef9315640689f9147226d432f83230d9a280c8148af718763154535502b9dd62dbc07050298da21b4c19183ff140626144bf88b511920d2c1e783cd1016036c7e14a038da21b4c1ff8dc90fde1a7c6048b95109e2dc44a8880b06460ffc16f87ab079a1e2446688b5140530261918c08a04f28e44da865f160a0e7c3ed85df86460ffc4b78c3b10aa232c6e48eeb079e203434f86d30bbd40964c4893b0de93ec634f8fb0855307fc154828ca04702cc2ec862080bb2e5402e8b70a04316d437c501f81b2392a80ec6430ca229b202ec6d10982017434f8f570df1000e0148027000604ca80dc4dd0e493dbe7b78b70a0330c8c1ff8a5914721d6c2f18a490fb625bc42a834b01b2185c26e90178eca28d280ac8b9195a04ca802c8cd1b921a7c775845308aa0c8c1ff8d271eaa177c10d884f200a0f4a804c44508a61154804501389ba1842808c21b171d403e2ec80bb0c4140263ed896f10aa3d545ca8b710da24022806c4d70c21177e1918f55069620c405a888302d10036004800d0bbd402649b888720122dc27cacc2f1f29402e368900980ba079c37c500783661bd2800cfd31a9522a6003845111522a347fe9001200e0e5c1ce8ad514e23d8c7358b0aa00f203419183ff03761b741e78b0b119a22d41a580e51f9140065469001070a202c6e6c32307fe0b7c1e688cd119e22d44c58d2714061fbc10c8dcd164d4006546865f20014016455828ca00328144e08a45070a4002801c323130a25fc45a885f11920f3c1e68207051a018410f816901be0d3a800cc9f1ff30c8c1ff884d1b86220c7fc8dc90fde1a8c352884718133d541568c0911613fe6191898512fe22d44648ff9079d3ff6546832307fe2cbc1cf8e8b12de30ec46587ef079a202c3bd82890f4a1dcc59548a98d3637244bf880d0da21b4c40583ff064623241e682df079e261445a890d0cbe31bc5d688a9144a27944268b71110605a4073834f0bfa07fc7f748a9870a22a279ac0e7069d22a640686d310160b7c45a865f1a4e3d547fc821b115120ee36886d30d3637244c28ca510763cd454b483b8cbe20ea7fcc3231f060d2c06f816890771a6c6e48985116a243419183ff18de20ec1cf8a1914b22dc46498bad02d2039c1a785fd04363fba5d6c5d3175920ee34d8dc9130a243463789891276329445a832307fe1f6c6938f831eaa0d2c50c8a590436037c41d4c898db632227e2c5970c3d3de636d87ac9ce30e7c19183ff12de30ec42a88cb1b921fbc7ca8d271f060d2c2b6821b01be211c43e88a302d20a341e9483b80de13063688fc480df370c2608b70800f001c0378ab314fe20ec7388f7915513fde55787a7155539c65538e7110193fd640188010f2e2e92738ca2b134e1b0c3668aa30bd239c45d2879710023c9e164871e9a67042c6994d0581660de241dc44510762a72669cdc316e23e6c6698fef1af9334e07180dd0983211c260882298ef141c31f49318e021bfc411483b9456269c6808aac861b1b347dd406f800e0f240378b311386291c1868afb0bc61ab471a8e710d863c9a186ca8d148a2704502865f061a2b541f98397107627ec6938b2704321c7c3c58b2a90770e5c1f98445064622c445c88551192309c46d83cf079a202c406847108de06ec16f8599030a0c0c6e18b71106622144238c93126207a40b486df01ca176469d85690bfd0c3652389c31a022caa037c007107601bc54c830d14fa34145a780e5073a276452e8a1d064631dc1a588b1117223246138cd30436087c76886d30da23fc45b88453079a0b7c4054ff19f362dcc7f7c5d10ba6208a669c0e506460e7432f8d05169e31dc1a588b9195a22c44648a5d143a11441e783cd191a203440581bb05be2c5c36186d10bd22dc46498d2d19a604c457a8fab8216191c31c4d2d8376078437681690ba63ef263bcd2d08a231dc1108b3b043217d43ef86471f56202a7e9c4bd0e413eae3d28f3916863d9e3d38b4c9e731ccc2868be29a5b0e740728323069a22e461388b117120fec1fe89d914ba2874228880d10161b4c368837906ee3b9c08682451a2b370c5b88857104e211c7cd84c09a0b03941ce8a5d143a0c8c32f8de312de21541a68451068d251e10882a0861b2a641c28a990cbe0c345a7894715c211144598c77991a2c5a62ac5e90c9622da4a3c65f15320c3467f8b4e916f22fc1bc880d02163152186ca5d143a1f6c4b78855061a2b84222887f868e3412186c9d914ba119c50e812b061a21163ed896f10aa3d547c189771276086c1a38f6708aa114c403826680df20ec03780068bf31e2c38f416387e63f5a037c06f02c617e454b8fab1e7117e60b1806f073e0e5c2fc8ade90831924283863a8bf3296c4eb8cd919ae2e1c5a3416380de197c69684671f563fe40b1875b1fee3fd4186c4510095099e7e981e710fd012e19187db12de21541a680e501be3d547c18c0512ee24ec4ba8c771196202c40686d30da217e46f98dc316e2210444288ad108e324c7cd81e702d21bec1ea85b90b76080c025830d04cd17e616c82df05c6099c1ea81690eca2204422804a82c711440b1420985160f4a0b1cff9101a202c64686c30da21b4c58a85e914b6275c1918ffd02c6) (ReplayFast.packedGroup 6 0x275450c845100de2e0a041c6d10da6334c229808298db1b3436886d3064631b451c89f9160a34b61cf845117061f6c4b7896d10aa2e247ac83791e5a3b9c004800b016602fc1248b71069a2474110870698db31b436686d10da6197c1918d0913aa2864228838517063f8c1f983fd07f62d2c3d58dc31e4222140f386fb126e24346c28bad1eb134261918f7f12da2e24228804b10ff00e401d837e80970e7c7bf896f10aa301c43f804a85170e74406845308aa202419180e5208634244ea8a1916961ea41988c931a5a0fec10f8f551f7a22c42e98fef11920a2c1e9806102d134b650c89d5073a0394821812b1e4624dc48688b51fe2086c1a64d09873a03948218de319a625dc49d84c0868f1e2c391420986460ff4684406f96961eac104890d116a2eb47aa8f83069a086c03741638646058a104c6c30cbe0e740729043010627544eb8a5b143223343668b150bd21b4c3688b7104121e9419187a7168e0d1c0c183fd170e41041e64347968e28641ce80e520862dc46498937119a275432f83231e421bec1a3834d1a5a22e41ea8c2705123f7c3b9878b16710d1e4528c930646088410d828d1fde3fc41ea890902d2216c0058706810703941ce86d10da60c8c6f18cd312de020c42a83470699410e05380a301421bec09b8875126d082619182a707f6087c5d28fbd0d023fbc0b0820899a703941ce83231bc63e544b78977183e21546568c07069a086c6698039006e04ca820c2890ee5099e406844508a611541cf8f951f6a3dfc4b7897710aa24ec60382670dea1bcc0f38887142a16ec5ca4c6d814e028c52c88458df631b47bf404b873e21140254fb5873e1f6c5e88f829f2b0e7c7ca48a99e423ed227cc8071705001e454800709f140f614683d492af10043f782ad07990cc622a845316e1001e454800712ae2a841988aa71da21b3444f8aa29f170ca47c54a07888a40ea198c8a91562001c4ab8aa1154e40f41988ed087a3203422984550fe21fb437984c10802159c5cb433194fe0ea43ed896f119630ec32f8a2913d2269436186d30da21b345518a070d3e1a84228880b20822dc46498b9508021fbc15683cd07a20cc40b450418f5e2aac3b28dd9153d281e53f83a90fb625bc61d87ed0ef6281a81fc64f202540f65318ab112ae2a842f18aa71da21b0c3668aa30c8a3ccc19484510fb625b45c4903786f2042c31c4a078eb61d945548cbf153d255e27c8a7f12ae0e444ab8a7f154e281c1c58a9d08a2298c5588c8d1ec62a8a503cf3312af2a9c34d8a2913d2269453f8957156211445038985187624346c28c8d1016203464f8aa30da617a481b8a6306520de479688b71dce0434122864716e2215c7f78827153e12fc2fd503b87f240e60f28470a06f17a43258329116d281e2288a07101940ce5158017003600644a24a07954e1a6c3f8840308021fb4228880b154e1b3455185e90da21b4c3bd8a2913d226943d2903716e22e543c28aa9155a281c3eb4957954e1a6c51489e9134a1f6c4b78977187624ec3f887ed098210042019033101620343698957206f1eac557495796e202245ca89570f021d3c3d85033945227a44d2845508a62dc45ca8781155d3f263a78aaa915322a481983851f913b6634d8ed89f9322a47e49033951a3edc5454fc99152001c8198451206e3f2457d880d113e3cc27e4cb1906460ffc3498dc9130a22d41a5880d01ca3f247985037965e202c406874f0eca1e947988ae9196e2ca24c1cb1907922cbc3ad8b27206e40e461f898b13061dec3b28cbf15d140e61ff8b2f0eb62c9c58c90371a4e08643b28ca915d140de57d86931b9226146528e8aa06722a4003845118ae26f452085df0fb62c8c62b8a41140226f47be903314de40a4406503398ae32344598b08a0633dcc26086f51e8f370c0c68f468abb40ac06d855ca00b178430a455d8d9213043798b71172a208c2ae85db0cc937360d1815e985f2c8c6168a41137a30bc4b8900498d31a6c6e48985194a1f6c634880c9a931e9c58144ad8b2612b45ba41b7836e02ec0b44c95985a3722604c2dd051922a6454865f000e35245468451070a24ae52289c1140a0c8c1ff892b130a25fc45a88c906960f3c405880d193e061c05a8dcd03763252495c32307fe37243f7856d18121a9c0c58195079e24a61a588b511991a9e35388311251216661683ff0eb629144e083231b921fbc4b888cd10b20654617834a90b315b419183ff0d4e249c495892910fa01947aa82ad11620f4c0b48009001603043a7885910b53526454865f000e11446a48a87206240cc4065035870e2982819c3810d9a2a247998bf7152d40c64068f7d13ca289419183ff0da61b44818898512fe22d4464834b079e0f3440580b51f8540c63668a890da21b4c7be89e5134228941ff8dc90fde1a7c7ff87db113e2a5a7ffc32312de21544658d27079a202c15b8ffe9a930e146a4502d8032258a6a4d02d0bc6197c19183ff1efa40648198a03901a00166e486890fb20c8c1ff86cd1406001451e86431c9622dc06c8bae940718046a48c04800b1b4c1ff87ef1812372434f8f7d0646280c41880050072220c1bc8169117e232c1e74f7d86460ffc7be50198cbe0c8c1ff90330cbe37243449019101a40c402f89d4a06726144bf88b51192349c7aa834b079e0f34405880d0436))) (q (q (ReplayFast.packedGroup 6 0x39c242cc5f5073e197c495845510b120ee16f883a8bbf3ccc02585df13ca26845128451101a327c36987db1efa0ffc4b78c3b1b921fbc34f8ffe8bbf012c61785df08a2315c8138af8985f1a6c64a45df80963b443648fc3185e1f6c4de8a410bbd3f0e2288f7d0bea114480c4fbd8e463ed64f187769f2b278c38f4f7f8d3a039c69d4f4583620de279bc4451e470fcc4a74ee18e8e2a42133c5bd1b12064437c40bf88a22ee2025c04b017e2cc45468b2f1da21b0c79b82671e623b847da426794e22a34598865f1e46186c322876504cd3c8e2f186c316621ab43408161151a0e7c5228a0506462c2c36e86db1f2a3dfc4b7896d11962e247914f378d862cbc79b8f311e8a3ed63a78b289e8b2cbc770cdd91dc13cde0958b2f0bc61ab4340828b0c2e1d6c59384dd1dc31d945744deb8a7e19b205fc0bf1da1244612189109a630a2c3424d2d839e1a124dfc1e7108b213444547078df2159437a428b8336031c080408381061f6a05fc04b06460f2436186c90d9a02fc54b8b4f1646275c52d8b150bc61ab433f8cef02c21144405828b0b722b7c5a587a7168e2d042a585531bb230a44028851170e138c0cd86168b730c8c1f9894f079e13e646588da85171b2459185e30d9a2c543618a7b070a191414583fd90aa22da05fc6cd0d86012c05f8d31153102fe05f83a10fb625bc42a86cd0d921b0c025832307920ff45458a8905161904542875f15290ff605f83a10fb625bc364804b1f2a114440583fd0ec22c821fec3a110aa232c36686c306460f24356828b19de05841ea83cf07e220141fe8a3d0c82405a1fec2df0d861ab42f1867f19de35a436686d10da60ff44fe8a3f16e22294588828d0aa62e1c0fd817112e50ff6320876106631d9457842678d860e7c3a7876108a2099c7988ae71bb22c72133c32307920a2c4588b8904cd0a2e2f186ad1ad218443098cef0cfe03640cd80c702fa12c42b8834b0132022c1f88557170e201205fc04b000e205c14586890d9a1b4436986c906460cc47988a0114822a2c53785e10c8a0e7c7bf861312de25b42288b8301b221545c48f5906f20ddc1a68ee70012002c05f824904422dc4383891c86631a2436686c306460f242f18cef0cfe05841fe839f1efe0cc44b78a21147a215446586450c22184c73b857101b22d441f8834d100a08843cb8a4887fb1b0c67781610bc619fc6b486cd0792289c7998a8914c21f6c322896f0c22184c4658e77096215c407d80f107e205f44028099170e155a198c323073e3dfc4b68b8906620e7c7bf896f10aa0ff44658f950d861a2467781610da21b4c2fa832308a2202c1ea82df16e2218c452828d0012086c075834c87fb0c8c770428b8d9a1b4436986c906460ff41458a011a5a2a2a145c6cd0d860c8c2f1828b153229f458b839f1efe19144b68b8908a240da145c3fd0d861ab4677816105150ff605380a3108a2892145c6d10da60c8c14589a113ca3ccc3ed896f12da25dc4658b8912762e0c7738e77109a0fcc1fe83fb111622a454a428b86460e7c7bf896d17120a2c198c03900760dea145c39f1efe25bc42a8c0712ee24ec4b68b8911963e5436686d10da61b0c2fa8323137e114440583cf07aa0ff416f8b71109a2e5444581e711521bec2dc826796262bc47968dd904922cfa025c04b010a2cba104c68910a102165468761165901be191834b079e0f3406f81bb1f85012e191806f00962034404845508a611140428a2513ca2a2c54b8a870b9e1a2c54a87a9066223ec27c83a11afd0216406845308aa2024133839d010a26d451c89f9160a2be46f18f9512de25dc581885512761ea41048331172a3c8434686f2810b20341e5828b16461a7434c808484cf3ef440682670d161a7434c89bd14022904591839f1efe32948044267901a1114229845510120c8c1338b23143229645a587a90662334e47d84f98b9e3d1449b8935121a217c48385fb0cca12946f542679efe099c041c97712763dca025c6c90da61b444de8a0114822a2c57c8b2301063e547bf8fb5009625dc2298445066224ec4268f9b1116079c5908f210df501be03784f91da121463c58804810b03941ce880d08a611541918de31f2a25bc4bb8c1f10aa24ec603834d1ee6088410d8cd3109e02143d68d2110a13b861fe8ee089f31a2419186c30d9a13e454b8a87151217a4340816113ca268451286d10da611444058c6d1e6e2332636c3d5079e0aac16f8f9b16e113e663684f91f7b2c1465ac761160532be2b68b9489f30e7437680e509f2028452c8137195e3dfa27cc39d0d9a1b4436986c30d12197c191808313aa286458a85e90d02058427c880b16961eac5b88f9b07f632d47aa4c6d8d9a1b4436986c30d120c8c6368a3913f22c1457b839f1f2a3dfc2f4896f12da1a044658b8902c23c8e2288b831e5a3b9c1ea824517f131b632f8c6d1a1329643b08a5498db1b3436886d31a12275450c8451070a2e0c7f183fb1ff501be76883230da61b44366806f144a26844f28a97150e3ccc3ed845117063f9c4b7896d183e21545c48f591e5a3b9c0728b7316e20d340fe8fee80df1b44369865f064631b41ce806f147227e45828de31f2a11445c1896f12da21544658b8904120de47968ee7021a09145b88c93114a05a481e406f873a1b44369865f064603948218083169e) (ReplayFast.packedGroup 6 0x24ec69d8f7b1f753d560258aa714fe2ac42288ed10d9a2a8c7aa8ab114fe1d3c5558959983232da3d8c9590f613f4e36186c90d9a2a9455185e91fa61d8c54f4fd38c8e18dc283874b15553f067a18a9c98db0e8c0f2847281670ca41bc8f590ba602cc05d8c6d1af93e863c5892a9f2b12c42b884e29efb1a047b7c28b0c2d3d563b28a9e9e6b111481c4e719b621bda734c22f0e3d374e7e985fa98ab40946e44bf984323f625e1c5cf0bf5280e26e89a18bc2190430849298166046243fc219178521162f186ad0c2501be42281e880970014003804b00de2cc41ff8a8d148a2704502832310362cb4228887f15f6203464f880b0f5624a453883bb134225fc46483cf0376374c32f85c11e61268659587a507fe1fbc3bd877d164e24ae7ca877292530ffc191839d1d9e22c461f88c913160f3c6e481bb0d263fe2103c207051921fe1c2880d1a5a17d41ff83231256197c798864310fe39c46e4487f86461a243308e4b079e03644944849916a0d2a037ca8d148a281419183c9102a2b5422283f3072e39a446e88db116a232c7aa8d27079e0f344068c9f1016086c0dd82df17f10016191806f0fd60ffc0028a2513ca2124543869b1b9226144bf890d1192114462b83cf079a20346468c9f101606ec16f86c315122dc46498a8b0bd2058454386810d0e15cc3608183175a05a2424c00500de012c2288a9518ae2a2c2f189e513422894191880d191a327c40586c30da62a243d587a70c8637dc5f288571522143408588990fae033c49781fb049e0dfc4248c3b117d0016037804b000a114462b83ff0646280c40686d30da21b3462a869b1b92261461d8d85101621fc6e98a41144228f42f4864b070a22da6e9c32312fe23241e682df079e261445a8dd3011221345b888ab1106400c2e98fef02d2086c79a4c5598ae315457c4a0387fe0c8c4068a030d363b3c77bcb6f1b91280e1ce8a03064640ac62b89b513f240a2767c39d19ed31865b7834a940728e434d80e52085001603783ff00960c8c2fa80051da21b2436984511a5a31841c28f7d140626144bf88b511920d2c77b83ce98c31b241ce8c61140534b62f085e31e613186191839d20561b241ff8985131622d441e8dd3207628c44f8902897db137430a49518bae187a002c04b00de3b440028f310c862fb44a887e497db1b245208a01137a0c8c1ce902b1a59001636686d30d920ffc19185e317da11441c280051efa26144bf88b51b0a23241a58379079e02d408c8c61036d39c661d88b69ba700a4015834e97db178c36986c907fe0c8c1ce902b1ba61144002898512fe22d4464834b17d63d541e783cd01b6086c0b4888317da202c3d5828c9ba70c8c1ce902b0d9228544e88a551a5b114481449518776114462b8a6e9153029c79045b992a21e221e5cf73137e1be2037c04b0646001c1e58a99144a279440a8a83088a0fcc4548a870b721b2436886cd15162a242f4816314c2192c1c188b710aa232c7c1806f1015058e1cc81629153012c1e58a99079222a436186c90d9a2a2c54485e30d5a190c5f286810c26072c066828b01f605f2454c3cb000e012c54c85b9902a3e821e5c04b000e16e41e588a899a70eec75449fb8b9a187a454ced10d9a2c5c5a6845110161e943d38b43196e20ea1e5c323102a22a473883cb088a0fcc1cb830708de237446d88b511960d2c6938f55079e20344058c9f030e086c0dd86c90f5628045208f6e87972b3c569868b0d9227c45188323101a202422a845307961ea46698b70915327ec4544c119fde2472255c4ab099522a632f83231a5a3b4436186d30da21b34454844507e60e5c183880b08de1eac46e88db116a232c7aa834b1a4e0f3c1e680b5030e086c60848a986462b3c4d68a3113e2299c56885e90c9611445c186390f560e140858dc316e222dc1bc888510aa23147aa8f8312763e6c4544d2d8cbe0c8c5818a1514aa2b7453c844507e60e5c4068c8d1016327c58985e90c9622dc42a88cb1f0601ba4fdc39d1ba60e747678fc1191a202c3d287a71fc622d469683f302c627ec6938af715fe2bf410c8f389fc7237479b8d2c9fa31dc43fb867e9f8311146964ecf873a11444068c8d10161b0c3d38fc102c63b3c57b4fc195a22b642f48b7d8c8e2df26e9cb0315ba11140b145b98b723f04003804b102a0c8c7388fd1088a0fcc1cb8307101a11bc3618f3111ba2f946c28dd29fa3001c025881507922b4c7e1c6c91da939c659088e115b934b63b18acc992b07745cb49838b3a17122dcc4510b72260a634c65116a30eec3f24983991a2c5c40686c310162d343d38b431bb220ee3b18af48b731144405804b07921e942dc85e30d5a35a44068c8d0d86407433f8cef0c2618442b884b1051603ec0788b5102fa01a404c80911fa233c22dcc6ad000e012c40a85e30b7220ec56e45b98d5a16e4406816110b31b0c677483b8ec61d5c5668ad71033193480945df9c960a2c677455d8b46155a1cfcd2d0cfd012e003804b0fd620641cf8a97070a2cbc1ff83230aba11445828c690d3637244bf88c9079e0f34405883b1019157652c8a1913aa2cbc54b846707fe0c8c7e18b231e561b2462b8dc908aa114c4c2897f131222d4471893b17d60d2c7aa821b0aba40c21cfc04b0bbe27045228a8d073e260c32f885915f63a2c7fe845508a6)) (q (ReplayFast.packedGroup 6 0xb6c5b990a312110b6e194834b07f60d347c18015002600442e689730c8e26cc16d88bf183e180c262909513450b6e2e985d1065226644c9802506f20ddc0fe8fb9105620bc4238883115613140db8603121223241ea82db055142a60098011002a2484228832902a622c4851cb8906f2044c71f89728dcf1a8c3f6404b935611441948999132600540098011138643144a28c5707fe012c49090a31b922e0c4c2897f116a36144648ee5191a327c1e783cd12e60b7c5b88c930dce275c1dc90a9070e17044cf50a986960de40c381b68dcf1b9c85450a3802a004c008869b2146178c4b550c59356114419481531332264c0188015002600940088033218a0d941b3896307020fc43ed896f12da30ec4658b890fe23ff44ab83cd1dca327c1bb869f108e0b6c6e14c2f871230ba4d1cc6b134542868508920a15330b485450078d9e401a867c1170c4142a64e18015002600446178dc912d61a2450f85e31ad1104e41888d30825274e85489d2a19b00c401783bb02a943160a9803100664312865c1530fad432642d896ca18f107c1f349a782a600c4019842f06cd1b9e0a9838107121b9c4d350c5875e0d92861c41907cd43061768318a17f115477150bd87422f42661c7a9198542ee3d486db102115962b185651a9542e60cb81931a7542de3248638a16b1ea43688808a1670f641504c878db6321a858c31505f542be3628d88a15b0ffc4c050ab8b7a1bea0a9c01500260044011815312c642a63a98fdca14f115c773880aa14b0a743b950a3802a004c00886890d3635a44b550a18d5a185a84fc31f213b090c84dc44b06ed1c3e61d87ed183e247438785faa13307540e783eaa12f07440aa4e5d8dfe1c0441049c785060a1c174831a82a7005400980110046054c72e89c70eaa25543239090a12b26644c98025069a3e0c6905093877a1f8a846c69b1385285e50b834aa1031d5c4974fed860e27da6f8c7490045351e3408a1382c239da4e7c5cd01ca351c6a8415393761f540368035006200bc00a80130022270c7f686892102259c3668153139e1f8c30a88150ff626dc4d78a13128a420c4cf81f582be056c0e281f4939f054c4dd89c30022004c00a908112ce1b347f686891be226dc2e68023139e272c84689b31b1224dc618861f211f13ac847508d8d9a1a2400a801300223aa44a187e1102a1fec4d78a13210625124e7c9c3002a004c0088023136e1b3441f89550ca6250c4e789c70dfa423241fc5cd107d37c63288df0a11f1b346ca4df19376004400a80131fda42044b386ad124217544a1815313861b3418f8015002600446f889691a2320543f041539376270c0088013002a42044b386cd1fda0c7c3ea81530d5a393432686511242250c2ea8e5d211e271c4a28d51122e247c48e88c70dfa272c4b08d1109d614443d9873504863b5a688c381063e1ce41218d1082a7270c3668689006a00540098011006626dc2e681530fee1f740118723138e42444d984c71f3a3622848c035005e01c44c1c537130614ea841c1e518662e4a0a9c9c3136e17343668689002a004c00881531286420c19e908f863e0ebc6f889aea11b173418f891d122e3542841c015002600441998bb31289273e0198709139e1c7a840cfed0faa01b400a801300e200443f586c11c9a19344d98e5d138e40c63aa802282a71f7c0a3815321053fb64e18fed135e313c4dd4fed8faa35a44db801100260054840896713861a6c4dd8993006a00cc233802320621fb43bd877d1fd940c6366869b0b9a26144c4890d186224ec69d8d511cda34d43d59030a117216c4bf5081a11620548408802a11726ec4e19089989e26ba843c7b31e0942162d28684a10700c40178015002600440ab81550ca60ef466fccdf125d4206009801120ff10bc20f833ca0fb266c00a80130022044c1bc88c5112235447dd85d512d638d4490507b8f1e1e3403c507981fa0d8a3d0c07500e61e8283bc3f106cd41d625b859d0a2d2dd627984f516e941ce21a843700f1317640087ff0e3e06a462e50719c6a1ab440187ff084e10a42bf8078a0df173c7c7506d82e61a12835c4af0a2d41a616083ec975f2ebc45f506787d20afc1f75065992e0fb41788eee9c07112c1908e0316fd418e11b878f0f1a0d841b281a500f141865238019002e25925c6c21d1719417e20787870fdd41763808325123930861ff8693069630842fe505b875a335282cc1cb0245415e0e08b70a0ab0de4170837aa0a7036c193834a98fb184c30a81a918f9414626c89a0a09f006400d8040a09b1b5c3d6504b806200d430c50498c7616a447a50478daa2c32822c5cf0ccd2f460728de317a20d2a821c4cb0c4541063a98a8ea07b080411250158b9a1884602cd590fb5009e01480270c02301480a899ca0730b1418c45b9909e16e27c0c6950d2e3e0281bc97f11c61992467c8cf13151f4e61387d299ef0e6467b502b8eae2cea42ed02b16e11b7e42e86dea05724c442d50299e862b72813c4bd01b217fa80ec45320331eac4054c718f2a31c280bc73f15fd402601e80390c453f4e3a28b3e87470e8c5034f559eaa012c5538a7f155e3f4c76850039ff63ff44238fff8d3e1e043f64ffd8d42100c3f84c958b7a36247d886f90d4232527fdc4011ff31e0c3f74fe7986224347dd8fe3825a34ea7bdc90d1862) (ReplayFast.packedGroup 6 0x42a6002892111ae1fdc3fe86b72151248601189212196258a83fc64f02ad248683f892112e541fe00287d521ad2486002907f0d6a02542e28045007e24844aa864d0a712486002907f0d5a24844b286c50baa1a240118043008a362449b8c3119fa431283fc023100a41fc4b490d312422594851844b101f1b2440750b38ae2155215fc2bf21650b16162831aa1a70014402907f12d2008c04890d30d86428c6d050d78c863bfa86ac97111b9434e3ea868117aa43460ce817ca19b0af415050a3800a428a850d0a1102a258c01190cb800a010c0228747218b1ce44a050a99dd22582850c42f21422002852c1a303e5415e0cf817e9c670eac719458b8b16415a850c961210342048508962a1471e943d38a0f128142863c59095927a1d4c011509186c60d9c1d9823ca103001402188d7170e10dc01187930f16024c01f9091063642548408361050a08f2840c023210224f284ac00500461e2c46b8b87212225a449e909521030ecc8405095800a010c01187930126119c18d88d7170e10dc3c5893d007e42541ac827d210142560028043007e0a147535091800a10dc04880932122258c1d788151006068c0d3849506c60ccc23250918ea624f2846c78b12c14226101824ea0fb1b3437947f588121fd25c6c4c909862e32311c6230b2a18820dac1110c4206d40984325843a0c941a6504b822604c277bcef717d540c63da90a4a02310141118350a00b1754362861e9ff31b8c31c4fe98a2618fa7f0c73f00453f764c28c3106193c1e2ea8f069f4f16c429a4f078daa1882726c69b005e35a63e88b729ab3113c5cb4d4d8baa1b143104d2b8d36352a683c5cd0c45337e33f85ad0ee133760d981b51019328e23787ef193b30ec46d42e18d121fb216ac2e105aa11ba50fcd6f0c45275e37d858b0b7d274e25f8b8e912736146188892938710941b349bb8d261fc2008c5cf0d2617f2002c0111376270c0029088939710147d342af880a0d24157846e9367095439d49af8d36372200ac6c91881004e3229004802300440098015000a26bc22589c3101a1b2449085e92195267e44a822486eb0c841c18985131622d46c2883d069234ac1ba499991b630ec67c4205840a264e44c824e90f30be4231425f916a361441e834906ee097c36f482b8daa203236fc40908dd1b6e19083830892045c1bc421f843e40420a9c40710f102ce3ed8ca308e101c636d84ed0c3d01b61c184431a0d00d64068c9f0dbd00ce6338cf8805f1024072869b005d00c617983ee805f0d2c45a898519f100962e78b930daa3532002c0050022004c00a802512ce274c4eb88150fbe270c40a80130022005401789730c8e267a017c41f102a200c3448013002200540198e5b128a272c366832102a600540098011070e044c4cc896b105624842ea8621122e247c4638379120e02ca012c0130022005400289d313ae054c3f5802512d6270c01886430ca226ec4a181130d9a00bc6b485cb0bc618844908a1f122e30ec48387f107e20432017c013002200540198e5b128a1fac018865112860e1c4e1864313761b34089864d13660c843448cdf005e0054009801100660ee414180230486264c6c4403180da00d401880710c2a412c2f186be982304cc45e837a933f31ac66f49998d9a2eca012c0251fb9264e1bd8b89126500960098011002a274c4eb8025133e264c81889b29327194c84840258026004400a8033000a274c4eb8e5b128a03941c383211332264c00a8013004a0044011877d142e10442078c11069a087484687ed130a24347f485fc982322d44c2908d0fd926de12c8734837f11641bc81bf101926ae2078ff8934f1164087837893471f6c6ac862293373b0c1bd482b806a00c4256c6ad0403178c30b410d8d922034059c667088205841f4404b882a001e41888d2800b26ac0258007021a267c00a80130022258c4b389a7128a0e2400289c308a226644c980250fb625bc4b688cb1712323485f880b193e02ca002c013002200544d38945071211441948031005e25ac4e18005076e31141bc810b02b6191464689ba821b0054009801112ce04344b5820113850b6e36a88c511223542086c011002600544b389a7002a004c0088963128a00d40198cdd01ca0e5422883291332264c0128de312de25b442a8b89069a3b444058c9f06f20ddc0fe81bf1dce04345b889311821080601a8031002a004c0088ed10d9234b485040078022004c00a804b12ce26ac40a89a7128a270c00382db070e20ac4b9820112d6190c2f08e4c84030e1c3648451065226644c980250d16173c5b98c2312122e24471885b10260de433282011dce043c08684ac85b7004400980150096259c40a89ca800f004400980150096259c4d38945102a001c1c289a2800f004400980150096259c40a899b124238d44db89a7128a26ac00382db01ca272e67f899e905f1bf46b640078026004400a804b12ce269c40a89ab0fc60ee4003482b9356114419486cd20f90b6e40a8013002200544d3894506520b6c4cf8fe10ca617344d9882b117e307c42a85fd193a0d2a415c9c3077620544d38451065200bc019837906ee042c12190cd1056121413e800690571734366881510061a2469d8909113a33f430f8f0713950b6e40a8013002200544d3894512421144194815321520d2c1f888030d12))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb28c6c6510fc9462e36685cd0d36459c30f518985660ae423a51878ada159c37d50218da24082726c3991c9946162f18f68a3071df452b5181841608f2421c84322ff289c3ab8a569087210c52b517d8be217bc46b517b815a02a4143820b05093c861438285041608fa6abc4b50a2528ae2f687d69087355c384917b22fa210c51183bd0c9630748af4843a2fa1c248bd8a3b0896291c4ee809f132e07941c68c410da21b4c42188dd126e11c423982b106022dc47cd86fb0b7a3c8451b84071455210e1c68755116a21d44868a4704ba28dc4218a2b8c8e28aa667c44b123e30c441e8937199d45f68bf8a46a2f7291c8bd917d22ff313c51f517d91ee01ac87785e10c86392c27184af0c7636fc3f2517b91ee112c52380af015202340458067011e193460e90330a721f941c1832109d60ef45119175147e17847259179820245de06487d6a2eb1b345dc8d6f1e3928ae60e8a2aa2e706442384d4f8d863b42668c4091a9d0c2e668830aa2e3175436a8cfc8d2b1a5c34a8b949437135c50d516f8f7a1dca8b6c1bd0c4145ae05680a9011a022c04787db0eb21d941c08a4b144e0a1c11b9169871240ca8b3c835122d317e486898518be20228b2c40d22c71a943f851618d4613142fd515f815602a4033815f02ba0314083515d871e0df2839c30120e5456e29e877b0ee14566387802c986b30d42fd5155a2aa40ca8abc5ef0fad45561c680e508120c845d7914092571e944958a529e271eac789515388161e0c4c0435181ca0d42088c1110dba18827e2c5991f89322644e8c88977f17c45df515184620d9a8a7c7af101530d625e8c34a29b32f40084e318d021f5c1998e30a297368c513514981a638c48a3c33911ad45161fc87ee9a3b288c1c083a1075228ac51382371a39450e4288a52a283112c5dc513f8aa619fa89ec2a10ef144ee1838474a27312cc3eb51378eaa295a0f4c88503d144d60728a2299830d940628e6097a30e845e880e5198144ce0ee86f4a2631ab46a1512f815e02a426e8534a25b05ec1f64e33815a02a4046825b07260e3c1c48a27146638cc515512b993a11c2894c6e90c71449e0bd8684a24b096c140512387720a12890cebb04b1447e0688bc68e2f1c5c88eca271b831d8452b49a38d1235f238bc08f011a022c30d911d076240cc1908381015602a44d1810b02ae036438b8dc114751c5e3ed896f183e215470b834d097a1c5c10c87211495447605580a9011644624d1c0af01520e0452b87530ebe292c51b8c010a7228ec27585cd1345446e22b87ab102140362f2900c9c2f02ac05485cd0bfe03640728e16a22f090c39c4e01897a30d43f64de59bca380488b8a4b0c3602bc054806b0a7214ec27584af09ce446c3ed896f12da215444e861f0c4a1f44085880d223a3c74511511d815602a4046808b011e055c0ae80d901fa40cc1a682210896289c1db8a32a23702ac054808b07020e54511911982ba057c06281289c0302bc05580a9180214e429d8a3b09d612f42e69119122e224460f89770bfe1f6c06c8381072a380288cc5cd0c3e445e3668a46a22b33bc7b451138b7e1be2888c0fd0c25443e29c906b0a7544363c684d50ee216ac25d510b88662e1a884c4251d25441e41e846ea20b069c67389f7803e040a27cc443065227dc27c83cca2070a7c3bb50fb86ca0d840d290faa2030ccc1b090ff8842108c03c50fd866a0d941b0871f0e4206942bf90fb859a01e280cc6cd1012187c2cb84ca85af0b5c80c44038fda1fc43c08403108d43e61d983b500a143de20e90f582e606aa879c2f908ca02643dd50ef8bc243ba878c5f10dc605dc34050ef8c8618422eec581035201e22edc5db0bb943b61999078865f241c3329045101a164c0dc80b5030e0b94426885716e2220c413893102ce0cbc48e50eb884e20027b0c66d0cca06e40c58f60a1d32e1c21b8802a1cf095439a45b59f621bcc37a85b5031e2e5a872cdd91806074c09150e3985a1fc4059c6ed016543864058c9f19ba0b645b850df866e0cd450783331e0a437625a873296cb11445c183770f4a2d9286dc0f701fe05fa842c5e3210a33ba86cca230032006c00b8942905f0c8441750d786420e0c1bb50d38b761a6483e50cb83c61a7437a50758a7641d429b50a9834a040283dc36501963982839c305172d254624f8950a0e30234045808f0b96178c30f86c51ed100160029070a0c70014839504f800a413a638c00518e14046002907a9dd300147744f71800a3dc27fac00520c531760028c5c98fb001463e4ff1800a3fd2680c0051a01335e0028cd69f1b00147c64f5d800a3d72674c00519d13c960028f24812700140494ec1800a3b02048c005012101060028040812b001404a4043800a010a77fc0051dfd01160028044941f00145074e67800a399a73dc0051cf539860028e6099b7001466d4c29800a30a25d2c00517492f760028bdc80f3001403c4b9f800a2e7a5c3c005170d2e8e0028ba29087277404f8997009b03940f28325202204dc7f88843009934be3ea86851a5e1a1a846c1a9033e0faa01fc00500860114846893d007e1ce44a090a90c9a1d044b150a9800a423402180450e72250449e874312a924862bf84e2807f001449087d5215218442bf908d09c6011401f8539000a02542e2508da11a2482862c6d51011) (q (ReplayFast.packedGroup 6 0x234045903302a6145451d8a470d3622d461889cb147e2e4c69d8d4b1446036425e8d0b0fae023c046808b206617c44f9884314960eec51984090642375a685ca3f1086292c52380ab01520234045808f1ed235340858155077a3eb45b7cdef0fad272e047808d011640cc0a985151476291c34d89cb1b9e2dca4e5c8b5106a296c047808d011640cc28a80ab0152288c325832122be0eec5198409069603640ab810b1c0520d628a8a3b148e1b1e34d87f282a7145451d8a470d360234045808f02a6296c363903307121fce3ed883512dd1b1e28a8a3b148e1a6c4218a4b015a02a43f68985194a1f6c1c0839322950dd61ff8a1682a70c7c28a8a3b148e1a6c046808b011e054c00e801f01920cec0678337145e40cc1ff87f3130a22d41ba8a230b6703941c3834a86eb210c52580ab015201a40aa8157077a194c11d8be282a7054c1998a2f16de023419a825914ae383c5c1421b87f23fb20a9cb6f148e145451d869b1086292c046808b011e40cc6b881531446039439084bd1f7e2dbc6b888431496289c0a98a230a2a28ec047808d011640cc390831f1d9e0ffc517833911ae096426884af146e1ce43a88a4e82a7023c046808b2066145451d8a470d36086c51987f5130a243445a815284370eec4f941538a2a019c0838b6f1ae2023c046808b2066289c18f8a3b148e1a6c03587eb0d82210c52580ab01520e144f983bb146610243fa89cb02a60d241a5821b01be0dd40ab864b200228fa1bac9891276291c4ee809f0116265c085814702520dd42238449088628bc19c88d7093a208c4108b71108e16cc37987d5148e0234045808f0d861b1c31b8f69096a19fa4f9c067020e02ac054808b13e52dbe28a8a3b148e1a6c05680a9011a022c04788592066342c51983b9050e08643f68985116a35845b78a229ac30c7c6a9c3871b15342e047808d01162164819831f0a2a28ec523840916fe261445a8d0b07020ef40178a229a170c7c05680a9050e08641c1834896df019c42c8107015602a404583bd13e7457c8cf81548a3b0a148bd825a8a2b210c525851514b623dc4f98d731c9628fc28e8a4f1b7228dc2778d0b0c2e135c8d68a23011e02340458859206602b405487d7070e350c46b825b06760a141408a2f077208645198beb16de2dfa6a1c843149602b4054822b04260a02685ca47011e02340458859206646142f285e720e2235c48b917b18760ee470a49f38a2a296c6b991ad10b2019c08085e722ed21664218a4b015a02a468545158a2a1474527808f011a022c42c90331446291c6f1896f187625b45c487ef081e401c3d6c6d10f59145628a851d1ae6210c52589f30456235c2f380f11c66350a4f9c51d149e35cc05680a913e60a1c4218a4b02a238324f9c51d149e02ac054808b13e60e046a185e70bc204a43a6907f146d350e616851d149e210c52582e10c2e13746ee49f39ae602b4054828690b3210c525851d149e383428a88590c0a389242cc84314962d746b945158a3a293c6cd88431496135c6b98b5d1086292c26b85e50a2a185c308801f0a3a293c0338ddf020114564218a4b09ae14746b985150e42386c3278a231c0a0b846b089848a2b350c28e88431496023c28a89f314a5147689788590b9646142f0851c90b335cc3eb91b710b2007c0108d53067935866528de29aa7210c52587d7011e02340458d73236e40cc42c84d7003e44bc6a983db07c235844c29115194a36fc6c08a5a9ac3023c046808b206635cc05680ab00ce2dfc3f68a330d12124430b83b70201354e4218a4b0fae023c046808b1ae646dc42c84d7003e291c89780671aa644543f686890d1e184430b8f6902021a043228d60a22b007c51b8985194a20243d287330a1a46bc8b58a5a9aa7291c046808b011e1b0c36686c91aa6445242cd14910b228bc19d914690b3291c046808b011e114462b8f69191a20346a98858a36f210c5258d1f09ae2d72685c2371a1546d61ff87eea36708dc8d8c3ab06c146be4218a4b011e23dc8d7861709ae235c2888b66a35f210c5258067235e19443068b5d020146be03387e5183a0ef408051ad8ca2468a28eca47147e1b3451b87ed130a2624618893b0a3944be6b9884314960234045808f1b72300426e912f14b6193c3908b5d0a02288c10c822b20660e5446b8de30bce25bc42a8beb145e46ae19d87d69ae7289c6b98dc114b535ce5138843149636e46b98a369b7f23dc52386c30d9a28fc72586430fca36fc5f251a98896435a8d3c21304b1469610582589893090c62451a3877a1f928d0c3b50fc9467e3258128a33b083411e4007800e105a8cdc64f0c25466614f8772a30b291c046808b011e1a6c34791851475465e00e820b1cc146562f685eb11ad464e01084e6a3230c841bd5183988a0dea8bfc9851b0a0dea89bc0d907e20d8a803ca471dd60e844ee809f132e1fb434f8b950642269c8538b7099f711942484843908633ea7a3c6190c2617942714843908644dc51b4481864212026b5c01f0201210e6b58a3b108628cc64783b922fd35ae4218a33148e277404f8d6b149e464452f91830d361fb44c289891292243449d9193146e364c51f86cd191a34d469d86f50982401c1728fe71e8d464e05680a9098e17ec3e6871904321d7451383b9050d46464218a33102a31ac8bf518f8d36) (ReplayFast.packedGroup 6 0x288c06c83f1076e3afc71c8490974f291c0358a37011e02340458829206602b405580a902a61a6c3bd8ba712de25b460f885517122fcc1908ccf14460edc14382850432090c1a680d91d2e3afa667c08f011a022c41490331086292c0728d8b17f32fe4301451d815a02a4046851c97e7023c046808b105245a25d3c08f011a022c4148d812065279e42a8c1f011e02340458829206635a46c549dd80d628dc4218cbf1495272e26e861690b3215460f808f011a022c4149033148e277404f89970bfe180c3e886990d3a34841a6482990b2296c41489e710520e044218a4b015a02a46d1485990520e044218a4b00d628dc47b8d8d147e21645198bf314be054c5e4877b12121c7c44e823113962e9a42cc859144e0e2c4144ba79086292c0358a371b7228ec41483811b1a28fc2e680af0152187c2758ba69053210c525806b146e291c6678a33105236e45f983af1476297c6c68a3f17921734484889d1a06187c8478843149601ac51b8829199e28cc1d78d8d147e2fcc52f8bc9121222746dc8a3b1a06054c3bd871d0b9a02bc054808f20d62e9e5d385389a07210c525806b146e20a46678a3317e6297c0a9877b0e3e08c41d78d8d147e23dc4e5482994b6333c519806b146e210c5258d03147e37946b084dd09a228ec6b886591a3e173446b83ad0fb608c44148dac9ae3296c51d8a3f199e28cc52380ab015237943ed865912da0eb4077889d1ae20552681c843149601ac51b8d031bd930e661c85fa9bdb01ac51b80af015237b2701c4511e5936de06c8362999f36dc51f806b146e02bc0548ccf1bdb14ec29a862909fe3892667cccf14b636dc51f806b146e210c5258d03897a13742688a3b1a3e1f6c4b78c1f148e0234045808f0fae38fc2e58d031ed136de6678a5b1bda36dc52f4ded999e296c4218a4b1bda28ec3ed896f12f2307c41e8d61097a352c3448ddf1086292c11b871b144e20141f88425145e3fb452b4ded999e296c4218a4b00d628dc26e8721046e44726f0cd1d147536de3ed896f183e2f260a9877b00d628dc4218a4b0e3a2f2426e8a3a999f01ac51b8db7147e37847548cce9bc328fc1da8ccf9446210c525806b146e36e451d8a4714ae044c0f286cd199e0c326dbc843149601ac51b8a47015e02a4046808b011e191c29d84d11a3e38fc00a8f689a3b210c525806b146e137468e4dad9086292c390902706c92f264218a4b148e054c34d877b1792352a6b9c01d0462398269fc40919f70e0c6d6498d81b2180a485c4b30bc2138241acd3f069101ae4218a4b1ac201ac26b8835131a1464034806719f644c4402890b0e3e35cc3eb8e25041e10e419d88d69ae717846b94d2f86721f5a67dca57131a206c4218a4b1ac201ac26b851919f61e943d38a4f1c12023c399889f0a2133ee035898d1036378452d8809148e1b3444f8a3e80d7294c045808d011e291c6b084bd14ae16f451d883500d6146427084b119f63da4259802100d21ddc15087d707ca34ba67dc6c90b9e1a2c7ce86f2931b20d45298e03011a01a40478cfb0f7a26343b9821511ae0cec150498d9ac2380c035851909c2023c0468cfb0f7a210c525808f131a1f5a67dcd6100d6146470184e11086292c6f6871f1b6e179c3eb88f719f620543ff4db79086292c47b806711ae08c46db86431c961f941dd810099f702b4055808d011601a40338d1f041e08ec46b83b9067610f467d4e039086292c6f68d61015a02ac0468069004212c441a8e0314a61ddc15082bf06660f7c38f823b07721242701d1391ac1377e41a871e931b178c4c64ddd8bc21f5a6ebc6c90d1e1bca6dfc389069536de04780210416144439c4d73811e179c2f2851111ae082c39c4d619086292c68ec8350e39346e1ac87d69397291c046808b011e1b0c3628f6922fa38c241aca530a2b210c525877b0f1614522c5c01d020114560a98a5e85ff192429d41538a2a28ec523869b106a054c51f82ff14b6295c4e58843149624346a584bd0ec22d7451342ff94ae20d442c8a2705fe1d8c51b42ff82a628fc17f8835075e145451d8a470d363aa451187ed0d9a0c0e4c28f7b1311054e28a8a3b148e346c52d883505fe0ebc0a9869b06062614486858b0fad346e41a81530a2a28ec523869b1086292c05780a9060626144868ca50fb6346c06c8603097a45ac51b853b0e4219241af8d1c9a370e044218a4b06ca08dc4f3c393144d162e4218a4b0b9646542fe82311a350c0e0a98a47011a022c0478eb31c7e3da217fcd611ae626146528db71086292c41a8515148e28ec34d81531ac235cc4c2890d131224ec4c5883d05fe08c41818a3f232a1f5a181ce19148d0bfe42c8a27146628ec52389dd013e265c6df83f10fae172c6eb8365076a288c0f289e70bfa17ec37d86f508e20bfc18180e30ac62e542c54dd78b962f3451d4dbf80ce0d841b383b51b373b1c0814d73948e14548c78a3a9ac320d41c08a331086292c05680a91ac2296c1d2914a9ac328cc42c838b144d20d641a85151476291c34d87ed131224ec4c2890d1ac20e04047808d011640cc28a8a3b148e1a6c1c38a2322be194c3258a37147e352c3668e53231535c6085830c9ac3023c046808b20660e2452d4835906a145451d8a471a171a6c48689ca906b145451d8a470d3620d44e5c9850fd920d641a8a5b011e))) (q (q (ReplayFast.packedGroup 6 0x1dca70dc6370c7e192409143d780ce10a421383d700f22e942a586829c33067c5274e17818a048a70ac1d51de5383e39c873305ee0962706c6ab0d0938263ab8a809c0b1ddc3b882f3054137b639f8ac09bcb019c00c80170036248a431c86310d5378617882a09bbf1d5c5454dc180ce1ac435990631dd136e603390e90ffd36b603388151a01368e15c8b949b27019c26e90130e3a1c847148581059601e26c0c6cd1b1d35c62d184b50aa935a6010854f054535861158f169ab70cec19c8944949f072c5274d578da62dc26a1c6930fd930360b983ec860b1cfc55442d588160c14237420392f220f44b68b8912de232c61d83f9065231e48a28ffb1e5a0f3c1e6856d0316211c16a82031819348e09080909a43074406b427b80ce09ec0284d1f88a20ca41bf4d1d8b9a3662681c11b0121333e7f386f499571d5454f4c218c8e0afa600c25305052fce090817701ad2f46471880d10121994172859319e92f261948a9a975f15cc2ab4ba78d8a1bca5c6c3831a452dd62e68b65a1161fb252fcac715821cfc5614a5b8d0e19fc0cf817c94af01cc3604a53958e1df45604a4f819a05f2525ca9d14c62a6c523c38d140d290e3a1873f15e128fe0338017209d28ee3a2873f152928de76c8afb0d262c62519c11d020e057a293c5250a4e160a517ca230d0e19fc0cf8a278af21b02511c59b0ade17124f3cba10d0e19fc4eec19f0afa1b024e7c1e518662dca45ec1a5087d04c61c18321022603940f28bb9117a04c24dfcbaf1771265e03380190036005c4b344e78a6e14e42bb84e6932b013c1434947809e0a12495c2f700d7019c03548f78eae2a4246bc32916c9146e3e6851a90e717347a9485984ba3d5241ac5cf10691ee61c691408e2f0c8438b47b780ce066c03c46bd8f6e026c3dc46b98d7201d435e458f8baa163a421c02b171920de01e8b74906b0c8c6104829867e3d522a0c54122191c5e1c389ce8c67028c4df451d996e3ce228ac9c9148500be1cc802e878716b47864207855a081a1e0c2ef128d0afe2d18d5682af085415f4153841a4332057c0cd20b102b629b859d0a7502ae0338019002e006c4a040a980ce006400b801b12d1023e41b808d80ce005c00d8019141d022e0338caa80d700647c64069960e0c3458b406782a6297c034808f011a022c414903300d628dc4218a4b07060c8428a8a5b00ce1f6c4b78c1f10aa347451d80a90c9228fc6b084bd1a961a246ef808f011a022c41490331086292c10c871b106902a60348467105214541e18a23011e023404590330706296c3ed896f10aa0c844218a4b015a02a40728d8b04321c8414384bd10b2289a033c0690a2a296c047808d011620a4819838300d628dc4218a4b015e02a429d8539180212f451d87db12de307c0338507147e1c5c0938e1680cf14544218a4b00d628dc60080af015214ec25e83c100d2023c046808b105240cc1c18a5b0fb625bc42a84d10a720c8423380ad0156019c835851d078618cc0ab80d9020e0d3400e8219224918ce08e863311ae350c3eb43c180d2023c046808b105240cc1c18a5b14761f6c4b78467144e0f0442c915f226914564218a4b0a2a08646ef4515948e01a44218a4b011e02340458829206601ac51b8db914760c841c180af0152265446e88730d163da428a8a2301ca07946c5806d117228bc6568131022628fc3238e3f0a760cec19c84d111ad14560348a471086292c0358a371b7220a4329915f077a289c47b8a4f1b2628fc22586cd1022294c28a892a932b023c046808b105240cc4218a4b00d628dc6dc8a3b064201a41c180ab015222d46c2834d1b160364511865302ae042c6ad4873948e01a44218a4b011e02340458829206601ac51b8db914760c841c18937132a288c07281e513ce308c37a88730b96173436181311f5628fa4cac8291086292c0358a371b7228ec52380af0152194c8af853b0a720ef425e84eb144e23dc5278d93147e17344ca8d4a91ef1d2c52b415380d2023c046808b105240cc4218a4b148e054c204877b13ba1c7c51d82190d36027e6638cfa80d3023c046808b105240cc034809f070e288a04fc069070201ac51b809f1d52296a034c08f011a022c41490331086292c0358a37013e296c6dc8a3b1466291c03483bb14460c8407288f714be054c34d877b0e3e1c7410c84bd1f7e362a47bc09f14b628cc4cb88f7102a27cc51788291ea927ce20f880280d3265c04f8a5b146601a46888a5e80d3023c046808b105240cc1908843149601ac51b8d8d147e36e451d806902a62f243bd89130e3e30fc10c823b1b1600744f98a22932f210c525806b146e027c52d8db9147628cc1dc8d8d147e173405680a9050e0864047808d011620a48198a47064231ac40a8ea914be288c34d8c22813f3784047808d011620a48198389148e28cc4218a4b1b82289c5d38a5f011e02340458829206602b4054809f132e2fcc344868b0d321a747b487db12de307c42a8ccf04320a1c38f8721076e145425e8cf114462f4407282b50bfe213c2e588d50cfe353c20a4ccf811e0234045882920660c844218a4b06920fc48a14bf39086292c047808d011620a481980ad01521f6c4b7896d183e2e245f98219050e1c841db84bd1c5a288a5f9c855011e0234045882920660c840358a37015a02ac4f3834d0692) (ReplayFast.packedGroup 6 0x2c5a953c335066e3bfa952c1a703520d9a946c09925194a8e5568dc915894a8655d811314c94a7e8be9200a53b2ae44148aa0a5370fe4567529987fe0fe454e5297958231e456b529596564a4e3668b10a52318f4527868693bf2b2c5708b43169a277c54c5289a4924a22947c099039a33c4343528d81361192708d0271c214a2e72f87f0a51330ec3f68b48a50f3a5c1b3479b8be21e6c00b5285872a29ca941c2f90ee14a0626b91ff02f6258292ccbbf24b249fe5df92610cfd449e2f89126a4fb2cf43d38b44a4f745f46d3c3371b4d49e63f892778d362c028f1c32323c549d631f86370c9602ba939c5c90b5d49c63dd808ca4df15c425884e0a4db1d1c5a6526b8f4e2b1a934cac910522ac2933cacb10522aca4cecabb10522a8a001c003133949969188abb1aa22992931c32307e60f3a603cc071351498667884b10129497e2578510a4bb0ec41b1525b802e008a92cc5ef12c1495e5ab838315bd495633f92538bde17c404a523d818e48f2928c5ef0be2024a927c62b0a21493619c82f524970a6410b52499d462d22923c80d101648943d39226a48b0be41788772a48720f4898524183aa0734341523f9eaa297a91ec19b02f932661918c98a4772b1c56e8aaf165a058c53c52399606173458952379eaa2b1291ac5cd162148ce6148804a4632aec2e68ab8a437486c57e5079875a41e2917c3b3225d48b61d98360a4572cec5a18745153148a658b86cd1661487690e8b0ca44f2ca43668b0ea44b2c4c3668b2ca4472cfc2778af0a4432c543668b2ea43f20143ff841f103948763668b26a4371a6c593521986c20d9c1d88102a42f1a6c56a5215885201e2809cf812025484e199828aa423092c1bb520f85722e5a7f0cfe11279483674b8c0ca4170bd423152098396033409452078d5e392a902cb430d262c72901c33b07dd44fe2f7913ea40308dc1d5836893870ccc4e151ff8bc642146788684a3fb1ab42f18ff10ffe1e2c638819d034a42143428cf10c2d47ee6a585fb0b9e2c228fcc4cd0a6a15bc25d446d80f245f423651f7845230028fac57d22f947ce3eb8335066e01128f8c22b17c547be25e8b5ca3db08cc1b451eb9f02191488851e981fa004a8f3c5070e7547965d08534a3c70ffc8da91e1919e0f3a8efc6411b25477630a8e290201476e18a827ca3b3058c53a51d78d16273a8eac50d0089474e2048470a3a324ac39c51cf8a1a1cf28e6c8951095472e2a98e04a20f441c4c551c98a1a143c8e3c0170089471600d8017003225ca8e1c761152147060d38102a37f3e0430951bd850a0a0c161831aa37701cc11e51b998763aca8dbc2c3063146be1188364a33f140c31e51958426083c14051858b0220548c284970926068c1dd8079058236bc1f551858b020b1c03c908d05ce0c626d2c3b90926125418b81a300f111b607c836288d31b3434d846d0fe211a43ed897712763694646446988d23232236c69b0d9a26144c48ca512761f6c646846d0de919ae349866aa2fb10b42158078a2f7392c87781a50afe01e2870c0fb00f11cb63968680995f178c677872d8cfe05cc2a580788dbf112c396880a8567102446e89850dbe11c45bf8cf9056643840c88caea2d71de48b4c9eb0781457e2f785f11281452e2378371069145263218df697cf109c5f35147872a0e3c533514390021ffc35a9026a28308ac3905135902a3dc2898c30718d944be1148360a24b3cc4406511d8efa1fb27c4c7351f121ce283fc2310e453e062f0907f16251a564b78c3b203a1a547c087a90daf1b5c4044f8188aa3fec7c08dc308051a5680e896f18763fec4068c9f0db2370c5b8869508054456118871ea0ff17842f385e512e61d4c3b08b0d151208ac83f429b85360062886c389154543fe3ea822d086a0d9a78cd0ff086a10dc78c50ff8faa0d9c87f8607221731c4402510187da07340bf50ff8faa03fc1b350fd883a106c03c50fb900a43e621490e9884e01e2866c8030ffe10a4638507f8bc21d7c83f4f1980f231c478c50c997c21dcc5d182cd0aea1e8a845c753162541fe6548ae4a0e308ac6544cf59016327c67a43e387c637827adcf5b151e1d3c5994f5b8e823d6a831cb3b0eb62a6282ccb2f0d162c8a033c0672215177603385dca0af019c87c504f80ce43ea819c067220140b603390fc800b019c002502780ce418a638c06718e1404603390109dd3019c7744f7180ce3dc27fac0671fe931760338c5c98fb019c63e4ff180ce3fc27e6c0671f9938d60338e349a03019c6804cd780ce335a7aec0671eb933a60338ce89e4b019c792401980ce006200bc067002d006e033801a9ccf019c7334e7b80ce39ea66dc06719b530a60338c28974b019c5d24bdd80ce2f72028c06700a1014e033805297bf019c5ef407980ce01e25cfc067173d2e1e0338b869747019c5d144138572104a803c3ed07ce073482b50018b9a43243ed45d18ba2174c1254fed80ce1abc35580789f7f1f542f285e706ca08a40204fab859208fa7cec07502053e36033906310023dee16583669ea7019c00d902c9e73019c733879e9e1b15fc2c086169de7019c11b8c7f0e4215fc87d4ed988962b72753c5ed02453a5e03390fe9c730b3416583689c67281c64e91449c6303e41d68ea69c5b019c29a85310ca60142101cb5f0886080a712c067170e)) (q (ReplayFast.packedGroup 6 0x4a9a8fac73f1659476e8f4911123ea41e2128c25123b550ce4bd827ca8630e24687542f872a29e2a16c29f042d50ae5a68ae126662b2aa14ce89254d509e39f8b02a84b1cfc58954238ba603a2888c64f22214d8619c9360a8430ce41f642f185e20fa26a2c67f1a8a1a0aa0fc0d91a75418600d9060a83b0074081541b974a19bc95c541982c2498aa0bcabf06462a9aa0acae50d9a2ba2a09c0a701461bea7e0cfc11535504687e93eea81f1a7c3c287eca81b1e945c1540b8bc618423c3c42104660ccc1b044018f0e10043f754099876463aa03c7ed236a4c62a02d05f108d472e01091ca844f089c14a82cea8072b0c63c8ad8a207152c88153b192d61a6c4b24d2186764ec46908016a80348342a58776a41b0ccc9068078a7ff17a40bd833b276231d41f786e3053a005a792c3391e494ff68818e9b0a9643f29fdc33b276116564c282b3089a1652657cfed195d4fe67688abea7ef028c0528472a42b4fbc5f39214a7eb409c40253f39b861be448085bea7e33a5c19993ef87d20f9c0b993eaa7db1b443698b71172a1a8420687f0a7d70a5c03c517392f220f44b78c3b081a45cc3f8519d974a1cb28b1c54b0b05356620891628c3b0af48ce4595a2ca356227bc6a521721fc2254c5950c3a12a427b53e989fe01121d2c3a5074e29829f3c0f704014f969f28239174a21429f2c2c90f1608c4813854b1c094f8e11c8ba510094f865c18ac6a7bf0e5453153dd8d4a1a8c42353db8aa64eec89f93d98d0e067c80853d781f20da27b7d3c51fda3dba9eac389153d4f4e2f88df8a2bf457c6fc8940a76b178c07f93b4a7a30ffc19183cca79f0e4c54053cd88962b829e5c80d10123b643d3935aa79349f440553c788360b041f353c59fda33ba9e1c3e10a9a1a1a896c33b22594f06666823917494efe94a880ca77b17bc9ddc55309761dc42d59348a773440c14f82170aa21dcc9dbc2f70f794ed67f68616a76717bc340867f02e6151c03c53b182f62efc83383e90d0e3fb40d485730d812de65bc809488db0eb42364f53802e3d4a9d7c5ef0be202429d6c7d507dd4eae84686c0a753006c51f8fe8a74f184430b80fd0cb54e962a6801a94af01dc52b53a3992e0fb417882a2a7430b2421f539f9a762c429cec3af13fd4e6e2f7801b02f21a1a9ccc7d50cea419a9cbcafb0b7a2b8a9cace9706664cda9c9c249150d4e4645a8d3ea6f34a1c19982bd26f14e3e02280410c794e3659885bd15e94e2e87e83eaa713252c6a54cd7902a335a9c3c2f305de1cf25e9c42717a54e1637086e300354e0e2d687baa7031fb493bd27716554dfe1f382e709254df659a8aef0eba2a4a968c83d16922b6c5958a77155a397c962894ea1a3434496850e9900a134c874537b822646429bcce9707cd4dde2258adea6eb310456b537395a22b3c6aa8a66a6e324dc37a536f8b9a33f29b6c38f07262a0a66fc5ef073e337c97a801aa6d72abc5898b0326b22ecc53c4e9b86723a6a1eec3dd0eed4d5e19c9356a6d349f44045367a6a6202a9b2c17907dd4d8e2d485ad0e794d861498216a6bf0ce49aec093012a0244938535b88962b629acd33916054d3e3ea934ea2772d1456d913b15254d5e14f83eea6ab0ccc20c9078a6a7112c56d535198822b6a925c3330452094c925534f80320944925534d8cf60fba925d24b00314d2e881809526931dc497a87bc9d8b026c7625347827212429a2c5e325a6184a9a1c093012a02447f0534190522abc7e38aaaa67f178c96991ff19e24cf604c923c9b774bd466f8dbaa5f34be457f533ba6062c5a99ccb4d0d362cb297cd2f916854cde1b38361076a040a99ac7d50d0a0e7c71753338f4e37d272cc2491cb14cc63f89299153633e455a532fa5324c2c54d532d866e258a995cf431fd62022994cab7088a2b32993c19108e94c962d48512a6470e245565321958e20a4557531f819a010298ecf55157d4c6e91392ec989717a4625531995962afc34d8ab8a62f2b0c2228ad8a62b074c0e58682a6274bc4404531181f6184a66fc55119bd4c3e55f86cd15753fae7f58adc89f30c1c27c530d879a06e40b44c0987a630241e7530b88122ad20ccc19d03314c265a48b11165634ac58053078faa3c5c92853059ee62912981cb0b0d362bda980c08d1e2a283a97fc0c500814bf62218acea5f73b4456252f98d362ca297bc3ab06c9405e80b8afca5eb1dc41798776a5e72e0c56052f1a5da1e9c977ced1158d4bb67688ac2a5d7089c13e4fe1802e02ac00c8fe09b7f36fc55752e9812e1ef2973cac71b922aba972c17701214b8e3be91b4a5c308cc1b052df8e7e2b7280bd01716054b762d38cf0a5b7112c55a52d987fe0f4a96bc2950eed3f3e0b681771f9e01e296acd3515a94b4e33f92cb0d093f3e7e78090a5a348f41b34bc986422f22967cb11259b2cac9628c8ca597073c91e52c988a22b2a961d2c315814b1e565844515c14b16562844515b54b0e2218ad69497292c55352c19b122b3295fc3af06c54af619d833912c14aee1c48aa8a5730a5c3bb52b788c64a3e0ea928ea56b1f5c19d83391dfd120658b8ab3090229f2943c333250d491692282970ee61ddc2a887bca56719bc3b885ad0f794ac61b08369066e040a957c7d710ee0cdc0484cdb902a336a956cae315f6362458152ab8dc20062954cb070b9a) (ReplayFast.packedGroup 6 0xe8ea7483a30fbe192ca8493db070217a491f946d0fae2f8c7f48219041e248c4a293b11ded48fe91f8b00aa1353a4a82c64729ff206c3ef4ea18e3a3a8425d53dba7b6541459e53dba9d20e8ca7f8d8d0bd251b415f8ce727b55416a7483a328065414a7f5507890e0a1aa82c7e50c96363402995012a07540c3a887491529540e578874b150954068168237050e0a0c18a825aa9ff53fc968d2d1158953fea7483a31b1a17a4a3687d717c6083c19e8fe98bd2034c0678c751fd14b4693e8b82a47f4b4455f923f14e14b4634d933125a2262aa7ecadd005e29e2a7dc5750e3953e63a58a98a9ef1d2457454f5a9ea2bda694c5d91a5140b6118902ca9eb539455c54f38e962a1aa78c57d0e3953aea758abaa9df0ee4a5554ed95fe2c0ca498c14937f03941c389bea9d353a455f94e7157553a6a748b0f29d73f1c58954e9a9d2539c59454e9a9ce3f1c59654e78d9a4bc469a54e593222beaa15d42b1685538e3a58a82a9c349bc7da54df9cb20e3453154dd969a2d0ca6dc74915e95366937871ca9af1d2456654d584622f8aa69d26f29a34bd40a98776a99f0ef43f054cda53253262289246a5332afc55d86cd1da948fea0b9299138228145228ad5247e2a9aa5dc3b51d5152ae3a58a80a933068c0eb548d877a3aa2098c1311535509e8d08aae9a4b0ca41c68d24a5cf13ac2d88530a58f2a043ae8ab6a47f1114a624e5987060e1c53349df95c22cc456583f3291a29f41de89de9bdb2cec9738b4298ab1d545344305860a2aba1d1cc55247e0e8c81d94ba874748fc8fa83a315962c1c57092c71bda52aca648ab29bdb0ecc91543a3a47e47d46f683a329560ef491d873f29690e8e1c083b3076a39641d14c5598aa47d2a01c81b0fc147d659391f5165148fe1d783b9247d315662a9403166521ce4e48b0f244e17345ba861f098221caa01cb3f26361f94323875515d9315662a933996764b9e39f8b4c98ab500c62a85c125cd4c5e191838706e94b9e6f693170d364b9c3d3873f25e54b9e5e48aaf14f24b9c1ff838701ca318262ad3391d524c5c34d8ded284e509439f86cd155e29e49738c551fce2612a01d4992805532e91494a99ece2022a4cc7e50c8e52a415f85e910ee295ca5091cb1bf24d0aa13d4a5243a2022a01d4991bd94c5ea138afca07717a41c08b4325f24c5ca01903b1876192c1da8bc9116d53260b183bd14f9396634d94c918f226144c58d85107a281c72c8a60a9932b5c3a28a82a98f217c15954c587320394424c8490565530e1648078a983031c0cd8102a97f192c8d14bcd863e1f445e68362a97b32f47265393959a3f945335083a10629f281dcac316862ca456c931714ea500c64e903a87472c1c97e8a8714d62b3c9c988d9074552ee56192271e862b62a5cc751151d52de5c18ab8a93b2aec57b8b0b15a2058c536543ba93a2cfa7f8cff12876409a8eccaff15562ca48ec8ad8a4772c0c76c923aa96b2b5c5608aa915fa2c9ca468a72a9673d5456154b18fa617ea66cccd7102a0ebc66c842f19922e9441694ad859638e4a568360a95f2c9c3a28a8ca95b03240814e61845239824edc9db21ad0afe2f486810cfe0afc93a54aba64252ac6f6549da93a2cdaa55c73f10522aa2a54ca431669529e17a825aa94b1e9c59b417d8d0e27ac069817d25d3026497454a395962c1c5988a7d15c22acc9638162a8b3516453e54a18b021e8aa4fc4911035496e00c925aa7b717a4a4893db255e1f5c32591f319da18fa6b9c3351ae552763a18af0a8af005ca2b4ded9bda2b1a99cd33915d62cdc57e8b272436487441f8b0ca6735094a13873f26722bc49128baaa9335264a4dd21d1da1526639f92251da1525e1058042a92317a4a488638a92b007c091549388a22ae2a48c637057e3862a1dc7952875523e1c28ab09c3319fc70c8686859f08d41674673974a19cc3c992d6a91b110c0b1484381ce210a5bac69b16e9478619483f9228a110c8f0548b974a1fdc11c8722a9132b3c54e8d8b14cd521e2d38556a90b08049da8c71190332044025483967e2b7472c8a9497732c445dc8a76a9032cac0f28a76a8ff39d4402547d8132007c2a6817d0d0d51ee4288681059251e60ce8078a8ef152c3b854758ec22a4aa39c5ab0b4e12ec04a4e1b89fe386aa38c5730d0151be52b8680a8db44fc52b93d8a8d70af45c853d98aa644fc9ec91caa8d315444f554678aa2282aa32c1c703a2057294bd2970fda1fc4529877d07f22b72a31c3ab04520da2a30c11728612ec62a58bb0a8bf0c5c248545d958e451456e545b80ea16046a25459960e2c5c5c98ab2a7f717c49fd539395724e4c79654578032006c49e5455803e155aa29d2771691337e2a98cdea76b01cc9da435586aa371a4f7c5ef13dd047608e80409087037c4215451a5a60802a27cb870d6651365d18802a897184ca05828b23fd512640e87fea88f288c2e285a10ee1511614b912ca8871ac487c8800a8832e943fb8317092550fe177821104b550f63278610a8771ac43ff519b8bc6466aa1cc54b21f150de5c3880486231e4c04e83111c4a1ddc2d387bca86b10bc1b08369066a10bc4028791170e1e4c77e80f325a6154c8504efd82e63bf490652b1875610bc3568ba50d6608cc95852a7888244226e0cdc11b713b362208ecca3b719248f491db099e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee49ab4c0da5aa532c9238441181a1f6497692b721fa4fbc18f833b24461decaa0871f012a024c4f1916ea4471b345ba918b0e562022606c7d925da303419d83390faa532c96a8cdb24465456a8a89650d86154caa08687277305cc8084c0d8fb24bb496a8c0d2996336c91192d519b61f6497695150d864adc87e93ef08ba116c830855124a6550a95bc78d0a964adc9299348a447173434d8e010d9a245c49a86211a6a187c37a810b0f4e488c0ec8c8326d5440e3c69102981b0a7c11593b912be404487e8c0caa8719fc34381730d81532e96a8cdb299555062a98dd11d921dc2a9fc2372459520610c8718a277262c41e8adb290244eaa1dcb352a5250eaa22c32d104d4eee93e8810925b17344964efd8666109477e944517ce024ca9f4efd974a33343c88efc97b71e8ca508bdaa56717bc2a98dbb27764bd495989e6aa7f0244231553d80ea54f29cac71f0e4215fc9ca953d80e61e7aa9dc333046250b29e0c44b248d4d2e3669350a41b0ed490652b78f1a152c97a93491b764acc2a0868702f64d2a906c3331d2e40cc1b1823901f201e2896c78d24193fc61998ff1084a54e4a9d87f70d662e949e093370be205ec89684fb051e4adc392553b884a333463887950f2e05cc90684fb20ca0a6423181d50132390aa9cc78b27821c7a96ad2d515a22c3c48187a7162549165d2829725724914a9bc67707d54b5696a8b29189e2b6296ad2d51ea24b546278feaa9b353643b852d592064b52a9ad067054553e61df87e0888f53e45a64301888e0c042395533a44a3b64408553199d61712417cd5d14c51b7e19083830dbe20baa97c91515f554b661d87f4aa5716ec34f86f31b621fd2839d073107a11ca0f0c69d03c21bd2a12d425161d01364868875116a0132a94c73f1679510ea2187fe860b0c1455555278aa64e6aa92c5530ef1531e52b94a0917b0cec70a9067117a035a935c80d101211043d28f24905f0c842258383298d1ca669a86cd0b9a1ca44174d4f812e05e434086870ae6246452b86c107da069c6908d4f0aae00841514d4f8aa60a7c048417d82fa353c56186c324d5548e10d8a90aa43509458652dfa5be2b5a976d2ed2a3f2b249108ed09c031a6c60f8c3b1c0234aa996c2370e4240b477984d1265953ae11b902d29cf0a1c14182e904b5353e6a7817c9d7b044c75e52ed82fa1b0c97694eb02fa1b0ca73551d82fa546e36193caaa3336c46c45217a28a485c3f655179b1e2cda36fc6df213549ae9358808a9cf539ca8acd8f165925ae00b801b12d5544e39f8ad6aa233d94a67950292ab005c00d801912a9543e3c58c5c92d700644b5550d8e8a2a4aa85c01f00420cf26b6c57b0b89175e2eb84f31ad953a63a48af2a98b0c5c11a8994a917136c03c548581ce1a742fe5441969e542459c432f8b9e0cba9afc4092989100e7fd8402937f0c844df5211a91652128fec33b26bd1ff63fe8e7e9c6310b4718466b8b9e19aa8bdc5dd22f533a68fe8ce89ee70de408b811524210f467b983d0809b0e64026432f80520cba2dacf730b69384687c8e109dfb3bf403c4d2182f634827ebc3991fad146e01e851a93b70e0c4ed4203871e080a9d1c5dd28814dfe22d937ea5230ccc9d151858bd24a427f0c01b1fc1432614f90c88ffb1ff48c24f8d80ee3e32718c0731c6141961999064a9bf0cfc42c548ba9163fc25bcd25316f14de603b9378a67f183c99f54af804247c2a48c0211c1d2e9e3458ba686eb0c8c1ba4b8d86422e327cbcce91f2d50a63ea9428a3b717848ed52d986464b62917c335245d45ee166917aa3d7186c8f54f398b023ce2706c5e31c19502e23394dea4af1ab4a05524f867e495a8d7c5a9249d457e19a91ae9ad3026c6b451058c1e44126adc3331ab542ce25890b28bbb0b342ee4995876e26527edc0a3014a11d270cc6cf03be1bd26dbc747158d248e9368b4287472024395900084f702d4604417d87464b446d694e90bd209ec6e094ab10ee3864a48864b0fba0afc3448ba50ff61fdc0be8fdb295e457c55c8ab514ca2adc560892303ca131c2de83371b6d457e1d192d104f652aca7485e910ee370470c82bf0fee05f48af8fdaa95f2ca4a57896504660cdc1b0515f9f8e457a6dbcdb717fd3f6e1d192d129d209eca55943b1c3317a432386390fca386482b8a23174214ea13dc3a325a253a46d6827b2922542432594b524763f6c994c755156d355e7cd8d5682fb17a489f8553239638fc359817ca3b34ca45748acd153e058c5344fdb87464b446d694e904f65244325923b2a1252d4228873f23b109ee2f48dad0c8e18e431b87e50fbe386427f8a232a162e847ed8145077e02bc13d8681174a1fec3fb8227271e033c71f550b8f161c7c71f80cf041e0cf2a84c78b29a71c74a69871ea9d30e8c9688dad299952ce1f98cfaa9571e2c9f2871ea93b0ef41da9236a8db17bc5f14c218c72308431f4fa789d63e9a9edd239162629e49128d50a7632bdc5678d2514d548fe2ba879ca07708e438f4fe98b4614e277bc73f14e53abea4e8aa2993b17bc3434a079d5e2bda4a2d4ab158d0e8e9ed83a3075e0ee4a5993211eaa52aa1d1d3db29d217a41d189450fba5244a1487d693bf31e464e8a06928b0e8ca7487df0c8e4f6c1d9950320750e8e9ed94e92a1225141d187dd2921251658389df1565) (ReplayFast.packedGroup 6 0x38849178d8d28764d0c63a462d8c0200bc60683b90bd2363461086e10dc64d0ca1d87e51a5e192c316862b00a6539c11a8ea112c20cec0bd801705e2035c20e8108a8132acc19094089d434e1422d85e9270a3a8418a84d5050a43f403c82ef02e60faaa04cab31aa629f29a1c601005e1b8c37086c3181a17a469794091fc33f8422d829d27fe4d0c2a98d9f0ef1506e3aa8af4a81318042f48d2f005e0ee46c687d70fca0cec325910300a643f4a73823500f205cc6ad93bd88b60a741f54d5b8dc61b849c289551be202aa610c601005e0ee46c68d5b287618041dc8d8d057e30342f48c6b0fca34bc32580531842116c23e93a984b60a12610c6010bd234bc52b93fb2752048c610863f0d0e01140b984af0d824ede2c0871ca753026404b817901224e6c15185732715356e300802f181a0ee46c682bf14ae17a46978d5b2812014c9db4c758c0217a44f3802f057e531c9de934327fe05ec22e845b18ea4ea2a04c6010bd234bc0178c0d07721f5c6c6833b057e440c9d1c6c102e61a1c6108553008130361dc881519ae107c4f98f63174a4e8c18b8c0c8ffb20543fe89f2a7fb13447d642f185e20fb29ddc69b26bd3a5677f81231d294ee62f492750d0d4ede11f94e6a6bf52f467c4fd99fb2180a87ac0e5026d24f62f486370c7224f428190f4a6730c849af52f98d864ada978c5390a6e15dc2e252d5a9062b1a95ecabf15f62b545388aa707e633da95bd2f11da24b6c408402f805e5472959cacf071a29aa922c3b329d547668ec8ab69fe32ca45218b2694772b3c6878aa0820b01ac8de402f8c0217a401781051fe2192c1b68a3aa457540c59f8a910ec62bb251dd27d22de28ec580516f92062b5251dcadb16922ab451d94bd14ed43d60578baf8d0e2ebc3404ff1820a53fa51dcaad081249e2082c02f0c0217a408291ab14761804323943a9ea319fc2d786b10b9128ee01786011476384436181f69c2317a431c893d015e048c343868101322eba51dc02f020a356c59a8a3b1679356ea5f86009a1f0e0c6874c9b846a1c924a1c0e5182107de9a993ba820b00bc58086010bd21f5c19d83391fe200bc4a18d5b0c96041470886e303ee4af49c28f5118e21acc64d4f518d8625a45d286711ea22f4a708c6470bd20afc3588fad24c2138434384af24e9356e300802f12863fc42f487d706720cec6ad86e11c2217a43eb833b06723bfc7f8896918e205cc3428cf11f5938464a186010bd21f5c19d83391dfe3fc46ad93850d8600bc3588ba51c2219c414783eb1ea311049dd4d5b8bd23bfc31b8967895e3eb24a1c6010bd21f5c19d8ff112ce192c32381051286259415f86e303ee25a46388c9b885243d24b4c71d100a135487c49658d662e946388f0a9287014c19d8339063e2f8c6ad8965008625a40498943046a112c8de8fd7174a1f7464d49678bd21f5c19d83390fca1f7c77f83bd020a24f437181f7024618ec257871d18e21fe43fb90f4927b17a431b8639096a02bc343402f8c0217a41b6802e86230b24120402f805e0c4430085e9127a34bc4b34ded85da0a124b3c5e923564d0a49ec7eb2566531ca8d913e925f15fc2744311805e1804188922b1b7617a43eb896706760ce449789410e8a24f2188c02f0c0252fc6f683111b77513ca2143118c0200bc2f487d70672342c3ee864700a6539c4bd823f00e61e4c95c83111c4a15449db82849a1717a419c833b1dfe259e2a98967170e1fdc836496799be506c6e8402f805e2bfc5678b0311671e9c481402f805e2ca456a8f51120500be685881b0c0200bc45994f8805f259c685881b0c0217a43eb831f299e1f7c3238dbb15b22aac0178a749b7736ec54e8ff7120536eea7e8c150896535a4b3cd0b103618042f487d706760ce4881896716862cc45a685531b021a2436081730d0e54445598ae10fbe29f432380e503ca2bd42de8bff097a18ac25d4d819b764ee43424d0ba2061e2c87c924510091ca6a9b92b88c0318043948cd9a84a2c32606c49b08ba4292394c60125aa1f6439492ec92e731843f847d38fa62dca394cb110e522c3c58987a70faa0ce419d92b712e51ca6881916f2821180639492d5075e1f64976833308320d8c06c8c0d19b2180480b91f516662cfc5a192f90efa342c69d4601981a4b54394901723ea0ebc3ec92ed066610641b180d9067e119c1e48d810d3634ec4848c1f121a227449a898526721cfc3f68785244a261434d87f10fda3eec98286011c6e104a99cd4a51a69360696a872919b2303499c48739b4a1ff2394cc0d0e524ff48fa4729981a4b546d691f5202e502434d85cd0e522aac5998b3f06421df4387918f122e24d44c2890d10e51ca66c08b370e522abaa04cded181b4b543ec92ed181a396c1188239075e0ccc20c836328121064199910327de01e43db844108ba116c0d394f3191a4182a79c55124a61a12a65c7e10fbe0eec32b4c0d981a502659593fda4fa34d2606c7d925da4b546068aff04de53cc5814c0da5aa1f64976910321fa336c6068b2915562cfc5a192f9244e2ecc9358a75248e34d41dd844127de0cec75490a315da55046c4877b281224d2606c7d925da4b5488190fd22de4fbc19d87d51d363034a8a52b78aa655048088173244730f4343516f8882491a881d103256d303696a87d925da491c2208c0d27fa)) (q (ReplayFast.packedGroup 6 0x4d9404d80990d622e9427493990fae0ce419d91fd28e6142c9d28f50a6cb214c39494c68ceb00c49258674a6032d9c65c524b813602642f793a50cfd19d60178031051e2efc054867501291c5e1908aa88ceb4ecc129937c87bb1d5c549428f977e1ecc89f8f25012900c61ee93fb015200bc14794c70e2e474490a850123fa4d743eb89690cea00c43dd51d1a7f6356c8188d61803600644b5c04512d51c5e05483dd051e531c38b8b3526a248943aa94148e2f4fec054802f1ab640c400d8716851f0f749fd881b005e35848e887e1242a14048fe935d0fae25a43dd930722aa0a3c0b983e706b64e8290ac7390e660bdc3dd51d1a3a2144425a85ef0cfd47462e383dd015235843cc93fb005e251c2f7868102f2006ca48919d84aa1ce24a3c02f23fa4d7427287d7128e1eec8aa828f260e05cc33e83e70b06530a6b0d3fb005e356c89f896b008a2f4e79287b5003125ae8e893008e2f144498087b5003225ac4aa9061238a265ca2b80230d3634721eec717005e0f745d2872927321f5c8fe8bd317ab1404a484bd381521c5c65c43dd8e2e02a40178bbf07ba2f543ea85ef26ba25a43dd828f260e0f9c2139109048125a639a825704224d9404649478e7a4c0410893648e2f25a40178717174a4e643eb872923fa14045e9873904aa4e6a394c6b121f22e943598b87052e1ca238bc02f12d22efc1ee8bd50faa17bc9ae82530e6a1e943dd8097051e0bb492583e7128e0fc438b92151ac24674190891515451c5e5678ad115aa2a7453386cd0e2d35866b09215aa5e2bda6b0cd61233b2c2c5538a71089626fa6b0c915154629b42258fd697ab1f5c33f86811ac247f21eecbd50faa48543c8854b100a0f743414bd58fae46745ea8793100925a601780a912d21acc5d293990fae0ce419d943b22c64ee45e9cba5096a19dc3998bd30f754ee6017939b04aa1cd43d28adb276e2c4c48a8b2ca76f2cd43aa8aeea72b2bf4586921d13f5458e5c38dd092d32efc4b485ef0cfe1a046b0c4b502f22de639c892b0e6525a62888b67287502a601780a90bd234bc3eb833b1842475439c87332772524412a85a70aa61eea054c02f12d2206c9fd87e10152026404d93b3297a35842828f6516f2023c5b3820b0f664e541df4d618fc21f7c32b94a5076a533c48c9120815300bc4b4881b0fc24fec92a8f6501520efc19987d70bde458c9f88d6109b64eda8b1d39504624d726b0d3f109b61e346759162815325a440d802f27f649547b28d3d1ac2295c48c80a918ea1c7c38e822b09a24d72054d3fb1ab63a6c054809324a3140426889ee9ac34fec0178d611c8605e4054925104aa34bc33f8739096a024a6b0d3fb1ab644fc0548d610125495601787e10fbe195c1da94cf1b7600847d684d5290536ee288944f17c525a601789690132026c9d994bd1b76141404785a124aa52e47168bbf09b62de487c8ebaa4ab259412992549b77026c6dd94b9294952f62d385a30e6552e635890f9224152965df867f0bde525ca3653b38e6a16ac39c4dbba95e25949298bbf0d0219fc0b9855124c24b7a4b4c02f12d252949d995391b754ece9d98ba51d424e642689443a3fa1f5a9d9ce4302e631c438e93b3100936ee6dd878b0bf2510c3fd89e32a6e1ddaa52c9652886390c0bc817324e231c4928871d1a5e49faa21c78b10a21c749d9c4db21f125a601793b3294a25a4a9c9442a94b00bc3588ba51d42520e270925f292125a65df8e4302e631c438f871d12d2497ca27d4970e71390e3418e430ae253eaa21c78b0bf2538438e53b3805e52bc4b28bbf28764ecc3cb8968a87714440218738928f0ef44a3542585ce0f9a9a7c74b152546ae8d5880c888f111c5a15251812e026c928822b269d4eb660c87789ac30ce46b08f2496f32de4268809499970cec6654c85990a2baca5c8b32a7470b2c11f5155851e4eb434050d980423eb2147cbbf05320a3c9d98092815302a44cb91c512d6455486c5343852e40443bb52df9d421c742ba8078a5572cf45a2874915dd16ce19085b29def29d477b8a78a3574d6c76c844b2a25440e96f8ad89fc333742384ea18e420b2c38e4e1186420e0c4b94d818be246aa6adcc0d02f24fec9ab8090981b025c04c9526927b1104405417d8132353a017c02f02f918063619312857f4b24405402f8c0224f437186e1057e00bc32385e91b1a34bc6698e950fbe0cec0bd801709060bc249ec601057e191c606802f19a624f215fcc0d057e2e5e361936892c327345088a51172d18b64e28a0914922e5a15fc9610c020afc52b8c0d0c5a50ec63a85e91a5e1f5c199823b0e3d31d62c0879e98430114020863e981b18040178961181a31d461086e30c8e17a46978cd31d2931d632385e90c6e18e428184ff1a5e17a49c792ff27fe116c6904c218dc61b849ff845b002d30364b08c0d005e18042f48c210d861b843718d2f1fc1308660689610c0217a46978c74981b18044b085e91a5e440c3eb833b181a1b8c370802f1842110422d801b0046428c4054c218c0225842f48d2f22061f5c19d8c0d0c5a1b842f487d706660cec6978fad1ab649bc14e93491b0242348084c0d8c0217a49d182be92c318b401786010bd220546d687fd1ec646ac22e845b12c2191c74a92ab1c2125860178cdb1b5a50ea316c02f0c020ee4606862d0832) (ReplayFast.packedGroup 6 0x514c496427180621c640bc81d5117a4d5c9d780310cf61c640ea8179117a4d5c5c281c903a61b8c01789690fae0cec7608553073e494413884af0e421c747d690110bba0ee484684910ed63b6a138c28f0e72524425d83b909aa1f9487e86c10cae12440d3827102a925a601887190cf607540bc88bd26ae0a3c361896901220ceca0890670a962f6c5e9cd9f0ee113a62be84e892d322f42a980310e3219ec0ea828f187922f6018871903aa05e404b802f12d238b43ea88bc92d3025c04c87bb067225a245ec0310e321b8c017809703aa05e471691fd067619ec1478099242a13ac25a839f14ae31d476f924917a51c66018802f0e3222f42f785f10bd23b0467086ea917b00c4017834316f23d44375472984b24d8a38cc031005e0d0c938891905e61c643ea934c8e3334bc01780310686246493882f3199636ea33dc031005e1c6439483390fae19ec89d809703aa4d5c3dd89688e53360401887290bde17a47604729917a360438c8031219205e40ea809124821ca46455241917a1c64864802f1b02024404b87bb242a1cd428084b504b20e7c4b28674a3a32c4c91c861ea19300bc6c08dbb006122f638c8031005e22f43ea867b219244ec04b81d507de4d5c10891638f761cd289dc019053224641f750c9917a308401748bd9a5e22f27a8c62b0a1a4ad245ec719006200bc40d88bd0fae0cec69b8dbb0dc6495428084d113de48526ddc6eb23aa2de245ec719006200bc6dd88bd0dd62de448c93ff23a922f66dd802f06da00c40bc88bd1a6e154c61ec39f298e1dc43d28c3c917b074c0ea88bc9c5b54d41f742e985da0ba439a42f385de0bcc39a4dbb8062353e36193508e3300c401783438b5216b4399422f92921c641a1885e82fb3474577403182fa00c4220822f1a9e00bc04d80992766094c1058e2d1b7632e2716c02f28da36ee60c808e99c315446704d4f9a5e08ba670c7b317c119ce04d809908c50a4e14983ec845f00c4117817c858b142c25d422fa4a636043eb93c3012905f6018817d06720084117802f123211740bc881b0ce617a43ef87e107020b1450792150e6a1444291825304160844329872107da49245a483f122761fba162c02f123205e422e80970672110414f83ed058a338492085dd0eed338640d802f0bd2152c74b8ce118324322690ccab155d33863f087df004200746dd8f65077e2d9c129822b0a520a02339c36d1a9d05f6018802f02fa117448c417d845e00c401789190ce648540be8c218bde17c469b417d82f200bc1b6817d0d0e12d48fe467382f2303404885f10ce524665bc808b17be1cd2339c02f06da1a0434389190ae6154c3608d37034e0cec1ebc2f11a4108be018802f045e0ce43eb83d7141e1cd4045845d02f219ca507c2f90f7519ce0178031045e0ce43eb83d70486094c10883ed07e2109498043d786720f5c339829f100a0fb40b98b86845f360469b85ef0fae08bc1f086b30d0e458c9be496b8d36462c2fd84c715c9149e09281f903ad08be33f868102f22de425a8044806300bc018828f27f608bc2f485270132143c31b863f0c96048a293c22f0bd234bc2934675a76e2d12293c02f00620a3c11793fb0a4e19d42f489e727324d9a33ac5e927f600bc7a894c70cfe44fc3b48f251841149e2f4828f27f634bc33a91d50d02149c90a422f805e00c414793fb045e25ac507936523a24ecc0108ce11d76094c87e85791972141471651d1805e494c9ae89e716ef142c5bb4a0f8136295c9d98a0f18ea1c7c38e820b0afa0a8c9d54a0f8f663c94399850b141d25ae4b5802f00620a3c9fd822f14ae31d476f9249242a45562758bd2a2470ee412a831504fd3b7e38f871d242a12bc2be91fd008a43f476f496b845e00bc018828f0a4e531c8e84527851e47443c69011282205cc84687d50eda1a1a147c7fd04832054635422f806200bc5df822f0132026c147924b26ba0904a5e8527011e251e3d2872d965634d4588452781521e6427293b31d7643f42c185a10b3a1cca120d24b177e00bc9d994bd292e3aeca52872109b643f2117c03101522efc017872d0faa17bc4b5935d045e1e644a3921512d21cc43dd82ed260e0bcc8aa83e70cfa106487e841b0a4e448c1204947806202a44b5822f0f321cb42f78bbf0b8e14444a3422f805e1cb42f78bbf12d64d7401880a90faa36ec721921512d205cc27587bb260e08bc03c84db0e3a1dec5e94d5b96e62a8a5e9d3a1160125ae396803101522efc0178d5b17a617bc4b5802e8e5b00bc33f872d26fa510a9d0cb2b1622462c5a4537d896a4852396c031177e00bc89f872d08363a6c69bc043008a1ce2054c81513e500c601780a9006217a49be8d3727f6531c4f393a510a64e829d2c02f006217a469b93fb0152279c9be94c71ea24e86697939994ae4d748ea84bb0ae61b04846938705453d469fd85e91ab640c400d8019184134de017803126fa17a40548d370a1e18dc3238f509a6f1ac43948e3f1a6e0ce48ea9214a6fb17a45df93678d0219d63eb833923aa49d2018c031005e026c04c8675011e1ecc3d29366a6032ab456d8b4526a62a4c18389da8ceb00c4054802f0cea1a249b28f5116922cd4980850b23fa1f5c2e59351244a50546cc8b00a60302a47a8802f27f6026c04c93010bde4e944f384baa6034c0404a4f51805e))) (q (q (ReplayFast.packedGroup 6 0x1e2020c3b7009e194c09f864f0c9256248fb959300820264acb83f1085e47e48be4041809e0edcac4958f027e050c3248653147e1414020917d2b3656541b4559ba2fa04a419b8c512b33205c24d4041ab12013c0208ba0ab1f095418a8284a3f3042c08d80910a0247e42f7958eab2f04fcac483b7009e47dc0a183692b0228fc08d81d101221244280959584d21ce25d0c50501a3170c29a4041827e5624ac983b7009e47dc324864f0ca613342be8041066e03440668c5106c62e841f8810b0d0a563aac9d29f09b62d72ac7d58f2b232cec5a68753169d563eac589851862563cac8875316462c546a68b2eab232c845968d4d1625563e58d8b271a9a2c32ac6c985121a47ea7d3c68b0d8a3e9aac5ca370fe1562602783b72b0f54043298b52ab0b28dc3458b24ab03026c04b8315050a022c2485515876e013c78785390a6e07c42bb91eda2fa47b403c54fd823651b60f78ebe9f4f25bc4b68977183e227449d8d4b200a1bcc25e8fa6971f02dc0c98b8e800b4ed407f8075000a409c3ee8362a0670ebc78f4b6986660d8c81980ff059601e210ac21516d21dcc2ba877893331024183899908dd097e204844b19f20acc12f898aa8d70e6422587b924f73614159521184261f549d987350f6a1da41cf8018a1a31ab455e86c9157d3d16a3591ca9a9f04ec31e487f90fe2d1a4a0c6e10c56485243fcb45169221fc6a795150ec21d1c7a2842f242243445488237075648041b0902d0192314c4a050d1ab023b149c1927b0fb625b444e90d0a4f70e0481689b7085e2d74710920112ca3bcc74887d525a54846217955d16ba388411b92011d2251b44b292d29e8b1d1c3af8b3d15de2c0455683890fb625b444e8f44a1a32c047a2c6c32b023b1458893830b9a3adc30f41b383663d1243fcb492a2a353c868875f0bc648443ed896f10aa2ab4577832110fd48461c4839527aa53f453150d18d5a178c2179211100a137c26b8e9123fe1c6c638927b21420e7c0b9833521a121fe26e872110fe12b2a30c45928c1560e36192faab031b842839214998b077c6628d0caaff0e3453d525b8036496aabec74715b155ee3af8ab6aaf329942d98a9a87532a0c1d48a668dcf1e04373406f860e091c0378472aaef2c9c3ab8a8ca7634a9499b4a1f896a1442503caf71572281c50f93b0aaeb12f4301555994ae52848e552fda5fa3c8a85bc11f216d4f769d795589ff7555c56344039ff64f74201557384220962791cafb159e2a847918a6aaae32b743a98ad6aadf0e2455755638712558aab6c16907a509361268b28aad708dc392556984623082ab3c2bd0545559611b83b106c11b2e1d894ea89eb13d4365556386424002683c03d0072341c4fe55619b86208408a86228d971b2c4fd555f9c263082aaec75f0ec22a12a9ad3af1689410612993b29d633ac45a59535166d3ac67589041152d556e9d78b4b2ab32cdc9dbc75915e14ebe9db93af15e52dee57d8b7b164d386e00f8e1aaaaf4ca45605555957e110c56a555385ea1cd29dbc753276d55461c48b5aaa9f0e3c56b554d8e8e2d12367c6cf219d479651191e4aa972b1c3a98ac0aa930fd45ca54838d3617344b7896d12ee329460f889d127638dc69d89fb1f76402437986f50b12520aaa3cac72a8b1d1c5615543a6da1f6aa41c1b1025a18ca998c69b2661510ea2194829caf395c55f51d195e2394c8e85397a72e2c0aaa0cb2915f62ba49b78b0aaa6f2bec69d8b0aaa37546c34355358eb62a529bdcb1714fa2acc1d0937aa49f493c5ab8ab0aa5f00ec76b89fca7bf0e249ef5527819200faa8ec33706c5546e2d184b5175d50f61c494c291770edc45d4f7d8bc650f47be5515968e544e5a295118ea62cd2a7ec64f1b2553e60ee88a8a5134a246154f7ba7ea409c7bd54f78ad2158c37954e18a0212eaa61caaf0ea62aa2a5cce631009529624184892231520e576875916653df62f18f7c9a5334a448e47039b86400a2ebc7030bad4ffe59f93ff1585515ea2b94830e8e2bc2a41c74d28af2bb43af8b3ea7f71d1c9fd4ead862e3ab2a21c74128853c9e63880791e4e2012a27c0fd06d1510e3a68aeaa8770ec477953ff9392293456c820316854fee3a68af0a7e31d1c3af8aec82ef05dc5d753c3a97a33c438e953d25bd4ee68a387daa76f1d7c57553af8eaa2ce29d5c7531675395e72b8ad4884303dc2104b7796ee006a9d2c339007d4e8626b8d2f0fae0cec69b4e2383de388a9ccc75f15dd4df62808530a6cf032419e5365a4aa2a9a9a6c1e308e11086199928708420af41f6530795ae1d5456653018a221cca92ac32108124952835d06b25e13dbe2f18f6e9c2310247084c6188121fd4190838318c149c63448612a4ab31843fa5241967e2bc43a88a949c13382456051fd8eae2cca89dd4f71651439e56190c98e922ada6f6c01f00420cf46e34105820a24ac6f64f518ca24682760c64d1b2537c63268c1c94972f244c2898b116a20f47608a4a92ab02ac00b801b12aa00646f84edfa32a1f5a46cc32111b13b6e7ca877891b30de446c91d29d8310241a44d818fbe19349154ce18f6a439a665c51116f113865f18fad047601dc270417d82fa2c42645cab7158e31d63b18a80987b52f425a8b7897b71dec38e924892d31ed43bc48bd9e5a2b1a38cc6870cfe067ca3e467b9622) (ReplayFast.packedGroup 6 0x2cea76fc44b15a53a0609f8e809a6329b45858d5d15a1342e12c93b291eb412447a80991c2d285e1ba930b142d326e3f687f10ac2317e0c484128bbf04840fbc6430fca0ee45ef41218c861f94a5f8c1d03ee04842ef8c5f0d6a1ab432185e10fae326c1a186e903a618ec28684e30c2a03248ee4c9b8c8617848a48be50a1a033c27191dc98bf177ca5f86430fca07dc0908c1d0bc243bc7258c5f095e138c03a917898bf178431d863703a6317a2efd4bf113e190c3f281f70242014c60e88150bc2177c26f84d71936392c6858be50c7616a46988235045601e407a8efe9a63135c2f085f90e3e3a4463887971a6203d43eb86e91dfe465404b831a9a174bfc70b822b2082094c04b85f922c507dea5f889f03ee177c26e90491936392c7808e169937399c3fb8f0a8bbf227c8778e670fee326a0fbc643183a52fc2f081f70c2a45dc8ee41f7a97e190c60e889f03ee41645fa850317ca177c37481cf08c2136426788151a16387e87c8a2707d1342e97c8be48bbf1b0c82c84d9102a190c2f088451a621b8c1458e91256e342c87c93ef05e2118a0fbc643183a52fc0fb88450d5a177c0e98e1683ef52fc3218c1d20b2133c44f88150bc2387c8a4852503ee01cc35b8e4b25fe385c04b831b1dbd2f1e93e829397064b6c40541f7a0b2136470f91491ae2133c03c8bc7015e205432185e11dfe040430987fb0fee4b5c149927d21a207da5e3c5e1178d43465c190d09c3f205432185e10d86074c70b81230dd2184c04d87fb08c6387c95b50598c86416406250e59db22b746878aae85270ce41495059a0b24122850d2e100f1425655f8ab71b122b1a698c8450d5a34c2824c6430bc241245f250598c86178462f8f018132074c47a914898bf385c0918613003e1ad427140c58bc218548ee80c5003e2f94992863a824343946018dd9018a048442286e91e5216b413991e697bf206c44f4ba184163e22513c33b2749265e5968d8f1651258e51b8b2516621a2c583495d95522c6c59385cf23ad212672e878890271024424467b8bba450a2e1c65f0ca619445788b03098e1a2c8fd448f95762afc54d8f0114c911dea5e8556820f074c375408da98a522a021c04f076e563c046864f0c92010a046c53928ca14048e340438082023402783b72b1e034403581d103de05540e681d50882041c02181a70a021ccc8f287a50d06046e798881281a30a141418317047d0236a62804f076e563c068808d08ba123a068d4c5009e094408d83b72b1e283c2e18535097a136c03c8043050a11dc2478bfd08ba09bc4cb9061238a496c34d8d2b0d9a317a021c06b01a2010a2e1c3b7009e1cc45ef828508ba0c5c247c04f04a20edcac7846503de07440ea81cd02aa0244076807909b61c7496f90110b021a0c242cf3125f5046e02783b72b1e010423e847f050a2654035946503a2194c3278155102e046c11f812901a2525c128c50109a214d2094c07918e239f208dc073020f041c065917681a30edc07694fc8083046c327848f2b1201e40208251009e0edcac780d1066e03bca7e80172b263afc2e18505174247942bf8129050a121420c83c10cf61dd4ac185ae8cf7013c12883b72b1e034407794fd002e046c32487a50f661cb2242c3b701a203bca8e4129890a0d8a068c48f2b1201e412883b7009e47dc08d865302522d7406885010cf504a626d84cd0cf50346247958900f209441db804f23ee563c08d865300822d7433d80d128da046c0a580d9091e562403c804f04a214d42bd85b10c9e2d748f28963076e194ca7090250bde1ccc39c87a502520d7c13495988253046c329864f12c604a4ac48251076e013c8fb8649132a33541b082fd1c0a0fc49248b450f9625744ad890d1876050cac58b0692c7123cac4807904a20edc02791f72b1e258c51380ef214214042668534a04b1f5425d4a27885e01041db804f18a23afca31833703de03448504963885e15e42bd88048fcf04a45a58b0516462d3c59c8b150efa416436290251d6519ee84a896281a3133400d84fd01a1123e02083b701f207c475f4251809e0edcac3811b809e123c97880411176013c1db815b01de486407e811b27d2123c0f782510fce011428084b7096a289c00d831509d6036488794e7050a5404119892b05de01e42bd87751e6219ec80b4a278cfe289c88747e78c7a13fc9c7448fa7d201048cf848f2432013c28285390b86565a247c09b008222ec0f783b7009e566c3f394a5091e48bc9d4559b809e0edca808b52a7d3013c7948041117607bc02783b702b603bc375825127d2013c1db8041117607bc12886eb2b365672128c22904a20062acec04f076e01040ad80ef01fa010c5f7950109cd566e37585eb0c75561627f84fd0dd5046eac28041009e0edc0ad80ef01fa486408d90a1096e346c02783b70082056c07780fd2432046c85088bb03de13f400d83151329561602783b70082056c07780fd2432046c85095852b2f01e4ac4c233062e2652ac2c4cd0a6d54562c086baa4330edc07c91f983e23c3a0a1c13f2b0a17f209fc5cf0b9a2c22094cb9d165d046e1148335085e4862020c11b00820edc0279501183a2d4a08dc041076e013cac7811b147e1414a8a853901de168465b812882370edc02791f70082046c0e881ef01223c3c28080f90a7214dc2bb917d28be)) (q (ReplayFast.packedGroup 6 0x1cc16040058be60ccc5158004858301dc16086bb1999369e77e85f3003a0ccc212909100ee01cc35d8f7a90933d1c2f985ed1dfa3e3440a8333084a369c321812108c2187423183ed0136033489440059dfa00144248f471a631104892484997a629b47c6881515a23bf45848b1316163cc42f98333084a54fc27d8a8915ee37e434580d51a62325c49f8441248500167c68efd0be62054212800515a637e406a8c97088220aa27dc5f31f1a0ccc21285e701ee369c1b182390fba399c3094005884a0ccc2f98efd000a54fc00f801d1f9a2124707844123e6035427d40059f1a3bf40028f470882212277ec5f3003e00747c6881504e2178cad08bbf224e4f9c77e8e909e8f17cc00e8333084a13ec063937921212126627882b163117ce7c68bd3066610948038ccd109217cc0028f4706c6040ca608e7507da1dac14f959f04e21f5c2f584b70e663f34a908f31189e265a7a3cf8d0be621241389007199a20545e98333084a0ecc82b87dd1e8e0d9c99b94c11cea0fb4178876b053e09643eb87352b3e17ac259907519713f365878c4f16513d1e19984250596187411e910907da45dc8808021039a01d473a84630ef2026c2aa45f39f1a0ccc21285f306c61f747a345f3a00e33343cb878b084a0ccc424827117a653041f68c9725221104010823104222f8c3eb85f317de4f227a3cbd3084a0ccca9f8051200e33344e182310e36567c3eb84b71c1e14dc9154849a00e33347c68425109231c43ca80ff16d2270c3ee871b0c3121268769007199a0ccc21290db221e3d1c42480790f3a03fc14f909090932f4c2bf857b24ae3f344244f47999a3d1c3ce857f24ae3f3465c4f47970e1e4407f8f46a41703fc5c3510f9f1a205404e8bd3066610943ee864d06c22da4029820d0c3a1e4415182ef0509436e7c690ed200e333440a8333084a44241f681cd221e0d8c5b490db0aea15fc2f1867f21de3b14231510f86660fb40e690570fba45dc231920b013635b489c85e50bc2178c39a910f21b6248430c51398c22184c2bf87b6a1db401c666833300e60b041b99100a00f3e345e98333084a1fdcad0900721da399c15e83670c0e1f5a876d3b1041a0af4acf90ed271e44e438e50ed820601e4a7890909f1b10944018f8d21da568635682709f1b109440088030b022ff4199801d271e3ba403c9065018e3e329c7c073034e4242876c4251002200c2c08bfd0666401c1608e6700f24ec40d3820d21212f4e1998425076a43b41b0836304e203e40779101057a01e45e988010b02200a5e9c333084a0ed41b180ef06c243b413880f922020834acf82bd00f220549c78f312b42025c1518b870a922f4aad0c33302fe0bc42318c96ab3f0254049809120c14e3e19983b506c603bc87682710c96567c04a80910dd24e3aacfc3330bd61f5a880c333084a4402acbcd8f161d001640a80052b3e2b4a880d10122113f361998425076648bc970836316d203dc07f879120ca05fc04b81cd05464422002c425102a2b5456e95970d5a333419995a1000a3f32ad0c6ad199a205442280ff1f99567e212881515aa2b74acb86c9102a0ccc404880d15b63fac22087d724d613ec06a85e51a6d567632185071bb2566679492f0ab2f2b5c1998271159e2b4c34586c90b9e564c56695970de616c4acc89092b37238c08655998bf617f425e80d906c6415c3ee853aab2f173c3458333126a241c08655938d1656266c4894b176d2ff619984251002200c5fe8c710f2e067c95282312521561e7c484b70e7151de3be8eb2a38b10d440050a38dce2e527ded4f70bf53d4e1c982491c05379e3c58fbc98470b1c18d42ab8baa1b547b08de70c3d0a361cd82b281571e44a3b406b87aa39dc155828c808b1304011c6330de9006e34585cf1845005e00d8019002e008c8308f530032006c00b804500d61d1c39c80aaa0c325548304a3f8daa363a4aac019002e006c0118d3701561e9c4aa8d352389255651f89549ac324dc486906e947f005c6b04955947e191c4aa4a3f8036005c00c8045147e18f4361802321462022a35c32128d5552622583830642204aa8ec7a50e75355e810844b08e211cc15883010b7a1be46ab86faa3af475c59854fd8c2a15f472554e789d63c7277fceff17862c92a52c329159518d631a81d316f1522e1a18b7903a618ea8ecca9f159a17d453491d904e22b9ca36c5cf0d161b244e7546581c617f2197c32f10114fa61d98d8d22b32b9c3aa8b2092a7141c6c88cb70b424852424c0510a751e266468aba8f0f179426b86170bba1c8a335c3ab0f0d0d0661d8c1f0b9e26ec3f685fb0572064c2b588471062019443388eb12a619ac3c480e90682212448e4789801602dc8ac466b983e173c2fd856b098e1e222c8c00b016a19ac82285910a7d23d632185e921de184c82488f51c2e1b8c6fb53a98e66143465b851d041609ac27053a580e61afa992c3f72a914c2e3648b24a6031b2458f52f998822b4296fcad514e2349455f525ba4b62b8296dd0dd297a4c0296bc5ef0be234dc1298f88a4b748a462052198b6236428ebcae1002a2c928e3cafb16f617ea8cfc4eb22e9465658585cd15f545e636a89faa2ef0fb41f381cd10f13a0622083e721a104fe740813f15ed450e3d28292a1a3114496d50599e5a4a841be4f01802217fc77fcaf5098e) (ReplayFast.packedGroup 6 0x12dc68d85a90a1612d425b850d0126060480883ab0f361e943da8731002e09fc18b94a1073e0f8a3cdc7350b5212d4010825523620ccc78245a98b521ecc399462fa04a0d822d4c733007e01040498181202224bc3d287690f6a005c1d585a906c21f5481292ae8b5307bc1d59595127a124213bc45d07cd057e0af81ef04ee1ccc232c7b30f6a005a13bc15f03de07641d580930302404471c94a128c600fc020827701361ecc285850f0b52437c048879b21224f743f3427799c2005a0afc3ab012606048f6857506d2404471c94a108ca0c5413482770e6a1ce49d9815502be1e9400b93150c5e0f8a232c3ab0922518c23283629bc3117400b446588820ccc6f093ac87c73cc4404418180ea01cc21680f924021e8a049c3ab085e024c8408791170e1e4c0f880f908da0da4a318333066e024484387f70356425c24883e3039a11940c0855312d1425e18a827703e6072c0aa50878936125418a8277212e07ca840c093008242842179081240254d2840c0930082428407c8c712a6939268ea8d378e6651cc90a4093885e0eac0498d371c92024c21783ab210233242c092b123da068c6988494a103024c01f91c1199139267248093085e00fc1d58cc90b0247041b4946323da47540d1873904d2126a724c093085e0eac69bc33718a20d8407982cb00f2160466444858be217bc04842c5890a1f6c3a9942e812700fc04982c51a6e21dc3eb83371e1a475490a8099068625f26cdc63f0c72141c32e4d3787561f542f68ef318a239d408142c58fee10bc1d58b87058a03cc69b83610fae08a42f590809a6f2e1c3fb82c501e61e2c85083350666475439987a525e6202c9f084510ea62b2252dc753164124ae0ea8e48858b33845c3842f07560da41b1946306660cdc84091d503e61ce40f68269221d024e3fb842f07560b145c38ce101260da41b1946306660cdc84081f303da06ac0e6816d09223cc41348d9f0e69024e1628ce1170e1fdc1d5819b01e6068404987d5066a0ccc1ac9081024a50d43728f3103e6358c0eb46598ea6121694287da83e7005c61e908681270b145c380f303361e2c0f9803f2142196421783ab06c21f5c1148c21210212cc25b87330e721ecc3b5826d0b8a0fb429d8092858b07cc217803f07560b147798b5d06660cdc786848509a2497c90a44858faa0264a5e834314b61212162ce75295a1e720f9c57f0aea1e4469b81f30faa0b1478641f380ee34dc04d879120820a8c3ca857b0aea15fc03a803f214219643fb842f075631441b094c120ca07cc49582770a7534de01f90a10f2a1e442bd85750afe01dc03a86590fee0eac69b85310a023c346cd8c509e1b0cd419b935c9a6f42841d5805323ee563c151801712561f54199839f012524ae2178c512982040c1f680cb125500fe1d5803f012a15fc2ba85811e1a34dc2178361045202442f294e1097647549d390a1902a319269bc03f012a15fc2c08f0d16ba34dc1298229042e1e643b587349e1b03dc2f386169a6f00fc65dcdc7012124ae96980928f430eaca838c6481274f7478640918122024a04ac3ab1e3e45f4850403f87560cd419b8d37125600fc04a84d70afe1e848f680fd06b232ea04ac03f12562d743cc403f92560cdc19a8d370faa0eac688809516ba39d401f879d23da0b2c07e9212807f1f542ba858129c200fa909c79d062e0a1c13f805304aa1404a708733297a1eea04ac3ab09ae15fc73a879d23da0b2c07e8cba812702540498016807f0cdc19a87d5007e12ec8ea93a683e7026494681f309213c365918ac9162a1b54768492b92560d6419a87d501fe03f407b83ab1a6e32ec7868079062e0a1c029850129c244a63b48732997715fc267807900a632ea786cce10faa15d486f84bb29c21cc40298282925744a4670892b1e1a449a894c7d50bce179497b82291a6d449e1d58e39253e1e8a495c3ab1c721e2c5c380670f22399c628836928c62da43ea8337007e054c30b84cf095e3b6c39c87b304d224ac0f6910f8356073424850ff82da1a12876d0fd08ba125a86dcb050d262c8a6efcddf163541ae59d8757153136d65908b13155e29e45968b4d0d8a07943478db4a00f0aec18c4fe3804201dc2bf8e049f9b178c8778e4b0fae3e547c6d2d324261a127bdc32915753d1e56c874f1505309e3648ee518ba16d224fcfed22210a9e4118fef093e17fa0eecad10d9a077449b8c3126e50776567868b15ba2b442e68a670d9a27c44d68ba703c21bd40ee8c271312202462e87a51fd62b6c3e088a91a860a9c39a873315c213ac4fd8917183e241c5b98665153a14f40028ec787821de2613ca6715a21b34567868b0dea309c4488fe31e0d39e61d8804f046e50ec81694eb0e420cdc2688d369b7719fc1cf8dba9b4f3fb4a284ccd807200ec8c84c5d90120b9440648498f161ffc38e86078afa31722f9ce670c0e43fa210c3af18490b062bf8610800b10941998f8d102a17cc00e801f000a1c9c1608f47199a179c07b884906c6424482b87dd00ee185421084e302ea41ac04d8462999b0b042f983331d8e369a27dc4c714d10b0600287271dfa17cc00e8f8d102a2f4c19984252a7e13ec0288ccd1cf20bc464b82c110a21e2c3eb801f01960d8c3ee84630e3a02648358ce69cf30ccc73c85f2999b0ccc51585f285830ccc21283ed2522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a48b0c7730ef215d42aa51598fae44de2f685eb01210d4620483509f0b1f5423d83af09060eec14583e89e0314348f94eff84e23cc262fc937126a243461d8f01226e26ea515c33b1455038e023827107924e3423383b90152363462f8e210b8226945148aa5155e2acc54f8a630b9e1b246c48937126a243461d85fd22c21fb44dd80e30825317e02380a90772119c13883c918be2bc45738af5153e2bac2e78333083251dc1b1898501b224347804c5fa2b2486462f8d891f0a4c144e88b4d1abe24344c28e370fda104c4dd4c5f8b9e24dc49a890d1876241c77f8bb717e245843f689bb0cce292462f51598d92456486f538d84e24eb462086c9271a2a929d6ca9d271b001499bc3b328054866590882f8eaa2c6a023c2710d72001499b804727d113b66c48a9f291a20ba0eecd8d00a5011e9c680470d1209c499b84ed1632173ca5f8a7101ca2b540ee8b2ca15f41cc48441dda0e624242fe4047a71a13b413886b903ba1fdc99b80050d1242bc02393ad0b9e486456e89cf14f14eb66208ad2a43309c434486b9000a4cdc0ee87f709da4e3485780470b9e48645b98c4114cd486660f89351b12476440493cb026f1e9465b40478d861b245698b2114de0e6407293ad163a011c5b986030b9612f45be91d91c4e1c7458d404783ca244c60f887b126a04dc70e86fb008e486457353ad8d921e9c76f880aa15f52fc2764fd7967e2bb4ac48b329abf2bc45db8b3689db09c435c9337000a1a24798813f09da50d47eb8acf15f62bdc6af8a6a9faf3cc485793ad28a23f5c56854519056112c6b05435954e508654e8c4f154513b613886b9266e001427693e9954e2a949e3c01515394dbe56e92f9802a2c82231c3ed07ce073423152c195a22b5456e8acd107e2b62276c271266e13b49b74c83802a2be2276c271266e4eb427688fd95a622066278b0889db09c43449337027e4eb479884ed122e24d444086210dea042c0ec8c83002a4b0456e4881802a2b42276c2711e624cdc97c890704e21a2499b81dd0d7204fc79887f709da2b6c332853d0ee2157e3d290c489db0f241388689266e04fc9d68f310706307ca428bad1a9631ec4838321123a411433284a50abe386449b8d8518621b6c666861f02ce220427688fc9c33386437981670b0e23f29d6cf31271f310456a4fd7939e29b26b0cad1153a2ecc5334c3392ba30cc8ec495d94e6257456b4c3398662abcac98aa49867131c6b08c3315a6564c56e4d6194f256245374c3381ca0794619860296df2dcc60f8935139e4b020eed38d1fae4cdc13886b9000a1a243f083bd1ac20772474c33916dd2206483891d208a12940b3888111d2209c82e802c976b2a9c5da8b0a83bb09c409f90af03ba2a9c585802514e1077662081dc9ac309c435c87e1077a4e347eb9337000a1a24631880d1dbe3b642258acd153a2b545338d611b1142be5528ad31632273c5374d7795c62be457d8af7027e42bc6bb8cfca71b09c499b936f959e2be400a8afa9faf09c47eb935d95f61b2457c4fd784e21ae499b80050d123f5c2e786c915aa2a9c9ae890920e62cb29aec5fd01ca533c538507388962e2440590d70f4a1e9c121873516513f5e7988aa516321b4c3688ad307060c845908edf18c62b9c5698a01148226f42de87e1077a29bc07281e51fae37fc5ff8407127e1314839533784e2090435c5315953e4dbc5514873a1fa205443952f787d24f1c0cf80789b4b107c0548e7f102a1ff43c88da4a5e703d404852b1a1fa0fa26a9c3211aa51c0e3698702977f44fc5df8090a52352a45a1524395f62be49cb8dd6a42745346a149d38b9e00442fd916101c603744e94c438bde310a8d8c29f28411ebe3d78453101544f634790371d6504168de8097020944a62f385e520e20242893c1c50355443e28084cf0a61425e00b825705361ed417d4f1784ae3c5c39a46358c7618d431b50818e3e1c7411c84df00f11ca63948016a0f70b2c11e4ff586862de27cec7d520f5296e52d8b1a9cc3026c3d9913c8fcf47542878017083211740ba8c9686b316a4049803f07561f9c91781f312720d641b683331c4233541b182cb01963e743d149398aea35c489443598b521f9c91783ab0fca00fc1ac857f12721f5419b809109765384286865692731e3403b8075245e424408180cb1bf10d662d487e7245e07cc049803f0756449c1ac83611fea0b2c3d1435981b2258c670877b066e3c141ac809102061e9403987a316ba134425e8053050e0bf449c8603121e2434703898527c239843e58ae70b7a2c62730d3e11a864e343e5493996062be4583939715f6375c49c87ca83e73384049803f04e230846fc809103e6154c1cf85812382449a3f3c5a9012600fc1d5877b085a45f42ee8419202215d43f393350fae17c47308c208fcf10641f883ab0fca258c3f386472102437c9f4910f212e1b2457d510f8d922ba286fcb270d922c6a84bd3e9098e173c2fd890d130a1fbc843c755169942064b190810fde262449d8ed1212942065a68af516762c94583959316611f9e79887e71a372c5c59892c919191f9e3f7898518621e6e76892648b53024c02081812022057c8be85dd083215d42d494bf0f363cc47688ffa8f374cd496b87d68b53024c0c090110082556a0afc3ab02be03bc2d48091066a44ba2d4c5a902be) (q (ReplayFast.packedGroup 6 0x2743b18a7e85eb17842f485cb14560bd418e895d139e320c56749cf9496131c59089bd140229045698a6f0732079407285ff1226307c41e89351aad0c762e585e90bc228ac17a831d013a290a18ec96316f60c74364930b15a64d7c537431d863a273c5338b6f15b9273e4e78cf92a3229e25bdc963159e4d7458392ad1b6233e2525c68b0d9230ca521c5e10bd62f8c2f685eb292e48ac39c86291c8128ae2f085e915aa29c457d8b1915d203945138b3114562a343ae895d04f22caa515c5e90bc22b5457d8b1914e203945138b31165a172c04e8b7b215e17fa513ca37229a33e24e9c963145227a44d28a9d14c62a945538aa1153e2acc36495cf126e24d44868c3b13a6102c3f844fb96e617ec27d8a7292fb44dc3ea93c910160a7c3d292190ce639ea4a5c82914c920e653e8b73160d15665678b7314cd144e3a49503148647c4575409f8812027a18ecb4d14fa2acc5988b6f160d0bee17d821705860c721b8cadb1692292c94543538642006a17ad1d915c509e63c5809d0bf209e414c86430bc21f943eb8353041e549c51388452a410a663c5871d0bf2542493780051f6909e63c5871d0bf2135c26a84b12a120014ad0409d824252fc082809d0532014c13c92450f1617e438e84d50962568214cc5eb0042007c32384ff0c6e18ec0e98e9484f304845808121297e0904082802f00a6491414c425b95b229d458e8b3f15fe2ca4aee8aed1f1e1a2c2ac409d84b6027409085f904d6525c6c68a2b2a11096e04e81050482144c6318d8d04d6096c22f82f5294e0ce4108883908c5096e04e8d8d04d6318c12d821104260dc468c871e84b702746c68273297e191c753850302420414017825b012209e404b82ef24061ba405794348a270274082812123e2529c1208105013a0484017913704b6024404d809705de144c374927524062f1a35ecaa7064214ac95e8c591cad15664a58e1c86e304140ee8371024200bc12094bf045617e414c409da97e090408281dd013a0dc4090802f04f2542414c452ba816396454e4279820a07741b88121005e0904a5f8d8d0c8e14ac3c585f90e3a09e4a6884db1ae23a9a295c121005e0a620eed4bf248a0ecc0ee4371a97e048412092b306e20864ad8429995b62cac53b8b1f28da2ab204ec121020a00bc1208a2b01220ce4115821726c217e43908be30e3e027414c8c630c8e04a426d87f905021564292852b0d7a25f400b8b970b5d3e3e53a8b1d16523e3c555497d82d638541f481d10c7904160908105145625f404894af175f094c5f7497d820a048402394bf0bd6143439995cd233a1cc4acf878b09aa33aca7d85828e634e0c3dd809912f9041612094bf0242041439c8733233a2d9c12191372b9a014ca84871915b64e0c5e4863f1c8e02445f180cf043238fcaf28c1f10aa4af4af392b306e1041628381212a122cac09094bf0a0e14345f18219046e1cc4287873500a604141c08371179254245d7948925fa298ca598a64a5fb2f246c58aac975f2b6c28388b9195a000c42a88db12760dc4a068ac7145a27b455b8a6503ca355a1b8cacf15422ae41f992fd06e2349a398c507024214345f18237043252bc89b80910a1e52fc121873104d634443f2862b2b861f5c515831f01a62ebc56d95e5183e215495e95e726ba4d42af3d5e711c229bc6a98aa4abcf2af455c8a6520de2a6aaf2c8bf2816426aaf1c33723aa383a998cae1159e4cc456a55e18a2212d40108f04abbf21d409a55dd963a173c57f55db94d6173c53755d98eba088400d8ae89adf2b145498d6f14ed035e06b8090abaf1a1434085a51c8e155aabcd579157157563648b2aaba72c743a18ae692bb437c4ae8afcaba32c3c36a8b1ca08f411c58d46078c0e1ffaae7caa71aba2a72ae6c6470a0e2df42d68634ab970ccc21289c307da031c0cd9100a20f0fc488389baab93264465b8a88a5ef16042ee92f689f713ec53555c78daa3d0a952c43700e61e2c4288347254a569619a95a4a7af0ec49eb54f98dea53e437955c58f4a37d2a8ac8032a2a2002ae1c8c12b3d543e3668aa29adf044c1c88d511ade3e2a6f3cde72a1d271e1dd8d10907f1b1441f4719876608dc63f8287058e271a0f9c3af04e2209402994d5226e08dc63f8b5d2b1e07cc5f1851d24de4e0c38c87ba97b712f45ed55c19e4a44da6e6c0f91b99271e11b89c69d4f566497886370c7a026475355bf8c8e36442838cb70b424bc2a6ac02129a956f6a6894bd216556ee11b8c7f18e21fe49eb55b99bde21daadbc26b0e7156d619a95b3866e0242ad8c5f9160103ce0798090ab5f1e5c81d525f9f5a1f841df8f651c1e1384285925eab5b53041b155ab8b5a1baaad4d13706d9569e6b78de8ab4b0ccc19b8e0509620242ad1c49509360bac18c55a18eee53444f190f9008e2142acfd5090bf21e2c00290f90e3a201493780471f69379e3c887ff17ae15f46f3433b86760242a9fc0211f1154d67988d88aa431c7438f94d113c6541e85985a70ee552b60ce9356a95334bc3eb8fad0676135c0485473a7423eb286cd3b30e723e2492f90d8a147008400e94970e3d40de81b87ec849f1bf4380824e85ab23744c282d522ca428aa31c82b162551465528a9d1c162a8aa1ac647226e18e29f4c33307d94eb635c81aaa71b1dcc2d387768ecf1ecc3b352198bd6) (ReplayFast.packedGroup 6 0x2440698686842f3b149c189b6842704041388ac5042e084c098810104e24b145958a771602058c556421795b6084e09880cd0d622e94080827119ae205461482c718d6052c1d792368297126c24981c7214904c606686b1174a040413882130262335c40a8c2518520b1ca67849b029638e491b4131819a2e9410b8435020200bc188887702621f5c6fc8f0d2b5e13a4525864b23aa18dc337902486231f542f785f1276208b40484217820209c491b94bf259d084e0808271293903360668131020209c410985e9297e085c3eb88252a162f8c10784e0842f03340988213297e32e2109c10104e2033410994cf102a4b3a109c0cd02620404017827119722b147aa94d51842383c6fc91f3096a142c6dd4131820209c4a5d948d246d033610980cd0262085c1d98d8d09590bee55f82a5989e2aea10bc2170ce904c610b83dc819b04c42f880cd0d0a034c3eb40cd8426040413881310be2007c01782a5290e155c2d285a30d02033431f873b04862dbc35e42a58aea52e210bc1310be204041388df90fae034c34286812bae3a44a7d4213820209c440a8c6b199248da098c101005e0bec138813119b6335c73a93350fae17bc0488815100630a471f843118d633241888f17054a085c1218213242a13ac7aa848e842702641a1945a8263040401782fb04e2290c0988c71266a3c9c402871f0fae55a47314131820200bc52182fb04e21494530802102620d0c9d9867f0d06090c10994970bd2066c0ce90d106ce3d543c486bc8263040401782fb14862984010852500a201d42e281311c7e36441078be28263040417d8a43005e298490a84eb0a4a09c45cb867f1c86172c3ea816d002e3c5c11890d1140e3d547578a65157e04c455a4b97820209c45b1c6c31da929860488c21073e19fc7fa83430a1a1baa292c101005e04142928c21073e19fc1a186ea8a4b00848f8822b2082094c5b391410e6a14943dd82e90501290e080802f05f609c45218a611cea20140ce86830d0a17a42f78ec501224e0c709923694c304041388a4305f648dc080802f04e24cd471f87d714c23084820825322c5290e52180751cea4fd2521c2fb1485298604b8ec51a89292e588810104e24b32521c10104e24cd471f84ad96de2caa17dc101005e09c4256880519ae0d5c03a85471cc6040c0488f0d05f6149e1d98b6285f7040401783570a86151c04884ad100a09c466b8e631e1a38fc3eb867d0cf201d422f8527002e0bcc12b914305f512b6080802f0aea0d5e1ab90dd08ed10e6286873286af169c3dd9487012e30f2080c5e30d5a292c71a881514c2495c87784ad0ca219349698357100a0404638879701fe3dbc3618ec527064b6c9e541018d5a178c5258a61095a4b4c1ab88050aea495c3288a43051610e40804a4394c2495c3268651149638d43568357100a178c25692d30aea1e7416587dd27ce413c43b8a4325550d5e53092570ca2178c52584ad1c6a20543fc82c90e4a2e5c1ab87d6972f1ab42f192d3051604047318439a10a5152164c1a505920d7c21c4a618d5a292c99f8e4b14c22cac5bdcc4f162129865258e35102a2b6a525c6ad0bc629843288611108a03ec5258b35168a54a435685e314c2194430891ff02f221140788d2f012249fc2578ff494c32cac35680a91dfa29843218b6fa6962c42530c6ad0bc6512a080c101215251fa1eecb4507ba2cd2525c4df18e243ea521c0910bc612b469b84b51f1928ae5888a772b4e2ee24e9d0cd1cce1e5c87549cf95a62b6441ac6c91b1d161e40d8cb90fca0e0414c8adb25f2161c00a86298ec62a2a2c3cbe304322a7c5428321060e112c8a58f5507e2161c55b4513809252fc289458797c6525c10691770e69098e2258307070a10242c3826313b5097e190839704bd144e1ce85e10bd217ac5538b29151a2b54190851312c62cc45968409072e1d5c67c8b27130a22d47478be28a272a345538ad5072e17842f685eb226e1f5459683070a2609e45f18219292e083439a93b30b0e283c7aa83f107ce2afa289cad5165a0c1c1cb8b270442144c2c3c3210896452a289cad5226e0fc41f98abf165646c474d829f039a21e43399218873b012417ac3bb0b8101262f085e90bda17ac89b87d505ea01245388afb16322ba455380e50a262ca42c38a8d073a1d745938be3292e083439c86290fbe1f9440a848308f62cc41f38835157d161e1dc895c8a2717840248b2d0bd6144c89b4049a26e17a42f082f500922c0c18e87a516021e9c57f85870d12258c40a8f5c8b0f2be49ae85cb255a24d448386650a7a2f848b58734863b4d744044049a26e17ac2f485e1063a0bd40248a6f0b0e1a244b18743902a3d7458f45878bd22b9c59085bd0bc217ac89b85cb16e6307c49a86f30ec62a2c1dc91f112ba574c86f40498b9644dc2f585e90bc20c7417a8743139e012453c876314c10126364868b01ca41bc4848913183e238c43d89350cca199ca0986f30dea36242c381af142a2a541ce804902663d5462e8f411ebd273e34586c914d241bc60f89351eaa42549358aee8e8717842f59137077247c44ae86c90d163f5ca8b88090e861e9c578495da26e2d9c31487e48e871b2434587431fad0c765578aa515422a7c364959315521d8c8f88a7e85eb178489b81fb0bd20bd45578aa5154e2a8454f89d31496))) (q (q (ReplayFast.packedGroup 6 0x13bc802868b0d8a245c5d58b37095a0dc440a8f97168912b62ab8b0304422bc41248b2d0c962c4c038802f16421a2c59f84ef200a245c60f8d4b098a12fc3628c31126e241c4968add0d8a1a2c2e790450cca432c99580b51c3109262e280710aae00bc5908249102a14ba124c5c50aae2c0c038802f1642173c59f87e907020ef41da83bb152a2b7412484ac8b8b01c42ab802f164208845788b3f0bda245c2e28675a2e22c4a2e2c825155e17041dd85c48bdb307c0388557005e2c845818b4d0d26173c0958a55142a27441a085fc8b8b2b740388557005e2c845818b4d0d26173c59f8a55142a274467c89851b0a1b7a2e1c5711e4d161e07d86af0c25155e11091ad00e24902292cf95143624843b8422199a6523411043dd87160f72110ca9500e22cfc1248add0716088452a8a1513a23b642928527a4f6435a292d4bb155d08861108b130a4a2094557452584422c4ca5f833f26422d3459680710a4a2c8436493ca8a4b194c017925704ca136487c44ad955e0c8484d88bf123a1bf45a28de7166d11e611984271746399c3ff423390061adc77442218c3611da038c47900e20884634881a844301c42ab85f508f220542928221166d01c61199225165a12b460f89351212243423c8b1302562854581923900e22abc2938b4d102a2b747a18ac704e24be2293c89d061a261471b869b191a31746448cf90b0d01c65968233162612b4484889d16060c3491c9225183e24d4486847902562854a5d8af100e2149c5a6881b26b238dc6468c5d08ce161e37a81bd0c65149e119922508f220545e985c4895b12b423c823316262cb42ab8b030b0e2cdc2e18b4d1036149c69545c3955e11e41198b13102a2f4c56e8f75158d161e23c8587046612b459685571606489455794bb15e22c4c26385c31a962c849ac8271102a17168148ac68b0f12b4a1345579ea22aba256c4ad0776463423c84ad102a2d341198b2d16262c0c6958527166e131c6698af08a4f11e440a9359160608cc9128b2d169a2c4c6698e01122e24d48e844ad867e08cc58984ad166e14942938b211db220aa297cadd002a2cb2293c47904e24c84a46881b2a120332292cadd067e46b49908b2d002a2c842f194a88a271e9448a44ad8a26088658184ad169a2cb456e91ad152a3b6411083f125f2099632880cd0d5a211407d943684430c841cb822119f6452c4588b8904ca435a289c513098e2bc42fa833f291a2cb4990827126dd144e1198b130b9a17d456e85fb165a48943458b2104e23d0c56344ad88f212263f5881a88f308cc67f847795ba2c4c6278b2c80471b344848c1f121a322449a8e371cda3174011443b8fbe533c7b28651105a497c7c890d887bb10241908dbc86e32c0c5908b4d165a1a3c52a8a1513a2307c1a08142846720941194357998e0d22119c5c1077a08cc325835686bf09e40664357a6424ad4176c021047f143470742338c961c9c3ea85ed0bd217842f59137297e17041da83bb0fbe3b644ac85870a2507d607e81f484273e54678859b009e3fa2080c1010426193433a421788962a72098c5e302621a1c93091dc84271f941dc80cd29fd05f63ef87e502ef0ee440d410181a20ef47548100820717a4325811f1ff1040608180d1077a033440d8e990201040e06894bf02050426ae68cb68207034466980cd02032d2459a8b4528a605f458040d1820209c406680d1249229dc5a48b0117922ab40728adb0732285a068c1030be200bc1dc80d1042605dc08482872246014c00b86e316f904261dc85f1003e0074080802f04e2033411f807700e6295c2ab8109266a3634029958f17e6005a109c271042505de06883b9020617c400e8101005e0334370850f16fa49d4029828728de08fa068c3b9020617c400e8101005e09c40668315042636340bb80531692005c8e480d10dc218fc93a824302161a0434492a3130a361468f8ac482ef1b8c098c5f1003e02640bb4103805e040c098802123aa10e48ce873082630334017924922aa251c3994103805e09c40488b670206141c1094103819a00bc82082530e6a1eec176810104e2014c5a4828505020e041dc821924ee0dc2080c02f183a0ecc08081030686250490a86570a5214048fb809082070404081802f04661a0c8e08c9d042d040e0178357026201d408182168467040401794c1042e04c401781012982085c2f78021183a03344f394e11c92195a10bcf0d0a4e0242098c54706ad0406080801d066e04c484880d9019a49241d982710cea363410b890d1602514c9cf4217930a4bec9c092288263033469e881b066e04c42f89249076609c41f8835f090e084c6c6805316920a143f78243130a25fc6c288c9158a39dc68f81611b89084e94a92fa826304040178c1d1a7a03343cc9249076609c49168cc106ca0fc406c94c1034a10ec03c87a1224611e424480530a5214bc6c6852d25f61b0c91481d70fde005c4c28543121a160c2d786890f4a54dc40586cd08a22aea080c3b31a7a033403b823302020cdc916917d103504060398077020647b440d40cd820203345d28131042610d410b8233076648b41b4833723810c4619a95e2842f0f7409880cd0d621acc5d28101005e09c43cb871d1cd2259461080510fae0c441a18217242a56fc2578ce68623308418884af28fa4852188cc2108ee) (ReplayFast.packedGroup 6 0x1eac22987cb05a64f423ddcb710c66324c222816924c5146e34d877b0f1600c4a03898912762614486812b0e1252fc03894cf291a206c96b846718de1f5c18f87bb15ca462c83e851b16e91eee4c4893b006240440c185bd1b1241f437d86d30da227f455d901d0c651e265578ab315622a9c55094bf291a463c34d950f2a322a7a101c78b006240440c1877b0f122abc5598aa7153627a455089a51452463c34d86c7131224ec80e90bf216a0e541018b830c661f0c37d47898f161b3c01887890f432b2c96483890fb625b45c4880b18923cb23c4c0310ef61e2455c8abf07121b1a3c4c77b0e9b0e2485646cf8f1600c43c790110ef61b3c3a68789169a2cb45638aaf185e2c0a3c4c74715862bfc5a18b29185e2aaa3a6cfed0e9a248caa287890e8e2aaa3c4d1b5130a32943c487471bc629d23c4c0fb23364fc23a6cb4d167e2b1c55791b5130a32946f18a7901f6466c9fd46cf80621b3c5a58ac7155e00bc41485df244a4c4a367c0310f1e40443c486cf0bc63fb407d8587233619443a647898f1200c4367c02f0d9d1e26018878f1fda1b3c2f1881911ea4c6c2f188191f8e43223a6d4e916811cc62a085e3178a21dc04846df87262a541c7839515ba060453c46cf95923f1c5a046bd82e202422f6c5ed0cab1d8454045ed90523f2453f404b9296298a00cc04b003115062f1855309ae369a202d49310190f5e7688aba853717345d487da80970a6c4b4403180620f5c138403180621b0c3c6877b00960f5c2028b4b165e2c148c7869b131224ec6c48af3101a202422093770f4e50445a092510675101601886c3101a40442f6878b102e012c0b9877b088210141f883eb07d21db43ea86850d121fcc1c0821f16ad10163c690110f1e17b401886c30f16205c02583d7080a1dec3f789851312329449d8541155e2a9c34d85b78b6e20222a0c78d20221e3c2f680310d861e2c40b804b07ae10140c1877b0d861fbc4c4893b1bc6202462e8541142a2cb49ac80330dea130466e86328a83150434d85b78f861bca2a0c3891d1510160b9877b1542101440684410a821fbc4c28ca510121e943bc829d0882378c53585b7159e0e6c4c045b7a1fa09bc0f88319092d15060b983f108120fac1f48acf053a1f5413786850632068c24b44ef8ec22a1a202c5530eda0cec6b183ee87af40440b9878f07ad012e2f6878b006240440b9878f169a2cc45a7804b160e0f5e2f18fed0d0a154c0d4c33b0fad012e52e8a1d15662764361818303520e243ed896f12da25dc4bc8855171224ec41e911b07ae1a2434c804b089610146d08cc31f3633145b8404b94ba27641e4818315c213bc15a804a89df2acc1c4832128120d3406c84ee87af0c8437a86f3036616dc4548405056a354c31941a98d86297450e89d903060c841c481a9217a1f6c5708a7d12de25b44bb8855171224ec1a5911b01b213bc34486f50de606cc2db863283530e6c3ed8979107a25b45c4896f10aa112c1908cfb2236435c6618471055e07f40ef8df2806317b480881730f1e1e343c5877b278a00c41eb9357236211041f890fd03521a042f4925b101a48845ab898087af40440b98c4306761e3c3c58bbf0a8202442ee81a70be20f5a2f6d01102e61e3c3c68e970bda46c43b686550d0e310c2f880908cab40440b9878d1d2e46c419982f11c2a005c92987d68bdb44b4a004541977e494c2a88687033e05ec03c8541012117162e68c888aaf173461c433b86720cea297c4d126f913ce00b87b3011d13c60d38e670d5a03dc15e9100843f160424a849303460b1c03c418f831e193c581855712da227418681150c3648e4367852f021625dc49d8b8912de215460f85c50a32119c0958a55142a27449128ed113f62b1c27985ed155e0c84a4285890d161a64590821f076e013c27a86551cca13c40ec81e702aa221444380d92ac2239c2ff83250059195652a8a150c664fca27ac4571dce204210fc689155e2b1c20f861b24722c0c52a8a1513a22a5410f80d909de13d210fc34d0bfe254410f458993f6352c37a86f312a2079c2c4888511da132a2f6c41f00e22d2c1d6833318a2036407c8d7d0d1213d6a1b8b4489e7186c912855712da063c3278b0300e22d2c44e89fb24721b3c297897712762e244b78c1f0a32119c09584f509e617b455780410e9e2a522f6c61b244a295450a89d1064252147b984571b8618cc48087072225155e0c780710aae2d2a2e2c18f0c9e2d3430d8b0300e22d2c2339225095a155e29787da85d70bac8db452f80e22d2c1c98389152a010455744ad98ba520a0c7c07116962bc40c7876515290dc615c8f56831f01c430d86551322063a110c09318fd063e256861b244a08842fa80711696119c5639355155e0e24190837112de25b44bb88551712227449d9461031d13be0f890f6831f01c45a58aaf0256295450a8c5d09de36fc1a682b5031e105446888d51b862234805418f831e065c37a44ef98ba408c27781951ae913be075886110ca370c444900a895b186c912822115e201c45a584670256295450a89d106e225bc4bb8ca510aa24ec71b8e6d18ba3b447d8805d158e4d5455783890642103c776898086e32d2c3ed955b07122abc124c03f18fd0886578807116961d3459f4071825601c459f822115e2155c581802f164209243258b13165a)) (q (ReplayFast.packedGroup 6 0x150632684dd1d82334c2f0805120e90cde19b922a888f3fac40543378f160cf44378885066e4d6c22594e2866f1e2c19e886f110a01542a0878b067a21bc3bd8055066e111c268833b111122164e88a1514aa2d340388aaf14f23b6444644478ef61e2c02a833d202221bc19b8fad0e42083c1068887088e22144e88a1514aa01c45578a79111b2b7499c8b02910b1e2c19e90110ef6015443783371f5a1c84107820d110e2214444c97d0fad221e22094ad1d01221602a8540866f0cdc990486f90362fea19bd42b21a24a7419b9205107f1e9c14947f58e422f8c4858e468fd3071c0d547a195a6173c5674731954e29c456a80e526c915667598cbd0ab11b7e4b186df0e6116a62d48ad08e9b1fd47598aa48e632d0c5558aff15b256343fa46df92c635dc36791fb25822424486889d130a1fd498a46cf96862c945988b17107e2bd22d4cad30b522b3a300cdb515b917c688f81248b532b5436292c08a373a94533839115050dfe5e28cba867b0dfc19e878d1d2e015428d95a902e305c476f93cb0daa112c568417182e2150660a8ad92ba2310228dc333053e08c474d924d08c50dfe19e83330f1a483474b878f202240cc1d783630f6e0fa42208d7306da44dc923433d80aa40443c6833d01fe0dfc81983af22fa1f541b4871b1c52190c175437f867a1e2c40d8d3d1b010cf63c580550ef60dfc40d8d3d067a1f821bfc055075e0bac0ee837e87af1b2458e43cb94e21b24537437f85d636349154377969a2c5c5a18a3f16490cf61d790d128560cdc19e94ed0d2604bc590433da40a2bfa19bc7ed101626144c58feb1b0a20f496a87a72a462b0a175cf3126250ba624d82eb092905c6a318b20825f1d2c54540558f1e00c407a812f00aa1cc40174055825e03d4018878f202205c439893d310de0ba41ac83af0fca40b461080910aa6494419e8dbb0cae015475a86eb0392069c0aa42e98f1e00c407a812f0e624f4c0b8878b103610ec3ef865721a2494404882310e42148c60c873284074c648a29217159d04be10185e9025e03d4018878f27a621dc04886010679080e097820301ea1e2c018878f20221dec1748731066e40b41c087db12de30ec3f6924708a24c6219bc0f527a600c43c780910aa60cf47648ec51e090ba65a092ed16964ed426e94e8825f080c07a80310f1e05c4a8f80f500621e3c808877b05d22afc19b86c71572178c2a093b509ba04bc957886f19950cde9e78395071e29942d48ab485d303d43c5901105d20e041c986df01ea00c43c7875f205a2e0c76887a50d860cf404885f1066e04bc77994152b922a3219ec5ef27b10ba63bd878b00621f6c4b78c3b0fda1a244b68b8901ea1e3c808832908a23b445c181bf1f16327c1bb86c31dce00e4121913f05d2178c9da812f09ba3e22174d35905d227045228afb1b86100a174c6c7136a28e4381420381ea1e2c018878f169e2b2c9368b431da248a40b8c5e9025f04bc2a993d90a1a4e149c38968825f38fc43b95b281eb1e2c01886cf01ea080c5a787a1156503d6367812f0bc61e3c01885411fda404440c87d710de484419e817101ea4f1430992070fd21baa101c0310ef6080c55f8aa70e9a2cba101c12f0bc61e3c0188fed20221dec10180fb0b0e466c32282e92a3e0dfc88693d516ae1d7c0c7437fa15a264455142e9958e55ec56442038f1e04bc7f685e30d9e080c90887d684071e3c018812f0a823fb42f186cf2022146c048817101ea4f1430b861309ba196c8d790f116f104be3c580310ef6080c174812f169e2b245588b05079629ea097c77b0f1600c41748885025e012a169c69b16e5012e9338f55253a012c98c8a9b231e03944c2817d921a22d43018dd51aa504be3bd878b00621b3c17488850f1e21bc32f9011030633844aa816d02fa0f5c32b94af0bd238fc371831f27b21a1c3408be301221da434481a30432033c39a81d7048611040978b07156629f4a04838718b504be3f689891276504c4bf88c9130e381c4c28d85121a0ddc1bf8039025e298c5328a7914d20b4c535412f870e04bc55790ab153d0f5e3c5817d00621dec17488850c8e221c68d824307ae1a6c99d86cd08090f5e3f689851b0a0f5ca8786cd157629b4228838720b10f5e3f689891276261420283d7199e3be2443c78b0d9e1e3c018886f0ef60ba44428ce112aa40440b687350e721e943b48523228230849114885957e2a9c5988a7115f60f2e072931685d3080c3c5803107962214174931c910b49a43f9cf6509c3334c40d42e98796080c018926907961b3c3c580310f1e1fcc437891912aa0bcc1748969212e154c270486f8aa21ecc76393b28fe701c40819267133a1b347aa929d26322adc3c4ce0110dd0f2e10186cf0f1600c43bd878907962d3ca5f8d1a8fd340440b690ff0d021da48d787328a37154473043cb8f1600c43c7901107962cbca5f83bd299e5234a5792d710361f5c0f893f90d864f645f18f89012209b407680cf02a90f2e3bd878b0062501c4c4893b025640440c1851b160a2ae458189f9297e533ca468af710364e5c85f901d0d9a321c23383ca8a371dec3c58031280e262449d897f1192261c7038985121a04ac32f90110306146c5a58a1914b22b241698af31da21b0c91085e9216e1eee67084f285a71a6c2de8d89175a1bec36986d10f76) (ReplayFast.packedGroup 6 0x323c55b8ac7157e16f453282470d1a2a0460e8643157641f436689371862423c78e468d991e2adc3b18ac6854b21dc0484247848e2b1a132c6511ad5091e55f8691048e1a3455e889315721a7c5658e3510321fe413280cd00aa05fc55a86890d52313c5408abb054a3f3240cc893157219ec55f8691048e1a7c565868d157a178c066817f156a156c344880527ea0fc454d90d10d522a04183875713b62b04121881910a709e486c46a992822afa348c89315721a240c186a10d2206440cb819515962af42f1817f019a2ad45c387d719be0c7cada90d115360e0c7ea8470848f091c55a86a9159620543448f5d15891aa63548abf11262ae43478abd0bc6214c540889315721a2440c87571581214e64586a9848e2ad455f889315720ee46888acb0d1e2af433d83b9191e46b4029958f0bbe2aec55f848f007e34d43d28ac510a65784399448f95762afc69a867b0f4a1ccc39a84eb0486123a123cabf11262ae42338945156e19343ef881b048e0a944a08a80854b2afc33d825d00a25674152424791262ae4647838108ce46b4a5d8a8115362f2486883071296330c4498ab9235a2a0418387eb145a27b412384730dda3102123c8dd1b0a426c00a82470d51252e33d8d0d11ba361484d86db04862fbc55d4947841608ea4a2c89315722afc63a89418bbe0a92449c5f5157e1a2c98c8abd019a2b1c44995092aad224e33d888702fe4a62443c5e902110b5655a867b135228b44f68887110a0a4c85d8b710f4a224c16a492dab6a38fa48ad5b50fad20fe1218c1a8cf720fc5638ac329de2454563867b005e2af45618d8d147e2aea493c2191aa5248e6b68cbe922b2b0c48a894492331d8c55b4915922a0ee441fcac3107e2b1a48acc8f0cf7439c5634233846619ec6dc46c58d8a1a4c181947692171b2495b48f5956e1d5456348ed8d5a48cca2446a99b86249c35441038ef616f428c802f020629946ff8ab502fe2b2c52994d31589040e2f481030c963794287863691d7166416c8dc291cf56d41b348d58c8e307402885071d4d233e78c823101ed223e3ed896f18761a8c2ab856b0fd9221e2278e6a910b1eac226880a90e7294c3f648398da6337437a47a18da644ca1a0cc1f068200423cfd01121011d368da8731919e4f4236fc57f0f3d1b3e309900d01e1188607b87d680df0e2c03745278706149a1d1c3a30535080e3f58202828717d40a1460180522e3a2f7c7d927b9179e1cb89988b53505c95e40bf865202fa1a8c39906a1161e2f492d689db17ac70d449f8bc6161a240c873015110162f1849e879717bc5bb43779ba20cea0bfcdad019903de2f2817e812303dc048416f82de02420bac175012103b6076809081e303c404840ef81de02420bdc17b0121034e06980908193032404840d581aa0242067c0cf0121032e065809082ff179c04840c7818e0242058c0b10121007e00f817e824b007c092401d803a05fa091c01d02450cf628186490c7906c6808938c82cb0e340729254801f015480881830f161dec19e804b07960594007409f92062b4c8628ad0801f06c404f8963001e2c1c57f8af9159e2bec57b87ed0d8a26246bb893b291a3574535400f8362027c4b1813f001e079c3f68985121a22d41bb948d0b5217ec25e8721043210142408d3f154d12063628480880b2c3c3a48ae486ef04fc2fe8bcf2a1e2dcc536950f16e61b1453741e7964a2cc43628b16801f06c404f8963001e1fb455986cf16622c5c570948d2105003e0d8809f12c604fc4c2890d001e2acc367948d1071003e0d8800e813f01c4300400f930a30c44b1813f013e003c038936a813f5504a468bb4801f262449d89851862258c3848d89001e52349b9809f09d9003e618890d12c616a457286df153e26c457689f52a560c845ba8bad12a21c1400741b192c61c242338f3106ee1fb40f381b104de10120f3d597162506c67988997131224ec4c28c31121a258c09f8d4b0c3e1884398888712a253dc72981b1005a079c44788ea8e633cc44b1813f25221fb43988b031b1e2bfa398cf31130a221c4868fe71ab5059602a878b02ca2cc42acd30b252105963c580550796012c19e877b02c9027e2958731013e2b4c3d08558813f1d344c2890d1c9a576c04f82191ba505964b194bf0fda26144c4890d127622141dc8d8d248605942a0801101ca3fdc6fe8aa6910b258c3f689891276206c295888518c6490c39891d9139e38740b2488d968622267b3890315c10f2e02585df00aa0f2c5968b19165219d651f8b0a87971e2c02a804b07960ddc798877b0a821a3c7598985131230c449d86f300960f2c40487c3167e19d457845419642120658e874915cd0f2e8948ec0866f2a944148abc85d701c453c416594d229c41e5816480970cdc91585410ef60cf43c5833705d648ac9238f550c8e363466987df08f6012c2418e9b226e235216dc13f164a120453e82db162d221e4c4893b0dea265a175d22b066e334c19e8337088222244468055110e191c175488d8f1a43f444648879112221c2208337067a23563c5877b0fca1f7c2418f550096223674d87d727fa0cea444c88708820cdc19e80550f1a1e2c3bd8cd31112191c6c691371eaa1f7c2418e9b0097012c55f48898faa37bc7d684d10122035495882ea891b1f943ef848d09064eb2443c3372456)))) (q (q (ReplayFast.packedGroup 6 0x3e7c6ff4a278a3a119c40d8b491a7a2ab49dd8b01113e2dea28ec0cd163e147459586c926a114760668b1f24fa1e9440a8d11214231ac1c083bb155a2a4c53b8321144e2c045158b1105aa2cacaec801b166a086428e4a2b8b9e1b540128d6f0d1202a2513c81521422ab41908d1107760e0463580cd163e227c5958f31162228ac2ea84410ffa35ba50bc68b1abd052e73385dd058e052a503c0d906664e724ffc1131e0d276e569868f15c127661ff85b283e716f46eb40d38c86191c32580d1146e09c4081802f139e3d52068c7eb0d1228dc0689277146e09c40818451005e17a43448ce11c7e188c340867f2a1615442a580d3002e484460c8fce81a300bc02983b31a7a206cac781f30c46034489f892c939f0c4471f49c7938e0bc434086850b4a005a4e3c179178126de77783ea92471e1c11c8c7d0c2a0d8c26b95b48f0f0d943c3836884f703ac004827a8b3b1374326853b0a6e1674491437386e609c23c3c7872b6926a64db84359cce10d44d449b7919e26dc63880ff086e185c38d84d711cd26de4e389b71901271e4678617136f137c9fa49a98d6e399c638823913520d9cada84d70e4526a673382390d6e31c43078722933b0ccc46787d685f7210432482fa92fb25f4558899994fe1d8455749979eaa264e138810292fb2a741df8a7f12fa2a7c3b18aae92fb1f943238aa3189e2a9a4b2cb2105d641bc5574955846a0a0247bc73f11ed252e70b949509c618524a2d34f16792506547874b166524660d283ea91eb1a5c42548d58efa451245cc7d713fe3e7406591bb13ed224e3498c78870b0e141c88a6290e729bc0728af88e631cc46e443418d260d02421c5030a7107d61d881f4889f113c77147f5889e3f8236cd12b0fe11a369a9882a8cf705e45c2462ba18a2c7a311c6e30dc2005a2e1cf5502050f76155863a85fb0aac31d82fb8c6e047c7fa42ab96ce44da146c6dd219d007e4c28ca50fb6203459186c9165d007600f81cb0039007e98f81cb003d09864b6889d12de241c2ea82ab201e002c6f541eb99ba07aa123c389064206fa117c44b051907f636c844f101906d620489ba82cb0394513410382ca040c17d8c6482070f7455c822f14ca040c55d92a12462091c33d8727145a27b454d8bc901ca0e1c5c9890912262e2444e887b187e464482a8623026606d46a981fd10ae09844c942fb845e040c9508abb02ca0f7455c8247102a2b2c55f830d122e30ec700887282070594117867b05aa3fec0b2822f0cf60b540818acb0482322a081c67b045e059416a8abf07ba0bec08187330f4a0bf40f98dfd15790bf633d81030e661e940b282fb077208bc16a8abf158e2adc2de8a6507ba2ae41238a9b179203941c3880b12e611041f882fd0e421c7c2bf87f485fb0864aca8d53092222e40ec8dda8207059433d82fb045e0b5402983b92b1e1f943f58ab7157e299456383dd1572091c286862b17c6086411b8a9b17920e1c6a9801b117222d455e893b130a040ca0342fb82ca19ec1178c8b05ab3634adf83b900a1059633d82d521a2256417d822f156a2b2c16a8165280619ec1ee82930f4a1cd428e93a9046e322a0b2ca65158e0f7455c82470cf62b0452981651536235499442d587ba2ae41178a6515764a8417d8acb156a0e3456390d105a90bee55a82fb05fa08bc33d85c30c8e141c753805104e62fba2e1c22f157e0bf455a8ac714ca091c55b8e1d127e20f449b890d07ba2ae48689131158a2a0413c83b315823f9454d42fd845e299455a838d158e091c3f28abf21a2079417d8647156e014c70e8937127e361441e8015226211cc55e8a8105fa38fc84f8284845f08bc54d8825076a52ec55d8ab7157e170c6278ab48b872b1c2de83dd1572091c6888acb1a3a41f456085139c0224d2117c22f1596271c289867b21a22564a5f8c8a8a272afc56383dd1572091c55d85130ca62adc2e185bd1582131c6a58c1f0d19144e1178acb15762ad455f833f0fca0ef400a8abd019a3db42898fa08b870f7455a822f159654240668abd002a2afa117c321067e2b1c1ee8ab9048e28b44f685c31582294c4498ab5265e0e0c5c0875718c20d5c4c28a81108623d4918870d045d23d61de8ac10cf6257408488f49127170c5608ac707760f7455c824719a6170455b8d1d1575170e56383dd1572091c2e18cd307762afc55b85c10b7a2aec40cce010d1b24d483e45c386420cfc1ee8ab9048e2ad499783830fe20d5c4c28219121a1c8425e85c30c96352c55d45c3848e2ad44d48a2d13da468c12f8a80891f249c38f43dd958e0f742478051150219ec2e186911231123e2e1848f156a1a3404e82fa8d5344a46c9468d8d1a2a6c565848f156a0f745328247135228b44f686a88b87123c55a83dd14ca1a3454d8247135228b44f685c315961aa6a358ed51c8a3e8c55d45c38b86123c55a812105f5170e56083dd0d1a123c1df8c8f258d123e1ee868d091e19ec2e183dd00a2322c348c64d09ba14dc29d85051245170e56383dd0d1a3824247c3b90fca190c24743dda35a2a043468a9b048e2f241c2869119a62ad42e18acb07ba4cbc5608357043232a2348d1ad1915170e32891ad0d1a2b1434885f90f165484a68871d0d5a127c2e14691a35a3db2346cf510d1a0ebc55a83b320ae2afc33d8c4f15765674645468d8cf6) (q (ReplayFast.packedGroup 6 0x1984693839901d6224c2fb8169010e081c48e466183fe19841124c1b960633dc175466199f2062c19f83c904ba4c8415480870f5605a43308cf2982b30ec5bf8cf90ada232c2228c9903160c8c4ab871507fe21549e88a7f0052212c432884f112e211c05a80d90d1217d472580eb07322fac0ff94df044a2fcc3be8a151a522c4a53fc34b069e0e5c1cc802b03fe0bac4278b8114fd1c5652a8c1514721c5452c8855187646d43bd877d1492306c1c08387231a288238ac05b00ae01f403f805900f630843168855187646d41c4871517d5308661d91b50ef60e2442a8c1b9bf62faa60acc3b1b921a6c5224bf38e2240f2251c4a31fe52f6e2678d6b0c292f560bd83ec97a740c400b4bc7890a49647488684978b295c9254bbd82f22ef25dcc7d522a244da122c24506f52eae61d8d58973f015438f4b7981fe31c253fc897044925f6a2687fe8cfb00842d341578e3e3d140ab86798bc61f5c10780c9108a53fa0abc64302ae32fc38f94d10aa23d1428886510206152c2f18679140e20a44be8239046219f2503c22b046a19f603c86bd278919e638f94d10aa23d1476286eb02a61dcc3de87e10e724abc13583be82af040c38f94d10a96178c40d86ad28f61f5c4028ec502ae50343b944f3890a05ec3429439138d035645c881b18c613cc79888b9279613cc79888b91daa1cb4798836d2b72367c5a887330e6a140406a825905e20a742118b9e89e722e440d88e9005e09c4a5d8b5118c6117c50387a501c62dbc39a87d70be2084412b916b0ee613cc2a5867d0cf21e8c0eb807303f1298604f8a0784e20a4a4cbd0470e7e574245cc8e921420ebc6c689970fca194c45c802f202e3bdc09f8f3119b247d46a88917183e050c989926b140d22e64748b51075e1f943298d8d14c21e9439a91971171298640489531e61265e071895304c52596071880891d323a40e383af1b1a012c396c0e30e5923a64cb804b175518ae59086c9165912364b28b2c84c7038c3158b108097071c0258997038e098c025c3af205a1234025871f0e3a08e426d84d12b4a45f45308078891b0ebc8168b510fca383c280852314fe1c72131c263038e334c21b82d51eaa040c5bc88e920223eb470784d10a4606a40b787df0fca3e14246426380962de20e3c1c7177210dc1df9402838f071c071826312a709c44a2cb830205098e0e38bb900a2098c4a989451689098e0e38263163e0d6e36a8b1084c74d440e3c437177201441318b51103656fc3ef87e117821ae47a4810306da23a470785010a460d7406a871d0e4240441ad82f107d206ac0e384f29783015488a8b6e89f3450c399435d86ba03cc808871e84c7012c38f871d047208c427c84db00f2134433982631d2e05bc64b4263886e012c081826321a2111cae2877289f300bc859934884c7040c01782892856434422383f909f24b545818b2104c622fa27cc3f909f24ccc5484bb9886e1fca5bcc71f0e3a278c26d84d10b4d10de21b8b79172e2eae0718ba996564c044044b978bf21e2c4f1871d2a0e1dda5c7cd4b097a1bcc97389fa96f71104071811a96f3265c21bc005086e52ac0664437ab5e04a421b8b79000a1c8426895b506c20ebc5bb80e305252de65bc90a1000a2ddca5d8051259e191c27f8ea696f30014ad78b77046204a421b95b501e64afc118800522b24b3a5bbc5f90f16534438e90b309b6134404d81530b4d2dbe24287d696cf36742704b578bc204225a8cbd52b692c3e26b81a895db1794309861101f62e1c8744aab84e20154a69492381fa248a525ca4b020529fe3c6901122fa298607992be94970ffc4b9494b8bc2190c8a4863b03a6252a2d3c7730eee169c2aa4a2b91ee2a3a513c3e722ee554c23144e197f613845fd8c8f10360ee4028859c829b1374605814d0025264e39a864d1b26137407b820b0e411a465728a6d1a722b422f3c33b06e51476484889d1e0d098e61d89ba81c72d1428e80e304c62c048c686510fbe0eec40d426384c62c4434887e50a3a2d242fa899304c62c440718691144e0cfc91b8271163e1a4c54983bb15b64d4c2f34a27a3422ab2131c9931526038c28e8b49104a192c556826316a22b6a4c9c0e3077a170407183bd16221f94348c5f501c614745a4865315de2caca2985bd0eaa41f42898b3481c72cac28e8b490f521eac0718aad0d2224d461d8eeb13561efc3f6869f1dca2582348c51d1692038c5568a770f521eac3488b0128a603943d08321070e25cc4c98411081e1e044b04993a4260dd44c98b1e8d23289c54980510d221d5c59a4691952649f43488a2a944f038c5568a77144e2b6c28e8b4914a2273450887a90f5649f43d283b90bbe323c5888aef0d9a32544d589850e6630c4a7340e394ee289c56d851d169249f43d28a4b1f3e28ac54980e31bae2c7c0808b5d0e6608dc257824917c5038e53b8a2715b6292c5158a93126e30c407185df16221b346f492fb163e388408040e394a21eac50887a90a3a2d2453b8a2715b6292c1d78a2b15263b946e1893518761f9419f89cd1602514c32b900301c6040a525ca2715b60ebc3f2851d1692191c3268b111602514c5218937126a243461d930917b6463a521c6cd20fa1bd43e08fe7130a463a515c76315dd289e28e8b4908ce206c5138a930fbe4d4c62791311622237c63180d31276) (ReplayFast.packedGroup 6 0x1d1c52a40838d9a020c245c48b071e28c2245c56d14aa012c5128395091628822b6c3891451144e05180a70d921a3c73887f08917010423ac75f1469114e18b92ea87a71b249b4404b80f601f402c807f00ae016c02585150e9629521d0c4091fb50e5e2e78c5e809701fc03e807b00b6015c02c804b12c10c26267861085e709c452042ad948a4c14a0986cd01a628f2025c04b1a1109ee41e827a80970ab452e804b14aa291412e87570ec6292451a94bb00a256fc51e8b6714721a6c289941284f7112c9fb404b80fe01f403d805b00ae016452a804b0eae18b2025c27b14aa012c1568a5d014a029c179871f0f4a1dec02a8a410f96256c61d8eb314890bce025871f00aa24e43bc427b84ba0bcc13d95730e6909ee245804b80fe01f403d805b00ae0164025827b0c59012e10c82ad14ba28a405280a3009628c4204839708ea4e4446e404b94aa28a412e89e300960ab452e80a5014e1d8452c8fad0e3a3ddc107877b0e6a4ecc3d287b520c21f2c4ad8c3b01621fbc51683f104ed012e38d8a550ec2296412e83a117221ddc18485e3009649ba184c1a906110e863b987770f6642ca184c82914590ab613d8a4910920ab451888151a110ab623382ac85bb2ee43eb42d78bf20b5cad7878b0e3a53445bb857124de399c9fa42d7aa724f92156c25d04f6292414c881d10910a663c585f905ae2e5c4f182ad172219e40e3829885af1e2c38e85f9000a52acade42ad8f1617e44f187730f6a46943c5871d0e72148c429427b8eae295210ec4cf0c29081e3eb9137096e14442d189eb1cc107fe4b39490832b0b5c184418b964a3b7458b40dbab6a0252060c9d70de902e61d58cd4810f154c19d402b805602c40608b4a8057030459680c1067e30ec8da83ff0fe215b404382b7017204ac01587151196215419189af1dd620c44278867115609ec6df40b9818202c442a83ff06462d2c50a8a7929be02e41d090bd20a630ec8da83ff0fe215b404382b70056030438a88cb10aa0c8c1d080e11062213c35385b9110622ac10e8c09217e05a205cc087187646d415b83ff0fe215b401587150bb623d2043c85506460ffc1a7802901821c5461d91b50fe215b40ca80870e1216e461d8323119611444ab408790aa0c8c1ff834f18761fc40ca80291a4e021c2fb80b9185e30ec1ff87f1236a15b438a88cb06462184433887d10620ab44ab83d308aa198c0b4408790aa0c8c1ff834f18761fc40ca91b50ada00a469380b10e2a247404383a101b6286459c8e5d2809021e191885507fe0d3c69380b1067e021c95d8b38810f30ec1ff87f1032a46d42b680290e2a232c191905f20ba20c4427888310ce22ac13d8c090d26021a060c0b10e2a232c42a8c3b07fe0c8c8da87f1135615b406085f50316197c34b81ff1a4e0d3c0148831109e219c455827b07423caa0ffc18b119630ec1ff80b113561fc48da856d0e2a1a5c015884f11560b74331889706460cfc1e4891d17e609743b0926883170cfc42c81ff08a630ec8da877d07fe1fc44d588cb031507fe61d80b1236a1dec3be83ff0fe203042fa856d13561c5446588550646275459c871f0432349c1a781951062213c43388ab1829030661d8715016207fc4ea8b050806228c43e8d5917d60ffc3f891b51196215419194df0182081c1a741ff97d630ec8da877d13560ffc3f888cb08a6537c0c5c0c103164b6416e81ff133e229a060c02b187646d43be83ff0fe215b44d5871511960c8c418884f13b6220c44b88ab123a089416e80c103fe4c32043cc3b1ab20ffc3f891b511960c8c2fb80df123a05a40dc808688a730ec1ff87f1236a15b44d58715119621541918d27069e0e8401481951062213c4418867115609ec103c5f701be2474043845308aa081cab64087a7a23264043820697d730ec1ff80b10fe246d42b689ab0e2a232c42a83230cbe26ec34b90db136a27e4418884f1096219c45594df0bb6349c1a783a104f5176e61d83ff0fe21a5c8da856d0e2a232c19185db17d50b761ff8323079e4b6416e82a897d7276c48e4a7f8e8e2c822edc6630bb607fc96c49db856e47345f94385867e0e1481a40b18e2a232c42a8c3b07fe46d43f8856d01624b8c82f8b2d05d6274460786a1109e20c445588831cee11441c393d117d6414c1548087810e05a2058cc3b0fd646d43bd83ff0fe202c433083c914fe2b5456b89db02ae2b6a53fc7eb016229fc610882903ee26445864c2187fe30ec8da877b10aa1c7c10c8d2718420e1c1754c2181620ffc42a8c3b236a1dec38f82191a4e0c8c1a780290fe21a842b685f50e2a232c4d590031062228c4338c15870e09ea53fcc3b236a1dec42a83ff164e1c7c634821914e20e1c69340b190aa30ec1ff8323067e0f2460a80b114fe26bc59391b516561dec38e871f043253441a7926f19a62f3a53fcc3b25c61fac9ac8dc8816329fc61d8afb184230ec1ff87f10d1246d43bd8eeb0d3e26d438a885506460cfc1e48afd0e3e0864693834f160649e44d58cdf253a20c41158867016230be1c380ea98434b8c5814c1b93b229ca60ac66118761fac19f83c926612e064ec8a6e94ff30ec1ff958a91271f9430983811d95198661d8cf91196111464c818b16fe15b49e8832312ae1c5442a83ff14fe00a405a884f1096211c44b88ab10ca21f460a8c1b1702))) (q (q (ReplayFast.packedGroup 6 0x158c1b84177816227f401e803713e224cc40a8a15143a1a6c8c58d350f8241f209ac0b113fa2814366803b007a31a476b89e0806f21c409989f5016227f401d8039140a00dc4f094bb13d20c841c1837b118a224425b4037806e00e40f2813482672854099817713c246b43654177816227f40bb86cd140905de05889fd142a00e401e8625123623e40bb89e9140a1d543f38a0882ef00f4058952e826705dc09989e10a3e27c41dd8a15140a16f42e0451f942a28140ee8a0d026627840588467087627f44fc8037007a16f4331851f097a1c7440d86798f162842331c03911e6227418645c193f202c44fe8d11143a1a6c40c435f876a20b4add881a82671464058812b02660e040f9417783fe2822099c51902ee27c409589f9016227f409989e9075e07ce32b87e482ef14640958053016227f44fc846703fe282409989e90e321b62099c5cd006e00e4072813310e2227480440b1816228240bb8c6313ea07cc2e0835f13c205dc01d8037007234f44f4889f0a5619e44fc45c182ee31ac4f280b102ee318c4fa875d14110d7e0bb8c6313ea02c4504864b212607ce3ae89e482ef02c450481dd141a28540bb8a01110e1d544fa4135871a04d20bbc17703e628120ffc755142905de50a81ff13ca0d7c4fa81771b190d7e0588755141107fe0588757141106d666982d48163077450681b5143a041450a89e50162318c1af40b1836a287450280b1140207ce40a801513e106d60588a010b820e040ee8a0d03fe27a466688bf118a30ec42a893b142a06d44f883bb05aa28140f989f4836b33e40da8cd10d12407c4fc435f8ec627d20ffc5c10766279450a83af13e20c1c1da89e1070200ec01c844b06fa361446e8c6d140902c62e081dd141a02c41d783b30f720c441b9829281630774506888706be28742e0838113d2333445f80b102060dcc138833b0672198c0ff47b98f4a10e449645c1807600e46c68c0b13ea28143dc8a0104e227b42e089e91a3e230c47c87e68b83302c3dc8a0104e227b42e089e113f20394191803b006e00e41c38c108f7328142e089e1181627e46c689f5006e00e43dc890f122623e443d87e713d203941c381328fcf00dc01e8a150ec616f44f291ef0a3d1ee634585cf20de17ec4f484bd16ba1b6650a86cb8ec6279233cc321128519861c08ccc8a3b013c36541dd83ba1472289c38f143107760ee8a090e7e28520eec6610a2627f4393867903ba27a233cc51313fa1c9c331802f1402281441a8a148cc7027450e80390c86302c2f08cb3070233344f883211c8a22fc204868910aa224a330c9e50e96285231acccd13d115b680d82351ccd147650c87471429144e50286cd1b1e285225bc6cd007200f4312448b8a0e32dc39c85310e42082c2d091370c690e86195944486df128479e42f3809622747dd81150b8a203462e836f10b90ab657b868b16150a1655c8acb13762af213dd50f154d029e38e8b52814b0a7c14b817502d6152403c40a3975a045428e40a183de340c45d40838e66519c50f8a0a80ff121c142828704a63eaa03ec97b27461dca03dc721095e2f8a02dc77d164d01660258edd122e307c61d89bb1a861b9c85c8da280af1a8c7a7404b809609ec51e807b00fa016403f805700b614545228d350f4e2952025c04b144a020c52c80a504f628f40508a29076634f4522881b0d9a3234220880914a21e942288a2d0e660db419984191e4a12dc0658362814309ec51e80a514ba012c512808314b2028405182f314620ee405391ad0fca28841568113070e577c49b40a784f628f40418a591472029c5208271145a264452240a784f628f405386d5148a2e9c40489370f4a30c475b8edc85e709ec51e80a514ba020c52c804b144a028c225838323a60e8446d81130cc22884516882b235a0bca13dc27b14890e861c188d884f7029452e804b144a020c52c827b14620ee46058a3907420ab43258647126e24d45108a35116a30ec8c7877b14aa1d545248c7f0e3e249c51443a1810629640258a2504f632cc518427b814a29740258a2501062964051827b183a28a4190844b07060e8420488dd0a261b6445a8a410d121a6c2f48893147109ee2338a5d010629640258a250c96190c5108a39266e4eec51440a5809628940418a5900fe01f403d805b00ae016452a80a51a222914518827b145200145168445191a122c51e427b810629640528d1114620e0c0418a59014a34445188a450146029c2b68a3d0d9a1be413d893e8adb012c512808314b2295403f807d00f6016c02b8059091702746c6862d0eaa28d2052c04b144a020c52c80a50142028c1c083b3077a0ee45148a211462112c190847311ba21d46c287b9147a048487a8a388107016402d807b00fa01fc02b80830cf111d689b87e70c7d020e03f807d00f6016c02b805914aa020c3a385148107295423a804b144a15b463f8a29091602840518cbf1472020c5108de301ca32c2041c04b144a198c1298853010515b652a848b014a029c3bd856d149a1d7c51a87db12ea381c3e587a5196e020e51e80831489214e89b884f8a0e0bea38ac64109ba44a471446a7805622da331c663146a1d7c52a4697886a185c26f84d7204e239a33cc62d0ea62952331ca450ada29345f78083147917de11b836118a656d22edc02b1855168e0b780788adb) (ReplayFast.packedGroup 6 0x56d40ff84ff18e218ec83d813906d109160ee802d0c920eb4628814902720914794833c848b07741d68c51027210bc1b081ef008200b432486e90c7a141c27f80ef04623d6a0eec2a7075a01040ee802d085e19243fb8285048a1f5419995b5285213fc31d811f0dd23c0c946857f09a21244163879c848b01041d681dd0fee0a14016842f18a20d8407c82cb18e211b48c0857f0af609147ad850704c21cf2153c041005a476c21783ad100a07fc628836101f21aec03b85790afa15cc12282a70fb2029a153c42f0c9201041d6848b0a0e460430e873d0eee09868608a0f0921091632485030a61077621795a303ba471210ec0ef06c5053e1739006805b053c016864f080a10ac10e402d829e00e402083ad02561464130802d28a61f6c4bb893b12de30ec65284670632091419482f307e210643f88aca805b1f6c4bb893b12de30ec65284670a3200b41f8917d0832152c15383190fe2529412242a78fb625bc465868926320ca42288ed1079e1b0c0b08682805b1f6c4bb893b194a119c28c8365005a2bdc57d83190d9a2644406931908820ccc5de926b27de0fa45df817b2b0a13344f7402d8a32119c1b282f3005a03641b1836906660cd4ada8f4500aa41ea016d33b0fb625b42e28e6d12de307c63d85cd113a14642ff84bd0ad200b418f832926322ef41d082a700621c721d0c2d108ae317400b880b0d8615443d28be1177d0a9e0258037065a0cac42b8b7107420a9c2619394805b012c01b87db12da1714736896f183e31ec2e6889d1712429c80084a31b8620cc5b888e511e200b449886fd022a410a1b2c7db12ee24ec652868906320bce3ed896f183e2f34122c03700961f6c4b68b8912de30ec60f81bf214e09145858b311382171444787f10fda13dc9074245809600dc3ed896d1712429c0df8977127625bc2608dc310ae2dc4472886d05e626e45448b170d8e0d942e98fef023209121b2cc1f0bf61c3c251856b00590bce02580370fb625b45c490a7037e25dc49d84c11b8623944b78c1f200241f42e68c7b1a961b34252856505e600b218ccaf715f62c1c73686cd0089098601c814f0082146421787db12de25b460f88cb04c2340414286890fee2e9418c94f5009600dc5c4842f0cbe0eb45e681bf214e0d942288b831f16327c3d2884d0ee6220c14481b686cb012c01b889d24622aec55f8c890bf61b3441989510c3e0e8c47884ca86330ccc82d8297045a2e445ea4285885e50dc4288e3084c3053c21783ad168a2c445958991158a0ccc82d8c5101f204d4a884045806e317471b8044829f00e4020814f08560984327821c84c30eb41308285058633520a7cf31007201040a78261050a1064199831908b650920a7c64f01fa4d540a7836508da136430c85810ae64bd497d42859e620eb409f87db12de307c61d8907050a10bc130833320b6314406c80f90a3e1a2428995368a3f2014638880d0c3a4a9a289cd7d021a2be2130c7db1e6200dc025897712763b44406880918ba4fe45638abd15762ae422c87a91066434c47f8260850b1f6440b8ed1101a110424983f108320a121b2c3ad0c9e03f49aa814f043a0d94628846d02a6136430c8be925f50f565448761162506de1e683d5031206da25bca810ec22b1a1b8ccb5150d0bf622d8e9305ce124210ec14f20f100e61c98038826b31c49f1403bab6a1f5432781348073010401d803883ff56d45a88e8d1eb5077624d82c72b45053eada87d5026b03f410e403b952a2d447704039808200ec01c41339e0e0dac41540b18a0e30dc39c403b808200ec1d6836106c608c411c80ef08da2a543a38a9119d609440a7852e807700ec01ed17d008210b473e9011152500ee02080399e7e2a3a01bc037143200e44f8803d007602c41c9839513ca01044f040b1807600dc1b88a18807702c4099803d03fe282401d8a1d0efa2852099c13303ba283401e80b113fa376436181ff1412141c01b8a190076287450282fd12de30ec7598a010c4620243d289b3026902c650282fd016225b217ec037205d02c644e84b68077285401d813305fa32fc05889f485fb19e401d41ff806e28640998f8123be27f201dc513141100e601b8a19071e00e40ff8132807300dc50c838f188a00dc50c838f007600e472a837a83ff00dc50c8f810b9630148044133806e286417e89f1026627841d387db12da2e2401d803903fd0bf628982fd1411144e50a80370ea6286217ec2fd0a2625b217ec037143204cc6b389e082670bf401b8a19007600e44b68b89026627c40ffc44b22b904ce4fc81dd141a04cc4f2896d113a341c04089f503fe2824289cb89007200ec68f89ed026627942898e210c690bf609989e513f200dc50c81dd141a28543af89f50102341c3ed8753123e282446382fd13e2144e09989e5006e286401d80391a3e0e244f68e2113d10dc61c489e885fb00dc2894177a1461ce2099c0370266286209ac75b13c904ce3b08a14816300dc3af8a188103141c32482fc807b00dc50c89f50ebe285201bca05006e227405884b713f900de502803713e204cc4fa803d13d20ebc6328c8f02ee27e201ec0b113fa2814366803713e200f409a89f913f6247c46380810cc23442040c04b13f2242405889fd0b9a52143668037126625fc040898f007a287434d8d2b23160b4c83e87f10dea)) (q (ReplayFast.packedGroup 6 0x178c3438cf108361a2421f8021012e38b418f81d721da12440858381028e04c42f886410fba014c1e2828104860a8c8c18b4e854745fc3074147828e04f430a41518d96117433d843f004205e42f181c90db20e7c5e385470c2e184415190fd271601cc15d8d6b02a2124236cc43f0d96072422e81790cf600c43568fed0d5e1aac20d938b057643b424886d90d121f741c09289168d1b660e484910bc6205c1dd83b917b632e2365c45d087e05e42f18553073e38347f682972715183e75187ec887f178c0d440318bc606a421f80311722337c14b8fec887f135c010860f02f2025c71683331d424f14151c021012e178c7f682a3073e185c84c854721f2069487e843e8c1f05e40ea93c50c1e3a840bc81d5278a07442f1928f09ae00c419d8e6901ad183e0bc81d519de4f143078ea08d730e246234695890a05ec342467991320b9a337cf33291e2a5a331c5e3138d1986118905a808b24dc022463d814617547bc83210bae18f40118c6f0e0a0bf47368c5d05cd18f62ea882b123a217c22c8917126a37a4022463589c223a2203c407269918ce55185d5154918c69a081028b1f24944c286670cca3b442c742f385e6092a317c2cb049518964dc8b170b322a8a2dcccd90daa265c590404b809616e2117c04b1ead00de01b804b045d0d0601b804b068100d601b804b00691806025803711d5149e01b804b0a4d097e01b804b04bd008e01b80228bd7012c99245d1806e309a2e0c03729f116d601b804b0e05167e01b804b0c010cbe01b804b065d166601b804b2a91165601b804b1025163e0258c9a8adf00dc0258d1480df012c01b806e8807012c201404d806e012c0264569806e012c2ca4565809600dc9f64531809600dc67a42b3809600dc159452f809600dc34a44138096104a28fc04b0ba1144e01b804b17a1001e02580068a0700dc0258f6089cf00dc2da44cd809620da251c0371f71122e0258f9a885700dc4984405806e012c6f943d1809600dc7ef405d806e012c02e43a3806e18ca1d0c03711510d9601b83d0863300dc0258f58862700dc41142fd806e209a179c03710410ba601b804b16e10b9e01b804b10ad0b2e02580371b850b0e01b804b10650a9e01b804b1099022601b804b01110a16025883080cb012c03242778096212a130c04b1729092e0258846848b00dc2c7422d806e207a10ec04b0495080e35693f5241621120ffcad50d9a2b420eec1011971050620c82768277080c3f640f9839e56aa058c3291591029eae0836c807b2ae49ae8ed0807327dc97f402d875617da00ec0f9005a19240208039016200748be80a709b6122c01e8761026b1d3c59f40a787e2021452d9063185a303a00ec02d075a029c00e84ff03b900761d680a706d204d400e802d0c9218ec09d814103bb56d41b04141899a14cc2b7862e814f04d400e8077005a01041d687d9028208f442984db03ba13fc25d8575014d0776ada821c829307bc08f8158828321dc09ac0b101f200b48ed8041075a1f5489b836106c608c409a8149028209120a4c7d9102e0ba20a0c5071eb504d689b820b0fb205040ee8134828318c42f586490292139a09ac6e926c63d6a00ec02d075a00743ea913706c208b4236401d816200b43248261050a00740f786e902823ca200ec261005a192431d828504c200b405880f923b61ae43248041075a047c3748f290b3e04ec2988369003a01e409a81ab205a134498f401d875a0da4058804100e60b0c71c82bd003a12440ff83ed25190a16130802d0c9218da130c02d016203e43248041075a1f6428384ff0a060a1413081f100f218e409c811d045a0da2130c3ad04c10a161d686e903de07760ea8817092904d68c9823c8177007431d40b1805a192405881dd285102c61d68135017645f4016864901f20a1415380b101de0b2c00b82fd23b60774153917d0bd20eb41b1846d247a51ba165c64923b61b84a148bc508d902c601680bb22fa01041d68335205a02c47ad42a7823e1b8c31e4285805a192402083ad050902ee09a80f90fb200b43248041075a01dc40b81dd2b46106405d82858a0e13fc130cf5b205a03be077811d02b102ee03a85e90c7a4614527947080d7012c01b88cb06522e0c76884511f16429c0df85991eb2022405d88ab00d505060a0863a848b1924a14863d02720d8a09ac02d0bd203e48ed81dd145e04d4324863d028214e209ac3ad005a03e409a81dd0c9217a4020850709fe3d6c8af811d0c71077601686230d8603e43ec8817075a0774122841906664dfa122c5e905f64c4a0eec0f90fb2205c01683ad0a0e13fcada81dd262504d62f491db0c9201041d681490272210409a959909fe03bc8168f5a83bb10649bf41358bd2192431e8a2f09fe0bfc077902d13cd03e6016864900820eb43ec842f03ba17a407c81f1048a052409c884104c250a41b081351eb50986324959909fe21dc07742458bd210bc3f5836918a204d443b95b52852187483d8b9110fd03e63f5802d0c9201041d687d901f23144a14887f048a1acc14240f9805a17a4217864900820eb43ec80f9048a50a41b0813504c22014142867f059648fa130c42f075a1924a1483610bd22e941168e8901dd091621787eb075a21fc3118285170e2e943378313250612420eec041005a10bc32483ad03ba07c412287d5066a) (ReplayFast.packedGroup 6 0xc0e84286ea84e7102c8c4898083db200473a9514825f1df41838ca2820b1a8431740518f520ba2026c051009a377c590404d83da2b9ca468b19025e01345698c4f1612191c6c6850707ba0aac753863703a609cc37485ad23cd0136082804d0d121d0a082c10512c60132082c105154a0ecc0f68302820b01440828b0916322c6c5908c4f15a60ee43aa8302820b013434481210c86392c59280d9020904be19b8b1c820b26f43f283b90b322b4a026c04d15f2041444f87e116120ee40978b18820b013457c8105164a048440a88fd163104be6278ad2820b2c640268af9020a262449d8b21025e2b4c1dc8303181654d2097c7eb025d0c0e3ec8d790fc904be233881a809b2c840268a6f025e5234573404d963201345528303164a2c841d9805116361f948508ad30eaa2b9c32388808607013455281ed15ce30743238b091632014458d8f3116421df418187ec866f01447e58b1a83db2c84097c051105d01360728051163601345738e27183e24d40978ad31642387458c412f80a22c6c072804d15ce389c120812f164901360f68b2504822b4c1cc8b210a32014458d825d137a2c6402681e51dbe237449b86fb1c56202a0f6c0e5025e2e4c2fe8b090fa236341c083b912e61024569412f921a2614082c051163644745904051820a01445698815164a2c8458c81ed15f2258c19b812f07723884552839d19a636345378b091e622e4c4048c1f126a290a1cec05115a60cdc0978e21154a041440a81ed12c62be458c8b21164a26f4241839d297e29bc43987d7063e0e1c4b98411081e05f449b89850f421b9c260848184963c4c165412f83da2c84474812e877712d42404337820a014456983370c520eec36fc3af1b1a205411b94bf00a60a1ca75831716ba31fc1ac86de877701445698337075e18a46c683ba8c53014456981ed1e62120c45c802d046e45f4404895f01c5120e082805115a63cc4584881503da258c57c8b1916422c943c48ae6866f040c58c833713222c2219bcaa502060cdc082805115a6205459281ed12c637244c288b515f252fc5c041ed820a2c6424187dd0c862c240f6902d01ee0db42a0c991020507b624186431612150408181ed163d15064c88b1883db04140288ad31632205427084830c86150431487b90fba31a4029958f154a1b945848a6f0fae06a418f812509ae0e1c38e901112722134275850b22ea005c220816b03da075a314c10500a22b4c40a84e10906190c2a090d9066e3ddc30294a8890704140288ad319661f941d7847b09060cdc58f94a91d3603da21dc71906be014a14cc33b0c4104be0978a8a80a3119c082881b08ce0a6421d809d00a2071a21dc299013a0eee5458b21025f1d8c5734105964204bc569810511662c72082c12f15a6041414ccb09189e2c62082c12f0776041414c8b1e877704bc58c889f15f2318c57387e1077629bc5698b2527762a941d9862916410eee097843b07762c7221dcf6515ce533c3a243bb8fbe192c21d412f96420eec58e8c6b025d0eee3ec83ba8e8b1d4454544818a124d221ddcb2318d61f8463283bb154a29bc7aa810309021d145fd8c6315f2258c5848f3117651d166358c650fc20eec5378aa50e8a227c5848f3121b2090c7c98ed68e8b31ac63287e10776532c02482ed035112065918b1f015239fc2c0848108b6117400b841f1f2e44d47748b1b008e067c54591b10e8a096458e87b30e692136812833a90970ccc861484797421c7a422c8ef05cd20ce22881028fcf3b447d18f8a8b3b137483a8d92876b19441da88328a7f1f9c29f414da1321ba2028c1210b3a053402847158372199a2b6ca030e2a31c42b645f38be603da41bc077274920d60488612906703f4491915f01ed20c63d98778905b026c04b8cca904f20541df48238fee4c445c3482181361f5c8d393b2829b05342ce415b81fa0ec4327804f22223efc0ad45eb8bd60ba240fcb2f0d861b246a08b22903323dc7e98a94902729a43aa82ea8fcf23ec17447c18a1a3e1a3c3c0fd076208dc3c347b98d9603da391cae50ec62c4a382cae9151a1d8c5964703858e2552365c2532a7d19ee6c985e3164a264c3d28b57218a2c5a312c237183a0ecc5ae860d0f0d188e83f80f685930b24391443f81f606aa1cfc1d319d9001e23982b1000d0a8e4288b1e85031e943b981dd81c62d1a0a8d129139502e611480b88063178c1b681dd02f200c43f586ad019a21fc677403183ba00c4361813126a100c604b817903ba05441408131006210fc04c85e319de1a1c34486af19e20a8c5a4839f0ca207e40eb8441277d0e7e75185e30c2a03649a881ff0c4a313c6308aa68547049432881470fc90a062f186232a3645220a8c1dd026200c40bc80970bc605443118cef2a361a24625810b023e0a049dc896f12da30ec5c4860f15664f34a184281969e2b7c55893771c79077621f85e3181a154c1cf8fed052e4ae4166909882a300c40988b47249e05e49a886c3245233bc3448c2d0c1d04c621f8021006205e42f1845d0cf61b2c0a88cef2a361a24356828103b207bc0e281310c7e077415193df168d1b669918b4683bb19340ee42bb8c9a32e2151c2a30c1e26144c48ca512761f6c59792210de90a8e5a792291aca2cc2140c45d0cf600c40bc815119de1aac9c5897b278a0aec36586ad0132))))) (q (q (q (ReplayFast.packedGroup 6 0x16634985cf13820bd458581530cea321c59490c5105631743d2873309d645e402c891705d2241c38a4483954e1a4c2e78ae914e22f3c6cc85fd24262c9c489877b187e123a1e5c6930fda1df4593877b18fe1c121e0c5f51f5244ec47483c102a620221e0c61b196633943a48b2885b706840fc41f781c62e0a0f3c0e3120504c648488b11f3101a60fb806916762d3409882db031706d4a8241318262062c1388b170a822cc20c5cb1702624aa45a68b0700d22cec02681e712c61cfc5a1832f1f26062a197c917183e352c2fe84c3065d0e460ba83e8866f317417441f795ea01a48438b3a82630cdc0fb813086ef0ebc6054337969a01a459d83371532496c1dc8c8f28350cde5a6806920550b6e39f8b4282af19cc8b04131969a41ac034c06902ae496a034c06929ba01a457a82db026201340ab8b1700d22bd45a68b310502120c634862514fa2acc6f483870226247c86288c70f4a22848c84281926e30c476e8eb9218904c61408337168631a4034805302ae48a42f183770772563c7688acb06e604c419d93a107950dde19b8b43050231a453e8b310bc6055c58b8a9907220ddc1d7836d205a040c9648e0f0652467a1bbc15700d243647bb926709ae179a19bc06907810a0659882710206055c4c88b1682af0ddc19b94bf09e209c4140815729450a060348b4d06ee122419b84f104e24b24a5f8053295e1f641dc8ead2b1e0a8440581dd00aa0a02278c06915ea2d341bb8337297e29f45988b07009a120c8eb893718d61b7c486906f156512265988b43005e4c2c6c74337969a01a419b44839662258c9858d8886ef01a457a864317be32cc16dc37716990326064862080d301a4323847f279a22244058137168501a62418b1711d2523453e811305b62cc40348917183e32349648e2104e2258ca2c42db94fa2c1c58b8ae1279a055c55982db137e09c41f981028907120c326867a89072234598847f0c9a00bc2ac447f996618d2177c2ef2ae50f5e6c690572b7d0f0e81c84948783536c5a643778ec62a621b0c5e1239e4ad219bc83b15310cd619a915084ff3e0c125420b98d63d520a9c083252903d6697947281071b0c79880f50bc6020c02a8b9f04fe3d14a6887d70206152cada8a071ea903d67988271020600bc3ec820b066e03d438f871d29a249bc4748ce102a60a045c143379e6209c4081820b04f6489401787d90fd648742e192e312fe23245c183370f4a0ddc39a43379e6200bc138810307fe2e0c1e087a52abd082e91286c3025e3cc413881030fd60bccada8bc1243a1df410583f122fa1fbc2a5897f11920cdc5098682866f1b0c0978f310fd60bccada8bc1041645f41388103281a2ec2179c27105e6310c89f805513ba1c72041d21d066e040c79887eb0d86178c3eb80832b6a154c89f86ab08a230645054083a43a04bc79883370bc60d84912877d02061fac13d83ff236a25fc46485c30772323c5c183c10f4a1aac04143379e621b0c1388caf0bc60a5c19b8361a44e1cfc91243378352154c41889692735082e09787eb0d864a540178271075e0bccada83610fae2dbc114820b1172561a179d559227d0a4652b91ca838f0ccc0814157846e307438c87210a5a10ea06fc0df01ce0bca097c4891e624a5419b86cd244a0a4408181c703fe055c90e844507f21f841c08e33025e29b4a678a88866f0a44798833702af015438e871f0fbe055c3f0433785223cc40e381ff1616040c3f58df50f4a3ea439a8337228a26146c280831eca4b7a1e0cf310d86351a1bbd4c714ae0f0414043378a9645aa148c6c31e6209c491285e30fbe1934a0a9295195e34bc5df86091d421d5490e41c78d861dec19b8b2d0efa2cac59387e10fbe1c7c38e829102af3cc40ab94d1005e49bc0e385232b6d0cde3bd81ff244a1df43668b11161a0cdc3f0871f0e3a0e0479881030fd6055ca68930324de1fcc4ef8a6c866f1b0c58882919e6209fe13885e306ee1f5a0fac3ad289d02867d480a10c5505662178f71226a0ccc0438159243e399c14b8be72b9611ec2788c5082b30ccc7b8878b170e1e4478f80ff012a11ec4e1861d2211021e2f186ad286e05cc83680870cc5052610c8c1681e344d419b955a81431e9c1eb40138bc23dc489a86451046004c13f8e670d6a1ab43fd80a102924c847aa957b24d1028614b92b90b4e35c42a7814d1bed004e7b885e10c8a208c89a80a1243e107c73386b50d5a07d414b8013067603c408e83e708fe11ec0ac40138c8a178426784ff0522004ca23814d1a9e14ca13fcf710bc2208c89a921f014105261db85e11ee2052440286110c26121c61484d30ae203c43bb94d1042209fa0a4c4831cce1ad40fa81491bda03c2148c5091d0505261db85e1029237b408e85a70522005c1e186388a4303ec0e544838d5a127c9a294370a9630a2229cdd90a0e1b8c7fa43dd885e024c402439da44248941ccc7532439028689a83371d62556c1db80410c9e028219bd1350f1617e438e84df09ae30a447685a710a20af473340a1809e3dc489a8b532b1e01fc19b853b221e14e426c8505002e02840f7825308a643847874337866e148428289831ada163219bca2325e2168441891690e7507d635a8e670d5a0a5433e41cb876e47e20e1c04f076237340fa415d8386072c0ae41079e52041c37581c902b9) (q (ReplayFast.packedGroup 6 0x125a247c6af224912260d285dd02a1120e3618f311fda3df2224c44916a20f3a235c3c109ba32fc12894e10b3635b2224c4dd0e423eb410783cf8fae0f0689484dd1d421c841e089470e6a1e9469688088783137407b82310e4108761d5821c875308ac60043a581ee184430984d925e601e21cbc0f71069021e23c86ad010e0cec2794385994a06e4022436584921e1c8a34359991e209c5fd40878d5a021c3fc8cde85eb184c30880fb09be3c9a179c937130a38dc37987ed0fe20d942b3841285d72d3c6b38a7c857f0e941d441b392f220f44b68b89089206cc2384291964201343af8b2284bf1034993421d9c4208dc63f8ef30e421dec2bf87d52b6a4a7c26884d7096212bc06c94c100a64414a80868507ba1ccc3d282bf296e484c5c18abc83ef0e3c22580b31881071e1909054837325dc49d8838835f1904809418b8bb208720c4cadd0fd6006c5678ad922061384a6b417da97a287a0b4c7a514c1059e6248b82824b01f43b88c23050d009ea6091b0804b0b6ca6081d7024a4bfa00dc5f500360094013804d1556038c4a94059897a2632013c059004a009c2e7869b186a1b2462e8809101a173c34d8eb3227a25fc2c988e30cce06e41748c931da217f40b2c0b5030e059a013c6c90b9e1a6c484890d11c626143f687f10572199c0c4877b0cca158429e880d101231740dc87a50b261dc44b040258036009c026802500b21b242e7869b10121e940b28909121a238c4c286650fda456c307416580b21b24404869b0d923f5c3d38a16804b0164013804d004a006c0b287270d92173c34d880918ba05a40be8a1712123b94289417d8d361fc43f682b90f5251dc3738aa91dca3bac31641698d9217d462e8809101a1a6c0b287270b9e26144bf8989121a238c49d8a170cce36243d481b915d62a7c17387570efa0c8427d88ef150a2d94a5f86ff099625aa0b2c6c90b9e119c34d833f075e2034220816902ca25fc471866702c22e144194165a8ee05920b4c6c90b9e1a6c50b89d1121a163a0b2c69b0fd61fc43f682b90d92203457589c50ba211440e38396804f009400d87eb0bea09c4081802702ca07dc098c02f0262273a0b2c5f504e20f2c0814131805e09c42c383590fae56d41488cde804f00942fa82710206009c098801b00b226bc4c288b51da227640a982eb05ea3152098c01b1a41009e2fa8271020601643f58ed102a6009c5548f55135e261445a94bf1835009e13881031da21b0c59a82f31259009600d80590fd617d434d8027009a09c4012810321a2262c61d8c8d107a05940988ad7161a0ca452385e914e6192c45b838b07062a3c99b8aa882cb09c486881030fd62b345728329148e17a4534864b116e0e2c1c18a85266e2a7a098c0590d36006c013804d004a262449d897f1192261448685f504e243440818755098e130414990bf0bf6180c3e885d315ba0fe41e783cd030e0b7c06ac16919260ba2013c69b0b9e1b249ba8027176e242460f890d11c624d44c286670dea1fb43f881af0572203462e846b135a139a013c015159900962fa8271252d006e02c802502ca17d4017804d0d921fac3ec88e901aa0c1400d80711456363c8fe401b86421b242e7869b1dee0e140728b730fa6009c00d921312e6307c38882b7082224d40988b3682cb1fac0c580250fd617d40a9872d01aa170c1388d950a0a1404404926b0f4a1cd48b0829d04b101fe1089160804b0f0412f817d004a097c02c85f5090609c402686c907820cfc0b283b90e5a1eec3f087e508ba202493587a50e661404294833b02ea01fc1f4402584be01642fa848304e2013436485cf0782059434d848908ce336419080250c7a008c77b8b330ca60cbc3878935171d122612f83c102fb52340be425f84be01642fa848304e2013436493cb07723632241c0590fd617d408183cb09061b240268887005d120e0c59312878317d41e0802f04e2040c44383cb82a63b421e0d48d02ca01643f585f5009a1b241e083b91b1a2034220847f07964dac5318aa30d8a2aa223fc6c908773b4408143cb970a106419994c1257d0f0602680590fd64cdc9e3417d867e016434d815302f90596a4687eb00b21a6c0b2881b18c634f40a9942102fb35849dd8c4f14d90596a4680590fd611fc1dc864702a6119c2fa87eb05aa4dac0b2817c85ab17dc5ae84db22f905f65318aa31c02245c6aa41658d36059407280e714da380469a8ee518ba24d43d483a30de9059634d816514da17340118d3a82cb0c8434d8bb3070e05f44dc8973126e38dc207813198ba170202cc5f50fd6270402c8b2d02ca0f2c55388e9291a29c45e78321070e166456a847f07820b546718153232a04c444e8d548797059402c85f50fd6035469e8237076617dc40d8f0922f905968fa8b2d164e1df42fa8165146e01641e5864719c6194c538815322ce35521e5c165009a173c2fa8a37165a2c9c02c87eb0796054c3ab8a8d183a1fcc5da43cb80b2097e3f5818a82cb01643f5818b0bea09c40a993f880b32cb402c8bbb164d016659585f5165a0164555804c80b3197c2fa805915aa0f2c553825f02ca29c212fc3cb154e016434987eb10362b544e094cf04be2a321e5c0590d26173c5748d99164e10ec38240598d26173c2fa8483075e0f2c4c2890d00b2471c3f087e50cae1b7c38244838906) (ReplayFast.packedGroup 6 0x26f43ed90e3003e25dc4bc840b127620f423982d90aca03068c38ed280c703545698b1903ca013459183a7067e1fac3ed897712f232b449d883d08e611c416c8601056222b44688901082e018c0c981970df61f1c18585be800f02cc55e8333067e013459180d502563b7c06087eb084a001c4ce81871e95001e0268b2301aa2b4c1c780b3163226f457c8b5f12da25e45c4883d089e3104627880b193e050c0ea8d7d0d3a1bb434c800703ed07560ea8861016e03a40c9934c816f02dc68241d590d20b2c49482e306f9050e3e88142839335f471d81438ba60c62060c04d16460354569838f1dbe0cfc58c89bd164a072457c896316be1b1c00f848922e603043f8840b028631020e4c04d1646035476f81f501662af419991eb23d215f474b818709f5050e2b2888500950306592896301821fc2059c04d16460354569838f01660354569804d16462c6422287db12de25b44bb897903722e2449d883d1bea323403580d515a6111458c89bd03ca3cd423986fb07ea0fdc16c83a1164101ae64f832900d6002418c40b382862c9406a8ad3088a203406a8ad3009a2c8c58c80b307ea0fc43448445137a1b0c79886d30da21bb43ed8979107a37d423982d905d2122c57c82a316361d0458e8dd9074902ce22280b31e85050e06a8ad3088a01345918b1905220fe4871880c81df435452340c1825601345918af901aa2b4c4de8291146e1f6c205840d12de307c61d87ed0f0a09dc43280c10bf6508c30140c1954a04ac148804d16461d4c58c80d515a61f6c4b78c3b0fda112454583b1081626f4206878500ca241413b8865049625dc49d8c1f0fd612f426384c315ce030402781d9039207ec00480e90286192407784ff0a6d072661d87ed0f0a128c387859f1af9061e07e925c820b041407b414f88f21fdc0a74175900a053e3b982971ccd035659080d5164a013459182910fb625bc61d8b191ffe053c58c86d301aa2c942788aa5009a2c8c14887db12de30ec4d590b51dd626f4240414f96323b9402680d5164a2c8c14887db18ba13c4552896f187626ac58c8eeb12ee24ec4de814f0742098434f86f2829f2c6485a833681ab123c58e80d502ea2c240c385050686053c7688abd0392075404c841f1c2a0cec2868739242a17e4134826b0921053e06a8343039207542478b1d02ea2c240268b2309e23d5455e841f213238540a787d506760f142868b2105f6100a1a1c48f163a03541a186e882eb035430d86e481ab01345918b2101aa061c0268b2309e22a9424783890fb625b458f8977127605d45848b191cda22744b78c1f1da22af420f846715f235547bf875316362144344875f0b1105d60c38ed102ea2af20a7c14f0921061e0c3804d164613c4552848f0fb625b45c4896f11962c6436886d306420e4c55e882908a2380c7c590a704ba0ba41738c93113206de84481b687271b0c7988175963e107c2478b1d009a2c8c2788aa507261384287850d02e9138674d9137071218fc08587db12da2e2488b919082eb3a6c19d83e907ce05d414e8f68872714a43d9850f0e650ce63278308847b115c8a7421588320ccc1b38363075608f2082c105163d07d658c8c8d1611041627087270042041422081f5164a203469681a90a622af20fac105088201345918b19004207d43ed896d067206a455e940d04290ce66468f8083eb01340fa8b22820b01345918105164a0ce40fac38f072a0e4c1c48ad314de2a2c552842f045207d219cc105164a013419c8abd164650343ed896d042b01345918b19171226447018b091f02090c3b382150fad0ce619c829f08f2431c40e4105809a2c8c58c8727137a0a443ed853112de2af461d8f251d3649ac77287a507e21b444058b210fde1fc422b87810f060412298c32908a20a440268b23163226f4768801f0fb61b4c368896d1712429c2da8530874b1d64573430981ee0c241d244fb89f62a2a1cbc0f706120e5a2c6c2c30f6114ce29987da8ac3176448e455985f207542d68016830f13c40c34533809a0e24591452d8642429a052c29d052e029400b85451ad2168a06ac0d5163a1d7c52d815115cd14a622d8de08a131e043174505809a296c59144fb809a2c8c3b2874f0eb62b9c58e8151163513c62788b2089e705bc1f444f1809a2c8c52d804d16461d843af8a8b15ce0b561d582d489cf03dc639839688071d7c57342dfa03a0b2c2014291809a2c8c148839315150a460c382df05222b9a16fc04d16460e3c1ca8ad3008229ba0e1c04102b7193c0e1815a830f01345918389154903560268747164502d61f9832311ba236c45a88cb06960f3493182df037602d40c380d489c32c74247c04d14fe2c8a244c04d1646319c0268b230d4612240198aa489130134591838f009a2c8c3518c79157a0ccc3ed896f183e1fb42b58dcf0bf511ae351839b0aae1f6c2b5952d12dd11260268f6a879f1f6c4b68c89111e18ba0aac3b701da05521e0c339285909d65d78507226e18fa136c01b00d1054665f83c123be112483883cf202209b4979815104ea1104247427584da32fc22483cf202212243c584dd0782364c32691df0e42205c83892f302a2068c2478275035243421e7c3c104da06a41e7426d89ba1124390850108d609b439c43cf889213745ae9071197e3a8479c815126ce0f3a13ac49504ea))) (q (q (ReplayFast.packedGroup 6 0xc3408a842a811709c4045892b0e6605c2045c08b0e7a04960b880bb8c6e18fc3258cec810f003c1388021053e021c5d18b871d3646c40cf816b0152055a043c00f04e2001c8cc8e7f0f4a49ac364916e801f003c3d280bb010e178c0a39135013d021e0d480871a5e09f405d8125001d021e04381391b8e0f9409e908d04c904f609e8265970e051a09ec00f0ed202ec3d2906d07c504e600780870352371c19981390ed60fac16685dd174604f426984d70f4504f630b8611034a099209cc0870352371c09e82690272185c0a381d383a611e209cc4d3027201e20a3c0bb028e003a134c087001e06a409e8dc7066602ec6b5865104d2051a13ec2a3172109a623c8aed03a71fec74f8e66827b003c05d813d034a069c402814780d2020c6cf413d810e003c0d4813d09621dbc8468616827b02ec0078d2f0eee0a8c092c7a507c502ee00785e1017606a42f086431c5201d426784d7095e252c31d8637093e047c2d686e8817717840d485e1024a02ec03c826b1b8e134c2a48333109a1c746b584ff0a1a52fc64240bb824a17846978643010e0a5c05d86111c960abc09cc33b09624ae205dc0870bc2190c09280bb084e0a5c03b813920ce0cec5c886be8273021c2f08643024a02ec1ed8dc7256902ee14b83e707d60cec95c8b91096a02ea092c5e11a5e190c007808703421dac3b4917b0c420db40d483eb024a01e45c39011058e01a409c8689027a213430a850d01b20a2c41b83050ce22f941568147268d04f632185e1095e18dc33888368273190c2f086111c9612bc145863b027a04e4a4f87e2824b01cc8469138801f021c79280f705320a5c14e82b10676003c3218125034201e471484cf09ae12bc31d86371296074ca5f8729190906862c082c0824b1dc45b685491c5201e2007c29905620f9419d80871e4a0a8c14e829701ee003c3b88b6d0a92153c03c90611c5219442f886e503ae068c0d08616801f0a6415883e50676021c79282a3053a03dc0079061024a12bc134814f170e1b9430b827d034217c40eb426985620cec09284af05320a74007906105c60f940438f25054603dc16c86170c2219442f882db04d10b66158833b024a12bc14c829d001e41841f280871e4a0a8c14b80f70b020b6403c8651034617c4134412585321db4158833b1f0e409426781250a4909a637281d6824b0ac419d82990eda3e1c14b902509a601e4267829d001e418417183e50666021c79282a301ee11e40a786e504fa17c402981d70342184c3ee8125292209a213ec65115d9003e00782e305620cec14c8297010e3c9407b827d095e142c30b8e6700d2020c620818884fb0a643b682b10676021c79282a3204a133c26986e524e5003e14c876d05c60ac419d8333010e3c94151829d052e03dc0078479029e1e2c5c3879106361b9403e80fb04fa40942d784cf0b9109f627e84af0a16014c308943f0fba09f4134400f85321db417182b10676021c79282a314362134285800f0b7246aa171c29905620f9419d8333010e3c94151829d01ee44d437282e30ca217c417d860d1ad601d40d081d7002e153c3b8884d0a16003c50542fb8562021c79280f705320a5c151833b05c619442f886e507ca0a7417d861706121dc42a4854f00f252648304309810e3c9407b82fb0c2e0ac414c829705460cec17186510be21b9489a83e5053a1db42c0884d00f2068c0eb80170a16003ca5042fb85620cec89a8a1a85c744d450d82d98c223a142c085730ee10ac60438f250c410a8e14e8297006232bc7f680170b4a421434a83e522ad0a660438f2505320a8ca92833a8547371c0bd83ee8533021c792829905460abe6e380c707dd0a8e1518299010e3c9407b833306761de425886110ca235ac14589188547021c84682af0ee62e1c35f429985460a64157c5810ae61dd214cc0870546423414c42a3810e3c9407b86130c2e19345878eda8533021c79280f70352389450d86bf0c2d021e04383e10c4234bc2f085e31e6249aa0abc87902ad021e2208087053234bc2f082a32332046e3d2811a85470a648d88ba31a5e17841574299810e0a8c14c8dc707be0ac423088790ef212d42a786e922910ac60438d30855f1104034808310190ab67088188854703dc0d48529010e001c6e3854f07be1de43bb88310f4a003c148cdfd23e909ae32194fc810f178c69780870bc614a4a7985511fda1a1c2ac9468810f11042f18d2f010e01a44068bdf02a509a640c8941166d07d674b8b68832f01a400d8b00830f2c4c5858b0d15ee0ab4ac48ae482873bd4a8a4105891a2c0a06ac44b260e3b62059c1031591018e7338308809b185c34b84df0e364fd2004c4cd064e1582003c04d1646001c53f8b1c800f035476f804d16462c6406a8ad3000e2a94031896d101a1b0c6468b09193e25e441e839b089e2e244b78855183e02cc55e89bd064214b468782af05d2042c0048a6f020a2be46cd848b0b962dca082c1050c7e14340d44009809a2c8c06a8ad3000e2a94031896d171246a41218979107a0e6c4b7885516320c84157852d191a2c2440587a5193e101c22780b3157a26f409583190012101457c864506c1018e02685331645007e71b87070495001e06a8edf16320354569844f000e29bc059880d1016327c00f80631649007e06a8ad3163207940268b23074e) (ReplayFast.packedGroup 6 0x75c34081a303f1011e6708ad5000a040c3658df5000a1e9468b817d1e09008656a8005020629c40108047291a0124585808b299e11144158df51e864b3c00387a51a2e1b0c2c3817d1fa1022e0108a71008e52340028b2b1fe246b4a844049808e52fc5384047806229c4a5d8704806300142e1402195aa01a4018802111b62a34002810304362cb2018ca7100d2006c8d68afa804329c400d8afb0ca20014081802b23422a9a007c02b117d00160028069001e0084024815326d1001604d80050042003c0668b7b0ff90016045800f15b60014023826f015209b2002c005067e022c0248021001e03d4328864d00a6046c0348189077203ac2f1803102023ab46978fed25023fb410081251edd046e07a86510116003c56d83b9102a02a40a58e7e81eb022c00780f500d22b6c084c3b9184903d6045804919660622002c08b001e2b6c00780f5000a2ab207ac00f0212396c08d823701ea0404003411b875e1f94034801b0092046c15d90168237046c097c64d11d1021e10695668043003c0108b35001e012459e8087001e543207ac00f01c6012414840878092008400780e302020a440034021804203d4043826f013a09b2043c0f5004209c4003800f01c6021c00d80690ffa2cac220880e810f008404340f5825e03d408d412f8042003c09740f58042003c07a812f813a065a07acd8d01ea008400783bf000a065a07ac0f50c96468c01084370237012491540f58042003c0cb402181ea008426b811b076a46b47d6411b8c8603d42f084d70c2a38a41b68d6a8213003c55640f58676377204fc84721b220b412c4049821201240a8811b013e03d407b85e12b0e095c7bb84df0c0a1f7c3f2812f21fa11ec890412f8212012408d809f01ea05442f095871eee18143ef84df05de1f5451390f910350426007812f019a042408d809f00923cc465c835918d24d42097c10900d2054c0078964824b0a2c181410980921784084809f1971046e199800f01c60dcc5d440eb801e098a04fc049013e0ee4605800f048201a40a98964813f027c0758bdf0091041632185e104d6185427184af129503ae04f8069025e003c9a8409f8092048400780e3019a027a05dcb111bd229da024c087003601a40028271001e02ec075828f102a107c29481ed086e532c4108f63009103ae0078adb04e2001c00a800f165502ee043801b00d2090404dc00f15b6022e00781e6810f003c5804083907e149a007c083010e01a400d800f1a92021c034801b001e09c418e4083801e09c4043806900364d74935800f010e01a400d8aff011609bc041809704b2026c57b8271000e157c39a409b801e021c034801b15f609c400391370352473c3d28dfc8107021c034801b001e022c1378271010644dc3eb81a90a1a041405d809b0e51020e04380690036003c045826f04e2001c4b1813f010603ac14e903112d21dec29e903681d7342c00b40a1959e2a841c18a3b080e02dc4a780eb10c60462045c08700d2006c0078acf15f609c400a8006810f003c0508087011639fc08d8139100a011c09241398142021c89b808b035243e42a48dcb0fad049689b93cb101240c43d281a904b2473a08dc087014244dc045800f04e2001c31586c9023620140238a8d0e962ca411f81a88237022c73f800f04e2001c3648ad50896202c2148087014244dc3d287d707b23892050c08b1cfe003c13880070236028462080a3959e1a2c56a40a18236003c0458e7f000a0284023880521f229849e587a50ee215242a28a611882345c5678d61291a1442050c11b1882003c1388007024a0c84050811b027e022c73f83c9159e2b4456a8ad91506028c09c891722f23ae45304139935a307c48e8d4b290a12f4252871d15ae1d741978244824b003c138808b1cfe0014a2840a1801e09c40458e7f0141046e0078efe81431c9c0b8408b801e022c4be8087174609c405081430fae44dc1388d3081ab1cd428b40a1970e022c4be819f0f162e8c3ea80a10ed60fac17c80d5023602642d685ab0175046e3b587690676003c13887bd029a04e206ac00f01422e1c045897d033e2e8c3b583eb088209c408d40a1811625f4007804704e2028406a817106761ff41ef85290a9e1de206ac0a10676021c5d1800f011625f40238b87033e032c3c582710e7a12d43bc83df051e0352050c33b010e2e8c007808b12fa011c5c3819f0196473c05040cb85de393c1f540a18676003c045897d008e00143f080a1096a1de43ef83df0c9636941df40a18faa003c13880cb020a24ac05041058faa1ba405d40cb801e09c419d854f0ef20f7c050cda50141022e3c5800f01160cec082808b0676003c13888150f162e8c3b4876b0196053409280a102731f542868b7d125e4092092c00f102a05a2065c7d5013216b42d587b30249022e40a8ba301161dac8bb408b810e2e8c5c387d7226e20543c5800f04e2022c33980d509e5022e3fb8b870f162e8c043800f01160a74830816b020a0cec0d483e901961fa2082c81504e2035421c80a1800e4f2c36480a122dd03560038f3102e21ccc280818701aa20aa045c00f04e2001c40a878b170e2e8c0029161029a1de429e84b9096a1f5c18f808b07d605840b59275002e04fc79882d10cda24944868c3110be0414530880d26ea31043d48459135a2b3c5688ad505d2)) (q (ReplayFast.packedGroup 6 0xc428c939715f62bdc3a48aff0092001c5558b00805f0084012809d004a00840458005007a00c428c8021004a0ebc0f987eb004a00c428c802102622c02012c02100da00140818069079600140818069004a006c550802b126a22fc1918afb006214649cb802f297e034453586fb070e3e2c0968a4a805f0094034801b008d009602a8021004a0904017409f87861262012c0250062146465c4055800a01540814025800a040c01280558bbe3d52012c021004a2054017c02f00d101261408dd6805f054c024402580621464012802118d2227c3f08381000a2f2463590d9048600bc02a80a11e62027a050c0310a320094010889f0fc20e040028c6b21b2090c7018102813f00840028103117e00ac034913501c6360a02acaa304f618cc5318ebd1aa100be010802518d600c428c889f21b23ddc26b809f04861f841c08005020605fc02a80691c0622fc0158aac804b009401780a1004a00840bf806902a6001498940a1800a177c3184047800a4a72012c005004a11fc0034025814202ac57d8025000a040c2288643282e2a9c0188519004229c406283872092042c1bc88bf0056011c03440ab965602840038031004200140818afb154e2ca458591350baa01a40a9802b122e33f2050c021003601a4036c815000a082c081403180420014081803100da2b8c00d8069014209047aa40a1804200c40368ae3013b006c045d0a100d101b6018806d11d200140818021077209046c683cb00d101b6018806d00fe01a4018801b15ee0014a72810280ff00840028103048242847aa406d804206d43238005020601b408484211ea901b6034801b202d00c6018806d15ca00841bb806d15ca302c0028103153e008403f881500d200ac45f806d15ca0e043f3407f800a040c54f806d15ca00845fb83b9105101b60368ae90063193401087e507720ebc0184047a26a2caa012cc6900430084045802500da2b42012c09d000a040c1f9844300fe022c0128bc90042011c46688dd079a3cdc9238c8d1bea0a2453687a501c6345c1de8ea902fa1de2023c09d00420e0c002810307e6110c045804700921b2436880a114da03544a740a18092008436986d1008e001408184431b0a02741c1802517920fcc45a834b016e04ac18c8df4813b0094045827b000a3f02045c0d301161c9c066408b81a602ac012808b005e48aca5f825a811701fc06980ab004a0014010810321a20284034809d297e14aca5a80dd01d626b454e8acd14ce131c072808b121222c49c985ff0b660c9434c84a307f609fa045c00502062e2404540eb800a009405580d3014201a4a5f923b013a52d465580050206008401280ab01a643440508069297e14ac06e809d296a058c40940dd95422b3c5718f2314d6237c0f28c4111c224ec81080d5816a37d2050c00502064344069861b004a2f24010801b265e2a8456789b5070600ac2ca88bf11b606fc05040d380fe04845ef40ab804a00140818f550bbe033400290d112b101fe00281031eaa009601280e301550096012807f019b008401780070d92001495b407f80fe035204dd5b5285213fc1cf8bf480ff034c32685e110ee0e5c03f8df10a36026c002802500421ab406640d380fe034c06a85e104f221dc0828c0b06aa024206ac005004a5332069cbdf00d2054c0028ed4819b242c003407f800a43440128825248d009601280cd0f4a038c65b80051a2e10e439a850f2b6a38fc03f8206819b001414940ab800a2512054c637073e18ea012c047004a2a240548a6d29761c8a054cad100422c4c00281030716111489888dd1b0a022e0b38e02804b011c568802101162c4c002810313720ecc0548af7015652ec536845f03ca0e3462086c31e5e1b4436980cd29561eec586809901aa0c0479a80d305d20fc42dd869909921dfc91786fb17fe009449b80dd06d22524215948081ab001408188dd1b0a380c53088d704861e9428080d481a70e340f283010bd63cd2055c047015230745898ae50cae0d7c3aa8b0c8153022c0108df10c4a1b2c02486c31e5e0404356837f227e56d2045c0470042001408180690036022c0548af715a2054c7a883f914da2c4c3488935127e30ec41e88d51f4a2c343128a8881534cdc412851b013701a400d8021000a040c40d87df113e034c56789df14d5022e1eb80690036011c4378af680db1b34024c0050875011e0028541004301240368b2d000a040c56a8047151a0084095808b16164b7c6c288dd043601a44628891022655547688b83259e491c79887a51b8202ac3ee82031a2e4654689408b95aa011c5968005011655544ac8704811722cc594406d8092011c6d5802080932cb402480472aed012659687e5008e2a34097876315d1011e56a8021008e04ac0458049181636348fa838d000a040c194895d00a611145958ce1237a090c129909b101622fc3d28d1710aa10e48e492af0b510126010812b07660014023804900d204842d488b1165a2b548398aa68093001408183b3154e00ac46d88bf0702022c593802115aa2cb43be806d00920dd2045c047000a040c04e806900362bec2f08643181630741c09555282e1a9c5534049825a2e32023c047000a55549234047800a4b3c585800502062b5422280210256011c3dd845f0be220ac6fa8f43000e1e9468b86c30e6a140412992e5090a) (ReplayFast.packedGroup 6 0x17fc34480d91d7e48240d5419d818a013c2e585cd0baa02ac15682410c9e18445c38107042605fa061c917191a00841b58b87061a0904055407d8206013c050832101ba1dec1c080d30f32049404080c5029a030c5ba80ab0c9e20244c88c8d0f4a02cc2208f2500fa0a1c18b87a30af60672061c14d018a1cfc0818519064204041c087cd0dfe1c043858251183e30ec8dc8d2b20be1fb43f7940f1dd602ac13b8689068a193c13682fd020e0b6408a8161018509463e68917190e3b94646911b05ce0dac47784ab0c4d06762bf853a833350f40aac163033a0e2415483151fee55bc0b393df202206641c0838b009e563c1d48d6d002e09446818154870f0e2cab74315a6460672154c19d07124f7c0b3838102d21e34808878b03e2202c2208451153643f406a8494833b02841c3809d02ce06740f883b8833b0e4406a810301a6037405083210332058c0b383811dca067418a80170552086c24a83bd08a20eec05943bd8206203401086c3029a1b24808827102da0b62154c77b088214a4406880b193e02cc01086c90f560a9c17483ff236a478c3a69011110622944c282a9030622d4739834e833b040c24d84990bba0b342208529101a10f4361814d0d92067413882d8877710741dc43b3823e0bfe32488ba833f013c17f419982c6059c1c083bb077a02841c3809d033203441c880d5004240440f8819f101a3b4422080b3083a12520cfc6c3029a1b24324827105223c3c0d3817e83330ef4050838701ba0eec3bd816302ce0e040b490110f16034c06a81990d8605343648271052205f40cf817e833316f428c83b30306161423388090f5606643f6898912763b941d186f683331a24347869b052202ac11f838d000e4a340cc43bdaade0e2c1dc81832ade0e541c493df077616143bd816708ce058c120819702d21e2c559869b231e262449d8f131dca061c1d180812a1e1bd21ddc10307122a9a1dcd01102d10ed6a57827887671d2404543af90a205fc13e8c28874f05cc16c43a582e610fa1cfc6c90d1e0e121cec27d02fd0e6e3d28e24872f10cc094439385221dc21c8c78b02d10e360b9800687171d7c0da4383809e13440aa808c811f013cac784bd13f613ac29a953101321684047437f82a60e241ca81e7038629cc3a98a7886fb17548628c5d051a40647e2884486f31d2c3a3810486ef4f7c050838701390dd61ba815116790dd6aa6802080370544027801a86e714a41f4417b82f60b621b7c4b50ab90da636182d884770d8c1b382370211083e38f871d13c6181c2be87fb05c601cc0cf823b041e0fb21b0c4d1025205560f8815486bf05344064359851e0b621aad0cd10020a6487c432785620c9a1a5c17b000d021ea60808682ef214c2838176868709c43eb43378d920bca198d41d06690cbe3618146864f0a6403c4087a7d20bc4043428f85260a3c00b43258d3a5192152c6450c7e0a2c28682a4863b05fc965800686373a44678933d05b10c663278ca6861f55741988a9486172c5c069829b160d0c265508151060b1d7c54f41df8ac6077c37886ef05d20dbc33243038fb60282180c38f07160412135c6d504d506560ca830e85f714341dd42f98d9a12b201dc641007500f68cc803c809b233c02642eb80e64d0a171c65f0d750b6e32f8554800f1a1400342d98d02001a0bdc17b000d0b1e35e80068583153400342bb8d56001a158c6b3000d0abe33b800682db05b4003417382e6001a0bcc179000d0ab635680068547151c00342998d62001a149c6e3000d0a462a88006851f1b8400342818a86001a13fc553000d09f62a5800684f3121400342718bd2001a136c5e3000d09ae2ea832e84d30e24296409b8d26164201dc03b013509962298fae84c70f24989425b8bca2f6a12cd37b01a50916aa580b281bf4ffc045402fa26e00ba026c435009900a601480de835f186c0d742418c9e148211fc5e10f7105061998140843f17848ef421b8bba087a106c5711fc5082e1d591ec814b0a7c052420796d60372101c6b520a108061ea80c483f30adc5f941f38f1e40ea0f6ce6f0155079ea6180a083cb2e6c08141b5a7aa03420d1d2bb00fd065e74380aa810b0214081405f80be04020c4cb590155061e5ad80a082ff19fc003417d8d0e001a0b8c0dd011605ae3a480d0805f04740174005800a0baa0b4c0050db1059e002924e82c700143374157800a0e720a9c0051d61053600292208297001440f40b1800a02c20a3c0051b35050e0028f10827f0014aad413d800a4eba09cc005288104c6002932c825f00149bb412d800a4e9a092c00516a9048600292688237001490f4109800a0f1a082c005152d040e0028b2e820300144ea40f5800a2b7a075c0051039038e00283c481bb00145a540d5800a205a069c005169d03460028af2819b001432d40c5800a2c5205bc0050cb902ae0028b0481430014558409d800a29ea045c005168101fe0028b3880e300145a9406d8e8229ca034c6130c2e190449040558eb22b32024c005228e55fc56f404786760e4201ec773014a1dc2017c0ed01ad00960029590804300145a3401b8c9e1672002c0050876006c0108025075e302c0108153005e3cc2018c435100500be0bf80688037008401290a1005e01c4034803d00362bf43aa8030807b00bc0128825005e01c403f80690036)))) (q (q (q (ReplayFast.packedGroup 6 0x58e04e837706a602820aed48b0c6d041eada912f012103e63ea912f01ed02b6003817f039e38ba01ec03d1709023e20c8199206214a400b8179192d019e3d280dd03ba1e9c0c8808a808709fc3b8402383de0eca006c1690046023c006837702c6010c07c81248087008c021800d011e019c1bb816302ce02b407cc081029902b665f94c501ba013c1c0808b0f4e2e0c059880b0882040c06a814d0d92192403a81f1011a01e4056827d269101d624a841d01f1008e04780dd001a0ddc0b180230102075a011c08f018a010c06980dd06ee058c006804f01420c8403381670702040c011864f0036068c092877d2b1e041c03a807d10121e940c8814280eb1a24347826d03320b640ae80168047023c08180c50086034c06e80a106ee04ac0b38467032e173434d80230bfa52141a282131b65010e033816700ea30a4402837702c600340b380431cce0c5c0b882bd132905c60b3816306ee0034021824103b6068c03a808f0702069c0f781710dfa00847128465011505c6047816706ee040c02182ad0d921a24050832102e203142ea882b10be05a47688441124a02cc6d481d2834f399c3278c29009e517c45d81d1223205c600980208087065c0ed81a302ce01d4047816306ee003406e8381034e058c1bb800d03b6010c040808f0249010e0b3816300ea0ac403c831703b630a41bb8067001a013c0478381029a05a41138043028605c40fcd38d03cd010e027958f0332511c00b80431c45069e34481030d920b8c6c781f1034e022c75f8081021603141358d4c83b7059c03a8c29011e058c1bb800d0206037409584670702531403c818303e2076c34482b1034e1b247878ebf0c92042c0628d4d1862084c9b841db90a200820b8d43f286503e6324804f14660bfa03ac07700ea0034094816701f205c403b816306ee019c006804f07023c84243880482e3023c006810301ba1a2435a82990af215f4364817103af363c0454171811e040c364819706ee058c027806701021c7429a80c5034613ac13589fa8267264405940f981f20a6403a81690266023c0eb81028267059c20f8ee881f3059c7ae8168801b023c00681028033066413e8e05000e05fc0e78018801b0034047806706ee059c0b880ab0266076c136880518520084009827d0ee2001c07c817e83b7023c00680670266046c0ebcfb7016504ce006808f02e202ac06e80d10b7a0ddc0b38689055a008400980c520fa24dc618813282e3023c06e8171001a03440ec81d702d2023c0b3806701a2076414c82b100f206640f380b303b62e0a0f3c297257214a4157938a83b7023c06881d905320ac403c80670bea1e943b8877324de0af41a3813c83b31b242e7868b1b1224dc49a890d120e17ec3328809030a131425f85931e79075e0b8800d00ce058c0b381690bea046c0cc85c7100a30a4218827d0b06381410694af09c9067634e8699082a0a144694171811e05c20c6c22b04a60f020b0c31708360a5c167400d82ce019c04780a101a6040c0b1837708ce079c0628381001a0634364827102c21b0c06e80d10e92022c5c180b302d2065681881910f6614a400b81ef023e05e40eb4191a06246643b8829104fe09f4294801721fa011a0b0c6d30d921b0c06e87a503ba201c02887710ee60a4413f827d0512058439880b3007a14a419d92b082c3040434486a10d3e0b641308161007a1e0c8f180b2831b037406881030b7a034c08080610d121a3c138880d08a2202405980210f4a1e9c0459031007a0d62028c7ab00a106167898ee500a22022030c0610dee202449a87ab0f5230ec4d587ed1dca1422030ceeb0d4239c2006c0d50206034c190825d08ce07640ce806108223bac0ed8191030a06344c2898712fe243445a8e071192238c1a78e7701660034404880d0f4a077422084950ee243f429e866904f9003610c80dd1e26031406885bd0d921b441388089115e065400687cb0e9204fc3d281dd0e4a022c3b893a124dd003678986d105ce225415386c904321df40fc807f044a216c7ec800c833b040c06e812b08ce094436986d10339094608180dd0256119c109cf131dca20243d483a283cf037406885bd020204ac366821304a2079c37c42518d9a084c49a8c3b190e39b44d58f131a6a0ba43df8ed304c1084e1338db11dd5079e6438e6d033b3c4c1d1408f811e0e1a0ccc7b3072503b60ce8770811f0e2455395510712023c0cc8196811f0e241bb81632aa20204551950f02ce55bc0768ab3134a04ac23383810b9a1a6c3a9802305e6068c6a58c31011d06660a881e681db0e2455781990712059c0b1837700ce03b40cb41b58746461a0cec27d00f106660ce86b7033106760338167100a10cc0cc40ed8ebe06d40ce837702c6013c1c4806702ce0e040c381e703320204a6283a9072e07c4551871d09a20e0c0769209218a0ac40d5419d9fee020455181e70f8653141cb871d154e09ec40284bd0d124e243794199aade0e241bb816302ce1d7c0f381b5298a04a20aac5c51cda0ba2033c06706ed030e22b845900b901f636a85d501a603744048b65206e1e943d587a90dfe14f45058e6d0ab614fa033c155027e059c0b181550346066403e838100e202040ce816302aa01c404080c50206028419081a302ce0e040618c1f123a00843858b8700ce07c412081971a96) (ReplayFast.packedGroup 6 0x3ef2075c5cf183e241c2fe8165208902d64b7896d17123e2c035810b0256051a053c2990739000605380b5000204bc4084001816a202c05381030d9203d400080eb088a075c05940b584f600340758001014e03d405a80a70503310407a40b5814203743d481030d92201c0eb80b307e602d43e2846e84f70004053810301ea03ac00a81de814f00040758849014e01c20ebc97d05620a6487c8ee8814f00040758849014e55c20c8c2130de9029e0eb8001032237d413d82811582029c0b387db12da2e2409e8bef0e2e4272140c75303ad06460eb87a5032200040758b5f12da09ec5c48753002a077c55491a90486479c09f405f80be269213dc1d703221d4c6278b0c849b31ec4dc41df9b720ac414c90271dd1075e0c88b370002077c6fa8ac72a66075c053896d17123b648728c571022042c3ac82710d8631dc57841df88ee075c4b68b890f4a2cdc0ef824323ce4eda0efc2071db2000445e91a9014e2aba0c8c00101d621245ce40018042077c5959513000203ac96281911589077e00092ce8323315c40682710d86064414c82b100f231c478591c51ea900060759513219a000440094f121f10006075951317fa4334344800118e20ac45808adb0b9e059c3ed896f183e17ec4bb893b120e2d144428b2b0d92130437a81df0de508368668355056231c20ffc381001a3bcc0e941fd9f66470a09ac135152907ee8628b12837f2b1c4e888bd065206fc28f891c818f02ac06285cd018d07d648180f483af081c3ed40a7866610941b680a7226e0a7c8bb40a786da029c89b8673053e486208bc6dd022e4052076cb8701d9065e0b991b082db1e94a6c411182e6442a063c1110139002ea0e94c120c90006000800b01d633a2005c00b004102f659680318ebe2ba2005c00b00622b547e1800b00622ad4156800101d633a40cb86c3045500c600080eb13a5002e00080eb19d2274c562844502f62caa000c001001634b476a400b8002002c0818fc3027e00c400580f5000202cc2228c4d055a268426786410c26089c10182d9247a031c3db816d1bea0a541cd4031801603d400080b3029a3d0a005c13f0002002c0188ed50d861b246ec824c806300c40008b62806304fc00582ad1342133c32086130002089c1018dd905b248f406387b702da0a5471287a51706297a005c03102ce000409f85190fb625bc4b68855113a02f41068225009a301c961955505ca002c55a8ad10646115480285d51f8a247417386fd11de12aa005c2e5100e241c7a181fd157640142ea8fc520ba002c142837c817b00c40b387db12de000446582ad017a3b520e0c27f034502f6361827b03fe4c3c16c8445283100061408031027e14641e481c11a5a008413680f703f6172c0b38f810fb625bc4b68907113a322462e880d10120a3476e8f3b05d20b9c0058001062623bc05e84cb0e5624720bac8090f4a05d20e0c281004207d415286c9027e0704320803110121e949a8814f03ae0692152c2811655070615281f480132c441728807113a241c2ea8edd0382322417388ef001640643958b35139a4174004400b8016129c28142a5844a0134403828126a10a1637e800883eb04fc01882ad0502075c1428641134207d43094285827e0a0414282a5271d075e18c90f903ad0a969a9817a850b0ab401881d7084e43e426c8482850303ac23c4233819a0a2c003861081f705cc00386170c2203ec066420d95461b547e040638c22133c26c8063051643e419d81cd20d220120d2c0630c2646fc07b86d524d5018e145820d034a109c2c58062841b50dc8d8807300c507d61458006832f09b40c8403183ea00c421290270d6a08348688196844f09b41198612832f04fc1018227032d09ae5328de91575090630b84cf1229013686288090d922c2a003c0071d220b62018c241009a00c4128c26500e109060eb82ad04824344112424183ae17cc1b6423384da0c7418d8610809b013421a813e84573d0c56d42278d1a2c42026c805027e2de4026422598ae20ac585403181d600c2106d027084a233c3ca84df0592185a034c5e100d107d6075823283df00ec6ee41db815e449c6764055871e01520ebc0eb1005015602a8ad683a70c049b680f4838307048b641cf8e3a3c2c26f8e67246507363ce80791cce184c0d28804834f1904354417b98ae09b4156819702f630a420f8433101a202c64686c302fe0b642b8827d149e184430b927d054a2c420bdc17b1019068e26794e083430ab4402826d286e1e440b9838d0b4a09fc2948e1e82f7315c156880504da1b0c366817f05b206842ba81a306de2c440bd8c710336185c9e492dd0e6505ee156826d05b205fc0cb8e751f2a2f7430886170c8a05ec1459109149e0a949e441a3855a09b4a1b885103363e5430b41a1855a201413682d902fe0684a1b88510f260a4413f876902da066c1639139002e185c03485231e2a491a0d0cb11035e37640384197855a09b40758c4d03231ffc40182cd02fe0b645eb947882f70ab4136844102f62034361817f05b2073491e86170ae23e546148851251a33c20bdc2ad04da046c294845b13e611ec0bd80cd0c2606840fa828b05b21694003417b855a09b4147817f05b20a04160817303ea05ec638858b00d105c6148817e812303fc63f8b5d09be135c03c809104a61c0a0b4c5071c1d)) (q (ReplayFast.packedGroup 6 0x5d4003927d033a0f4c05786c302e21d1c5c18ac282e309c40888171046a0c9a0b8c271041a04443fb871e8223000420f811105b102be00687db12ee24ec4b68b8912de21540578000800f05d40a4800d000206743ed896f12da25dc42a8b891276001c36480afa5f63b440b8826e800f067400680090292001c11a8327155a00243ed800704320d0c18f827112de21541a4834d07e203644028c710f2a076c0a386c305263fd497d836f0719001e138871f0e421e5c6388327000e02bc0b99583028d077e00687db12ee24ec4b68b8912de21543648ed1039f05c4580419d801205242b6939882eb2cac0a4c00d0012053c0ce81cf0fb625bc42a81750e8e06242fc8a7501ca05220bacaa11fee2e0c0ba41cf800215b4078419d8f160034000871d1e16073c2fc8e510432456489b87db063e25dc49d819d0d720fc442886890afa01e415886c90b6d067600687db12da2e245318aa102ea269c05a4175826e065c54d414f801229c4553814f10aa25bc6f1414f8f1600040e785f9124e2bea009c001085e03fc156943680130004004819d03be2d140a781df166e003414a8ac7165a00240008175002609c43ed8ed10da602d414541df801200040ce8753029e2b040048f550e8e2ccca4d80810bdd05ee0bd82ad0c8a089a0dfc6c918ae3b4409b9492829f053c0df8b44831f063c58941bf801200040ce814f166e00240cb8175801a2cb4000817500262c0c34581650fb505d6557800d162601343ed85d512de25b40fd8b891cda322439382690b19053ea8881530ea600240ba800d029d05d6004819d0001053e0cb8b27079200040a7826f026e1f6a0a7cb270002004c586804d0fb61d1c3d287ab0f5225b44bb889d1cda24ec0a7416f970e000408d81990532079c03c414f8d9249ac000841f0256119c0098175029e2e1c3c9818303e210fc0b7833907461274648837d15c9067600e85ee82af09c414780ec826f25bc36480eb8d163b940c28c9301d501ce2e7868b2b35002600481528087000420f833303be03e4158829900f20a5c5f393e908f656b201cc2ad01f1002600485ef02ae067402192fb16561b0c3648073244a4f8401c927c80e7010ca88403984e200041ee8baf028e0ac414c80390415010e0ce81570bde00240398043166e2c0c53c8b2d244a2b1c22883950d921b440f087db167e25bc4b686fd171206fa021c073033a055c2f780090cb225b444e8137040608945c18fc70f4a010c91342038bde0674039813702ae078403841b79f8e380c7c5832908a206da09bc6c90daa2afc5858fc7170604dc5944073833a4bbc00485ef02ae0674039865912da080c44e82251706098c3d280428407067412d41e1808609d43da828e80e701cc0f08659285d07864b68241040506760008157075610bc004833319aa021c628822929822e14178844108ba385c0cb880d0d921b0c36a8b2d161611d45cc415782ae544a0b8c05f001a000423387eb14ee2ab419084f5217a362c0f082b5033a17020abc00902e209440ab800d0fb6080c4b6425182e217bc128826b0d8609d4038428b966e1d0459f427584e22ebc13a87bb015e348c13f817c84d705c412dc2410bdd09460068b9d0d9201ce03982419b2e4c4a0b8c00900020f241378093032d03b60b882d902f2005a049c00d0fb625bc5ce868b0d9206e40b280eb1012324c0284087800210bc1998cd5010e3142021c001075610bc04983dd00860ac4ada92e101d908969879264840722743cd41f984e209fc17d84ba816b186c7688b8308a21b0c05a419783f203e6000841f01f250dc0cb827883f300041588299170e01e414b81f881f3000420f8805286e0e3413f82910eda0cec29490c680c709c495a87d70a1a02a2004c13f0012018c15680f9044e19040bd41cd801a1f6a0bdd2fb165605ec98740f980c60ab4004813f01f20a6c0e68399055a03e400681cd17924c4c404880d0fb625b444e8b891da24a844cd8aba838309b40e041cd84da186c3208265237e4c4c145836880c7002409f8063034a07340e340f9800210bc1d580f9286e03fc12041cd8002069402682250f4a201c989809307ba1dc435b86b51446082c06d860b221d0696000820300760252031c009001a018c03941a1abaa4bea039c7db12da2274135406384a204fa004c001001219ac73383dd00e1002609f800d034200241568063155a1f6c4b6889d171254445898a79244a044c8c88f1d26d2202412184eb2a39002600687db12da25bc1e4851900e601341128aad00122caa039c001083e19042f08203039a01cc12d833b034a0a961e98b2a834b300c6ec80af0d86358c1f440638bc2190430d8063237d0686000841f034a0ab413681a1074e50da0d2c13f034a013411287a5088201c4052c001083e3c940a7943701ee0a9486383e9014a068c0b742a59d560cea0d2c6410bc2069435b825b25690a6e5968ac702f711440bd426b809a089440393f91da209aa14ad22525dd0a16000842f23650886110800083f72abc59f83211e9906f658986d5160607ec415829b202a0b942cb81bd0b1909ee55085cd1545075e2e78ef0838f0d6c97d411990d60ba408c81c6805300a4386834c82cb1b242e7896f12da25dc0dc8c1f120e144c49d81650bf6199462e904d094214fa053c6c3029a09c405341658d32) (ReplayFast.packedGroup 6 0x2b4201cc89d1712173444785c5051a098413482e8802700045a4400794ca27fc55d4001807200f408d80071352040c000814d0d92029c696814b00260ab49fa827f00d1000601c803d0002046c0038159028500f601c804d023600f401c804d02360b5c00380ab020600e402680010236173c21788510d121e2c199959b12122f2a01cc039014a013201cc04d000e02ac08180390236021c06e80c5008607640688a3f0176022a026c03902a5010e0038039015e048201cc0070042001c07580ab00721c2402180c501ba00043f5878b0206053438e8e51009a0c346aa810b013a0e0c068813903b2065a075c039014b001c0a48020807301c40038021027e001c07581030086031405280390265029602180c5218a20ac3d2844108a2029405940eb800e04fc021814d020601fc062800101561734026830d1aaa187c08a809d09d6010402791e501420c840758197026503ae275800702020374000868b01d652c442f8ed1097a2494059884d083e0432075c42b0309013602180070156053408180c501ba245c4c880b301d6065a021c001000e03ec21780f1005a0084021804c81e3001c01080fb000203e40d280f081f303e4038411b800e0082088c0ab0642027405b815d0a1a01ec95a82190166362c22883fc81f7001c010808781f61e2c003808702220484057820f023504460a480fb82a6021e003810301ba021c04587a700e237f40578fc70165021e04380070206037400080f90f163c2c67085f91ca2086489b80fb064e0a3c1d740fb815607640b1885301a103e607c8081027d03e600380ab020603740678009027d033e36481d91b2e0342043c14900e20524035c265027d00f605782d6801309d428382931fe9001e003803d000200741878007000200f400e80090442515a021c9a9000210bc428878b2366088411b8e210faa56d49eb834724de13545b6934905c64ba42d68e2f02f900f60218b45007a010ca3a403d8086021c01e80070012000403580cf298a0c9c07c92fb0d861b3458882710c920b640bf8d871446072c046819e81f300f400380010012033ca628327009e0edc021800d083e083408d8c710fb607c40b9896f2b0206ac42a80d9155a305c10c8287050611f475d89b6819f010c9cc406b9656010e006803d000e04ac00480af00862b1c596829508a2186c3ed8ed112de25b43698b8900d64f82021c009007a02bc043800700863d5432a40af8f16000407c832705320782021c001015e531402140af832e5422043c03d000e002413682ad207e00f40048149000e05ec156826d02360bd4638864501f500f60438b2d007a2c0c34581650399021e067803d010e3d5400680af0fb604dc58040cf807a021c7aa8009001a02bc18780bb0fb61d1c09b8afe81771e2c7d0871d0bf21ecc26d84d113c60b6c3bb40af810a021e043803d000e003405783d32732013c04087db16023e9c58840af9656021e004878b0002001c1db803d001a021c05794c5009e394438e839702520d84268885103e2340c08e80cf0d1256040eb80170fb64e344b6959b054102be04386c900121e2c01e816d1011021e00680090f1600f4003800115f600c4a62804f1ca21c741cb8361097a1344428811d0d12155c585403d810e00f2054c645031d021e0048149029d010e1938170800f001c5a28087000e29e41ca87db12da22749ed8b8912de215460f8b03165a002400080af155e10bc0268851152a1a240b2804301522b1c7a98b3e815f03942d98d5307e206ba043c007007b00240a48b44800f00240038f1b015e1f6c4b6889d022200f405d8b2b010e4bec3668b1101524b42043c001085e2ff4043833308f60fa4a60817326f231c4193811a815309c41a18f0110ee02a205dc001085e068405d8bfd010e0ccc23d83e929820b7201ec111015e002401e804305ad00f6004800102221e2c05780071e361f6c0b786c918ae202422087a5007a06fa0b7c0070109044605780071e361f6c4bb893b12da2e244b788551eaa05bc0ed81cf2526076c05780071e361f6c4b7885512da2e244bb893b1eaa05bc0e786c3033a00241388ac5041a044434487f716022ab478d87db12de215460f8a7701ca2fe46a941db82de2caa054c169016e02a20cec16f015e077c595416f815e001c7aa8f1b0fb625b444e896f10aa0024000878b033a076c193829903c2089400380af1eaa0004004878b033a3c6c3ed896f10aa076c193829903c2307c0b785ec83c3079c14882ea83b7214407c83f12af105be7aa8343063e05bcabc929d153629941f88d8b01ca06be42882190d1255d41a3416f81f20ac40b7419d80121e2c05780071eaa3c6c0ce86c910121e947d0419d94e22a9c57d8abf01ca173c4d1811a815f00244d48009015e0dd40ce80af000e3c6c3ed80cd12da227405d826d055a08cc30940bb81762caa0cec0070012067415681af061d06760ce80af05490676003800902eb054418740af82920022003c0090002001c2178221005a515a026c2852b6a00042179201046e052495289f6800f001c026817516564a4c0574175809a00240a7c37527310136003800d0012053c3ed896f120e05243c580011e1601340cb83272a1205c61cb8850809b1e2c00086c9009a075c3d28771118214f461482090cc905263c58001197e03c2003c0090292))) (q (q (ReplayFast.packedGroup 6 0x30ec39380e30fb625b444e8b8914f248945898321214e091c78e8093101100a6018801b08ce04ac01480850fb625bc42a8c13018605d44b68b8912de30ec071804e805304ac01480bd0fb625bc42a8c1312da2e2461d80e300621f6c233812b073e25bc00d80c3005632940278ac7244a2c4c73680a904da01145a28689031a1b3a014c0310fb625b44b788551876006c061846702a200a41378c13013e2cb4585818b1e26055204fc0310fb625bc42a801b0186304c2338151005209bc4b68b891876307c02782f90d36062c85a81b9175a0462018c00d00622664018809f061d042e13881a904fe1f02071cf13048e042a04fc1610036030c0188f5501aa054465b85070f4a1ce4405880905ee110436180e302d20bbc8d3809f1b5e048c0a3827107de0692091c1c50245058601887db0036030c187896f1876054465b884f0f4a09c40bb88090ef61b24025cd4315f500c6006801b018600c45538aaf00961f6c4b7896d183e30ec5c490b51e260c145538ee514c62abc4d2815100d62a843e8832b065a463c19287830add012e5578081060900c60d787db0036030c4b7896d187621545c48c1300960c84789824700d600c4085c9ab1dd6032e85a82e91ffe0982035c15117de32dc5d782430f4a44dc1bd880902160cba025c01b018625bc42a8c1312ee24ec0158c3b0e121c9c5968ac71dd6063c1908b4504e2058467080cb00d6012a0d7c7db003602044b7896d187621540158b89182606bc4d5875f15d22adc85a8eeb1dca09a41748aef04c233843c080ca835f006c4b7802b18761c9c5968ac7168a063c67080cb051e1dec0ca418b93561b9c6ac8260830f1b7422a880c803704cc02e8187003606bc0f293df0fb625dc49d896d113a2e244b78c3b00be3bac0c589ab216a1d1c53a92271e263b942e0869f0a29062e02f8b3f14f2489458987ad0642044c7728d510bae062c1bd41af83ca006c9ef81af0fb625bc61d8eeb036626ac85a87471e263b947ff85148367006c9ef87db12de30ec77589771276017c0758b3f047a1eb41908ee5168a0ba40b082610d3e1fb42b38dd704e201aa0b0c40f0fde0adc35c406b8ab61a7c87e87ed0ef6159c0b086f300f21b0c0b9806a8037006c02ec1fd0269013e0b192250709008e3af811c803704cc0c381e508ce04ac0d7800d00be1f6c4b78977187624ec775801b04de463c34d81b30f0206e44d58f1300b9006e0d78023001a03ac00d94568047515c00687db12de30ec77589771276017c075812b08ce013c32486a9004609bc34d819f0372103c0d986e700ba08bc16886fb002e16c442141b3801a1a6c0cf840f0fb625dc49d84c1037225bc61d918f1dd6017c0758709167e08f40da804a835f2d6c099800d0bb6551a099c1330e8e0292014c96f005600a455f41ab8d1e2bea0d2c15d157229942e78d7e82f7046c0bd882a834322d4652834d0605067e61687f0833b1f6c65282b283332b3c4da8036806b11140d987af0069065e3e081a883230be4568418f8d1e25dc49d86c9101231740dc84c10b19060657f874f150d01ae0be827f05220cec1b94029957203c417c8aba800303ac00080f5024a00a409f826500d1000607580a1005201ac0a6813f1da202cc1908021024a03140a681030002070419d880d101249ac22081808003034c03f80dd0efa1a3c00041818f4a39ec07b806703821db497b834a80d703ac014806b0249032e3f68eb30d12055a03ec2550f6a116c14e90b0808f032c39e8767239e472429480468003000403e417f80020c2a002c001000905ee00093cc82e300040c040df8002037a0b7c001278505b6000953c82cb0004914416380024d620aec001263105660009248829f0004964414b8002499a06ac00101a9034e00080d282930004570414380022aca09ec00114f904e60008b06826700045a1412980022cc208ec00115e9046e0008b16822b0004360410d80022cea07dc0010f3103e60008a9881e3000456540eb80e2030e06194c3005203ac07c89c5164e04f413280f1161a1f6c69a896f194a1efc61d8e370fda26ac34f8261030903e63a980c281e31b0c6ec921c81d700049d580c38186530c0008b2d169a2b7420481f70065039e0cc8bd281872cdca618029014a01ac59689d108ce489458987db1a6a25bc4b68977194a30ec44e893b1c6e417ca07880d18ba092c73680c30596165c78e40bb80022c5c53e825912223c72057c27f0ef1029e56e8ed9056502960008b4c8127165c2c64029805204940068001005202ac069807f01ba040c3aa80d10142024c07a93bb0eae0274082808100d1024e000802900fe034c06e877d0156040c34d87ed131224ec4c288b5121a1d5406880a10202119c0a983211dca3c4c0268087010202740728d530982088c1e840878002034c05581030d36053402b8190805301c47378029155200340008b3b24362c9c59b87db12de30ec5d589ab0dce42d40dc8f130c5900a60068001004a021c3ed8153027e1d4c4b7802926b230ec01580810c1e024c00440878ea62aba012c001004900a63ed896f10aa30ec60f808720be1d4c01495631625021e0008753169901a60a68c4080af000406981030d3605345d980c480531f3c3e687010dfe015c014404d88221a94073897280871f6c4b6889d051a0f3a01ec039006e) (ReplayFast.packedGroup 6 0x28c3498ab92b8e2bda03acea31cbe260201ac0350fb5019e01c806680d71f6c4b68b8912de30ec016860f1d4605740158f8b00d609c408780b480d729c48c78a6a80cf1f6c4b68b8912de30ec5858b0d1ef6100485f940f1ffa11448538261193e0ba2031ca71132229b2030cc1f007a0d04581405f98fe000202dc00109ba03f43278bed0c3203dc31185dd0669015e2e78bca8097012ca2b404d80b62cb2025c0011cf201c201ac96f187600aa016c133006a00b44e48ac3167e14bc3ed402d800200d4016807116c236dc1fc8e9d03121a4c0cf4035805a037c000802d21a2111c0388747158e0fe419494570e9e2a5428e8a791af603bc01c8034808f2c44562803914ed00b60168132808b2d1416f8b00808755ac000402d805a5324aa3403d849a26d2016d54700e2515c10f80010312515c0f287db0d3625bc4bb819f0372307c61d893b07e231bc260802d05be04d2006c005001900e63ed8b8b017d00de0028b0d0daa2714593868f0fb63294179402996162bec8ca804a803f0aec828400f8aca0b2c00f400d8d1e0cda002c33f0003000400280f501420404069800f025e020a002c00d000a2abc0008a9d0286269400794c30ebe2a7c0a88aa100522a8c13d87db12de454c61d9165006722140214029800a003c0008aaf0ebe2a7c65b82171831001601980a50ec200a409c800102ce001408d87db12da2e240a495630db6003c3938c87110a46a410282e6800b00cc052800f0ec21d7c07c811d01020012014c00f006600040b380a5005203aa019c00102ce30ac01b8047006600e40008c3b16fe1f240b38855182626ac67c87db12da25e4652883d0332097c01e4037808a00e40008167006e003c01c8cb70f4a240a023c00102ce03ac00781510072011401bc75f136200da022c0390002059c4e88ed9033900ce01c84090002059c4e88b0316261f6c2358469006626044b7896d12f2329435288550b8a20f415987f50ad2113402340398002059c075800f15ba26b43af8acd02a22b3c02280010642059c075800f15ba1d7c5668151159e01344d6805715a21f6c4b7896d187626ac01c40578002003c56e875f159a1d84541808100122b6a01bc971006d011e13982b705960d440f4400f8002003c06e801b81161e9c0fa400f8002059c5ad81330fb6017c652800f006e55f2007c0a70003003400d810301ba028408080d308ce01d40558001029a0c840c2804d031636c404340018036003c09081050206034c03a80ab00d6000406e80a1008e018404e805707e2008408180ab00ce034405b81d900c5019e65b816908ca117474d406180360374030876301a101864278dfd04e1011e00d80dd0f4a077465b80d103b2019c808841d02e646c49de804680af039434d87f112e626143e8890d05a5003e00d810301a601d4055869b01ba02840808467001e0534190805706be013422b8459042601846d9840f0741003e03580010036040c03a80ab01aa0374050800f00fa023406881d904e20442046c0ab0206037401087bb019e0a4c13a407d80362e0c05980dd010203440ec8021076e01f40ab828f032a24f410d400f81421e947099137001d01d60358001003603740a880d100ea1d8c08240758036040c000806b014201d40628d3500360284000806b00ea053408180c51da202cc0a8823f01a203743d281dd031a230487e808d013a033408980931b1224dc6c28c31101a3b0c8c8409383ba034c344868f0c26403403392f32021023600d80a101a63b4405980dd0b7a0404233812b011a3624030893518763bac109408d83ba034c344868f00ce40440f883a480eb054411f8103001e2e0c0598dfd02a208fc085816f032d003e06987a508721cd40d482430166003c701406b8036037404583790036037404587a7020601ac69a80c480d7097400d806b015601d404e801b01ba022c3a480d30142040c34d80e5064225cc207804d01ba022c3d38101011a1b9c404880b130a1b4c3688457121a25340d082c305a62eb411688f10952147c397408d84c2024a03ac01b01ba022c0b583b7003601ac06e808b0f4e035400094c5170602cc046855b00f2202c0f8844100e9023600d80d30202028406e81030002022c03580ab06421e9c5c180b3298a01341db869b01aa202c049844104c201d420781f106ae01e4046802104321cda049cee51e261eb4174406b8036022c06e8001034e05aa027cb1313fe29e2022c0450fb5012e27b8042808b25bc4b68c3b1712062c6a18f13048e1efc36b82e880530544011401b803600340618029014a04a40a18467008a046c0b287db12da25dc5c4889d1cda24ec85a8f1310120b9c3d288ef009604746488267042604ac05d404b82361c9c28c8151027205fc2559562808b00a400d80a5008a008c002c00512da2e244b78855027a003406181430642054465b850700d604e417687a51c1e1ce407c814b1d9e0cec40582111d99011600d8029014a008c052808100631d8407c402b9d66012a014c00d0062006c23380c30fb600a45538aaf15460be4184402980621f6c4bb8cad12da22745c4896f10aa30ec00d80c308ce00a4001802b165a29c458589ab06423c4c1238c8713fe038415382e91116062c13081eb15f61e04825815104da1fb406c80cd24e100ae3ed8977195a000c4b68b8912de)) (q (ReplayFast.packedGroup 6 0x4ac1c7844b101600140e4400180160002047c08f000103ae08380008123024400040e984760002002c00503a90396273800081c739e400040e1842a000206fcef30001036e002858e817302e400040d78f0e000206ac661000103464258000819f0cd400040cd82b60002061cbb9000102fe0a08000817b0d7400040bb8622000205bc79f000102d6ada8000807f00fc0004095812a0002056c66b00010106020800081530db400040a7a8760002051c13100010286a9d8000813f4a1c00040999ae6000204bc0050825024e74b8000811b38840004087992e0002041cb5d000101f607f800080f70d9c000407986c6000203bc333000101be00280e880db108c000406b88320002033c2370001018e114800080ab0eac000405187620002022c3ad000100ee000800d02b6510a01cc44b1e8d00ce5678e0b15ed00b601d8a888047064456a401d964e1b249ba400d8002001c1998419001a559400e400d82a60004020813e800f001c006936d001a001c0248001001a008c0168033046e39e403d84f88067001c0068031840e1d4caa7402d801a0112011c007001a43441c78446803b00741874013830e0b7a006c00d000e3c6c0068093061d0036000800707020354011800d05aa0d9463f8b5d046e2f8c009807502e215fc257807922fa1ccc18b90f30925003609f8001001a119c003801d007200b4942803100660b1417c908a80630dfc0034019800200fc0e0801901b5003609f80010046119c003801d00720994162800d12de00240184023800e0144009802280a300040209456808f00042bc857702590116000800700924db43c3815b00a900ee5418a8d08d22a1a01cc395027900ce1ca8a6a806330ec023402d872a29c2011c39500da29d2009c21d0001001e00380a50046001c052802d0066004c0a7803112b205ea009c007005a00cc05280f1029e00c40a4800102a204e480e8df5193e004c3d281f30072230408d80790fb6045c4c8818312de25b44bc80510112232c5c4883d1926226c7018d2500de06da018c00105aa00c2019c007014a1d4c0864007800e00cc031803a800f018c0228007005a019c187800118fe2d743c3816d0afe135c02980792b6a0244166823a80cf01140038033061e00045ae82370f3e135c07f80668067000402280070065019eada808680671dec019406380ce1f6c4b78c3b00d61dec3f6806300d601dc0b6877b00ce0114003802d0fde1fb41f88689061e00041da91b302de02b203bc06b008a001c016830f00eb0004808842d02be0872035c001000e0114019cc7f061d00364b78c1f00662fc400640678002001c022802d04920c3a02bc77b00ad018e3498032808b001c09f4033936a01aa00fc6930355001e016800702a2007c03387db12da018c4b78c3b183e00f49458b010d4a00cc1158b11246a322436e804480cf0004031802d000e007c2838cb7242a168404c85ad09da56d43eb9159055640b40848649067a051429c4063805a001c0a8801f00c6019c0eb87db12de30ec03e87ed0ef61c7425e808280cf018c016800702a2141c39c806702d2428c3bd803480cf000465b84650a0e2d7415584d1255d018e000802d000e07cc0a8801f0072434403187db16a225bc4b68c1f18762e2401e80670ef64044a2e8183006645143b08a8280cf0004003871d0e3e136c268823100f209e407982c70306035c6998033805a001c0a88033158d018e000801f005a001c0a88c7f0ef600ee3ed896f187604ea01cc001068600241884007803e01d43ed8007003e1f6c4b78c3b2a964514ab84007800e007c4b78c3b006e4a5a004c0810011001e00080390076001c0e18152800f007c86893b928c620ac4dc800680730004016826d03822452019c01f156a2ae455d923122a600ca01bc1ed0d36013200fc001005a007c3bd8039006e054400e8062806f000401c801f0ef6007401b80638fb625bc4bb8c3b195a1fb4001869300d500de000801f006e00b201cc001003e1dec016806300ce03ec0b682d5003a26041f8807702d200e203bc3310001019e0008063003e00b403382d50f1e1e345a8846d068600e63ed8977195a000c4b78c3b040212dc0c380390ec2321c16f8a8680c7000400f802d02a200de01f8152803f024c01b801f0fb625bc4bb8c1f187632b4001806300d6173c3498bcb0c1d01ae0468ab880c7000400f8037012600b403182d50e3a1c7c5a884db09a208e4118807904f203cc16380d702d23bec093809919e205f2031c06b00c5011e93b860e803f00dc00f81c7007707bc000401f806e00b404980470002054401d801f00ed00de049802d0e4e025c01b87db12ee32b4001809f014206f4003c96d113a14bc00340a1800200b428380a10e3e08c40b440a192da2e244b78c3b005a235c55c8a531a850036652800d157e14bc596409f80021f6c4b78c3b194a119c16a809e806f025c233802d02a2099414a8753006d025e000802d0126019c16a871d0e3e07cc5a884db09a208c403c917d04f2456416380f301ae049c0e881c5012e46dc06a849680cf019c0a94039807229e2033c02d01260024031c7db12ee32b4001824500ce018a03bc09502a5006613680770576006204fc02b001a0132049c01d000102362978b02810f41dc4c040838fb625bc60f8c3b0bf61fc494d8ab880fb) (ReplayFast.packedGroup 6 0x70002000c002800d01e9000e00880170002000c0048105000a03d4183800f00ee002c1a191591bba028414f80ab04ae118c09781d3220d001600280030002003c03b846700d6004c06280150daa175400c80ab0d26036c4868c311aaa0274022941f00f10066000801500260314007882b088200a200ac0170002004c007800b011e1e340a68d630071004e007806b00ee002c8ac87d71bba030c06a8026801f000405981031f6e000408180b30026005c004800e80272644062400b82a6002600b80010006006c004805f00ce257c808800b007a027c06c807d242602aa005c001002e002402f807501ea005400b800100060044004805f00ea03d405983f9016204bc00d825d0fde37d48f08f43130a25fc3d287ab0f5206ec6c288c9054e02241e6888311360a240db80af016a07fa004c0010012004c055800b003203d400ac0150205006600180010036350c4bf807700d601cc08140138002002400580771bba031436a802b0501002e00080b300123edc0814009827e002c00b800101ea0024006400b802e00040018009018a006c020809d0226004c005810301563f748c740138002005c004804104ba02cc00c80b11706004400080c50156173404e811300fe1eac3d480131b0a30c442f8d1f018e19e412740138022000c00289850025006e008800300021dec3be805f00fd005e008800100360044000808b02d60004008808b024a0de400080550145004600080dc801f02ec1a1400d800201a2005c03f0059001e0008020800b0004080400381a6000600380050006029401287610ebe03e408e805f00ce020c006857f0002027a001c0050016003c00b8003057e1f6c4b78c1f1876007434980570fd9000e002800b1e36119c00b800707921f6c4b78977183e30ec6568003003a1a4c4dd801f0021007600380770686007200bc01700160dc200ec00b0402001478d800f0fb625b444e896f002e02149ed8e0109dd005e007800b02ea008a007c1530017008c002800700160234033805f01064ee43bd857f12de024c04f8c1f187603643f68689001a53040078be313ee12cc0b6803b002e0044019400f80160034003806700be020c2bf809f000a000604984d1001e05b4000400f800e019c011805f010615fc04f807701be063405e400d800e019c011805f010615fc04f800502a2014c048400baa2604fc0118005000e00d400581ed058a25bc4b68c1f187622740068031001e350c3498bc30e260072007c0230012003a006c0070792119c00680110d262fc44dd801f8fda2f0c0c98036801b008c003801f04f200ba005c13f000e001403b8ddd008600349dc896d113a002c027400d800e008c01a80f700ee025400684d901921524a7040438096001a01dc07705e2021c65082d8804704cc038805d00ce00ec0c4800700ee079434d80230fb6067c363896f07e21dec60f807b00b2010a01dc071008e00ec1ba9456807700ec038404780e2001c046805c805301dc0358e9b0c41008e01180050091008e0038005011a3c6a007c00512ee32b4001893b12da22744b78c3b183e32949ed8023110a454c01490b5089e003c0f180ca8047008c567403d831a09e4054403b800e001403b80b700da01f40744017800e001403b91591bba063404c80a1053e095c08480bf002e01ac0d891b10336033a01cc09300ee021c1f3817327d500de2b58096803f007c04781570ef60b8201ac07700c6094ca16402f800e001400f808f0ef61fb4344869b01da46543618bd9260500b6136807700d6015405c8095001a0aec07280eb0c1a0a8c2c181a3008d00ae03b80b90c41003e060800e803f116c14e80d0801b02b40704005800e01dc00280a5004a1d8405380f880171d4c58686d526e90016006800700ee00ec005802d005600ec005800503ae00b400f800d02561dec02f936d2a8625bc60f8c3b120e018401e87f10f021e0c01c8032800b00b4005803b001a001c03b8005005700ac4c281ff12e10016002802d0ef6017c0bb830e805b002c01d800d005a00c401a402d8076002c01681ed000a1c9c00680070792013401887db026e06f2016c005027e02040a9400b801a001c03b802f005a002c3f68985194a029caa1400b806e00b40038077005e0d0c006803b0ef6017c9b69543033e25bc15c8c1f187600f478980290372032c005840d159d00de00380770686003401d8add16062cb42348b12805b001c03b802f0686003401d81630ec2029c016402f801a00bc01b87ed130a329402840378076486c3a98162805f001c01d800500ee1dec0ac804d00b640c40d68179006e019413881570526047c42084e902fa07e413e8093022a46c40174065807600340f6800b00a300c43ed400b801a25bc4b6897712f2008c60f8b89127620f4234800a8077014401d815300a30034003807700a2037c066813e80b71dec0738158809701dc13687d6807304ac6be819300ca09dc47f8865013601ba002c039000a0034025954316b24f04011404b81c6003401c8005202e47d466c8469220500e601c80710077016c187403981ae00ea002c00d009603bc30d81e5007206047a38b5f0d3625bc4b689790372307c5c4883d193e0012071c0e328ad03be03880d700b648aa005c4c1000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h112 h113 h120 h122 h123 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3206 u122 122) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z292 7),Z3445,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1000 u116 116),Z4034,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1624,(R Z2325 u125 125)⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨Z1172,(R Z4118 u53 53),Z1172,Z1172⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨(R Z632 u69 69),Z3874,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1375,(R u70 Z1951 70),Z2767⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3979,Z860,Z860⟩,Z1512,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4136 u120 120),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1826,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u71 Z1994 71),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3997,Z897,Z897⟩,Z1534,Z2251⟩,⟨⟨(R u1 Z386 1),Z3575,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,(R Z2381 u112 112)⟩,⟨⟨Z558,Z3767,Z558,Z558⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,Z1879,(R u52 Z2649 52)⟩,⟨⟨(R u7 Z706 7),(R Z3923 u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),Z2035,Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3412,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4015,Z954,Z954⟩,(R (R Z1583 u91 91) u127 127),Z2280⟩,⟨⟨Z433,Z3619,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4100,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,Z2419⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R Z1317 u122 122),(R u6 Z1915 6),(R u52 Z2665 52)⟩,⟨⟨Z752,Z3943,Z752,Z752⟩,Z1466,(R u121 Z2093 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3965,Z814,Z814⟩,Z1494,Z2154⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3471,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1629,Z2329⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,⟨Z1184,Z4123,Z1184,Z1184⟩,Z1783,Z2541⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1379 27),(R u7 Z1965 7),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3322,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3983,Z873,Z873⟩,Z1517,Z2198⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3522,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2354⟩,⟨⟨(R Z526 u91 91),Z3746,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4141 u112 112),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1834,(R u52 Z2600 52)⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R u71 Z2002 71),(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨(R u27 Z907 27),Z4001,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1540 27),Z2258⟩,⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R u63 Z2385 63)⟩,⟨⟨Z564,Z3778,Z564,Z564⟩,⟨(R Z1291 u58 58),(R Z4160 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R u52 Z2653 52)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R (R Z2063 u112 112) u120 120),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3422,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4020,Z978,Z978⟩,Z1588,(R Z2300 u61 61)⟩,⟨⟨Z442,Z3635,Z442,Z442⟩,⟨(R u71 Z1142 71),(R Z4105 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1745,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R Z602 u5 5),Z3840,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2729⟩,⟨⟨Z761,Z3947,Z761,Z761⟩,(R Z1477 u125 125),(R u121 Z2102 121),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),(R Z3969 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3483,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,Z1634,Z2333⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨Z1190,(R Z4127 u53 53),Z1190,Z1190⟩,Z1794,Z2548⟩,⟨⟨(R u6 Z648 6),Z3896,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1383 27),(R u7 Z1973 7),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3989,Z880,Z880⟩,Z1522,Z2207⟩,⟨⟨Z368,Z3563,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4060,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R Z550 u44 44),Z3757,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),(R Z4145 u112 112),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1846 u116 116),Z2639⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2011,(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨Z925,(R Z4005 u53 53),Z925,Z925⟩,(R u63 (R u27 Z1547 27) 63),Z2265⟩,⟨⟨(R u65 Z409 65),Z3598,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,Z1722,(R u63 Z2390 63)⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,(R Z1295 u58 58),Z1892,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z729 71),(R Z3931 u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u61 61),(R u57 Z2072 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3432,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,(R Z4024 u112 112),Z983,Z983⟩,(R Z1610 u64 64),Z2306⟩,⟨⟨Z451,Z3651,Z451,Z451⟩,⟨(R u71 Z1150 71),(R Z4109 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1757,Z2450⟩,⟨⟨Z613,Z3860,Z613,Z613⟩,(R u27 Z1336 27),(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z777,Z3953,Z777,Z777⟩,Z1481,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3313 u112 112) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3973,Z845,Z845⟩,Z1508,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,Z1638,Z2340⟩,⟨⟨Z496,Z3719,Z496,Z496⟩,⟨(R Z1212 u120 120),(R Z4132 u112 112),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R u7 Z1978 7),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3993,Z889,Z889⟩,Z1528,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z377 1),Z3569,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R Z2376 u112 112)⟩,⟨⟨Z554,Z3761,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4150,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1850 u116 116),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,Z2022,(R (R Z2854 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u91 91),Z4009,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 (R u27 Z1553 27) 63),(R Z2272 u112 112)⟩,⟨⟨Z421,Z3614,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4096,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,(R u63 Z2398 63)⟩,⟨⟨Z576,Z3825,Z576,Z576⟩,Z1303,(R Z1903 u69 69),(R u52 Z2661 52)⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1459,(R u57 Z2080 57),Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z991,(R Z4028 u120 120),Z991,Z991⟩,Z1617,Z2313⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4114,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1769,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,(R (R u27 Z1345 27) u59 59),(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z791 u112 112),Z3957,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1485,Z2126,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3207 u122 122) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z293 7),Z3446,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1001 u116 116),Z4035,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1626,(R Z2326 u125 125)⟩,⟨⟨Z469,Z3692,Z469,Z469⟩,⟨Z1174,(R Z4119 u120 120),Z1174,Z1174⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,(R u27 Z1376 27),Z1952,Z2768⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3980,Z863,Z863⟩,Z1513,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2346⟩,⟨⟨(R Z521 u91 91),Z3735,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1223 57),Z4137,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R u71 Z1997 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R u27 Z1535 27),Z2252⟩,⟨⟨Z391,Z3577,Z391,Z391⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2382⟩,⟨⟨Z560,Z3771,Z560,Z560⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,Z1880,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z714 71),(R Z3924 u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),Z2038,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3413,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u52 Z955 52),Z4016,(R u52 Z955 52),(R u52 Z955 52)⟩,(R (R Z1585 u91 91) u127 127),Z2283⟩,⟨⟨Z434,Z3620,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,Z2421⟩,⟨⟨Z596,Z3833,Z596,Z596⟩,(R Z1318 u122 122),(R u6 Z1918 6),(R u52 Z2666 52)⟩,⟨⟨Z755,Z3944,Z755,Z755⟩,Z1468,(R u121 Z2096 121),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,Z2156⟩,⟨⟨(R u71 Z301 71),Z3472,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z4039,Z1009,Z1009⟩,Z1631,Z2330⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨Z1186,(R Z4124 u112 112),Z1186,Z1186⟩,Z1784,(R u52 Z2544 52)⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1380 27),(R u7 Z1967 7),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3323,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3984,Z875,Z875⟩,Z1518,Z2201⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4057,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4142 u53 53) u112 112),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1838,Z2606⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1412,(R u71 Z2003 71),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z163,Z3375,Z163,Z163⟩,⟨(R u27 Z913 27),Z4002,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 (R u27 Z1541 27) 63),Z2259⟩,⟨⟨(R u65 Z403 65),Z3591,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1716,Z2387⟩,⟨⟨Z566,Z3780,Z566,Z566⟩,⟨(R Z1292 u58 58),(R Z4162 u120 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,Z2064,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3424,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z4021,Z979,Z979⟩,Z1590,(R Z2301 u61 61)⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4106,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R u27 Z1328 27),(R u6 Z1924 6),Z2730⟩,⟨⟨Z763,Z3948,Z763,Z763⟩,(R Z1478 u125 125),(R u121 Z2104 121),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),(R Z3970 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1502,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,(R Z4043 u53 53),Z1035,Z1035⟩,Z1635,Z2335⟩,⟨⟨(R u27 Z484 27),Z3715,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1191,(R Z4128 u120 120),Z1191,Z1191⟩,Z1795,(R u52 Z2553 52)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1384 27),(R u7 Z1974 7),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3990,Z882,Z882⟩,Z1523,Z2211⟩,⟨⟨(R u1 Z370 1),Z3564,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),Z2365⟩,⟨⟨(R Z551 u44 44),Z3758,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1249 121),Z4147,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1847,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,Z2013,Z2844⟩⟩,⟨⟨⟨Z189,Z3382,Z189,Z189⟩,⟨Z928,(R Z4006 u53 53),Z928,Z928⟩,(R u63 Z1549 63),Z2269⟩,⟨⟨(R u65 Z411 65),Z3602,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,(R u63 Z2392 63)⟩,⟨⟨Z572,Z3817,Z572,Z572⟩,Z1297,Z1895,(R u52 Z2658 52)⟩,⟨⟨(R u71 Z730 71),(R Z3932 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z4025,Z985,Z985⟩,(R Z1612 u64 64),Z2307⟩,⟨⟨Z453,Z3652,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z616,Z3861,Z616,Z616⟩,(R u27 Z1339 27),(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z787 u112 112),Z3954,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1482,Z2112,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3314 u112 112) u120 120) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3974,Z847,Z847⟩,Z1509,Z2170⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,Z1639,Z2341⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨(R Z1213 u120 120),Z4133,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1800,Z2586⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R u71 Z1988 71),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3994,Z892,Z892⟩,Z1531,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1687 u113 113),(R Z2377 u112 112)⟩,⟨⟨Z555,Z3762,Z555,Z555⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1851 u116 116),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,Z2025,(R (R Z2856 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z4010,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1562,(R Z2274 u112 112)⟩,⟨⟨Z424,Z3615,Z424,Z424⟩,⟨(R u7 Z1122 7),(R Z4097 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨Z577,Z3827,Z577,Z577⟩,Z1306,Z1905,(R u52 Z2662 52)⟩,⟨⟨Z743,Z3936,Z743,Z743⟩,Z1460,(R u57 Z2081 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3439,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z4029,Z994,Z994⟩,Z1620,Z2315⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨Z1158,(R Z4115 u112 112),Z1158,Z1158⟩,Z1772,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,(R (R u27 Z1346 27) u59 59),(R u70 Z1947 70),Z2753⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1486,(R (R Z2138 u44 44) u58 58),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3209 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),(R Z3963 u112 112),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,Z2145⟩,⟨⟨(R u7 Z294 7),Z3469,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1002 u116 116),Z4036,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1627,(R Z2327 u125 125)⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,⟨Z1178,Z4120,Z1178,Z1178⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1377 27),Z1958,Z2770⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z868,Z3981,Z868,Z868⟩,Z1514,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨(R Z524 u91 91),Z3737,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1829,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,(R u71 Z1999 71),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),(R Z3999 u112 112),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1538 63),Z2253⟩,⟨⟨(R u65 Z396 65),Z3578,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),(R Z4085 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,Z2383⟩,⟨⟨Z561,Z3773,Z561,Z561⟩,⟨Z1281,(R (R Z4158 u53 53) u120 120),Z1281,Z1281⟩,Z1881,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),(R (R Z2061 u112 112) u120 120),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u52 Z958 52),Z4018,(R u52 Z958 52),(R u52 Z958 52)⟩,(R (R Z1586 u91 91) u127 127),(R Z2297 u61 61)⟩,⟨⟨Z437,Z3632,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4103,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1743,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z599,Z3835,Z599,Z599⟩,(R Z1319 u122 122),(R u6 Z1920 6),(R u52 Z2667 52)⟩,⟨⟨Z758,Z3945,Z758,Z758⟩,Z1471,(R u121 Z2098 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2158⟩,⟨⟨(R u71 Z302 71),Z3473,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4040 u112 112),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1632,Z2331⟩,⟨⟨(R u27 Z477 27),Z3710,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1187,Z4125,Z1187,Z1187⟩,Z1786,(R u52 Z2545 52)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1381 27),(R u7 Z1968 7),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3324,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3987,Z876,Z876⟩,Z1519,Z2203⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4058 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨Z528,Z3750,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z4143 u112 112) u120 120),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1840,Z2607⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1413,(R u71 Z2004 71),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z164,Z3376,Z164,Z164⟩,⟨(R u27 Z916 27),Z4003,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1543 63),Z2263⟩,⟨⟨(R u65 Z405 65),Z3593,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R u63 Z2388 63)⟩,⟨⟨Z567,Z3787,Z567,Z567⟩,⟨(R Z1293 u58 58),(R Z4163 u120 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z726 71),(R Z3929 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),(R u57 Z2067 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3425,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z4022,Z980,Z980⟩,Z1593,(R Z2302 u61 61)⟩,⟨⟨Z448,Z3642,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4107,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,Z2439⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,(R u27 Z1330 27),(R u6 Z1925 6),Z2736⟩,⟨⟨Z768,Z3951,Z768,Z768⟩,(R Z1479 u125 125),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),(R Z3971 u120 120),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1505,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3491,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,(R Z4044 u120 120),Z1037,Z1037⟩,Z1636,Z2337⟩,⟨⟨(R u27 Z490 27),Z3716,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1194,Z4129,Z1194,Z1194⟩,Z1797,(R u52 Z2554 52)⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1385 27),(R u7 Z1976 7),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3991,Z884,Z884⟩,Z1525,Z2214⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4077,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨(R Z552 u44 44),Z3759,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1251 121),(R Z4148 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1848 u116 116),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,Z2016,Z2845⟩⟩,⟨⟨⟨Z190,Z3384,Z190,Z190⟩,⟨Z931,(R Z4007 u120 120),Z931,Z931⟩,(R u63 Z1550 63),(R Z2270 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3603,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),(R Z4094 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,(R u63 Z2394 63)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,Z1298,(R Z1900 u69 69),(R u52 Z2659 52)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R u57 Z2076 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4026,Z988,Z988⟩,(R Z1613 u64 64),Z2309⟩,⟨⟨Z454,Z3653,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z618,Z3862,Z618,Z618⟩,(R u27 Z1343 27),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R Z789 u112 112),Z3955,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1483,Z2117,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3315 u112 112) u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3975,Z854,Z854⟩,Z1510,Z2181⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4050,Z1045,Z1045⟩,Z1640,Z2342⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R Z1215 u120 120),Z4134,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u52 Z1805 52),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u71 Z1991 71),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3995,Z894,Z894⟩,Z1532,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z382 1),Z3572,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,(R Z2378 u112 112)⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,⟨(R Z1263 u91 91),(R Z4153 u53 53),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,Z2028,(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1563,(R Z2275 u112 112)⟩,⟨⟨Z425,Z3616,Z425,Z425⟩,⟨(R u7 Z1124 7),(R Z4098 u120 120),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,(R u63 Z2401 63)⟩,⟨⟨Z578,Z3828,Z578,Z578⟩,Z1309,(R u6 Z1909 6),(R u52 Z2663 52)⟩,⟨⟨Z746,Z3940,Z746,Z746⟩,Z1462,(R u57 Z2083 57),Z3097⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3441,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z4030,Z998,Z998⟩,Z1622,Z2320⟩,⟨⟨Z463,Z3666,Z463,Z463⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1347 27) u59 59),(R u70 Z1949 70),Z2764⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R (R Z2140 u44 44) u58 58),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z3231 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),(R Z3964 u112 112),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,Z2150⟩,⟨⟨(R u7 Z295 7),Z3470,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1003 u116 116),Z4037,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1628,(R Z2328 u125 125)⟩,⟨⟨Z472,Z3703,Z472,Z472⟩,⟨Z1181,Z4121,Z1181,Z1181⟩,Z1780,(R Z2511 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1378 27),(R u7 Z1962 7),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3982,Z872,Z872⟩,Z1516,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,(R Z4055 u112 112),Z1057,Z1057⟩,(R u1 Z1653 1),Z2351⟩,⟨⟨(R Z525 u91 91),Z3742,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4140 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,Z2594⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R u71 Z2000 71),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨(R u27 Z903 27),(R Z4000 u112 112),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1539 27),Z2257⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),(R Z4086 u120 120),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2384⟩,⟨⟨Z563,Z3776,Z563,Z563⟩,⟨Z1286,(R Z4159 u53 53),Z1286,Z1286⟩,Z1883,(R u52 Z2652 52)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),(R (R Z2062 u112 112) u120 120),Z2869⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z4019,Z972,Z972⟩,Z1587,(R Z2299 u61 61)⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R Z601 u5 5),Z3837,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u6 Z1921 6),(R u52 Z2671 52)⟩,⟨⟨Z760,Z3946,Z760,Z760⟩,(R Z1476 u125 125),(R u121 Z2100 121),(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3968,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,Z2161⟩,⟨⟨(R u71 Z303 71),Z3475,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,Z1633,Z2332⟩,⟨⟨(R u27 Z480 27),Z3712,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1189,Z4126,Z1189,Z1189⟩,Z1789,Z2547⟩,⟨⟨(R u6 Z647 6),Z3895,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1382 27),(R u7 Z1971 7),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3988,Z878,Z878⟩,Z1520,Z2205⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4059 u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z533,Z3756,Z533,Z533⟩,⟨(R u57 Z1234 57),(R Z4144 u112 112),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1843,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1414,Z2005,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z921,Z4004,Z921,Z921⟩,(R u63 Z1544 63),Z2264⟩,⟨⟨(R u65 Z408 65),Z3596,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,Z1721,Z2389⟩,⟨⟨Z568,Z3793,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R u52 Z2656 52)⟩,⟨⟨(R u71 Z727 71),(R Z3930 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),(R u57 Z2070 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3427,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z4023,Z982,Z982⟩,(R Z1609 u64 64),Z2304⟩,⟨⟨Z450,Z3645,Z450,Z450⟩,⟨(R u71 Z1148 71),(R Z4108 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2444⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,(R u27 Z1334 27),(R u70 Z1935 70),Z2742⟩,⟨⟨Z771,Z3952,Z771,Z771⟩,(R Z1480 u125 125),(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3311 u112 112) u120 120) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z840 u113 113),(R Z3972 u120 120),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1506,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3495,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,Z1637,Z2339⟩,⟨⟨(R u27 Z493 27),Z3718,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1200,Z4130,Z1200,Z1200⟩,Z1798,(R u52 Z2557 52)⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u7 Z1977 7),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3333,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3992,Z886,Z886⟩,Z1526,(R Z2217 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3568,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),Z2374⟩,⟨⟨(R Z553 u44 44),Z3760,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1252 121),(R Z4149 u120 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1849 u116 116),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,Z2019,(R (R Z2853 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,(R Z4008 u120 120),Z937,Z937⟩,(R u63 (R u27 Z1552 27) 63),(R Z2271 u112 112)⟩,⟨⟨Z417,Z3613,Z417,Z417⟩,⟨(R u7 Z1118 7),Z4095,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,(R u63 Z2396 63)⟩,⟨⟨Z575,Z3824,Z575,Z575⟩,Z1301,(R Z1901 u69 69),(R u52 Z2660 52)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1457,(R u57 Z2078 57),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3436,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,(R Z4027 u53 53),Z989,Z989⟩,Z1615,Z2311⟩,⟨⟨Z457,Z3654,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4113,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1768,(R Z2459 u64 64)⟩,⟨⟨Z619,Z3863,Z619,Z619⟩,(R (R u27 Z1344 27) u59 59),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z790 u112 112),Z3956,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1484,Z2124,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3976,Z856,Z856⟩,Z1511,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨Z1048,Z4051,Z1048,Z1048⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,⟨Z1216,(R Z4135 u53 53),Z1216,Z1216⟩,(R Z1821 u44 44),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u71 Z1993 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3996,Z896,Z896⟩,Z1533,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3574,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),(R Z4082 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,(R Z2379 u112 112)⟩,⟨⟨Z557,Z3764,Z557,Z557⟩,⟨Z1269,(R Z4154 u120 120),Z1269,Z1269⟩,(R (R Z1875 u5 5) u53 53),(R u52 Z2648 52)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),Z2034,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3403,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z952,Z4012,Z952,Z952⟩,(R (R Z1582 u91 91) u127 127),Z2276⟩,⟨⟨Z431,Z3618,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4099,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2404⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,Z1312,(R u6 Z1912 6),(R u52 Z2664 52)⟩,⟨⟨Z749,Z3942,Z749,Z749⟩,Z1465,Z2086,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3443,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z999 u116 116),Z4032,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1623,(R Z2323 u125 125)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨Z1168,Z4117,Z1168,Z1168⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u70 Z1950 70),Z2765⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
