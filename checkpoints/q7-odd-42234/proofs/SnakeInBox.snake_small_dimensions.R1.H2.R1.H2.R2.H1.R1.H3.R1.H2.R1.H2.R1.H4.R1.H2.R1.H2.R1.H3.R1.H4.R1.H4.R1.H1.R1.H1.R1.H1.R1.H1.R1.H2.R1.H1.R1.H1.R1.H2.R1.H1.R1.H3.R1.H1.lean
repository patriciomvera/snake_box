import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 128658296356966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 120410282221763) (lf 135805726941383)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (lf 1107989974287171734) (lf 123709085573325) (lf 62129856929871)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 122610379350219) (lf 2023655))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (lf 129205167055019) (lf 13624729795) (lf 1585320401457250336)) (node (node (lf 18143619768341) (lf 3244351) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 7315529805) (lf 61030211084387)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 6107586579) (lf 132507192058031)) (node (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 68725987057755) (lf 1153058410315186392))) (node (node (node (lf 1812127763) (lf 3375385) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 14228750533) (lf 9445746397716005191888)) (node (node (lf 119307280490633) (lf 3490121) (lf 119307280490633) (lf 119307280490633)) (lf 1466531) (lf 1695823) (lf 131407411962027)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 121510330671253) (lf 132507192107217)) (node (node (lf 1324083581899038754) (lf 123158187999296) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4228341791) (lf 105181121531399715726983196) (lf 140754468831452))) (node (node (node (lf 29139004465171) (lf 3227941) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 180325276237892) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 13893198023) (lf 13429788191944845393964)) (node (node (lf 88521357631641) (lf 92369177608216) (lf 88521357631641) (lf 88521357631641)) (lf 105015911211163) (lf 136904298930329) (lf 9445818464107209818288)) (node (node (lf 31339370061861) (lf 1785946) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779568160) (lf 139103053717709) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 123710025195727)) (node (node (lf 954862087519273109) (lf 3506485) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446953) (lf 129206509461699) (lf 9076843046387410583718)) (node (node (lf 6241624093) (lf 3228003) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 123159329751244) (lf 7584210991)) (node (node (lf 3422871587) (lf 126455112319016) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 122610245066955) (lf 25233924152))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (lf 1053944578930204834) (lf 15235375299) (lf 141302345490649)) (node (node (lf 31337759301641) (lf 3375425) (lf 31337759301641) (lf 31337759301641)) (lf 1080969475564880044) (lf 100344827939109294114947140) (lf 61030076801099)) (node (node (lf 6375612447) (lf 3309935) (lf 6375612447) (lf 6375612447)) (lf 12953526425) (lf 14698569923) (lf 1080995317913796782)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 51133398294557) (lf 1153058409375531192))) (node (node (node (lf 10134659219) (lf 3490073) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 647239) (lf 9445746397715736690848)) (node (node (lf 7969822186296669536392) (lf 3375437) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 990909030104334484) (lf 141303419363505)) (node (node (lf 127004935774371) (lf 131954281152576) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 1663051) (lf 61029808365639)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 16040714439) (lf 139104127639757)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 136354476007576) (lf 811059)) (node (node (lf 10920724715757726105608) (lf 138553095848026) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421873) (lf 9298167940976811344028) (lf 141303956119745)))) (node (node (node (node (lf 145138219417609) (lf 3547567) (lf 145138219417609) (lf 145138219417609)) (node (lf 10994736874783114616866) (lf 138554572243056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 123160269275294)) (node (node (lf 2080579607) (lf 3309881) (lf 2080579607) (lf 2080579607)) (lf 97318524526761) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 696403) (lf 7449960495)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 999920078253867210) (lf 141303956299993))) (node (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 5704818755) (lf 123709890961617)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3557187619) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 4228112407) (lf 3457393) (lf 4228112407) (lf 4228112407)) (lf 16711622809) (lf 51132995624981) (lf 1974385)) (node (node (lf 94569275629730) (lf 1523770) (lf 94569275629730) (lf 94569275629730)) (lf 9298023808194401632412) (lf 68725987057749) (lf 208915598770236))) (node (node (node (lf 10403111059) (lf 3277083) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 6912860231) (lf 6913024067)) (node (node (lf 50029725442067) (lf 3178833) (lf 50029725442067) (lf 50029725442067)) (lf 11363446580124630417428) (lf 6375989319) (lf 68727060930667)) (node (node (lf 35736342732825) (lf 3375485) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 6375923735) (lf 141303419347121)) (node (node (lf 11745419427) (lf 123159530176596) (lf 11745419427) (lf 11745419427)) (lf 12819325087) (lf 121510733455517) (lf 770110))) (node (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 50033081278531) (lf 1612345298024710182)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416508055) (lf 6510223439) (lf 1135039063399416012)) (node (node (lf 123708011454621) (lf 126454038577176) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026797) (lf 51133398278171) (lf 2023635)) (node (node (lf 92919941079177) (lf 131956428636256) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 6510338139) (lf 1157563659344150720)))) (node (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 13356277955) (lf 53332555735073)) (node (node (lf 10671562903) (lf 3506491) (lf 10671562903) (lf 10671562903)) (lf 132503030849705) (lf 6241755211) (lf 131957033582760)) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 745555) (lf 132507192090855)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 999919527894007962) (lf 141303956185305))) (node (node (node (lf 1543675923) (lf 3162391) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 117111747289283) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 14832738501) (lf 131407546245291)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 12544200348022960848916) (lf 1657386792662171696)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 68725718556749) (lf 141304224653533))) (node (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 15436726471) (lf 13060772241828601151522)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 14027448523) (lf 68726792478765)) (node (node (lf 10625612834976808796184) (lf 3473789) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559979) (lf 188022797156374) (lf 132506789224625)) (node (node (lf 1035923583082487970) (lf 131955623329876) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356260897) (lf 139103322218709) (lf 141304224751857))) (node (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 855785096216887446) (lf 7583965261) (lf 1135039063399170220)) (node (node (lf 1008911880453079196) (lf 138548666662936) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860085) (lf 12765570287955624935450) (lf 1728691)) (node (node (lf 128104447402121) (lf 1917034) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 6510338079) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 8560118005452542083208) (lf 131956831289446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 6376087583)) (node (node (lf 810733705035423890) (lf 3391797) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416605737) (lf 129206375243971) (lf 9076870068535266394310)) (node (node (lf 6241394717) (lf 3490145) (lf 6241394717) (lf 6241394717)) (lf 1107989973884518550) (lf 132505178595533) (lf 7584211047)) (node (node (lf 2885984291) (lf 119858042454056) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (lf 129205167022243) (lf 14161600707) (lf 1585320401323032608)) (node (node (lf 13745439023113) (lf 3277119) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 6241755205) (lf 61030211084331)) (node (node (lf 1302559) (lf 3309933) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 14698586323) (lf 131407411994831)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 53332555816989) (lf 1153058410315186360))) (node (node (node (lf 5570224147) (lf 3408153) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (lf 1466515) (lf 5436465227) (lf 129207851638955)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 990910679573217476) (lf 141303419363561)) (node (node (lf 1324114368627269666) (lf 1572928) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732417495893935505438) (lf 105181121531399715726917660) (lf 140754468831420))) (node (node (node (lf 46732801122323) (lf 3309861) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 180324605132808) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 14966972619) (lf 139104396091627)) (node (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221098) (lf 136354476007636) (lf 9445818464106941382832)) (node (node (lf 26940786647049) (lf 126458467762266) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238511067168) (lf 139103053717661) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 136355146301546) (lf 32438613270563) (lf 32438613270563)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (lf 11215908654132681343016) (lf 129207314800843) (lf 9076870068535266164902)) (node (node (lf 85837127663781805736280084) (lf 3309923) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 131955422773452) (lf 7449960551)) (node (node (lf 6644097059) (lf 128654135607336) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 122610245066907) (lf 25233924152))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (lf 1417261) (lf 8338874188302428700867) (lf 123710025179297)) (node (node (lf 18143619751945) (lf 3408193) (lf 18143619751945) (lf 18143619751945)) (lf 1080969475564880040) (lf 14027432139) (lf 61030076801067)) (node (node (lf 2080595991) (lf 3342703) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 14698569875) (lf 1080995317913600174)) (node (node (lf 99517145063587) (lf 116560715481146) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 10403094675) (lf 3522841) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 6912860231) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576584) (lf 3440973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 5302214727) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 11745435815) (lf 136352327729216) (lf 11745435815) (lf 11745435815)) (lf 12953575599) (lf 123709890977949) (lf 7449862207))) (node (node (node (lf 46732801187861) (lf 3408169) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 50032947060803) (lf 61029808365607)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (lf 12819308711) (lf 16040845519) (lf 139104127639725)) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (lf 855786745484361882) (lf 1794139) (lf 679987)) (node (node (lf 10920724719606218145800) (lf 1835104) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744829) (lf 9298167940976811278492) (lf 141303419248833)))) (node (node (node (node (lf 1245321) (lf 3383707) (lf 1245321) (lf 1245321)) (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 122610177917086)) (node (node (lf 1252017190694215698) (lf 3359035) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783085) (lf 1679437) (lf 136904835915945)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 6107603027) (lf 7449927759)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (lf 106115557187741) (lf 999920078253867162) (lf 141303956299961))) (node (node (node (lf 1695919) (lf 3195157) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 46734412128323) (lf 141302345474265)) (node (node (lf 10330428900450345582600) (lf 3359043) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3557187603) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 1531274456545771588) (lf 62129856946257)) (node (node (lf 98967322140834) (lf 126456320278586) (lf 98967322140834) (lf 98967322140834)) (lf 9298010295745849426076) (lf 53332555767837) (lf 208915598639164))) (node (node (node (lf 14161207443) (lf 3391773) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486564) (lf 127007486173379) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 7449731143) (lf 62129722712141)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 188022797254726) (lf 132507057660081)) (node (node (lf 127005338427555) (lf 1736788) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 139103053766861) (lf 7382745150))) (node (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 58829979639883) (lf 1612349146650951718)) (node (node (lf 981886983952629915) (lf 3539291) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819259559) (lf 7583965263) (lf 1135039063399415980)) (node (node (lf 123708011454617) (lf 128653061865496) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 52232909905947) (lf 2023603)) (node (node (lf 128104447402149) (lf 136354475212896) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 6510338139) (lf 1157563658807279808)))) (node (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (lf 129205167038635) (lf 13624713411) (lf 1585320401457348688)) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (lf 132504104607919) (lf 7315497035) (lf 136355080093864)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (lf 11511056563710483300376) (lf 680003) (lf 132507192090831)) (node (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 1810525) (lf 141303956185273))) (node (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (lf 7315234853) (lf 13691822274) (lf 141302345441489)) (node (node (lf 119307817394327) (lf 3408201) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 15906480325) (lf 130307900334251)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 121510599237829) (lf 1657386792661942320)) (node (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 4362592303) (lf 68725718556701) (lf 141304224653501))) (node (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 5436399685) (lf 15772475619)) (node (node (lf 10404368998033204142098) (lf 3490133) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 14027448519) (lf 68727060930637)) (node (node (lf 10625756950164884652056) (lf 3506557) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 35738356228129) (lf 123709890928797) (lf 141304224751841))) (node (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (lf 1107989974287270054) (lf 62128917192781) (lf 1957999)) (node (node (lf 1008911880453079192) (lf 98967321215016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860077) (lf 12765561280206010400794) (lf 135255098540210)) (node (node (lf 128104984289445) (lf 1966192) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 6376087631) (lf 3195139))))) (node (node (node (node (node (lf 141841429446674) (lf 3326211) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 778319)) (node (node (lf 954848893111279762) (lf 3424565) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695672361) (lf 129207314784459) (lf 9076870068535266394278)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 132506252353743) (lf 62129856897071)) (node (node (lf 6644080675) (lf 123156577386536) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 121510733439131) (lf 3080313))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (lf 837765199746654370) (lf 15235342531) (lf 141302345490653)) (node (node (lf 18143619768329) (lf 3309887) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544936) (lf 7315497029) (lf 59930565173323)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 14295916739) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 51133398294605) (lf 1153058410315055288))) (node (node (node (lf 5570256915) (lf 3424537) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 581699) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3260747) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 990910679573217428) (lf 132507192074449)) (node (node (lf 96218610196643) (lf 126456722931776) (lf 96218610196643) (lf 96218610196643)) (lf 12953575611) (lf 123709890978005) (lf 140754468700348))) (node (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 180325276237832) (lf 1053968771877191842)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 16040714443) (lf 132507057873101)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 123159866671256) (lf 9445818463007429755056)) (node (node (lf 31338833158153) (lf 131956025983066) (lf 31338833158153) (lf 31338833158153)) (lf 11806208974138999439392) (lf 9298167940976811344076) (lf 141303956250849)))) (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 123160269373646)) (node (node (lf 17044108140563) (lf 3178809) (lf 17044108140563) (lf 17044108140563)) (lf 11216124826914795126824) (lf 129207314768067) (lf 9076870067985174806694)) (node (node (lf 10805813403) (lf 3342691) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 131956429430990) (lf 61030076833839)) (node (node (lf 6644129827) (lf 131952670539816) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 122610245001371) (lf 25233924152))) (node (node (node (lf 148439304618014) (lf 3326223) (lf 148439304618014) (lf 148439304618014)) (lf 3020251173) (lf 1613893) (lf 141302345490641)) (node (node (lf 10330428900450345598996) (lf 3440961) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1466419) (lf 13758980293) (lf 58830516477995)) (node (node (lf 4228112411) (lf 3408241) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 981901281160872082) (lf 1080995317645164718)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 68725718605853) (lf 68726792364093))) (node (node (node (lf 12013707411) (lf 3162395) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 843847) (lf 1859683)) (node (node (lf 7969822190145161560200) (lf 3457359) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782372) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 6376022039) (lf 132507057856721)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (lf 12953575583) (lf 121510733455565) (lf 901214))) (node (node (node (lf 10182836931263069331474) (lf 3424553) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 58829040083011) (lf 1612349146651181126)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (lf 12819308695) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 52233044189259) (lf 203416228479026)) (node (node (lf 10920724719606218129416) (lf 126458870415456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197744825) (lf 9298167940976408625308) (lf 1157563659344281824)))) (node (node (node (node (lf 1376393) (lf 3178761) (lf 1376393) (lf 1376393)) (lf 129204361732267) (lf 6644392003) (lf 1843297)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 5436448843) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 5704933443) (lf 7449927727)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 999920078253801626) (lf 136905775456473))) (node (node (node (lf 13825851550) (lf 3227925) (lf 13825851550) (lf 13825851550)) (lf 4094042157) (lf 5704884293) (lf 123709890961569)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 1531274456545771540) (lf 62129856946225)) (node (node (lf 98967590576290) (lf 128655343566906) (lf 98967590576290) (lf 98967590576290)) (lf 9298023808193998979228) (lf 68725987057741) (lf 1711436585126035516))) (node (node (node (lf 12013756563) (lf 3490077) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 13826056386) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3375445) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608667668) (lf 7449862223) (lf 62129722712109)) (node (node (lf 53330676293661) (lf 3416479) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 188022797254678) (lf 141303419314385)) (node (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (lf 1581121) (lf 139103053766813) (lf 7382745150))) (node (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 58829979607107) (lf 128108608643239)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 12819259543) (lf 62128917192783) (lf 1080994218401956012)) (node (node (lf 864779649745649816) (lf 131951596797976) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504365) (lf 12765570287955625001034) (lf 1859795)) (node (node (lf 128104984289447) (lf 138553498501216) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 794719) (lf 1157561459784024256)))) (node (node (node (node (lf 147339658756124) (lf 3260685) (lf 147339658756124) (lf 147339658756124)) (lf 102816082649251) (lf 14161584323) (lf 1585320401457348640)) (node (node (lf 86871620378770) (lf 3277117) (lf 86871620378770) (lf 86871620378770)) (lf 106114751766697) (lf 5436448837) (lf 136355549880488)) (node (node (lf 14832345237) (lf 3441003) (lf 14832345237) (lf 14832345237)) (lf 11511308769138242289688) (lf 679955) (lf 132507192090799)) (node (node (lf 15235113123) (lf 1474612) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 53332555817045) (lf 141303956054201))) (node (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (lf 7315365933) (lf 14228693186) (lf 123709622460577)) (node (node (lf 119307280507017) (lf 3424585) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 15906611405) (lf 130307900137643)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 121510599237781) (lf 1657386792527724592)) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 105181121531399715726983244) (lf 141304224522429))) (node (node (node (lf 29138736029715) (lf 3293473) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 4765294601) (lf 15504007363)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 14966989007) (lf 68727060930605)) (node (node (lf 10625756967207516225564) (lf 3539325) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 103916399648923) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 31339370061863) (lf 138552693194836) (lf 31339370061863) (lf 31339370061863)) (lf 35738356162593) (lf 139103322218701) (lf 141304224751809))) (node (node (node (lf 117108525703317) (lf 3211569) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 120410416455883) (lf 131407143526567)) (node (node (lf 6241361947) (lf 3375457) (lf 6241361947) (lf 6241361947)) (lf 1107989974287270038) (lf 7584096337) (lf 62129856929895)) (node (node (lf 1008911880453062808) (lf 102265856147496) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860061) (lf 12765570287405265141786) (lf 16712130791)) (node (node (lf 128105521225897) (lf 2031736) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 778331) (lf 3219847))))) (node (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 778271)) (node (node (lf 954862087519248530) (lf 3473717) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446957) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 6241361941) (lf 3195235) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 132506252353741) (lf 7584211023)) (node (node (lf 2886000675) (lf 1376296) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 121510733373595) (lf 25233924152))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 14161633475) (lf 123710025179345)) (node (node (lf 31338296188951) (lf 3350935) (lf 31338296188951) (lf 31338296188951)) (lf 1080961229026328744) (lf 7315628109) (lf 59930565173291)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 12953526441) (lf 14295916691) (lf 1080995317913796814)) (node (node (lf 1315075283132653602) (lf 138550545711156) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 139101174472877) (lf 68725718605909) (lf 1121531562716496056))) (node (node (node (lf 82814444134824463330082835) (lf 3473689) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 6912794691) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576596) (lf 3342667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (lf 9150449853405299277976) (lf 972894631594852500) (lf 132507192074417)) (node (node (lf 11342766243) (lf 128655746220096) (lf 11342766243) (lf 11342766243)) (lf 106115691405487) (lf 123709890977997) (lf 139104060407996))) (node (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 180325276221448) (lf 1892455)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 14966972615) (lf 132507057873069)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 136354006204568) (lf 811091)) (node (node (lf 10920724719606218145828) (lf 136354072559706) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691421881) (lf 8265136760400524181660) (lf 141303956250817)))) (node (node (node (node (lf 2751668233) (lf 3514795) (lf 2751668233) (lf 2751668233)) (node (lf 58827831861283) (lf 136355548954736) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 123160269373598)) (node (node (lf 1677910035) (lf 3277113) (lf 1677910035) (lf 1677910035)) (lf 11216124835161333678124) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 131956429430988) (lf 7449960527)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 120410684874907) (lf 141303956300009))) (node (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (lf 4094009387) (lf 5167947843) (lf 123710025113761)) (node (node (lf 10330428896601853558792) (lf 3522881) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3959857203) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 6375596059) (lf 3441009) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 53332555767885) (lf 208915598770268))) (node (node (node (lf 14161191059) (lf 3195163) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 6912794691) (lf 7181492323)) (node (node (lf 1269787) (lf 3539279) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 7449731147) (lf 1941613)) (node (node (lf 53328528793625) (lf 3219847) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 5570617367) (lf 132507057856689)) (node (node (lf 15503532199) (lf 119860995244116) (lf 15503532199) (lf 15503532199)) (lf 12819325103) (lf 139103053766869) (lf 901182))) (node (node (node (lf 10182981046451145187346) (lf 3457321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 58829979623499) (lf 1612349146651181094)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (lf 16577454265) (lf 1712209) (lf 139104396091565)) (node (node (lf 123705863938201) (lf 1245208) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 52233044189211) (lf 2023651)) (node (node (lf 97318121824421) (lf 128657893703776) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 1826911) (lf 1157563659344281792)))) (node (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 97322144410151951708749891) (lf 53332690051105)) (node (node (lf 10268893331) (lf 3440955) (lf 10268893331) (lf 10268893331)) (lf 106114751783081) (lf 5167996997) (lf 136355549880550)) (node (node (lf 12684894365) (lf 3506535) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 12013854883) (lf 116560312827956) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 990912328639266970) (lf 136905775456441))) (node (node (node (lf 1204243) (lf 3277077) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 1459212463857246274) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (lf 1482931) (lf 15906513101) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 1531270608053633044) (lf 1657386792662171728)) (node (node (lf 98967590600869) (lf 131953878499386) (lf 98967590600869) (lf 98967590600869)) (lf 1564735) (lf 68725987057693) (lf 1711436585126035516))) (node (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 15436669122) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3391829) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 100949364644900102929465414) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 188021991850006) (lf 141303419314353)) (node (node (lf 15503581351) (lf 128657088397396) (lf 15503581351) (lf 15503581351)) (lf 35738356260921) (lf 123709890928845) (lf 7382745150))) (node (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 12175256455500821782594) (lf 135805726957799)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 12819161239) (lf 6510223437) (lf 1135037413930401964)) (node (node (lf 1008894837821505688) (lf 136349643374616) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064504349) (lf 12765570287955625000986) (lf 1859763)) (node (node (lf 128105521160359) (lf 1884262) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 6510338127) (lf 3162371)))) (node (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (lf 129204361715875) (lf 15235326147) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3162431) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 6241787981) (lf 1925227)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (lf 12953526453) (lf 6107586627) (lf 132507192058063)) (node (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 53332555817037) (lf 136904835801273))) (node (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 116561924366530) (lf 141302345441441)) (node (node (lf 119307817394325) (lf 3457353) (lf 119307817394325) (lf 119307817394325)) (lf 1532083) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 56628003266595) (lf 119859653066816) (lf 56628003266595) (lf 56628003266595)) (lf 4228341807) (lf 105180088500219139439820828) (lf 139104127525053))) (node (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 5436399625) (lf 15504007331)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 16040730831) (lf 13429734148749316948012)) (node (node (lf 10625756967207516225560) (lf 3383707) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 103916399583387) (lf 136903762026649) (lf 8892402629997261095088)) (node (node (lf 31338833174537) (lf 123159932829786) (lf 31338833174537) (lf 31338833174537)) (lf 11806208975238779568176) (lf 139103322218653) (lf 141304224686305))) (node (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 129206509478091) (lf 127008828350631)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (lf 1107986675349635222) (lf 12396716473473078771788) (lf 7584211051)) (node (node (lf 1335331) (lf 105564391079976) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 122610379350227) (lf 2040055)) (node (node (lf 6789194545579406164104) (lf 2064508) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 6376087583) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30262268556980f00b44148927107e024a602c70b0f99240e482890298071b443d74bb3801203b45d94c0186f21eca5ffc8df11f92ff6531895097f71cb43624bf980fe03325fbca1d0f0d2fd61bc8b8097e718743d98bf1955223fa5f7c2bf06c52fb61ec861c97d72f4c3bd4be9958e0d925f3cbe310161e125f2c1570c392f8e27e861a97c31c0c3eb4913928a244a5efc06917bb2ddc3c54bdb8cb61b125ecc3b90fa12f5e15b836497ab0cc42b24bd3800e0024332494391c2255449b480b9016250a5e8c36d0f6529065208bbe95d71dfc5754bcf91be24fa5e6c05701e12f2e1448738979314442994bc78b9e16425e2c32f05fd2f0e19d87a2978317d430d4bbf8a2214d25dec1d50d192eee0ea8688977317243e24bb787721f3a5dac6ff0f992ece248859897630ee455048af94d60b52408c811115d2ebe37f8baa975b1bec5d5c5f50f991ed628885b10a6a2bf43da4ba98dfe2e125d3c32517292e9627e8736974713f439e4ba1863e101a5cfc51b0fed2e763ef87c0973716c43d74b998d9e1f1a5cbc5150a2e28b25cac2b705c12e4e34787d90f452e463e686fb0d051fee4a787fa971f13f437f8736946b28d40164b8d8d6a1ac424d847695730194167490f80d22ae2409c90f102624fc3c24b8b8e1619ba5c4c1b90cdd2e1e18582af06de0b3240bc81700392e161db87ce97070e0c1858b8196ea1eca50eca1d12852dfe2888b7d80d214d25bdc3110f111fe61db83628fef1fe43fb4b79889a154a5bbc949101e14d25bacad912ad2dce3d788099012254a5b8c3830f652dbe03482ce96db00b438b882b11f624a23e9c3b90fa52dae20d84ad087d0bc60c782f105c92da62918592955b1f845b38a910dda2ab25b3c7c50f86178c5804b65864e2d8e0e7820495230ea45484b618e42074c3424b5f864e0bea5aec1710bbe19125adc4bd004a177c37b4b59897210fa5abc7210ec52d565a886ef0dda28fc0128b5387521f125a8c7c10f860e9c51f4b4f861a2d3600780b2947f175451f4b2d874a0b8a441cb2d11052d2e2f78b498df61f3256ec119097a2b725a3c2a307fd2d16185878896870a643b1480990122d064a08784967f2b5c3c248bf926622fa59ec1af16770adc1724b39950e250259bc33d0f492cd619e87a29667196c3414b3183720bfa597c3b915992cb64aa886a9657251447148698ce221a40f44a419482154a46fc95f11bd2ca63bf87a2964f0a240f648a3805a0f0c414892711452c963278b23889a19b2571c4c715c52a6e1998a9a96430a5c1fe4b1f85720e3c170482d86660a8c1fe4807805a201c4164b1d8efe1e9258dc37906a52c6627e8620962f17d45794b15921e257c45c4b138a3217c42bb4b118eee1b1a587c3b7156d235e46b895511fd2c3619287a6961703b41b54b09874a1f12438c81110e12c1e38987cc90db25144364b0584e60f4a581ca1b0f652c063768adc9437286c4424aff857e0d9257eca1b11b12afe1e28abe95f7073c3424af98e2a1f3a57bc4e90ec52bd62f98af38e061f32578cadf10852bbe13980349017202c4804aed8d1e1e82575c3250f492ba656f88aa95cf17dc572c62115c713243e64ae1866e1e9256fc95511052b76377802495b72524424c90510912b663c38ad79016250a426c94d10992b564a1894511592b4e3e884d50f9d2b4601680db104a213e4a7884e95970afc5654acf876e2b362fa87d095970e541b24ac98bfa2b1e1db87d0958b1c1c3e64ac385461012560c39b06c92afe15f82fc957b17f43e84abb8e121f3a55cc5110a6d2ade3bf82b7064a0bf2437c3730f652036406886e956b10e42a14ab38d260d043d14ab18e262abe2fb87cc955b17843e04aab92822aa64aa8952954f20244a987b2954b1fa43d04aa3866e1e8a550c5f30fa12a7e15b831f05f929b653681e8953b17bc3e84a9b8546101a54bc523152d2a662468598952f17142c9488b9022222a54ac8d710122a4e4a0878895230e9c012480f901e236a547c7dd0f492a361688a8b91b62a264828888950f255446b4a8586761e9a541c64f0e1619b2540c7030f9d29fe4a18945125d29f62d087b28897112c3364a7b917e24cc4a34865927a219253cc32b0f4529de1a888939026224a53ac55309a61f32536ca6d10dd230640788c094e71bec3e74a71866e29be3f387a294db20344a3878a94d71e2c527ca4f110529a615b877f064a0bfa533c7e50f41299615783790599298e4af890e94a712bc5294a5989d22962530c2230d99297e0e486930d11297638c86cc94b71df43bd4a5984ee00d252bc4b1048a009252ac21d06d521a6487895f10d1294e25887c094a31de41ae8592949f25544a0491592662452510ca210009293602d85349497047c1b24a4986ca05242c94a4781da164a520ca4111bd291632d877a8ffb1ff403187fb0009290e40488d70a69290640988d4947f174c0124a3d873e28aa51dc6c70d9a09442588024947309cc0cf4a37803a056c40c894f10b128d64128a33803a28c63fe88188fef1fdc0024a2f8cc212343654a2d800a00743fb894d102d28ae37586e9004928a615c838f06c9285e3bb8773142d289e1c187b0944b139c3084a23890e10aa510c02d0ff6253c4124a1f904a00b250ec7af1437202c4ab4a19883e106c3624a17839e1a2250ac1ab05c9) (ReplayFast.packedGroup 6 0x265c4cd89990b3a144c2a985350c3a15dc2aa84d301fe00ec0508a1f106601b2683c789127e1f441df83c10f9a252448188df1282233c15789d313d6278428c85530b3a239c2ba84d30c36105435484951a0b287c46184789a0714642aa4d018c3a2b9c2d78a3492f7340418a830b12f534064bf830f132933fe3e88cfd8772270a67dc5f50bfa277a67cc9f30b42279a67bc2230de533d64f98a0f12ee187430d8153029e13d627d84f5146933ce04083a305c533c618c800f03d933be09e817699db09c413a819e99d7074c3464ce9844632bc3634ce7995e1b12672c5690a89338e01984e319c31b34484822499bf139c271842a9717193c5c546fd8dfa1aba66ec14301dd25364a689fa99b713ac3968cd9805e1842307c66305761dea306c60f0062183266bc7430e961b1266ac5250cc21dea668c1470139319e32e868295970aec3bd819305c1297e17182e9057606c24afc0150199253636889f8920b24144a687ae92ab25542f5854292ab151c08e8542929f0af4293877a929b1ec41bc899b0b4226624a2c23f0d8d249e00382bd124d24f6600899c92771a7434249398b2e24d449bc02101dd24d636289090df124ce198896e924f01e4490c2e505c609340d8490d8a46123424285810876150a482c9050f5d242e246842a92131b1412286cc920f1b1c362877b091a066c161800c920b26bc2d089ac91f71e0463348f5878a2b2a478c77d14bd229e1328cd0803b229c00e4005914e0012016c8fb0059200e47d880290bb23ec42e481d924e2072402c927100920064938800918b249c4624853927a214a3ffc93d0ffd218649e8860907b24f441e4835927a20d232cc94f0cb123b64a7892091d7253c47a48c3929e230a43ac94f10e920ce4a78832913f253444f4873929a21ca41cc94d107123264a288c891cf255449b410b92aa042a467c95511d922564aa88949167257c459441792be105a458c95f11d5226e458889a909722c44254821920a2082023c905008d233648288f091972414473482b926620aa3b6c93b0ed9232649c876c916724d43b64659920e196242ac90d0cb1214e4848658905f242c32c44d7919e135a415c8cd09ad12a646484a89053232c25444179166105a085c8530215208642a810a808f20bc023402d905600b240ec82900590076410801c9037206c00e4805903a0072002c8050009200e40180049003200400247ff8ffe0012530c66314c1015e02a805697bf0c445ef4bb38a562eca5aac7e116a90bc616082f099a71bf45924c678582319a667c781199d31a63c08c68988b0ca46224ac185722b025b0c65f16c12d763f18b5c94bb196c52e4a5f8cbe297a641c7dd190530de2568c3699a308fc1544ccf857e31a2666c15706120f82665c11f0bda332601183b4998f1bfc3e74cc589161642661c48b0d953306323864102e6159a65fc6e30f8532f627584dd0ec532ee3ae84df0ec932e6245865b0e461b1265bc48b09d9247e499891e92a7254c3c44c9f8d7a165a442c9451109246e4aa891a9567043420048258efa2aca40ccca30e1e00b4412894f1032327c36c86d70039254e4a98940996b044c1b24cb382860d92658c5070c8d2b763e18add0f8932be37286e7004932b651587c29957086c1b14ca9820e1eca411c8230059329e1228226994b08ec166443788ca119c2058436994716dc650c38b0f65327e3d887af07160e242da801c993b17e43e84c9b80ca0e2c1674c99820e0b3a40fc01d11f6207a64bc5fd0a32154a64acb3f125d324e3bc836499231b443d84c8f8b42273a31ec63d0ec932363ae84b70ec5322e09e840499131ecc643caa911c11fee3fd800494630a2c00e8a3110f92c465888362990b08841b148b7929e22da641c3950f85238e4a288e30aa9065e0cb819506c532062d087ae98ff1b3c4a9c95512a61ec263ec24106c531ee111836298f304dc086817698df31bc3364c778d2a1e8a63ac36d0f6131ce57989d898e314644e74c6f8ece155a636c7390f622aa44964c6b83722fae04582f88de70dac1b1811114751bc637880230de5015e02b8bea98d3073c17d4c6783aa0c0a632c021003e1bd2631c5230b9e1f145b48c618b220944180c11114a6009217cc3010ee60be257dc78115f5317e2268785179e1562614c957120216dc61487b298bb181c3e84bbb8cbe1e045dd4c5b815e02b40ab800f13092f3615f877b06c60da41e88bcc98b3115426d84e90ebd315e1e88a5898ab178c2f0802498a717742ef802498a30fd41f582fa989f008401183ae989b05241e94c4b89fa1bf4624c6d10e6d311e17282e102360212622c3cd01320bf2621c2ad0ef5310634a8bc2926f24dc3b64c3f84920eba61ec4b50ec130ee2c98595084e124261cc1110b2d208e4a68822986f106c2484c3582362c024a1c76d1286154a619c2af059930c63858baa97ab1e845ea87a291b3251446c4c2f8aa21192422c945108930b63f38ae09857255c45ec945117930a6080861c984f01e41714c258d860daa611c2c301dd308615b877a983f0cfc1fe4c1d970a0ff260dc1570c4530662268c178aa619b460ac91511c92bb63be8aec9827003c0f44c11979e1e32607c5f317cd24c64998930981b17f45da4c0b8f0a2ce42994a898be61f3246dc8db15120b3a296c007001614b2413c8270059)) (q (ReplayFast.packedGroup 6 0x378628b80630a69116e261845b13d529d63028a749bbf1814583445b8b6230044ad890312ae2cac46c85f50a22186c22d85529bbb0c3c1578379128224fc5548adf112a30043d88d731866363c16784a70346018c298881710361ffc459884d10e6195406d8ddb84220d52264c61d0f9a186c0a684c908021014411824910ae0ecc07a81589bb316c4600895b1206255c44288d9077e0f0415783791866363c6ab82cf0346018c6ebc4331b4b17dc6d24433904610cc50f4d798b9e1f043e285231af231826eac4f50c35374e3be868c9ba3268c381899e9b9f019c0594dcd997614226e5c7cd1b9317d44cd4dc79046287c6ba8dc70a2a2f726e3c06700be10ce40b84330ff537162fa8d908987130c4f54dc393da1c2c4f74d158efe34526e0c30706de0ee4157888111122b7c449880f11560d4c1a887cf0fa20f841ef812f04ba135407b82831046287c42b8817109e056c06d80690a3a2efc25185369b7f27c437f89ee8987130c4ff4dbd9aea2df428ac5150a2e1fea6ddc195044934461e08d109b7336bc5c34dad8a22369e21a85329b3b1e244a08adf1aae363c4a48903034636bc6d683c1077e1f2c68044c39b3a130a574c36f15d134066d381591a0136de157878912822b7c16880691aae363c4a48903128e20343e787d10bf217dc6d98823143e215c40b8d7502b236d627b86229b67096413081e69b63097451a482f91ce14dc207882e9b571e244a08a871b5536be3c487d10bee17e43e7894115be363c44a8a8703460abc6d78895150e06940d182af0b5e35d45cb881f143e239c388871504ba20bc2078351059614da6d7cda91b5e1454299840f11cd36be40087ff10a2209c06d825d06ad36b63c4894115be363c54387cd0f9e17e42fb83bf1b57208c4138a1f102e35d421987ff1b53145c0318bdc8867145421985329b4f215c42c88231aea3696571861a9b47365c1084d9d975636846ce8b509b4317d467f4d9f8e0627126cecd9916aa28ac6cdc9fb0dfe27e26ccc5d516a5365e28a8d958caa2322574c069199a2ba41674d938cc608643634d918a2215526c7c2af06ee363603582ce9b170b3c07c83529b13003c0f546b58d62126c35a4d87909e21d410883550076036a233c00f08cd36164fc8d83976a27ea6c0cbb5141d35e61d48a9114a612ec2cb8d790a9135fe5088703140d2b4612e8ad098c31f143e08c610b2535f65ec89bc9a3b344c2e985d51a39318e2718c369873173c3e287c104a2148c6318c390236009452985971af3012c66e4c3984a2148c2e78549097610ec012841b187134d630186011abe195c3fd8d79143d0356289878912822a1c46785330aee15d43e887cd01aa125c2678d349af71c643414d79877e1c443e74d7793da1c0c4f84d758b6616bc5194d73861e355e1578d569ae3167c5194b97834606945cb4847917e211a6b7c59d0a260abc186806916fa235446e88b1111615dc1a682ce951b0c340348a8d16f935b628a85170fed35ae5f189d89ad32f644ca4d678a421ffa6b2c7c30f8a178c5154d6397b225fa6b0c3c10fa1357e32a851f11cd35762cf8d5b89ee186a69ec98f1a7a283a6acc28907bd355e1ba8d55834a0b326a9c1ed03d606040e14d518c36167c21b4d4f8a42147c06a8a209a9b13f45044d4b9206186a6a4c11f0bcd2ffe5ff8be29a8f27c457989ec9a8b01a42ce85349a872cbc4e64d4194222bcc5034d3f97b2270269ec289060e0f7a69dc3430f5134e63bf87a094f31dfc53c4d2389d21152690c8e71681130e67d8349098627fc4ce89e11a42348c4fe427f84fe1cea691c7d10f9a0ee44e1877f0656347c3d189f9176a1c2c4fd868f13ed348628c82af13d6261c2978d31128224fc4a48adf119e239c46f89030aa615543e887cd09a6104c09883bf0772209c4e18d231a3e068c4fc87ff0d52348269bc3c11a6b0efc51a4d338eee0bf2698c30f0f1134be34787a29a531dfc6944d2d8efe1e94195833112cd34ae3bf855f1a530cc43d24d27855a022c17e4d2581ae28b2265c55f0995348e09883bf0f9a134c40e8823106e216c69285770c3a034c6914d25855e168c2cf881706ea0b4c6198039061a01ba691c34d02b20c346194d21808215f2494c3bf0f9a00b45f189290e2d347e68985e30bc234765158a910f85130e2618d1b876e345a22dc45b0a65346615788e69a2f33ec3e844cb86861e92261c4c3099626c2684cd0901b1345619887a28997267426589d29a271f043e2886b875228aa265ccfb130e27ac4f0859d0a3221ac54388cf177e15dc2ba806900c6035426588df11fa1f441df83b91a0d132e2a9855509961f44688c3bf180d21ae28c859d10d6238447f85550c3a1f44045814d024a0efc1dc89c31a0e0cac202830d014a0be413d81b903d5343e16081d89a1b0564402885a918b056423c88c510b5130e67d84c313f9342e42b81589a0f144c2ce861b0c3a2b8c40e885b02b203dc07f85770a6a236447744c39a0e26bc4d589ad0b3a144c3c28a89128224fc4a48a87119e237c48185350aee15d42aa87d10c36187407f803b0256036426182631a13213c50f4d079a0e261c1878997133626642ce85130f0a2a244a0893f12922a1c46788df120615dc3e880d5077e3422683c789128224fc4a48a87119e237c48187d10f9a0f041df8d071a13) (q (ReplayFast.packedGroup 6 0x1f443e683c1077e0ee437d897f0fc226345da87070e06262c4118e011311386668885549c17029c2fa87d10772382c4ee89db137a1f845f389d89c171f3437d87d107720efc1e08db71426272c3f08a0f176a1c1c3818a0b10462814700c8570cb6380446c8b2b1bc238266888d909c030abc44b89010c3a056407a837701ee28ac1aa82090d8d36de3e883b9077e0f0467c8df71a0334c44a489031a0136761878d9d1b6d37de1878789149e363a67cc30f1bed323e1bd87b104620d4213fc70904fd23161e083bf143d132657184d308c9029e053899c89871f441df83c10f661ebc30d8da506f6128451a41c389a63442055c46b0ae9029e0e1834909861eac05588c5130a260c2d085f3154230041db83c1077e0ee44ab895b12fe23645958903191e2604264898f1a56258430e80a71a0513264bf8985130617cc18283110991323e2f983050a262df426448c58386345c4f580ab061a0c1c18281c30986231470480ab060a0c1c187830d0986070c2fa83bf07820edc1a487ab19f2272c600895b12061322462c3bf07820edc1a487ab025630044ab895112b622c44818c8f0be61f3446284c9137923162f988d907820abc28988c90aea15dc26786a9082a034c299861d0c3612744624c8f937e33ec264412b8b62323a055c1c3055e130c1bc80ab130a260c2d085f3154230041e083bf12ae25444ad888516562b5c458890318660b3c3e68789131e04ac4c08d2b12c218740508d028257144c03188c90aea061409540ab815627aa6ecc8951c3102ae0e184c3159a37641a483c1077e38040558887111622fc4ae89051802328c25385a11a5625ac007888314663872055cdd91c020ee41df83c1055e0de46198d57059e068c05585a10be630044a8895b1162240c7138c0112b6240c685cda50c3a208c07f8d0a8157382c69580ab12d538061dc83bf07820edc15783790f560d2470085a11802255c4a8895b110a2b5c45889031866355c16781a30f12388c713cd5b00ba38962f98da50c36287c51987fb092a147c2ba4e23939617cc4bb8329099138064f38b7514d62b647004dd9855e0de46ec8aa1139e16c4600895111260d443e787d115a609742fc8dec9bb337644e94e2193aa1c0c4ec4e1f803a231a095c4cf082a2882020c12b0082036a70eca1f09e211242324e1b8262049c0584df9825a37e270cc03b007e0d54473825b1be5070e0e189ea9c2f0abc1bc8c010f62129c53b88f701fa041c1a982cf110a225a578c2af06f230043d884a7110623dc081810719362bc405948f78b7e201447b4883834a355c11b888303d9385653582ce9b6b129c2df88f91bee00720e1c1c3159936c6157894115be225461983510f9e08ec6d84d8b855e0de4651895712a222144498d8a9ab7328c50d8c9a94ef0abc53b41c38386261a58ec5b51ab5010e2ac85530086024a22dc3bf07820de43c4894115522b7c6008ca30f6230cc2da823b1b69070e22d84c303862c744e9830d1c130ee4696855f12dd381e5198e15143d37ee3858a04963b130c22d81c315cb0c3c4fe466b834a0b4a236c32b1639070e2b5866b15ca02ae1bc82af110a0b3c02e8c9b1866068c6ab886d077e0f046fd895912a2256c48f8893120611b43e680ab1bf2205c1aa88731c12208a055c7cd07720efc1e082af06f216d46d2861d0c3600b450f80ab09ea219c43f81c31b0d11b61df83c1055e0de42fb87cb104e287c3ff8a331b0e11b436b86550d5d37ee1bc82af110a326c6ab83bf078230043d885b51b6b205c40f8823124617dc3e688191bf52b964428379055e0b3c2b58ae512b6240c7038ae512b6240c4428d5707720efc1e08db51c2b17dc6d28ae30b6a34343104db5910a355c40e8a1f10b628cc0ac85b51b692b961bc88851866068c15782cf1aae0ee41df83c11802328c3d885b51bf2205c519880510e6216441b815900de00fc41188c90bee37cc1aa889912062b926f9c6a7042119ae2b588971202255c7058887110220346f985f50f9a237c1bc87b1180216d465183bf078215ac40c866b15c6134c38386211c22069411b85591c2702940f64e11903e383e49186de8cd70efc1e0881d143e21443354e0d895614226f9c9571be519ae60085b506f21ec465183bf07820abc5198819034a08c411b835501b6011400080031166196433581e69c17255c7004e098e1e0842703c5b701fe17d430e41c38e160a3c0e181ea9c0b276c29185449c0701bc01cc03f00721552700c897180216d465183bf07820abc1bc8c331aae37e40d18a33103e0d5450f88790bee084440c87cc9bfb0ee41df83c11bf937ce60085b506f21ec4651856b1be537fe6198d571beb068c5164df38bea225c1dc83bf07820abc6fa8df31466355c118888106aa237c06d851d008215526fec78912822b7c6ab8a33143e17dc6f94dfb8e0e1b7a6fcc2af1aae0b3c402803b10a2036a6f9c90110b237cc50f4df794d635ca6fac90110a2213440e88570bee37ce57181590c4137c656689ea8d570abc4ab8951110a2324449835306a206343558211002e069406d806305a537be5698ded855e0de440e882310a237b460087b10b7216ec40b8a779aae08c453b88809bdb0abc4ab8951110a224c6f483529bd701ac1694de9855e363c167806301b5379e0358de585a614d46f1c1a30a29) (ReplayFast.packedGroup 6 0x25044a3893f0cb61e0440688df092e304a6fec0d30aed33d62bb84990af9304e1e083bf104e20f4479c043088613de34e8682892f26144f682af069213dc6a889df13e60c3c28c855511ce388c0d1818b18250296105852f014e0d242fa87d10f9a0ee437d80a5131e284c4e587e1141e2ed43818a0b140a196c24b8cf513ce167e28c88f30fa20f041df87cd0e0e207442d83b902b2146446288c310662ed4157859f1c02006c1ba81a505a601bc00180d7007211e447088cf0af923ce15780f50b460ddc0698a2b0aee1b1c479820911360d522cfc51907820efc40e885b118a0ee47058a33120223fc2cf8b2b119e15dc2aa80d71a2133d63c0865b0a46173c494c9291aa1125e1a487cd014e1f441dc89cb0fc2283c3818a05176a282c4c786fb09ee35444f3830d141e146467a8497034a0a146ab88871102380440688df1c26155267ac1531c022ae224bc519013e1f443e68a0f0e0e23141df83c109ea28cc2cf8cf5120223fc45e88cf0aea125c2334d518f02196c6fe4ce385860b0458cc48d001912560078462814b27fc2fa87cd0df61f441dc83bf0782082c0538349092a25fc3f0898d176a1c1c381898b103a262442d87810cb602946718dfd13061e1428c87d107720f044a08b19119e056407b85a30aed338e306865b0f02148c2e789298ef60b0c160800d19c6123445bc6110c33050c2cb40a5814e1f441dc897f0fc226345da898b0f9a1c0c4c4865b0f021bec297834916f613dc6fe89831292240c49f88df128e22fc3e887cd0e0e231445b8703176a0f0428c8b190aaa24a405286191aa137f629185cf0b222da43bd848d00aa3756160800c89ef1f84306865b0f02148c3bd82c30582003424686cd121208940eb893a892b029c10585f5092a13da6d6c61d1b4a15e60ac881d10b513de3e883b9061e0efc1e08d31128224fc4a48ad715be237c4818dad1bfa13dc40e885b02b2188424f861c89ef1f342698ae702b2215c41c8042892b0c3c3e883b9077e2dec67c8941128e252456f88cf117e240c55c8e2709ee375471588c51466167c30d84950aea15e41a68d4f034630ca715c7cd001e1322714c1d70d1913de2e78b7b1292240c49f88df12822b7c18787d107721f3415784f709a61c3c573855901420b3c1b687c713f61f8437189c689ef173c2918b7b061e250456f8ab9128e22fc67c809f118a28cc2b484f70a8610b42334e27861e2dec4a089491206251c45f8cf90f9a1f443838adf15720efc1e088c509ea28cc30d84a308cd388e04787fb0a36239c20985529bd3074417d4dd5937e1f844f24db793ee27e43c08b329b5f043c02580829b5b1f441dc83bf07820abc1bb8c991a160b3a6cec2af06de33341a98895115535c629185cf0a8615145b4859100b6043c02580ef083612b4167803106da12446b7ca2b0f8d341e0d1806f05a132661578c989a031f844e1420b841627aa5cbc0010cb12b4615782cf06a60d44031812f15a12a364628dd5093e28ca417ca87118a36b4519420b855e029c5468b970fa21f341e083bf0772082c4c88983131e26044bf85130b3a1f844c68bb50e0e23144618bdf1a01082e3e883b9077e0f043e68d07061a082c4ee89db139e26f45bd87e119f225044a489d915be240c3838ab9118a28cc27a859f0c35082e3e88d6f0416279c2d985af105d341e3e883b90f9a341c4ee89db139e26f418787e113b21c1c3c388c512822b7c6b98d9d0b4635c26cecbe713b5341e3e88d070b3a16cc2d789e7061e34c456b8dfc9a0f1f441dc83bf07821f341578db71426279c4e587e1141e2ed438388c5118634062898d07120223fc46c88c9119e14cc2ba840f092e11e25cbc5f30bf217dc4c189e9139e279c6d78cf91a6237dc6ce8949077e0ee44628903103a26fc6ba885b0fc205644f284f50c452a36053856b151a17d43e887cd07820efc1dc8b971322263c4c0897f0b661f844c68707143e213c6ba8de906222dec5278d009bd31f343e883bf07821c1c40e885b077205646e3c78516332c644a44d0186ea0abc3c48c331bd22504116889506a92e5e68089d30b6616bc4fe882f80d20c343e883bf07821f341578b7b19f225045438adf05a2068c6e3881f160e1c3c5cb882e9a031f441dc83bf07821f341578d0113ba276c4de830f0fc227643838787103a25044a4885b15be240c6b98e0b19330ddc64c4e0b82b213d43104d018b6634044fe4e0191122c664818b189a031f441dc83bf078233e46804dd58f96231439b8dbd894e28ca6dcc875042136be2fb85f91b8e0efc6d74d9d861e34c44a08adf1b723672546c56b055e029c70085f50fa20f041df83b9151a26444c7898112fe0c445bd80690fc225044a4898d15be240c6c782cf0c360dd427a4a8d8fa20ee41df83c1061a082c4ee89db137a2dec67c87e1128225244ec8adf12062ae46ea420b861a1f441dc83bf07821f341578e0b1426272c3f08a0f0e0e23144278dbd06ea06946ab8a8d1102145c28a889304160d5400b80da9b7b0c34034809f19ea240446c88851b7a38760d182d09c172dec6e389491206369255cc2af06ee2ae2574c2af15d136be034830d055e2dec4a08adf1b5e0b426ebc2af150e2b7c6f08d5705a2068c6eb4dc780d20c341578b7b19f225045438adf05a2068c6e34e01814e382c4c889810bea)))) (q (q (ReplayFast.packedGroup 6 0x188e40f887906f20abc57441e586f2222c4ae87cd18021ec438385b90b76188a0afc3bf0782231469b8e0b1b0d018603089ea814f2b4c3e781a3025e0974049ca1f0dfe36e2030c061014e024c0af81e5130216c4600895b12062b341dc897f0fce26342fa8be283cb2b340af8061014e0ee44bf87e7012617d44c6877f03ca2e5c60041e58f560d242cd85a11306148c4c687cd176a1bec381898b127226220afc09300c2029c0af81e51599145e157895111260d4412e835312ae2214016881d143e21e442886ab0a2e145406d81a31bd5304e50d8c0083cb0de415783c1077e0ee40f289bd0b6230044ab895b11b222144818c131a030c345b741e58fce17d40f2461f881e14ca264ca1b059d07966a1861f1a02256c48187cd12ae2cac44283b9077e0f040f280170cd6342c2d889d90e0e23144198e0283cb34044ad89030f9a0abc1bc8957110a22f446c8d4b1ad6354403582d303ca068c26485350a2a23126a8c3b9077e0f0458e8e069a9716dc6a5461f9a02256c4818957110a355c1bc82af110a0b3c6a885b700d603fc4ec84fd0c3d35463e683b9077e0f046858d4b8b6a16c469b870713b134061bc8c01194634026a1c3bf07820de4157830d1ab6350c4ab895112b6221444988b1120629941678d570f9a068c034805d13b22ed438388c51a6e361c2d58e249a870abc1868d5b06f23004680c7b10b6a16c44ec86dd19c72b1469b4ae994ca37e4574415f82be3682483c52319f5241628d855282bf17d40af48bb83c21cea441c2850dba1ce227ac77f0f4d057e27a87cd0e0e1f4403080931106029c0af83d5120a256c48183bf0782207442d88ba920b0d246008ca3120a16d4311c6dd1a6d13d605380610fce27ea0afc7e7120e1f443e68bb50e0e0efc1e082af061a356c0af88851aae13d431185a1199b30045f8861a920f0abc1868d5b06f227942d08aa118020f041df895712a2256c44288b112060b3c5328d5700ba068c712488380c2029c0498883120d31fe3848211103e21e245cc8df1171241e3bf890681ef005c15780ff01ee0b4c574c35503460842483c3d506561f9c4fd87d1176a1f34383870315d22cac37d83bf0782241c2af879912e625c440e865b107e1a0c637c44300852e5e4ad890317c5241e1df83c106f2208c42b87a70a461a644fc88bb0cb623fc63f890695d31f3438387d1077e0f041bc890112ae328c3d887330af21882441c56b00c2029c3f380930fa21f344fd8bb50e0e057c4428623861a29940d18d5706f20abc16783bf0782356c46284f50b3e361c2da8d4b1131057e1df83c1055e0c346ad837912ae30043d888230b6a1b7440b40938bea024c053806113221f746b1409380c2029c0af809313ba188c6a148538a22154a39ec4fd0e061cda311c5f50fce28441ea82af0fa21f345da83c1077e1c1c3818a1f103a216c39e85111176240459588c91b22154c6888413172d024e3ee87d90c46220c2fa82af0fa21f345da83c1077e0ee43838703137a208c4138857107a144445d8901165623246c880430126104c0008852917713f4310810b02b1220e59789c88c470c345748acd07820efc1dc89bd09fa1cf42fb87cb118a31bc27e8069061a2404497873b050a35d431181531bae28cc45d88828e7b13f4007830d0f9a1c1c462873d18df221445e859f110710d4233473d89fa24044978be31aea0a14441873c95d327644e483b915d124a65ec89cc82bf24a40af89fe98d722c447e459f861a2ae46ab8a3282bf057c1dc8d1682bf029c03087dd0fb231ac0af852f137e17cc3e68bb50df61c0c4e389c50cb6167a635c9e5176227220afc0a700c20c343ec87dd18d60abc3e887cf15a617cc2fc89bf13ca0dbc0af8d9d0e1222b440e888510a22ae4167805d01b531ae3ee8cfc92532b340308929014d19ae15783750cd524a61dc83490bea148c3e686fb125217342e885cf139a00943f3877f14222ed43818a0d140e196c3bd8ce3121124a63e686fb0a4631ac4e687d90efe27245da8703138e271432d892898d71bec29187e70fba28445da87030efe283450389398cb61dec16182c1001a123449c86198c321642609c5f51a16369416985351bc62312030c06113f92fd63fd88c480c327ac030845b861e261a030c06108b61f4456985f90f12362c1bc8941155230043d885b51b6120ae2d88bf48b7b2aac60044978a222de2238c52b05861dea20bc5a31bf9082e5198817143e1fdc38384711055057e1dc836f1999042e27e8be302061882052cad71a610186053820b014a27d44f98497182633ec4c2896d055e17bc4fa8d31128224fc46f8947122a225429185cf0b26033c03089ed089a042c1a98a8106de27c43f089c082170edc1dc87cb138231bc339832918d5018629185ef13ea173c2c980cf055e33e46988941128e24fc44a893100c21f3c1a9836f1aa227bc68086ff13e1018656f86050c0e148c2f789f50b9e164c067859108d215ac187852f055e0efc1dc87cb118a20744e088eb10b61f840af89f11aa227bc70585bd14660ddc08582cd00b601840d185490ff610b428d8655088a105a705c4f90da61cda609c5ef182633ea700c2c119cb198c3bd4c13813e148c2e785931b5e339224bc9f3130a0c3c05387d10f9a0ee437d89c10fc227c45da87070e061e1c4f788c513da) (ReplayFast.packedGroup 6 0x226c4ae4899855e0de41678aa9112a300464c8d868b7b222c4a5878713f9070e1bc82af059e016c72187d1077e29940d18d57055e0de4167852f0f9a2ed4381870714d6070c28c88c5106621d410885bd06aa225c44c88c9119a196420a857c8b7b035c069806e838729940d18d57055e0de416789e703861e1c64c85bc94d71f343838bb5077e0f0453281a31aae0abc1bc82cf193601740e1851914d6254445888271a6e1ffc2d580aa94d70abc64d87071aae30042d58d3683870efc1e089e70f0e23144a088951b0d00e6507830f06f20abc53589d90a2234c44a0893f15be237c1678d011b2200e42a987d103861f32535ca6b16de1f42535c30f14d52dbe1878379055e0b3c02d8e4313ca170e28c830f0f0e250449f8aa911be30042a987cd020e16ac22684491b61029e053898689ef05cc322418b86122dba053c18b055e378c27b85c31b8228444e683b906de0c1c0534dc18bde0d243ed8dc11c8a17243e087c5189e09441d78111022e165432384d90a1538b61dc8e2c9c8b0abc30386050bfa26fc1dc836f060e38b445688ab110a225461982cf1aae0d4c71987cf034603e450f86ff1b0d3706157861513920dbc72285610ab625d44ec8d010bfa3702722c7db0bde0d2472285fd13c939162e486450f821f1408b884784a20eba2e1c3d50b862844423882e9c87148c2e28544908f18542b0855b12f2277403486070c0a38cc50f881d10b6211c444880f10922dfc5a7810302b9211e034830d1b1e167c0ae84f9086a2d3c42384668b8727ec417855b0ac21fa430386050bfa185472086ff1c86221c4448931101e2124719896f13a6287c0348b7f1c1623ac5a781030b85390e37f8e3312de274c50f859f1c5e24bc7054e4183d227e271fc70b0f9d13de27b8cfe9c5f003c2888069061a0abc46c8845110a232429b80af05a22ae46ab8435081e023c6fa4e278842138422a4d1392262cac71244f78316378c4fd84f713fd20be3f4846c89ef13dc5da89f889ef1fa40f441ed8f9a2ed43818a008317062c4c341e99a26177c717418b9bc607a47188e271c620abc0c540a7814e38b20f4c01503da378c1ea89fb09ee07a450944f789ee20bc4fe4e3d86961f3a71dca1f118a2aea71cc069169d38ce1df8aba905f0c3c3c3894115be35cc4a38931069217f471986ff0f9e27846bc882f13a538ce4fc85fd1c6538de0b98329080138ce68e89e089ef13dc4fe4461886a118227bcbb509ee1a741878787127e1f3438186fb176a237c4e985110aa6110c6db4e279422273471383b915aa38b2717cd13195a37ae1d38c529ae3144c157806301ae011a69ec5d90f892a3624e8d3690db15f42ba80d701a61694516454f855e0ddc6f544f79a3e27e20f6c2af1bc62a343f78e310317062c27b81ed0a9e272c1dc8e2e8a9f1e1c4a0894712962b7c49888111aae153c71689c28a9f0ee44b382af15be17bc1a485fd105e26fc4de855d1ae107b627b8e31055e153c4e583b906de0a240078d3d115a22ac4368885112a07b40f58d5706a60d4456987cf03460984637c12f0125153e30a87871282251c4a4894b15be24c445f88491022355c55c854f1c5a23ca2a7c00f185e153a27bce31055e283c4e483b906de1e1c4a08adf112a355c5c382cf06a60d4456987cf034604bc01d80f904ba00b440e8a1f0ff621e442882111abe036a0c5ce310c2a38cc5ec89cb0f0e062c49f88df0fa21f345da83c1077e1bec3818707138e271440e883f18de1e0432d84f683171e1c5ec8941128e24fc4a4880d117e237c42487d10f9a0f041df8707118a207442d818a9c672f644e44a8d802a0f543f18a13142207a67138941128e252456f8931117e21240f48e3312f205cc2f7830f15be355c44a8a8714220abc30386050bfa27a454687cf15021bfc3848a0d103a287c4288e3513ba14446c788e7146613e421a84610a6e1114031865901b606341ab4e358aba148c2e285910c86122c242850a951b17f44f4897902e617bc56f82af076e1f2c41789dd065215742e280cd0c86016c2778a8d059d38ce187861511e530be57184d108c923ce55c800f1aae181c302854f0f9e1c2440e8a1f10b6167c0ae84f9185e02c22a7c7cb1a6e13e439b84a508cd07a67138949109224fc46f8947117e20344a08a1114260f5430a87d10f9a2ed41e083bf0df61c0c383881d143e216c0c58a070f020efc1e0881d107e283432d88f283172b7c18782af001e2ae42cf815d09f202c42328e230a9e068c473818b03d138c61878307139538be69e836f014f22b44558885112a355c6198353014e0d42716c36f1ab12a3639d836d04f60ff2417c60515be363c546882e9a7b272c1b78d3c9c4f34c45094e25889a384e33687670aa538263be868f0f4d381e2db8e0386fa1eca6f4c2c11bd137f64808c29163a205a6fcc37b1be71b743d84bf18c362fc43d74de380c226726dcc823104e21ec4328db91aa5375e11d87b09b730a3c11b837b0f6136c61df83c1100e34dc495837b0e2e368636c87b09b3b150c6c5c41b1ad712b421d4d639b5e1522482c445120920e641c87f7088a010a6adc5230b9e15126a8c18d1be5352e44282ce9a8701ac21a8d369a1716e42dd88831a6d2ba61bc8c010f6216e42dd86dd1273181469b46ab855e0de468085b90b7634dc33580631c11)) (q (ReplayFast.packedGroup 6 0x1804311443391b20efc1e08ae3086515361578379110a0b3c0318d571b1e169c2dc86231b2e37fa12ec093015615341dc830d0f9617bc1bc82af081e0974466895712b2221449885fd1136390c2e2805b05a6078439d84ef19fa1fa432048cd8bde30042cd8cfd0fd213da2a6c0ab0772024c1bc82af04ba15344ab8885059e016c72185fd113720bc4df454d877209741df8379055e185460087b11bf21b6c368815f1932041c08180fd11022224449884906aa1814462887504220634459854d015a1dfc2078735938615ce3f484ca881f259c3f48d2c84bb20bc4de415f91ee180469b40938156057c04985610ab625d44ec830d04b9024e207809304bb0de4157857312ae2544442889314ca0b3c6ab835106a61f3c56981a300c604bc12e8827005a1ffc43c8da28ae70de460087b10b7216ec53b881f12461b7c157820b110a365c167842f80c637fa105c8970415103e4ec840f060e0c344e489750fd234aa207c9d906f20abc30a81e512ae2544442889314ca0b3c6ab835106a61f3c56981a300b600ec097825d104e00b43ff8e4310f2279410885731b2907962fe8e1682bf02ac1bc82af0c2a0f041df83b902be15842ad897513b2340403486051c5e222441189571092215c6008b4f0b760572055c0ab0ac2156c20787d1085e0c340f28968885f0abc1bc842f12ae22144e98d0103c919a642588e8881f0de4157897513b20c3468085111c5e003c44388811166255c40688df0fa21f342a983c1077e0ee433484d31b7102ae3e8840f01562f6418685bd9a5a1fa44e140ab877e0f041bc82af085e255c4a88885112622c453282cf1aae1f345da81a30e0e287c43a821106aa03e401d8a331b0e1fec2d58d4f015510be1bc87b10da21b6c6008df919c60efc1e082af193203f44438881101a224c1aa87cd0e0e1cd42178211005a21e2217c1a3030e079a207c15f0fa1024e183809282bf0ee4049c82f139100e605383791bc600e420785bd0126057c2fe842f061a25dc2ae89db0c0e181444cc8990a2e1f3a44ccc011bf216ec2dc895c885f16f40af8379055e22644ab8951110a224c3558a65059e0d4c7198ad313b6068c097842f143d22662de88cd02bf1f2c2fe815f061a25dc2ae89db0c0a19ac4ab895911b224c44418d0b1792350c5df46a380d634da0afc7cb06f20abc351895712b225444428931112629941678d57034622644ed8d8f0c0a057a44cc60511351a8e574861513b615744bb800f15e1024e35180930bfa103c2de85ef06f20abc4f386070c0a22644a8889306a61f3c0678517152e276a44cc9e71c620de460087b11bf2166c36d86d1141622642dd895c81271a8c2078379055e238c300860314d6255c4a88885112629946ab83511c661f3c0d1809294d7180c3008c011bf216ac2d6895d946638ea471c40f0b7a0de415789e711c6255c4a888850d560b3c4ed805b1c85238e20788cd8c2a385c3fec6071c6637ba355c379055e224c1a98e3315a604bc6f646a3881e16f435186ab12ae22142fe840f0b7a0c344bb86ab12a2224c4ac893112ae0ee44e581730f9617bc1bc82af13ce181447188cd0a2222cc3fe87370db61b7445dcd371176153a3fec511118a279c46c83bf07820abc27786430b96171c012822b1272127400c85391b2e195c3fe4939918a0abc6f38d368033213c1578019093a14e40318d8701b606341aa48cd93b6171446648e38772272c2cd8d0b119b190c27788991892282a355c3790d551a8e20785bd06f21a8c445895d0d5730043d88df90da21aac4f3860108d51aae505859b0772272c2f788990c0a1aaa44cc9db1c0a2da46d781731c691a8e2de837914ca068c35189510bfa224c15782cf00b6355c1df83c113ce390c4ed8d8f00c6181428888c51166361c32a87fa8d47355c1bc8c010f62326436d89388b7b0de4157830f0f0e25045548adf112a30043d88df9059a38cc64c86db0da2068c2de835118fe1f3a2decc99055e0de440b862310e615bc6ed440f86f20abc30a8a0f061e34c467c894115522b7c44a8c010f623264253881f12461b7c0e1820b86a21a8c3e741c392822aa460083790f62129c56f830f19320f041df8d370c0237746da4039814e378c01c88990fa2070c105830d12ee15744ed81e583ca14443e68bb50e061c1c207866b00c6255c68888e28417070c1bc82af0b7a299416781a304162b1444dc3bf07822314217c82706f215744bb805d0b3e1ffc36d84f9085e1ec4615846683870c3c2de81c291330de4507830f1a6233e44a08aa915be30043d887d10f9a32642538d37103e1c3c70741c38fa2070c3e64733877e0f041878cf91a6237dc6ee85a701a9070e3838d5706f21e1c4a08aa918021ec464c86db1a6d00e66f180a7038600e2335cc011bf21aaa207c8c506f20abc33582d303461aac600895711b2232429c840f0cb11aae2dd85b91a6d070e57281c288d716ac2d68d36838716f40e187d104171aac28c87cd0e0e29940d18d57055e0de416788c504161e1c4ed8d8f00c6169c69b87fb180211ac4a88413916215d2105c7cd0e0e231443a8703176a0efc1e082af06f20b3c4a089471552239c60087b10cb2104c64c85ab0e66376410546ab8f9a1c1c5da83bf078229940d18d57055e0de416788c5113223844a0878713b6363c3558d871802) (q (ReplayFast.packedGroup 6 0x1a12052c1851bc6029412e89fe8a43156c236425d877209744e183a9074e1f946298b010f8109761dc825d13860edc3f285210a721f22290c7e5160205c4195840084bb0ee44e187e508d903564eb85fd180a2752052c3b9030a1cc41578de3014a03541b6825d139a284c1878d31128224fc56f88df059a0b3c0d1805b0a422774055806312f205cc1948015018a14440458d910aae18142228bf48a4334c44a388bf101a250456f8cf9061e1574290897884bb27f43ef836d07720f04157830f1a6233e44a0893f15be237c16682cf034609746fb806900c6270c4b783a7152205cc62984930a0e191c40b85ef107109761b6830f055e34c44a08adf059a068c49f88df0fbe0ee41a489c313a615746bc896f13c202b412e44338c021f3206ac3b9076e1cc406a8a1308660c3c6988cf91282251c56f880d117e148655c83b9077e0f040078521089a1124413802d10ca21fc2a6c28f1aa51486232846315c62a3206ac9fd0a9a0ee467c8df7061e0abc69889410fbe0edc116859b0c6a17242ef8da90a4226fc28980d5195a239c69a89c68a431f7c290454d8fbe0ee42a68b67137915363ef83b7045a14e631a852188060a84629425d84ba1f32056c5fd13c102960c28de3015a02944fe445d8bfa3012052c3b9076e0abc1a4830f014a0db4055845d139a25e43f581730652101412483b30236257a22ec2af061e0db405583b90fbe270c4b783a7152205cc62983778a0e192a052c30f07720edc15780a5015610cc3ef81e5938638dc4b740a593fe1f7c1a6837506ee0ee40f285ef138639045aa8b5d160227843e485130c02166c69b846f0af6029447742cb928234c20f2cd310fbe0d344a088cf0f8a166c2e489e103c3144c2bb40ad877206140568a1313b62ab44e540c78092020a056c1851bc602b44e9830f0772031c22e8787061e0abc4a08adf059e016c72185fd13d1031e1dc83bf07820edc1bb837506da0c3c398861503ca10cc0078787128e252440688bf109230bc40e802d10b621fc0ae828f01660b2c67840ad830a378c05689d307720edc0c28de30692078422e89cd0fd614844bc81730652101412483b30bb601f432586451c86031c28280990c25148618782af0f0e250449f8adf11be0b3c16687cd00b6068c721825d13d1145e02d8e1488bb2ab44e141e187720edc0f081e5086727344bc87eb1c6d0786698830f055e250449f8adf11be0b3c16687cd00b6068c12e81e0881f0a843b0425d8a3215542a98e2309a62312056c30f15b202b20f2c7df1a7902b669880ad0f9a23bc1a6837506ee0c3c157894115be079412e88c51a6e20cc67a85210a3e01bc70e87fa84bb133c28c857c83cb0edc1dc836d015a103c1bb861503ca231447585c104b9103e4ee8969137a1f7c71b425d8e620dd41df83b9078200b443f828f06ee34dc4a08adf06da0c3c157825d03c2016c16881a30f9a1c2c1df83c1104e219440e883f127e237c4a3880d1282010c20787ff0a3a354c473845f08ba1a843548828881f000c28d8e1884bb207441f8807125624fc46f87cd0e621c5c226804283cb1f341e084d306ee0c3c157893f11be250456f80430aa620ec41f851d0a3620cc6838800815b34c43e688ef069a0dd41bb893f11be02b428c85530afa15dc26984991a6d02b61bb836d061e0ee41df83c1055e18540f288c5103a216c0ae80ad00b607844ee89bd16aa273a0f0c1e11c8627a4116c7df0f8902b64a48849127e237c4a08adf05a202b40d18e2283cb251c45f8e2a83c317642e289e8830b00644c340f7814e0d42055c06916f6293c16740a7830608b4108409390121ec201cc185034d006e2888c110aa900660538de30c2a00e405580930032006c2b0855b06f203dc18689690c0a181c2fe889881ef0abc1bc80f70c0a07844a8889306a61f3c09785fd0a2d078660085a70ff903de07b825d03c9006e00d8307061a07841bc82af081e255c4a888d911260d441a98e330f9e2b4c09786ff0e06145c50f856f0a2623240c6861f0cb1103e00d8307061a07846008df90b7216ec51986070c0a38ea0f0c40f03c2274a12ec379055e2aa444a8c010f6237e453583530db603f447b41e18efe1cd200dc1e106f20abc12e801b03c214e445488811c5a10ca29ccc010b4e1aaa219c1e106f20abc68085bc84bb00a401586011bdd07964558e2c83c30de4157861515a6079400dc95712a222144498a651aae0d441a98e330f9e068c6374019812602ac1bc82af0c2a1f2c00c85610ab6078418689690c0a19ac462895712b2254446c88851262224c68588830036379436d86a283c30ee421980f792d217f40078af112ae25644228885117a24c447940198156024c12e837915d2255c442895111262564498895b08660efc00d86db0dba1b440f080190c02231469b887500d603dc0698820803310cc574895712b224c44a8889300361b7436d88850f96181400c88ba83c31f2c3028d0a80370de444288d90f961cdc57188c51a160064289801b18da220c0f0854f1465006e24e853280330f041df8827055e0de444287cb1a16231446c85111192006c24e80190a72365c32b80630ffd006e1bc8d0b110624e200cc01b003110ce3e583bf06f20abc574895712b2254444289311126363c53282cf1aae068c031854d08661cdc36d86d11a6e) (ReplayFast.packedGroup 6 0x1f1277ec36d00b60b8a77dc2c50ef53be67038d3689e3049c2784ef78be6168430d4eb79cb23ada77ac4550d113bce00380829de30adc6238e8b000e34c2777c00901dd3bb619282e09dd71dfc3bd4ee98bde2b1a773c07f1dcb0ce41724ee386420b82770c07f0ad13b7e1bc87b082bf10840af4edd832206c276dc39b0f8d3b6611186c69daf071c17d428d87c20f9412b828c9dab15a42a54ed3866a0adc45d4ed18a961514292843a9d9f00240414ecd8abe3822765c237047a0f92764c32305c13b1e2fc8ec5877a1f42761c1b7033d3b0615b861e9d7f0bec75ec18f03613aee1038205031e06d275cc6e30f813ade384873a9d6b040c1f04eb38aba2fe2758c10711ed3abe2d685ab14653ab600380ee9d57237c754c6070fa23a9e09885549d4b0e1c71bc5bb0f65369e2dc8da698bb0ef462e4281850238da687c2fd1a1e0be2751c5750f5e3a8623486cf0d893a7e1db8a729d3b14a43bd4e9b8ace190a74cc06905a93a5e36e87b1046a1ce274ac32718d13a4e46f8a74948f14ac5234af987762be2593c00f06262c9a57ecb7115fa33e273fce7f12813a461b987b09d1f0e141ef44d5898e135439b4e8d891a16420fbc68d0d0607dc34e4e8b85ca0124623414f829e1872744c7e116113a1e11b83de9d0b03b41b44ca995be2aa41c58ca905a93a0e31486109d031ddc3b7832705f928762d88a1c9cff2aa473ec5a70f5d39ee2888c189cf317bc5da4e7781da165a73ac41f087539ce20f8e2e9c3b0ac470e468b8ede1a2a738c7810ef539be03f854490cf219c0e04e6d878a39ac0878a289cd70c7c1714e6985461d72733c77f0d2a0cbc3d14e6587360ae41b14d3185fe34c417e4e6380120212730c2230d95396e17282e10236396a72fc2b905c239761cb83990049396e12880249473198c35b824f14721bca72cc25715752a163498a849c271ebc3d986db06fa205a531ca6311be384a6b3c4bd023e009228fc51f1acd395e15c88ba9cab394c2ef8c5316020e743e14d098afa15d409680fd1a11394e3e287c1073e2c02728ca2b075a1f12615c1cd0d09058e3f38c2b0802058c0124c2b8fce0a841ff489f86f20e241e1889f102d13c658e861b0c3a13c40808a348c2f185c6154e4f8f9e2b4c0938259143d393603c808101e1233629188cd16d1392e0358e4911ae2efa5e0c05319a113ee27d85af178139260aa85b30c39391e3bc877105f60bfc722c1450139390608d80829c770b940278c469c6f0a1c51a4e35823e044c1b348139026334a717c4bb087538b621d85489c5709241544e23822203ba70cc5d91739385e12082249c1f12f437a4e058bfa1f326ffc115080537de08c81769beb044c0784add95ba101a6f9c65b0f021a326f7c2e305ce0cec0d84ded959e0be26f3c607077a1f523dbc3830f6d379604886070aa907a63f181e89bbb0c9c1e28cce9bb70c9c17c4b39967214da609c6950f5114863f4852094cf1a545334a65982629926ecc65b0e4a2a326e0c5fd17b136e63488afa8be3113428c85f10aa536d628c85fd16f136c630187d09b5333ec3e64da384ce10126cbc40107fa1d5c3f64d7b8a3235ea6cac3cd01392cc60458b309b1b14143ad481595c613fa008c8150021361e1de8a349af717f42aa4d798be618726aac5190be215526a9c5b11791353e3ee87a28a731a4c29c4d438b2204a627586c4824f049c09487d09a6b00bc04e4d3184e60762696c3310139344609f809c945b10c45164d0b87360b9a683c5a70f6533e628985a70a6933d63f28aec86ff0dfc6aa4ce38b623002670c22106d5327643081a698ff0e0c1ef4c6f844e0da2624c1a51be930be1c08d8c98571e2456a83e0982b1a4c3d348db80d2236c5bf4c118e1e208a5ffc03b01b12fd61c48df2979f2f3c2ab4be38b9e2dbe291854896bb17cc3e88577076e033c1b24b478fc22d1a44ec5b90f5d0f9e17283e705cd0e36402889d07192c561c7836295e30f0464e40ab862202aa574c5130a692b9624e849f179103fe57083e1020603fc5df4ae1821204145df4aaf8e0e2aba562c60515892b662f88be295731f8c3e24a8d84421b1a545c14902860d9a53fc7e915c129de19887a694d70d143d24a4f8e0631b2334c669015d221e226800f00d214444438881111222fc46f880f109211945bc8535169e13bc2f7859b029a257e32387990c85257606680c9027205e249cc51117fe2de2495c6e30d89243646b861c91e7115434648e991662542471c72302bd23362718596917b0cf445dc07f05c522ae010801f0ded22a62ab889b982a19c244cc44d001e19c458a846488a3113c2288a2091070eac1d6802490770e741cf8c55004a12ec3e048399872173c3e287c1073a0e7c25d80249053144c6a2482181ca165a3fec51100d2236c29b473586ca090c1b547338e6e29fc3c3471797ae0da41378ca68d571da416646a38a46390c2e28daf0b2624342cb466b827a05d232cc3250efe29a417d804907a20272311c65b1af5187e19282fa8c030de42d382cf151614d22e1c65d0b83197c00645bd89a204d450f4539839e0cbc10141c380ba0acc167415f8eee3382052c0a5030a1cc46f189fd0c2a34c467c81c30e6634c44a08aa918020de43d884a715be0c3c64c82af059e33e430a815f0a71153e3008b068a73170c6da425d8e32))))) (q (q (q (ReplayFast.packedGroup 6 0x106422a504580a20272821cde313614106506870b140d40f681e87610f321fc281fc33905c540f62598508a0730edc54e8b6b207216423c7c78f0ef540ee15b8b2ca07314a421e50378fc21d8281ace230f8d40ce0259010a063014404e9011019940be294852b001940b64a687b0926f10f42208009126d40ae25984408763008401183b0a053270c1c1899ca04f1d84259843aa04b0a244e150238ab61842810c94d13fd407e10e819ea03b38fc4fc501b8fa21f3c7f787031fe1406613b826f0d8d405e3f58760a02b05240a08594a0270b048038081035a0092808c10f01dd403e272876096370abc58d500d933e334c4d04b3996721e12805c0c90196045404350098a222762803ce4f200b0c7c17050038a2226aa7edcfdb13a540064fc89f7089a2a0a7ffc33511753ff67fd87ce9bf737ec5054ffb93f21c2c4fb4ff9854a1fc43b04f4987ae3d227fbc33b1f0507b60f689fa9feb0cec1704ff38bea27d27f8c5f513d93fbe2fa89f09fdb197c52d4feb889a19ca7f4c44d14053f9e4fc8c0513ed3f964fc864f13ed3f8e5088a0d175e27d27f0c5f513e53f7e3e387c1072a1fd27eec5f513d53f6e2d889ea9fb30b84173833901093f5e5088bb514193f561cf80249fa70c1417f4fd1893e23da7e7c025090a339a7e6c2b90d8e1b946578f299cba3ca27e5c145027e0daa7e4c02100460eca5ffc7eb17fd3a36163836a826714a474640b1826602c2386c1bd0e1a19ba1bbc7eb06ed3f1e14b8fc5879610127e1c2a30d2208127e0c3ab0dde1f0a685c2b91a153efe29188cd186e165a28bc5170a913e3e0128e4f1f1d3c860d58f209f7b1ddc1724d25835e0ba2069c0d31a49356618a8d589bab0b0c6ea428d90fe0a327ddc5490172150a312c6290c4a150a7dcc09905f13ede1938bec9f6b0f141b24dcf839e0c9c348889f1d2905460a88dce9f670f341e580349f631c9439180349f5f1c7c39080349f5b1d8c3ad824b05492186430881a9f570db453e4fa9891a3cf27d3c2b7064231a2636c28918d93e9615b832117d911ee23d84ed096610aa204c40908f10aa61028203048e0aa27d1c2b706423c2a7d0cc47010a3e7e00f81b095b70c64007878d15b602ba536c319001e29b27cec247054d3e6e26d84549f3315747a185449e6b182c79a4f978a22250a71ac4bd0fba38d420183ff02320d0c012824506ce0d8c63c8137058e17240784e35897a092c01281131c6a0d9413282c5054e1b8c1134f9586820ffc200829d023200927c9c6c90d8a06741124c118e223042230cae508c13e461948abe979f14445e787849f1f01ec1714bed839e1e0417f43d78bea16c47c787b307ae1e244a4890317da2b321ebc3d715993e3e2d885f512ae256c56b89030f122b341ed861c8af7169c2bd4e4f87460e840124dbd8b261644072848500490f861c188ad12ae31fc1f08a2716e208dc72781031b793e363ba86cd121236ea59ac69916693e2e1ce8caa8cd7192c33586409f13391c0e3800c9d5f2d9c7578f878f861f042f088829c1f0e943b982e10f862c241278e0e9f0b1f7468f4f8383560b827c0c7c50f823abe376888288d725045548e331d5e11ac7bfc707086511ae1e08df908d6208c7094eaf9c6625045548df90fa22b4c3018823143e3abc709421f843e00d27bec7550c893dee1b4814101e13de61e780349eef0e4c1c880249eeb1f1c7b9c39f1ee30e740124f6f8eea29843638a3d04a212c437c4f6d873a315272ac7df1ca9348e3428d230d113dae1e282fa9ed31f3c5698b6c9d0f08f47434f67842e0d8a7b2c71b0e3a00d27b1c23d07193d861b483631beb05046fa4f5f957a27a27aec6e30d913d6e2e885cd00493d6603f8117023222ec3bc85449eaf09340da4f5591061f0c7a9c24f05cd3d463fd8a3305620dfa7a7c24d023e0ec27a6c251049e0ba27a5c07b066a297a7a4c7851292240c4a08aa90bea14442d88bab194618745ef8da50fa2049c13185789e8f28ac363489f8f020bfc344889f0d093d160898f0c996705246594f438bae176c0124f418586001c53483250092248279fc5cd0b2d3cf636586c504e2089279dc26f04493ce64418cac9ca339443e04d1d8fba347260ac77d1829304e1a087e718253cde0058489044d3cd624280250b96037c2c94f338efa1a4c3424f3188aa3cbe004809c9e1b04fc7864f2d822a05d2795c1490282164a794c0e506d12ffe0b98648825f15ec2ba812f17fd3c9e0a2805897e31d8c3ae84ef0d9e2fc2706c4d91c19025604a800c9e4b08fc1524f2383962d7a790c1c904053c7e0eb86849e3b1c2c4d04f1b91621f443e6857504c6133c5b64f1986560bea78bc48b091a115278ac4af09213c4e28888e90f5d3c462cc8591022603ba787c01f0bd93c3602880ee825704ac4e885a713bd24360ab890d16f93c2e0e582fa9e13046c1da4f07865e3c161b5819503b13c0e36786c51299227e0a28a588e5309d401a47278706227a052c2c9014900660ed80188c03144c300406185920182345c10f00491a1e34586868bd31c9c01987288bcb179401085e890db144c436489f8716227a052c1db014918061578600830b0b240c24659857e19621bfc30706fd33ae32f8cea9cc3198c7304d51846235426ddc26d1b75385e0c88e169a2301446884f01931e073c5024eff872a) (ReplayFast.packedGroup 6 0x4c85886190c12003489bc2b9035600d410e81c505320d8c16e81fea26b16c44eb5133806a407c67682670ec14336075860b0b29407e80f8034a01b39840064ffd8d8a2d64396461f99fa3ff202ac055207210f480690cd0d26410c6c5843b004212e461180230d261df4899853f0f3e187a5c7cb8f13f144ce291854500f239bc897d0f3156d43368068055087a148c866843b1b16008401184b9224e1e542c885970c323374308800700ae00cc38d912e99b300cc66c461f85ca3af430f50cda01a015421e8d8b0876008401184b9219944c67ee81eca19b148c89387950b22165c30c8cdb19ba184400390cd00ad44be11286c8a24f148c86185448f2f1dcc3cb9127049a0b8a896c185133944ae0eb82faa01b015421e855b1c86403429191299b16430a893c7730f2e0b92892c52321863efc61b9123806240ca5fdcb591a862fea879d0f3013944863cd83310cd5447e2b08a7ea23b0adc1928b3b0ef6064c49050cfa19e281a88dc2e705c20cf40424c238ef2165c30c8c22a23317bc0f6480990121eca88bc7b320fa264c5b889a8a1bf41f486f8992a22b026401a51019bc6440c8808baf135d444e3278915164535663c08dd50ef5219e016865310cd08261048d58a2232f646cf87cc816f0bec05b8302a21f1574737510d82060f92884c595221203ba6a9ca0d13de354c4eb510b8bde29ee3e687d114f642b2884c52b0b2129ee38590f488cf1e1453d8466a20f1b4439c51058a564372881c9b7030a268a880c9b5030a268287fc051001943f66f189aea1f7378c87cc9b5135e30c44d950f7937626bc2d889aaa1eb26cc1dc89c4a1e7051c09f8594a1df182c8778594a18b1bec84ad0c5176e4252878c60b16d2430409b87430e8a191a877c1370c8d43b60868c22a1d7365c0fe8402a1d301f42a24d438916350a149c2150526094a094c48b0251439e1dc90e58bea26ba6cfcd9f13913b8e15b8ee2876709241d950e3891618242c850e186a204b406d50dd806a437400642378e7608dc39b421186aa0d4c12d8210a1bf0e0c4d44ab382222aca86ec7790ee2074418150db96f2275286cc77919da40ba6ffc11b1bfd435e0348b38a1ab0ffc201833f18f140968128986a1a700d4675800ca1a301240064055a17a0152867c5b113d9431e19982e496b31b1413886ca80ab431c02a8b590d2d433636480330449432e0d4819e96d700bc3964b599972196c5ac8d8b087642c43628f3f0e4a050c01a4b598cb632e45ac843f16d6008c3658619043e3cf2863d0bd218d41160e582fb06060cb482250c780aa40e4837843d209e3efc0a1843b0d2e00847868c23045142ae0d782e09d03413c7df90b70a89015681c80551d0242ac863843b004212b421e90b10b2e430c30c87c7155a33740288c23216a313a863c7750a463ae45b58cd69d0342f48378e80a07b362c30c4e81a07a015481c90c70876008401184ad2162165c66e8051000e3a0479e50c986f20d52825c663043e1b1a81ed06f00aa431c21d8021004612b421e90b10b2e430c30c8cdd000e3d9436482250a8a00cc14c904b2079430606f80e921820092863cbdb00a943165d589c0a187164485b859697b7362c34d871917b543066c9800ca17f2de4503405580aa42f6291843ca1772f644e250b985f600340e88034a16f050c81950b584521a6c190908703e60be2114c7810ef619d41814055a16201548069039087600840118228a1671c8414d90168453182461b860b0bde42cc34d859719ba00d40038299039608a45a48278a1671e042cb8f0d184600d40eb830280ab42c481c85ef1b1610ec21e80211e7e3374786805521661a447f350b38d361e041818675129e410a67eccfd136142c66c5843b09721642857c9bb07722732856c9b50772271a855c5cf16b140362e28b5898071f3c37fcc030e061bfc5004c0394061c2c5044bfda01a2ff460150a98a52429620f8eeaa0e70cdc17150718c1213b2775c2bf1dd541b6137826904a531be1e782bf18dd40e6838841f083641cc81c906d1eb6427c85290a7876e3ff2852d07320e2428e294841f21430afc738509f84361b2a84ec5f513dd426e01a8f6509161b22832c2b920c9426680c821b0d8e1b2c245872ca12f13ac3085095975626ba833c52920cd424e3bd860f21230af4006506780121234833508f8b960092846c51113b9300e4d18c031341422e17382e106460212844c11d023e0b9a843c3211675403680689a2a10b308c2cc5007856e401a841c9ab030a265a54aca95179142061918b3a9987086401a86631985414e15b9052a0ff05140a0800d0586016283ec37906e6265283dc059001941e64d8886f138541de72782e2a0e73ba481c84b920da148c6c59073087541d60e7868ca0e700248335071a07241be25c843aa0d327f45a0902120d1419e8338598a0db40e4835c4b9088141a655487af13fd419e089814101dd419672e82e69ab329cc3634ad595aa3562662c52b198a00d2831c141001a14ac2c95055948e41542c85061806a138c73bc52b1ced143e28784eca0bf26cc38189b6a0bb393c173505b856e3a2c17f5059938a334c4e450578fe21d8434b50558836003278ecf1d133d414e18f8920a07340e41db8a9d209d41463f3846ca09f148c826cd8b0b21412e31386290ec1412667f89b0a08f)) (q (ReplayFast.packedGroup 6 0x12e473a90a086bb0d74769d06b04513a063bc85850e69360627e89d096971414838435d825208a42e28b4b0ba2148c1ae80550012106c20f859901de00c47fe913086bb08a42e28b4b207244c47ad835d043628ba6b5c45719af13b401a4b4b969604a411484b90d2a39d46c585c50ba2148c81c85991dd63c3455b9042985b419415c824121692d2e5a5869686bb3d6c1ae87770cc61cd45c7c0ed00190d7684f858706b92d2e11485c51eb62e3c5a59151083e106c50c909f21892e3e11485c51eb6148c09490391696106c20f85990d3645441508a2f19ae090c86a4b4ba0de08a23cbc2a11eee094a2bfcb8f13d514ee7bb8366887f26bc4d58939136504f63ee8b50825308a425c8441169608a429d843f0afe15047ad8797185a1df43498129214a44748804129969608a47ad8797087e107c81c8a19145e04a437d821b048608fc308813d19b74254201879b07f930b65a582291eb614ec2f78cdb185a07b2677d02313ed1e5e114858320721e5a616c2290b022864364821b00a92d2e11484b90b8a11023cbc35d00a914ee114843f097211042e28f5b0a8214ec34a8e750d1e15fc2f78b4b1dd6410c3cb8c2d14f52d2e11484b9088217147ad8e750876160481c8a19145e04a466b86fb0e8e086c1218611027a24de2019094887f08a425c8441087e08a42cd85cf169610fc11485cf126e17142e884b92072409c87586912086393c6cb8ed319dd2d2e2f790211fae2dcc6c04937a07208a42c18f5b057e1cd221fc43f1696286221fc2292072015425c843f0b063d6c1aec35d227a1cd21aec2c5042e0daa114c229001214a420d841f1ad60d7449b85909b072adc8804d53866243ca52fc55b1ef90d763e387c10b2e18643c7835d1c4524de85490bd0452106c20f8d431ad6354c52f841b0a5200bc49b4d5394be00bc01986110a52156c7404a5f8bde455c52f9147001600242168fe320421104880802100460adc0d8908b06da1ec44ab88d91b06354a760c77f1d81297e8ab841b0a52002452f514989d61caa52fc5970c32430c7408cdd1c461e7c00f914914be410a8abc6092297182c01a5059a0b2271a89ad13513dd45263499130a28f1a4c0f6512786c609941ff510b8536100a85ecd6b207208a400485290836107c6a190a9217a1a3c88550bd8fce42f4220802119ba165a85ed1270f3e165c5598cdc926f24dc2cb50a9845242a46b550a399fa37c26b5cd6b0452106c81ac5290b213df67be86429ad708a420d85290012428c6b585970c3240d26b5c229083614a42cb90a30c3240e46b590bd21d717bc82450bd801233740868e230d3a42f43f690eaa17b182401a8297217935ae81c8229214614a420d8619083e350c2cb80091c4633740869147003e1064885869122921fc46b580330c21452630480350e4238a63c08e28a28f45246cbcd97228e1a4418f9042a2931fac3048403053600d28a3c69b22670a8c85ec32707f93dc63e384391ee142d672e83629b03360450550a38452106c20f8d432146409a826cc0513f1409e2f78fe69ad700d41528d6a9ecf14a48504d6b89ba13ac3b04d438a5218646a18b59006908a685e90b11ece41346b590bd00aa17bc6318e770b2e0d7411487c10fb200347f681eca04727ec265cb1713d508a602a90bd1ad63d9c8268c630b2e0d748a38fed0bde07b4826903900aa08a485e8d6b1ece451c631859706ba039430c8e770d2a10ec21e802309660ed40db87e7099613ac81383f31dd61dbc0cc82fa89971f9c899876f0996020c81185449ecf41346b590bd00aa40e485a905522920b147b350b598c645141628363033a3baa826d0bd209a40e402a915b22ad3bee46f914a9ad7015477d8d6b0bde42f48ac843b095a42d42cb515b9cc2163433b4c258eee163461251599df6015481c8c7b22af10ec2569144a2ab1ddc1814c7b858a31ea8a9c35f0d9519de16286769ad742f46b585909df73bec8a8c9fd229f1e148a6c947122a40028a5cb790ece19c28a4c5910b2612b40728024a28f318c8a2ce770019450e075836a97b71a445ed5141858e1dea77dd0bd1df6015489fc65b214144f6163800c9df742f402a843d1f7e03b400687810cbe3bea89dc4e709d61a32897c2c50cbe407c0e98034a18f085c0cf4ff9858a0032737c7eb198131f648d86b0905b0e0c648467784460daa114c05520720ae421e8229097215047ad8e5d18fa4192114c43d0a46015415c82290cee14fc3cf87951b160b943bd8e770326003233bc229087a148c73790390a8a362c03c912e8453015476d843d0a4608a429f8d8b087642c473b8023096620b4863800d0a46186476d82b90cbe1dec2b486770c2200cc89c8ff903563b927fccff90d3944e615c838f1ffd431e15c869b218e44de0d5800ca18f1a6c2f782e5218e07f45a49056a16b0d7c5a486c8905b10f4291822900aa14fc6c58e77057240e488790f3216908a602a843d0a46151403c82290b864282114c43d0a46151403c800d00aa10f429190391db639bc2a2808100f208a489c84ad0b223cfc63c80130d3618642598697057206ac89b84eb21e644ec41682e103fa415a89dc69b071e0b7482b81f505f144e615c8e5d004a0d8c10b800c845310f4291854500f239bc02a82b9207244e46c590f3045144e6291854500f239bc34b8d8b0d36) (q (ReplayFast.packedGroup 6 0x1a6c2238f5b1dc20d761ae8d8b104232ba44bcf771b651d2e4fe80e30c6f27dc4e98785127e237c24b428d87060c2c5b883bd11ee00b4081828c8b7b141c8c440e381c627f2268c6fb176d111e37391928353086c74281a881c71a6c0ed856b01c63f944fb8ffb13f21e144a08947123624545c58a831c7e097c26885bd088e04d441388c310ca2e340c381c08413148c2a141fd872e06bc15c82e082df06bc77141659ff627e4889878481c717bc07186cf0e961d343738caf02de27fc4e981650f0a28744f5416f8a463d6c8628591021e362c5b741659fc605ba071c1fd0bde18dc49e81650a463d6c07190c482cb07f44d889ff0d3627dc0ed89d30f0a24fc0b2899d055e181428888b30c9a08243e5916282cb07f431b893d0bde1a6c0b28fdc81c71644242802501be038c49b800c82cb01548c18fe3004a059444b800c926f198c7f08937006924f600586611f51225e295889682cb05943a1874502df1904323816f0acd05963318fe1057606ac82581651efa159c03d8ee4926f1c7482546bd8fd62a6a31bc05503fa1a7c2f7869b0e6208ac4ff89b10c6e27ac2fb878512822aa470386bd126e26746008edf0b6a384249bc9b1004608ac49b859b0b6a404477c8a72926f06bc87846bd936227fc7ed8937127918de4d8822b0d3e1cc482b89d30f0a25045548637133a300476f8e370b72384231bd05713620a7c31b81330d7a270c8d08bb71b26003231bc59b17a241e43f58637153543c65e88ee2a0af148c01185c5152e04cc87890331c5924de66d81330d360a7c01181af233614ac2c9859101d2122c7b28cc50a12085449b9056a337003433182190576466a0d4c00d0352086412946bd835e0a7c00f802306661fac72786bd233e0a4c1748cc5010946860d7852b0b26012c843463782d618dc7b29016a33f0cfc0b984068d7b1fac0b58a9a83fb17bc0fe86e7195e03943c28941155227fc36787af0f62166c1b686bca33303947f186bd0f2f045c32341fd8d3617bc02a878503fa26743cb8fdca32f1214730479792822aa44ff8a8d23061e5c7f18025148e36f4072919900191e5e546821b233e1e5c2cd8a470b26438c00680eb232d1e5e5b887b313860db43cb8e85035200320fec5ef03fa3f728cfc7790eea1b1c36586fb0b1e1f3c832c3b706d53c9e16390651e4e00d28cecf29090a1b2a546c661091a3f84546841a9e530ae47948024a3331dd48cc519b838e432a8ccc2230cee3a7c36351978cc62a3401a41fd80aa07f48c1c507230507f68cb81fb03fa397a8c9c397053e464a8cbc2b91cba464c0128fe301ca04cc5238369232b088c0065193843606bc129519196aa272a67bc663058a33da8c7c2c720c946364ab83e11b0f0eec6c3444b8e26112a808cb69026645ac5b790c12021462e7b986e30f8d3f566d98f8b1fa9461644187c69c0716ec7014db386ca0d8c072918483cf36cc3e7825704be079a8c4c6e500aa460a485c6611215461e72782b7078a39b41b19185843600928c1c6e5090a46062e384be9d6b252c408894115520e1c75a87b2a2ff28fc6de517d8b921f7c75c4e8f890a12fa141c2831d1d45ee25287ae9c6f0e2c71b5179824e188276ec2411db9361e7528d86a2ef16ec57087b2a2eb04dc0868174a2e7022c54f517194062e2c504516f8fd60c7c28387590a0a393c7d983fea2db3ecc17e4961862a0c5c4b05113a226251a8b5c07916dd45a6018860b1875459e2fa89c0a2cb16ec2dc881686972aa448d834b192131b61b98c6ca0df025c006466d8ca219b226ac4d509a224bc4898a82841325045548ad706f23b7c3678208902726cc4db88131369234e291808120dd225e071859288c7201c46984628413225c1048350a2c711344a389150f9e2c8c33983bf0782219a8b0c379055e0d42058c127016113fe187831912c5118e2318465093a13fa35ac5230b8a443a1a5c37b06fa0d2c35a8d36a2bf0db4049515d876e406a35ecdbd0b2a1de435e8368a2b70e441228362989724c4625515992361aba8a3c3b7180544f67bb8fb5857e3ed2880cf5b119943167ad8b68990f321c5b850bd88560032830d061148d42d62818760a1530e7451f4f7987a23de284ec7d11fe238fc84e4e85858e3a12847c2bf06d1422e7308223033e122c36382750e5941be7ad8548a0d314a42c9859101ca1204012506581da291c39a83650b323d6c7f1811f095e17b27c7c3351f1d30262888c089b271bec6c950398ef20daa546c71d1519321680c8c849fc7171c8474fe189161c6c3624fd7878e442a6d0c3891b4113c63e887cd04c6166c7ad87b30c3a08ac2784ee18a863b842a44f0f8e6a3d6a769c82310f60a3a6cbc7150cd9305e3858c169b07121c01a4cdb80463c3a5edcfe1180928be5eb836904de089a50cc3e1141908a612683b482530cdc490405586ba015411484b9088217442918d8b025216647698f0d0876002407781370b8a3d6c81c8bdb143228bc37d8243047e336a5edc68f0d26360a49bce4f04a5106e294803501d6166202ac22900aa173c835405586ba04a411484b920723b4c02a80090a52106c2cc811301de009409b8d97143228bc5ed86fb048608fc22085c50fda24da6cbc4b90a52106c2cc8113001203bc09b859b0882171483486912086428c7278d969da73b4c291835d0452) (ReplayFast.packedGroup 6 0x4c74786351f8e101c2029011079a0bcc0e380350ef603bc3324b3da25a26c24d3c42f204227fc3d7895913f627ac62589f88d7f1c0c50846398e0627ea0fcc03116d503a605191bd0b360d2c217877f065e269c8e08fe30b9632dc59e8dd50ef61934331800d03f20224074848b0b0e1afc3618059013600d40e5829104f20edc4ff89b1222e255c4ce82af11922a0480440e99e8a166417e82ff01d2072c1e941f9865e1dfc04b8d290ac20bfc31c81f9019532de3ba87790a5614a400681c70432432a4d3c0a3237a0cbc3bf859b069646ec7f185cb0fd20a743d28d290c6218d40098e8f01123f1c2028407167a0edc1e682512022115c01a8cc303720bcc17b8cb7001a1dec02c86fb0c9a033c3378911150e22544d389b1163626724d3c9a712f1470e25e86f8a38346dc4ff4b3d921603bc22c434b81460d2c2178b3d0de2015481190b18a4617142ad8542967b0adc192877f0a46183c4438cd5216200348b58079167a3d6a71ec4d90956142a669c64f19a62444554891b192238f435851bfa1a224821a5c9ff085e46fc7f289b113f627e47fd900112222b141a587cea37f46ec21789fb014646f48df90338e0640ca8dfc7e906761dfc15b8d291d1e183c3bd8661001a3cd48039077035e01d40124f358042008c24285c71e6a44228dec42f0d3146ee4ff842f236f27ec4e989eb1fb63f7449c4f7d93f6297e4fc8baf13d5155e3bf8887064a2cd48db442f93ee27fc0518557085e297c29186951efa26c28d9c523110d3df66f188878efe46c2217c0a30aae46cc34a89d31362261c28891bb133a0abc1bc888712de3df44e18cfd060e0f8446c88851192369c1678d8f0ca210ba443c8871a0134a62b08d28a3771f9434a91b98efe2bac19291b10ac246de2958529236e3bc27bec32b0d2a00540b98561019603347be80970b96021a8dbce47236b063c00651b1864a46c28d9c9b113d63f6c7ee918911c22cac55489011852130a8d8c60f056e44743bd8d310cc243422abc9f70aae27e47ee8c04a14f187c7f28ffb1fba39ea30fc9d123622eaa2abc5570c3d40ce67e87ce9a4f26f44d591b1176d155e05190a714be155c4fb4a5f8a46171454b855b14be40cc2a2455786561dfc7f2844d1ff62c8c48889171196274c28888e71a4e155a8d8c70b13ad3d162c88f450b3146be2728490a35b31943e340ef8062002424380ef0b3146ae1268111004946a627484e521793cd67f18f350b211bf632786fc9213122c48451a7891624d28d2c9b123470dcc4e151a1866606ac1745077866641da8c9c29d07f9413e8279192a33b008425e9108934f27745bf89a6a31f14ac8c7519b8b26191c09b8034a06704dc8195197895e16628c9cb6920662dba7f0ccaf1fc13c3e2c18f0ea3230024248518b96de248417281ad1eb546264fb849713a5400e4d9900316f1460e4e18e91136145f60b88646a2c741f43d84d438cc212346a151138d8e1ddc1b548d3803e234a878c77305c5242e294890aa1ab173c29187c50f820e6c44184bb0962430c5b7423386ea08cc61950c7947a1f12860c5450412415e6d78fbea097086c7425045828e1842808c24d049207fa568cad315a13ea64e2830b133d1cb6272872c9df3174c51f81af200d327e0728c9f1e513b963e3903f00f628aa76bc3cb20893a3e294852b1f1137f6111819e8147028c34b4db38cc6067a6c9c30b12c535a608a811705c532c601f806e994b1b948cb4bdb8362064c0c8919c971b1f7c5dc4b07858a431a546c2c506d124de13287608f2f1d343cb8b00907f0edc3eb474b84de0d9234dc2af116518de1c88f771fc632c22c0c21306c513c62e78b671d721f045808c3502220d767df8b6e851b1bbc1d387c883533ddc1e384028303001c04240bf97a64502051c0a3017e06045058a05035226e43858bb7232106a605f8181141628145ed8e55014506068a780bf81460a3405f818109e206a20c0c69b017e0a340518181035326e45ec919083031b8c54681a9147e45fc523877506ba003205fc28d014602fc0c084f18dc60154278918b0042008c2428e8f1cee39843a2800d0cc23f3a278ca3f0b02160c1ce821b213e1ddc1b440bf851a028c05f8636830326c45ec818086bb1f0411187430d8d06a614f86e3151a0e740d4428d814645f47ee418196aa270a071c36f06160f7a05fc6e300aa148c2e78b690b221f1c09987c116de12143a1868b21820e7481940a381c63f9c05189fc81530b0476b40a38e96148c071869b0e6215ac4fb89ff014627ac3c28941127e252456b8aa9112a237c4818c290fa22c1c58e84f1015226c44628d37109e0dec3d886cf046201547708b7918be26743b58041219102a64ff80e30d361cc43a580a313d61e1449f87d1076e27dc3e687150df625045548949120613c458e8b071296204446f8adf15ae148c29781db0ad60d7449b899d017e2de44e1828d0ed60e0c1858ca5144d028e4fb8615089a317c3c2808b1282251c49f8adf117e245446f8a630fa22c1c5bc89050e2a0edc09884630ece1dac28e881d104e19c43ff883f0372060402180a301520be4168832113391d566b48992817f148c1518755041215a419f8f7707fa02fc5b7428d851a37f44118a1d8262317a146c28d13811d5637284851e7e12fc364835f0eaa435249bc74b0a46)))) (q (q (ReplayFast.packedGroup 6 0x17bc88880e90bde1f9473391b914f51afe5a880e88b6716cc4fe443f94de10fa2d9c76d16aa27dc2d98b35110e03a42f791b70d7d221e3f380e917a218442368e670aca33a444390a697a32f440744887910e1dd47f04bd18292051c55b4b359a3a349c59a45b381d217bc4c985b315e6268a156c2ad1e3116ce6f186950b652d564d880e90bde33fa5a8c5ef0ea929be5438aa917a2239a4a1cfa3110d1db610889fc887f238424b421196a208444a189b10c12182c2f790eb13ee10fc3b489d314de0b240438013059227fc4b78379092e238456f8d010eda261a537caf313f5250e4fb89b1055e2d442f7894313a5021e3f48b2902e60d0c2b08695002a03340658097006a021c14d83cb1bfd1db634a863d868218f4609418b9386062c4b7421196a20844851843f136217bc4ff8fdb23120de464445b38fce0d041518cbd0c220524645443f9a3a3f92108cb510bde08444f689d513661444157843f1a3223243b688ff12ae203c2d98a6f219e130c5034a6f9a3a2d545008baf140510fe4d985ef217508465a8821114de17bc630843f1a3a43e2630cc610bde41f2630ca6f0bde31ca537c9b1059224a63f38e671bc508465a885ef042224a457989b692532d4410885ef222108464d88b51042217bc1648de30d2a24a46308a7a887f26dc87b843e84231eac1648a6f0bde35f428882111a7d35f62f78d7ca0fb0abc4a1c511089a250a5a8c0e913f91e5e3cb8b508b6701ac2d98534a0cf01ac29a48198e222062709cdf91c2540ee3cf903aa0c71dfc88e4ff9858e3fe27a5c61500c11efe3df8c8299d30e8c7a54a39858a28e22bdc5130af52ef63c08bbc87330e64674504f8fbe3f046298f808c7b1fac31e4c9f993e0092793c0ed1e4d40f600f9198a0770cac89046378fd618da818c3c7224d28be15c8a2e9edf04fc8184e3584463dba3dfc7bf1c693d560118f549e97007c7a54a39844628e2725c5b31c951c5e15c871680330b2400c4c2d804630b22a0c541224940ce0a49062a04714a4882501f858a407a386c64f0e193fde3c0912a9f8f0abc8644f3fa0ce04ca79bc2bb1fed2ef632f8bbc9cdb0c9c7e34e1d8a463cfa6b3c30f1c3933a615b8e6c99a7198c674428d8fc20a32104c5cf041132de3ba90d8934f0c7c81d48e989ce1152382c0331e6d19be09b90ec869709446b341bf9466205c50f81bf0fed084615785b111d230020dfc705037e19ba077c03b042103a61a589a701d203bc68e87db0b92383c5dc87c1189e28ac088811716d72dac2ca40ef934e0d2c0748d1d13f6132c07740e9934e03a41a587dd0dfe32dc4d98bb7138932de1a580e90fb6269c3ee86ff204632dc5db8cd2a04728247f78c04a0233be42c9500389621bd27abc0b91a613b5e5d789d6997727044e385f5180a2712074c34b01d213643bf8d4b0f460cbc87d44d98b92383c5dc87c104a21e5c62784d9075d2ff61a18564934f0d2c07487d917fa269a630c7d917fb3ae42e48ed6934f0d2c5aa89a70fb22ff42e48bb90f82313c58081170222191c2828c3a97fb0d2c3ec80e90efe1e8c1828d151cce269c630859b0ba6175451f8b010f860db4124875d19761cbc5fe802f04ee09d404e8303055a378c4d5899311b6259276bc5d30baa28fc58087c3049237366e6876498c31f6463087710aca1e825e8cbd11dad2e7e28e8b9e96b315845ac4f458fca352a53bc77f0ac229da5acc3450f5129be4d790f7222e17d44ab8b2b200505ee5ac8e170d950486090813b02f50d2e4ff80e914de0d2c69dc7e914f12ca63f485611a750d2e594834b13ed352e3bf83250f452ca6594832b13622ca4192907d13a6270c499899d055e33f46a5463d85460814103818f1eae06d4203824f0c792ca653780e90fca2ca2537c9f714de3d14804cff30d7f1afc3e64f4594de46da6a5c30900d2352c1f04f359df20b8c17283b123553c4e126802494df29bc8514e47856e14ac2948e47236a311a537c32b0efe03a45374ef98096043c0424ed7855a1dac526ca4d05c5396e25e84b50ec92ff602b8bfc99871e94062856497fb002429591af0b31136608881171876165426c864696d7191c245850a8f2f2ee42e48d991522294c25b90ef221103a605180e90f2e0cbc6618b6b171b1cc46774b6b81461e5c34a89fa8f2f03a405186990fb22dac5c685c90f2e1f025b5d043014603a470789a716d62ff4077c9c501de26ca707c7db0b922ee43e08883096212dc877919c9a4f1f7477c8b0899a72c5c4d74bfd81462ff419d80e9134e408c661c7db0b9234a47478c60996f2c5c4e04c4ba02a442259ac9a7027a1f7419b8d99074a2c247078a3f166a01361278f4d009a0b825fec0a301d2269c34c4b6b856e0c9409e87dd161212f472d824f147d269e3ec8fc1147e3e02026c04d010903a607489f685e7100420383cb054d03a6074842f0146408c29185c5216240f482740ef8772406a074c42f01d227fc4d389b081d346ec07782f301d232dc7f149a7a0421bfc4fc8cd313f503a68dd80ef05e63cd422080e885e704cc051842f1baa4704179834ba06627ea179c32f0efe1fa46948e8f1e6a164c871850b233600bc76b40ef885e0d2c59e40e981d2166c4d3842f20423f941a580a3167a03bc69389ff13622ff41578f1281df0cbc3bf85cb1fc61fa414e8d2908da) (ReplayFast.packedGroup 6 0x5d41b4895f0b0e16145a58eeb084a115a397c2e5033a39545359157076a1f948c78c850e8a1cbc35f8fe31d021dfc15f8d291dd60274181819903b13216172819d14d6455c64246bf8d7e15843204cbd994e295c005803508ae2d2a649d03d195d32161728e55231e1f943bf82bf1a52221c5e08035013a141418186bf0ec207641a58196876b067417287e51a9606741728e5514d632143f28887076a0edc01a850514e63eb21dac887057e1dfc3f2918f013a0c0c65e81d9006a03940cb8505175a0ed41248764990b067417287e51a512f06152823f04920d8a397c0311f461cba535c19d05ca1f94733476d8bd240e42c946bf8c8e45d40ba8593022e324a2f4ca47043a084c834800c84232f04811419d85ca1e0c0ce80e9842203a435f86090c161db44ce45838fd220bc1e2832b0c561014336826700690676172819d0c1217a42c18fe3057e3de439a45e9833a17bc0f682bf0efe0b940ce860916a23de42f48c250cc645122f4c2e5033a182415f8eeb08e22d442c58f50833b0b9469f85e9204227fc853877f05ca06743f48a6b0d3229e2535c2e5033a29ac1a08e8f157e34442c94a6b8fd22ca42b08a6b0d3128e600982068bd306741728d3f0bd232143b787710ee6164c0758a388bd3171c7f18f7720963f341e483c7006a3f843ba86630bd13f861db8a73234d3f367f1904b18f63a042f44c8585ca06743f48a47026600341e2832b14f202a434c419d8efe067251cca470b22438c6de85e9006a28e4642824d211534b67f18dbc8bd30034330848d0266171c2208935121646a422c419d85ca34fc4ff8fcd201a17a4810819d0a5214ac00691470a5634b42c785851fc134b615f836b043a065465e8d2d0cd93f8629484570a561dd437f82bf0b2a039483e907109de1404012821706c60db4126902d160e255c4ac81b9122624c439b9170833b40348a38eeb201a02fc1728d3f057e27fc854800d033a06641b583031fc219b2854d02108521644853c59b0f5e42664ab89132001403615f82e51a7e2d4484c87750a560034111900d076e3de4245909b94e61b32806c52b001a0b9433b8c7b01ca163c8068bad1d820c940e38e470d3229da84cc2bf16a2339400680ed231e16642458f78a0fb1de485c90dd1fc30cc46884f519ef23d427e6c2e51a7e221a7d1cd2701d6463c7a8c6770019349e01780311a4d221e075802f057e0f4465e836b0e6a463c1b280991fc641a4879800d110e06548b48ec100420ed269fc7db0b922ee469f8eff073e3dcc25b8a530c8e1904866856102e92f4e490877b17a63e82794c06905a5187e14d83cb0c3d3c66010801f0df131de1a087e718ed1efe3ee87bf1dfd0a6614c81cb04091d2e3a583689e2b1d943ad826b05493c2e7ed87b299cb0b146724f078fb2399a74eca6915de2ada6ffc5991e2a164a652c2bf079e3c2a64fc7c7097e3dca630c24d036d2f6e12781b6975b09441da494389761102393cdff213d187e20283ff022e05da2d9c7710f45132626487b285cb27dc393861f0f0616cc15f877f05ca0f1419582fd011619b40dc87271fca250a520c7e714f1250e288844d115124be31c8baa912f3e543df472785ca34744e989ff0f0616cc4f583d506921dfc1e282bf06562afc44b808b092616c42fa8dc511c22cac554890118522e6c3d9861d17562b347b1812704c61c9a172c2e50fab27ac38ecffb17550d6637f87d485cb1e0c2d9892f05ca0d6415c866304461c747e6871b006a03ac1b48ca51cb90d664978c610ede1dd48d88c61125e0b9433087750ede1e0c2d9800d06b20f3c4a1435994823d9419d8661057200d4830848b175a3fd47de834b21a21b241ac8ab6975b290401a80ed0eea122c2cc84dd1eca1a5419d866105722eb474282e30d7643443af81ef14d12eb6520803501da122c2cc84dd20c23d9434a834b21361d7c1ac81ef1d8129061e8809b156d1ed62888a408e3b1c741108fcc85cb1e0c2d9892f05ca1dd433086630aae27fc8db89f68aaf0e6c2ab904b0019155e51f8edb0dd2327a172c7830b6624bc15c8c611d3a1fcc5d6908b0aae274c36787830b660ae47fa833b06da0b9402d89eb0f6a27fa5d6c7830b6624bc63089eb044606ac0d68bdb1e5212c45d68a609d3b088c00382b90736399479b836901ca28ac88d909917b531863c185b3125e0ae43bf847118c137fe2c383669b4740bc7754d7d88623d42609c735044d19b63bf82bf05f5113e227866c8f6f2aa43db492f982633ba0a9c1530c390f7649789010c421f541ee873a978b1dfc15f8bc49a7f1f0485487c29a4f123420d4cff99b6470a609c7830b66304c644c7d91ca6174c2ea8f7316021f0a609c7830b663224609899b159a2eac1db8f1d0efe0afc2458cff1cee03b4665836499ff122c38d8b5114c20032644c7830b6632243088cd90286051c0a48cbc80b30b1c65987351e12016265ec77f057e0bf4783830299170bf4181832f03b132263c185b31826266c5668bab076e1bec78e877f057e463c67b8c6196a20032609c9ff13863f747ed8b7112ae2cac8c44bd18fa21f341db86fb19ed2d5667b800c96a3198474e4b35805e03ac2c98599095e332c66d85ed06d2047479388870922002c1134887891a46523b6c3370fd21dfc41782b71f660bec3158da300691afe4d886bf01d2)) (q (ReplayFast.packedGroup 6 0x2260ce800b010e1154044841b225e00bc3958bbc88370674005808708aa02241628007031e374c11488aa833b40bc4434089810e1df40448007001611544af8087042602242d98d3f0eda06721fdc4550d0506767d18744811340bc043841b042634fc1fd8d2d0a1602244788a47209600d41a58dd8811334b400f808714aa34fc0178d27033a0034793813b058e02243c785610c91106e1098d3f010e1df481783fb083614348c788f1801a123401a87251269106e043877d205e349c8a0800c8427021c20d8c8904261dd432f865b0b8603b452387290b32336c019847d16b11ca607688f1148d084e043841b0d1e1df43948b0b010e106c394800b04260edc22a868f0efa29ca5c2c02119911ca6043841b0d1e1df481787290e3e16f4341859908a62e3a394c41b1912084c043877d0d1e14341e480eb076e1ca42cc82c7001a1084539ca730d052d662f68227023e3a1220dc41b010e196c5358212966b122c59a4b558f9e1f442fa8dbe8837368c20d80870e4e3df459ac72314c129ae1db8a599b361f3a478d19717651db607582c5076e088c1b48a731c691ca60438a55166917a61e483c70069143635f8aef14b21a1220dcf79042508a613b872a8427084c644918f010e1a3c3be85c304521c7c274868308a607540064229810e1a3c52080870d1e1df4114800b058a2d8401a80eb06d6065477a42299912463c043868f0efa143400685290bd208a4210841b0b321c8407286850bda099c25e84b50ebd17a62c8859301d61afc210800c8a1b463c2f48caf001a03948178a988453322466d80870d1e1df43448683001a1c843948529044e03ac52a8ccb06cd084e043821311e2463c535850d04521db2511c453144529ae2e1808694ab0ae452d48f18f7e18f63ee88248a1b021c31e850d11e23df2393c4e509c22ef233dc7dd1dfd16ce1628fec8427021c10987770cba197c00680ed231e291c39a8a3e842716cc043821304533df465c872719fd084e2d98087148e23c452a8ff9001a10f433d86f1045229ac7cd84e1097e39741094229810e16cc47886f114aa10f4523800d1ff229ac7cd84e1097e16540728025042e0d8c1148b0783aa2c1a535ca51010d295601980310a52360c2c8467b810e16cc5238ff9001a29ac27085950cf60e6c109cf37042519ee5a586930cf629543e2879b0cd92d2e3be8b0b83aa13a2535c5b3148e021c7fc8a51001929561ce835f1d8529463be81d5177a23ec17d84e51aa523c6523872302662d522d9c0870b66463c2e1876d8b66143467f918f010e1db44788f6708a923c60438f670efa3fe4006877b11e2161452a872a8edb021c2f4cfa30b1f376401a450d8a1a115421090348a1b14342d98a510de2463c0438f67010e1df47fc800d087a1dec478872b0eda17a465b80e50b1e0d8c25f8f1294a3463c043877d1f4604cc52847458e8a33da528c45512bf434c3a2c725006916ce04385b30cb618f42e98bb30b8518f60438a470b8516ce31e85b3010d074e34281d3032a450c01a463d810e1df43a28a470c7a143444387790a52115421e800d11e21cac3b685e9196e163c64f8e6517b523c63be8dd321a606548a148ab8efa07545de88fb05f61cac1988d34910f428404347278ba63dcc51f85d51456086c39347458e8a1de47ea86e9090a1f1c8a985948e8b1dec8bf8a510dd61f1a397c32f199d18f6043863d0cb6170c5d985d3148d18f604385b30c791bde4e98fdd10a518f6349877d148e18f429485910b26108407586bf8d121ca4341463d88aa23c400645bd89ca138434144e98d0a13a434445b3947e3a048504587806a160e1978ca487f7008c2e38dbc87df3d9465786c8876b193c358419d8c163e8a074cfe309220fea05fc2c71615021e172878301d20b940ce87e5017e021c15c838f066e0b8c1e2838f145210040b98ef8810f02fc1e2808683271414304876305420fbc7f18646810f06741728e55017e064c019802f010e0ed21fdc21d06be40bc2cb43b58efe0cac2c18abf231e027214ac7e505423f8c323859107f616ca0c9c19d05ca02fc3f281930efe0afc1958d29157e0bec6888f0483271f9434a863d16b2004a05fc19d05ca1f945358193017d084e15c8bd706c603940768edd223502fe1da819d05ca1f9405f827104ee09d435f40bf84263ba410983b5006611640ce82e50fca02fc3138d390b7a409a05fc213076a00cc22c819d05ca39543f282950b7a00bc0198e550fca1dfc15f8d29042202fc668830304da099c1b1836b0b0e1d822dec2210b7a1d14220911301da1cba14ac7630eb6099414a874511561bdc5d684b109760d8c74287770ef20b1485e47458dca32bc22080e51d1a1cba35fc77f057e34a41818d1106d5084e1da83cf076a00cc22c819d05ca39548c7821320561cbc0ce82e51caa463c1da802f00661f943bf82bf1a5227fc04e902306063bac13681d10cca10a41b1859106da166c84c87b2842700bc3f286bf1fc6084c14a876106962fba397ccf7121600322c3c0e517590ed6535819d05ca1f941da819385720b943bf8d2923720c947238ef11dd6064c5e943b5876a1bec5c2872e876b0b940ce8a6b22ae0ed41728e550fca0afc6948887006a14143a28761054a092400f823f0b0d1d162828e55110e1f9469482bf192622ac65e8bad0b0f) (q (ReplayFast.packedGroup 6 0xc947428ecd00261a3c3be82b70b36388c5388fa709b22fb414c83b7028a170c1e990611a2d3a161928b93056e1a3c3be859b1c4629c44f48e851dea3a3426c8bed1cbe01442e14ef58eea14a48178e8f83aa348a746c9e900b20adc192877d161a418c05c82ff156e3a340eb814107a53a363be89e900b20adc192859b05fe2adc0eb8c4d0b253a167118325172627a402c82b70d1e1df42cd8a711e6a391c72f8e810d1e388c2cd877d064a0adc5c989e900b229c479a8e470b2502fe4908049017d3a0615b832519b231347608ab703aa46fc0048cd09cbf2fb42c9859709c6411271ac7750a5214ac00681c91a45388e3478f449c2711547cd80331c25385667c89fe9c271c7c7d64c718a2231c210bc21716ad37fe01982a482c302640b0807b018937e639a8f0906c9374e2ec88f0826f045c09b81789b7b1ebc3d9849b01f63d8a6d1d0ab0049168e3e286eb18a5054e2d181529b07274c4f0859d13d527a609589e913ea16744ee4d818f861f041ce8c529aa70ac436f865711cd352e1a58f869a7f1df434987a29a73196c69ac69309b10aa660a81cf17da1a4c05e82a89a5b02e476082f1124133fe2de849099d71ddc3bc842a99bb0f3417c4cdb80e20032665c4bd0bcd32de2888cb70a6933260d582bb074a3f6265ec1cd052e081265cc1ef0d1132de095859d13d1324e7278d25004932360d581c70405322618882b300ba0b42642c4df09d61922636c081067a157c7ac80cc98571f6c3e187c10bba220a5c9c77d1725307e15c82e31cbe0204127802498271dcc3bb907497fb31b44c349458dce25143ae4bdb8dae1b6440d4bd392fe0c644b3489d8db622725e2c15b07c52ece3498bc296c3422488d4b59884211525aac0eb1bfd24f666d91c312792d2e6fc91651c252d2606d835495cb197c49047378482089a36ac2870daa1ce2140c7390e6e2b941404a51856e02645284b358cbe07242744371850228cc1b883de89bb14a42108f10898b196c34984dc814316c44a0893f12922b5c54388df120630a45df88531b22186c30e84c5024a02842bc4b199b022762423c7c5108e1f02585c9ed092e2742583c14115db166427084211bfd29ce8c288831ea51276251849d0c3529ae62787c694a30c8c17e44f78aba13da512cb2313ed257e00a80c492130d7c52b87c691e70a7c103824f0ebd0ece20083b30809211e632884680af015c71191ad19b923c641d87c4915719745118034910f059c60f4839870638523c7cf7706c51db60ab896e8ec71084633475b8cba1dea148c2c11fd909e633a82fe842b085414882788e8b362c3648d8b1ce61b32394ce7300a91afe41c82088c5f148c2e790d50f8a20e4720854889bb1c9461544d9839e0cbc44f8c68852b1f6c26c41938b7a108435f40e99286015205fcfa11241022639286cc80b3021c04480590cba197c32d80bf01d6052431640bf810e02fc3478a4101d202fc64480870d1e016432d865f0cba1ddc044861119b2003427384dd09d603b483086870a16336c0e782a518de0d2c3af40e9810e02fc34780590cba0224304915708aa1c840eb8686817f021c02c865b0cbe19743bb80bf078a0cac7fb800d01da142a05fc0bf00b21ddc043865b0b8603b432f808919b2142c1db8b54817f021c02c81930cea1a4c32d865d0eee022430485c301da00d43a580ed006a3d0414a83cf170a02fc39a80e8852b1f6c2e48f730353294c73b4193811206a4512808700b2196c32f865d0eee02240c98033001a03b4535850a8353021c02c865b0cbe1974044860908aa064e0c98aef04521a1a0c9c193006a1a1c006826d017d064e8a48271017e003202cc08700b2064c0d480890c160a52316c02f001a0b1c28542958fce1a3c3be8aed17fa1e8a0d4c059010e064c34787e70efa022410e8611043a452c390829b16ae323431781a883a708fc1134059811217bc043877d03261a3c10e8059058a2d8401a81491692074a02cc0870efa02240c9868f043a32248178a550c5a1c6420d8fcf01ca0a543058059001a123430c8ccb057e32ca14ac50d052a00d2316c087032640bc52a8c89011218b4017860b01d6016400687290842186466d8ccb044e2a2a394c0870112064c3be868f0bde2e42316c77d0d1e087401a86110e42085c3f282130ec5087627384eb0d05064e0c98089010e1df477587790a52162c6d1821d005e05241b58677032a1cac479421d8efa00d410e836b04ee189e22a8cea80b3051c0a480588b0b40a43d9450b98260daa14ac72504421b3405f8b18842f09ac13386848427189c31687a0833b09b4138868483270224043877d22763bac0ea902e8113021c1098d3f01121dd432e865f0cb6067434787e5042e0a54006871f0326463a10bc7e50efa1a3c3d1865b0cbe19743ba8217052b1ca400642178fca1a3c69f8033001a1c7c282918f1f5a0bac1768bc4833b084c69f80870112196c32f865d001a29ac8c740898426021c3be8089033a1a3c3f2871f0a0a16f43b1875b04963f8c32386410b2a158414a9174833b021c10980891b46221c10b850b033a1c9c2ca80e514d6075416280070cda294426d903a842f0b147f18585042e0da41268b068a17368c0438b4b0111067659a848b0e4624248178fe30b21022604380890d1e067400584551775106e10d86e70d8d) (ReplayFast.packedGroup 6 0xccc0fd82e10ef233ac84941fb82ce196c1998c1d03f632e214bc65b06660ba4878888702ce0a5c7d88e8e852f221c0b38173066602d478c8c9309623d348e191a11cf61b3c14b803308a6139c15b800d198a37bc4fe89e916e627fa14bd1a1066643c401a8d95052e13143f683fe910f0ccc05a8f19192612c41748f4d21e2196c44381fb03de13a473b4e8f8d0607cc3464d958cb633240448034910f0ccc1fe91a1110e0b8a664cf3b04de0f2401a4887876e196c15c8f3b213502d64d380b50fc60ccc6ca8e8f1cf601ec0388cc91da107d60e681f5110e00d2768c2b70f023e9c3bd83b7205e345a05ac3331b2a3a3c1d282b7039e3e947d389a71dc602d444f81fb080d3a3e3bb865d0cbe336c5964d959f4a3e9c4d380491b29238e32d80350326238a746c2bb21213a0e3ee8aa29cf70adc72b84bb097a3a0c1998e7b001606ac32f8ee71f1239c2100c69105460802741c0790a4e152273dc2b71cae12ec258800d0cba149421584531cef3ecc7d34e57866633cc7278da29c9b250455487af1ebd382625d854881bf037c2cb4df58f02073c348818c90ab158467a464593b6169c4f3425d8ace1912106c7e3152210020c6c65b04b90016251835306a203f40c680050ffe2de440d820d10a9360632d8ce69a5b08fc1534cad883e002c01184bb1e7914de03f85158aba29c2205c7fb0a2a102c29b4c17916225425f0c5910c323a0a5b0c7cd04c61f42561c68f0d26061219fc33f15852b2e2fe8e7a924f17f460b45df8f8a177c65648a786de062c4e947938d9228ec3b084290a0a123a32cc4bb0a85155e6fa87db04da346c32c426d84da002400380590a463a145238e7722d6155c631465984da001c15c839b1582012c6168dee84db37d43ec87db1b020ae41cd826d00b20c9417082e31df20da45eb8edd076e19640e78793157a278a3c9ccfb17c22af44f2457b864a0b8a136c79316c23b6c565826d1bea3b6c3ec88a70dea12ec1048d2d124e1e6c2bd48a794561ba40408ed084db37d43ec87dd114e360415c839b0f3a1e641708c1f0026064476e86e9044e09b41024acb9bea1e4c5b08edb0fb21f6c15c839b1cca0da41db81411c120b8c60f8e4d0dd212c425d85230b2208242f78cd90c221e643c8914909ce2b2c0068c6706b1382615c836902821e7434585250a463934717854a8d17150c2a284bb0d151e4e5b08edb1bea0ae41cd8023003e091460f8d530f3a1e4c29182091cea1dea5b0cd8105720e6c7428f6116c231541208eec96c32d840c882411c1202146f74df587361f1472b8df51d0b173c02c4e5787361f0c3e284bd0572001c7048cad004a1c5c0258f549c13007c08e8dee9beb0e6c3e187c5097a0ae47b0824518aa00945b0811d032237ba6c0c2b907360cf472b82e105c6016403d80711aa609040128d810f8612f43e24d8185720e6c19e82e300f60b8472b805900e2354c12080250efe064400687db19f63b742c182270cc228ac77284830d8a1bec6c0883f17ad36066fa8a5101e1354e15c839b1aa5249e15c839b05c20b8c4938edd0102354e7bd8e649a5b0ae41cd833b1e6e42ac1718c1f00f20204374871701e200bc0a082271cc92d764588b5c9a1323fc4678b5c997f348c211868898b70eac3e14b938b722c3636b87ae893b127429945a3801e118a02ec05d1b01104628c85fd1a12154c208847883870c2c1f0405d947a168a023c2af0a32035c047805d0386011c4444a718bb21512492c01f04363d1a352c7e1197d146e28d865511cd192619d82988c830adc19b8ec1153e075405f41758c82192408c81748af71dfc586403d95522a1c2898d070f5e14cc11e8105094a205c402801d106e249454385130a66129446784310dbe29c4036803d0076239c352857a94e32a1c29984a51bc2354c3fb4003800600ec2bd81e114ab133423c48d38bfa2bca422c55b1c85210600f85ea8cfb0c9414c43fb80b233ea14cce231c120a644f58acd076e0adc55b8c691a590a6614c8e091c46159214cc2991d9a004c347877d0f46388c15b8fa709b2073c5f683b70eea196c32e82051a221d2434388e915da345a14cce090d1e1df45c982991c4629c41fd8cfb0cfa27044fa89df0a322f644d7884111c22aa446787b30aee2af41b680cf076e2f5a420c519056e249c3be8d7b0aa6022c2218ab717760f4400689210cba14940c9853f085519f63be868f14e2270c3be868f14e2388c14c8ecd07f633ec33e876d0c3919f615b8901108a2cac3e883b71d822adc0ea808b124235ec02d8e8c87f73824766868f1c460fec33e871f0e4221040058035056e249c490853d18b5210649385c1124e1df4747800c8cfb148c493867d001a0aec7f6467d8a461df432e8c670832114c469867d0c223c1415c90848cfb249c15b8c5b0a7a462a1fdc9270d1e1df433e87630b8216f41fd467d9d9a1a3c3be8e2314e21bec6c58523056e462c84a86590cfa295214cc325056e3a1414c89270b862104782c52314b5316e8799015156d21061928e850532249c2e1868f0efa3b345c982b71c4629c467d8841113e0754006852514b521063be82b7064a3b0455b81d5001a022c490805b18b6210446f87cd0ab21bec2218c6698b73a3478285a112f2264462d89cc9e0b27044c28c5b12d93a364b589bf1306316e1898c5a8533)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38a45ac8088808f3c7460c4005851a001402389d2800b26c414689d304222784002868f13ee001434a868f042e11b43ec85fd1bc6176475c8fe51ff63062278c44d11362de2236c7d91d5d0ab62b2846c852b0bf417d8cd1000e0762146c4f1065600143ec82950f861f046f5828c852b1bb43a78a9115b90a36108852f09e20a3419587d908da001467d860d0aca0a543b280bb01323b9401a82ad0e8e1bb43a78a91080d0ab63ec84f106563b94002868f0efe1a543df8401080a2a443ac874f14a63e4c2768fe50886115c00581d9055a3e5a3b2c29509e20cac3bf852f0422001434786950fb21d943e08d490e8e12d4687829b206d1d9627887d908da14bc2b28b0102da00143a784f106561dfc2978695002a1f646618c35080d1d1e278852f04221f643e187c11a920fa461e429589e21f6423680050a5e15941088cfb0d1e0cac3bf86950df61d1c3b28295107e343a14ac0bb05291d9613b82751dca02ec17c45dd806a02641e68d0e89e313c429785570fb233f42ee8d291be117763ec8aeb209e1592278c21113c20014347852f04221a543ec84f11caa394c67d859b133a261c4e189f7231227ac22688e111ca2b346ef8e4b0f6a2a1c56f88bf07760ef40318bc908c235f450f44f1800a1a3c10b86950fb217f42788d29208513c64fb852f16f2238456f899d1362270c15788a68553278c28989d4851b008c00f85e705190a5641f8404842f0844109c51913c10846002868f0fb213c404340478fb226fc5b340058fb21dfc3d18331042e1f643bf87a3060a17743e2836d1f020aa43b28b010752394c1088c71133a27844e989b1015a24cc4e182af008e229c3fe88db110210c444988df000a1a6a108c7650fb21dfc3d085650bba0aa472986e3052a021c1089157042609a45ab42178fb20aa458085dd0f8a0ea47298cfc84231f643bf8d150eca0aa458085dd0f8a044472986ed0dc60a54305808722ae084c3048211042e165c32e84908ecb1f643bf87a105522c042ee87c50752394c278855b19fa345a318cfaf168600d22eec2a90dc61bbc3bf87d91a2a1e8462a8b5b0ac9026e04d800c87e70cec17142a98efe1f643e087c3023e1e84154802504921d943188dcc85531f643d1811f0046396c2ee85e1096a0fcc78a82a918820eba50bc693142d3bf60b987eb080d187e017861e953312f41a58a989ddb0afc1fe8eed047e0d8a776c2bf054e09941b14ee585363f120c4c65311ce06243384e459d8239145344e718cb639c2665c3a50fc61f22615c7c519961f0a2efce510bbe0d2c6154d498f8235243e14ad595aa1e32768c07b1d330c8c171407580ea0032747c5f303d92a8e3f48aa29d1704541794af788aa3e6c57b4e8189ce051c01a48f3839e1a446348bed028a227c7d785c30cbe1a1c04b8f9b002623cc0da82029c9b0cb47dc4e3b8016197c6914dbf8fb634a26cac7db0f8134be3be8d2e9a8f0ae41b44d1b8eea342636384e50d95338636386cd0962123a637c3831d312e561938abe939f0f3c67049bf9ee61f642f08e5292d30c94723855720c63a04808490d806200cc1e94795942e2fb21acc55b0ac21e543cc833b056e0d6474581f312190d66349855b0f320adc04387950d2a0cec55b82ff076e07cc7fa88830bba0d62486c693010e1a5419d905b1d8206bc1db8c5306b3394405683588bcb240447f88d91552385477e8d0687f731bc1b242a980b217941fd87bd0fb22e542ab859b19f631c41548d1b121a26f44e889cf1a1225a2486ccfb137e243415f8d471c0a34e46df490d9c0a2af41db890d0e5e367a486c90d12ea0cbc667870312e1346e6388963133626644ca8d0982ae187415f8d0899d70edc66742a980b231c42f283fb0f7a1f645ca859b0efe0afc2c182a919d601642f283fb0fb227ea154c345055133ae67d8af313da278c6848ad899731bec70243fb80b2179478389eb07f61df43498d3f0f420d142b243fb99720fec2cd893993f624e44fb49bf933226fc4ef890d12d532e665c8cc5865e34fa65cc3fb163227442cd89d500b2273c30d8901165617c265bc9d10be6273a60dc4fd18352e5602c85e5072a320c3ee84bd1a363e52585ccfb0fad225e7bb87dd112d2a661b2915b0226009203bc07700192a361ca8362948b04cc523800c8cd319a46c84a2d965623646388b0b196e436a4dcc9d1139e2c6477b49438efe0adc1928d31005e05140ec8ec0921735a40bb48878a2633e42998da700ce017c51648138a522a62340c22315190f2638a83bf0f9d0b663f5917c852f204c4dc41fb849e06c20fac7791c7502d61f58fa680e30ccc14b8071016a003415d8f82816b07d414b805b1cf602d44a1865b084610841e4824f05b2470c3408a450efa1b340fd86192186088445541fb93fe07ec4e946818cb61a043bd43c986662e520fdc9fd0f0a25045438cf913c107d614b80711cf602d44a1865b066607d4391888716e61a340e4800d091233ac17041f5852e01c473d80b51286196c19986cf03f6221c5b986830d1a1a4c0e681c9001a07d401a890b076e0f244ff8cb913b2276c4e789ab08d61e1265cc9ff13fa1e147268c1d8b4e27825b9c77305c1221e12781ab1d1e1be40068771096210aa0fdc29700e239ec4a1865b06661bec35b8725006a07ec3b88773085644dc17041fb8cb6) (ReplayFast.packedGroup 6 0xcec09e87f282cf1ddc61385c2827b2d8c1f88fa681db2eac4f540b58092021602b80ba81071a4c19780b480af157c1a28c148093015c0248345010e1a4c02c8083027a03b457d83d3010904f63498033039a3ccc343865d08a9020e02b8049010e016404187211f5e03b61a28693039e11b404c8e4d0f2a3134583408380ae01241a280870d26013469f8a770fe5015e02480ed010e1a4c59480570eee170c04b8fb680af021c3be869300b2073c02b84e90c221a4c3be81cf01061a2426e8d2281db021c3be8c76816b14e405a8b628093012404380bb8d261df4009832f039e14e45b18e3b016b091c0da40858eee31a2041c6930586136202bcafb006200bc39540518aca0ab2024c087009201442b283dc80a30cec04383dd0efa1a4c5e186490c5218cc0098e351e4200342c884810105012619d808707ba1df43498bc300b2013429582bd009218a431987e91e6a164a024c08700a2001c15e80571bde01247d24057809a021c324877d0d262f0c05a87f280a30cec04383dd0efa1a4c5e1864900b201340d78051057a3fd41248a3880a306bc00f8023188e02140418c93184618cc3f9404d80a202ec02685d30b9228fc09e87dd1522092c0748337009a17243ee8057010e209407640e9880e0ffc09d8df6817701342e98a3f00ae021c3be833100a204f43ee8a8f152241ac122824f0496101c1ff80bb02ce03a40cf8779079611c41608209915600320cfc77b0a5214ac00681d5033d03a63bb819280a301342e4805700b2428a026c00500ae021c3be8059009a01443ed85610f4a2cdc1a1884680a3013402b80870efa0164198820905220144074801508e21dec3a78693039e30540068a1709d210845f0420980ae01341988005010e1df402c87750ef214a4295800d03aa0bfc17d809904121c9c486913b0fba3664625420988aa08a48694051809a015c043877d00b20a44074877b056e0142074c3310efa1ddc32e85c3012e0bf417f90330cea09cc6a783d280a3015c043804d06621df402c847100a2353c3d187a701d2164410e8be081d31df4002826f010501460028057010e0a443be8471001a1dec026833100b203a451180510f321f144238a910752294c6114051a01641142c9866f1edd013602b8087009a082413687db058e0024746805087bb1df454240518a5600240038059064a0f7405f80511cbd0f7655b8a6920662c12163c26d0fb6015c04380590aca410c156c32f182909e60e7868684df12c4535426d800a015c043877d009a082402c8847176614ac3e087c504a2400c861906284130134295800500ae021c3be8059027a1f7463287c51522294c2cb8c231e1a1dec0c9c77d065609e453c404d800a015c043877d00b201342e18193027a1f744128c650f8a2c246118c610ef614a400682ad0ef614a43cb91570c1233b43134193800a015c04385c3009a016410488470fb6064c63287c7022216542cb852919b200348a4826f2085064e02b8059000a082442387db010e170c0269043000a015c043869300b2308c3be877b032640bc59a81c90e563cca104c04d000a015c043877d00b20b5c0428c23041209b416342d7804231948c242c7801a14a43ad420980ae013402c90f30412383c304860b1d39082602b8969010d064e0178cd9221101360028057010e1df402c804d0f8e04f40c98083004212046278085001a3a34104826d86762852104c00500ae021c3be8193010601346ca87c700b204f44b48c4e832701343e0879b00ae021c3498d9503264614240800d1d1a391c7f6404d800a015c043877d0962020c34986f518ca09443e287db0f3601340c9c05701db0164821408381061d8c2e08cfe8107139439591af005e170c0c940578b9e148c076805717c6430c16387c7096208242af800505ae36bc136808285af001402b80ed0b9e0b1c3e3852317c6430c25886f5049e2e9a163c0570412157c2e7852301da2f8c8618c390f221f7400287bb058e45ac8c282d709021dec00681991c890b1e2e78523218636bc0418c4f04db23348c8405781da30e42a08d5b0f22173c7df8523000a362c30c859100ae173c29180ed0a82356c6c5859118721f6c30c86110fba24347df855f1a221e443ce87991a660872076c5cf000a06a433d87db01da27244e38baf138103b60d487db01da27bc2918005058e0f742e18eea81db06a43ed826d0b9e148c00280ed0eca18bc3cc8791058e3fbc0418be31f7e362c07587590b211d96076800503521f6c2918fef0eca16cc0f647658b9e148c2af85431ab601cc852800c8c5f173c29190c081db06a43ed826d0b9e0014317855f01da2f8c04182c78b9e001c1634083810639048d640ed835218bc3c887990fb6173c29180051f7e03b40758d8b0b2217bc3acccd90c22452427381ed0b66319c006462f8b9e148c00285430c5e362c88c85908e531ca43d3462f8b9e148c2a185b31cf241521eeca091402353437f85f51a260f72163c52301da0b1c52388cd19b21844795850a83533a1402c86bf0f8a157c7b981a90c5d1d3e1a28d3e8e8f1c2411b412b82562bf2268cc170aed11b63bc87751a6905460a885a91486210a154c6dd070a293a146c4d1132509be0e48f32842f27144b889e3140627544f682a9042e167446b8c1a842f25c44f189ed1a8a267a108c65b04de)) (q (ReplayFast.packedGroup 6 0x197c3bb8775129a1c7c0e7868709ce1eb404590ff1af621f657689e08f5b073c3c08fa5060626741db8c7e854b253438f87810f56025c18b830b166a36e44b7899d0cba41bc7d2423f854a092411f8bc106d20edc5c7821287bf25045549079094e1eb44a58811138626c45ec83b90c0a3ad41ef827d05c921567d78aef0d0d097628c85a1190e154a09fc7ab027e1e2404b81cf04ba02647268fa5079a2674255c30b138509763d58097060a25344b78013062e3f0c4e1413f8f061e044a6894115521f3c3e683b70bde02b47ee860504ba33f409f87eb02d6261c19f8327039e004c7e1425d857e03ac39a850b152e3f8c47d90cd1876026409c84ab1d3504fe1db89f90dae1b643c1894d19fa26c43f5816b1a6e0df405287b3133a166c18f843f14a2097409f8b688c43188471183f910aa26744e9845f12dd188633e8de28c3f2a1c4434229866208a430f454d815a1f32114c77f129a3b341f38228885f1fac7d78d8d085d11f61958abe88bf261c3d580970a2227e436b86d906f20abc68088db110222142dd8a331d262314105442f9f5e00d414d875c840306ac10043e99fba27ac3c4894915ae240c6148b1d085e36941f4442f9fba129c3e685b707d21c3c4fc43e98f1224fc5b087d11292240c46f8947101a253439882e515e2049c62e81310c42156462f845f13f2270c4fb89b10db22f6c5198ddd10ca21f42a6898685cb27e40b1c6d9146902e63f5850520e21824207847d017104a63f59181081e02e60128fe305b1025e81086cf060a058c21788a9017227f415b81290f0231147d782e5153e3fdc17d808b006a0754837845318ce1e1449f88df1af6278402a809685cb1b3c810842f115204a40b180b9056e1e046228faf1f660b941f483b7060a2af43e889e10bde24cc0b98fdc87d3393c1f490b492670adc45d8ba11be20a842828fe319810b9621783b720421fac6f84129a2a202e6454842f02c60c1481087e705321dfc8288d291a560b94094852d126602e48314933856e09a43bd41298efe0adc7ab81289153261c21783052042267418789fd0fce34bc0b1842f2042261c4ce830f13fa1f9c182877f0452187e04389e118e227e44fb82c3889a0b0a21fc2b722d910be4ff8163060a40844c389c3062a0c1c4fe899d0efe0a647f289f7002a0a5404389d313c231c42d3842f107e33ec21f442fa0420f9e3f287d4852b01fc2af8d2b18da1f944ae4213957a27820b1c98712de0c4c4e1896f130e0c344ce831913fa0c1481086cf07ce084c01183a102c60a52109c98712de0c644fe9021061a1f9c53c83051a5e27dc4ce86cf07ce2adc0458ec103723f9415b877f04250f9e1e583cd006a1f9c69790510efe0adc14a842f174e0f9c8038ef107d2140c29e853f201e12fa217c1b11d7a027453442958efe1f9c14c82b700460e841509007174206b44858d310a4202fa109c94f1266187c1c78295089a10bc10988a8929f1dfc2908ec11d7a3bc2499c98712de0c644fe8ec11d7a2e9a493c7eb1c9e10041ff817105420092472c8e5027e001a472d0ff027e0022471c76f1a65235e44f82fa917b2aa471b48b78f0a2aac71b48ab8d220a8c734875f0fd63832301c6031d89229e0b987eb067d136609887d081071a4c26c8a7705820adc04143f98ab633d21eec65b07b905e62ad8aa481931a3c5204057864a0adc02b855f1a5601fc15e88bd002a03241268c6d17f2026401283f902f21f6c1d8489b864a0adc3be81d511350a4615b877d05221dec32e800c91370bec5348897828a0272307c60f0019224e2af8ece90870f74099848d043a22da41fc561166d1ff61f08ac517ea361a3eccd651a96394223cc55f0f4d020e0098082805305cc19484048007144c2bb85750006036401484788f7f1e244a08aa90b7245ec54a47b59d4a2e4c40b8d870f5330443e747a38e120eec3e747978bf2049c30e414f8bf2053a01eca87007a33e23c8c08b1aa91d96159806305a11d8e32e865f21a11d6e0ea875980f21dea3a7cd8f15a1011e023899e82a3019c0a8472b8016238a04bd02f012d1bd63c180a4833f067c05146f1861231ba316c0e70c591a2615b8ed08c931c646c04633912e19ea317c5231c8d149e15f89ce81e3347402640798a4a03c2006c07900190386070800c81cf039c006407380e60032027c04f001903c6293800c8097012c006405380a6003201bc0370019002600480f0800f001c078409d800e0272313c98912e2280c59389c48b8725e456d89908b83144c2d284351815150664a8ba48a57169429a452991a627b2286c7cd2222417a086c117021a1a0227ac8d313f513764f289e30e7a277a238c94f19aa0032210c6430f3a191a1f8c45908550826203820908010f763c084711c0200321a2c035043e02221a1c5111d250cee08e8c550b9e01e41208d5284d31dbc3bb82ff033234c2104c2691f3902865b080a0812f026404b8208858f23846da42c38c9e249a15ec07f210109ce54489e484df35941ce8a3d18aa1f02136c08b1af508a62af87a4839b2c0c16641b5829214320cfc0b50d3104f605a86950092156c3f287a900920d1419d88452162171482b40b5816a012402686f1027a01548589130827b0cbc09e80b5226104f6024855b09e902d6024804d0efa1a4c02b82ad0ab6004c05a86491786) (q (ReplayFast.packedGroup 6 0x26c2219cac905f50fa650183e913c910be2ad8a7e87d3146427842918522418a1f1c77f057e2d441f143e7a02600321f1c5230efe3bac7008a45171e149c2cb88cd006a40cc612405d8fb60172141c05b05050b967d98ff700690a0e1b68282859b0b343a585930b2e138c01a42cd81d629220e2c033038a407a153c3891bae1aaa152c6031046304421942959b5e37e2077c06f000203ba141c2b70af5098656d8b3114d9097632f877a84af13cc380844908e617ec26b42298b5a206a0f5c0091ff1079e52d892103ea013c7cf8e6283cb169c43741e382d6100420283a1054d06f632d82bf1dd6376403c8e6104461c9c7bc80351f9623ea0ddc52114821a3c3ea41658abe1dfc1988d2b20a23b343d387e50d2a005414a816502c632ea0b2cf1d1b95058e0329099144d02e628c85ff0122155201ec5a700790196015806513fa059405c4151864622ea058c0210a0e12e4335406580ca07944f5406581622674192877f0172113403289c300563f94222894d0f561f9441f8e6715d625bc4c380970ab6003c4e9808718e23bc44f081a102a2058c2fd85ff05ca06f443441638b4e00ac7f280b9092e13c44fc88e103761b6430f40b1816225340f18e66816302e403289c3129a1cc44c380b1037a058c4b789f903ca11345418e3f122e0ef44608ddf0b450796015871c83c700ac1f3894c82c700ac11440b18056078c058822912dd02c601587ab012e261c05c844d1fca19c448c8871122e23044248911155201944e18445129a1cc40078899016207ac26389f904fa058c2d185b716e1078e01587ab012e261c05c844d1fca19c448b88cb12222b7c554806513860e0c22284f1120a1dac28e82cd059e31240838b70827f1f9c695406580ca413405c406580ca27f4015813f010e02b209fc06513fa17d429089ea825328743e840c98b5a328205cc02b13ed01968a7802b929a1b3c3d5813f03c608fc04b80c913fa1e2c1f4802b127e048c30388df085e1f4475483b70262144428c855913a6278422185c500aa02e401a8e2907be1d8c5b7402b80561eac367894d027e078c11f8097130e0f54222878b07d2250449f894915be237c4248129133a01940f382e5071607945c085ef1932228c3e841e78f0611243028ad3008602941e1883d114101963c589491092251c45f8445001e0194172844915c61192032c38b00ca2e040818b4e82531b3c4a6813f03c608fc4c387ab012e1e2c4a48849128e22fc406893f07d200ac1ea84450e620c7c15282e5002e04a44b7825703423b4c678412983c60c7c15b86cf129a04fc11f87ab012e1e2c49f88df12822a1c1f487eb0f0231140b9842f1dca45bc01a81290bde18243e889e1076e45cc6bd412982e625343f58bff0c8e15742cd89d315c22e02015c7ab0d9e253409f81e3047e025c4c3878104aa03244fe802b0f160fa44a38949101a21245b081e70bde17f40d089e103ca267415b831f04ae25bc6228035085e02e428284e100aa04a212bc00f056e0b8459d836d00b62e0408180b283cb25343f5838b116e2e044e9859b0206041c27b8b4f12dd03260f180c9129900ae01583d5088a25343c583e9128e1fac4068b610bde17f44f081e70476205c4fc8c110f9e0edc69b825704be26c40f5800f12de07940b98636847f1a446dc82a304f2197462c41e38f5611144e1823f130e025c12e89fd0f160fa44a3894b0c2a20344088c5d03c6267421b827d07760f8c75a87cf050609840f5800f146d10de1f4878b127e251c45f82a518ba111421b82e5070e2e02152c8df08920a9444344458dae27e221bc78b127e31744a48849128e22fc4a08aa907d2129c22289e1054a0b947528103020e274c35a8b4d12dd0a96224834315c611944e9800f0d6a25ba0f1c78b127e317446f894115be2aa41f4861516e2129c15283bb088a078c1a18a750ed620e41bf8eb083c71e2c4a08aa916e2129c4a383831296204445f894d0e62208c17288b511a23a946548103102a0f940f18436888b129c28c85ad1d260b92152c94115522dc42538ad70f563ad450c8ad30f9e1c44172425d8f5608fc04b89c3027e1e044a686cf0cfa1a3c4ce825d088a197478f803508be26c41dc8de3055e1f941fc875d13a609ec2888c7f054a22b446486a113f1117e12e894d0d1e04fc3c0823f088a19746338423214111163478455177a1a1c31081d7136200d41e8862c84bb253433e899d0d1e08fc4e1813f0f021b3c260845f177a1a0c63380370c9a1ddc31089b10e42278412e89eb0fca363212ec5fd0a32168412e8b71088a255c59588c91d520ac45b08a208e4300cc4a68059171e0fe428584e7959e27aa22fc94d0cfa2674347823f13861e04221845309ce138470987e513d63f746f1825d1362278477a85990b662e3a11fc13f129a1b3c3488db904f21ddc32e8c5908aa08fc33e832f11e509e6348827887bf1e040eb91551c5104fe09f86fb01d904fe4a6813f0cfa26747d786fb0fca0fe466282a5802a0a9404c8561066205a4065413f929a3ebc390871f0df604fc4fe42a593a625bc22f89b100b2153211fc9c313fa0a944a6871f00661e043c48c5d0f5a36e42748683130e075422983df1baa08fa443cc9713c11eb64e189fd054a1e244a58811127e237c13d80330eee197c32e87ad130e08fc1ef47ad8cba) (ReplayFast.packedGroup 6 0xdda187c775197d0b4e1ca87731dfe2a643e142cb81c2009214ec2450d1508a6118822885171c7c73b415f82be3752118cee7035601e2114c07f1dce06bc7cc421d857e3daa105c2b7074a40120f2c7e71a5d060e3c2859d0a262dda07ecab311c903d632d8fb10d19036e72c828a814f41bc83d40a5804e0b2a031c2b71cd5015619a8efc808b0ccc58f403f853a009201cc77d0cfa1fcc5d94029891a3fe2013c029008a2aa41bc80270f662b7c1648f4b12f6018410e822880532aa41bc80270f662254157834903b600a407e8cfd06a500a65548edf06f21ecc253803f04762254157880510a2036a013c027005208c401f889515520de476f87b30476129c031803922c2060c18781db1c221a9c01f8aa91dbe0de43d984a70476205c15782c903ca239c6f18d6d014d00e601f8aa91dbe0de43d984a7047608c40148063100a223c41b8055013e0f5456f82af014a00e418e82cf11ce14c4658406380aa009c507889515be0de43d582af05920d2407a85b701fa32644f98353060a1fac0b983b7076500a6118889515520de415787b300c6082c2db80fd043a0d4c4c383b7054600a44f5420b95523b7c1bc87b3094e00fc11d8895055e201442882d300c2076c06dc20b061e00040c1835106aa0f0406d430f807e2aa476f823b06f21ecc25386a085a700fc5548edf06f21ecc253823b102e018c1188895055e18543f58173043a00e44738987067e0edc8b08b1b030615c46b688f684632aa476f80650d3e01144b78aa91dbe0de43d984a7007e08ec0138adf055e0c4464d8e1084533264157803f15520de43d98edf094e00e4473823b0c2a2b7c1678531041623da10ec03f15523b7c11d83790f66129c013889515be0abc37a830f16360b3c64c8e11043a14c4118420b807e2aa476f823b06f21ecc253820b045108c62b888f6843b2aa476f8055112a0abc47380a50d4e4582014c7eb005103be04d8034807f2b7c157837905a62aa43d98107186601540778531007e08c410e806e84632aa41bc87b31dbe129c44a82af106220dc42688050462323c1aa83c10ae2036a077cadf06f230cc02a80ef043b0c444fe40ef855e239c5548edf00ca1a7c56f837905a61ecc08384a700c630cc0138055112a27f4708830f0462323c4c38df506aa27dc01d86530ca220044018851106e21e429c8d0700dd018e4fd802795520de476f87b317ea129c01385ad14662b144628abc804f009c2978aa906f21ecc76f84a717ea2b7c164804500c6076c1878de31932029e30a88f680c701140318aa906f21ecc5fa8c91112a029a022c05513f9009e554805501de1cc44ed8b4b10e6213471b821d06f21ecc76f889515be0abc00c8045004e0b4a077c21d15521cc45fa837919221ecc44a80630032029e02280fd1f8e029c0c18c9d10ed01165548edf06f21ecc2538bf5192222541578805103e00e4428886310f2239c0d380a7008a060c870406395520de43d98edf094e2fd4648889515be0abc61982d30622041c402881f10a220dc43c80ef004f14c403188e7004e14e61df83c11aa22d22013d1611636009c6a8421d95520de402a87310f663b7c2538bf51922225456f82af0ad6341c2d68645100a207c40d883710f200641058c3305a60c44077420b95520de43d985ad1dbe129c44a82af04160872053c379055e0d4c7e3825b014d087601c88e683cb2aa41bc8edf0f6616b45ed84a7112a0de415781e50416239a0f2c6570db20792107cc1d13a5079644a8d5f0d4e0792105c5710a3e060c7e341e581a60d5201cc23b10c200e20dac21d036901560f289c300aa1484105405593d62aa41bc87b30b363b7c25386cf194629f410787310416079456f82af00ca1a7c4e189e10fce384411d82d300b62dbc02a8a78804f009c06d420f93d6083c49789f6841f2aa41bc87b30b363b7c367820b13d629f44f0902d0a46350c1ee420b9552082c4e98ce313d5082e4e9820f0416021c56f82c90a721a3c349912c8a730de41578b2912de3ca46808013034214e44c3420f83ca270a105c9e113a62aa41bc8d0683cb2aa45b88a2703ca1cc444a83b9163603f42539161055e323c1bc881f1246205c36f820f04161a9c5cf88c883cb2aa45b8889507722c6c07e8a27094e45841578c8f15be0de4380803b103e206c40b886310f220d4426856f18660c2403781e50a62036c0138d5111cd15be0c181a716e203f4164834903b6440c41680a7004e1c2406d856f0fa51c0616782d3060e060c350c81f0d41020e32d80828daf16b45c046bf8fc6347a1b9c37317011ad67fc83688c5f0adc18f862f1ce11aae15b90048d43218c0d3466ba18e1f0206fd02f023e046c06f848d20f504063c08ff7222a0bf2059c101020a02ca320c0730a8d123e0058663091d18de2e787c68c43093408d80248c3f0edc32045ff93ca17cc4f845fb810e40bc52d45a38bc631541ce82bf043633542708bcd06d2346c331804b0a8d15ee29285450a8601f45158f708507341c1418cf889e71dfc77582bf19aa01e4111848f1a3613ca0f3c325056e226c0f340078282001a247c6c70d96139424744f3970a1382278c6bf010d13867bc8362812302440478a2089af003417144c78eee197c32e800d15c911e632e865f0019119655f8d111f69117e1988478888b2ec44d8443797b2)))) (q (q (ReplayFast.packedGroup 6 0x2fc55b42df9fba27ac166c5b112710a4e30f87ce84ef2bcc4fb426b93c22b644fd424b807603e406c421386fa34da00fce63003e3a2a0d4cecf1c5d05f608a817c80bb27fc125805d13620ee40d4821307aa1f6c00285c904ee01345dc8d95189e28ac088811704d62dac139d02f0cb618243058589068909ae2cb848d07b906a63ed85df000a366c33d405d93fe1f6c0d489e100ba001410c425791a627da125c9ff0fb6092c4e181a9072a03f2125c9ff138603c4125852118e1092e4d889c30a4227fc3ed824b01e2278400281e91b3636fc4ce896f0ade02b44fc89d3055e01a416189f7104a261c007830d0cd2023c12b82d11aae363c135865518921694369846f082609ca12bc8811112222c46f869b101e095c3eb85530cae102c462424b81e227840f48dbf0fb600143bf842f14fe2a8c19b8c7113f20b0c1ac820b13ee092c44d863503f6332a139c5a5086a13e423784a884d717f4157869b1f2e1f5c46a84490a5634da0dac0e706c905de3bf86fb1666366a099c60316c2287a041c1c70d4d012602c80870efe0cbc0248177039e1a4c69f8df51a72196c04184c502661cac3f98147036a376a120c48908f6143a11bc2b71cad08ce4f082199b3638120f5c18f03b105de23683dc826724f409941539d1a3cfc409866f0801053e08888e481b746cc04340a39e5e4342014c5270069006600c8029145602044d3402980320e943e38c5500520904105402980320e9431b86bf00521ddc36386fb1b5100a600c83a50f8e31542f182190d7e2ab47ff8029134e003433086c70d9607e42728177006a0a4c13582df07f900a61d287c70432347c55683ed165a003433086c70d96406439640199f0a1afc5568019072a00a40518019072a00a468f86bf155a036c2f18c550bc21ee410d814f1aee1f3c1db8b111f1614ec0fc81ea829f2ab435f84cb00320e5401487851292240c06d859b18aa08ac0a78c0f13c1053e4f88975140617fc4f282731aba053c2a781530e2a28d206dcaad0d7e00641ca8785128e24c449f88df00523e147ef86cf09ba21846da8a028053148c2e78d6f01ca208401482cc80332ab44fd86bf1f0a2ab4265801907aa218411b40a393e620f450740198996004c7c286bf155a0f542e780a30f8e1b3c4fe8785128e24c406d801910c6268a06dc9b7135e1cf44d940198f0a25044a3893115be27ec00c831112da1cf44b84019803227ac7198af1155e208c43d8ba30466036a11bc9df13c6279c4cc896b135a13f43818b7b00321f344a38a810bf217dc49883bf104608dc39d887b01b5028e68f87bd10d62a441fa83a91f0a2ab429180a3090a38741fb8bfb1e1a09a2430c6bf10c10fde1d383f707ea3aea432ca8913d5218e4cd8dd1174921864fb856b19f62bca265caad13f6027c7c286bf07aa132c4f68a051fe22f9c6e38103158a1f3438481270af1132e35f84ca907b279c57a8a0484e709cc4f8448f9ba2381210cc5e118aa173c10c848e865b1dd42a24247865a41bc17f4205907a209a101c203048e0812426c7c318ca30aa420c3250efe1f9471184e3107e3bc207ec77f06562afc1e280fd1f6920e63838a1e90630afc2ab877f0cb606f43ac86eb03aa088c7614119800a1f7419b83a50496394408c8c2a8cf72edc4d846338cf6320c25e83c50c6520b615c8b14823b04741d682e28f931bb43e443e98bea0fa240dc5ef0b2a33ea271c55b0fca2baa160c2c109c5205600689431e5d200e3bf82b904461d623eac81f12461b8215dc0231081097615d825c8fa706ac84347ad856e05423c1c3391a491df600685448ee7196c3b942918522226c03c47738e461b323aec7b921d228aa390c30f1ab11bf61d28ab88b0341b42c042318ef208c2074cb010f92315415080e88d1b27cc2f785f3178e279a187c78100f2075418745099e2a37346ff850889ab141c25f41dd95aa261a0e0c6630d95061e0c3870309aa1f320c3cbb5030e2cfc48e41878d1a2a0409a882710ca287c38186fd076a1c844ab895912262b5c4988b8b0f0e1ce40c381dd03811c863d887af021208bc24c8a328d1b193c3818cc71cb2096c34691068e3b00cc1938fb316411c460d580448e0339743a54619821223da06fc70101be148c693848d0cc218647ad821b213e0944545470181be002c07586f5805e0afc1e8850a85bb01943d740df81d6037c8628ff907a21cd206fc2dd1ff2148c0a481471e1e037c30c42dd8a463fe40188b5502923c3c30c8491004203ac1b5862d032a3efc65981470a92150c16e8ef301860be216ec2dd05f1037e07583650e6a121433b80df00491a9e1118db28d43375412681ad035e0c8c66d906f21e234c2346cc7d12590b3629182cc8ca3086401244079202101a322cd9b0fad15c628c89988adf27ec00289fe89e326344c188d3131100ae0158bf689c70bfc44b82fa8163150c058843a893729a47608d29112d0bce36684e319c1092e1d282f30496316a132c2651a59101e5b08c291b590f4e289859d17b9092e203824b05e503ee2d08c810f6615d42bb823d093603ec7084277810e156c3ed84f0842324341e98277042114e615b81cf1f4e0c847d2889f0ec60b8a298c2230436039c06e848300490ece01884e086f30e943e14377841e16121a9c2bf1a710d461db8fa6867f0e54352431d8bae) (ReplayFast.packedGroup 6 0x156c77580b10bae176c7a18e75195e086c2a38daf06d60da41e882491eca1e4a065cdc113c102b60b180cb030a26c404e82c90efe1eac05687750a4601e427982231e322eb45e640ad813a058c065818513621dfc15f8cd50f56156c1648ce51dd604b405685ef027a15145638df8815b02742ad80cb030a26c40b1877f057e33546728eeb025a2a5c34c89e1015a113453b813d12de13c42a1842d192e22e424a412d971e02b4096413d9e862b1c39a412d819e2e3c02589e1065a14642cd84d116e1032e04e855b0196058c06b84f513c1035e2e290b1108a148c1f1912881971dfc533409d803e274a033c6030a9e208a024cdb513a900e62de8b58803f00e43bf80d7013a007c3bb80490ac20cf43d380670cc6198432d8cdb0d323ef40f9824680cf00e404e8d9b01ae012419e801f0eee14bc2a68087027a017e32f865d19b62b92024c01f0eee027406b80390a5e012432d865f1b36017c4f08059027a26c406583370fd202fc0c9405f813a007c024865b0431012604e87ab12de14bc04389e1025a24442d38513003e19340a9895711b238546d3853300ce017c4fd814d13ee270c21880490a9e180c0df41538a5e021c4f0812d1222035c19285a7013a007c3bb864d1a0e0b741b686630cc20b8c86889f714d218e45c44049850e0aa200fc77f0072035c02487e9223e0274297814d010e007c4128d9b0525053606b80390a221dfc88f809d13f61fa41ea82c90f5614bc4f080ad041e234c4fb8825029a23bc4ab81e10aea341c55e834d1b7905364f088d91c2a016c44d9052803f1fa4043882500b21dfc53f911f066e053400f820902e218ac0a99073030217ea0a6c3a11c9e0e8c7f1848518461dec1399109005e40540f1401f85d20b8400f8e8c819701944e18bfd13f5012606b8325056e14bc3bf8049076e0bf404580cb13c2016467e40cb9af604b447040498a5e1eac55e89e100b20124297808701ae00e40c58015064a05340f385610195062e04e8a58829b0adc10885fb03aa3b02096c0d7150e2aa4141412b965635ea093c22120c9027604e877f0072035c3f2883f1882388c2978841056e0c940f58a69093602fa04ec02f00661dfc01c80d70fca20fc620852f056e0c9474e809d017d03f63638f250ec1032e0b480990195035e01c877f0f56035c07e87e51cce049c4f085a7133a25bc4c3800f00d20c343008e151362237446c884b12ae02bc5b8808b08fa270a093c0fd00721f9406b852f0efe021c02c868f136234ec09590df00ca458c4ab8885133a0abc0c540fd8a5e03f409380591679049e4f085a70a2603f406b899d025a0f544b7912d015a049a096c52f06ee255c4b788d916f903f606b80390a5e1eac02489e112de26742d380691c2a23644ab8c0116e2341c4d889c306da1fa407e40d78f5614bc01c85611a521f944fd80d700920ab412b89e081af00e469487e50ac220bc53b869901ae2cf2095c65b0e32063431189451b763c5c52e412796fe014446a40d7857e14bc02c89e10b4e144c3d5858512a222c42fe8abd1c0a36142ba8577076e1bec32d8469019e1b141b28f19175902f63bf832b078a03f417e82fb0726239433b852703b101b663d8223000f001c1b4403b99d2339a01cc03913d614bc2d8877f0076290463b868f010e27842f9806d1bc602f2036c9eb0a5e00e401d8a410d1e021c4f085f30efe31dc3f3832b0f5616c415b85e50c3a0534772806d03d62b1c760406d93d614bc01c8a410d1e021c4f085f306561eac5d38b3b06da016c6838a2d12ad00ee4f580d7024e27840958325059217cc2d887d10f9a2d8430186fb00da23fc30e8da507b2209c6838835007501b62f985130b622aa44678a6f0f5e0b742ba864d1d4100ee289895712a2256c46c88b1120614d42bb8be51c9200ec036412b93d6035c09389e10be62f64095899c824f00e429787ab024d035e01c852f0f56035c4f08127810e016433e89b10092378a06bc0390e6227ac2d885130be6049c1a4812d11621f443e68b6115e215d42bb84cf01ae0d3c50f88b30d52105478d86530ff504b64f585b111aa25443d9911706da0adc096412793d617cc28985b11362014415f88d512a21ecc1b68127132a04b61928a4c824f27ac2d889510f5e1ecc11e88fd11aa17cc28988291946369c30e81271a19014645887d100a21f32095c5f30a2616c42978b7112a21f344588b610c0615d42bb84cf143e213c125812a817b14bc4d8805913c2144c1ea87e701fa0db468387cd12a222c43e8805196c215d42bb812d099e228a01cc9eb1fba0b3427380bd0a5e27ac2d88fdd0072014459e877f05be0cac10e86750cf2075455f805913c23bac02984271e0632044ad890304d50b7e4f58fdd0b6200e44fd8b970b0902f629787ab0efe02f43f98bd4817b3f7405e865b1b0902f629780391fba014419580bd03aa1dfc3d385651bc626c415f8f91020241bc2298b90817b19b482140518efe1eac1978c15039e1a4c69f87f305be2d7c17c877709d2014404c80bd197a00d216fc693039e1dfc1db8fb309d2196c32240398efe1eac16f8345176600e47d3869307d614e21a2c52f0f560b7c19282b71fba27ac1a287d10f9a0edc37d8d9b156e3b04080865b03aa17ec83789e10c1a122422984ed09de179477b4345864a0adc3e8889b076e)) (q (ReplayFast.packedGroup 6 0x12d4257853d031a41ec0de832f0f3e1e7478a41bd857e1dfc69882fd1cce1a5475d83610e921b220c6cd110136149c0a7cf6519ad047e02c80ad0f5602ec27986630eea0afc003806d1fba053c4aa818d0abe004c0de85490bd6044c08f8be8837b01643bf82bf19aa01dc86880251a62086c14f86950526081a0c6c05912aa1dfc15f8cd5065e1e7c3ce8dcd0a12092415d821b06d2012c2a4414f80b21dfc15f8cd5087502ee0038caf00b21dfc15f8cd51fba2f443e8875901c20edc35d836a815b016419280bb015a1b9472e8c1e817701643bf82bf19aa01b400387750cc6183c8d883f30c1a115c72e80bb0136161c7b2847f025b140c27640bb857e2adc1ad907a815b016415f877f0ef6200c68d8f79029e2ada036c0590efe01b4195821d03ca075403c913f046501b602c82bf0efe01b434780ad031a196c3ad40ad93c2001c09680ad02ee256c481895100b21dfc036868f08be02ec29783491fba27ac068c5a101a2146402840d18b4203445f2896281a316844c389f90a3203420bbcc810f62266c1c189c080db01b4056c0070f5601643bf867d06f21fcc6958bb30521001e3d589e100b20afc3bf855b0a4202b415683f900da0c942638e050df6366c0de88030eb23c6451d8006815b016429080ad13c22674271825713f504b602c86cf037a0192036c7ab13c2016415f8e051b3606f47388f1900f22eb4036405980b211b206ccc0d13b103465b8830712a21f34458870f025a15dc2ba80d90266034423a81a30ff501660bb80050f5601746cd80591b5105de02c877f02ee108c0fc805913c22b2400287ab00ba18cc2ab80590a9a09c43368331042e27ea138cd7708ee016415f877f037207640198221029e1bcc17e864d06620fa410bc703042d07e63bf8059084605dc0028477057e1bec13881d9084e0c0c336830d06621b043bd805303f23cba213c7ab00ba01641db8b0a84e30f3c13844238a5a38020bbc4230f56017402c800513c233ec0bb8d8313d6186c27e89fa82ef00144808b2b192e1f342218176884711f415f8e71084619ac3d5805d0cb601644f08427092a32e42444495996a30aa244cf73147a294c362442780b22b244f0442380b214b43d5805d000a278415f877f0f3618342118ac905f9108e32d82bf00a6108c2138489013203d47d882f70d8a0404374850e891334447978e05028a1bec1b28a3d0d8911f600284770d3111ee1ce8e2b1d7511de23687ab00ba11dc23d8059000a278467d8451000a27842ce893888f711dc4ea846d0f56017400289d900b232dc579447780b22784564872e88df153c099446d813a27fa228c52913e1001e003836288931dfc00585250eb2107c2a188930a910fd602687ab00ba33ec00281ec86a70d4c41843e187060c2c5c1878912a616dc2da8ad70db20f845198ec707760fd2216c6631db10ea622882b30751108615b88830d12368a20ac3b90c2e2f62209c07f207d102e3e3836d0a2d101e11d894115be30bc3ea43f785661ffa1fac3f50bee287a1fac941155220643e643ed96c23aa474988a2839b2d840e643e5871e0ae417382e3066606c21c0c6d906f6254a144c31f056e0bea106c2630419069e04588fa80d70c2c3c3894b1022250456f8017070230bc03588af0ed60ac41598b3917ba10c408187f707ca217c14481a687d70eac0b743dd928e24543818ac5089a2c8c433867287b3377c008c44d10460044231414f857e13840a7836a8753147447343a386520afc08043998e1a193c2258e3f180a04d4451425b9d52304450f87cd0f9e083612d820c8597088410d8531006a11fc38282ca841b1ac435986550932133470f8476807f1f8c548820d07fe05c401f439385460ccc1ff4379878a0e4a127c7e303d20de437e824f16b50e4e54f839911ca28a21bbc3431d520d3a09cc31f056e3ecc1fe890b027200bc21f82f90f0207aa1b3cb3b050615140c7877105810d6603f82290ef23e641d08782850701e455a8282863b05cc2ae831d17f2393c35e8014869f38cc4118b4a869b31e48994345804e2d0219ec2a31df90416082838c861b0d8c1b5839f11c909c615f827104ea149c1b1814f06050bce400885a85bf16e41858a950f1212943db8940859b1e2449f8e930f7e28d2154c2c51bf90a4e6d7862106d106760ce8226850f0bdc44f428380f21df20e6c9491206064c6d288a282772b5c0c9840681f30a8c1ff8a9b1cd204ec7d740d996e2286c1c181cd14ca0b543b582b10aee15d43e680f9099e0362139c90112ae30a430d87af0f66130c2508f6284d7213c125424792c22f4a107cd1106cd08261c3910c83e7208c1c2881683cf0c646c441e382e60c8c1c783c508021fac77641bf88de16942ba41939292240c3cb418b863e141c2828fb3124d058e3f0837882ab0a8c8cf415387fa1d44200414d82ca021a09ec15517e504b6099883316e2256c4818957110a0e0c06c800105620b3c5f2806e821b2ac43878a0081b32dc44a888b10fa20ef45b083830266209c427851f0aee092c06c40d7852a151406b854681b3132415980d881af12e42f58113149502c62da8b0c815b270c4fb8163013a156c164877f0f5602b43f287a10f4a035c06589b1057e3354058877500f213cc1118caf0e7e1d3417985db021a1082058c77f057e335406b87e51a52) (q (ReplayFast.packedGroup 6 0x27437d889b01760cdc04382b71a721dfc2178921001a021432d860d00f227840028c971af6110c0458241087d02e600f804701761dfc21789ea813b01843e64085810a021e00280611b090216023801f000e017402b862f0175017602e89f680c31dfc05d8047003e10bc7ee405d8efe02ec023801f085e3f74002877f0176011c00f842f15e627c44978005800a02ec023833705321f9c3bf8c41003e036c0dd400593c2146405d801f008e0cdc14c89e10efe10bc00289ff1fba04fc3f38c410e620b241ea805d12e227b42d081bb04e602f434f8b2b058202e40c78f1b174e25447d5405d93c202ec3bf8047003e10bc00289ff1fba1cc46da82c311c22aa446780fb13d5007e05d8047066e001c4d8805d00c2001414c89ff010e007c7ee89e113d231c44e890db00ef23845958aa9119e240420b84c280c302ec023877f08da3a0c03b869300ba03c467d811f00c101de05d804708da0e943ee80f100ba035a030c0bb008e11b407889fb00ba274458b89d50c7a046476b405d813a0172023c007010a017403b801f00c202ec3f48047104a420a042c0470176001c4d880df00c201dc023800713621dfc4ff801f132e276458c89d1004e23fc7ee89b921062b0c5da8ccd1c6a275c2cd865b1085018605d80470d1e34ec03b800513fe007c4cb80470176079405d800700c226c203bc047010a001c0689042808f02ec0238077010e1dfc63b8007136204b409585c51bc504b605d8047010e1dfc03b8c77000e26c42ad8de28257011c0438523000e1514894854280ef01dc6778047010e02ec3bf85730ab61a8a03bc0472262021c05d877f033e05e2023c9e1008e17cc095812d00ee27540028c72825b02ec03b8047000a3e1474789e080ef02ec0238615000e26c44ff8929008e27840968b17000e26c44d1802700ed04b64f080470b42001c4d8899f1406009c47f8ad8808f2784096814f029a267c4d085710bfa193c023414f93c204b44f6845d13dd04b609580bb025a05342908996829b04ac05d814d0a4227520a6c9e1000e26c402e8027058d04b609589e10176001c4d889d1133627b47c2851913fe3f7401388e116f104ae00f805d13d627842f9811f803e09dc2b740df8c7a378a06bc119109901861a0806081a3148405d40cb8eda270a05dc0bb1fba001c824405f8eee017a05ec2b70efe248440a8d308177017400f89d31386001c4d880cb000e156c2918e430b8a44a485840b58cc23cf2056c1910e6d01de47085f080b326f42ce89c0809b12f432c40078efe0afc02c80070a46013466a83e31c0217147ad8b8f13d62b3c39a404d800e016415f804d015a0c941958331016a0a5403b87351eb60d7203bc007009a27fc15f80590efe148c3bd80ad06560cc419280b5052a21147ee807701ca34441818199171e197420f844903b2151c2cd89eb04ce09d43ce879f17e2361205ac0ad064a001c198805901be0edc1e78035016a36bc4228df0816b23342e28df0815b016400382bf0efe148c3bd80ad0efe156c39490b0815b001c7ee82bf00b21dfc291877b015a197c32e8b8f158e0afc7fb850a815b01dc003804d13fe0afc02c877f0a461dec06f82691be20edc33681990cca3cbc22f8165033d01de03b83b700b21dfc1978007015a1e9c2ad82bf01be161c22f8013016a2fb484e40b585ee34441019100815b1a54349819e80ef1dfc2c1832f000e01344ff82bf0e5e02a417e850b016a05346884007800e27fc02c807713c200141a9821880ef001c4ff800500ba016415f83f500ee31548ae8f8a80ef016400389ff0efe0afc05683f519aa1d6403c80bb1ade1f1c03b8e730a9102ee02c80bb000e27fc02e80ad0efe0afc1fa8cd508ae09bc3cc879d0abe004c30680791ee602f46988d11013643442a68527006a152437d847f096613b205ec6330aae00143bf858308f502ee00389ff07ea01643bf80bb065e1e9400389ff00ba02b415f8759017a17843dc8e750b4502f602c877f057e33542c18079000a151486880bc8177001c4ff805d015a016403c86330aae001415f877f03661a6422f83f519aa02ec62a85451b5e434429380bda2ba053a05dc39d0dd6086c1298581055502b602c800713fe001402e80ad06a616cc6cd89070f9902b600389ff000a017467d805080db198c154405197a207b2003c0ad00da016415f877f000e31dc0dd87e70179001e056800713c233ec4f585a10efe0cac55f83c507aa016415f83491b0a146466a805112a21ecc1b68c7b21fe3ed2056c06d000e1eac4f08059015a33ec4e189eb0fe61684695896f02ae187448088ff16562aa46bd8b712036022c587899c815b001c0368059057e0d2405681651fba01944f0852f0f9a1f446e183b70b421ebc05d8957011604aa05dcfdd00ca1dfc55b82fd065e05dc4a8895b12061f340688dc2815b01b400387ab00b20afc3bf8cd5015a02ec2798663023e2e1406b8d8b0966183422b812d06c60d9411090ff029f1dfc645412d87a20f3c0a740d7823e016405687ab017613cc33187750efe0afc66a806d000e04b4320854301ae12d425783d1079e183422b814e825b1eac00380ad023e2e1402c80bb09e6198c3ba877f057e3354036855f0c1a115c009818d0a9236bc14a852706d20f4401a86c30d8204b20c6c0590abe008c3bf82bf19aa) (ReplayFast.packedGroup 6 0x5444e18433862a2614597897c8677066401182b7060a0cec15e82290a6e3af4213c7710866099a19dc0050627270c18b896e8333001415b830511061eb417182e1010200940d78246821f020458040df8ee201e411880db838e0b02002c119060a036c15b8e05157a0edc1dc89b1073605445eb8e6505c60b84688810f1dba0cec7d28d6f0009036e08c8305055a099c0cc808100fe0214189812b09ba413c06d81fd13620f8c1dc8cc701be35bc138888283fb020413382ad073607f421387c5096a009425884390c4a0c2a26ec07f04ce0ab405d81791b160f8c18681fd0d163b6a0ccc267055a0adc18282e30a8a15241cd88831b1612ec18587c10c52066226cc1351d4d135e0ea82c089a3099c2668daf061a0c1c2568624899b099c2a285490c5212b418544cb8f823db43e144c98fa224fc38782631d56228a263c2ad04ce35bc08784c59b161522261c2ad04ce03c454e83018f821f14128830b06020c1a25cc287061512d67468f83001912a63bb86630cc2135a250cfff0ef2443a24dc7791f0601e224cc2710d95125e1c784811bb217a401a80eb17ad1256072843d19a60bda246c8ab0d89122e3f582931f9210bc2f4443d84ea198436241d983b210f2044c48104e23cf4186830b02860222244c2870bd1001e6ec865b085a1b14143827504e217a401a8f77000d121e38488388903196c3918480890b17bc185421f8b4e10ba044c035043e0222240c2870d8911f621f826908f70a1c23bc299061504ee2f985a1027511d6138830a824b0394186410b89f617d43c284fd0216371c4a3893f1262237c5628d91024a34343a3857888db17a41b24423852a108a22fc59b15d20a5222ec2f7060d11262fe84968843255c21042a596c20a9221fc293052e009221bc1cf1bb510be28282990c8d109e14a8eda884b15d4635861c884709a418544219b0e38fa20bc2c5082d107e17b830c843b17cc13941d388d20c2a0cbc3c506c6087481883ff032e074a20bc2a9004902b66a3874b01590fe601780ad07650fd61cd8e6515823be417182e706423b721f9c7c30f820aa454843e9823226c41dc8acd023d0f8e18590b706190f2e6318c3722460c1a0ccc119055a099c2a48d8b04ce066421b4379855a1f1c133811f1db63dcc1bc808500ee0e8c2a48d8b08720c2c18688e901d60bdc7d78bbc874742841c1c65f0cba01ca03bc0df186201da1bcc379076e0ab413382bf023e037c61880772142197c32e82f70a1633641834379813e0ab413387d10bde066418384ad1b5e06420a8c2bf073605421b5c11917ca047a1b0c087060a053c0cf812a86bb06043e940538582014c17f43538cbe197415b832320de2fb402f43478b4e144c55488cf1d450d0673f8784812b025401a433791be14442fa8bbf1d263aa45b08d75143d0cc63c0865f03aa235a094c6070251011e2db804681f31a4407c40a18bea0282176c02314e5094e1768252830f1b440c3416186460582197c56b0c250cae2b585e6801315ac00443258ad614b2079c56b01e50c762b5860c861b165c4f0430b8b222782183c59313c10bde5c789e085eb121c4f042cb8b9a2782163c5d113c10b162ea89e0858716344f042bb8b162782072c0e513c103ae07589e0855b173c4f042ab89022782154c5d313c10a7e30589e0853318244f042978b96278214ac5c913c10a4e2e389e0852317144f042878916278213ac48d13c109c624289e084d340bc4f042678a462782001c5a7000503e619980f880eb3a3403a421386f6084a07ac78101e9095e19485dc817b170c05e41bf8a2606fa129c2f5050d092618c8b4c84831e1405e423387963c8a10bc3230841020e1628082840b3ecc1d14203866a0c720fcc2bf09c1071601781c483ef0c7c21f41e5864232320ecc4ad195906f61998c928113196c04441bb84460b2a0dcc08b1a0506ce7d7819e828325ec18281b306160c444e08967037227140a089c90f0a24fc46f9167039e2ebc4e381bb011602647d88559088637ca0ddc1cf158e0be20a0c97b03660c2c0dc89c5060a067c0a08fae837306e43c2893f11be251c48a8e250e2606e40d98785127e237c4a389150622113462f8b790ece14746cb84d9180d06e60d9830b22cd06d62ca89e0836706cc4cd83051b9206d44cf897b060a1d5467587d0836b317c0458dec836737244bd81b9039e3ea42268785128e24fc48a8efa829316644f0414192f60c14185831112ce02640d989c5039e37d4348879517da0be43bc83b70282052455e887c83670c2c18891670246010e3c2844d127e237c53180430e261c54102419f8d2209e457d84250eee23ca03ac02500ea417483b81b0800b00146fd4199800a1a320c8c0051da90636002829682f300147704177800a39ba0b2c0051e01055e00281f6829f0014718414d800a24ea09fc0050ac504f60028346825b00143f7412b800a263a08fc00513e5046600289ca81e300143fa40df800a282a06dc005141d035e00287ec81a300143f840bd800a284a05dc0050ad102e60028566813b00144ed4087800a2692042c00512ed01de0028a0480c3001434b405d800a1a7202bc00513f9011e1c3813c807300e4341401f99b23e4a003cff90369001604289e10176007c0438f8513fe02e42d0800700c226c428c8077008e007c003805d00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x386201bc9c3062e364a004c0570012099c03c8785127e237c02880c4801300242ae85d9000a14542a1807d1b1600dc1f181fd145635bc62783af04860c3a01bc5d9001215742a18d8b0a2a374c01b83a3095a1d742bd81f0806f1764004855d0a86374c15f8d8b0a2a0be418685ef053e0a6401a83cf006e3dcc3dd843900e6074405b8781055607b201bc7c7053a07e2004c785127e237c01b800904ce01e4062ce05192e17f437d8443177a1432004c03700120314087ccfd157903162ec8005021e05fc62783af1456090c3e0830f0a921894062417f823604442a48d8b0619043e2ec8d6501ba362c263817e81bb0f8c18586290a8900de0048005021e00dc3ba8079044603741cf8cb9147503765648c7a806f0014004810f06921a7c3c2893f11be25044678adf0bb244fc24780dd0f8e0db47b9839f09262af40cc805b1b5e3b3c0638ef30a4e00dc0c685431b1612cc0e38f2d006a190c26085ef0f9a2d846cf81a70265071e1db869f0062048c7fe88e3060a0b3c3b588df192e17f47028e931fd22d8424381a7918610420c6c26f0bb218fc31d8629031906660028009021e176406e87c7073e15247b88d8b1cc21e1449f82bf11be0664136907a83330d7c65c8744831b1f1c1cf8f731b5e14fc0638527193e11fc01a814387a2052a06ec009000a043c13782bf0bb21bac5158a3d0dd2050c6d780dd0a9238b46c58419031a1a2c35c82210c7618a466b418d8e8a3a7c1b14143857e2b241b2410f84de1764087818d1add002600280090432071a004c00903fa099c2ec8005108e18a40cc8142801300143c2893f11be176402880090f8e0864087405184ce01e455e85fd1af60edc0d380508013319415f85d9000a002408787bb1ee623c425b85491b5e3bcc37a8f2d0c8e0cbc0198ac90a15002615f8009004612ec2a48daf1de60fea004c2bf004a09141b481f9076636bc716800906750c3e6c58e750d950be61338d9d06150aae13884cd03e3398403941c78bb2099c2a18a711b5e138a0dcc267060106a663281a883330c2c6d784c4831b099c09280e51b1605fe312830682f7138c2a4414384ce0c1c2718624821f099c2ec8f7309a2294c41d8d63061903166d78306800b043c02b817f013e0eac1cd8005135206344e09167159a2bc402183b7056e0af419189c50f023e9c75f4005821e220c2f0805702fe01fc1d5839b000a063415b82bd06461e2449f88df018a1f6437480f102862af41db81370f22238c17e817b0ee21312062c00500ae043c0bf818d0f1224fc46f8323056e0e6c0628abd076e04dc6aa808b05fa1e041874137877226ba062c17f06460af40c6810f1106178403f83ad0736099c2a48d8b09c60c2c09b8f0d19b2313406282f903e200520a1c6e90bc2099c138830b061a33640a18f651f25063608788830bc205fc03f839b0aba13a40e3854b065a2e746c582bd02f607f20bfc18d021e220c2f084930736015c00280bb050605fc0cc8789127e237c0dc869f0556259c4e089a922ce2af41df85191aaa3a4c4828090855724fc46f8941119e2af42798e050852134c64b41b9927e237c55e83b71c0a13743e581b911f506662f08267079606642a2418da09e043c44184930736015c00284f10f1a251c48a818d03fa1a7c4e182ab09e61e344a088cf127e3dfc27744f39b822592277c8df08530ef41dd83b9143e230c6bd808f08210aae1dc89b6831b043c44185e10736099c27484ef07c60aac006842920b20ee40c644f1821e2af444185e10736099c27484ef07c60aac0068429180513be44185e10736099c13883e309d10f2e13383cb0a8913a613385e10a92133425d8f8689cb1c9c3b944e3861a318c183404d8f8a01343e344e19282233c28c8abd0bfa0edc2bb80cf17ad137653d8abd21ce459a1e5c26707c60f2c2a1410f8f5a043c15685d90b36015c002878d1292240c4f58d79019627aa1f5c9eb05cf17c44fb410f821e1f1c3718d6f010200843ec8057000a03c40e3878d128e203415b82e705c60684190805d03f6002c3318e2d0e42099c27a8626861f17cc53d41fd89c20c3a087c7c70f8a1eb40fe8191021e03c20fed04f07d607f4187c9c7181a27220fec3eb209e0b5c27081fd09ba017418784ac89c317f455e8bd9215a30344db44dd8f8e413c16b82b707f238bc2a4800d085212b637f8e0488531e0412e43f980161c5c004802f194e0eca1f5c057000a1f1c827878d1282246c16b86cf0f8a0adc13383eb07f238bc2a4862507c6003418384b11d5a00c424843f987f20c2c18681431ddd0fe623484290ef61e047f286ff18061abc85643eb84ce1f1c82782d70f8a07f402e83eb1c5e1524312800d0616295c7138e651776451a1f5c2670f8e413c16b87c500161c5c19d81f91212091418586290d150cee17a8476838f01fc2ae8537038e152a0c8c0bb032107f615b832107d63b8c0d582e3096a28bc1fc800903f907fe1418024832306442a281c7883a38ba0ccc27107c5054666a860f05cd03ce02e8e3b0361013658080f0800b0c1400280f3048e0cec0cc80df0bc2004c05d8283009a071c0d580db03ca07fc3c080610eae3e1a079c1990bc20cec01082b7060a0af403f81510f5a137406f81ab0a9212b421c906f20f604dc06281f105f241fc48680f30c220c2a26ec0050676) (ReplayFast.packedGroup 6 0x1cc43c2894112962b7c44a88110236180c0708af90a9e287c43a89b107720314157836f01ee2e1a070d0f51366267c7b487cf04b2038a028c0e1021e030c02841179ff63812088c5130b52419a087c0e1018600a43ef8295209e04dc53d85ef060209a45ce822d00162c040888117036a10bc24840c3805206344e18e55021e0434827897b052a08b41b68cfd133a030c4d8410f839e1a4414a87df0f82043c3a087531b721a1c0abc65d15ed052e182803712f62fb404c81b2826f313c3e4411b8fbe0a5475c410f8fbe0a543e287c11602045c2178647053e18c2079c0eb053e0c1a070ce550051030e3c489410fa22edc56f88950e9d030625284a7179101ce3c48947122a113c49f8de71262250456f8a870a220d0c3d18a1f104e01cc6908c2f0ca60a043fd87651bc2129c20340b78bfa0a92027ce651f4e0fd476e8ec88053015c4e180b713f6013c1dd83b9077a0edc002878501c204344d88941150e251c4988029122a22fc56f869f0f560afc7c58c53158a38140168923018227dc51283dd089a1da45e584610d9e1b8476d837f13390306392872301fe03ca014ccf71c0a0afc0618f8b0cc2030423e82f7053e00a2086c00513a503fe14f803481c31e1449f88df1282233c1db86fb0e061c1c3e58487118603fc08680e11361043632d89f681c30edc0618513057e33dc2e080e10d8a389c06c40e18d3e28ac51e8365019e0384204857c81ff26ac4ea8781057e196c0618c971af6110c045815705f902de05b87ce81e71c94391803501d606d413886b71ee902de002804f13f6274c38387030df61e144a0894712962a1c45f881113ee196c3c08abd01860a5462e89b1090e2f642f780d90886389c5e7842306161b347c6808b016e066c7e940d993ee1a7c6db8df3039e0172063cfa71f4a051410840c3924a0afc060829f053200d411083cf0de5030614a80c104e209d47b98025012a039434040c194c2108a027c04f13f102de07f855108c20dc2027c04f13f633f4663406b86ca3de414c87270369013e00280570f0a251c48a806b009e4002035c0570f0a267449f89471262270c4fc89fb13a6366c7058c5d06861e8c03586d51469013e002878512822a1c0278c53052a02dc22f805b159230b205bc0d913ad013e15c839b000a1f1c16b80b706460d4c06082e321420fe4192804e816f1e0416b839b0f8e0ae41fa80b705c6342c176832105d603ca060c2b906460d4c17090a104d20cc40d5805c816f060477c8716812b09a422e407385620fda025c073182500267138a60800b015c004804b00f2099c00281410f1224fc46f89eb192e110c70286fb177a0b9a039ce0102be1dea025c0730096043a03ec137138101ce03e82ad009602dc00480051d721b8c3e38c4f02fe0ebc61f8243049a0c3c2a4854307c602ec13a80c1018601cc3318a3b0e86081c821407d809600241f4800900960ab41e580bb016e01f42a48d8b21d60c2a03ec0050012050415683cb0a7e01f4580809514f61d543c083831886102a04ac2ad1b924394157840a8097015c02582ad18aa0e742cd8009000a050455e83b71c0a1f2c3c48941119e14642bb80cf15fd012e05b8009000a012c37187c71ee60e7c03b831d00ee2af470283b70df633dc0738ff9018e15142a480bb1b1612cc3a2864904420d7c22b907b09da0252063ccf700e6031a073c66109061b12063c0bb02fa36bc76780c70a86052c6c584b30e8a19241108d6a80ef09c4186804d892a03ac7b2404b816e0024026811f00ee043418e82bf2142197432f804b0a8a152405d8d8b1cea39cc83784b30f8e41ec1ad80e71f5e069a025d0a10cbe19743c082bf0ec6012c56683b70606075c285410d809a002405b811b16020de2026c005001205043c4893f11be066418e8e05157a1bec1db804d0a8a152405d8d8b021a1f1c7b9843909660fac0d3c2bf21421e0432f862d20de0c0c0eb867f19ad043673990a107d50136004800503322af470287cb00b606a404f807d009a0db41d189eb021a069a0d4c009000a05043c4893f03322af41db8e050df6237c05d8daf0a860afc1b2839f1de6031c2858033208e0f7c1f54199800a00240a08789016e046c58081990a92362c2718f71061603ac17b88e9212e2ef48a64199801200140cc41a782821e2449f88df12822b7c3e68b611e3a0b3c3b582b31d52069a0ccc19902820e8c8a68788834f301c2aa4199817636bc27185428237039427185490a8601f405d40b7801203c405b811b055a31542f181fd1aca090c7028abd0df61f2c7a3865b0a19046e05b800901e200140cc8d650f82313c1288a2b023604442a48d8b087639d440d800b08321f3437d87450a1a38a41124199800a211a05bc00901e2132c05b82ad18aa0d2c55e8245057e1fe205bc00901e223c42a4826f016e066470283a30dfd066600480f111e2152413780b70a86030c7dd81b9098617bc1db81ed11c6428205bc0b7055a043c05b85e10bc631541568009017603c40028f73099609bc12281990a8e39d485084ac833336bc76786b4816f002405d80f1000a15142a187c1035228ac08d8d6480a317f453d4009801206641334009801201446c580b7033300240c6ce55021d03162fe8754816f39542ec8005061a08b470c81110dde0eba028c0090bb215242ec822d186a)) (q (ReplayFast.packedGroup 6 0x41ea899d13a626c415780690a262f7c3c585a90b4a25044a48adf1abe2124168859f189221646b8808d02ba38e2025c0010146012c15b831f015e00043f080c51d12058c08e84bd065502be00083a50fc23ffc67980e88097000405187e1015e03341ca83c511ea0afc02582d300f60ca46888c7906063f5c20181950542089a066c0cd015e015c4f5807d00020f542f98de3132626d422d87870a32132470240af80ae00040518aad019a0cfc03e90fd00fa00041ea8de3132626ac22d80ae819b00bc05140af8bfa16743c481cd157901f605180cd13ee01f405180cd1ff602bc03e80a3019a00bc06a8fe515950336000832705461a4400087e1019a2a443768e5b0f81033600087e115b901f605180010fc21b8c03e86fb019a0fca03ec07d0dc6034c00082a30fc21d84706892b1eba1dbc3bb86630d4a08cc1d3822481a700041938395078a2d1a066c07d10c902be0008aad0147001402b407b80020e540cb407382d60f34202402f80021f841f986ef1602105c5a94019866a05b403d80cc800b27ec0028a5f0002006410583a5000a028c0178073171900be00280190146000410589a7035600bc5c640a38002082c4d382b7074a001434487ad145635bc0518edd015e06b40e084af1f1d02be76e8cdb0362198401186cb065609d2055cfb30201028e00083a50d1235bc515820b134e085c0d582a919b632e40734073863e0adc0398fb302723fdc7ce40738cb63b7468484e503f5012e00083c5151900be7d38fa5079a028a00cc00514be000400c800507aa00bc4d88de30096274c4f5809f0f0a202c085404b93d63f7457989f7159e012a017c005005e27aa025c0011d2a073c21b87791baa39347d8804b1826085420c8c551f7500be00083d5069200bc54485f30f0a1c2438387d1127e228c46f81311aa90066002800107aa00644f5896f133a274c5bd80690622251c1e98931101a02ac4d8802f1b3627e45da8cc7155e17e44518e5904be01cc0f3898681572dec49f8941150e01a415780ab06ea0cda017c001072a0f1447a82bf18f63e2c5468221037600ba039c001064e0e541e288f518f203941fe9193004a09ec1548b990e7100be07580e505ee09a401a8a2b004a198436284eb00e500660028a5f000a00646f180d31361006600289eb0002006400083271bba00140008781039e196c16080bb00f239c46ac8acd076e10dc797802f00961bec54480ae80971de432d87810095034e00083c5072a31ec03c913f0031033e13a8148818712e418380eb006902be15682670a861514054cd8b07c5016627f8986807f396412f81e680530abc2fe8a8715be22544678d190a3604446b981bf0cae21b451980d308e61ab44628356800b00040f48029000a00fc3c2899d12823f9400087e313a6045c2888d19052a01644d8403f80521bfc7028001052a1bf2014c00103d20864028807d13f6267414a878100021f8c6cd89f90f9e2ed41db85ef00b200a4193803f01521f042588422813b1e040e78fb71d2a08cc07a8fb31d0212e203ec1e90001016677f800080a30004127820a809f003c12480af02ba023c1794005800a000435f8218805306144d8400580021f8c2ec8eff0d7e099c1f98d3d04a2400c54883e31c11000602b8005009e00a40708051000205043c4869f0e6227ac04e89bd00b201f204ec7890d3e1cc45d880e313a5013e070804f0052047c08c844501c20014027809d0a2600a408f859d0be60adc1cd8b5d11aa23f429a836b00b63a64042404f81c20144000869f0e6200a4002804f137a270402c878500fb17cc2898941127e25240c98a87119e3c6c48180d90a6615d45b0854f081a3412027c07d01c2000434f80510e6200a400280cf01862ec42ce85f30a26180c5508b610f9a013c1ed8b6d099e1092071c59d0be6144c49f819301c5033e37180cf0f0901f6070805100021b8c34f8731005200143c4893f0c06033c28980ed00520384078807d157903c6070878900a20004371839b1db6166c27040cf9282233c4e88aa117620edc4d58edb1582166c0678b1281db17cc2ce8f1b1762013a071c04f1e350386028800101c233f456680c281c31b8c02680e1055209c403b8e6104d1038629382bf1ee61a041b2836904d20f4410d8035004a0a1c162812481b316bc24e404f8b3a17cc550846f0c06213c02788ff128218741ed8788809f144c543804e8003000402b404f919e14d412581e08003000406c8fe68003270c3c2802901b2030c08689f900a200145ec87d10f9a2d8476389b1076e1bec387804f133a050449f8bd913620afc4a489031c92237c4a08adf01c21bdc6e2809f0886301c13c80010eca261c0d28daa81c324fc46f87811b8a214c045844305fa09e409e404f857e0e6c02740d98bea030a062cf811f82105a039c2a908e9014602b89c30f56001401480510d3e0364062814100e62eac06c89fb0e0627da039c9d113e227b46bb80731335031606c8051005203c400280c501c603847108a8881c339442cd87851292240c6d280e081c700a40788051018a114406cc02901da014401480050df61e1449f88df0cce1bdc22180d881c31e144a088cf1ca203142cd8ec7176217cc0c181e104d604ca062ce51058a0aa479c40c3805227aa028cf7d0053015c4e1802900a2030c72a904f0d3e) (q (ReplayFast.packedGroup 6 0x19c40b83870dad001e003899d012a01a405281db019203344f587871282251c554802712622fd465189b1155e13f475b80d117ee289c5d185b5146103360008731204227ac6cd8540819303240148095052202940348267133a1e1c4a08aa9004e26c4079806f0d9e289c6ee89c2819318540348095000e1cc44ce80290a5e366c000873120421e1c5fb87331282127c5548bf50c3240b2052c069012a001c398899d030a1e1c4a0894712922aa4498890317ea0294066898713d626c46518aaf09fa09fc06887af0b6a032451a40d18d9e1b6c51a812300dd033600080a5000e1e1c4a389310e6240842bf40c989fa17e48bc40a5800201a4014809504ce001c398899d0a5e185414880a50cb6032413a833b06160c3414f8fb1006a1b143668f1904423bba064c0010cb618543c3894115522fd43988185136203cc7fc8fb100de1b3c5138bf70f62270c30c8493126a1be414385e922b50296000878712822aa45fa8731005214bc810902d05ba0e2c7e88d9b0e6502560038069009626743c3894115522fd4064893f0a3217f45b080e280971b6c2d58bf6800f2674003804b13f6270c0708b4480df12042c7404b8002001c066899d005227fc4fd89c301aa00044ff804b01a201ba025c00113fe019436789870522012c05289b080df1b3c032865b0e321b1c3628e0d126e03f2025c719090210f46ec842d01fe0252003c007133a001406987871282009c06c4007805203344ce89fb130e001c6f189b1000227fc4fd804b13d60f54297878717ee25042da85b715521ec41c48805106e207c43f88170f0e24fc4a3880d12822b7c7ee8b61051e038c5cf851d0346359c678806e81c7237c7548e931469012e367804b00c9001e000898713fe099c297861505221fac3c580a5128226c4554800717ee1ec41b68389071618647e884a308ce25bc0b984f7085e3f5c07f40078d9e01940038dd91f620a7c06140a38e32028a070c941155237d402840d99bba26da069c001000a2842066c99d019a034a06acb75144d034e00089ff0cce1e1c5fb8941127e16ac2d68aa90f620e2440b88df0a3202bc26c8abc819b1e1c49f800113fe019434f8667005d0316083810905a902be0178c111c0900be46f8519157a38147548a7504c62db2014c057005202bc0178cee815f274c0008029005e27fc7ed899d1706270c048800113fe3f6c4f589fb0f1220ac4a089b1155222f45fa889d000227fc4a08aa90f660db416e8aaf032628d45b085f3011d024622d8ddd068a26c2017c9d3000200a401789ff133a40a425589fb0002270c4ff8b810f0e16e44a08ad715521ff2047d13f04d231ec11184e51ef100be00083d50052267401789ff13f627dc3c2863915e622dc4a089471552009c48a8bf5113a1f3c40f8135114a0f0c3e7807b84be3faa017c001133a27fc3c28941004e26c40178ddd08b500be30a899d000227fc01488b713f61e144a08aa917ea22745198027136224fc46f894712620f542888ea9006e121c72c8e05220e1ce46ee89f90d9e1204102802e805300a402b4005864e0012014c9d3005201ec4ce4005800a004c0e781b3079a393203dc00113d63d244ff404b8e32001a014c05713a600a4025899c809b0394657804c809700044ff8785127e237c4a3891512822b7c5548a8715ae27dc8008511089a377c754869f1b4e062404780910096270c25582a72319012e00089ff0a22377c3c28941128e24542268189011e25bc49f88df0892009c4d887eb02e6012c453815509163dda025c00113fe14446ef87851282251c48a844d0312023c4b781730fd624fc46f8ea901222a1c6d3802713622b7c55488b70e62116c1538e11006e2fdc4a982550652012c1b6807a8123365c057408f8f0a250454385111b4e24fc46f8c09089a251c48a8adf155222dc18890d7011e10c43fb8091102e0a9c6cb40af8a22348415982b10f0a25041d48c07179d0236046878480fb386c3e840298052015a025c59b043d00a601489d2806f1e2449f88df1d520b32014c069133a012c03e87190cb600a404f87311bea1e2c4a08027136244fc20d803d006e09a2051c481087a11546ea8bbd04d239c203ec99d009601f2046c03d1281012e02584aa80fb01a4032899d0052027c39889f90a221efc3c48953128224fc1c4838b1552246c01e88df068628cc40b825b05b9012e025845a80b30c2c13a8094806f06dc0ea806c80531854014805713a601644ce80370f1225045548adf1bea01a471b869f0e6200bc4c3896f144e1bc416f81a51c2101a600089fe80b3267401b878912822aa4028c001138627fc0328a26809f31741a187b4805300a402b404b8fd60a8c1938073036500a61ea8615005237d44ce89d3005f000402c89ff0f0a2524424893f11be250456f8a87116e261c4b78069121e14447548d670862013a014c00107aa1854009800513fe01644ce802b13a601943c28949109224fc46f805912a60e2c1c485b91466261c4b7885900d214446f2815d04910016151869116c90006025805100ae00a40008aad000900a60518001009607a402b8029005d01ee2f4803502d61002014c07d130e012c000808d0fc601f44ce89f913a6116c19485130f16250449f85fd0052237c8c489b10f020afc03d408d80fa261c4fc896f0096395403e80590c2a) (ReplayFast.packedGroup 6 0x1418f82b7013612040554137826e26aa0a1cfdb05b9050656b80f3135e11ac4f8413d800a09a40d581f48113099c32d802305960222067c0f313d5026e002831f056e1e042408fb303ee0a247fb8d1103aa00d4134809b028e033a09cc78109ad04de23589d8826b11ac4d841338a720012098c0050aba01fc3d6910f0a9603a420e843a825b001419080da82571e1c555902c824f02344ec4125800a01fc1789052823f45d4323411b800a1fac18f802102e20a5c493842f1f6503ce04880f2803f01a400f89f7138626c467e8a810f0e0dcc4a0894b02362aa44088e911c7e3a1c2538e1082370ee475a401f80d200141ea831f13ee26c400f89d30f1202840938511128227ac6ef8aa91c060f240428037069e08ac1bd838113f610fc3d889f903161b3c08d8927004a3ecc14c82d8823710fc13881d9097d007e4fb80cb000a0c7c15b8cf3136227dc1ea8267003e0a443c4894115520f246ef8085100e23e408f8125023627ea092c0050522099c0c38af313f217bc069827504e20f9c716411f876e046480e411b800a1854297831f0236249c5fb87b109260df42df401f812226c44fb89eb1fba2eac3c486fb0e261c547fd863915ae32bc6148273010a166c2da8a3504560094138801f0615046e002806504ce0a4423d831f00e6249c14d8271006a0a7c0694119876e3ecc3e885ef097104160488d07020a33e2039c00503161fac18f80730d9e01947b28760820f3f6c83c4103800a06bc0d58f4303fd03ce2d0821c816703cc55480b300ca3f9416e87b113ee27ac4fc837d06f6112c2da811e8167001415b80b281e7001415b89a9136625f41cc89b50167380466a800d20a502461648004804f09a404340178f46009a002c057133a0014255801680fb38cc042882280f70e446554005800a015a003c5ef02490016034899d000e0244002403f878236c2007c789129221244a3880d12822aa4079800f007e02cc3d98103020e092201fcac5001e01ec03e8a33128e20342438a1f007e1f3a03ec78912922124303807c81e71b7414287b1047233c203dc6db09f22fdc251846680072954001404b9902012a003c0070009012e73e89d0804f3dfc0258a34800b01a44fb899d000a1c0c57986070c0a1e141ea8941128e009c48a87cf00f6228a068c3471281021e079847b0069001600289fa810b181c6b04029a036251c48a87cd1fe204d47f7807b07b9001608d80290cce0014068808702320d840a783090df63ebc0958165010a39341e8867a81a3046c0028029060a12ac4e1814b12f60afc146819e800b015c08d8029000a116c4ce402980ae2674068811b0622116c255896f0fd60a8c453815502e63ecc28280290aba3214325834b202d034602b899d023605040148785128e2454188812901a24002094c10b00860312068c69f0f0a24fc4a08731004e04a44d9802f01a104a63c2893f11be04a46da80d082534394021c1290085049e2d387bf0f122af46ef894104262a9a092caa912361ebc357859b03a503f62938035053e05a404c814281c7031407e8b2501c5048e026814904ea0a1c7fc846c80a326ac0508050823f34dc71f411d878a2fba08dc01700ad034613380d0800300046a041178002402204bc001012d04460008f4e821f00046bf40bd800202f2086c0012119042e0008ff281fb000482040fb8002090207bc001217d03c6000902081db000485740e980020ec2072c0010259038e0008a0c81af000406b40e18002273206cc00112f1035600089dc818b000450340c3800227d2052c0010bd9019e000899080a300044dd4017800227fc4ce800713ee005c4fd87871282009c4d88aa917ea252c4088adf005214bc31c81870f9a27e42f78bab13d601444e185850f46289c2cd86db00ce099c06988f701860c1c13a8209018a0bdc81281a100f3198c0e24051800227dc4fd8639175627ac4ff87870f9a17bc0c389f915020edc4a080271362234c133829101a6030c13a827104420292023c00113fe32044f540178002001c4fb899d13fe00a40238079002e3fec7f289f900ca01444ac891f0d5e045c602846904ce0a442424017802e2a4a069c26705220c2a00bc0010d3e01e44e180470c2a27fc398800713ee2674014852f0f0e2aa45b88a27094e009c4678adf127e252c56b88df1022070c6ef8c5d15f2287c41188c311d623b442b86df002e3b2c11d85bf02b63224208407980f2001c4fb80cb8f0e24fc058c8df1b69029e3c387cd17ee25042b6915880f3011c003899d0052000414889ff0f0e25044a38027122a26c48008267009a034c244830c808f00044ff89eb00f240a402385a11701011e00089ff00f240a44e189eb0e62001c4ce802904ce3f743c283e11706254c0238bab1282252c05885b5082a1b3c708823b0df62b7c40889b11d960b54216843d009a3fe4065805b014d01e600089eb13fe1cc400389f7133a00a47ee8789175625047fd870b1552233c01389b10fa22f441db807901a6146407d40d380ee01347bb853b06ca086c7fc802504ea0b1c18640b1800227fc4fb8ab112822aa4651891b1ff627e416e80650f9a1f3c0588da10bf2083451a40d180ee013489e407785961b9403b40cd8bde0522064c287029102967fc878e812b03cc0268307061a17bc14c82750fa200d47fc812680cf)))) (q (q (ReplayFast.packedGroup 6 0x27c3988785128e22fc6ef8041062a2be40084041803e044c3c2893f1bbe237c4a38915117e250444a8aa9150e091c04f86150e6226a44de897f07920214046851122ee00b440e8a1f10f221442268c091b4e118c60380411466077c15a837b0ce21ec46a883548227262418a89c4820f0c544c040ed800a1eb415e8111026102ce01080b301da076c05280210e62027c4fb8785127e251c45f89c315f2274c1a180118c2a317400840ed800a007c01082b7014a08a407f8005056e08a40ed80ec81ff25c418b89c481db1e144a388bf0c2a1cc400f89c3062e2be44b2808507b10296010801f014a03b4070c0e1062a019a076c021014a02d407640ef92fe26141eb898081db007c21980cd8f0a270405089bc816b001400f82470f5a0af408880e900fe0adc18280bd1242099c0058e2c814b008405280c301da2b32052c0b5014a008405ec0050f0a250455480b313d63eac3d640a5814a02d6010878512822aa408340b38626007a052c021003e00ec4e1831712ca2cbc4b6403b800a007c18280df0f5a0af40748111035e05fc012402180d2008401d8023003d00860028021014a1cc404f820300931e1449f88df011a0122052c03b0042007c182802300ab00140c587eb02e63b9403a8647052610fc72782a100a901d614c80fe8077008401d8005054601cc3f5878512822aa43d8836d15920e4a01dc021000a0a8c039818b0fd600ec3c2894115521ebc3d8859b06da05dc1c982991f6500ee00282a300e60adc30a852f1cae1e14249894115521ebc3d8861906f626c2010c9eb00420f543c2803395ae03ca010c01f00ea0084011c96f0632261a010c9eb00ea1e144a08947122a02a456b83d5003e0c1402881130076008401186e504e200cc3b78ce709323d946dd809919b900ce00286e500460adc6228f6501ce3e4c01980a48077001415b8e4f007609d414380a516e61a847c740a5800a3ecc12b81f71bd241ba01dc0051c9e0f5401d877121e202941f1403b800a0adc6228f6501661dd401d40b3800a393c1ea80a507c6046418582e9051233640f540a9800a2aa41ea801f04ce02cc3d682bd0ede0db47278edd0f621b3c24c809680eb27ac00282a307aa007c18280af015202f43c2811300ea008401186e504e202d43b7835d1e7902d600282b7046602d438d8f9280eb001409e82b71c9e033413a828701de3ecc87883fd02de35a40c08074816b036c05a80ef800a0adc11980db01de07da089c9411552019401b8b9b15622752066c0051c9e2b5c1ea80a507c643c408a40a58122166c0528113019a09ca08ac00502320c346888a9e817b01443c240a9800a0adc06f8e57059602ec0bc80a906cd02be04881db07aa007c182809f06362234448878510ba25044a48aa9120602bc0288af11c0e05645738823079227da057c005056e037c3d682bd1cae0db41d081ab05961ec40bc86cf00ca362c21c8f3d023241bc3b78a9e80c70524185811319cd017e4c2831912d900de0328e0705ba1ec489a85b506f62bc401b401f803e01a201cc005076e0adc74a8781063e0a2454f81d501160494490805b017900de40b8d370f5100ae2888036803f00e43c38941007e00e4032802b17ee1e1c057801f0b4e04da00fc02b007202bc3c389411552050c095806517ee166c1b6801f029e01744fd80050f020adc18f833100be001418f82b700c60b8405f805b03422a7c5d4811480bf001418f82b7066209a43c0805f015616f423b414f800a366c1a887ce815f00141ea802b007201943c38bf70b3604ac1b6801f015e05042508781056e0c7c0a580db00c63e9c7db800d079a3cba09fc0050f023082057c52f005600e409589b106f601941b68bf7003e02bc30a86190926052c11b8004815f0014015803902560db400f89eb159a0edc15b8e95029500fe0328aa9230500ae015803900ca46944a9402b8e6200e4032801f0cce00ac3c38941127e2aa44d887b106fa0dec09f85ab007e02bc40b413f827e00e400f802b0b363f6c00282b7063e062c0bb829f05320b9209fc13f0072019400f895306da052e00287810f5a046a0a3c005051608fa09fc01f0d2200e4032878712822aa43d8813586da04ca08dc005056e0c7c35580630342016c4c3826112dd045600282b712e609844c54039803e1e1c49f80390d3e199c09a802e818f001473d8781056e39dc1198e570e46008c23f86c91c2e089415e812c8113001418f82b719e61c643f58203031604e4859840f20a60894012800d09061b2201cc0890072031c4d891a313f633f40ee89c2818f00e400f809d818e001201cc0890f0e2504554801f02961b3c3d887af06da166c04e805d000a196c3c082b7063e0cc413481fb05d20f8c35b8038813b0014044878712822aa40a586cf0f5e166c3d8836d003e0ccc73d8071027a001415b8fa7079a0272051cef903790226044878712822aa405186cf2305028e051801e8113007c04481470f162504554814b003300143728e4f195e1b3c00a82b7063e046c09f87af0032166c09c826905c6046408a81528297026c00f41479bea007a044c0050e32099c0a380890dca32bc3738e4f01020b1c674819108f615243f58e2d02e21d1400582251992442a044c0050cb60224363843d1dba3a3482e80810ca200320a3c0050e32196c73d848c8137) (q (ReplayFast.packedGroup 6 0x1444e9407180e200de3c28941155200dc00540718f0a251c48a800b0b3601848004033813e00ca033c5a713a500de40482dd06da013401c852704d200da031cfe5138627dc4fc838508961082030c03904d20252024c731013e0124019803b00bf001403f800b05720c8c15e87ad12423b741b6818f1012024c213859b0d9e01942a48d8b0381012602f878512822aa4024405f80760176002807f00160ae419187ad12420db401c805580ca024a024c1430083002c00f803904d100ee005803b009201543c2893f11be001415c822901aa144c02085fd01ed0156002804900760ce404f800b01862a841db8ccf0251012601d8055000a002c15c82290e62027c020804880ab00ec398809f006600143d6836d101216844f5403b807601543c28947122a002c01f804101c5015604f800b008204a2028c9c313f231741c2851114ea1ed201fc0050572111c0268039087e09a4186808704e21c0201dc00b007600fc8a78041800a0ce43488ccf1f4a0d4c129403f800a111c026803d08fa03f201cc005009a00e201dc00b007600fc3c289411552050a01fc00b003e09a401ec0050356020a00fc00b009a149c00f80368077001403f82310f5a1f4c72e807705961524271843905ed00e611186810cc639743728498806f0014005804d17ae0edc1e887d1006a17bc064401f8f0a2504554836d1e150056002801f0016078c00a801f0016035c0028335071e0f141ff82650239007e00f806880432a1c5548104803f001400a800b2272274c1ea809f003e049c2d3851300160d243c28c0b128210d45438aa9020a1b7473e401f800a024400a800b2272274c1ea83490f0a25044a38aa91262007c16e902d0b7616e41c68d9b1d2e27ea00fc005002a002c89c80210f0a24fc46f817313a6007c4fb8c09011600148c38293000a0e3c38e8b950ee2021a010c005002a002c89c83d50f0a250456b8aa902860084067801e8043001400583d5227200540008784803f00141c78071092d0056002800b22720f541a4801f002a078c086810b01f61f4449f88df07d90056002800b003e44e404f81e30029007e034800500160e3c04f9139066a0cf400ac78512822b5c554873107aa050c0598013800a002c1c7804d14521a041db82690fa217bc091400b803e002c009801501c200840168037007214443c28941127e2aa446f837680730054009801f13520c544be4037820e26f2016c9c9062a2632011c9c3062a261a010c005003e004c00a8247057a1eb408880e1026202d200ac01f00260c4c00a80690f0a2504009809d007d005600a8005056e027c0098229025202f401d401380260056005802d136100064f589d30bea028400040138026007c0118013003e0c1400a8021000a05cc7594021800a002c009801f060a017403f8021022e00dc0624021800a002c009801f060a017403f8021006f001415b833120a5008600583d500261e140a08947122a02a44a0401380d2001401c801f060a004c3c0800b006e00843c28fa7079a0adc7db8f2f039e014c4d883b71cee1f442f789fb08d600a40a74039800a02440098e770982076c1ea801f013e0c6c446800b136201f44fd4037800a004c7d383cd056e3edc3c080210016007c1828037018e036c79780f121a20b8c1b6809300d100de1ac80048027002c4d88013005b274c0348785128224fc5548343010a0d3c4fd4029800a11ec14382970526028c0a4401380d2001400582b71cae00842eb801f00c226c4014801303ca0a0c3c28947122a4004002893f11be007c18280df0d3e00b46da846b005d00b600282b71cae175c13880d301ba01d43158e6c8053001404882b703b60f5404f82290636274c3c28891128224fc554806906860214016834f0792280a010c0050042139c7d3402181220014010800b00260adc0ed83d513d601843c281e515ae00a405d85f5021e09cc050859b13a60a0c72b4021813e0f544f58785025204ec05740198e3e140c3af4011800a0724100400b800a007c00c830500220084005824701da03841a9809f056e1e0400a80370f0a250401f87190072040410881690132058417f895f195e075421e8cda8073001415b890d05320a1c17d8f8d00c5002e002801f00320c14008802101c2091c15b803900fe1eb415e892101d2044400581d5084e10ec0bc403981de0c540664021800a0adc34881cf1f4e3e94486889f028a21541a98f308033004400f80390046008400f83050032027c02a8069006f1cc4019c785128200f44e94021800a004400f8305003200e415b8781040633cc3c289411552008465780888043010404b8c75023500660348021002200e41ea8781003e0c14033813900be1e144a0805100662aa40558ad3006e006404d40ab800a0adc1db80bf153d019e010801107aa1cc404f878512822b5c0598df1000a0adc00f830501560d4c3c083b705122a7c0ea906f04d2019a059c03d014b03cc4e8406788a62aa426082f50856110424989b104263c2a01cc005056e1e0434881cf1b9e0a8c1458279026631440ab40218022007c010810b00721f42010c0210046001401082b7060a33cc3c080ab188a01fc3d682bd20a60db476e87850e4e250455483ef012e1ec2020c06706320362010c0051cf6051a008c021003e0294059824701da038400f82470226) (ReplayFast.packedGroup 6 0x319c0ce868508a62bbc06c400f80021e1449f87310cce002c34f865b0e32106c007802f0075003e34f800707aa008c009400780160224000814b0016022400a80950d22031415180c7003203b42f487eb069a0d92000c00f005a00040078065004e00041ea800f00ca002c1a4878501262504554891b05ba16ac2d680308003006c003807100020054123800f00ca3f6c5fb4007801e000400a82670036091c3c589411fca01944fb89f91ff6001c602400f803a000400a896f001600141238987001e27ea00ec69f003a007c001c00313a5007e005804d003e0184014843e803f002c01c8269003d00a6045821b211d007e00e801e80471e140018ad701490076005801b0002007434f8731002a091c3c3893f016200ba00ec09504ce01dc02680ab211e0d9476e809b05de03f200dc00100160016044811d1dba034a001c5130b4e002c1a48785004220246058941070e0e145438aa9119e33e43d784a5003a20144638851025e103400140018036019400080050f0a024c4a0894715ae2aa448a82dd13a616e4031401b8002001400a80230626274c01485a7003500a64e9878512822aa454391770a2224fc00583490f5e202406080af047a3a4c6c3802b157627ea00dc00b007a09a402e859b0b6201644f585ef010e006c1e781cb17d5008e00080050d3e1cc44e980230f0a25045548a87138614642d38d071d4a0e1429987af094a3842011c05d000a0054005813d007e007a000c00507aa274c000806500160d243c2809312822aa448d82dd0b7616e401840018016008c00a800513a601f41ea80950f0a008409e80330002021c03a843f005217a403d40218f0a250455485a700421eba019c00b002a01f4044813d009a048c774809c8063024411789f713f23fec1da40258b362fda011c3c704420362010c5130b4e002c1a487851012302c4a0823d094a0082002d14f0066001400a802301ca0c4c5fb80930b360db401b85a113d60054005809500ba037c06b809701f6020407c80250872120c21584590062337c2808f2d0c8d00de0058267012a017401e80d7012e03ec02c808101f2009421c848319be0fc2011c023001602f4002809500ba00dc7a1809306da025c04080f9195e009421c848309a900de3c289411552011a019c00b012a01f40548045011200541e28fb51a22376c0f783ff07fa31e431f8102805b27ec4fb818713f1009e7f2801513f23fec18980a6800b00144fb873100ca002c49788d315e627ac13385ef0522021c02c808300f100164fd8027002a00b400280ff13860c5c2fe8042805b009c032869f0f0e24fc01780cb004d0016032800b017a1b3c00a8095011201f415180e9018a03bc00280fb01f210e424180e70856315c7da80730699009e03289fb0047099c0058015012a00fc05e8077009a02ac062802506ca02041638120802b01a400a802700460d044e940238016008c3c080c3004e03dc00a803301e2274c7d887850bfa0342013c0490016025406a805e802b002c0118781018600cc037802d004e1e142888093128224fc5438aa911be0d0c570889d1d52015400a89c2805b012401b89d2804f009c02480370c2a0054019809f139227644c6802d0f0a2fdc3df8093128224fc4a585bb070a2aa41a18811005620146c38c5d04fa0232013c0230016012401980b3076e0f3c1e8878500de250455487af0b36296401e80268047016c4e9802300a1016e02f80510092002c04a80d513a6008e00a878512822aa444e802301262a1c570893f11be14444e183431d5201563d181f280a300cc4fd40238046014401980f10d9e002c04a805b0bfa01fc3e686fb085a0154051402380a2012400a8033006e274c3c285111386008c4a08aa91d4a31744fd86dd0f460b32046c85b1789014601980490016025406a89d301e21b3c028805b93a6027c2fe827701190146028804900161e144a08a87019a166c149843f177e02ac02d80dc819b00f4134808700b23294293822105861dbc36540178c06005a037c6cf00de03c2061c3d10185012600a804913a627ac1eb89c28093017c00580cd01560db403f80330092036c06780f113d620242cd85a10a9209c421c841e800b126c00240ad815a001207ec151000903ee254800481f312d400240df81be001207bc353000903ce238800481df0f9400240ed81f20012074c7110009038e23c800481c3097400240dd8f06001206dc7d300090366416800481af05bc00240d584520012022c0450009034e3558004819f08c400240cd8f5a0012006c00d000903260b38004818f39ec00240c59cae0012061ca5100090246048838c817f43c400240bd888e001205dca2f000902d67d2800481673e9c00240af81223d8a055ce5d000902a667980048147248400240a1863e0012040c081000901fe03f8004813b28a4002409b85c2001204cc2e90009025e1718004812b0ae4002408b872e0012044c38f0009021616d8004810706ac002407d8666001202ec32100090156191800480a30ce40024049800a002c15c915f082500ee21f8060806700cc0344037800a0a44133910e8067012401d8731006e00cc002832300160ae403f855d057a1eb44908edd049a0db472e8f430a96362c25d81c100a900de01d8049002a01743c28941127e237c554800b006e166c03080650f62))) (q (ReplayFast.packedGroup 4 0x3cbc0298ca5006a344432d80f51f6244ec05c8e2709b63c0c0a48175009500260008ddd00150016000800d000a1e040074005801a00140048065000e00043338015048e1e1c5fb812b127e16b42d589c3070a205c00b8010801f005400580890142034c1e28abf1dba083a006c00900ca000400a800b012a01743c080b5016604b41e88f2f001a457c04b40058012003c0058065000200540028019048e0092007c0010012002c133805d0032428406482cb01550026000800b012a196c00a878101e6088c0ea813909ca01b404281f8800f0024032800f01261e144a08aa9127e001c4e989c3070a013c4fc400f8012019400387310002199c00a800f048e1e1c5fb8941127e2aa43d88109003616ac00989c2803700240328007002a003c1238bf70b360004005801984ce1e0409f80e101c6197417b817a80270e1440b8011816e00ba007c0010d22002403281350125002634f800900060004004800b0cb61c6420d803b0081002600580010e32025432d878101e600245de4007802a001c007801100ca024c3c2894115520b740848947101a0f54005834913a616e40488235047225bc678898680230054000806501261e144a08aa905ba0424005808907aa0d24348807d13a6004401085b9012208ac05d8ef901d60bdc05f8faf0cba) (q (ReplayFast.packedGroup 3 0xb74003902d06da0024005859b002a1e0400680110eea09a40ea8f7d0026344415d88fb001e3de426f814c802702540354011801600343c0859b002a02547ed80111a22004c03a81d7079e0c0a009c30b1c7a003a008c0950e9601d4183400f81ca047a001c0050d3e000c002800700160004007809306da023a007c00b00021b3c0378dd901d60f4457f867706da09a40078808801b002c04480150f02028423240098012000400380050f0a250455480e50019003e2cd80871fb5003600a800b012a01743c080b5016604b468883d11e5e4344006902d06da02b404c400d839e002c04a8781002a017405a80b307a2) (ReplayFast.packedGroup 0 0x2b8069000a1e144a08aa900060b740338001000a1e144a08aa90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h63 h64 h91 h100 h107 h114 h122 h125 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u36 := (R (R (R Z4106 u50 50) u100 100) u114 114)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z4153,Z999,Z999⟩,Z1636,(R u63 Z2396 63)⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,Z1172,Z1883,Z2637⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1373 91),Z2039,Z2809⟩,⟨⟨(R u1 Z795 1),Z4037,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2304,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1045,(R u65 Z1679 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z528,Z3609,Z528,Z528⟩,Z1204,(R u6 Z1921 6),Z2701⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,(R u91 Z1403 91),(R u57 Z2083 57),Z2839⟩,⟨⟨Z845,Z4058,Z845,Z845⟩,Z1518,Z2332,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3432,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),(R (R (R Z1745 u66 66) u100 100) u114 114),Z2482⟩,⟨⟨Z568,Z3658,Z568,Z568⟩,(R u121 (R u91 Z1257 91) 121),Z1958,Z2739⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,Z2161,Z2888⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4094,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u63 Z1550 63),Z2352,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z427,Z3491,Z427,Z427⟩,(R u7 Z1129 7),(R (R (R u36 Z1820 36) u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,(R Z1317 u122 122),(R u71 Z1997 71),(R Z2778 u50 50)⟩,⟨⟨Z766,Z4015,Z766,Z766⟩,Z1468,Z2268,Z2909⟩,⟨⟨Z962,(R (R Z4133 u50 50) u114 114),Z962,Z962⟩,(R Z1610 u64 64),Z2372,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4158,Z1004,Z1004⟩,Z1640,Z2410⟩,⟨⟨(R Z473 u66 66),Z3569,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1181,Z1890,Z2644⟩,⟨⟨(R u6 Z653 6),Z3769,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R (R Z2059 u72 72) u100 100),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z806 1),Z4042,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2313,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1055 u69 69),(R u65 Z1685 65),Z2467⟩,⟨⟨Z535,Z3614,Z535,Z535⟩,(R Z1213 u72 72),Z1926,Z2712⟩,⟨⟨(R u7 Z695 7),Z3824,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1407 91),(R u121 Z2107 121),(R Z2854 u127 127)⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,Z1523,Z2336,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3437,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),(R u43 (R u36 Z1751 36) 43),Z2486⟩,⟨⟨Z577,Z3671,Z577,Z577⟩,Z1269,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R Z2168 u122 122),Z2894⟩,⟨⟨Z928,Z4098,Z928,Z928⟩,Z1563,Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z437,Z3508,Z437,Z437⟩,(R u71 Z1144 71),Z1852,Z2606⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2787⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,(R Z1479 u125 125),(R (R Z2274 u100 100) u107 107),(R u57 Z2927 57)⟩,⟨⟨(R Z975 u52 52),Z4138,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1615,Z2378,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3339,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),Z4163,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u43 Z481 43),Z3586,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1190,(R Z1901 u69 69),Z2680⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u57 (R u43 Z2067 43) 57),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R Z2323 u125 125),Z3084⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),(R u36 Z1695 36),Z2472⟩,⟨⟨(R Z552 u44 44),Z3620,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3829,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1411 91),Z2124,Z2859⟩,⟨⟨(R (R Z894 u66 66) u114 114),(R (R Z4083 u50 50) u114 114),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1531,Z2341,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3446,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),(R u43 Z1763 43),(R u57 Z2502 57)⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,(R Z1293 u58 58),(R u7 Z1976 7),Z2755⟩,⟨⟨Z751,Z3873,Z751,Z751⟩,(R Z1450 u61 61),(R u43 Z2188 43),Z2900⟩,⟨⟨(R u91 Z935 91),Z4115,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1572 91),Z2362,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z450,Z3515,Z450,Z450⟩,(R u71 Z1152 71),Z1863,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1356 91),(R u36 Z2016 36),(R Z2800 u114 114)⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1483,Z2283,(R u121 Z2937 121)⟩,⟨⟨Z980,Z4143,Z980,Z980⟩,Z1622,(R u43 Z2383 43),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,(R u65 Z1670 65),Z2450⟩,⟨⟨(R u91 Z506 91),Z3595,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1196,(R u6 Z1914 6),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u70 Z674 70),Z3792,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u57 (R u43 Z2076 43) 57),Z2833⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,(R Z2328 u125 125),Z3095⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3422,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1074 6),Z1724,Z2477⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2730⟩,⟨⟨(R u71 Z717 71),Z3837,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R Z2142 u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,(R u63 Z1538 63),Z2346,Z3198⟩⟩,⟨⟨⟨Z417,Z3470,Z417,Z417⟩,(R u7 Z1120 7),(R (R (R Z1797 u67 67) u100 100) u107 107),(R Z2511 u50 50)⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1303,(R u71 Z1988 71),Z2762⟩,⟨⟨(R Z760 u8 8),Z3877,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1456,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2904⟩,⟨⟨(R Z947 u67 67),Z4119,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1590,Z2367,Z3301⟩⟩,⟨⟨⟨Z457,Z3524,Z457,Z457⟩,Z1158,(R Z1875 u5 5),Z2627⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1369 91),(R u36 Z2023 36),(R Z2805 u114 114)⟩,⟨⟨(R Z789 u72 72),Z4030,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1488,(R Z2300 u61 61),(R u121 Z2944 121)⟩,⟨⟨Z987,(R (R Z4148 u50 50) u114 114),Z987,Z987⟩,Z1629,(R u63 Z2392 63),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,Z4154,Z1001,Z1001⟩,Z1637,(R u63 Z2398 63)⟩,⟨⟨(R Z468 u66 66),Z3564,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1174,Z1884,Z2641⟩,⟨⟨(R u6 Z648 6),Z3762,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1374 91),Z2040,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z798 1),Z4039,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2306,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1048,(R u65 Z1681 65),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z529,Z3610,Z529,Z529⟩,Z1207,(R u6 Z1923 6),Z2704⟩,⟨⟨Z686,Z3816,Z686,Z686⟩,(R u91 Z1404 91),(R u121 Z2096 121),Z2844⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1519,Z2333,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3433,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1746,Z2483⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1962 7),Z2745⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,(R Z2164 u122 122),Z2890⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4095 u50 50) u114 114),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1555 u27 27),Z2353,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z431,Z3495,Z431,Z431⟩,(R u7 Z1130 7),(R (R (R u36 Z1823 36) u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2781⟩,⟨⟨Z768,Z4016,Z768,Z768⟩,(R Z1476 u125 125),(R (R Z2270 u100 100) u107 107),Z2910⟩,⟨⟨Z963,Z4134,Z963,Z963⟩,(R Z1612 u64 64),Z2374,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1009,Z4159,Z1009,Z1009⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,(R Z1184 u8 8),Z1892,Z2645⟩,⟨⟨Z656,Z3773,Z656,Z656⟩,Z1388,(R (R Z2060 u72 72) u100 100),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z808 1),Z4043,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2315,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,Z1687,Z2468⟩,⟨⟨Z538,Z3615,Z538,Z538⟩,(R Z1214 u72 72),(R u70 Z1935 70),Z2713⟩,⟨⟨(R u7 Z697 7),Z3825,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1408 91),(R u121 Z2109 121),(R Z2856 u127 127)⟩,⟨⟨Z873,Z4079,Z873,Z873⟩,Z1525,Z2337,Z3158⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3439,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),(R u36 Z1752 36),Z2487⟩,⟨⟨Z578,Z3674,Z578,Z578⟩,Z1286,(R u7 Z1971 7),(R Z2751 u125 125)⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,Z1430,(R Z2169 u122 122),Z2896⟩,⟨⟨(R u91 Z929 91),Z4099,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1565 91),Z2359,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z440,Z3509,Z440,Z440⟩,(R u71 Z1146 71),Z1857,Z2607⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,(R u91 Z1353 91),(R u71 Z2004 71),Z2788⟩,⟨⟨Z775,Z4023,Z775,Z775⟩,(R Z1480 u125 125),Z2276,(R u57 Z2928 57)⟩,⟨⟨(R Z976 u52 52),(R (R Z4140 u50 50) u114 114),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1617,Z2379,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3341,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1032,Z4165,Z1032,Z1032⟩,(R u1 Z1656 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3589,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1191,Z1905,Z2682⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,(R u57 Z2070 57),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z828 65),Z4049,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1510,(R Z2325 u125 125),Z3085⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3413,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),Z1698,Z2473⟩,⟨⟨(R Z553 u44 44),Z3621,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3830,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R (R Z2138 u44 44) u58 58),Z2862⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4084,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1532,Z2342,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3452,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1105,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,(R Z1294 u58 58),(R u7 Z1977 7),Z2756⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,(R Z1451 u61 61),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2901⟩,⟨⟨Z937,(R (R Z4116 u50 50) u114 114),Z937,Z937⟩,(R Z1584 u127 127),Z2363,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z451,Z3517,Z451,Z451⟩,(R u71 Z1153 71),Z1866,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3741,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1359 91),(R u36 Z2017 36),(R Z2801 u114 114)⟩,⟨⟨Z784,Z4027,Z784,Z784⟩,Z1485,Z2289,(R u121 Z2938 121)⟩,⟨⟨Z981,Z4144,Z981,Z981⟩,Z1624,(R u63 Z2385 63),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1039,(R u65 Z1673 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3596,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1198,(R u6 Z1915 6),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1396 u27 27),(R u57 (R u43 Z2078 43) 57),Z2835⟩,⟨⟨(R u65 Z835 65),Z4055,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2329,Z3096⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1076 6),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2478⟩,⟨⟨Z560,Z3653,Z560,Z560⟩,(R u121 Z1251 121),(R u70 Z1950 70),Z2733⟩,⟨⟨(R u71 Z720 71),Z3840,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,Z2154,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z902,Z4088,Z902,Z902⟩,(R u63 Z1543 63),Z2348,Z3199⟩⟩,⟨⟨⟨Z421,Z3472,Z421,Z421⟩,(R u7 Z1124 7),(R u36 Z1800 36),(R u121 Z2525 121)⟩,⟨⟨(R Z602 u5 5),Z3713,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,(R u71 Z1991 71),Z2767⟩,⟨⟨(R Z761 u8 8),Z3878,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,Z2261,Z2906⟩,⟨⟨Z951,Z4120,Z951,Z951⟩,Z1593,Z2368,Z3302⟩⟩,⟨⟨⟨Z459,Z3545,Z459,Z459⟩,Z1163,Z1879,Z2630⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1370 91),Z2025,Z2806⟩,⟨⟨(R Z790 u72 72),Z4032,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1490,(R Z2301 u61 61),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z990,(R (R Z4149 u50 50) u114 114),Z990,Z990⟩,Z1630,(R u43 Z2393 43),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3327,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,Z1638,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R Z469 u66 66),Z3566,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1176,Z1886,Z2642⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z2045,Z2813⟩,⟨⟨(R u1 Z802 1),Z4040,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,Z2309,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3384,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1051 u69 69),(R u65 Z1682 65),Z2464⟩,⟨⟨Z532,Z3611,Z532,Z532⟩,(R Z1210 u72 72),(R u6 Z1924 6),Z2706⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1405 91),(R u121 Z2098 121),Z2845⟩,⟨⟨Z856,Z4060,Z856,Z856⟩,Z1520,Z2334,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3434,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),(R u43 (R u36 Z1748 36) 43),Z2484⟩,⟨⟨Z574,Z3666,Z574,Z574⟩,(R u121 Z1260 121),(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,(R Z2166 u122 122),Z2891⟩,⟨⟨Z925,Z4096,Z925,Z925⟩,(R u91 Z1561 91),Z2356,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z433,Z3501,Z433,Z433⟩,(R u71 Z1139 71),(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2537 u114 114)⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2782⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,(R Z1477 u125 125),(R (R Z2271 u100 100) u107 107),Z2911⟩,⟨⟨Z965,Z4136,Z965,Z965⟩,(R Z1613 u64 64),Z2376,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3335,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1013,Z4160,Z1013,Z1013⟩,(R u1 Z1647 1),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z475,Z3581,Z475,Z475⟩,(R Z1186 u8 8),Z1895,Z2646⟩,⟨⟨(R u70 Z661 70),Z3774,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R (R Z2062 u72 72) u100 100),Z2819⟩,⟨⟨(R u1 Z811 1),Z4044,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,Z2317,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3390,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1063 6),Z1693,Z2469⟩,⟨⟨(R Z550 u44 44),Z3616,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1216,(R u70 Z1938 70),Z2719⟩,⟨⟨(R u7 Z700 7),Z3827,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1409 91),(R Z2112 u107 107),(R Z2857 u127 127)⟩,⟨⟨Z876,Z4081,Z876,Z876⟩,Z1526,Z2339,Z3178⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3441,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1100 70),(R u43 (R u36 Z1754 36) 43),Z2488⟩,⟨⟨Z579,Z3684,Z579,Z579⟩,(R Z1291 u58 58),(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,Z1431,(R u43 Z2183 43),Z2897⟩,⟨⟨Z931,Z4100,Z931,Z931⟩,(R u91 Z1566 91),Z2360,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3510,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1858,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,(R u91 Z1354 91),Z2005,Z2793⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1481,Z2278,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z977 u52 52),Z4141,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1620,Z2381,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3351,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1034,(R u1 Z1659 1),Z2435⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,Z1193,(R u6 Z1909 6),Z2691⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,(R u57 Z2072 57),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R Z2326 u125 125),Z3086⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3415,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1071 6),(R u36 Z1704 36),Z2474⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R (R Z2140 u44 44) u58 58),Z2863⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4085,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1533,Z2343,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3456,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R (R (R Z1794 u67 67) u100 100) u107 107),(R u57 Z2505 57)⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2757⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,(R Z1453 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),Z2902⟩,⟨⟨(R u91 Z939 91),Z4117,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1587,Z2365,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z453,Z3519,Z453,Z453⟩,(R u71 Z1155 71),Z1869,Z2624⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,(R u91 Z1360 91),Z2019,(R Z2802 u114 114)⟩,⟨⟨(R Z786 u72 72),Z4028,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1486,(R Z2297 u61 61),(R u121 Z2942 121)⟩,⟨⟨Z984,Z4145,Z984,Z984⟩,Z1626,(R u63 (R u43 Z2388 43) 63),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3376,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1041,(R u65 Z1675 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3602,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1200,(R u6 Z1918 6),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u70 Z677 70),Z3805,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u27 27),(R u57 (R u43 Z2080 43) 57),Z2836⟩,⟨⟨(R u65 Z837 65),(R (R Z4056 u50 50) u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,Z2330,Z3097⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1077 6),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2479⟩,⟨⟨Z562,Z3654,Z562,Z562⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2736⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,Z2156,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z905,Z4091,Z905,Z905⟩,(R u63 Z1544 63),Z2350,Z3200⟩⟩,⟨⟨⟨Z424,Z3473,Z424,Z424⟩,(R u7 Z1126 7),(R u36 Z1803 36),(R u121 Z2528 121)⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,Z1307,(R u71 Z1993 71),Z2768⟩,⟨⟨(R Z763 u8 8),Z3879,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1460,Z2262,Z2907⟩,⟨⟨Z956,Z4121,Z956,Z956⟩,Z1595,Z2369,Z3303⟩⟩,⟨⟨⟨Z460,Z3546,Z460,Z460⟩,Z1168,Z1880,Z2633⟩,⟨⟨(R u6 Z642 6),Z3758,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1371 91),(R u36 Z2028 36),Z2807⟩,⟨⟨(R Z791 u72 72),Z4034,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1491,(R Z2302 u61 61),(R u121 Z3027 121)⟩,⟨⟨Z995,(R (R Z4150 u50 50) u114 114),Z995,Z995⟩,Z1634,(R u63 (R u43 Z2394 43) 63),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,Z1639,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R Z472 u66 66),Z3568,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1178,Z1889,Z2643⟩,⟨⟨(R u6 Z651 6),Z3767,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,Z2051,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z804 1),(R (R Z4041 u50 50) u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,Z2311,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1053 u69 69),(R u65 Z1684 65),Z2466⟩,⟨⟨Z533,Z3613,Z533,Z533⟩,(R Z1212 u72 72),(R u6 Z1925 6),Z2707⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1406 91),(R u121 Z2100 121),(R Z2853 u127 127)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4061,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1522,Z2335,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z391,Z3436,Z391,Z391⟩,(R u70 Z1095 70),(R u36 Z1749 36),Z2485⟩,⟨⟨Z576,Z3670,Z576,Z576⟩,(R u121 Z1261 121),(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1427,(R Z2167 u122 122),Z2892⟩,⟨⟨(R u91 Z926 91),Z4097,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1562,Z2357,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z434,Z3505,Z434,Z434⟩,(R u71 Z1142 71),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2594⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2783⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,(R Z1478 u125 125),(R (R Z2273 u100 100) u107 107),(R u57 Z2926 57)⟩,⟨⟨(R Z973 u52 52),Z4137,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1614,Z2377,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3337,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1022,Z4162,Z1022,Z1022⟩,(R u1 Z1650 1),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u43 Z478 43),Z3585,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1187 u8 8),(R Z1900 u69 69),Z2678⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R (R Z2063 u72 72) u100 100),(R u63 Z2820 63)⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2320,Z3083⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3408,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1065 6),(R u36 Z1694 36),Z2470⟩,⟨⟨(R Z551 u44 44),Z3619,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3828,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1410 91),Z2117,(R Z2858 u127 127)⟩,⟨⟨Z882,Z4082,Z882,Z882⟩,Z1528,Z2340,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3443,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1102 70),(R u43 Z1760 43),(R u57 Z2499 57)⟩,⟨⟨Z580,Z3688,Z580,Z580⟩,(R Z1292 u58 58),(R u7 Z1974 7),Z2753⟩,⟨⟨Z746,Z3868,Z746,Z746⟩,Z1440,(R u43 Z2185 43),Z2898⟩,⟨⟨(R u91 Z933 91),Z4114,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1571 91),Z2361,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3512,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1860,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1355 91),Z2011,Z2794⟩,⟨⟨Z778,(R (R Z4025 u50 50) u114 114),Z778,Z778⟩,Z1482,Z2280,(R u121 Z2936 121)⟩,⟨⟨Z978,Z4142,Z978,Z978⟩,Z1621,Z2382,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1661,Z2439⟩,⟨⟨(R u91 Z503 91),Z3593,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1194,(R u6 Z1912 6),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u70 Z673 70),Z3791,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,(R u57 Z2074 57),Z2829⟩,⟨⟨(R u65 Z832 65),Z4052,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,(R Z2327 u125 125),Z3087⟩⟩,⟨⟨⟨Z368,Z3417,Z368,Z368⟩,(R u6 Z1073 6),(R (R Z1718 u2 2) u50 50),Z2476⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1947 70),Z2729⟩,⟨⟨(R u71 Z714 71),Z3835,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R (R Z2141 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4086,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1534,Z2345,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1118 7),(R (R (R Z1796 u67 67) u100 100) u107 107),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3708,Z599,Z599⟩,Z1301,Z1979,Z2761⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,(R Z1454 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),Z2903⟩,⟨⟨(R u91 Z942 91),Z4118,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1588,Z2366,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨Z454,Z3521,Z454,Z454⟩,(R u71 Z1156 71),(R Z1874 u5 5),Z2625⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1365 91),(R u36 Z2022 36),(R Z2804 u114 114)⟩,⟨⟨(R Z787 u72 72),Z4029,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1487,(R Z2299 u61 61),(R u121 Z2943 121)⟩,⟨⟨Z986,(R (R Z4147 u50 50) u114 114),Z986,Z986⟩,Z1628,(R u63 Z2390 63),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1043,(R u65 Z1676 65),(R Z2459 u64 64)⟩,⟨⟨Z527,Z3606,Z527,Z527⟩,Z1202,(R u6 Z1920 6),Z2700⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1402 91),(R u57 Z2081 57),Z2838⟩,⟨⟨Z840,Z4057,Z840,Z840⟩,Z1517,Z2331,Z3098⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1086 70),(R (R Z1744 u66 66) u114 114),Z2480⟩,⟨⟨Z566,Z3656,Z566,Z566⟩,(R u121 (R u91 Z1255 91) 121),Z1952,Z2738⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,Z2158,Z2886⟩,⟨⟨Z911,Z4093,Z911,Z911⟩,(R u63 Z1549 63),Z2351,Z3204⟩⟩,⟨⟨⟨Z425,Z3488,Z425,Z425⟩,(R u7 Z1127 7),(R u36 Z1806 36),(R u121 Z2529 121)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,Z1309,(R u71 Z1994 71),(R Z2776 u50 50)⟩,⟨⟨(R Z764 u8 8),Z3881,(R Z764 u8 8),(R Z764 u8 8)⟩,Z1462,Z2265,Z2908⟩,⟨⟨Z959,Z4132,Z959,Z959⟩,(R Z1609 u64 64),Z2371,Z3304⟩⟩,⟨⟨⟨Z463,Z3550,Z463,Z463⟩,Z1170,Z1881,Z2636⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1372 91),(R Z2035 u8 8),(R u63 Z2808 63)⟩,⟨⟨Z792,Z4035,Z792,Z792⟩,Z1492,Z2303,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z998,(R (R Z4151 u50 50) u114 114),Z998,Z998⟩,Z1635,(R u43 Z2395 43),Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
